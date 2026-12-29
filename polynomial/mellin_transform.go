package polynomial

import (
	"cmp"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// The Mellin transform F(s) = integral of x^(s-1)*f(x) over x > 0 (Debnath-Bhatta (8.2.5), NIST 1.14.32, Prudnikov-
// Brychkov-Marichev Vol. 3 p. 630), with the strip of real s where the integral converges. The strip belongs to the
// answer: exp(-x) and exp(-x)-1 have the transform gamma(s) both, for s > 0 and for -1 < s < 0.
//
// Rules, for f with the transform F on lo < s < hi:
//
//	x^c*f(x)       F(s+c)            lo-c < s < hi-c
//	f(a*x), a > 0  a^(-s)*F(s)       the same strip
//	f(x^p)         F(s/p)/abs(p)     p*lo < s < p*hi, reversed for p < 0
//	log(x)*f(x)    F'(s)             the same strip
//
// and a table of f. What they do not reach goes to the integral itself (definite.go), which finds a strip as the
// conditions of its answer. Every answer is compared with a quadrature inside its strip.

// mellinImage is a transform on the strip lo < s < hi; an empty bound is infinite.
type mellinImage struct {
	text, lo, hi string
	conditions   []string
}

type mellinRules struct{ x, s string }

// mellinTable holds the transforms in the variable S. A row without lo or hi has no bound there.
var mellinTable = map[string]mellinImage{
	"exp(-x)":        {text: "gamma(S)", lo: "0"},
	"sin(x)":         {text: "gamma(S)*sin(pi*S/2)", lo: "-1", hi: "1"},
	"cos(x)":         {text: "gamma(S)*cos(pi*S/2)", lo: "0", hi: "1"},
	"log(1+x)":       {text: "pi/(S*sin(pi*S))", lo: "-1", hi: "0"},
	"arctan(x)":      {text: "-pi/(2*S*cos(pi*S/2))", lo: "-1", hi: "0"},
	"erfc(x)":        {text: "gamma((S+1)/2)/(sqrt(pi)*S)", lo: "0"},
	"erf(x)":         {text: "-gamma((S+1)/2)/(sqrt(pi)*S)", lo: "-1", hi: "0"},
	"heaviside(1-x)": {text: "1/S", lo: "0"},
	"heaviside(x-1)": {text: "-1/S", hi: "0"},
	"1/(exp(x)-1)":   {text: "gamma(S)*zeta(S)", lo: "1"},
	"1/(exp(x)+1)":   {text: "(1-2^(1-S))*gamma(S)*zeta(S)", lo: "0"},
	"airyai(x)":      {text: "gamma(S)/(3^((S+2)/3)*gamma((S+2)/3))", lo: "0"},
	"besselk(NU,x)":  {text: "2^(S-2)*gamma((S-(NU))/2)*gamma((S+(NU))/2)", lo: "NU"},
	"besselj(NU,x)":  {text: "2^(S-1)*gamma((S+(NU))/2)/gamma((NU)/2-S/2+1)", lo: "-(NU)", hi: "3/2"},
	"(1+x)^(-(NU))":  {text: "gamma(S)*gamma(NU-S)/gamma(NU)", lo: "0", hi: "NU"},
	"1/(1+x)":        {text: "pi/sin(pi*S)", lo: "0", hi: "1"},
	"gammainc(NU,x)": {text: "gamma(S+(NU))/S", lo: "0"},
}

// MellinWithConditions is the Mellin transform of expr, whose Conditions hold the strip.
func MellinWithConditions(expr, variable, transformVar string) (TransformResult, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	transformVar, err := transformOutputVariable("mellin", "transform variable", transformVar, "s", variable, expr)
	if err != nil {
		return TransformResult{}, err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return TransformResult{}, err
	}
	if holdsCases(parsed) {
		return TransformResult{}, declineCommand("mellin: conditional expressions are not supported")
	}
	r := mellinRules{x: variable, s: transformVar}
	image, ok := r.transform(parsed, 0)
	if !ok || r.refuted(parsed, image) {
		if image, ok = r.byIntegral(txText(parsed)); !ok || r.refuted(parsed, image) {
			return TransformResult{}, declineCommand("mellin: no strip of %s was found where the integral of %s^(%s-1) times the function converges to a known form", transformVar, variable, transformVar)
		}
	}
	conditions, err := OpenConditions(txMergeConditions(transformVar, r.strip(image)))
	if err != nil {
		return TransformResult{}, err
	}
	return TransformResult{Result: TidyDisplayString(image.text), Conditions: conditions}, nil
}

func (r mellinRules) strip(image mellinImage) []string {
	list := slices.Clone(image.conditions)
	if image.lo != "" {
		list = append(list, r.s+" > "+image.lo)
	}
	if image.hi != "" {
		list = append(list, r.s+" < "+image.hi)
	}
	return list
}

// refuted compares the transform with a quadrature inside the strip.
func (r mellinRules) refuted(e ast.Expr, image mellinImage) bool {
	point, ok := txPoint([]string{txText(e), image.text}, r.strip(image), r.x)
	if !ok {
		return false
	}
	return txRefuted(r.x+"^("+r.s+"-1)*("+txText(e)+")", image.text, r.x, "0", "oo", point)
}

// largerBound is the larger of two bounds, or the smaller for upper bounds; ok is false when that is not known.
func largerBound(a, b string, upper bool) (string, bool) {
	switch {
	case a == "":
		return b, true
	case b == "" || a == b:
		return a, true
	}
	d := txTidy("(" + a + ")-(" + b + ")")
	sign := txSign(d)
	if q, rational := evalNumericRatMust(d); rational {
		sign = q.Sign()
		if sign == 0 {
			return a, true
		}
	}
	if sign == 0 {
		return "", false
	}
	if (sign > 0) != upper {
		return a, true
	}
	return b, true
}

// opens reports a strip that is not empty; parameters may ask for a condition.
func (m *mellinImage) opens() bool {
	if m.lo == "" || m.hi == "" {
		return true
	}
	condition, holds := txPositive("(" + m.hi + ")-(" + m.lo + ")")
	if holds && condition != "" {
		m.conditions = append(m.conditions, condition)
	}
	return holds
}

func (r mellinRules) transform(e ast.Expr, depth int) (mellinImage, bool) {
	if e == nil || depth > 6 {
		return mellinImage{}, false
	}
	if terms := dsolveAdditiveTermsAST(e); len(terms) > 1 {
		var sum mellinImage
		var parts []string
		for i, term := range terms {
			one, ok := r.transform(term, depth+1)
			if !ok {
				return r.whole(e)
			}
			parts, sum.conditions = append(parts, one.text), append(sum.conditions, one.conditions...)
			if i == 0 {
				sum.lo, sum.hi = one.lo, one.hi
				continue
			}
			lo, first := largerBound(sum.lo, one.lo, false)
			hi, second := largerBound(sum.hi, one.hi, true)
			if !first || !second {
				return r.whole(e)
			}
			sum.lo, sum.hi = lo, hi
		}
		if !sum.opens() {
			return r.whole(e)
		}
		sum.text = txSum(parts)
		return sum, true
	}
	p := readTxProduct(e, r.x)
	coefficient, power, slope := p.coef(), p.pow(), p.rate()
	image, ok := r.product(p, slope)
	if !ok {
		return r.whole(e)
	}
	if power != "0" {
		image.text = txSub(image.text, r.s, txTidy(r.s+"+("+power+")"))
		if image.lo != "" {
			image.lo = txTidy("(" + image.lo + ")-(" + power + ")")
		}
		if image.hi != "" {
			image.hi = txTidy("(" + image.hi + ")-(" + power + ")")
		}
	}
	if coefficient != "1" {
		image.text = "(" + coefficient + ")*" + txFactorText(image.text)
	}
	image.text = TidyDisplayString(image.text)
	return image, true
}

// txFactorText is text in brackets when it is a sum.
func txFactorText(text string) string {
	if len(dsolveAdditiveTerms(text)) > 1 {
		return "(" + text + ")"
	}
	return text
}

// whole is the transform of what the rules do not reach.
func (r mellinRules) whole(e ast.Expr) (mellinImage, bool) {
	return r.byIntegral(txText(e))
}

// product is the transform of exp(slope*x)*rest, also with a factor log(x).
func (r mellinRules) product(p *txProduct, slope string) (mellinImage, bool) {
	if slope != "0" && len(p.rest) == 0 {
		return r.scaled(mellinTable["exp(-x)"], txTidy("-("+slope+")"), "1")
	}
	if at := slices.IndexFunc(p.rest, func(f txFactor) bool {
		c, ok := f.base.(*ast.CallExpr)
		return ok && f.power == "" && c.Callee != nil && c.Callee.Name == "log" && len(c.Args) == 1 && txText(c.Args[0]) == r.x
	}); at >= 0 { // x^(s-1)*log(x) is the derivative of x^(s-1) with respect to s
		others := *p
		others.rest = slices.Delete(slices.Clone(p.rest), at, at+1)
		image, ok := r.product(&others, slope)
		if !ok {
			return mellinImage{}, false
		}
		image.text, ok = txDiff(image.text, r.s, 1)
		return image, ok
	}
	if len(p.rest) != 1 || slope != "0" {
		return mellinImage{}, false
	}
	base, power := p.rest[0].base, p.rest[0].power
	if call, ok := base.(*ast.CallExpr); ok && call.Callee != nil {
		return r.call(call, power)
	}
	// (a + b*x^q)^(-r)
	terms := dsolveAdditiveTermsAST(base)
	if len(terms) != 2 {
		return mellinImage{}, false
	}
	constant, other := terms[0], terms[1]
	if containsVariable(constant, r.x) {
		constant, other = other, constant
	}
	if containsVariable(constant, r.x) {
		return mellinImage{}, false
	}
	a, q, ok := r.monomial(other)
	if !ok {
		return r.planck(constant, other, power)
	}
	nu := txTidy("-(" + cmp.Or(power, "1") + ")")
	row, front := mellinTable["(1+x)^(-(NU))"], txText(constant)
	holds, positive := txPositive(nu)
	first, frontPositive := txPositive(front)
	if !positive || !frontPositive {
		return mellinImage{}, false
	}
	if nu == "1" {
		row = mellinTable["1/(1+x)"]
	}
	row.text = strings.ReplaceAll(row.text, "/gamma(NU)", "/("+txGamma(nu)+")")
	row = r.withParameter(row, nu)
	image, ok := r.scaled(row, txTidy("("+a+")/("+front+")"), q)
	if !ok {
		return mellinImage{}, false
	}
	for _, c := range []string{holds, first} {
		if c != "" {
			image.conditions = append(image.conditions, c)
		}
	}
	if front != "1" {
		image.text = txJoinPowers("("+front+")^(-("+nu+"))", image.text)
	}
	return image, true
}

func txJoinPowers(front, text string) string {
	return TidyDisplayString(front + "*" + txFactorText(text))
}

// withParameter puts nu for NU in a row.
func (r mellinRules) withParameter(row mellinImage, nu string) mellinImage {
	row.text = strings.ReplaceAll(row.text, "NU", nu)
	if row.lo != "" {
		row.lo = txTidy(strings.ReplaceAll(row.lo, "NU", nu))
	}
	if row.hi != "" {
		row.hi = txTidy(strings.ReplaceAll(row.hi, "NU", nu))
	}
	return row
}

// planck is the rule for 1/(exp(a*x^q) + 1) and 1/(exp(a*x^q) - 1).
func (r mellinRules) planck(constant, other ast.Expr, power string) (mellinImage, bool) {
	call, ok := other.(*ast.CallExpr)
	if !ok || call.Callee == nil || call.Callee.Name != "exp" || len(call.Args) != 1 || power != "-1" {
		return mellinImage{}, false
	}
	row := map[string]string{"1": "1/(exp(x)+1)", "-1": "1/(exp(x)-1)"}[txTidy(txText(constant))]
	a, q, ok := r.monomial(call.Args[0])
	if !ok || row == "" {
		return mellinImage{}, false
	}
	return r.scaled(mellinTable[row], a, q)
}

// monomial reads e as a*x^q with a number q that is not 0.
func (r mellinRules) monomial(e ast.Expr) (a, q string, ok bool) {
	p := readTxProduct(e, r.x)
	n, rational := evalNumericRatMust(p.pow())
	if len(p.rest) != 0 || p.rate() != "0" || !rational || n.Sign() == 0 {
		return "", "", false
	}
	return p.coef(), p.pow(), true
}

func (r mellinRules) call(call *ast.CallExpr, power string) (mellinImage, bool) {
	name := strings.ToLower(call.Callee.Name)
	if power != "" || len(call.Args) == 0 || len(call.Args) > 2 {
		return mellinImage{}, false
	}
	argument := call.Args[len(call.Args)-1]
	key, nu := name+"(x)", ""
	if len(call.Args) == 2 {
		if containsVariable(call.Args[0], r.x) {
			return mellinImage{}, false
		}
		key, nu = name+"(NU,x)", txTidy(txText(call.Args[0]))
	}
	switch name {
	case "exp":
		a, q, ok := r.monomial(argument)
		if !ok {
			return mellinImage{}, false
		}
		return r.scaled(mellinTable["exp(-x)"], txTidy("-("+a+")"), q)
	case "log", "ln":
		terms := dsolveAdditiveTermsAST(argument)
		if len(terms) != 2 || !txIsZero(txText(terms[0])+"-1") && !txIsZero(txText(terms[1])+"-1") {
			return mellinImage{}, false
		}
		if txIsZero(txText(terms[0]) + "-1") {
			terms[0] = terms[1]
		}
		a, q, ok := r.monomial(terms[0])
		if !ok {
			return mellinImage{}, false
		}
		return r.scaled(mellinTable["log(1+x)"], a, q)
	case "heaviside":
		// heaviside(c - a*x), heaviside(a*x - c)
		b, c, linear := affineExpr(argument, r.x)
		if !linear {
			return mellinImage{}, false
		}
		slope, start := txText(b), txText(c)
		row := "heaviside(x-1)"
		if txSign(slope) < 0 {
			row, slope, start = "heaviside(1-x)", txTidy("-("+slope+")"), txTidy("-("+start+")")
		}
		return r.scaled(mellinTable[row], txTidy("("+slope+")/(-("+start+"))"), "1")
	}
	row, known := mellinTable[key]
	if !known || row.text == "" {
		return mellinImage{}, false
	}
	a, q, ok := r.monomial(argument)
	if !ok {
		return mellinImage{}, false
	}
	var extra string
	if nu != "" {
		if name == "besselk" && txSign(nu) < 0 {
			nu = txTidy("-(" + nu + ")") // K is even in the order
		}
		row = r.withParameter(row, nu)
		switch name {
		case "besselk", "gammainc":
			condition, holds := txPositive(nu)
			if nu != "0" && !holds {
				return mellinImage{}, false
			}
			extra = condition
		}
		if !row.opens() {
			return mellinImage{}, false
		}
	}
	image, ok := r.scaled(row, a, q)
	if extra != "" {
		image.conditions = append(image.conditions, extra)
	}
	return image, ok
}

// scaled is the transform of f(a*x^q) from the row of f.
func (r mellinRules) scaled(row mellinImage, a, q string) (mellinImage, bool) {
	condition, holds := txPositive(a)
	if !holds || row.text == "" {
		return mellinImage{}, false
	}
	out := mellinImage{lo: row.lo, hi: row.hi, conditions: slices.Clone(row.conditions)}
	if condition != "" {
		out.conditions = append(out.conditions, condition)
	}
	argument := r.s
	if q != "1" {
		argument = txTidy(r.s + "/(" + q + ")")
	}
	out.text = txText(txParse(txSub(strings.ReplaceAll(row.text, "S", "mellinargument"), "mellinargument", argument)))
	out.text = mellinArguments(out.text)
	n, _ := evalNumericRatMust(q)
	if q != "1" {
		if out.lo != "" {
			out.lo = txTidy("(" + out.lo + ")*(" + q + ")")
		}
		if out.hi != "" {
			out.hi = txTidy("(" + out.hi + ")*(" + q + ")")
		}
		if n.Sign() < 0 {
			out.lo, out.hi = out.hi, out.lo
		}
		if size := new(big.Rat).Abs(n); size.Cmp(big.NewRat(1, 1)) != 0 {
			out.text = "(" + out.text + ")/(" + formatRat(size) + ")"
		}
	}
	if a != "1" {
		out.text = txFactorText(out.text) + "/(" + a + ")^(" + argument + ")"
	}
	out.text = TidyDisplayString(out.text)
	return out, true
}

// mellinArguments puts the arguments of the functions of text in the normal form and leaves the rest.
func mellinArguments(text string) string {
	return txText(mapExprAST(txParse(text), func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil {
			return n
		}
		arguments := make([]ast.Expr, len(c.Args))
		for i, a := range c.Args {
			arguments[i] = txParse(txTidy(txText(a)))
		}
		return ast.NewCall(c.Callee.Name, arguments...)
	}))
}

// byIntegral is the integral of x^(s-1)*f with the conditions on s as the strip.
func (r mellinRules) byIntegral(function string) (mellinImage, bool) {
	report, ok := txIntegral(r.x+"^("+r.s+"-1)*("+function+")", r.x, "0", "oo")
	if !ok {
		return mellinImage{}, false
	}
	image := mellinImage{text: report.Value}
	for _, c := range report.Conditions {
		if bound, found := strings.CutPrefix(c, r.s+" > "); found {
			if image.lo, ok = largerBound(image.lo, bound, false); !ok {
				return mellinImage{}, false
			}
			continue
		}
		if bound, found := strings.CutPrefix(c, r.s+" < "); found {
			if image.hi, ok = largerBound(image.hi, bound, true); !ok {
				return mellinImage{}, false
			}
			continue
		}
		image.conditions = append(image.conditions, c)
	}
	return image, true
}

// Inverse Mellin transforms of quotients of gamma functions. The answer belongs to the strip in its conditions, which
// is the one to the right of the poles of the gamma functions of s and to the left of those of -s (the fundamental
// strip); another strip gives another function. With A = alpha > 0:
//
//	gamma(A*s+b)               x^(b/A)*exp(-x^(1/A))/A                          s > -b/A
//	gamma(s+b)*gamma(c-s)      gamma(b+c)*x^b*(1+x)^(-b-c)                      -b < s < c
//	gamma(s+b)/gamma(s+c)      x^b*(1-x)^(c-b-1)*heaviside(1-x)/gamma(c-b)      s > -b, c > b
//	1/(s+b)                    x^b*heaviside(1-x)                               s > -b
//	pi/sin(pi*s)               1/(1+x)                                          0 < s < 1
//	gamma(s)*sin(pi*s/2)       sin(x)                                           -1 < s < 1
//	gamma(s)*cos(pi*s/2)       cos(x)                                           0 < s < 1
//	c^(-s)*F(s)                f(c*x), c > 0
//	F(-s)                      f(1/x), on the strip reflected
//
// (Debnath-Bhatta Table B-6 and 8.3; Prudnikov-Brychkov-Marichev Vol. 3 8.4.2-8.4.5.) The answer is transformed
// forward by a quadrature.

// InverseMellinWithConditions is the inverse Mellin transform of expr; Conditions hold its strip.
func InverseMellinWithConditions(expr, transformVar, variable string) (TransformResult, error) {
	transformVar = normalizeStandaloneVariable(transformVar, "s")
	variable, err := transformOutputVariable("inverse_mellin", "variable", variable, "x", transformVar, expr)
	if err != nil {
		return TransformResult{}, err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return TransformResult{}, err
	}
	r := mellinRules{x: variable, s: transformVar}
	image, ok := r.inverse(parsed)
	if ok {
		f := txParse(image.text)
		check := mellinImage{text: txText(parsed), lo: image.lo, hi: image.hi, conditions: image.conditions}
		ok = f != nil && !r.refuted(f, check)
	}
	if !ok {
		return TransformResult{}, declineCommand("inverse_mellin supports sums of quotients of gamma functions of linear arguments with a known inverse")
	}
	conditions, err := OpenConditions(txMergeConditions(transformVar, r.strip(image)))
	if err != nil {
		return TransformResult{}, err
	}
	return TransformResult{Result: image.text, Conditions: conditions}, nil
}

func (r mellinRules) inverse(e ast.Expr) (mellinImage, bool) {
	terms := dsolveAdditiveTermsAST(e)
	if len(terms) == 1 {
		return r.inverseTerm(e)
	}
	var sum mellinImage
	var parts []string
	for i, term := range terms {
		one, ok := r.inverseTerm(term)
		if !ok {
			return mellinImage{}, false
		}
		parts, sum.conditions = append(parts, one.text), append(sum.conditions, one.conditions...)
		if i == 0 {
			sum.lo, sum.hi = one.lo, one.hi
			continue
		}
		lo, first := largerBound(sum.lo, one.lo, false)
		hi, second := largerBound(sum.hi, one.hi, true)
		if !first || !second {
			return mellinImage{}, false
		}
		sum.lo, sum.hi = lo, hi
	}
	sum.text = txSum(parts)
	return sum, sum.opens()
}

// gammaFactor is gamma(slope*s + shift).
type gammaFactor struct {
	slope *big.Rat
	shift string
}

func (r mellinRules) inverseTerm(e ast.Expr) (mellinImage, bool) {
	p := readTxProduct(e, r.s)
	if q, whole := evalNumericRatMust(p.pow()); !whole || !q.IsInt() || q.Sign() > 0 {
		return mellinImage{}, false
	} else if q.Sign() < 0 {
		p.rest = append(p.rest, txFactor{base: ast.NewVariable(r.s), power: formatRat(q)})
	}
	coefficient, scale := p.coef(), "1" // scale^(-s)
	if p.rate() != "0" {
		scale = "exp(-(" + p.rate() + "))"
	}
	var top, bottom []gammaFactor
	trig := ""
	for _, f := range p.rest {
		power := cmp.Or(f.power, "1")
		if q, isPower := f.base.(*ast.BinaryExpr); isPower && q.Op == ast.BinaryPow && !containsVariable(q.Left, r.s) { // c^(a*s+b)
			a, b, linear := affineExpr(txParse("("+txText(q.Right)+")*("+power+")"), r.s)
			if !linear {
				return mellinImage{}, false
			}
			scale += "*(" + txText(q.Left) + ")^(-(" + txText(a) + "))"
			coefficient += "*(" + txText(q.Left) + ")^(" + txText(b) + ")"
			continue
		}
		if a, b, linear := affineExpr(f.base, r.s); linear && power == "-1" { // 1/(a*s+b) = gamma(s+b/a)/gamma(s+b/a+1)/a
			shift := txTidy("(" + txText(b) + ")/(" + txText(a) + ")")
			coefficient += "/(" + txText(a) + ")"
			top = append(top, gammaFactor{big.NewRat(1, 1), shift})
			bottom = append(bottom, gammaFactor{big.NewRat(1, 1), txTidy(shift + "+1")})
			continue
		}
		call, ok := f.base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return mellinImage{}, false
		}
		a, b, linear := affineExpr(call.Args[0], r.s)
		if !linear {
			return mellinImage{}, false
		}
		switch name := strings.ToLower(call.Callee.Name); {
		case name == "gamma" && (power == "1" || power == "-1"):
			slope, rational := evalNumericRat(a)
			if !rational || slope.Sign() == 0 {
				return mellinImage{}, false
			}
			factor := gammaFactor{slope, txText(b)}
			if power == "1" {
				top = append(top, factor)
			} else {
				bottom = append(bottom, factor)
			}
		case name == "sin" && power == "-1" && txIsZero(txText(b)): // pi/sin(pi*z) = gamma(z)*gamma(1-z)
			slope, rational := evalNumericRatMust(txTidy("(" + txText(a) + ")/pi"))
			if !rational || slope.Sign() == 0 {
				return mellinImage{}, false
			}
			coefficient += "/pi"
			top = append(top, gammaFactor{slope, "0"}, gammaFactor{new(big.Rat).Neg(slope), "1"})
		case (name == "sin" || name == "cos") && power == "1" && trig == "" && txIsZero(txText(b)) && txIsZero("("+txText(a)+")-pi/2"):
			trig = name
		default:
			return mellinImage{}, false
		}
	}
	image, ok := r.gammaQuotient(top, bottom, trig)
	if !ok {
		return mellinImage{}, false
	}
	if scale = txTidy(scale); scale != "1" {
		condition, holds := txPositive(scale)
		if !holds {
			return mellinImage{}, false
		}
		if condition != "" {
			image.conditions = append(image.conditions, condition)
		}
		image.text = txSub(image.text, r.x, "("+scale+")*"+r.x)
	}
	image.text = txTidy("("+coefficient+")*("+image.text+")", r.x)
	return image, true
}

func (r mellinRules) gammaQuotient(top, bottom []gammaFactor, trig string) (mellinImage, bool) {
	one := big.NewRat(1, 1)
	unit := func(f gammaFactor, sign int) bool {
		return f.slope.Sign() == sign && new(big.Rat).Abs(f.slope).Cmp(one) == 0
	}
	switch {
	case trig != "":
		if len(top) != 1 || len(bottom) != 0 || !unit(top[0], 1) || !txIsZero(top[0].shift) {
			return mellinImage{}, false
		}
		row := mellinTable[trig+"(x)"]
		return mellinImage{text: trig + "(" + r.x + ")", lo: row.lo, hi: row.hi}, true
	case len(top) == 1 && len(bottom) == 0:
		inverse := formatRat(new(big.Rat).Inv(top[0].slope))
		size := formatRat(new(big.Rat).Inv(new(big.Rat).Abs(top[0].slope)))
		bound := txTidy("-(" + top[0].shift + ")*(" + inverse + ")")
		image := mellinImage{text: "(" + size + ")*" + r.x + "^((" + top[0].shift + ")*(" + inverse + "))*exp(-" + r.x + "^(" + inverse + "))"}
		if top[0].slope.Sign() > 0 {
			image.lo = bound
		} else {
			image.hi = bound
		}
		return image, true
	case len(top) == 2 && len(bottom) == 0:
		b, c := top[0], top[1]
		if b.slope.Sign() < 0 {
			b, c = c, b
		}
		if b.slope.Sign() < 0 || new(big.Rat).Add(b.slope, c.slope).Sign() != 0 {
			return mellinImage{}, false
		}
		// gamma(A*s+b)*gamma(c-A*s): f(x^(1/A))/A for the case A = 1.
		inverse := new(big.Rat).Inv(b.slope)
		sum := txTidy("(" + b.shift + ")+(" + c.shift + ")")
		z := r.x + "^(" + formatRat(inverse) + ")"
		image := mellinImage{
			text: "(" + formatRat(inverse) + ")*" + txGamma(sum) + "*(" + z + ")^(" + b.shift + ")*(1+" + z + ")^(-(" + sum + "))",
			lo:   txTidy("-(" + b.shift + ")*(" + formatRat(inverse) + ")"),
			hi:   txTidy("(" + c.shift + ")*(" + formatRat(inverse) + ")"),
		}
		return image, image.opens()
	case len(top) == 1 && len(bottom) == 1 && (unit(top[0], 1) && unit(bottom[0], 1) || unit(top[0], -1) && unit(bottom[0], -1)):
		b, d := top[0].shift, txTidy("("+bottom[0].shift+")-("+top[0].shift+")")
		condition, holds := txPositive(d)
		if !holds {
			return mellinImage{}, false
		}
		z, step := r.x, "heaviside(1-"+r.x+")"
		image := mellinImage{lo: txTidy("-(" + b + ")")}
		if top[0].slope.Sign() < 0 {
			z, step = "(1/"+r.x+")", "heaviside("+r.x+"-1)"
			image = mellinImage{hi: b}
		}
		image.text = z + "^(" + b + ")*" + step
		if d != "1" {
			image.text += "*(1-" + z + ")^((" + d + ")-1)/(" + txGamma(d) + ")"
		}
		if condition != "" {
			image.conditions = append(image.conditions, condition)
		}
		return image, true
	}
	return mellinImage{}, false
}
