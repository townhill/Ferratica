package polynomial

import (
	"cmp"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Inverse Laplace transforms of functions that are not rational, by rules. With L{f} = F:
//
//	F(s)*exp(-c*s), c > 0              heaviside(t-c)*f(t-c)
//	F(s+b)                             exp(-b*t)*f(t)
//	F'(s)                              -t*f(t); used when F tends to 0 at oo and F' can be inverted
//	s^(-p), p > 0                      t^(p-1)/Gamma(p)
//	1/(s^2+a^2)^p, p > 0               sqrt(pi)/Gamma(p)*(t/(2*a))^(p-1/2)*besselj(p-1/2,a*t)   (DLMF 10.22.49 with 15.4.6)
//	1/(s^2-a^2)^p                      the same with besseli
//	(sqrt(s^2+a^2)-s)^n/sqrt(s^2+a^2)  a^n*besselj(n,a*t)
//	log(s)/s^p                         t^(p-1)*(psi(p)-log(t))/Gamma(p)
//	exp(-c/s)/s^p                      (t/c)^((p-1)/2)*besselj(p-1,2*sqrt(c*t))
//
// and for a function of p = sqrt(s), with c >= 0,
//
//	exp(-c*p)/(p+b)    exp(-c^2/(4*t))/sqrt(pi*t) - b*exp(b*c+b^2*t)*erfc(b*sqrt(t)+c/(2*sqrt(t)))
//	1/(p*(s-b))        exp(b*t)*erf(sqrt(b*t))/sqrt(b)
//
// (Debnath-Bhatta Table B-4), from which the other rational functions of p follow by partial fractions and by
// derivatives with respect to b and c. Every answer is transformed back by a quadrature at a sample point.

type inverseLaplaceRules struct{ s, t string }

const inverseLaplaceRulesMaxDepth = 6

// inverseLaplaceByRules is the inverse transform of parsed, or ok = false.
func inverseLaplaceByRules(parsed ast.Expr, transformVar, timeVar string) (InverseLaplaceResult, bool) {
	r := inverseLaplaceRules{s: transformVar, t: timeVar}
	res, ok := r.inverse(parsed, 0)
	if !ok {
		return InverseLaplaceResult{}, false
	}
	conditions, err := OpenConditions(txMergeConditions(timeVar, res.Conditions))
	if err != nil {
		return InverseLaplaceResult{}, false
	}
	return InverseLaplaceResult{Result: res.Result, Conditions: conditions}, true
}

// known is the inverse of e by the older routes, which cover the rational functions, or by the rules.
func (r inverseLaplaceRules) known(e ast.Expr, depth int) (TransformResult, bool) {
	if exprRationalInVariable(e, r.s) {
		if res, err := inverseLaplaceOlderRoutes(txText(e), r.s, r.t); err == nil {
			return TransformResult{Result: res.Result, Conditions: res.Conditions}, true
		}
		return TransformResult{}, false
	}
	return r.inverse(e, depth)
}

func (r inverseLaplaceRules) inverse(e ast.Expr, depth int) (TransformResult, bool) {
	if depth > inverseLaplaceRulesMaxDepth {
		return TransformResult{}, false
	}
	if res, ok := r.whole(e, depth); ok && !r.refuted(e, res) {
		return res, true
	}
	terms := dsolveAdditiveTermsAST(e)
	if len(terms) < 2 {
		return TransformResult{}, false
	}
	var parts, conditions []string
	for _, term := range terms {
		one, ok := r.known(term, depth+1)
		if !ok {
			return TransformResult{}, false
		}
		parts = append(parts, one.Result)
		conditions = append(conditions, one.Conditions...)
	}
	return TransformResult{Result: txSum(parts), Conditions: conditions}, true
}

// refuted compares the transform of the answer with e at a point far to the right.
func (r inverseLaplaceRules) refuted(e ast.Expr, res TransformResult) bool {
	point, ok := txPoint([]string{txText(e), res.Result}, res.Conditions, r.s, r.t)
	if !ok {
		return false
	}
	point[r.s] = "57/10"
	return txRefuted("exp(-"+r.s+"*"+r.t+")*("+res.Result+")", txText(e), r.t, "0", "oo", point)
}

func (r inverseLaplaceRules) whole(e ast.Expr, depth int) (TransformResult, bool) {
	p := readTxProduct(e, r.s)
	coefficient, power, slope := p.coef(), p.pow(), p.rate()
	if len(p.rest) == 1 && p.rest[0].power == "" && len(dsolveAdditiveTermsAST(p.rest[0].base)) > 1 && (power != "0" || slope != "0") {
		// A factor in front of a sum belongs to its terms.
		var terms []string
		for _, term := range dsolveAdditiveTermsAST(p.rest[0].base) {
			terms = append(terms, "("+coefficient+")*"+r.s+"^("+power+")*exp(("+slope+")*"+r.s+")*("+txText(term)+")")
		}
		if out, ok := r.product(p, power, depth); ok && slope == "0" {
			return r.scaled(out, coefficient), true
		}
		return r.inverse(txParse(strings.Join(terms, "+")), depth+1)
	}
	if slope != "0" {
		delay := txTidy("-(" + slope + ")")
		if condition, holds := txPositive(delay); !holds || condition != "" {
			return TransformResult{}, false // a delay of unknown sign is asked for by inverseLaplaceOlderRoutes
		}
		body := "(" + coefficient + ")*" + r.s + "^(" + power + ")*" + p.restText()
		out, ok := r.known(txParse(body), depth+1)
		if !ok {
			return TransformResult{}, false
		}
		later := txTidy(r.t + "-(" + delay + ")")
		out.Result = "heaviside(" + later + ")*(" + txSub(out.Result, r.t, later) + ")"
		return out, true
	}
	out, ok := r.product(p, power, depth)
	if !ok {
		return TransformResult{}, false
	}
	return r.scaled(out, coefficient), true
}

func (r inverseLaplaceRules) scaled(res TransformResult, coefficient string) TransformResult {
	if coefficient != "1" {
		res.Result = txTidy("("+coefficient+")*("+res.Result+")", r.t)
	}
	return res
}

// product is the inverse of s^power*rest.
func (r inverseLaplaceRules) product(p *txProduct, power string, depth int) (TransformResult, bool) {
	if len(p.rest) == 0 {
		return r.powerOfS(power)
	}
	for _, rule := range []func(*txProduct, string, int) (TransformResult, bool){
		r.logarithmicPower,
		r.quadraticPower, r.essentialExponential, r.shifted, r.ofSquareRoot, r.byDerivative,
	} {
		if out, ok := rule(p, power, depth); ok {
			return out, true
		}
	}
	return TransformResult{}, false
}

func (r inverseLaplaceRules) powerOfS(power string) (TransformResult, bool) {
	q := txTidy("-(" + power + ")")
	condition, holds := txPositive(q)
	if !holds {
		return TransformResult{}, false
	}
	exponent := txTidy("(" + q + ")-1")
	out := TransformResult{Result: TidyDisplayString(r.t + "^(" + exponent + ")/(" + txGamma(q) + ")")}
	if _, rational := evalNumericRatMust(q); rational {
		out.Result = txTidy(out.Result, r.t)
	}
	if condition != "" {
		out.Conditions = []string{condition}
	}
	return out, true
}

// logarithmicPower is the rule for log(s)/s^p, from the derivative of the transform of t^(p-1) with respect to p.
func (r inverseLaplaceRules) logarithmicPower(p *txProduct, power string, _ int) (TransformResult, bool) {
	if len(p.rest) != 1 || p.rest[0].power != "" {
		return TransformResult{}, false
	}
	call, ok := p.rest[0].base.(*ast.CallExpr)
	if !ok || call.Callee == nil || call.Callee.Name != "log" || len(call.Args) != 1 || txText(call.Args[0]) != r.s {
		return TransformResult{}, false
	}
	q := txTidy("-(" + power + ")")
	out, ok := r.powerOfS(power)
	if !ok {
		return TransformResult{}, false
	}
	psi := "Digamma(" + q + ")"
	if n, rational := evalNumericRatMust(q); rational && n.IsInt() && n.Num().Int64() < 40 {
		harmonic := new(big.Rat)
		for k := int64(1); k < n.Num().Int64(); k++ {
			harmonic.Add(harmonic, big.NewRat(1, k))
		}
		psi = "(" + formatRat(harmonic) + "-EulerGamma)" // DLMF 5.4.14
	}
	out.Result = txTidy("(" + out.Result + ")*(" + psi + "-log(" + r.t + "))")
	return out, true
}

// quadratic reads base as lead*((s-m)^2 + square).
func (r inverseLaplaceRules) quadratic(base ast.Expr) (lead, m, square string, ok bool) {
	dfTry(func() {
		v := newDfEnv()
		v.knowAssumptions()
		c, polynomial := v.polynomialIn(v.fromAST(base), r.s)
		if !polynomial || len(c) != 3 {
			return
		}
		lead = v.format(c[2])
		m = txTidy("-(" + v.format(c[1]) + ")/(2*(" + lead + "))")
		square = txTidy("(" + v.format(c[0]) + ")/(" + lead + ")-(" + m + ")^2")
		ok = true
	})
	return lead, m, square, ok
}

// quadraticPower is the rule for s^m*(s^2+...)^(-p), m = 0 or 1, with a p that is no integer, and for (sqrt(s^2+a^2)-s)^n/sqrt(s^2+a^2).
func (r inverseLaplaceRules) quadraticPower(p *txProduct, power string, _ int) (TransformResult, bool) {
	exponents := map[string]string{} // base -> exponent
	var bases []string
	var difference *txFactor
	for _, f := range p.rest {
		base, exponent := f.base, f.power
		if exponent == "" {
			exponent = "1"
		}
		if c, isCall := base.(*ast.CallExpr); isCall && c.Callee != nil && c.Callee.Name == "sqrt" && len(c.Args) == 1 {
			base, exponent = c.Args[0], txTidy("("+exponent+")/2")
		}
		if _, _, _, ok := r.quadratic(base); !ok {
			if difference != nil {
				return TransformResult{}, false
			}
			difference = &txFactor{base: f.base, power: exponent}
			continue
		}
		key := txTidy(txText(base))
		if _, seen := exponents[key]; !seen {
			bases = append(bases, key)
		}
		exponents[key] = txTidy(cmp.Or(exponents[key], "0") + "+(" + exponent + ")")
	}
	if len(bases) != 1 || power != "0" && power != "1" {
		return TransformResult{}, false
	}
	lead, m, square, _ := r.quadratic(txParse(bases[0]))
	q := txTidy("-(" + exponents[bases[0]] + ")")
	if number, rational := evalNumericRatMust(q); rational && number.IsInt() {
		return TransformResult{}, false
	}
	a, bessel, ok := squareOrMinus(square)
	if !ok || lead != "1" && txSign(lead) <= 0 {
		return TransformResult{}, false
	}
	front := "(" + lead + ")^(-(" + q + "))"
	if m != "0" {
		front += "*exp((" + m + ")*" + r.t + ")"
	}
	if difference != nil {
		// sqrt(s^2+a^2) - s, or s - sqrt(s^2-a^2), to the power n
		order, whole := evalNumericRatMust(difference.power)
		sign := "1"
		if !whole || !order.IsInt() || order.Sign() <= 0 || q != "1/2" || power != "0" || lead != "1" {
			return TransformResult{}, false
		}
		want := "sqrt(" + bases[0] + ")-(" + r.s + "-(" + m + "))"
		switch {
		case txIsZero("(" + txText(difference.base) + ")-(" + want + ")"):
		case txIsZero("(" + txText(difference.base) + ")+(" + want + ")"):
			sign = "(-1)^" + formatRat(order)
		default:
			return TransformResult{}, false
		}
		if bessel == "besseli" {
			sign = "(" + sign + ")*(-1)^" + formatRat(order)
		}
		n := formatRat(order)
		return TransformResult{Result: txTidy("("+sign+")*"+front+"*("+a+")^"+n+"*"+bessel+"("+n+",("+a+")*"+r.t+")", r.t)}, true
	}
	condition, holds := txPositive(q)
	if !holds {
		return TransformResult{}, false
	}
	var conditions []string
	if condition != "" {
		conditions = append(conditions, condition)
	}
	order := txTidy("(" + q + ")-1/2")
	body := front + "*" + bessel + "(" + order + ",(" + a + ")*" + r.t + ")"
	if order != "0" {
		body = "sqrt(pi)/(" + txGamma(q) + ")*(" + r.t + "/(2*(" + a + ")))^(" + order + ")*" + body
	}
	if power == "1" { // s*F belongs to f' when f(0) = 0
		if condition, holds = txPositive(order); !holds || condition != "" {
			return TransformResult{}, false
		}
		// t^o*J_o(a*t) and t^o*I_o(a*t) have the derivative a*t^o*J_(o-1)(a*t), a*t^o*I_(o-1)(a*t) (DLMF 10.6.6, 10.29.4)
		lower := txTidy("(" + order + ")-1")
		d := strings.Replace(body, bessel+"("+order+",", "("+a+")*"+bessel+"("+lower+",", 1)
		if m != "0" {
			d += "+(" + m + ")*(" + body + ")"
		}
		body = d
	}
	return TransformResult{Result: txTidy(body, r.t), Conditions: conditions}, true
}

// squareOrMinus writes square as a^2, for besselj, or as -a^2, for besseli.
func squareOrMinus(square string) (a, bessel string, ok bool) {
	if square == "0" {
		return "", "", false
	}
	root := func(u string) (string, bool) {
		w := txTidy("sqrt(" + u + ")")
		if inside, isAbs := txParse(w).(*ast.CallExpr); isAbs && inside.Callee != nil && inside.Callee.Name == "abs" && len(inside.Args) == 1 {
			return txText(inside.Args[0]), true // the functions of t below are even in a
		}
		return w, !strings.Contains(w, "sqrt(")
	}
	minus := txTidy("-(" + square + ")")
	switch r, rational := evalNumericRatMust(square); {
	case rational && r.Sign() > 0 || txSign(square) > 0:
		a, _ = root(square)
		return a, "besselj", true
	case rational || txSign(square) < 0:
		a, _ = root(minus)
		return a, "besseli", true
	}
	// (b-c)^2/4 and a^2 are squares whatever the sign of the root
	for i, u := range []string{square, minus} {
		if w, exact := perfectSquareRoot(u); exact {
			return w, []string{"besselj", "besseli"}[i], true
		}
	}
	return "", "", false
}

// perfectSquareRoot is w with w^2 = u, for a polynomial u in the parameters.
func perfectSquareRoot(u string) (string, bool) {
	e := txParse(u)
	if e == nil {
		return "", false
	}
	symbols, _, err := ExprSymbolsString(u)
	if err != nil || len(symbols) == 0 {
		return "", false
	}
	v := newDfEnv()
	var w string
	_, ok := dfTry(func() {
		c, polynomial := v.polynomialIn(v.fromAST(e), symbols[0])
		if !polynomial || len(c) != 3 {
			v.fail("not a quadratic")
		}
		lead, rational := evalNumericRatMust(v.format(c[2]))
		if !rational || lead.Sign() <= 0 {
			v.fail("no rational square")
		}
		root, exact := exactSqrtRat(lead)
		if !exact {
			v.fail("no rational square")
		}
		w = txTidy("(" + formatRat(root) + ")*(" + symbols[0] + "+(" + v.format(c[1]) + ")/(2*(" + formatRat(lead) + ")))")
	})
	return w, ok && txIsZero("("+w+")^2-("+u+")")
}

// essentialExponential is the rule for exp(-c/s)/s^p.
func (r inverseLaplaceRules) essentialExponential(p *txProduct, power string, _ int) (TransformResult, bool) {
	if len(p.rest) != 1 || p.rest[0].power != "" {
		return TransformResult{}, false
	}
	call, ok := p.rest[0].base.(*ast.CallExpr)
	if !ok || call.Callee == nil || call.Callee.Name != "exp" || len(call.Args) != 1 {
		return TransformResult{}, false
	}
	c := txTidy("-(" + txText(call.Args[0]) + ")*" + r.s)
	order := txTidy("-(" + power + ")-1")
	if containsVariable(txParse(c), r.s) {
		return TransformResult{}, false
	}
	holds, above := txPositive("(" + order + ")+1")
	if !above {
		return TransformResult{}, false
	}
	var conditions []string
	if holds != "" {
		conditions = append(conditions, holds)
	}
	bessel := "besselj"
	if r, rational := evalNumericRatMust(c); rational && r.Sign() < 0 || txSign(c) < 0 {
		bessel, c = "besseli", txTidy("-("+c+")")
	} else if condition, _ := txPositive(c); condition != "" {
		conditions = append(conditions, condition)
	}
	text := bessel + "(" + order + ",2*sqrt((" + c + ")*" + r.t + "))"
	if order != "0" {
		text = "(" + r.t + "/(" + c + "))^((" + order + ")/2)*" + text
	}
	return TransformResult{Result: txTidy(text, r.t), Conditions: conditions}, true
}

// shifted handles F(s+b) for the b of the first root or logarithm that has one.
func (r inverseLaplaceRules) shifted(p *txProduct, _ string, depth int) (TransformResult, bool) {
	shift := ""
	mapExprAST(txParse(p.restText()), func(n ast.Expr) ast.Expr {
		var inside ast.Expr
		switch e := n.(type) {
		case *ast.CallExpr:
			if e.Callee != nil && e.Callee.Name == "sqrt" && len(e.Args) == 1 {
				inside = e.Args[0]
			}
		case *ast.BinaryExpr:
			if q, ok := evalNumericRat(e.Right); e.Op == ast.BinaryPow && !containsVariable(e.Right, r.s) && (!ok || !q.IsInt()) {
				inside = e.Left
			}
		}
		if inside == nil || shift != "" {
			return n
		}
		if a, b, linear := affineExpr(inside, r.s); linear && !affineExprIsZero(a, r.s) && !affineExprIsZero(b, r.s) {
			shift = txTidy("(" + txText(b) + ")/(" + txText(a) + ")")
		}
		return n
	})
	if shift == "" {
		return TransformResult{}, false
	}
	moved := mapExprAST(txParse(txSub(p.wholeText(), r.s, r.s+"-("+shift+")")), func(n ast.Expr) ast.Expr {
		if s := r.collapsed(n); s != nil {
			return s
		}
		return n
	})
	out, ok := r.known(moved, depth+1)
	if !ok {
		return TransformResult{}, false
	}
	out.Result = txTidy("exp(-("+shift+")*"+r.t+")*("+out.Result+")", r.t)
	return out, true
}

// collapsed is the tidy form of a linear function of s, so that s-b+b is s; nil for anything else.
func (r inverseLaplaceRules) collapsed(n ast.Expr) ast.Expr {
	b, ok := n.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryAdd && b.Op != ast.BinarySub || !containsVariable(n, r.s) || !exprRationalInVariable(n, r.s) {
		return nil
	}
	return txParse(txTidy(txText(n)))
}

// byDerivative is f = -g/t for g the inverse of F'.
func (r inverseLaplaceRules) byDerivative(p *txProduct, _ string, depth int) (TransformResult, bool) {
	F := p.wholeText()
	if !holdsCall(txParse(F), func(c *ast.CallExpr) bool {
		if c.Callee == nil {
			return false
		}
		switch strings.ToLower(c.Callee.Name) {
		case "log", "ln", "arctan", "atan", "arccot", "acot", "arctanh", "atanh", "arcsin", "asin":
			return true
		}
		return false
	}) {
		return TransformResult{}, false
	}
	limit, err := LimitString(F, r.s, "oo")
	if err != nil || txInfinite(limit) || !txIsZero(limit) {
		return TransformResult{}, false
	}
	d, ok := txDiff(F, r.s, 1)
	if !ok {
		return TransformResult{}, false
	}
	g, ok := r.known(txParse(d), depth+1)
	if !ok {
		return TransformResult{}, false
	}
	return TransformResult{Result: txTidy("-("+g.Result+")/"+r.t, r.t), Conditions: g.Conditions}, true
}

// ofSquareRoot is the rule for R(sqrt(s))*exp(-c*sqrt(s)), R rational.
func (r inverseLaplaceRules) ofSquareRoot(p *txProduct, _ string, _ int) (TransformResult, bool) {
	const root = "rootofs"
	whole := p.wholeText()
	failed := false
	replaced := mapExprAST(txParse(whole), func(n ast.Expr) ast.Expr {
		switch e := n.(type) {
		case *ast.CallExpr:
			if e.Callee != nil && e.Callee.Name == "sqrt" && len(e.Args) == 1 && containsVariable(e.Args[0], root) {
				c := readTxProduct(e.Args[0], root) // the arguments are replaced already
				if len(c.rest) == 0 && c.rate() == "0" && c.pow() == "2" {
					return txParse("sqrt(" + c.coef() + ")*" + root)
				}
				failed = true
			}
		case *ast.BinaryExpr:
			if e.Op != ast.BinaryPow || !containsVariable(e.Left, root) {
				break
			}
			q, ok := evalNumericRat(e.Right)
			if ok && q.IsInt() {
				break
			}
			c := readTxProduct(e.Left, root)
			if !ok || !new(big.Rat).Mul(q, big.NewRat(2, 1)).IsInt() || len(c.rest) != 0 || c.rate() != "0" || c.pow() != "2" {
				failed = true
				break
			}
			return txParse("(" + c.coef() + ")^(" + formatRat(q) + ")*" + root + "^(" + formatRat(new(big.Rat).Mul(q, big.NewRat(2, 1))) + ")")
		case *ast.Symbol:
			if e.Name == r.s {
				return txParse(root + "^2")
			}
		}
		return n
	})
	if failed || replaced == nil {
		return TransformResult{}, false
	}
	q := readTxProduct(txParse(txTidyExponents(replaced)), root)
	slope := q.rate()
	rational := "(" + q.coef() + ")*" + root + "^(" + q.pow() + ")*" + q.restText()
	if !exprRationalInVariable(txParse(rational), root) {
		return TransformResult{}, false
	}
	if slope == "0" {
		return r.oddInRoot(rational, root)
	}
	c := txTidy("-(" + slope + ")")
	condition, holds := txPositive(c)
	if !holds {
		return TransformResult{}, false
	}
	out, ok := r.rootExponential(rational, root, c)
	if condition != "" {
		out.Conditions = append(out.Conditions, condition)
	}
	return out, ok
}

// txTidyExponents puts the exponents of exp in the normal form, so that a product is read as linear.
func txTidyExponents(e ast.Expr) string {
	return txText(mapExprAST(e, func(n ast.Expr) ast.Expr {
		if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && c.Callee.Name == "exp" && len(c.Args) == 1 {
			return ast.NewCall("exp", txParse(txTidy(txText(c.Args[0]))))
		}
		return n
	}))
}

// txPole is the principal part of a rational function at a point: coefficients[k-1]/(x-at)^k.
type txPole struct {
	at           string
	coefficients []string
}

// txPartialFractions is a rational function of x as a polynomial, lowest coefficient first, and principal parts at poles
// in Q(parameters). ok is false when a pole is not found there. unequal lists the poles taken to be different.
func txPartialFractions(text, x string) (polynomial []string, poles []txPole, unequal []string, ok bool) {
	e := txParse(text)
	if e == nil {
		return nil, nil, nil, false
	}
	type factor struct {
		at    string
		order int
	}
	var factors []factor
	numerator, lead := []string{}, []string{}
	add := func(at string, order int) {
		for i := range factors {
			if txIsZero("(" + factors[i].at + ")-(" + at + ")") {
				factors[i].order += order
				return
			}
		}
		factors = append(factors, factor{at, order})
	}
	p := readTxProduct(e, x)
	lead = append(lead, p.coef())
	if n, whole := evalNumericRatMust(p.pow()); !whole || !n.IsInt() || !n.Num().IsInt64() {
		return nil, nil, nil, false
	} else if k := int(n.Num().Int64()); k >= 0 {
		numerator = append(numerator, x+"^"+formatRat(n))
	} else {
		add("0", -k)
	}
	if p.rate() != "0" {
		return nil, nil, nil, false
	}
	var denominator func(base ast.Expr, order int) bool
	denominator = func(base ast.Expr, order int) bool {
		if a, b, linear := affineExpr(base, x); linear && !affineExprIsZero(a, x) {
			add(txTidy("-("+txText(b)+")/("+txText(a)+")"), order)
			lead = append(lead, "("+txText(a)+")^(-"+big.NewInt(int64(order)).String()+")")
			return true
		}
		factored, err := FactorString(txText(base), x)
		if err != nil {
			return false
		}
		q := readTxProduct(txParse(factored), x)
		if len(q.rest) == 0 && q.pow() == "0" || len(q.rest) == 1 && q.pow() == "0" && q.rest[0].power == "" {
			return false
		}
		lead = append(lead, "("+q.coef()+")^(-"+big.NewInt(int64(order)).String()+")")
		if n, _ := evalNumericRatMust(q.pow()); n != nil && n.Sign() > 0 {
			add("0", order*int(n.Num().Int64()))
		}
		for _, f := range q.rest {
			k := 1
			if f.power != "" {
				n, whole := evalNumericRatMust(f.power)
				if !whole || !n.IsInt() || n.Sign() <= 0 {
					return false
				}
				k = int(n.Num().Int64())
			}
			if a, _, linear := affineExpr(f.base, x); !linear || affineExprIsZero(a, x) || !denominator(f.base, k*order) {
				return false
			}
		}
		return true
	}
	for _, f := range p.rest {
		k := big.NewRat(1, 1)
		if f.power != "" {
			n, whole := evalNumericRatMust(f.power)
			if !whole || !n.IsInt() || !n.Num().IsInt64() {
				return nil, nil, nil, false
			}
			k = n
		}
		if k.Sign() > 0 {
			numerator = append(numerator, "("+txText(f.base)+")^"+formatRat(k))
		} else if !denominator(f.base, int(-k.Num().Int64())) {
			return nil, nil, nil, false
		}
	}
	top := "(" + strings.Join(append(lead, numerator...), ")*(") + ")"
	for i, f := range factors {
		rest := top
		for j, other := range factors {
			if i != j {
				rest += "/(" + x + "-(" + other.at + "))^" + big.NewInt(int64(other.order)).String()
				if j > i {
					if d := txTidy("(" + f.at + ")-(" + other.at + ")"); !txIsNumber(d) {
						unequal = append(unequal, txUnequal(f.at, other.at))
					}
				}
			}
		}
		pole := txPole{at: f.at, coefficients: make([]string, f.order)}
		derivative, factorial := txTidy(rest), big.NewRat(1, 1)
		for k := f.order; k >= 1; k-- {
			pole.coefficients[k-1] = txTidy("(" + txSub(derivative, x, f.at) + ")/" + formatRat(factorial))
			if k > 1 {
				var good bool
				if derivative, good = txDiff(derivative, x, 1); !good {
					return nil, nil, nil, false
				}
				factorial.Mul(factorial, big.NewRat(int64(f.order-k+1), 1))
			}
		}
		poles = append(poles, pole)
	}
	// The rest is a polynomial, whose coefficients are read off a common denominator.
	left := text
	for _, pole := range poles {
		for k, c := range pole.coefficients {
			left += "-(" + c + ")/(" + x + "-(" + pole.at + "))^" + big.NewInt(int64(k+1)).String()
		}
	}
	remainder, err := NormalString(left, x)
	if err != nil {
		return nil, nil, nil, false
	}
	dfTry(func() {
		v := newDfEnv()
		c, isPolynomial := v.polynomialIn(v.fromAST(txParse(remainder)), x)
		if !isPolynomial {
			return
		}
		for _, one := range c {
			polynomial = append(polynomial, v.format(one))
		}
		ok = true
	})
	return polynomial, poles, unequal, ok
}

// txUnequal is a != b, with a single symbol on the left where b or a is 0.
func txUnequal(a, b string) string {
	if a == "0" {
		a, b = b, a
	}
	if minus, ok := strings.CutPrefix(a, "-"); ok && b == "0" && isStandaloneIdentifier(minus) {
		a = minus
	}
	return a + " != " + b
}

func txIsNumber(text string) bool {
	_, rational := evalNumericRatMust(text)
	return rational
}

// rootExponential is the inverse of rational(p)*exp(-c*p), p = sqrt(s), c > 0.
func (r inverseLaplaceRules) rootExponential(rational, root, c string) (TransformResult, bool) {
	polynomial, poles, unequal, ok := txPartialFractions(rational, root)
	if !ok {
		return TransformResult{}, false
	}
	const cName, bName = "expslope", "poleshift"
	t := r.t
	var parts []string
	add := func(coefficient, text string) {
		if coefficient != "0" {
			parts = append(parts, "("+coefficient+")*("+text+")")
		}
	}
	// p^k*exp(-c*p) is (-d/dc)^k exp(-c*p).
	heat := cName + "*exp(-" + cName + "^2/(4*" + t + "))/(2*sqrt(pi)*" + t + "^(3/2))"
	for k, coefficient := range polynomial {
		if coefficient == "0" {
			continue
		}
		d, good := txDiff(heat, cName, k)
		if !good {
			return TransformResult{}, false
		}
		if k%2 == 1 {
			d = "-(" + d + ")"
		}
		add(coefficient, txSub(d, cName, c))
	}
	// exp(-c*p)/(p+b)^k is (-1)^(k-1)/(k-1)! (d/db)^(k-1) of the case k = 1.
	simple := "exp(-(" + c + ")^2/(4*" + t + "))/sqrt(pi*" + t + ")-" + bName + "*exp(" + bName + "*(" + c + ")+" + bName + "^2*" + t +
		")*erfc(" + bName + "*sqrt(" + t + ")+(" + c + ")/(2*sqrt(" + t + ")))"
	for _, pole := range poles {
		d, factorial := simple, big.NewRat(1, 1)
		for k, coefficient := range pole.coefficients {
			if k > 0 {
				var good bool
				if d, good = txDiff(d, bName, 1); !good {
					return TransformResult{}, false
				}
				factorial.Quo(factorial, big.NewRat(int64(-k), 1))
			}
			add("("+coefficient+")*("+formatRat(factorial)+")", txSub(d, bName, "-("+pole.at+")"))
		}
	}
	return TransformResult{Result: txErfc(txTidy(strings.Join(parts, "+"), t)), Conditions: unequal}, true
}

// oddInRoot is the inverse of a rational function of p = sqrt(s), as A(s) + C(s)/sqrt(s).
func (r inverseLaplaceRules) oddInRoot(rational, root string) (TransformResult, bool) {
	mirrored := txSub(rational, root, "-"+root)
	half := func(sign, factor string) (string, bool) {
		text, err := NormalString("("+factor+")*(("+rational+")"+sign+"("+mirrored+"))/2", root)
		if err != nil {
			return "", false
		}
		return r.evenInRoot(text, root)
	}
	even, ok := half("+", "1")
	if !ok {
		return TransformResult{}, false
	}
	odd, ok := half("-", root)
	if !ok {
		return TransformResult{}, false
	}
	var parts, conditions []string
	if !txIsZero(even) {
		out, found := r.known(txParse(even), inverseLaplaceRulesMaxDepth)
		if !found {
			return TransformResult{}, false
		}
		parts, conditions = append(parts, out.Result), append(conditions, out.Conditions...)
	}
	polynomial, poles, unequal, ok := txPartialFractions(odd, r.s)
	if !ok || len(polynomial) > 1 {
		return TransformResult{}, false
	}
	conditions = append(conditions, unequal...)
	t := r.t
	if len(polynomial) == 1 && polynomial[0] != "0" {
		parts = append(parts, "("+polynomial[0]+")/sqrt(pi*"+t+")")
	}
	const bName = "poleshift"
	for _, pole := range poles {
		if pole.at == "0" {
			for k, coefficient := range pole.coefficients {
				if one, found := r.powerOfS("-" + formatRat(big.NewRat(int64(2*k+3), 2))); found && coefficient != "0" {
					parts = append(parts, "("+coefficient+")*("+one.Result+")")
				}
			}
			continue
		}
		at, sign := pole.at, int64(1)
		text := "exp(" + bName + "*" + t + ")*erf(sqrt(" + bName + ")*sqrt(" + t + "))/sqrt(" + bName + ")"
		if q, isNumber := evalNumericRatMust(at); isNumber && q.Sign() < 0 || txSign(at) < 0 {
			at, sign = txTidy("-("+at+")"), -1
			text = "exp(-" + bName + "*" + t + ")*erfi(sqrt(" + bName + ")*sqrt(" + t + "))/sqrt(" + bName + ")"
		}
		factorial := big.NewRat(1, 1)
		for k, coefficient := range pole.coefficients {
			if k > 0 {
				var good bool
				if text, good = txDiff(text, bName, 1); !good {
					return TransformResult{}, false
				}
				factorial.Quo(factorial, big.NewRat(sign*int64(k), 1))
			}
			if coefficient != "0" {
				parts = append(parts, "("+coefficient+")*("+formatRat(factorial)+")*("+txSub(text, bName, at)+")")
			}
		}
	}
	if len(parts) == 0 {
		return TransformResult{}, false
	}
	return TransformResult{Result: txTidy(strings.Join(parts, "+"), t), Conditions: conditions}, true
}

// evenInRoot writes an even rational function of root as a function of s = root^2.
func (r inverseLaplaceRules) evenInRoot(text, root string) (string, bool) {
	num, den, ok := asNumeratorDenominator(txParse(text))
	if !ok {
		num, den = txParse(text), oneExprAST()
	}
	read := func(e ast.Expr) (even, odd string, ok bool) {
		dfTry(func() {
			v := newDfEnv()
			c, polynomial := v.polynomialIn(v.fromAST(e), root)
			if !polynomial {
				return
			}
			parts := [2][]string{{"0"}, {"0"}}
			for k, one := range c {
				if !one.isZero() {
					parts[k%2] = append(parts[k%2], "("+v.format(one)+")*"+r.s+"^"+big.NewInt(int64(k/2)).String())
				}
			}
			even, odd, ok = txTidy(strings.Join(parts[0], "+")), txTidy(strings.Join(parts[1], "+")), true
		})
		return even, odd, ok
	}
	numEven, numOdd, ok := read(num)
	if !ok {
		return "", false
	}
	denEven, denOdd, ok := read(den)
	switch {
	case !ok:
		return "", false
	case numOdd == "0" && denOdd == "0":
		return "(" + numEven + ")/(" + denEven + ")", true
	case numEven == "0" && denEven == "0":
		return "(" + numOdd + ")/(" + denOdd + ")", true
	}
	return "", false
}
