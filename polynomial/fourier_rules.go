package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"

	"ferratica/ast"
)

// Fourier transforms beyond the tables of fourier_transform.go, by rules and by the integral itself, in the
// convention F(w) = integral of f(t)*exp(-i*w*t) over the real line:
//
//	exp(i*b*t)*f(t)            F(w-b), and so a sine or a cosine as a factor
//	t^n*f(t)                   i^n*F^(n)(w)
//	exp(-a*t^2+b*t)            sqrt(pi/a)*exp((b-i*w)^2/(4*a)), a > 0
//	heaviside(t)*g(t)          the Laplace transform of g at i*w, when g decays exponentially
//	sech(a*t)                  pi/a*sech(pi*w/(2*a)), a > 0; sech(a*t)^2 and t/sinh(a*t) are like it
//	                           (residues on the strip 0 < Im t < pi/a)
//	1/(t-c)^k                  -i*pi*sign(w)*(-i*w)^(k-1)/(k-1)!*exp(-i*c*w), as a finite part
//	F known, f(t) = F(t)       2*pi*f(-w): each direction uses what the other knows
//
// A real f without a rule goes to the integrals C and S of f(t)*cos(w*t) and f(t)*sin(w*t) for w > 0: C is even
// in w and S is odd, so that F(w) = C(abs(w)) - i*sign(w)*S(abs(w)). For a rational f without real poles those
// are found by residues (definite_residues.go).
//
// Finite parts are only used inside a sum: they are linear, and agree with a function that is bounded at the
// points where the terms are not. That is verified for the whole function. An odd function such as 1/t, whose
// integral exists as a principal value at 0, says so in its note.

// FourierWithConditions is FourierString, with the conditions and the note of an answer that the rules of this file found.
func FourierWithConditions(expr, timeVar, freqVar string) (TransformResult, error) {
	out, err := fourierTables(expr, timeVar, freqVar)
	if err == nil {
		return TransformResult{Result: out}, nil
	}
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	freqVar, nameErr := transformOutputVariable("fourier", "frequency variable", freqVar, "w", timeVar, expr)
	if nameErr != nil {
		return TransformResult{}, nameErr
	}
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr != nil {
		return TransformResult{}, parseErr
	}
	return fourierByRules(parsed, timeVar, freqVar, err)
}

// InverseFourierWithConditions is InverseFourierMethodString in the same way.
func InverseFourierWithConditions(expr, freqVar, timeVar, method string) (TransformResult, error) {
	out, err := inverseFourierTables(expr, freqVar, timeVar, method)
	if err == nil {
		return TransformResult{Result: out}, nil
	}
	freqVar = normalizeStandaloneVariable(freqVar, "w")
	timeVar, nameErr := transformOutputVariable("inverse_fourier", "time variable", timeVar, "t", freqVar, expr)
	if nameErr != nil {
		return TransformResult{}, nameErr
	}
	parsed, parseErr := parseStandaloneExpr(expr)
	if parseErr != nil {
		return TransformResult{}, parseErr
	}
	switch strings.ToLower(strings.TrimSpace(method)) {
	case "", "auto":
	case "residue":
		return TransformResult{}, declineCommand("%s", err.Error())
	default:
		return TransformResult{}, err
	}
	res, err := fourierByRules(parsed, freqVar, timeVar, err)
	if err != nil {
		return res, err
	}
	res.Result = txComplexTidy("(" + txSub(res.Result, timeVar, "-"+timeVar) + ")/(2*pi)")
	res.Result = evenAbs(res.Result, timeVar)
	return res, nil
}

func fourierByRules(parsed ast.Expr, timeVar, freqVar string, declined error) (TransformResult, error) {
	if holdsCases(parsed) {
		return TransformResult{}, declineCommand("%s", declined.Error())
	}
	r := &fourierRules{t: timeVar, w: freqVar}
	res, ok := r.transform(parsed, 0)
	if !ok || !r.bounded(parsed) || r.refuted(parsed, res) {
		// The terms alone may diverge: 1/t in (1-exp(-t^2))/t.
		r = &fourierRules{t: timeVar, w: freqVar}
		if res, ok = r.byIntegral(txText(parsed)); !ok || r.refuted(parsed, res) {
			return TransformResult{}, declineCommand("%s", declined.Error())
		}
	}
	conditions, err := OpenConditions(txMergeConditions(freqVar, res.Conditions))
	if err != nil {
		return TransformResult{}, err
	}
	res.Conditions = conditions
	res.Result = strings.ReplaceAll(res.Result, "(0+1i)", "i")
	switch {
	case r.principal:
		res.Note = "the integral is a principal value at " + timeVar + " = 0"
	case r.jumps(res):
		res.Note = "the function is not absolutely integrable: the transform holds in the sense of L^2, and its value at a jump is a convention"
	}
	return res, nil
}

// jumps reports a transform with a jump. That of an absolutely integrable function is continuous.
func (r *fourierRules) jumps(res TransformResult) bool {
	point, ok := txPoint([]string{res.Result}, res.Conditions, r.w)
	if !ok {
		return false
	}
	found := false
	mapExprAST(txParse(res.Result), func(n ast.Expr) ast.Expr {
		c, isCall := n.(*ast.CallExpr)
		if !isCall || found || c.Callee == nil || len(c.Args) != 1 || !isSignCallName(c.Callee.Name) && !laplaceStepCallName(c.Callee.Name) {
			return n
		}
		a, b, linear := affineExpr(c.Args[0], r.w)
		if !linear || affineExprIsZero(a, r.w) {
			return n
		}
		at := "-(" + txText(b) + ")/(" + txText(a) + ")"
		var sides [2]complex128
		for i, step := range []string{"-1/10000000", "+1/10000000"} {
			point[r.w] = "(" + at + ")" + step
			value, ok := txValue(res.Result, point)
			if !ok {
				return n
			}
			sides[i] = value
		}
		found = cmplx.Abs(sides[0]-sides[1]) > fourierRulesTolerance
		return n
	})
	return found
}

type fourierRules struct {
	t, w string
	// poles are the real points where a finite part was taken.
	poles []string
	// principal is set when the integral itself is a principal value at 0.
	principal bool
}

const (
	fourierRulesMaxDepth  = 7
	fourierRulesTolerance = 1e-5 // of a value against a quadrature over the line
)

func (r *fourierRules) bounded(e ast.Expr) bool {
	for _, c := range r.poles {
		for _, side := range []string{"+", "-"} {
			limit, err := LimitString(txText(e), r.t, c, side)
			if err != nil || txInfinite(limit) {
				return false
			}
			point, ok := txPoint([]string{limit}, nil)
			if !ok {
				return false
			}
			if _, finite := txValue(limit, point); !finite {
				return false
			}
		}
	}
	return true
}

func (r *fourierRules) refuted(e ast.Expr, res TransformResult) bool {
	function := txText(e)
	if txHoldsImaginary(e) {
		return false
	}
	point, ok := txPoint([]string{res.Result, function}, res.Conditions, r.t, r.w)
	if !ok {
		return false
	}
	for _, w := range []string{"6/5", "-7/10"} {
		point[r.w] = w
		value, ok := txValue(res.Result, point)
		if !ok {
			return false
		}
		for i, wave := range []string{"cos", "sin"} {
			want, ok := txQuadrature("("+function+")*"+wave+"("+r.w+"*"+r.t+")", r.t, "-oo", "oo", point)
			if !ok {
				return false
			}
			got := real(value)
			if i == 1 {
				got = -imag(value)
			}
			if math.Abs(got-want) > fourierRulesTolerance*(1+math.Abs(want)) {
				return true
			}
		}
	}
	return false
}

// txHoldsImaginary reports an i in e.
func txHoldsImaginary(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		switch c := n.(type) {
		case *ast.Symbol:
			found = found || c.Name == "i" || c.Name == "I" || c.Name == imaginaryName
		case *ast.ComplexLiteral:
			found = true
		}
		return n
	})
	return found
}

// imaginaryName stands for i in the normal form of the definite integrator, which has real numbers only.
const imaginaryName = "imaginaryunit"

// txNameImaginary writes i as the symbol imaginaryName and, with waves, exp(a+i*b) as exp(a)*(cos(b)+i*sin(b)).
func txNameImaginary(e ast.Expr, waves bool) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		switch c := n.(type) {
		case *ast.Symbol:
			if c.Name == "i" || c.Name == "I" {
				return ast.NewVariable(imaginaryName)
			}
		case *ast.ComplexLiteral:
			if c.Real.Sign() == 0 && c.Imag.Cmp(big.NewFloat(1)) == 0 {
				return ast.NewVariable(imaginaryName)
			}
		case *ast.CallExpr:
			if c.Callee == nil || c.Callee.Name != "exp" || len(c.Args) != 1 || !containsVariable(c.Args[0], imaginaryName) {
				return n
			}
			re, im, ok := txUnitParts(c.Args[0])
			switch {
			case !ok:
				return n
			case waves:
				return txParse("exp(" + re + ")*(cos(" + im + ")+" + imaginaryName + "*sin(" + im + "))")
			case re == "0":
				return txParse("exp(" + imaginaryName + "*(" + im + "))")
			}
			return txParse("exp(" + re + ")*exp(" + imaginaryName + "*(" + im + "))")
		}
		return n
	})
}

// txUnitParts splits e, a polynomial in imaginaryName, as re + i*im.
func txUnitParts(e ast.Expr) (re, im string, ok bool) {
	dfTry(func() {
		v := newDfEnv()
		c, polynomial := v.polynomialIn(v.fromAST(e), imaginaryName)
		if !polynomial {
			return
		}
		parts := [4][]string{}
		for k, one := range c {
			if one.isZero() {
				continue
			}
			text := v.format(one)
			if strings.Contains(text, imaginaryName) {
				return
			}
			parts[k%4] = append(parts[k%4], "("+text+")")
		}
		part := func(plus, minus []string) string {
			text := "0"
			if len(plus) > 0 {
				text = strings.Join(plus, "+")
			}
			if len(minus) > 0 {
				text += "-(" + strings.Join(minus, "+") + ")"
			}
			return txTidy(text)
		}
		re, im, ok = part(parts[0], parts[2]), part(parts[1], parts[3]), true
	})
	return re, im, ok
}

// txRealImaginary splits text, linear in i, as re + i*im.
func txRealImaginary(text string) (re, im string, ok bool) {
	e := txParse(text)
	if e == nil {
		return "", "", false
	}
	return txUnitParts(txNameImaginary(e, false))
}

// txComplexTidy is txTidy for text with i: a real or an imaginary function where text is one, and otherwise text with
// its powers of i done.
func txComplexTidy(text string, positive ...string) string {
	e := txParse(text)
	if e == nil || !txHoldsImaginary(e) {
		return txTidy(text, positive...)
	}
	if re, im, ok := txUnitParts(txNameImaginary(e, true)); ok && (re == "0" || im == "0") {
		if im == "0" {
			return txTidy(re, positive...)
		}
		return txTimesImaginary(im)
	}
	named := txNameImaginary(e, false)
	if re, im, ok := txUnitParts(named); ok {
		if re == "0" {
			return txTimesImaginary(im)
		}
		return txSum([]string{re, txTimesImaginary(im)})
	}
	return txUnnamed(txTidy(txText(named)))
}

func txUnnamed(text string) string { return strings.ReplaceAll(text, imaginaryName, "i") }

// txTimesImaginary is i*text.
func txTimesImaginary(text string) string {
	switch rest, minus := strings.CutPrefix(text, "-"); {
	case text == "0":
		return "0"
	case len(dsolveAdditiveTerms(text)) > 1:
		return "i*(" + text + ")"
	case minus && rest == "1":
		return "-i"
	case minus:
		return "-" + txTimesImaginary(rest)
	case text == "1":
		return "i"
	}
	if number, rest, ok := strings.Cut(text, "*"); ok && txIsNumber(number) {
		return number + "*i*" + rest
	}
	return "i*" + text
}

// transform is the transform of e as a distribution (see r.poles).
func (r *fourierRules) transform(e ast.Expr, depth int) (TransformResult, bool) {
	if depth > fourierRulesMaxDepth || e == nil {
		return TransformResult{}, false
	}
	if terms := dsolveAdditiveTermsAST(e); len(terms) > 1 {
		var parts, conditions []string
		for _, term := range terms {
			one, ok := r.transform(term, depth+1)
			if !ok {
				return r.byIntegral(txText(e))
			}
			parts, conditions = append(parts, one.Result), append(conditions, one.Conditions...)
		}
		return TransformResult{Result: txSum(parts), Conditions: conditions}, true
	}
	p := readTxProduct(e, r.t)
	coefficient, slope := p.coef(), p.rate()
	if q, whole := evalNumericRatMust(p.pow()); !whole || !q.IsInt() {
		return TransformResult{}, false // the product was read for t > 0
	}
	re, im, ok := txRealImaginary(slope)
	if !ok {
		return TransformResult{}, false
	}
	if im != "0" || coefficient != "1" {
		rest := p.wholeText()
		if re != "0" {
			rest += "*exp((" + re + ")*" + r.t + ")"
		}
		out, ok := r.transform(txParse(rest), depth+1)
		if !ok {
			return TransformResult{}, false
		}
		out.Result = "(" + coefficient + ")*(" + txSub(out.Result, r.w, r.w+"-("+im+")") + ")"
		out.Result = txComplexTidy(out.Result)
		return out, true
	}
	if p.wholeText() == "1" && re == "0" {
		return TransformResult{Result: "2*pi*dirac(" + r.w + ")"}, true
	}
	for _, rule := range []func(*txProduct, string, int) (TransformResult, bool){
		r.causal, r.sum, r.modulated, r.rational, r.gaussian, r.hyperbolic, r.tables, r.timesPower,
	} {
		if out, ok := rule(p, re, depth); ok {
			return out, true
		}
	}
	return r.byIntegral(txText(e))
}

// causal is the rule for heaviside(t)*g(t).
func (r *fourierRules) causal(p *txProduct, slope string, _ int) (TransformResult, bool) {
	at := slices.IndexFunc(p.rest, func(f txFactor) bool {
		c, ok := f.base.(*ast.CallExpr)
		return ok && c.Callee != nil && len(c.Args) == 1 && laplaceStepCallName(c.Callee.Name) && f.power == "" && txIsZero(txText(c.Args[0])+"-"+r.t)
	})
	if at < 0 {
		return TransformResult{}, false
	}
	rest := *p
	rest.rest = slices.Delete(slices.Clone(p.rest), at, at+1)
	g := rest.wholeText()
	if slope != "0" {
		g += "*exp((" + slope + ")*" + r.t + ")"
	}
	rates, ok := exponentialRates(txParse(g), r.t)
	if !ok {
		return TransformResult{}, false
	}
	var conditions []string
	for _, rate := range rates {
		condition, holds := txPositive("-(" + rate + ")")
		if !holds {
			return TransformResult{}, false
		}
		if condition != "" {
			conditions = append(conditions, condition)
		}
	}
	const s = "laplacevariable"
	out, ok := laplaceRules{t: r.t, s: s}.known(txParse(g), 0)
	if !ok {
		return TransformResult{}, false
	}
	for _, c := range out.Conditions {
		if !strings.HasPrefix(c, s+" > ") {
			conditions = append(conditions, c)
		}
	}
	return TransformResult{Result: txComplexTidy(txSub(out.Result, s, "i*"+r.w)), Conditions: conditions}, true
}

// sum multiplies out one factor that is a sum with a sine, a cosine or an exponential in it.
func (r *fourierRules) sum(p *txProduct, slope string, depth int) (TransformResult, bool) {
	for i, f := range p.rest {
		terms := dsolveAdditiveTermsAST(f.base)
		if len(terms) < 2 {
			continue
		}
		base := f.base
		if f.power != "" {
			n, whole := evalNumericRatMust(f.power)
			if !whole || !n.IsInt() || n.Sign() < 0 || n.Cmp(big.NewRat(6, 1)) > 0 {
				continue
			}
			expanded, err := ExpandString("("+txText(base)+")^"+formatRat(n), r.t)
			if err != nil {
				continue
			}
			if terms = dsolveAdditiveTermsAST(txParse(expanded)); len(terms) < 2 {
				continue
			}
		}
		if exprRationalInVariable(base, r.t) && len(p.rest) == 1 && slope == "0" {
			continue // a rational function
		}
		others := *p
		others.rest = slices.Delete(slices.Clone(p.rest), i, i+1)
		front := others.wholeText()
		if slope != "0" {
			front += "*exp((" + slope + ")*" + r.t + ")"
		}
		parts := make([]string, len(terms))
		for j, term := range terms {
			parts[j] = "(" + txText(term) + ")*" + front
		}
		return r.transform(txParse(strings.Join(parts, "+")), depth+1)
	}
	return TransformResult{}, false
}

// modulated takes a sine or a cosine of a linear function out of the product.
func (r *fourierRules) modulated(p *txProduct, slope string, depth int) (TransformResult, bool) {
	for i, f := range p.rest {
		call, ok := f.base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || call.Callee.Name != "sin" && call.Callee.Name != "cos" {
			continue
		}
		n := big.NewRat(1, 1)
		if f.power != "" {
			var whole bool
			if n, whole = evalNumericRatMust(f.power); !whole || !n.IsInt() || n.Sign() <= 0 || n.Cmp(big.NewRat(8, 1)) > 0 {
				continue
			}
		}
		b, c, linear := affineExpr(call.Args[0], r.t)
		if !linear || txHoldsImaginary(call.Args[0]) {
			continue
		}
		others := *p
		others.rest = slices.Clone(p.rest)
		if n.Cmp(big.NewRat(1, 1)) == 0 {
			others.rest = slices.Delete(others.rest, i, i+1)
		} else {
			others.rest[i].power = formatRat(n.Sub(n, big.NewRat(1, 1)))
		}
		rest := others.wholeText()
		if slope != "0" {
			rest += "*exp((" + slope + ")*" + r.t + ")"
		}
		out, ok := r.transform(txParse(rest), depth+1)
		if !ok {
			return TransformResult{}, false
		}
		up := txSub(out.Result, r.w, r.w+"-("+txText(b)+")")
		down := txSub(out.Result, r.w, r.w+"+("+txText(b)+")")
		phase := txText(c)
		text := "exp(i*(" + phase + "))*(" + up + ")+exp(-i*(" + phase + "))*(" + down + ")"
		front := "1/2"
		if call.Callee.Name == "sin" {
			text = "exp(i*(" + phase + "))*(" + up + ")-exp(-i*(" + phase + "))*(" + down + ")"
			front = "-i/2"
		}
		tidy := txComplexTidy("(" + front + ")*(" + text + ")")
		if plain := TidyDisplayString("(" + up + "+" + down + ")/2"); call.Callee.Name == "cos" && phase == "0" && len(plain) < len(tidy) {
			tidy = plain
		}
		out.Result = tidy
		return out, true
	}
	return TransformResult{}, false
}

// rational is the rule for a rational function of negative degree: finite parts at the real poles when all poles are
// real, and the integral when none is.
func (r *fourierRules) rational(p *txProduct, slope string, depth int) (TransformResult, bool) {
	text := p.wholeText()
	if slope != "0" || !exprRationalInVariable(txParse(text), r.t) {
		return TransformResult{}, false
	}
	if len(p.rest) == 1 && p.pow() == "0" {
		if _, center, _, quadratic := (inverseLaplaceRules{s: r.t}).quadratic(p.rest[0].base); quadratic && center != "0" && !txHoldsImaginary(txParse(center)) {
			if out, ok := r.transform(txParse(txCompleteSquare(p, center)), depth+1); ok {
				out.Result = txComplexTidy("exp(-i*(" + center + ")*" + r.w + ")*(" + out.Result + ")")
				return out, true
			}
			return TransformResult{}, false
		}
	}
	polynomial, poles, unequal, ok := txPartialFractions(text, r.t)
	if !ok || len(poles) == 0 || slices.ContainsFunc(polynomial, func(c string) bool { return c != "0" }) {
		return TransformResult{}, false
	}
	var parts []string
	for _, pole := range poles {
		if txHoldsImaginary(txParse(pole.at)) {
			return TransformResult{}, false
		}
		r.poles = append(r.poles, pole.at)
		factorial := big.NewRat(1, 1)
		for k, coefficient := range pole.coefficients {
			if k > 0 {
				factorial.Quo(factorial, big.NewRat(int64(k), 1))
			}
			if coefficient != "0" {
				parts = append(parts, "("+coefficient+")*("+formatRat(factorial)+")*(-i*pi)*sign("+r.w+")*(-i*"+r.w+")^"+big.NewInt(int64(k)).String()+
					"*exp(-i*("+pole.at+")*"+r.w+")")
			}
		}
	}
	return TransformResult{Result: txComplexTidy(strings.Join(parts, "+")), Conditions: unequal}, true
}

// txCompleteSquare is the only factor of p, a power of a quadratic, with its center moved to 0.
func txCompleteSquare(p *txProduct, center string) string {
	moved := "(" + txTidy(txSub(txText(p.rest[0].base), p.variable, p.variable+"+("+center+")")) + ")"
	if p.rest[0].power != "" {
		moved += "^(" + p.rest[0].power + ")"
	}
	return moved
}

func (r *fourierRules) gaussian(p *txProduct, slope string, _ int) (TransformResult, bool) {
	if len(p.rest) != 1 || p.pow() != "0" || p.rest[0].power != "" {
		return TransformResult{}, false
	}
	call, ok := p.rest[0].base.(*ast.CallExpr)
	if !ok || call.Callee == nil || call.Callee.Name != "exp" || len(call.Args) != 1 {
		return TransformResult{}, false
	}
	var c []string
	dfTry(func() {
		v := newDfEnv()
		if coefficients, polynomial := v.polynomialIn(v.fromAST(call.Args[0]), r.t); polynomial && len(coefficients) == 3 {
			for _, one := range coefficients {
				c = append(c, v.format(one))
			}
		}
	})
	if len(c) != 3 || txHoldsImaginary(txParse(c[2])) {
		return TransformResult{}, false
	}
	a := txTidy("-(" + c[2] + ")")
	condition, holds := txPositive(a)
	if !holds {
		return TransformResult{}, false
	}
	b := txTidy("(" + c[1] + ")+(" + slope + ")")
	text := "sqrt(pi/(" + a + "))*exp((" + c[0] + ")+((" + b + ")-i*" + r.w + ")^2/(4*(" + a + ")))"
	out := TransformResult{Result: txComplexTidy(text, a)}
	if condition != "" {
		out.Conditions = []string{condition}
	}
	return out, true
}

// hyperbolic is the rule for sech(a*t), sech(a*t)^2 and t/sinh(a*t), also written with cosh and csch.
func (r *fourierRules) hyperbolic(p *txProduct, slope string, _ int) (TransformResult, bool) {
	if len(p.rest) != 1 || slope != "0" {
		return TransformResult{}, false
	}
	call, ok := p.rest[0].base.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return TransformResult{}, false
	}
	n := big.NewRat(1, 1)
	if q := p.rest[0].power; q != "" {
		if n, ok = evalNumericRatMust(q); !ok {
			return TransformResult{}, false
		}
	}
	name := call.Callee.Name
	switch name {
	case "cosh", "sinh":
		n = new(big.Rat).Neg(n)
	case "sech":
		name = "cosh"
	case "csch":
		name = "sinh"
	default:
		return TransformResult{}, false
	}
	slopeAST, offset, linear := affineExpr(call.Args[0], r.t)
	if !linear || !affineExprIsZero(offset, r.t) || txHoldsImaginary(slopeAST) {
		return TransformResult{}, false
	}
	a := txTidy(txText(slopeAST))
	kind := name + p.pow() + "/" + formatRat(n)
	text := map[string]string{
		"cosh0/1": "pi/(A)*sech(pi*W/(2*(A)))",
		"cosh0/2": "pi*W/((A)^2*sinh(pi*W/(2*(A))))",
		"sinh1/1": "pi^2/(2*(A)^2)*sech(pi*W/(2*(A)))^2",
	}[kind]
	if text == "" {
		return TransformResult{}, false
	}
	condition, holds := txPositive(a)
	if !holds {
		return TransformResult{}, false
	}
	out := TransformResult{Result: TidyDisplayString(strings.NewReplacer("(A)", "("+a+")", "W", r.w).Replace(text))}
	if txIsNumber(a) {
		out.Result = txTidy(out.Result)
	}
	if condition != "" {
		out.Conditions = []string{condition}
	}
	return out, true
}

// tables asks the older tables in both directions.
func (r *fourierRules) tables(p *txProduct, slope string, _ int) (TransformResult, bool) {
	text := p.wholeText()
	if slope != "0" {
		text += "*exp((" + slope + ")*" + r.t + ")"
	}
	usable := func(out string) bool {
		return !strings.Contains(out, "conv(") && !strings.Contains(out, "diff(") && !strings.Contains(out, "F_")
	}
	if out, err := fourierTables(text, r.t, r.w); err == nil && usable(out) {
		return TransformResult{Result: out}, true
	}
	if out, err := inverseFourierTables(text, r.t, r.w, "auto"); err == nil && usable(out) {
		return TransformResult{Result: evenAbs(txComplexTidy("2*pi*("+txSub(out, r.w, "-"+r.w)+")"), r.w)}, true
	}
	return TransformResult{}, false
}

// timesPower is the rule for t^n, n > 0.
func (r *fourierRules) timesPower(p *txProduct, slope string, depth int) (TransformResult, bool) {
	n, _ := evalNumericRatMust(p.pow())
	if n == nil || n.Sign() <= 0 || n.Cmp(big.NewRat(12, 1)) > 0 || len(p.rest) == 0 {
		return TransformResult{}, false
	}
	rest := p.restText()
	if slope != "0" {
		rest += "*exp((" + slope + ")*" + r.t + ")"
	}
	out, ok := r.transform(txParse(rest), depth+1)
	if !ok || strings.Contains(out.Result, "sign(") || strings.Contains(out.Result, "abs(") || strings.Contains(out.Result, "heaviside(") {
		return TransformResult{}, false
	}
	k := int(n.Num().Int64())
	d, ok := txDiff(out.Result, r.w, k)
	if !ok {
		return TransformResult{}, false
	}
	out.Result = txComplexTidy("i^" + formatRat(n) + "*(" + d + ")")
	return out, true
}

// byIntegral is C(abs(w)) - i*sign(w)*S(abs(w)) for a real function.
func (r *fourierRules) byIntegral(function string) (TransformResult, bool) {
	e := txParse(function)
	if e == nil || txHoldsImaginary(e) || holdsImpulse(e, r.t) {
		return TransformResult{}, false
	}
	var parts [2]string
	var conditions []string
	mirrored := txSub(function, r.t, "-"+r.t)
	for i := range parts {
		sign := []string{"-", "+"}[i]
		if txIsZero("(" + function + ")" + sign + "(" + mirrored + ")") { // even: no sine; odd: no cosine
			parts[1-i] = "0"
		}
	}
	if parts[0] == "0" { // odd: the half-lines cancel at a pole at 0
		if limit, err := LimitString(function, r.t, "0", "+"); err == nil && txInfinite(limit) {
			r.principal = true
		}
	}
	for i, wave := range []string{"cos", "sin"} {
		if parts[i] != "" {
			continue
		}
		report, ok := txIntegral("("+function+")*"+wave+"("+r.w+"*"+r.t+")", r.t, "-oo", "oo", r.w)
		if !ok {
			return TransformResult{}, false
		}
		for _, c := range report.Conditions {
			if c == r.w+" != 0" {
				continue
			}
			if slices.Contains(strings.FieldsFunc(c, func(q rune) bool { return !isIdentifierByte(byte(q)) }), r.w) {
				return TransformResult{}, false // a value on a part of the line
			}
			conditions = append(conditions, c)
		}
		parts[i] = report.Value
	}
	text, ok := r.wholeLine(parts[0], parts[1])
	return TransformResult{Result: text, Conditions: conditions}, ok
}

// wholeLine writes C(abs(w)) - i*sign(w)*S(abs(w)) with as few absolute values as possible.
func (r *fourierRules) wholeLine(C, S string) (string, bool) {
	const sign = "signofw"
	marked := func(text string) string {
		return txText(markSign(txParse(text), r.w, sign))
	}
	text := "(" + marked(C) + ")-" + imaginaryName + "*" + sign + "*(" + marked(S) + ")"
	parts := [2][]string{}
	ok := false
	dfTry(func() {
		v := newDfEnv()
		u := v.fromAST(txParse(text))
		c, polynomial := v.polynomialIn(u, sign)
		if !polynomial {
			// a negative power of the sign is the sign as well
			u = v.fromAST(txParse("(" + text + ")*" + sign + "^8"))
			if c, polynomial = v.polynomialIn(u, sign); !polynomial {
				return
			}
		}
		for k, one := range c {
			if !one.isZero() {
				parts[k%2] = append(parts[k%2], "("+v.format(one)+")")
			}
		}
		ok = true
	})
	if !ok {
		return "", false
	}
	var out []string
	if len(parts[0]) > 0 {
		out = append(out, txComplexTidy(txUnnamed(strings.Join(parts[0], "+"))))
	}
	if len(parts[1]) > 0 {
		odd := txUnnamed(txTidy(strings.Join(parts[1], "+")))
		withSign, withAbs := "sign("+r.w+")*("+odd+")", txComplexTidy("("+odd+")/"+r.w)
		if len(withAbs) < len(odd) {
			withSign = "abs(" + r.w + ")*(" + withAbs + ")"
		}
		out = append(out, txComplexTidy(withSign))
	}
	if len(out) == 0 {
		return "0", true
	}
	return txSum(out), true
}

// markSign is e with w replaced by abs(w), where abs(w) is written sign*w in front of a function and inside a sine or a
// cosine of a multiple of w.
func markSign(e ast.Expr, w, sign string) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == w {
			return ast.NewMul(ast.NewVariable(sign), ast.NewVariable(w))
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: markSign(n.Expr, w, sign)}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if q, ok := evalNumericRat(n.Right); !ok || !q.IsInt() {
				break
			}
			if s, onW := n.Left.(*ast.Symbol); onW && s.Name == w || !containsVariable(n.Left, w) {
				return &ast.BinaryExpr{Op: n.Op, Left: markSign(n.Left, w, sign), Right: n.Right}
			}
			// In a sum such as 1 + w^2 only even powers keep their form.
			if even := txSub(txText(n.Left), w, "-"+w); txIsZero("(" + txText(n.Left) + ")-(" + even + ")") {
				return n
			}
			break
		}
		if n.Op == ast.BinaryDiv && len(dsolveAdditiveTermsAST(n.Right)) > 1 {
			if even := txSub(txText(n.Right), w, "-"+w); txIsZero("(" + txText(n.Right) + ")-(" + even + ")") {
				return &ast.BinaryExpr{Op: n.Op, Left: markSign(n.Left, w, sign), Right: n.Right}
			}
			absolute, _ := substituteSymbolInExpr(n.Right, w, ast.NewCall("abs", ast.NewVariable(w)))
			return &ast.BinaryExpr{Op: n.Op, Left: markSign(n.Left, w, sign), Right: absolute}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: markSign(n.Left, w, sign), Right: markSign(n.Right, w, sign)}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && (n.Callee.Name == "sin" || n.Callee.Name == "cos") {
			if _, b, linear := affineExpr(n.Args[0], w); linear && affineExprIsZero(b, w) && containsVariable(n, w) {
				if n.Callee.Name == "sin" {
					return ast.NewMul(ast.NewVariable(sign), n)
				}
				return n
			}
		}
	}
	out, _ := substituteSymbolInExpr(e, w, ast.NewCall("abs", ast.NewVariable(w)))
	return out
}

// evenAbs writes abs(-c*w) as abs(c*w) and sign(-c*w) as -sign(c*w).
func evenAbs(text, w string) string {
	e := txParse(text)
	if e == nil {
		return text
	}
	changed := false
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 || c.Callee.Name != "abs" && !isSignCallName(c.Callee.Name) {
			return n
		}
		inside := txTidy(txText(c.Args[0]))
		if !strings.HasPrefix(inside, "-") || len(dsolveAdditiveTerms(inside)) != 1 {
			return n
		}
		changed = true
		plain := ast.NewCall(c.Callee.Name, txParse(txTidy("-("+inside+")")))
		if isSignCallName(c.Callee.Name) {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: plain}
		}
		return plain
	})
	if !changed {
		return text
	}
	return txComplexTidy(txText(e))
}

func isSignCallName(name string) bool {
	switch strings.ToLower(name) {
	case "sign", "sgn", "signum":
		return true
	}
	return false
}
