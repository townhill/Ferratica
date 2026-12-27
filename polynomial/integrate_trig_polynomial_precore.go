package polynomial

// Polynomials in sin and cos of linear arguments with a constant factor, a constant denominator, or arguments that
// are different multiples of x:
//
//	cos(16*x)^2/3,   sin(x)^2/2 + cos(x)/3,   sin(9*x)^2 + cos(16*x)^2/3 + x.
//
// A constant denominator is a division node, and that sent cos(16*x)^2/3 through the half-angle substitution, where
// cos(16*x)^2 has its power reduction. Different multiples of x were written in one tangent tan(x/2), so that the
// field had the degree of the largest multiple, although the terms have nothing to do with each other.
//
// METHOD.
//
//  1. The integral is linear: a constant factor is taken out, and the rest is its own request.
//  2. The product formulas (NIST Handbook 4.21.15-4.21.17; 2*sin(a)*sin(b) = cos(a-b) - cos(a+b) and its two
//     companions) write a polynomial in x and in sin and cos of rational multiples of x as
//     Sum_w P_w(x)*cos(w*x) + Q_w(x)*sin(w*x), and that form is unique. Every frequency w is integrated alone, by
//     A' - w*B = P and B' + w*A = Q (the coupled system of Bronstein, Symbolic Integration I, section 5.10, which is
//     triangular for polynomials over Q). The answer is read back from its text and differentiated in the same form,
//     which decides D(answer) = integrand exactly.
//
// Scope: the shapes above. A single multiple of x without a constant denominator, small multiples, and products of
// up to three functions are answered well elsewhere, and their answers keep their route. A decline is "not handled",
// never a verdict.

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	trigPolynomialMethod = "trig-polynomial-harmonics"
	// trigPolynomialSmallHarmonic is the largest multiple, relative to the common one, that the tower takes in well
	// under a second. Up to it the existing routes keep their answers.
	trigPolynomialSmallHarmonic = 8
	// trigPolynomialMaxPower and trigPolynomialMaxHarmonics bound the expansion.
	trigPolynomialMaxPower     = 64
	trigPolynomialMaxHarmonics = 512
)

// trigHarmonic is P(x)*cos(w*x) + Q(x)*sin(w*x) with w >= 0; Q is zero for w = 0.
type trigHarmonic struct {
	freq     *big.Rat
	cos, sin []*big.Rat
}

// trigSum is a polynomial in x and in sin and cos of rational multiples of x, by frequency.
type trigSum map[string]*trigHarmonic

// addTo adds c*p*cos(w*x) (or sin) for any sign of w.
func (s trigSum) addTo(freq *big.Rat, isSin bool, p []*big.Rat, c *big.Rat) {
	w := freq
	if freq.Sign() < 0 {
		w = new(big.Rat).Neg(freq)
		if isSin {
			c = new(big.Rat).Neg(c)
		}
	}
	if isSin && w.Sign() == 0 {
		return
	}
	h := s[w.RatString()]
	if h == nil {
		h = &trigHarmonic{freq: new(big.Rat).Set(w)}
		s[w.RatString()] = h
	}
	if isSin {
		h.sin = trimRatSlice(ratSliceAdd(h.sin, ratSliceScale(p, c)))
	} else {
		h.cos = trimRatSlice(ratSliceAdd(h.cos, ratSliceScale(p, c)))
	}
}

func ratSliceIsZero(p []*big.Rat) bool {
	for _, c := range p {
		if c != nil && c.Sign() != 0 {
			return false
		}
	}
	return true
}

// plus returns s + c*t.
func (s trigSum) plus(t trigSum, c *big.Rat) trigSum {
	out := trigSum{}
	one := big.NewRat(1, 1)
	for _, h := range s {
		out.addTo(h.freq, false, h.cos, one)
		out.addTo(h.freq, true, h.sin, one)
	}
	for _, h := range t {
		out.addTo(h.freq, false, h.cos, c)
		out.addTo(h.freq, true, h.sin, c)
	}
	return out.trimmed()
}

func (s trigSum) trimmed() trigSum {
	for k, h := range s {
		if ratSliceIsZero(h.cos) && ratSliceIsZero(h.sin) {
			delete(s, k)
		}
	}
	return s
}

// times is the product by the product formulas.
func (s trigSum) times(t trigSum) trigSum {
	out := trigSum{}
	half, minusHalf := big.NewRat(1, 2), big.NewRat(-1, 2)
	for _, a := range s {
		for _, b := range t {
			sum, diff := new(big.Rat).Add(a.freq, b.freq), new(big.Rat).Sub(a.freq, b.freq)
			if !ratSliceIsZero(a.cos) && !ratSliceIsZero(b.cos) {
				p := ratSliceMul(a.cos, b.cos)
				out.addTo(diff, false, p, half)
				out.addTo(sum, false, p, half)
			}
			if !ratSliceIsZero(a.sin) && !ratSliceIsZero(b.sin) {
				p := ratSliceMul(a.sin, b.sin)
				out.addTo(diff, false, p, half)
				out.addTo(sum, false, p, minusHalf)
			}
			if !ratSliceIsZero(a.sin) && !ratSliceIsZero(b.cos) {
				p := ratSliceMul(a.sin, b.cos)
				out.addTo(sum, true, p, half)
				out.addTo(diff, true, p, half)
			}
			if !ratSliceIsZero(a.cos) && !ratSliceIsZero(b.sin) {
				p := ratSliceMul(a.cos, b.sin)
				out.addTo(sum, true, p, half)
				out.addTo(diff, true, p, minusHalf)
			}
		}
	}
	return out.trimmed()
}

// constant reports whether s is a rational number.
func (s trigSum) constant() (*big.Rat, bool) {
	switch len(s) {
	case 0:
		return new(big.Rat), true
	case 1:
		if h := s["0"]; h != nil && len(trimRatSlice(h.cos)) <= 1 {
			return ratSliceAt(h.cos, 0), true
		}
	}
	return nil, false
}

// sorted lists the harmonics by frequency.
func (s trigSum) sorted() []*trigHarmonic {
	out := make([]*trigHarmonic, 0, len(s))
	for _, h := range s {
		out = append(out, h)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].freq.Cmp(out[j].freq) < 0 })
	return out
}

// derivative is D(s).
func (s trigSum) derivative() trigSum {
	out := trigSum{}
	one := big.NewRat(1, 1)
	for _, h := range s {
		out.addTo(h.freq, false, derivRatSlice(h.cos), one)
		out.addTo(h.freq, true, h.cos, new(big.Rat).Neg(h.freq))
		if !ratSliceIsZero(h.sin) {
			out.addTo(h.freq, true, derivRatSlice(h.sin), one)
			out.addTo(h.freq, false, h.sin, h.freq)
		}
	}
	return out.trimmed()
}

// readTrigSum reads e in that form. ok=false when it is anything else, or larger than the bounds.
func readTrigSum(e ast.Expr, variable string) (trigSum, bool) {
	constant := func(c *big.Rat) trigSum {
		out := trigSum{}
		out.addTo(new(big.Rat), false, []*big.Rat{big.NewRat(1, 1)}, c)
		return out.trimmed()
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, false
		}
		return constant(n.Value), true
	case *ast.Symbol:
		if n.Name != variable {
			return nil, false
		}
		out := trigSum{}
		out.addTo(new(big.Rat), false, []*big.Rat{new(big.Rat), big.NewRat(1, 1)}, big.NewRat(1, 1))
		return out, true
	case *ast.UnaryExpr:
		s, ok := readTrigSum(n.Expr, variable)
		if !ok || n.Op != ast.UnaryMinus {
			return s, ok && n.Op == ast.UnaryPlus
		}
		return trigSum{}.plus(s, big.NewRat(-1, 1)), true
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || (n.Callee.Name != "sin" && n.Callee.Name != "cos") {
			return nil, false
		}
		arg, ok := readTrigSum(n.Args[0], variable)
		if !ok || len(arg) != 1 || arg["0"] == nil {
			return nil, false
		}
		p := trimRatSlice(arg["0"].cos)
		if len(p) != 2 || p[0].Sign() != 0 {
			return nil, false
		}
		out := trigSum{}
		out.addTo(p[1], n.Callee.Name == "sin", []*big.Rat{big.NewRat(1, 1)}, big.NewRat(1, 1))
		return out, true
	case *ast.BinaryExpr:
		l, ok := readTrigSum(n.Left, variable)
		if !ok {
			return nil, false
		}
		r, ok := readTrigSum(n.Right, variable)
		if !ok || len(l)*len(r) > trigPolynomialMaxHarmonics {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.plus(r, big.NewRat(1, 1)), true
		case ast.BinarySub:
			return l.plus(r, big.NewRat(-1, 1)), true
		case ast.BinaryMul:
			return l.times(r), true
		case ast.BinaryDiv:
			c, ok := r.constant()
			if !ok || c.Sign() == 0 {
				return nil, false
			}
			return trigSum{}.plus(l, new(big.Rat).Inv(c)), true
		case ast.BinaryPow:
			c, ok := r.constant()
			if !ok || !c.IsInt() || c.Sign() < 0 || c.Cmp(big.NewRat(trigPolynomialMaxPower, 1)) > 0 {
				return nil, false
			}
			out := constant(big.NewRat(1, 1))
			for i := int64(0); i < c.Num().Int64(); i++ {
				if len(out)*len(l) > trigPolynomialMaxHarmonics {
					return nil, false
				}
				out = out.times(l)
			}
			return out, true
		}
	}
	return nil, false
}

// trigSumPrimitive integrates each frequency alone and writes the sum.
func trigSumPrimitive(s trigSum, variable string) (string, bool) {
	var parts []string
	for _, h := range s.sorted() {
		if h.freq.Sign() == 0 {
			rf, err := ratSliceToRationalFunc(integrateRatSlice(h.cos), variable)
			if err != nil {
				return "", false
			}
			parts = append(parts, rf.String())
			continue
		}
		sinCoeffs, cosCoeffs := []*big.Rat{new(big.Rat)}, []*big.Rat{new(big.Rat)}
		if !ratSliceIsZero(h.sin) {
			a, b, ok := solveTrigPolySinCoeffs(h.sin, h.freq)
			if !ok {
				return "", false
			}
			sinCoeffs, cosCoeffs = ratSliceAdd(sinCoeffs, a), ratSliceAdd(cosCoeffs, b)
		}
		if !ratSliceIsZero(h.cos) {
			a, b, ok := solveTrigPolyCosCoeffs(h.cos, h.freq)
			if !ok {
				return "", false
			}
			sinCoeffs, cosCoeffs = ratSliceAdd(sinCoeffs, a), ratSliceAdd(cosCoeffs, b)
		}
		arg := formatScaleTimesVar(h.freq, variable)
		for _, t := range []struct {
			coeffs []*big.Rat
			call   string
		}{{sinCoeffs, "sin(" + arg + ")"}, {cosCoeffs, "cos(" + arg + ")"}} {
			rf, err := ratSliceToRationalFunc(trimRatSlice(t.coeffs), variable)
			if err != nil {
				return "", false
			}
			parts = append(parts, formatTrigTerm(rf, t.call, 0))
		}
	}
	text := joinWithPlus(filterEmptyStrings(parts))
	if text == "" {
		text = "0"
	}
	return text, true
}

// trigPolynomialShape is what the choice of the route looks at.
type trigPolynomialShape struct {
	degree      int        // the most sin and cos factors in a term, with powers
	sum         bool       // a sum of more than one term, at the top or in a factor
	divided     bool       // a division outside the arguments
	outside     bool       // the variable occurs outside the arguments
	multiples   []*big.Rat // the different |w| of arguments w*x; nil once an argument is not a rational multiple
	notMultiple bool       // an argument is linear and not a rational multiple of the variable
}

// readTrigPolynomialShape reads a polynomial in the variable and in sin and cos of linear arguments. ok=false when e
// is anything else, as one with such a function in a denominator.
func readTrigPolynomialShape(e ast.Expr, variable string) (shape trigPolynomialShape, ok bool) {
	if !containsVariable(e, variable) {
		return trigPolynomialShape{divided: containsDivisionNode(e)}, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return trigPolynomialShape{outside: true}, true
	case *ast.UnaryExpr:
		return readTrigPolynomialShape(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || (n.Callee.Name != "sin" && n.Callee.Name != "cos") {
			return shape, false
		}
		if _, _, linear := affineInSymbol(n.Args[0], variable); !linear {
			return shape, false
		}
		shape.degree = 1
		if s, read := readTrigSum(n, variable); read && len(s) == 1 {
			shape.multiples = []*big.Rat{s.sorted()[0].freq}
		} else {
			shape.notMultiple = true
		}
		return shape, true
	case *ast.BinaryExpr:
		l, ok := readTrigPolynomialShape(n.Left, variable)
		if !ok {
			return shape, false
		}
		if n.Op == ast.BinaryPow {
			k, isInt := intFromExpr(n.Right)
			if !isInt || k < 1 || k > trigPolynomialMaxPower {
				return shape, false
			}
			l.degree *= k
			return l, true
		}
		r, ok := readTrigPolynomialShape(n.Right, variable)
		if !ok {
			return shape, false
		}
		shape = trigPolynomialShape{
			sum:         l.sum || r.sum,
			divided:     l.divided || r.divided,
			outside:     l.outside || r.outside,
			notMultiple: l.notMultiple || r.notMultiple,
			multiples:   l.multiples,
		}
		for _, w := range r.multiples {
			known := false
			for _, have := range shape.multiples {
				known = known || have.Cmp(w) == 0
			}
			if !known {
				shape.multiples = append(shape.multiples[:len(shape.multiples):len(shape.multiples)], w)
			}
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			shape.sum = true
			shape.degree = max(l.degree, r.degree)
			return shape, true
		case ast.BinaryMul:
			shape.degree = l.degree + r.degree
			return shape, true
		case ast.BinaryDiv:
			shape.divided = true
			shape.degree = l.degree
			return shape, !containsVariable(n.Right, variable)
		}
	}
	return shape, false
}

// spread is the largest multiple of the variable in terms of the common one: the degree that a common tangent brings.
func (shape trigPolynomialShape) spread() int64 {
	if len(shape.multiples) < 2 {
		return 1
	}
	common, largest := shape.multiples[0], shape.multiples[0]
	for _, w := range shape.multiples[1:] {
		common = gcdRat(common, w)
		if w.Cmp(largest) > 0 {
			largest = w
		}
	}
	ratio := new(big.Rat).Quo(largest, common)
	if !ratio.IsInt() || !ratio.Num().IsInt64() {
		return 1
	}
	return ratio.Num().Int64()
}

// trigPolynomialPreCoreOutcome runs before the exact core. ok=false is "not handled".
func trigPolynomialPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || !(strings.Contains(expr, "sin(") || strings.Contains(expr, "cos(")) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	shape, ok := readTrigPolynomialShape(parsed, variable)
	if !ok || shape.degree == 0 {
		return nil, false
	}
	if outcome, ok := trigPolynomialWithoutFactor(parsed, expr, variable, shape, opts, user); ok {
		return outcome, true
	}
	apart := shape.spread() > trigPolynomialSmallHarmonic && (shape.sum || shape.degree > 3)
	if !apart && (!shape.divided || shape.outside || shape.degree < 2 && !shape.sum) {
		return nil, false
	}
	integrand, ok := readTrigSum(parsed, variable)
	if !ok {
		return nil, false
	}
	answer, ok := trigSumPrimitive(integrand, variable)
	if !ok {
		return nil, false
	}
	written, errs := parser.Parse(answer)
	if len(errs) > 0 || written == nil {
		return nil, false
	}
	read, ok := readTrigSum(written, variable)
	if !ok || len(read.derivative().plus(integrand, big.NewRat(-1, 1))) != 0 {
		return nil, false
	}
	ver := newVerified("verified exactly: D(answer) and the integrand have the same coefficients in Sum P_w(x)*cos(w*x) + Q_w(x)*sin(w*x)")
	return sfbpOutcome(expr, variable, opts, user, answer, ver, trigPolynomialMethod, "Harmonics",
		"The product formulas (NIST Handbook 4.21.15-4.21.17) write the integrand as Sum P_w(x)*cos(w*x) + Q_w(x)*sin(w*x) "+
			"with polynomials P_w and Q_w over Q, and every frequency w is integrated alone."), true
}

// trigPolynomialWithoutFactor takes the constant factor out of c*R(sin, cos) when c is a quotient or holds a
// radical, and multiplies the antiderivative of R by it.
func trigPolynomialWithoutFactor(parsed ast.Expr, expr, variable string, shape trigPolynomialShape, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if shape.outside || shape.degree < 2 && !shape.sum {
		return nil, false
	}
	factor, rest := pullConstantFactors(parsed, variable)
	if factor == nil || rest == nil || isOneLiteral(factor) || !containsDivisionNode(factor) && !holdsRadicalOf(factor) {
		return nil, false
	}
	inner := *opts
	inner.CollectTrace = false
	outcome, err := integrateExprPipeline(ast.Format(rest), variable, &inner)
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess || strings.TrimSpace(outcome.Formatted) == "" {
		return nil, false
	}
	answer := "(" + ast.Format(factor) + ")*(" + outcome.Formatted + ")"
	if simple, err := SimplifyExactString(answer); err == nil && strings.TrimSpace(simple) != "" && len(simple) < len(answer) {
		answer = simple
		if tidy, errs := parser.Parse(simple); len(errs) == 0 && tidy != nil { // sin(1*x)
			answer = ast.Format(rewriteNeutralElements(tidy))
		}
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, trigPolynomialMethod, "Constant Factor",
		"The factor "+ast.Format(factor)+" does not depend on "+variable+" and is taken out of the integral; the antiderivative of "+
			ast.Format(rest)+" is multiplied by it, and the product was checked against the original integrand."), true
}

// holdsRadicalOf reports whether a constant holds a square root or a power that is not a whole number.
func holdsRadicalOf(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return n.Callee != nil && n.Callee.Name == "sqrt"
	case *ast.UnaryExpr:
		return holdsRadicalOf(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if _, isInt := intFromExpr(n.Right); !isInt {
				return true
			}
			return holdsRadicalOf(n.Left)
		}
		return holdsRadicalOf(n.Left) || holdsRadicalOf(n.Right)
	}
	return false
}
