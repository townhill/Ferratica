package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Sums of sines and cosines of angles that are linear in the index, and of harmonic numbers.
//
// A summand is written as a combination of waves r^k*k^m*cos(theta*k + phi) and the same with sin, products of waves by the
// product formulas. A wave is the real or imaginary part of a geometric term, z = r*exp(i*theta), so
//
//	sum_{k=lo}^{hi} cos(theta*k+phi) = (sin((hi+1/2)*theta+phi) - sin((lo-1/2)*theta+phi))/(2*sin(theta/2)),
//
// and with r the sum is (r^lo*(c(lo) - r*c(lo-1)) - r^(hi+1)*(c(hi+1) - r*c(hi)))/(1 - 2*r*cos(theta) + r^2) for c(k) = cos(theta*k+phi).
// The series over k >= 1 of cos(k*theta)/k^(2m) and sin(k*theta)/k^(2m+1) are Bernoulli polynomials on 0 <= theta <= 2*pi (NIST
// Handbook 24.8.1 and 24.8.2), and that of cos(k*theta)/k is -log(2*sin(theta/2)).

type sumWave struct {
	c          ast.Expr // free of the index
	r          ast.Expr // the base; nil for 1
	power      int      // of the index
	sine       bool
	theta, phi ast.Expr
}

var errNotWaves = errors.New("the summand is not a combination of sines and cosines")

const sumMaxWaves = 24

func sameZero(e ast.Expr) bool {
	text, _, err := ExpandFlatString(ast.Format(e))
	return err == nil && text == "0"
}

func flatExpr(e ast.Expr) ast.Expr {
	if text, _, err := ExpandFlatString(ast.Format(e)); err == nil {
		if out, err := parseStandaloneExpr(text); err == nil {
			return out
		}
	}
	return e
}

func halved(e ast.Expr) ast.Expr { return ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, 2)), e) }

func waveCall(name string, e ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: name}, Args: []ast.Expr{e}}
}

// linearIn splits e = slope*k + offset.
func linearIn(e ast.Expr, k string) (slope, offset ast.Expr, ok bool) {
	at := func(v int64) ast.Expr { return substituteSymbolAST(cloneExprAST(e), k, sumIntLiteral(v)) }
	offset = flatExpr(at(0))
	slope = flatExpr(ast.NewSub(at(1), at(0)))
	rest := ast.NewSub(e, ast.NewAdd(ast.NewMul(slope, ast.NewVariable(k)), offset))
	return slope, offset, !containsVariable(slope, k) && sameZero(rest)
}

func (p *sumProblem) waves(e ast.Expr) ([]sumWave, error) {
	zero := sumIntLiteral(0)
	if !containsVariable(e, p.k) {
		return []sumWave{{c: e, theta: zero, phi: zero}}, nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return []sumWave{{c: sumIntLiteral(1), power: 1, theta: zero, phi: zero}}, nil
	case *ast.UnaryExpr:
		out, err := p.waves(n.Expr)
		if n.Op == ast.UnaryMinus {
			for i := range out {
				out[i].c = negateExpr(out[i].c)
			}
		}
		return out, err
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || n.Callee.Name != "sin" && n.Callee.Name != "cos" {
			return nil, errNotWaves
		}
		theta, phi, ok := linearIn(n.Args[0], p.k)
		if !ok {
			return nil, errNotWaves
		}
		return []sumWave{{c: sumIntLiteral(1), sine: n.Callee.Name == "sin", theta: theta, phi: phi}}, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if q, ok := evalNumericRationalConstant(n.Right); ok {
				e, small := sumSmallInt(q, 12)
				if s, isIndex := n.Left.(*ast.Symbol); small && isIndex && s.Name == p.k {
					return []sumWave{{c: sumIntLiteral(1), power: e, theta: zero, phi: zero}}, nil
				}
				if !small || e < 1 || e > 6 {
					return nil, errNotWaves
				}
				base, err := p.waves(n.Left)
				out := base
				for i := 1; i < e && err == nil; i++ {
					out, err = waveProducts(out, base)
				}
				return out, err
			}
			if containsVariable(n.Left, p.k) {
				return nil, errNotWaves
			}
			slope, offset, ok := linearIn(n.Right, p.k)
			q, isNumber := evalNumericRationalConstant(slope)
			if !ok || !isNumber || !q.IsInt() {
				return nil, errNotWaves
			}
			base := n.Left
			if q.Cmp(big.NewRat(1, 1)) != 0 {
				base = ast.NewPower(base, slope)
			}
			c := ast.Expr(sumIntLiteral(1))
			if !offset.IsZero() {
				c = ast.NewPower(n.Left, offset)
			}
			return []sumWave{{c: c, r: base, theta: zero, phi: zero}}, nil
		}
		left, err := p.waves(n.Left)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.BinaryDiv {
			if !containsVariable(n.Right, p.k) {
				for i := range left {
					left[i].c = ast.NewDiv(left[i].c, n.Right)
				}
				return left, nil
			}
			// k^m times a constant
			right, err := p.waves(n.Right)
			if err != nil || len(right) != 1 || right[0].r != nil || right[0].sine || !right[0].theta.IsZero() || !right[0].phi.IsZero() {
				return nil, errNotWaves
			}
			for i := range left {
				left[i].c = ast.NewDiv(left[i].c, right[0].c)
				left[i].power -= right[0].power
			}
			return left, nil
		}
		right, err := p.waves(n.Right)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinarySub:
			for i := range right {
				right[i].c = negateExpr(right[i].c)
			}
			fallthrough
		case ast.BinaryAdd:
			return append(left, right...), nil
		case ast.BinaryMul:
			return waveProducts(left, right)
		}
	}
	return nil, errNotWaves
}

func waveProducts(left, right []sumWave) ([]sumWave, error) {
	if 2*len(left)*len(right) > sumMaxWaves {
		return nil, errNotWaves
	}
	var out []sumWave
	for _, a := range left {
		for _, b := range right {
			w := sumWave{c: ast.NewMul(a.c, b.c), power: a.power + b.power, r: a.r}
			if b.r != nil {
				if w.r = b.r; a.r != nil {
					w.r = ast.NewMul(a.r, b.r)
				}
			}
			still := func(w sumWave) bool { return !w.sine && w.theta.IsZero() && w.phi.IsZero() }
			if still(a) || still(b) {
				if still(a) {
					a.sine, a.theta, a.phi = b.sine, b.theta, b.phi
				}
				w.sine, w.theta, w.phi = a.sine, a.theta, a.phi
				out = append(out, w)
				continue
			}
			if !a.sine && b.sine {
				a, b = b, a
			}
			plus, minus := w, w
			plus.theta, plus.phi = flatExpr(ast.NewAdd(a.theta, b.theta)), flatExpr(ast.NewAdd(a.phi, b.phi))
			minus.theta, minus.phi = flatExpr(ast.NewSub(a.theta, b.theta)), flatExpr(ast.NewSub(a.phi, b.phi))
			plus.c, minus.c = halved(w.c), halved(w.c)
			if a.sine && b.sine { // (cos(A-B) - cos(A+B))/2
				plus.c = negateExpr(plus.c)
			} else {
				plus.sine, minus.sine = a.sine, a.sine
			}
			out = append(out, minus, plus)
		}
	}
	return out, nil
}

func (w sumWave) text(argument ast.Expr) string {
	name := "cos"
	if w.sine {
		name = "sin"
	}
	return name + "(" + flatText(argument) + ")"
}

func flatText(e ast.Expr) string {
	text := ast.Format(e)
	if flat, _, err := ExpandFlatString(text); err == nil {
		text = flat
	}
	return strings.ReplaceAll(text, " ", "")
}

// angle is theta*k + phi.
func (w sumWave) angle(k ast.Expr) ast.Expr { return ast.NewAdd(ast.NewMul(w.theta, k), w.phi) }

// multipleOfTwoPi decides whether a number theta is a multiple of 2*pi. known is false for an angle with symbols.
func multipleOfTwoPi(theta ast.Expr) (yes, known bool) {
	if q, ok := rationalMultipleOfPi(theta); ok {
		return new(big.Rat).Mul(q, big.NewRat(1, 2)).IsInt(), true
	}
	if len(sumSortedSymbols("pi", theta)) > 0 {
		return false, false
	}
	re, im, ok := constantDigits(waveCall("sin", halved(theta)))
	return false, ok && (re.Sign() != 0 || im.Sign() != 0)
}

// rationalMultipleOfPi is q for e = q*pi.
func rationalMultipleOfPi(e ast.Expr) (*big.Rat, bool) {
	at := func(v int64) (*big.Rat, error) {
		return sumEvalExact(e, map[string]*big.Rat{"pi": big.NewRat(v, 1)})
	}
	zero, err := at(0)
	if err != nil || zero.Sign() != 0 {
		return nil, false
	}
	one, err := at(1)
	if err != nil {
		return nil, false
	}
	two, err := at(2)
	return one, err == nil && two.Cmp(new(big.Rat).Add(one, one)) == 0
}

func joined(c ast.Expr, text string) string {
	if q, ok := evalNumericRationalConstant(c); ok && q.Cmp(big.NewRat(1, 1)) == 0 {
		return text
	}
	return "(" + ast.Format(c) + ")*(" + text + ")"
}

// trigonometric is the sum of a combination of waves.
func (p *sumProblem) trigonometric() (*SumReport, error) {
	if p.loInt == nil {
		return nil, errNotWaves
	}
	waves, err := p.waves(p.term)
	if err != nil {
		return nil, err
	}
	if !slices.ContainsFunc(waves, func(w sumWave) bool { return !w.theta.IsZero() }) {
		return nil, errNotWaves
	}
	report := &SumReport{}
	need := func(condition string) {
		if !slices.Contains(report.Conditions, condition) {
			report.Conditions = append(report.Conditions, condition)
		}
	}
	var parts []string
	for _, w := range waves {
		var text string
		if p.hiInf {
			text, err = p.infiniteWave(w, need)
		} else {
			text, err = p.finiteWave(w, need)
		}
		if err != nil {
			return nil, err
		}
		parts = append(parts, joined(w.c, text))
	}
	text := strings.Join(parts, " + ")
	if form, _, err := ExpandFlatString(text); err == nil {
		text = form
	}
	report.Result = text
	if p.hiInf {
		report.Convergence = SumConvergent
	}
	if err := p.checkWaves(text, report.Conditions); err != nil {
		return nil, err
	}
	return report, nil
}

func (p *sumProblem) finiteWave(w sumWave, need func(string)) (string, error) {
	lo := sumIntLiteral(*p.loInt)
	if w.power != 0 {
		return "", errNotWaves
	}
	still, known := multipleOfTwoPi(w.theta)
	if w.r != nil {
		c := func(k ast.Expr) string { return w.text(w.angle(k)) }
		r := "(" + ast.Format(w.r) + ")"
		one := sumIntLiteral(1)
		upper := ast.NewAdd(p.hi, one)
		if known && still {
			inner, err := sumClosedForm(ast.Format(ast.NewPower(w.r, ast.NewVariable(p.k))), p.k, p.loText, p.hiText)
			if err != nil {
				return "", err
			}
			for _, condition := range inner.Conditions {
				need(condition)
			}
			return "(" + inner.Result + ")*" + w.text(w.phi), nil
		}
		below := "1-2*" + r + "*cos(" + flatText(w.theta) + ")+" + r + "^2"
		if len(sumSortedSymbols("pi", w.r, w.theta)) > 0 {
			need(below + " != 0")
		}
		return fmt.Sprintf("(%s^(%d)*(%s-%s*%s)-%s^(%s)*(%s-%s*%s))/(%s)", r, *p.loInt, c(lo), r, c(ast.NewSub(lo, one)),
			r, flatText(upper), c(upper), r, c(p.hi), below), nil
	}
	if known && still {
		count := flatText(ast.NewAdd(ast.NewSub(p.hi, lo), sumIntLiteral(1)))
		return "(" + count + ")*" + w.text(w.phi), nil
	}
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	below := "sin(" + flatText(halved(w.theta)) + ")"
	if !known {
		need(below + " != 0")
	}
	last, first := w.angle(ast.NewAdd(p.hi, half)), w.angle(ast.NewSub(lo, half))
	flat := func(e ast.Expr) ast.Expr { return flatExpr(e) }
	if w.sine {
		return fmt.Sprintf("(cos(%s)-cos(%s))/(2*%s)", flatText(flat(first)), flatText(flat(last)), below), nil
	}
	end := "sin(" + flatText(flat(last)) + ")/(2*" + below + ")"
	switch {
	case w.phi.IsZero() && *p.loInt == 0:
		return "1/2+" + end, nil
	case w.phi.IsZero() && *p.loInt == 1:
		return "-1/2+" + end, nil
	}
	return end + "-sin(" + flatText(flat(first)) + ")/(2*" + below + ")", nil
}

func (p *sumProblem) infiniteWave(w sumWave, need func(string)) (string, error) {
	lo := sumIntLiteral(*p.loInt)
	theta := w.theta
	from, to := "0", "2*pi" // the range of theta
	if w.r != nil {
		q, ok := evalNumericRationalConstant(w.r)
		switch {
		case ok && q.Cmp(big.NewRat(-1, 1)) == 0: // (-1)^k*cos(k*theta) = cos(k*(theta+pi))
			theta = flatExpr(ast.NewAdd(theta, ast.NewVariable("pi")))
			from, to = "-pi", "pi"
		case w.power != 0:
			return "", errNotWaves
		default:
			if size, _, known := constantDigits(w.r); known && len(sumSortedSymbols("pi", w.r)) == 0 {
				if size.Abs(size).Cmp(big.NewRat(1, 1)) >= 0 {
					return "", errors.New("the terms do not tend to 0")
				}
			} else {
				need("abs(" + ast.Format(w.r) + ") < 1")
			}
			r := "(" + ast.Format(w.r) + ")"
			c := func(k ast.Expr) string { return w.text(w.angle(k)) }
			return fmt.Sprintf("%s^(%d)*(%s-%s*%s)/(1-2*%s*cos(%s)+%s^2)", r, *p.loInt, c(lo), r, c(ast.NewSub(lo, sumIntLiteral(1))), r, flatText(w.theta), r), nil
		}
	}
	s := -w.power
	if s < 1 || *p.loInt < 1 || *p.loInt > 100 {
		return "", errNotWaves
	}
	symbolic := theta
	if q, ok := rationalMultipleOfPi(theta); ok { // into 0 <= theta < 2*pi
		turns := new(big.Rat).Mul(q, big.NewRat(1, 2))
		whole := new(big.Int).Div(turns.Num(), turns.Denom())
		q = turns.Sub(turns, new(big.Rat).SetInt(whole)).Mul(turns, big.NewRat(2, 1))
		theta = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(q)), ast.NewVariable("pi"))
		if s == 1 && q.Sign() == 0 {
			return "", errors.New("the series diverges at this angle")
		}
	} else if len(sumSortedSymbols("pi", theta)) == 0 {
		value, _, known := constantDigits(theta)
		if !known || value.Sign() <= 0 || value.Cmp(big.NewRat(6283185307, 1000000000)) >= 0 {
			return "", errors.New("the angle is not between 0 and 2*pi")
		}
	} else {
		if from != "0" {
			symbolic = w.theta
		}
		relation := " <= "
		if s == 1 {
			relation = " < "
		}
		need(from + relation + flatText(symbolic))
		need(flatText(symbolic) + relation + to)
	}
	turned := sumWave{sine: false, theta: theta, phi: sumIntLiteral(0)}
	cosine, sine := "", ""
	angle := "(" + flatText(theta) + ")"
	if s%2 == 0 || s == 1 {
		if s == 1 {
			cosine = "-log(2*sin(" + flatText(halved(theta)) + "))"
		} else {
			cosine = bernoulliWave(s, angle)
		}
	}
	if s%2 == 1 {
		sine = bernoulliWave(s, angle)
	}
	for k := int64(1); k < *p.loInt; k++ {
		at := flatText(turned.angle(sumIntLiteral(k)))
		power := new(big.Int).Exp(big.NewInt(k), big.NewInt(int64(s)), nil)
		if cosine != "" {
			cosine += fmt.Sprintf("-cos(%s)/%s", at, power)
		}
		if sine != "" {
			sine += fmt.Sprintf("-sin(%s)/%s", at, power)
		}
	}
	// cos(k*theta+phi) = cos(phi)*cos(k*theta) - sin(phi)*sin(k*theta), and the same for sin
	if w.phi.IsZero() {
		if w.sine {
			cosine = sine
		}
		if cosine == "" {
			return "", errDigammaSum
		}
		return cosine, nil
	}
	if cosine == "" || sine == "" {
		return "", errDigammaSum
	}
	phi := flatText(w.phi)
	if w.sine {
		return fmt.Sprintf("sin(%s)*(%s)+cos(%s)*(%s)", phi, cosine, phi, sine), nil
	}
	return fmt.Sprintf("cos(%s)*(%s)-sin(%s)*(%s)", phi, cosine, phi, sine), nil
}

// bernoulliWave is the sum over k >= 1 of cos(k*theta)/k^n for an even n and of sin(k*theta)/k^n for an odd one:
// (-1)^(floor(n/2)-1)*(2*pi)^n/(2*n!)*B_n(theta/(2*pi)) for 0 <= theta <= 2*pi, inside the interval for n = 1.
func bernoulliWave(n int, theta string) string {
	coefficients, err := bernoulliPolynomialCoefficients(n)
	if err != nil {
		return ""
	}
	scale := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Mul(big.NewInt(2), factorialBigInt(n)))
	if (n/2)%2 == 0 {
		scale.Neg(scale)
	}
	var parts []string
	for j := 0; j <= n; j++ {
		c := coefficients[j]
		if c == nil || c.Sign() == 0 {
			continue
		}
		c = new(big.Rat).Mul(c, scale)
		c.Mul(c, new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(n-j))))
		parts = append(parts, fmt.Sprintf("(%s)*pi^%d*%s^%d", c.RatString(), n-j, theta, j))
	}
	return strings.Join(parts, " + ")
}

// checkWaves compares the value with the terms at sample values of the symbols, to 9 digits, and a series to the
// accuracy of 400 terms. The formulas are theorems; this checks the reading and the printing.
func (p *sumProblem) checkWaves(text string, conditions []string) error {
	value, err := parseStandaloneExpr(text)
	if err != nil {
		return err
	}
	failed := errors.New("the closed form could not be checked against the terms added one by one")
	var limits []string
	if !p.hiInf {
		limits = sumSortedSymbols(p.k, p.hi)
	}
	names := slices.DeleteFunc(sumSortedSymbols(p.k, p.term, value), func(s string) bool { return s == "pi" || s == "e" || slices.Contains(limits, s) })
	checked := 0
	for i := int64(0); i < 4; i++ {
		put := func(e ast.Expr) ast.Expr {
			for j, name := range names {
				e = substituteSymbolAST(cloneExprAST(e), name, ast.NewNumberLiteral(big.NewRat(3+2*i+int64(5*j), 13)))
			}
			for _, name := range limits {
				e = substituteSymbolAST(cloneExprAST(e), name, sumIntLiteral(*p.loInt+2*i+1))
			}
			return e
		}
		got, _, ok := constantDigits(put(value))
		if !ok {
			continue
		}
		top := *p.loInt + 400
		if !p.hiInf {
			at, err := sumEvalExact(put(p.hi), nil)
			if err != nil {
				continue
			}
			if top, ok = sumRatInt64(at); !ok || top-*p.loInt > 400 {
				continue
			}
		}
		term := ast.Format(put(p.term))
		ev, err := NewAnswerEvaluator(term, p.k)
		if err != nil {
			return failed
		}
		// A series is compared with the mean of its partial sums, where the waves cancel.
		sum, partial := 0.0, 0.0
		for k := *p.loInt; k <= top; k++ {
			v := ev.Eval(map[string]complex128{p.k: complex(float64(k), 0)})
			if v.Err != "" {
				return failed
			}
			x, _ := v.Re.Float64()
			sum += x
			partial += sum
		}
		want, _ := got.Float64()
		tolerance := 1e-9
		if p.hiInf {
			sum, tolerance = partial/float64(top-*p.loInt+1), 0.03
		}
		if math.Abs(sum-want) > tolerance*(1+math.Abs(want)) {
			return fmt.Errorf("internal check failed: the terms do not add up to %s", text)
		}
		checked++
		if len(names)+len(limits) == 0 {
			return nil
		}
	}
	if checked < 2 {
		return failed
	}
	return nil
}

// ---- harmonic numbers ----

// harmonicNumbers sums A(k)*H(k) + B(k) for rational A and B, H(k) = 1 + 1/2 + ... + 1/k = digamma(k+1) + EulerGamma, by parts: with
// Q(k+1) - Q(k) = A(k),
//
//	sum A(k)*H(k) = Q(hi+1)*H(hi+1) - Q(lo)*H(lo) - sum Q(k+1)/(k+1).
//
// Q vanishes at 0, so that the last sum is one of a polynomial for a polynomial A.
func (p *sumProblem) harmonicNumbers() (*SumReport, error) {
	declined := errSumNoClosedForm
	if p.hi == nil || p.loInt == nil || *p.loInt < 0 || *p.loInt > 1000 {
		return nil, declined
	}
	const harmonic = "harmonicsymbol"
	ok, some := true, false
	term := mapExprAST(p.term, func(e ast.Expr) ast.Expr {
		call, isCall := e.(*ast.CallExpr)
		if !isCall || call.Callee == nil || len(call.Args) != 1 || !containsVariable(e, p.k) {
			return e
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "harmonic" && name != "digamma" && name != "psi" {
			ok = false
			return e
		}
		slope, offset, linear := linearIn(call.Args[0], p.k)
		by, isNumber := evalNumericRationalConstant(offset)
		one, isOne := evalNumericRationalConstant(slope)
		if !linear || !isNumber || !isOne || one.Cmp(big.NewRat(1, 1)) != 0 {
			ok = false
			return e
		}
		s, small := sumSmallInt(by, 40)
		if !small {
			ok = false
			return e
		}
		out := ast.Expr(ast.NewVariable(harmonic))
		if name != "harmonic" { // digamma(k+s) = H(k+s-1) - EulerGamma
			s--
			out = ast.NewSub(out, ast.NewVariable("EulerGamma"))
		}
		for i := 1; i <= s; i++ {
			out = ast.NewAdd(out, ast.NewDiv(sumIntLiteral(1), ast.NewAdd(ast.NewVariable(p.k), sumIntLiteral(int64(i)))))
		}
		for i := s; i < 0; i++ {
			out = ast.NewSub(out, ast.NewDiv(sumIntLiteral(1), ast.NewAdd(ast.NewVariable(p.k), sumIntLiteral(int64(i+1)))))
		}
		some = true
		return out
	})
	if !ok || !some {
		return nil, declined
	}
	rf, isRational := sumPlainRational(term, p.k)
	if !isRational {
		return nil, declined
	}
	rf = rf.Simplify()
	if rationalFuncDependsOnVar(NewRationalFunc(rf.Den, polyOne), harmonic) {
		return nil, declined
	}
	inH, err := polyMVToPolyOverFieldByVar(rf.Num, harmonic)
	if err != nil || inH.Degree() != 1 {
		return nil, declined
	}
	den := NewRationalFunc(rf.Den, polyOne)
	a := getCoefficientForNonlinear(inH, 1).Div(den).Simplify()
	b := getCoefficientForNonlinear(inH, 0).Div(den).Simplify()
	q, found, err := GosperSummationForRationalTerm(a, p.k)
	if err != nil || !found {
		return nil, declined
	}
	at := func(r *RationalFunc, v int64) (*RationalFunc, bool) {
		den := substitutedInteger(r.Den, p.k, v)
		if den.IsZero() {
			return nil, false
		}
		return NewRationalFunc(substitutedInteger(r.Num, p.k, v), den).Simplify(), true
	}
	if zero, ok := at(q, 0); ok {
		q = q.Sub(zero).Simplify()
	}
	next, err := algorithmHyperShiftRationalFunc(q, p.k, 1)
	if err != nil {
		return nil, declined
	}
	first, ok := at(q, *p.loInt)
	if !ok {
		return nil, declined
	}
	kPlusOne := NewRationalFunc(NewPolyVar(p.k), polyOne).Add(rationalOne)
	rest, err := sumClosedForm(b.Sub(next.Div(kPlusOne)).Simplify().String(), p.k, p.loText, p.hiText)
	if err != nil {
		return nil, err
	}
	start := new(big.Rat)
	for i := int64(1); i <= *p.loInt; i++ {
		start.Add(start, big.NewRat(1, i))
	}
	put := func(r *RationalFunc) (string, error) {
		return SubsExprString(r.Simplify().String(), map[string]string{p.k: "(" + p.hiText + ")"})
	}
	factor, err := put(next)
	if err != nil {
		return nil, err
	}
	end, err := put(next.Div(kPlusOne))
	if err != nil {
		return nil, err
	}
	free := sumTidied("(" + end + ") - (" + first.Mul(NewRationalConst(start)).Simplify().String() + ") + (" + rest.Result + ")")
	number := "(digamma(" + flatText(ast.NewAdd(p.hi, sumIntLiteral(1))) + ")+EulerGamma)"
	if result, err := FactorExprString(factor); err == nil && result != nil {
		factor = result.Text
	}
	text := "(" + factor + ")*" + number
	if !strings.ContainsAny(factor, "+-/ ") {
		text = factor + "*" + number
	} else if strings.HasPrefix(factor, "(") && strings.HasSuffix(factor, ")") && strings.Count(factor, "(") == 1 {
		text = factor + "*" + number
	}
	if free != "0" {
		if strings.HasPrefix(free, "-") {
			text += free
		} else {
			text += "+" + free
		}
	}
	conditions := []string{fmt.Sprintf("%s >= %d", sumConditionOperand(p.hi), *p.loInt-1)}
	for _, c := range rest.Conditions {
		if !slices.Contains(conditions, c) {
			conditions = append(conditions, c)
		}
	}
	if err := p.checkHarmonic(text); err != nil {
		return nil, err
	}
	return &SumReport{Result: sumTidyParens(text), Conditions: conditions}, nil
}

// checkHarmonic compares the value with the terms to 15 digits.
func (p *sumProblem) checkHarmonic(text string) error {
	failed := errors.New("the closed form could not be checked against the terms added one by one")
	value, err := parseStandaloneExpr(text)
	if err != nil {
		return err
	}
	summand := mapExprAST(p.term, func(e ast.Expr) ast.Expr {
		if call, ok := e.(*ast.CallExpr); ok && call.Callee != nil && strings.EqualFold(call.Callee.Name, "harmonic") && len(call.Args) == 1 {
			return ast.NewAdd(waveCall("digamma", ast.NewAdd(call.Args[0], sumIntLiteral(1))), ast.NewVariable("EulerGamma"))
		}
		return e
	})
	limits := sumSortedSymbols(p.k, p.hi)
	names := slices.DeleteFunc(sumSortedSymbols(p.k, summand, value), func(s string) bool {
		return s == "pi" || s == "e" || s == "EulerGamma" || slices.Contains(limits, s)
	})
	checked := 0
	for i := int64(0); i < 5; i++ {
		put := func(e ast.Expr) ast.Expr {
			for j, name := range names {
				e = substituteSymbolAST(cloneExprAST(e), name, ast.NewNumberLiteral(big.NewRat(3+2*i+int64(5*j), 13)))
			}
			for _, name := range limits {
				e = substituteSymbolAST(cloneExprAST(e), name, sumIntLiteral(*p.loInt+i))
			}
			return e
		}
		at, err := sumEvalExact(put(p.hi), nil)
		if err != nil {
			continue
		}
		top, ok := sumRatInt64(at)
		if !ok || top-*p.loInt > 60 {
			continue
		}
		sum := new(big.Rat)
		for k := *p.loInt; k <= top; k++ {
			v, _, ok := constantDigits(substituteSymbolAST(put(summand), p.k, sumIntLiteral(k)))
			if !ok {
				return failed
			}
			sum.Add(sum, v)
		}
		got, _, ok := constantDigits(put(value))
		if !ok {
			return failed
		}
		if got.Sub(got, sum).Abs(got).Cmp(big.NewRat(1, 1e15)) > 0 {
			return fmt.Errorf("internal check failed: the terms do not add up to %s", text)
		}
		checked++
	}
	if checked < 2 {
		return failed
	}
	return nil
}
