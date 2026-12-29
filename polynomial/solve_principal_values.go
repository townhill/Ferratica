package polynomial

// Exact decisions about the constants that the equation solvers meet: is it zero, and is it a
// value of a function on its principal branch? They decide which candidates of an inversion are
// solutions, so a constant that is merely small must not be taken for zero: sqrt(x) = -1/10^30
// has no solution, although its candidate x = 1/10^60 leaves a residual of only 2/10^30.
//
// "Zero" is proved by expansion (solveConstantPoly) or by the certified simplifier. "Not zero",
// and on which side of a branch cut a constant lies, is proved by rigorous enclosures
// (constant_enclosure.go) of its real and its imaginary part. A constant whose parts are not
// known, such as one with log(1+i) in it, is enclosed as a complex number (solve_against_zero.go); its
// phase is read off its 256-bit value when that is not small beside the terms of the constant.
//
// The branches are the principal ones, -pi < arg z <= pi (Corless and Jeffrey, The Unwinding
// Number, SIGSAM Bulletin 30(2), 1996, p.28): log has its imaginary part in (-pi, pi], and the
// principal q-th root its argument in (-pi/q, pi/q]. The strips of arcsin, arccos and arctan are
// those of the NIST Handbook, section 4.23.

import (
	"fmt"
	"math"
	"math/big"

	"ferratica/ast"
)

// solveConstantParts writes a constant as re + im*i with real expressions, nil for a part that is
// exactly zero. That the expressions are real is only established when they can be enclosed.
func solveConstantParts(text string) (re, im ast.Expr, ok bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, nil, false
	}
	p, g, _, err := solveConstantPoly(ast.Format(mapExprAST(parsed, solveNegativeSquareRoot)))
	if err != nil {
		return nil, nil, false
	}
	parts := map[int]*spPoly{0: p}
	if gi, has := g.index["i"]; has {
		parts, _ = spCoefficientsIn(p, gi)
	}
	read := func(part *spPoly) (ast.Expr, bool) {
		if part == nil || part.isZero() {
			return nil, true
		}
		text, _ := part.format(g)
		e, err := parseStandaloneExpr(text)
		return e, err == nil
	}
	re, okRe := read(parts[0])
	im, okIm := read(parts[1])
	return re, im, okRe && okIm
}

// solveNegativeSquareRoot rewrites sqrt(q) as i*sqrt(-q) for a rational q < 0, which is its
// principal value.
func solveNegativeSquareRoot(e ast.Expr) ast.Expr {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee.Name != "sqrt" || len(call.Args) != 1 {
		return e
	}
	q, ok := solveGaussianRational(call.Args[0])
	if !ok || q[1].Sign() != 0 || q[0].Sign() >= 0 {
		return e
	}
	return ast.NewMul(ast.NewVariable("i"), ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).Neg(q[0]))))
}

// solveRealSign is the sign of a real part from solveConstantParts, when it is proved.
func solveRealSign(e ast.Expr) (sign int, ok bool) {
	if e == nil {
		return 0, true
	}
	for _, prec := range constantEnclosurePrecisions {
		iv, ok := constantEnclosure(e, nil, prec)
		switch {
		case !ok:
			return 0, false
		case iv.lo.Sign() > 0:
			return 1, true
		case iv.hi.Sign() < 0:
			return -1, true
		}
	}
	return 0, false
}

// solveCompareReal is the sign of part - bound for a real part and a constant bound such as pi.
func solveCompareReal(part ast.Expr, bound string) (sign int, ok bool) {
	text := "0"
	if part != nil {
		text = ast.Format(part)
	}
	re, im, ok := solveConstantParts("(" + text + ") - (" + bound + ")")
	if !ok || im != nil {
		return 0, false
	}
	return solveRealSign(re)
}

// solveProvedNonzero reports that a constant is proved different from zero.
func solveProvedNonzero(text string) bool {
	if solvePartsProvedNonzero(text) {
		return true
	}
	e, err := parseStandaloneExpr(text)
	return err == nil && ballAgainstZero(e, nil) == zeroFails
}

func solvePartsProvedNonzero(text string) bool {
	re, im, ok := solveConstantParts(text)
	if !ok {
		return false
	}
	signRe, okRe := solveRealSign(re)
	signIm, okIm := solveRealSign(im)
	// Both parts must be real for either to say anything.
	if (!okRe && !solveIsEnclosed(re)) || (!okIm && !solveIsEnclosed(im)) {
		return false
	}
	return okRe && signRe != 0 || okIm && signIm != 0
}

func solveIsEnclosed(e ast.Expr) bool {
	if e == nil {
		return true
	}
	_, ok := constantEnclosure(e, nil, constantEnclosurePrecisions[0])
	return ok
}

func solveProvedZero(text string) bool {
	if p, _, _, err := solveConstantPoly(text); err == nil && p.isZero() {
		return true
	}
	s, err := SimplifyAutoString(text)
	return err == nil && s == "0"
}

// solveDecideZero decides whether a constant is zero, and fails when neither is established.
func solveDecideZero(text string) (bool, error) {
	if e, err := parseStandaloneExpr(text); err == nil && holdsRootNumber(e) {
		if _, v, err := algebraicConstantField(e); err == nil {
			return len(v) == 0, nil
		}
	}
	if solveProvedNonzero(text) {
		return false, nil
	}
	if v, ok := constantAnswerValue(text, nil); ok && solveAgainstZero(text, nil, v) == zeroFails {
		return false, nil
	}
	if solveProvedZero(text) {
		return true, nil
	}
	return false, fmt.Errorf("whether %s vanishes is not decided", text)
}

// solvePhase is the argument of a nonzero constant to about 60 bits, from enclosures whose width
// is far below the size of the constant, however small that is.
func solvePhase(re, im ast.Expr) (float64, bool) {
	enclose := func(e ast.Expr, prec uint) (fiv, bool) {
		if e == nil {
			return fiv{new(big.Float), new(big.Float)}, true
		}
		return constantEnclosure(e, nil, prec)
	}
	for _, prec := range constantEnclosurePrecisions {
		x, okX := enclose(re, prec)
		y, okY := enclose(im, prec)
		if !okX || !okY {
			return 0, false
		}
		size := floatMax(absUpper(x), absUpper(y))
		if size.Sign() == 0 {
			return 0, false
		}
		narrow := func(a fiv) bool {
			width := new(big.Float).SetPrec(prec).Sub(a.hi, a.lo)
			return width.SetMantExp(width, 60).Cmp(size) <= 0
		}
		if !narrow(x) || !narrow(y) {
			continue
		}
		a, _ := new(big.Float).Quo(x.lo, size).Float64()
		b, _ := new(big.Float).Quo(y.lo, size).Float64()
		return math.Atan2(b, a), true
	}
	return 0, false
}

// solveIsPrincipalRoot decides whether a constant is the principal q-th root of its q-th power,
// q >= 2. decided is false when that is not established.
func solveIsPrincipalRoot(value string, q int) (principal, decided bool) {
	var angle float64
	re, im, ok := solveConstantParts(value)
	if ok {
		angle, ok = solvePhase(re, im)
	}
	if !ok {
		phase, hasPhase := clearPhase(value)
		switch {
		case hasPhase:
			angle = phase
		case solveProvedZero(value):
			return true, true // 0 is the only root of 0
		default:
			return false, false
		}
	}
	limit := math.Pi / float64(q)
	switch {
	case math.Abs(angle) < limit-1e-12:
		return true, true
	case math.Abs(angle) > limit+1e-12:
		return false, true
	}
	// Within 1e-12 of an edge of the sector the q-th power is next to the negative real axis, or on
	// it, and the side it is on decides: with the angle pi/q + d the imaginary part of the power has
	// the sign of -d, and with -pi/q + d as well. The upper edge itself belongs to the sector.
	if q > solveMaxEdgePower {
		return false, false
	}
	_, im, ok = solveConstantParts(fmt.Sprintf("(%s)^%d", value, q))
	side, okSide := solveRealSign(im)
	if !ok || !okSide {
		return false, false
	}
	return angle > 0 && side >= 0 || angle < 0 && side < 0, true
}

// solveMaxEdgePower bounds the powers that solveIsPrincipalRoot expands.
const solveMaxEdgePower = 1 << 10

// solveIsPrincipalValue decides whether a constant r is a value of the function name, which is log
// or an inverse trigonometric function: then name(u) = r exactly when u is the inverse function
// at r. decided is false for an r on the boundary of the strip of an inverse trigonometric
// function, and for one whose place is not established. It fails where the numeric check of the
// candidate, which has to decide then, could not see a wrong one.
func solveIsPrincipalValue(name, r string) (principal, decided bool, err error) {
	re, im, ok := solveConstantParts(r)
	if !ok {
		return false, false, nil
	}
	part, lower, upper := re, "-pi/2", "pi/2"
	switch name {
	case "log":
		part, lower, upper = im, "-pi", "pi"
	case "arccos":
		lower, upper = "0", "pi"
	}
	low, okLow := solveCompareReal(part, lower)
	high, okHigh := solveCompareReal(part, upper)
	switch {
	case okLow && low < 0 || okHigh && high > 0:
		return false, true, nil
	case !okLow || !okHigh:
		return false, false, nil
	case name == "log":
		return low > 0, true, nil // -pi < Im log <= pi
	case low > 0 && high < 0:
		return true, true, nil
	}
	// On the boundary only one of r and its mirror image is a value. They differ by twice the
	// imaginary part, which the numeric check must be able to see.
	if v, ok := systemValue(r, nil); im != nil && (!ok || math.Abs(imag(v)) < 1e-10) {
		return false, false, fmt.Errorf("%w: whether %s is a value of %s is not decided", ErrSolveDeclined, r, name)
	}
	return false, false, nil
}
