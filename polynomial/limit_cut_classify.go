package polynomial

// Where the argument of a principal function sits relative to its branch cut at the limit point
// (Ferratica-rzjxy, Ferratica-skroc).
//
// A principal function f(u) is analytic off its cut, and its value ON the closed cut is the limit
// from one side only. The limit engine's value-reading routes (direct substitution, L'Hopital, the
// series fallback) therefore read the wrong value of f(u(x)) at p whenever u(p) is on the cut and
// u leaves the cut on the other side: sqrt((x+i)^2) at 0 was i, asin(2+i*x) at 0 was arcsin(2).
//
// Cuts (NIST Handbook of Mathematical Functions, Fig 4.23.1 and Fig 4.37.1; Corless-Jeffrey, The
// Unwinding Number, SIGSAM Bulletin 30(2) (1996), p.28 for sqrt and log):
//
//	sqrt, log, R^e (e rational, not an integer)   (-inf, 0)
//	arcsin, arccos, arctanh                       (-inf, -1] U [1, inf)
//	arctan, arcsinh                               imaginary axis, |Im| >= 1
//	arccsc, arcsec, arccoth                       [-1, 1]
//	arccot, arccsch                               imaginary segment [-i, i]
//	arccosh                                       (-inf, 1]
//	arcsech                                       (-inf, 0] U [1, inf)  (the cut (-inf,0] U (1,inf), taken closed)
//
// The argument is classified with the Q(i)[t] model of limit_cut_model.go: its value at p is
// nLead/dLead, and it is "on the cut" only if the coordinate transverse to the cut axis is
// identically 0 and the coordinate along it falls in the cut. A parameter makes the value generic:
//
//   - a nonzero transverse polynomial (a + i*b with b a nonzero polynomial) is off the axis for
//     generic parameters and is left alone;
//   - a transverse part that is identically 0 and an along-axis value that is a parameter
//     polynomial is on the cut unless its sign is PROVED (cutQSignOf, negative-real cut only);
//     every other function declines, since a real parameter can be anywhere on the axis.
//
// At a REAL point the variable is real: an argument that is real-valued for real x cannot leave the
// axis, so the function is continuous there (an exact decision, no decline), and the square root,
// logarithm and powers are resolved per side (limit_cut_root_real_point.go); the inverse functions
// only DECLINE. At a NON-REAL point the variable is complex, a nonconstant analytic argument takes
// values on both sides of the cut near p (open mapping), and every function on its cut declines.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// limitCutSpec describes one cut: the axis it lies on and the closed set on that axis.
type limitCutSpec struct {
	// imagAxis: the cut lies on the imaginary axis; otherwise on the real axis.
	imagAxis bool
	// negReal: the cut is (-inf,0), the square root / logarithm / power cut. Only this cut is
	// resolved per side and only here is a parameter's sign proved (cutQSignOf).
	negReal bool
	// onSet decides the closed set exactly from the coordinate along the axis.
	onSet func(s *big.Rat) bool
	// offIv reports that every coordinate in the rigorous enclosure [lo, hi] lies OUTSIDE the closed
	// set. It is the only way a value that is not an exact Gaussian rational is shown off the cut.
	offIv func(lo, hi *big.Float) bool
}

func limitCutFloatOne() *big.Float { return new(big.Float).SetInt64(1) }

func limitCutAbsSet(imag, atLeast bool) *limitCutSpec {
	one := big.NewRat(1, 1)
	return &limitCutSpec{
		imagAxis: imag,
		onSet: func(s *big.Rat) bool {
			c := new(big.Rat).Abs(s).Cmp(one)
			if atLeast {
				return c >= 0
			}
			return c <= 0
		},
		offIv: func(lo, hi *big.Float) bool {
			negOne := new(big.Float).Neg(limitCutFloatOne())
			if atLeast {
				return lo.Cmp(negOne) > 0 && hi.Cmp(limitCutFloatOne()) < 0 // |s| < 1
			}
			return lo.Cmp(limitCutFloatOne()) > 0 || hi.Cmp(negOne) < 0 // |s| > 1
		},
	}
}

var (
	limitCutSpecNegReal = &limitCutSpec{
		negReal: true,
		onSet:   func(s *big.Rat) bool { return s.Sign() < 0 },
		offIv:   func(lo, _ *big.Float) bool { return lo.Sign() >= 0 },
	}
	limitCutSpecReal1Out = limitCutAbsSet(false, true)  // |s| >= 1 on the real axis
	limitCutSpecImag1Out = limitCutAbsSet(true, true)   // |s| >= 1 on the imaginary axis
	limitCutSpecReal1In  = limitCutAbsSet(false, false) // |s| <= 1 on the real axis
	limitCutSpecImag1In  = limitCutAbsSet(true, false)  // |s| <= 1 on the imaginary axis
	limitCutSpecArccosh  = &limitCutSpec{
		onSet: func(s *big.Rat) bool { return s.Cmp(big.NewRat(1, 1)) <= 0 },
		offIv: func(lo, _ *big.Float) bool { return lo.Cmp(limitCutFloatOne()) > 0 },
	}
	limitCutSpecArcsech = &limitCutSpec{
		onSet: func(s *big.Rat) bool { return s.Sign() <= 0 || s.Cmp(big.NewRat(1, 1)) >= 0 },
		offIv: func(lo, hi *big.Float) bool { return lo.Sign() > 0 && hi.Cmp(limitCutFloatOne()) < 0 },
	}
	limitCutInverseSpecs  = map[string]*limitCutSpec{}
	limitCutInverseGroups = []struct {
		spec  *limitCutSpec
		names []string
	}{
		{limitCutSpecReal1Out, []string{"asin", "arcsin", "acos", "arccos", "atanh", "arctanh", "artanh"}},
		{limitCutSpecImag1Out, []string{"atan", "arctan", "asinh", "arcsinh", "arsinh"}},
		{limitCutSpecReal1In, []string{"asec", "arcsec", "acsc", "arccsc", "acoth", "arccoth", "arcoth"}},
		{limitCutSpecImag1In, []string{"acot", "arccot", "acsch", "arccsch", "arcsch"}},
		{limitCutSpecArccosh, []string{"acosh", "arccosh", "arcosh"}},
		{limitCutSpecArcsech, []string{"asech", "arcsech", "arsech"}},
	}
)

func init() {
	for _, g := range limitCutInverseGroups {
		for _, name := range g.names {
			limitCutInverseSpecs[name] = g.spec
		}
	}
}

// limitCutInverseSpec is the cut of an inverse trigonometric or hyperbolic function by name.
func limitCutInverseSpec(name string) (*limitCutSpec, bool) {
	spec, ok := limitCutInverseSpecs[strings.ToLower(strings.TrimSpace(name))]
	return spec, ok
}

// limitCutStatus is the classification of one argument at the limit point.
type limitCutStatus int

const (
	// limitCutNone: the function is continuous at p as far as the cut goes (the argument is
	// real-valued, constant, off the cut, or at a value where the function is continuous).
	limitCutNone limitCutStatus = iota
	// limitCutBlocked: the argument is on the cut, or may be, and the side is not decided (or the
	// function is only declined). The limit must decline.
	limitCutBlocked
	// limitCutResolved: negative-real cut at a real point with the sign of Im u decided on each side.
	limitCutResolved
)

type limitCutVerdict struct {
	status      limitCutStatus
	right, left int
}

// limitCutArgVerdict classifies the argument arg of a function with the cut spec at the finite
// point. realPoint selects the real-variable rule (see the file comment).
func limitCutArgVerdict(arg ast.Expr, variable string, point ast.Expr, spec *limitCutSpec, realPoint bool) limitCutVerdict {
	none := limitCutVerdict{status: limitCutNone}
	blocked := limitCutVerdict{status: limitCutBlocked}
	if arg == nil || spec == nil || !containsVariable(arg, variable) {
		return none
	}
	if realPoint && isProvablyRealValuedExpr(arg) {
		return none
	}
	shift, ok := cutPointGaussian(point)
	if !ok || (realPoint && len(shift.im) != 0) {
		return limitCutFallbackVerdict(arg, variable, point, spec)
	}
	conv := &cutConv{variable: variable, shift: shift}
	rat := conv.conv(arg)
	if conv.failed {
		return limitCutFallbackVerdict(arg, variable, point, spec)
	}
	// nc = N*conj(D): Im u = Im(nc)/|D|^2 for real t.
	nc := cutPMul(rat.n, cutPConj(rat.d))
	if realPoint {
		realValued := true
		for _, c := range nc {
			if len(c.im) != 0 {
				realValued = false
				break
			}
		}
		if realValued {
			// u is real for real x: it cannot leave the axis, and f restricted to it is continuous.
			return none
		}
	}
	vN, nLead, vD, dLead, found := rat.leads()
	if !found {
		return none // u is identically 0 or undefined: no limit question
	}
	var axis, transverse, den cutQ
	switch {
	case vN > vD: // u(p) = 0
		axis, transverse, den = cutQ{}, cutQ{}, cutQConst(big.NewRat(1, 1))
	case vN < vD: // a pole: u(p) is not a finite point of the cut
		return none
	default:
		prod := nLead.mul(dLead.conj())
		den = dLead.mul(dLead.conj()).re
		axis, transverse = prod.re, prod.im
		if spec.imagAxis {
			axis, transverse = prod.im, prod.re
		}
	}
	if len(transverse) != 0 {
		return none // off the axis (for generic parameters): not on the cut
	}
	axisC, okA := axis.constant()
	denC, okD := den.constant()
	exact := okA && okD && denC.Sign() > 0
	on, strict := false, true
	switch {
	case exact:
		on = spec.onSet(new(big.Rat).Quo(axisC, denC))
	case spec.negReal:
		sign, isStrict, proved := cutQSignOf(axis)
		if !proved {
			return blocked
		}
		on, strict = sign < 0, isStrict
	default:
		return blocked // a real parameter can be anywhere on the axis
	}
	if !on {
		return none
	}
	if !realPoint || !spec.negReal || !strict {
		return blocked
	}
	// Per side: the lowest term c*t^k of Im(nc) fixes the sign of Im u on each side of p.
	for k, c := range nc {
		if len(c.im) == 0 {
			continue
		}
		sign, isStrict, proved := cutQSignOf(c.im)
		if !proved || !isStrict || sign == 0 {
			return blocked
		}
		left := sign
		if k%2 == 1 {
			left = -sign
		}
		return limitCutVerdict{status: limitCutResolved, right: sign, left: left}
	}
	return none
}

// limitCutValueProvablyOffCut reports whether the constant value is PROVED off the cut of spec:
// an exact Gaussian rational off it, or a constant whose real and imaginary parts (split without a
// branch choice, limitRealImagSplit) have rigorous enclosures that show the transverse coordinate
// nonzero or the coordinate along the axis outside the closed set. A value read only
// approximately is never shown off the cut: that is the direction in which a wrong answer is
// returned, and the numeric near-axis test of earlier versions took it.
func limitCutValueProvablyOffCut(value ast.Expr, spec *limitCutSpec) bool {
	if re, im, ok := limitGaussianCollapse(value); ok {
		axis, transverse := re, im
		if spec.imagAxis {
			axis, transverse = im, re
		}
		return transverse.Sign() != 0 || !spec.onSet(axis)
	}
	split, ok := limitRealImagSplit(value)
	if !ok {
		return false
	}
	// Both parts are enclosed at the same precision before either is read (limitSplitEnclose):
	// -1 + sqrt(-1) - i is -1, ON the cut, but splits as (-1 + sqrt(-1), -1), whose exact
	// imaginary part alone would put it off the axis.
	for _, prec := range constantEnclosurePrecisions {
		re, im, ok := limitSplitEnclose(split, prec)
		if !ok {
			continue
		}
		axis, transverse := re, im
		if spec.imagAxis {
			axis, transverse = im, re
		}
		if transverse.lo.Sign() > 0 || transverse.hi.Sign() < 0 || spec.offIv(axis.lo, axis.hi) {
			return true
		}
	}
	return false
}

// limitCutHasFreeParameter reports whether expr mentions a symbol other than i, pi and e, the last
// two spelled exactly as the builder reads them (E, Pi and PI are ordinary symbols).
func limitCutHasFreeParameter(expr ast.Expr) bool {
	for name := range collectSymbolNameSet(expr) {
		if !isImaginaryUnitSymbolName(name) && name != "pi" && !isEulerSymbolName(name) {
			return true
		}
	}
	return false
}

// limitCutFallbackVerdict classifies an argument the rational model does not cover (a function
// call, a fractional power, a point such as sqrt(2)). The value at p must be PROVED off the cut
// (limitCutValueProvablyOffCut) for the function to be read as continuous; an exact value on the
// cut, and a value that is neither proved off the cut nor on it, decline. A value with a free
// parameter cannot be read: where it is real and the cut meets the real axis it declines
// (asin(a*cos(x) + i*x) at 0 is arcsin(a) only for |a| < 1), and otherwise it is taken as generic,
// off the axes, as the model does for a parameter in the transverse coordinate.
func limitCutFallbackVerdict(arg ast.Expr, variable string, point ast.Expr, spec *limitCutSpec) limitCutVerdict {
	value := substituteSymbolAST(cloneExprAST(arg), variable, cloneExprAST(point))
	// a*0 -> 0 and sin(0) -> 0 first, so a parameter that multiplies the shift drops out.
	value = simplifyKnownConstantCallsAST(rewriteNeutralElements(foldKnownZeroValues(value)))
	if limitCutValueProvablyOffCut(value, spec) {
		return limitCutVerdict{status: limitCutNone}
	}
	if limitCutHasFreeParameter(value) {
		return limitCutParamValueVerdict(value, spec)
	}
	return limitCutVerdict{status: limitCutBlocked}
}

// limitCutParamValueVerdict classifies a value at p that involves free real parameters by the rule
// of the rational model (limitCutArgVerdict): a value whose coordinate transverse to the cut's axis
// is a NONZERO polynomial in the parameters is off the axis for generic parameters and is left
// alone; a value on the axis is off the cut only where the sign of its coordinate along the negative
// real axis is proved (cutQSignOf); everything else, and anything the model cannot read, declines.
// A real value a, or an imaginary one i*a, can lie anywhere on its axis: i*a is on the cut of arctan
// for |a| >= 1, so atan(a*i*cos(x)+x) at 0 is not arctan(i*a) in general.
func limitCutParamValueVerdict(value ast.Expr, spec *limitCutSpec) limitCutVerdict {
	none := limitCutVerdict{status: limitCutNone}
	blocked := limitCutVerdict{status: limitCutBlocked}
	conv := &cutConv{}
	r := conv.conv(value)
	if conv.failed || len(r.n) > 1 || len(r.d) != 1 {
		return blocked
	}
	if len(r.n) == 0 {
		if spec.onSet(new(big.Rat)) {
			return blocked
		}
		return none
	}
	// value = N/D = N*conj(D)/|D|^2 with |D|^2 > 0 wherever the value is defined.
	prod := r.n[0].mul(r.d[0].conj())
	den := r.d[0].mul(r.d[0].conj()).re
	axis, transverse := prod.re, prod.im
	if spec.imagAxis {
		axis, transverse = prod.im, prod.re
	}
	if len(transverse) != 0 {
		return none
	}
	axisC, okA := axis.constant()
	denC, okD := den.constant()
	if okA && okD && denC.Sign() > 0 {
		if spec.onSet(new(big.Rat).Quo(axisC, denC)) {
			return blocked
		}
		return none
	}
	if spec.negReal {
		if sign, _, proved := cutQSignOf(axis); proved && sign >= 0 {
			return none
		}
	}
	return blocked
}

// limitCutBlocksAtNonRealPoint reports whether expr contains a square root, logarithm, power with a
// rational non-integer exponent, or inverse trigonometric or hyperbolic function whose argument
// depends on the variable and takes a value ON the function's cut at the non-real point. The
// variable is complex there, so the argument reaches both sides of the cut and the substituted value
// is read from one of them (sqrt(x-i-1) at i-1 gave sqrt(-2)). R(p) = 0 is not on the (-inf,0) cut.
// The sqrt(s^2) sign rule of limit_sqrt_complex_point.go has already rewritten every radical it
// decides, and what remains of it is on the cut or undecided, so the two agree.
func limitCutBlocksAtNonRealPoint(expr ast.Expr, variable string, point ast.Expr) bool {
	check := func(arg ast.Expr, spec *limitCutSpec) bool {
		return limitCutArgVerdict(arg, variable, point, spec, false).status != limitCutNone
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitCutBlocksAtNonRealPoint(n.Expr, variable, point)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow && limitCutIsRationalNonIntegerExponent(n.Right) && check(n.Left, limitCutSpecNegReal) {
			return true
		}
		return limitCutBlocksAtNonRealPoint(n.Left, variable, point) || limitCutBlocksAtNonRealPoint(n.Right, variable, point)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		if len(n.Args) == 1 {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			switch name {
			case "sqrt", "log", "ln":
				if check(n.Args[0], limitCutSpecNegReal) {
					return true
				}
			default:
				if spec, ok := limitCutInverseSpec(name); ok && check(n.Args[0], spec) {
					return true
				}
			}
		}
		for _, arg := range n.Args {
			if limitCutBlocksAtNonRealPoint(arg, variable, point) {
				return true
			}
		}
	}
	return false
}

// limitCutIsRationalNonIntegerExponent reports whether e is an exact rational that is not an integer.
func limitCutIsRationalNonIntegerExponent(e ast.Expr) bool {
	v, ok := evalNumericRationalConstant(e)
	return ok && v != nil && !v.IsInt()
}

// limitCutConstantProvablyOffNegativeAxis reports whether the constant given as text is PROVED not a
// negative real (limitCutValueProvablyOffCut): the principal log is then continuous at it. A text
// with a free parameter, or a value that is neither proved off the axis nor exactly on it, is not
// proved, and the caller leaves the decision to the finite-point cut resolution.
func limitCutConstantProvablyOffNegativeAxis(text string) bool {
	parsed, err := parseStandaloneExpr(strings.TrimSpace(text))
	if err != nil || limitCutHasFreeParameter(parsed) {
		return false
	}
	return limitCutValueProvablyOffCut(parsed, limitCutSpecNegReal)
}
