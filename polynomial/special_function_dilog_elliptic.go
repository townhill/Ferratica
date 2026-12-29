package polynomial

// Complex128 values and forward-mode derivatives of the dilogarithm and of the incomplete elliptic
// integral of the second kind, for cdEval (complex_ad_verifier.go). Neither had an evaluator, so an
// answer in polylog(2, z) or elliptic_e(phi, m) could only be declined by the complex-AD certificate.
//
// Dilogarithm, NIST Handbook 25.12 (principal branch, cut [1, +inf), 25.12(i)):
//
//	Li_2(z) = -int_0^z ln(1-t)/t dt                           (25.12.2), so D Li_2(z) = -ln(1-z)/z
//	Li_2(z) + Li_2(1/z) = -pi^2/6 - ln(-z)^2/2                (25.12.4, inversion)
//	Li_2(z) + Li_2(1-z) = pi^2/6 - ln(z) ln(1-z)              (25.12.6, reflection)
//
// With t = 1 - e^(-v), (25.12.2) becomes Li_2(z) = int_0^u v/(e^v - 1) dv for u = -ln(1-z), and the
// generating function of the Bernoulli numbers (24.2.1) integrates term by term to
//
//	Li_2(z) = sum_{n>=0} B_n u^(n+1) / ((n+1) n!),   |u| < 2 pi.
//
// Inversion maps |z| > 1 into the unit disc and reflection maps Re z > 1/2 to Re z <= 1/2; there
// |u| <= |ln 2 + i atan 2| < 1.31, so the series gains a factor of about 5 per term.
//
// On the cut the value is the limit from BELOW (Im z -> 0-), which is what principal logarithms give
// in (25.12.2): ln(1-z) = ln|1-z| + i pi for real z > 1. It is the repo's convention for the cuts
// [1, +inf) of arcsin and arctanh as well (inverse_function_cuts.go), and Im Li_2(x) = -pi ln x there.
//
// Incomplete elliptic integral of the second kind, PARAMETER convention (m = k^2), as
// buildEllipticE (builder_special.go) and RUBI's elliptic_e(phi, m) read it:
//
//	E(phi | m) = int_0^phi sqrt(1 - m sin(t)^2) dt            (NIST 19.2.5), D_phi E = sqrt(1 - m sin(phi)^2)
//	E(phi | m) = s R_F(c^2, D, 1) - (m/3) s^3 R_D(c^2, D, 1)  (19.25.9, with R_F and R_D homogeneous
//	             s = sin phi, c = cos phi, D = 1 - m s^2        of degrees -1/2 and -3/2)
//
// R_F and R_D are computed by Carlson's duplication (19.36(i)), which is valid for complex arguments
// off the negative real axis. In the strip |Re phi| < pi/2, minus the real segments where D < 0, the
// right-hand side is analytic and equals the integral near 0; that domain is star-shaped about 0, so
// it equals the integral of the PRINCIPAL square root along the ray from 0 everywhere on it. On those
// real segments (m > 1, |sin phi| > 1/sqrt(m)) the principal root of a negative number is +i sqrt|D|,
// which is the integral of the principal root along the real axis: E(pi/2 | 2) = 0.599(1 + i).
// Outside the strip the value is defined by E(phi + k pi | m) = E(phi | m) + 2k E(pi/2 | m), exact
// for the real-axis integral because the principal root is pi-periodic. The derivative is the
// principal root everywhere, so every branch chosen here is a local antiderivative of it. The lines
// Re phi = pi/2 + k pi off the real axis put c^2 on Carlson's cut and are declined.
//
// A COMPLEX constant m takes the same Carlson form as its definition (principal roots in the duplication):
// analytic in phi off the curves {phi : m sin(phi)^2 in [1, +inf)}, where it is DISCONTINUOUS (the principal
// root of D changes sign) and within rounding of which it is declined, with D_phi E the principal root and
// equal to the integral 19.2.5 along the straight path from 0 whenever D stays off the closed negative real
// axis on the path; see special_function_elliptic_f_pi.go. A real m keeps the convention above. m = 1 is E(phi | 1) = sin(phi) on the strip, taken directly because
// R_F(0, 0, 1) is infinite at phi = pi/2.

import (
	"fmt"
	"math"
	"math/cmplx"

	"ferratica/ast"
)

const (
	dilogZetaTwo        = math.Pi * math.Pi / 6
	dilogSmallArgument  = 1e-4
	dilogSeriesRelative = 1e-17
	carlsonMaxSteps     = 100
	carlsonRelTolerance = 1e-16
)

// dilogBernoulliEven holds B_2, B_4, ..., B_32.
var dilogBernoulliEven = [...]float64{
	1.0 / 6, -1.0 / 30, 1.0 / 42, -1.0 / 30, 5.0 / 66, -691.0 / 2730, 7.0 / 6, -3617.0 / 510,
	43867.0 / 798, -174611.0 / 330, 854513.0 / 138, -236364091.0 / 2730, 8553103.0 / 6,
	-23749461029.0 / 870, 8615841276005.0 / 14322, -7709321041217.0 / 510,
}

// cmplxPlusZeroImag turns an imaginary part of -0 into +0, so that a principal root or logarithm of a
// negative real takes the value of the closed side of its cut (arg = +pi).
func cmplxPlusZeroImag(z complex128) complex128 {
	if imag(z) == 0 {
		return complex(real(z), 0)
	}
	return z
}

// dilogSeries sums the Bernoulli series for |z| <= 1, Re z <= 1/2.
func dilogSeries(z complex128) complex128 {
	if cmplx.Abs(z) < dilogSmallArgument {
		// z + z^2/4 + z^3/9 + z^4/16 + z^5/25; the next term is below 1e-25 relative.
		return z * (1 + z*(0.25+z*(1.0/9+z*(1.0/16+z/25))))
	}
	u := -cmplx.Log(1 - z)
	u2 := u * u
	sum := u - u2/4 // n = 0 and n = 1 (B_0 = 1, B_1 = -1/2)
	power := u      // u^(n+1)/n!, here at n = 0
	for k, bernoulli := range dilogBernoulliEven {
		n := float64(2 * (k + 1))
		power *= u2 / complex(n*(n-1), 0)
		term := complex(bernoulli/(n+1), 0) * power
		sum += term
		if cmplx.Abs(term) <= dilogSeriesRelative*cmplx.Abs(sum) {
			break
		}
	}
	return sum
}

// cmplxDilog returns the principal Li_2(z); on the cut [1, +inf) it is the limit from below.
// A NaN or infinite z gives NaN.
func cmplxDilog(z complex128) complex128 {
	if cmplx.IsNaN(z) || cmplx.IsInf(z) {
		return cmplx.NaN()
	}
	if z == 0 {
		return 0
	}
	if cmplx.Abs(z) > 1 {
		// ln(-z) with arg in (-pi, pi]; for real z > 1 that is ln z + i pi, the limit from below.
		l := cmplx.Log(cmplxPlusZeroImag(-z))
		if imag(z) == 0 && real(z) > 0 {
			l = complex(math.Log(real(z)), math.Pi)
		}
		// Not a recursive call: for |z| within a rounding error of 1 the computed |1/z| can exceed 1 as
		// well, and the inversion then alternated without end (stack overflow at 0.5973...+0.8020...i).
		return complex(-dilogZetaTwo, 0) - l*l/2 - cmplxDilogUnitDisc(1/z)
	}
	return cmplxDilogUnitDisc(z)
}

// cmplxDilogUnitDisc is Li_2(z) for |z| <= 1, and for |z| above 1 by a rounding error only: both
// expansions below converge there (|z| <= 1 with Re z <= 1/2, or |1-z| <= 1 with Re z > 1/2).
func cmplxDilogUnitDisc(z complex128) complex128 {
	if real(z) > 0.5 {
		w := 1 - z
		if w == 0 {
			return complex(dilogZetaTwo, 0)
		}
		return complex(dilogZetaTwo, 0) - cmplx.Log(z)*cmplx.Log(w) - dilogSeries(w)
	}
	return dilogSeries(z)
}

// dilogLogOneMinus returns ln(1-z) on the branch of cmplxDilog: ln|1-z| + i pi for real z > 1.
func dilogLogOneMinus(z complex128) complex128 {
	if imag(z) == 0 && real(z) > 1 {
		return complex(math.Log(real(z)-1), math.Pi)
	}
	return cmplx.Log(1 - z)
}

// cdDilogOf lifts Li_2 to dual numbers: D Li_2(z) = -ln(1-z)/z.
func cdDilogOf(u cdual) (cdual, error) {
	z := u.v
	if z == 1 {
		return cdual{}, cdUndefined{"dilogarithm at its branch point"}
	}
	val := cmplxDilog(z)
	if cmplx.IsNaN(val) || cmplx.IsInf(val) {
		return cdual{}, cdUndefined{"dilogarithm outside the evaluator's range"}
	}
	var slope complex128
	if cmplx.Abs(z) < dilogSmallArgument {
		slope = 1 + z*(0.5+z*(1.0/3+z*(0.25+z/5)))
	} else {
		slope = -dilogLogOneMinus(z) / z
	}
	return cdual{val, slope * u.d}, nil
}

// cdEvalPolyLog evaluates polylog(s, z) for the constant integer orders the evaluator knows: orders
// 3 and above (special_function_polylog_n.go),
// Li_2 (above), Li_1(z) = -ln(1-z) and Li_0(z) = z/(1-z), the two that D Li_s(z) = Li_(s-1)(z)/z
// reaches from Li_2. Any other order is declined, never approximated.
func cdEvalPolyLog(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	// Negative integer and real non-integer orders: special_function_polylog_real_order.go.
	if out, handled, err := cdEvalPolyLogGeneralOrder(n, variable, env); handled {
		return out, err
	}
	order, err := cdConstantIntegerOrder(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	u, err := cdEval(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	switch order {
	case 2:
		return cdDilogOf(u)
	case 1, 0:
		if u.v == 1 {
			return cdual{}, cdUndefined{"polylog at its singular point"}
		}
		if order == 1 {
			return cdual{-dilogLogOneMinus(u.v), u.d / (1 - u.v)}, nil
		}
		return cdual{u.v / (1 - u.v), u.d / ((1 - u.v) * (1 - u.v))}, nil
	}
	if order >= 3 && order <= polylogMaxOrder {
		// special_function_polylog_n.go
		return cdPolyLogOf(order, u)
	}
	return cdual{}, cdUndefined{fmt.Sprintf("polylog of order %d is outside the evaluator's range", order)}
}

// carlsonDuplicate is one duplication step x -> (x + lambda)/4 (NIST 19.26.18); it returns lambda.
func carlsonDuplicate(x, y, z, a *complex128) complex128 {
	sx, sy, sz := cmplx.Sqrt(*x), cmplx.Sqrt(*y), cmplx.Sqrt(*z)
	lambda := sx*sy + sy*sz + sz*sx
	*x, *y, *z, *a = (*x+lambda)/4, (*y+lambda)/4, (*z+lambda)/4, (*a+lambda)/4
	return lambda
}

func carlsonSpread(a complex128, args ...complex128) float64 {
	spread := 0.0
	for _, v := range args {
		spread = math.Max(spread, cmplx.Abs(a-v))
	}
	return spread
}

func carlsonUsable(values ...complex128) bool {
	for _, v := range values {
		if cmplx.IsNaN(v) || cmplx.IsInf(v) {
			return false
		}
	}
	return true
}

// cmplxCarlsonRF computes R_F(x, y, z) by duplication and the series of NIST 19.36.1. At most one
// argument may vanish. Callers pass cmplxPlusZeroImag values, so a negative real argument is read
// with arg = +pi. After n steps x_n - A_n = 4^(-n)(x_0 - A_0), so the series variables need only
// the current values.
func cmplxCarlsonRF(x, y, z complex128) (complex128, bool) {
	if (x == 0 && y == 0) || (y == 0 && z == 0) || (x == 0 && z == 0) {
		return 0, false
	}
	a := (x + y + z) / 3
	bound := math.Pow(3*carlsonRelTolerance, -1.0/6) * carlsonSpread(a, x, y, z)
	for step := 0; bound > cmplx.Abs(a); step++ {
		if step == carlsonMaxSteps {
			return 0, false
		}
		carlsonDuplicate(&x, &y, &z, &a)
		bound /= 4
	}
	if a == 0 || !carlsonUsable(a, x, y) {
		return 0, false
	}
	bigX, bigY := (a-x)/a, (a-y)/a
	bigZ := -bigX - bigY
	e2 := bigX*bigY - bigZ*bigZ
	e3 := bigX * bigY * bigZ
	return (1 - e2/10 + e3/14 + e2*e2/24 - 3*e2*e3/44) / cmplx.Sqrt(a), true
}

// cmplxCarlsonRD computes R_D(x, y, z) by duplication and the series of NIST 19.36.2; z must be
// nonzero and at most one of x, y may vanish.
func cmplxCarlsonRD(x, y, z complex128) (complex128, bool) {
	if z == 0 || (x == 0 && y == 0) {
		return 0, false
	}
	a := (x + y + 3*z) / 5
	bound := math.Pow(carlsonRelTolerance/4, -1.0/6) * carlsonSpread(a, x, y, z)
	scale := 1.0
	var sum complex128
	for step := 0; bound > cmplx.Abs(a); step++ {
		if step == carlsonMaxSteps {
			return 0, false
		}
		sz, zOld := cmplx.Sqrt(z), z
		lambda := carlsonDuplicate(&x, &y, &z, &a)
		sum += complex(scale, 0) / (sz * (zOld + lambda))
		scale /= 4
		bound /= 4
	}
	if a == 0 || !carlsonUsable(a, x, y, sum) {
		return 0, false
	}
	bigX, bigY := (a-x)/a, (a-y)/a
	bigZ := -(bigX + bigY) / 3
	xy, z2 := bigX*bigY, bigZ*bigZ
	e2 := xy - 6*z2
	e3 := (3*xy - 8*z2) * bigZ
	e4 := 3 * (xy - z2) * z2
	e5 := xy * z2 * bigZ
	series := 1 - 3*e2/14 + e3/6 + 9*e2*e2/88 - 3*e4/22 - 9*e2*e3/52 + 3*e5/26
	return complex(scale, 0)*series/(a*cmplx.Sqrt(a)) + 3*sum, true
}

// ellipticEOnStrip evaluates E(p | m) for |Re p| <= pi/2 by the Carlson form.
func ellipticEOnStrip(p complex128, m complex128) (complex128, bool) {
	s, c := cmplx.Sin(p), cmplx.Cos(p)
	if m == 1 {
		return s, true
	}
	x := cmplxPlusZeroImag(c * c)
	if real(x) < 0 && math.Abs(imag(x)) <= ellipticCutBand*math.Abs(real(x)) {
		// Re p = +-pi/2 off the real axis: c^2 is on, or within rounding of, Carlson's cut. cos(pi/2) = 6e-17 in floating
		// point, and its sign chose the side (Ferratica-uvrv3).
		return 0, false
	}
	d := cmplxPlusZeroImag(1 - m*s*s)
	if ellipticOnUndecidedCut(d, m) {
		return 0, false
	}
	rf, ok := cmplxCarlsonRF(x, d, 1)
	if !ok {
		return 0, false
	}
	rd, ok := cmplxCarlsonRD(x, d, 1)
	if !ok {
		return 0, false
	}
	return s*rf - complex(real(m)/3, imag(m)/3)*s*s*s*rd, true
}

// cmplxEllipticE returns E(phi | m) for complex phi and real m on the branch described at the top of
// this file; ok is false where the evaluator declines.
func cmplxEllipticE(phi complex128, m float64) (complex128, bool) {
	return cmplxEllipticEComplexM(phi, complex(m, 0))
}

// cmplxEllipticEComplexM is cmplxEllipticE for a complex parameter m; see the file comment.
func cmplxEllipticEComplexM(phi, m complex128) (complex128, bool) {
	if cmplx.IsNaN(phi) || cmplx.IsInf(phi) || cmplx.IsNaN(m) || cmplx.IsInf(m) {
		return 0, false
	}
	periods := math.Ceil(real(phi)/math.Pi - 0.5)
	val, ok := ellipticEOnStrip(phi-complex(periods*math.Pi, 0), m)
	if !ok {
		return 0, false
	}
	if periods != 0 {
		complete, ok := ellipticEOnStrip(complex(math.Pi/2, 0), m)
		if !ok {
			return 0, false
		}
		val += complex(2*periods, 0) * complete
	}
	if !carlsonUsable(val) {
		return 0, false
	}
	return val, true
}

// cdEvalEllipticE evaluates elliptic_e(phi, m): D_phi E(phi | m) = sqrt(1 - m sin(phi)^2), principal.
func cdEvalEllipticE(n *ast.CallExpr, variable string, env map[string]complex128) (cdual, error) {
	m, err := cdConstantEllipticParameter(n.Args[1], variable, env)
	if err != nil {
		return cdual{}, err
	}
	phi, err := cdEval(n.Args[0], variable, env)
	if err != nil {
		return cdual{}, err
	}
	val, ok := cmplxEllipticEComplexM(phi.v, m)
	if !ok {
		return cdual{}, cdUndefined{"elliptic_e outside the evaluator's range"}
	}
	slope := cmplx.Sqrt(ellipticRadicand(phi.v, m))
	return cdual{val, slope * phi.d}, nil
}

// cdClausen2Of lifts Clausen's integral Cl_2 to dual numbers (Ferratica-lowhx).
//
// For real theta, Cl_2(theta) = sum sin(n theta)/n^2 = Im Li_2(e^(i theta)) (NIST Handbook 25.12.7, extended by
// 2 pi periodicity) = -int_0^theta ln(2 sin(x/2)) dx on [0, 2 pi] (25.12.9). So on the real line
// D Cl_2(theta) = -ln|2 sin(theta/2)|: the absolute value matters wherever sin(theta/2) < 0. Since Li_2 is real
// on (-inf, 1), Li_2(conj z) = conj Li_2(z), and
//
//	Cl_2(theta) = (Li_2(e^(i theta)) - Li_2(e^(-i theta))) / (2i)
//
// is the analytic continuation of the real function into each strip between the cuts Re theta in 2 pi Z,
// where e^(+-i theta) meets [1, inf). Its derivative, -(ln(1 - e^(i theta)) + ln(1 - e^(-i theta)))/2, is
// the continuation of -ln|2 sin(theta/2)|, NOT of the builder's -ln(2 sin(theta/2)) (builder_special.go): a
// differential field cannot tell ln(s) from ln|s|, so this evaluator is what lets the principal-branch
// check see an answer whose Cl_2 term misses the i pi of a negative sine.
func cdClausen2Of(u cdual) (cdual, error) {
	iu := complex(0, 1) * u.v
	e1, e2 := cmplx.Exp(iu), cmplx.Exp(-iu)
	if cmplx.Abs(e1-1) < 1e-12 {
		return cdual{}, cdUndefined{"Clausen function at its branch point"}
	}
	l1, err := cdDilogOf(cdual{e1, complex(0, 1) * e1 * u.d})
	if err != nil {
		return cdual{}, err
	}
	l2, err := cdDilogOf(cdual{e2, complex(0, -1) * e2 * u.d})
	if err != nil {
		return cdual{}, err
	}
	twoI := complex(0, 2)
	return cdual{(l1.v - l2.v) / twoI, (l1.d - l2.d) / twoI}, nil
}
