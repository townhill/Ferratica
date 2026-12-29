package f64eval

// Accuracy and speed of the special functions.
//
// THE TABLE is the largest relative error |compile - evalf|/|evalf| measured by TestCompileAgreesWithEvalf
// (cmd/compile_evalf_test.go, with BL_SLOW_TESTS=1): at 300 random points for each interval of a row, with
// magnitudes spread logarithmically, both signs, and an interval around each point where a kernel changes its
// method. Next to a zero of the function an error is measured against a tenth of its size there: 0.1 for Ei,
// li, Chi, loggamma, digamma and zeta, 0.1 min(1, 1/x) for Ci, 0.1 sqrt(2/(pi x)) for J and Y beyond the order. The arguments are float64 numbers taken as
// exact. Where evalf itself works in float64 only, or loses digits (E_n(x), 1F1 for x < 0, Li_2 next to 0),
// the reference is evalf's value of an equal expression in functions it has to 256 bits.
//
//	erf, erfc                     2.1e-16    polylog(n, x), n = -3 ... 7       8.1e-16
//	erfi                          4.3e-15    GammaInc(s, x), |s| <= 30         1.6e-14
//	FresnelS, FresnelC            2.2e-16    Ei(n, x) = E_n(x)                 1.3e-14
//	Si                            1.4e-16    psi(n, x), n = -1, 1, 2, 5        2.4e-13
//	Ci                            8.1e-14    zeta(s, x), s > 0                 1.3e-13
//	Ei, li, Shi, Chi              2.2e-15    EllipticF, EllipticE, m != 1      1.7e-15
//	gamma, factorial              4.7e-15    EllipticF(x, 1), |x| < pi/2       6.0e-13
//	loggamma                      1.3e-13    Hypergeometric1F1                 2.6e-14
//	digamma                       8.9e-15    x 1F1(1/2, 3/2, x^2)              4.9e-14
//	dilog (Li_2)                  9.1e-16    Hypergeometric2F1                 1.1e-15
//	lambert_w                     5.5e-16    HypergeometricPFQ                 1.3e-15
//	arccot, arcsec, arccsc        4.2e-16    AppellF1                          1.1e-14
//	BesselJ                       4.2e-14    BesselI                           1.3e-14
//	BesselY                       1.5e-14    BesselK                           4.8e-15
//	IncompleteBeta                4.0e-15
//
// The larger entries are the sensitivity of the function to its argument, or evalf's own float64: the last bit
// of x near a pole of psi(n, x) and zeta(s, x) or near pi/2 for EllipticF(x, 1), and that of x^2 in
// 1F1(1/2, 3/2, x^2). IncompleteBeta(1100, -1100, x), as sensitive to x, reaches 1.9e-13. E_n(x) is within 2.4e-15 of its continued fraction in 300 bits for -20 < n < 110
// (TestExpIntegralAgainstBig). Gamma(n, x) and E_(1-n)(x) are within 8.3e-15 of (8.4.8) in big.Float for
// integers 1 <= n <= 1500 and 0.1 < |x| < 740, where x^n, e^(-x) and Gamma(n) are out of the range of
// float64 by themselves (TestIncompleteGammaAgainstBig): a value is lost only when it is out of the range itself.
//
// THE BESSEL FUNCTIONS are measured for the orders 0, 1, 3, 4, 50, 1/2, 1/3, 99/2, 1000 and some negative ones at
// 0.001 <= |x| <= 1000 (I and K to 700), and as functions of the order. The absolute error of J and Y next to a zero
// is below 1e-15, so the relative one grows there as the value falls. The points where a method changes, x = 2,
// x = 25, x = nu^2/2, and x^2/4 = nu + 1, have no larger error than their surroundings. besselj_zero(n, k) and
// bessely_zero(n, k) are constants, computed once by internal/ball to 80 bits when the expression is compiled.
//
// SPEED. A call takes 0.1 to 1 microseconds for the functions of one argument, GammaInc, Ei(n, x), psi and
// EllipticF, and 1 to 5 for EllipticE, 1F1 and 2F1, up to about 100 for 2F1 and AppellF1 with an argument
// next to 1. 10,000 points of Si(x)*cos(y) take 10 ms. A hypergeometric series whose terms cancel by more
// than 1e12, such as 2F2 for x < -30, is summed in big.Float (hyperSeriesBig) and takes 0.1 to 1 ms.
//
// THE FALLBACK. These calls have no kernel and are evaluated by the evaluator behind evalf, through the
// Elsewhere of CompileStringWith. Their values are those of evalf at the float64 arguments:
//
//	EllipticPi(n, phi, m)                                     20 microseconds a call
//	zeta(s, x), s <= 0                                        15
//	polylog(s, x), s not an integer, or beyond -20 ... 80     180
//	psi(n, x), n <= -2                                        180
//	J, Y, I, K of an order above 20,000 where no series serves,
//	    and I and K where e^x K or a factor is out of range   1,000
//	pFq with p = q + 1 >= 3 and |x| > 0.998                   100 to 2,000
//	2F1 with a z or z/(z-1) in (0.998, 1), where c - a - b, or b - a,
//	    is within 1/50 of an integer but is none              30,000
//	IncompleteBeta where a factor is out of range             6,000 to 40,000
//	AppellF1 with max(|X|, |Y|) > 0.998 both directly and
//	    after X/(X-1), Y/(Y-1), or with cancelling terms      80,000
//
// evalf gives AppellF1 only for gamma = alpha + 1 and has no value for a few others (psi(-2, x) for x < 0,
// EllipticPi across a pole): the value is NaN there.
//
// WHERE evalf HAS NO VALUE but the function is defined, it is given: Li_2(1) = pi^2/6, GammaInc(s, 0) =
// Gamma(s) for s > 0, 2F1(a, b; c; 1) for c > a + b (15.4.20), and the Fresnel integrals of large
// arguments.
//
// COMPLEX PROGRAMS (complex.go). The table is the largest |compile - evalf|/|evalf| at complex points: for the
// elementary functions at 120 random points with parts of 1e-8 to 1e2 of either sign, half of them next to a zero, a
// pole or a branch point, and at 352 points on and next to the axes, which hold every cut
// (TestCompileComplexElementaryAgreesWithEvalf); for the special functions at 1,500 random points of |Re z|, |Im z| <= 100,
// zeros not left out (TestCompileComplexSpecialAgreesWithEvalf, with BL_SLOW_TESTS=1).
//
//	sqrt, cbrt, exp, log, abs       3.7e-16    gamma, factorial        2.0e-13
//	sin ... coth                    4.7e-16    loggamma                2.5e-13
//	asin ... acsch                  3.6e-16    zeta                    1.4e-13
//	besselj(n, z), n = 0 ... 60     5.1e-13    erf, erfc, erfi         5.7e-15
//	besseli(n, z), n = 0, 5         1.1e-13
//
// The entries of gamma and zeta come from the size of the exponent, ln Gamma(z), those of loggamma and of the Bessel
// functions from points next to a zero. gamma leaves a value to evalf where |ln Gamma(z)| > 4000 and does not underflow,
// zeta one with |Im s| > 5000, and the Bessel functions one of an order or argument above 3000 that Hankel's
// expansion does not serve. A call of a kernel takes 0.04 to 0.25 microseconds for an elementary function and 0.2 to 5 for the
// others; one of evalf, for every other function, 0.1 to 1 milliseconds, up to 30 for polylog(s, z) with a
// non-integer s and Hypergeometric2F1.
