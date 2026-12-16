package polynomial

// Ferratica-1n986: the 256-bit evaluator (rsBigEnv, reached through verifyComplexADAtHighPrecision)
// reads an argument exactly on a cut of an inverse trigonometric or hyperbolic function by the same
// counter-clockwise table as the float64 evaluators (inverse_function_cuts.go, TestInverse...Bmhw9), with a
// derivative taken from the returned value; a negated constant does not carry a -0 into its sqrt, log or
// power; and rsEnv, which discards samples on the cuts of the other inverse functions, now notes the cuts of
// arcsech and arccsch too.
//
// Value-level rows: the answer F = f(x)^2/2 has the derivative f(x)*f'(x), which equals the explicit
// logarithm form of f times f' only if the VALUE of f is the counter-clockwise one, so a wrong side shows up
// as an O(1) disagreement. The explicit forms are the principal-branch definitions
//
//	arcsin z = -i log(i z + sqrt(1 - z^2))            arctanh z = (log(1 + z) - log(1 - z))/2
//	arctan z = (log(1 + i z) - log(1 - i z))/(2 i)    arcsinh z = log(z + sqrt(1 + z^2))
//	arccosh z = log(z + sqrt(z + 1) sqrt(z - 1))      arccos z = pi/2 - arcsin z
//
// which take the counter-clockwise value on every cut.

import (
	"fmt"
	"math/big"
	"math/cmplx"
	"testing"

	"ferratica/ast"
)

func hpParse(t *testing.T, a, i string) (ast.Expr, ast.Expr) {
	t.Helper()
	return bmhw9Parse(t, a), bmhw9Parse(t, i)
}

func hpPoints(xs ...float64) []complex128 {
	out := make([]complex128, len(xs))
	for i, x := range xs {
		out[i] = complex(x, 0)
	}
	return out
}

// hpCertified requires the 256-bit recheck to find d/dx answer = integrand at every point, worst relative
// error below bound.
func hpCertified(t *testing.T, answer, integrand string, points []complex128, bound float64) {
	t.Helper()
	a, i := hpParse(t, answer, integrand)
	v := verifyComplexADAtHighPrecision(a, i, "x", nil, points)
	if v.checked != len(points) || v.worst >= bound {
		t.Errorf("256-bit d/dx [%s] vs [%s]: checked %d of %d, worst %.3g, want < %.3g (excluded %v)",
			answer, integrand, v.checked, len(points), v.worst, bound, v.excluded)
	}
}

// hpRefuted requires a decisive disagreement at every point.
func hpRefuted(t *testing.T, answer, integrand string, points []complex128) {
	t.Helper()
	a, i := hpParse(t, answer, integrand)
	v := verifyComplexADAtHighPrecision(a, i, "x", nil, points)
	if v.checked != len(points) || v.worst < 1e-3 {
		t.Errorf("256-bit d/dx [%s] vs [%s]: checked %d of %d, worst %.3g, want a refutation (excluded %v)",
			answer, integrand, v.checked, len(points), v.worst, v.excluded)
	}
}

// TestHighPrecisionInverseOnCutValueRows1n986: at x = +-2 (and further points on each ray) the exact
// counter-clockwise value makes the value-level identity hold to the working precision, where the lifted or
// conjugate-symmetric values of the previous kernels disagreed by 1.3 to 2.
func TestHighPrecisionInverseOnCutValueRows1n986(t *testing.T) {
	const exact = 1e-30 // an exact value on a cut: no lift, so the identity holds to ~2^-250
	both := hpPoints(2, -2, 1.5, -1.5, 3, -3)
	t.Run("arcsin", func(t *testing.T) {
		hpCertified(t, "arcsin(x)^2/2", "-i*log(i*x+sqrt(1-x^2))/sqrt(1-x^2)", both, exact)
	})
	t.Run("arccos", func(t *testing.T) {
		// pi is pinned to its float64 value in the integrand, so the agreement is 1e-16, not 2^-250.
		hpCertified(t, "arccos(x)^2/2", "-(pi/2+i*log(i*x+sqrt(1-x^2)))/sqrt(1-x^2)", both, 1e-9)
	})
	t.Run("arctanh", func(t *testing.T) {
		hpCertified(t, "arctanh(x)^2/2", "(log(1+x)-log(1-x))/2/(1-x^2)", both, exact)
	})
	t.Run("arctan on the imaginary axis", func(t *testing.T) {
		hpCertified(t, "arctan(i*x)^2/2", "((log(1-x)-log(1+x))/(2*i))*i/(1-x^2)", both, exact)
	})
	t.Run("arcsinh on the imaginary axis", func(t *testing.T) {
		hpCertified(t, "arcsinh(i*x)^2/2", "log(i*x+sqrt(1-x^2))*i/sqrt(1-x^2)", both, exact)
	})
	t.Run("arccosh was already counter-clockwise", func(t *testing.T) {
		hpCertified(t, "arccosh(x)^2/2", "log(x+sqrt(x+1)*sqrt(x-1))/(sqrt(x-1)*sqrt(x+1))", hpPoints(-2, -1.5, -3, 0.5, 0.25), exact)
	})
	t.Run("arcsech and arccsch through the reciprocal", func(t *testing.T) {
		// arcsech u = arccosh(1/u) and arccsch u = arcsinh(1/u): the value-level identity at w = 1/u.
		hpCertified(t, "arcsech(x)^2/2", "log(1/x+sqrt(1/x+1)*sqrt(1/x-1))*(-1/(x*sqrt(1/x-1)*sqrt(1/x+1)*x))", hpPoints(2, 1.5, -0.5, -2), exact)
		hpCertified(t, "arccsch(i*x)^2/2", "log(1/(i*x)+sqrt(1+1/(i*x)^2))*(-i/(i*x)^2)/sqrt(1+1/(i*x)^2)", hpPoints(0.5, 0.3, -0.8, -0.5), exact)
	})
}

// TestHighPrecisionInverseWrongSideRefuted1n986 is the negative control: the OTHER side of each cut, written
// out, is refuted. Before the change the 256-bit evaluator took that side for arcsin, arccos, arctanh and
// arctan(i*x) on one ray, so it certified these.
func TestHighPrecisionInverseWrongSideRefuted1n986(t *testing.T) {
	above := hpPoints(1.5, 2, 3)
	t.Run("arcsin from above on [1, inf)", func(t *testing.T) {
		hpRefuted(t, "arcsin(x)^2/2", "(pi/2+i*log(x+sqrt(x^2-1)))/sqrt(1-x^2)", above)
	})
	t.Run("arcsin from below on (-inf, -1]", func(t *testing.T) {
		hpRefuted(t, "arcsin(x)^2/2", "(-pi/2-i*log(-x+sqrt(x^2-1)))/sqrt(1-x^2)", hpPoints(-1.5, -2, -3))
	})
	t.Run("arccos from above on [1, inf)", func(t *testing.T) {
		hpRefuted(t, "arccos(x)^2/2", "-(-i*log(x+sqrt(x^2-1)))/sqrt(1-x^2)", above)
	})
	t.Run("arctanh from above on [1, inf)", func(t *testing.T) {
		hpRefuted(t, "arctanh(x)^2/2", "(log(sqrt((x+1)/(x-1)))+i*pi/2)/(1-x^2)", above)
	})
	t.Run("arctan from the left on [i, i*inf)", func(t *testing.T) {
		hpRefuted(t, "arctan(i*x)^2/2", "(-pi/2+i*log(sqrt((x+1)/(x-1))))*i/(1-x^2)", above)
	})
	t.Run("arcsinh from the left on [i, i*inf)", func(t *testing.T) {
		hpRefuted(t, "arcsinh(i*x)^2/2", "(-log(x+sqrt(x^2-1))+i*pi/2)*i/sqrt(1-x^2)", above)
	})
	t.Run("a negated answer", func(t *testing.T) {
		hpRefuted(t, "-arcsin(x)^2/2", "-i*log(i*x+sqrt(1-x^2))/sqrt(1-x^2)", hpPoints(2, -2))
	})
}

// TestHighPrecisionInverseDerivativeFromValue1n986: on a cut the derivative of the 256-bit evaluator is the
// finite difference of its OWN returned value along the cut (h = 1e-30, far below float64 resolution, which
// is why the point is built from big.Floats), and the value is the float64 helper's to 1e-13.
func TestHighPrecisionInverseDerivativeFromValue1n986(t *testing.T) {
	declined := map[string]bool{"arcsec": true, "arccsc": true, "arccot": true} // not in the 256-bit evaluator
	h := rsBFloat().SetFloat64(1e-30)
	for _, c := range bmhw9OnCutCases {
		e := bmhw9Parse(t, c.source())
		for _, x := range c.xs {
			t.Run(fmt.Sprintf("%s/x=%v", c.fn, x), func(t *testing.T) {
				at := func(dx *big.Float) (rsBigDual, bool) {
					env, _ := newRsBigEnv(map[string]complex128{})
					env.extended = true
					xb := rsBFloat().Add(rsBFloat().SetFloat64(x), dx)
					env.syms["x"] = rsBigDual{rsBigReal(xb), rsBigOne()}
					return env.evalTop(e)
				}
				mid, ok := at(rsBFloat())
				if !ok {
					if declined[c.fn] {
						return
					}
					t.Fatalf("%s at %v declined", c.source(), x)
				}
				value, ok := mid.v.c128()
				if !ok {
					t.Fatal("value out of float64 range")
				}
				if want := cmplxInverseValue(hpHelperName(c.fn), c.arg(x)); cmplx.Abs(value-want) > 1e-13*(1+cmplx.Abs(want)) {
					t.Errorf("value %v, want the helper's %v", value, want)
				}
				plus, ok1 := at(h)
				minus, ok2 := at(rsBFloat().Neg(h))
				if !ok1 || !ok2 {
					t.Fatal("neighbouring point declined")
				}
				twoH := rsBigReal(rsBFloat().Mul(rsBFloat().SetInt64(2), h))
				along, ok := rsBigDiv(rsBigSub(plus.v, minus.v), twoH)
				if !ok {
					t.Fatal("division failed")
				}
				diff := rsBigAbs(rsBigSub(mid.d, along))
				scale := rsBFloat().Add(rsBigAbs(mid.d), rsBFloat().SetInt64(1))
				rel, _ := rsBFloat().Quo(diff, scale).Float64()
				if rel > 1e-25 {
					t.Errorf("derivative differs from the finite difference of the returned value along the cut by %.3g", rel)
				}
			})
		}
	}
}

// hpHelperName maps a written function name to the canonical name of cmplxInverseValue.
func hpHelperName(fn string) string {
	return map[string]string{
		"arcsin": "asin", "arccos": "acos", "arctanh": "atanh", "arccosh": "acosh", "arctan": "atan",
		"arcsinh": "asinh", "arcsec": "asec", "arccsc": "acsc", "arccoth": "acoth", "arccot": "acot",
		"arccsch": "acsch", "arcsech": "asech",
	}[fn]
}

// TestHighPrecisionInverseOffCutUnchanged1n986: away from the cuts the derivative factors are the exact
// algebraic ones and the lifted or logarithmic values still satisfy the same identities.
func TestHighPrecisionInverseOffCutUnchanged1n986(t *testing.T) {
	complexPoints := []complex128{complex(0.3, 0.2), complex(-2.3, 0.15), complex(1.7, -0.8), complex(-0.6, -1.4), complex(0.4, 2.2)}
	axisPoints := hpPoints(0.3, -0.6, 0.9)
	rows := []struct {
		name, answer, integrand string
		points                  []complex128
	}{
		{"arcsin'", "arcsin(x)", "1/sqrt(1-x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arccos'", "arccos(x)", "-1/sqrt(1-x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arcsinh'", "arcsinh(x)", "1/sqrt(1+x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arccosh'", "arccosh(x)", "1/(sqrt(x-1)*sqrt(x+1))", append(append([]complex128{}, complexPoints...), hpPoints(1.7, 2.5)...)},
		{"arctan'", "arctan(x)", "1/(1+x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arctanh'", "arctanh(x)", "1/(1-x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arccoth'", "arccoth(x)", "1/(1-x^2)", append(append([]complex128{}, complexPoints...), hpPoints(1.5, -3)...)},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) { hpCertified(t, r.answer, r.integrand, r.points, 1e-60) })
	}
	// Values: the lifted value is exact to float64 only, so the value-level identity holds to ~1e-13.
	valueRows := []struct {
		name, answer, integrand string
		points                  []complex128
	}{
		{"arcsin", "arcsin(x)^2/2", "-i*log(i*x+sqrt(1-x^2))/sqrt(1-x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arctan", "arctan(x)^2/2", "((log(1+i*x)-log(1-i*x))/(2*i))/(1+x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		// log(z + sqrt(1+z^2)) is arcsinh for Im z >= 0 (bigAsinh takes the conjugate below the axis).
		{"arcsinh", "arcsinh(x)^2/2", "log(x+sqrt(1+x^2))/sqrt(1+x^2)", append([]complex128{complexPoints[0], complexPoints[1], complexPoints[4]}, axisPoints...)},
		{"arctanh", "arctanh(x)^2/2", "(log(1+x)-log(1-x))/2/(1-x^2)", append(append([]complex128{}, complexPoints...), axisPoints...)},
		{"arccosh", "arccosh(x)^2/2", "log(x+sqrt(x+1)*sqrt(x-1))/(sqrt(x-1)*sqrt(x+1))", append(append([]complex128{}, complexPoints...), hpPoints(1.7, 2.5)...)},
	}
	for _, r := range valueRows {
		t.Run(r.name+" value", func(t *testing.T) { hpCertified(t, r.answer, r.integrand, r.points, 1e-9) })
	}
}

// TestHighPrecisionSignedZeroConstants1n986: the 256-bit sqrt, log and power kernels read a negated or
// sign-mixed constant as the principal value, whatever zero its float64 form carried: sqrt(-1) is +i. The
// conjugate answer is refuted.
func TestHighPrecisionSignedZeroConstants1n986(t *testing.T) {
	forms := []struct {
		src string
		n   int // the exact negative integer the form denotes
	}{
		{"-1", -1}, {"0-1", -1}, {"-(1)", -1}, {"-(-(-1))", -1}, {"(-1)*1", -1}, {"1*(-1)", -1},
		{"(-1)*(-1)*(-1)", -1}, {"1/(-1)", -1}, {"(-1)/1", -1},
		{"-2", -2}, {"(-1)*2", -2}, {"2*(-1)", -2}, {"-4", -4}, {"(-2)*2", -4}, {"(-8)/2", -4},
		{"8/(-2)", -4}, {"(-2)*(-3)*(-1)", -6}, {"-6", -6},
	}
	points := []complex128{complex(0.3, 0.2), 0.7, complex(-0.4, 1.1)}
	for _, f := range forms {
		mag := -f.n
		t.Run(f.src, func(t *testing.T) {
			root := fmt.Sprintf("i*sqrt(%d)", mag)
			hpCertified(t, "sqrt("+f.src+")*x", root, points, 1e-30)
			hpCertified(t, "("+f.src+")^(1/2)*x", root, points, 1e-30)
			hpCertified(t, "log("+f.src+")*x", fmt.Sprintf("log(%d)+i*pi", mag), points, 1e-9) // pi is float64 in the integrand
			hpRefuted(t, "-sqrt("+f.src+")*x", root, points)
			hpRefuted(t, "(log("+f.src+")-2*i*pi)*x", fmt.Sprintf("log(%d)+i*pi", mag), points)
		})
	}
	for _, src := range []string{"-8", "0-8", "(-2)*4", "8/(-1)", "-(-(-8))"} {
		t.Run("cube root of "+src, func(t *testing.T) {
			hpCertified(t, "("+src+")^(1/3)*x", "1+i*sqrt(3)", points, 1e-30)
			hpRefuted(t, "("+src+")^(1/3)*x", "1-i*sqrt(3)", points)
		})
	}
}

// TestRsEnvNotesArcsechArccschCuts1n986 pins the rendered verifier's cut policy for the two functions that
// noted no cut: a sample on the cut of arcsech (z in (-inf, 0] and [1, inf), the cut of arccosh at 1/z) or of
// arccsch (the segment [-i, i], the cut of arcsinh at 1/z) is flagged for discard, like the other inverse
// functions, and a sample off the cut is not.
func TestRsEnvNotesArcsechArccschCuts1n986(t *testing.T) {
	rows := []struct {
		src     string
		x       complex128
		flagged bool
	}{
		{"arcsech(x)", 2, true}, {"arcsech(x)", 1.5, true}, {"arcsech(x)", -0.5, true}, {"arcsech(x)", -2, true},
		{"arcsech(x)", 0.5, false}, {"arcsech(x)", 0.9, false}, {"arcsech(x)", complex(0.3, 0.4), false},
		{"arcsech(x)", complex(-2, 0.5), false}, {"arcsech(x)", 1i, false},
		{"arccsch(x)", 0.5i, true}, {"arccsch(x)", -0.8i, true}, {"arccsch(x)", 0.3i, true},
		{"arccsch(x)", 2i, false}, {"arccsch(x)", -1.5i, false}, {"arccsch(x)", 0.5, false},
		{"arccsch(x)", -3, false}, {"arccsch(x)", complex(0.3, 0.4), false},
	}
	for _, row := range rows {
		t.Run(fmt.Sprintf("%s/x=%v", row.src, row.x), func(t *testing.T) {
			env := newRsEnv(nil, nil, "x")
			env.syms["x"] = rsDual{row.x, 1}
			if _, ok := env.rsEval(bmhw9Parse(t, row.src)); !ok {
				t.Fatal("declined outright")
			}
			if got := env.minCut < rsCutTol; got != row.flagged {
				t.Errorf("flagged = %v (minCut = %v), want %v", got, env.minCut, row.flagged)
			}
		})
	}
}

// TestBigInverseMatchesFloat641n986: the 256-bit entry point agrees with the float64 helper on and off the
// cuts for all six base functions (the lifted ones to float64 resolution).
func TestBigInverseMatchesFloat641n986(t *testing.T) {
	points := []complex128{
		complex(0.3, 0.2), complex(-2, 0.5), complex(-2, -0.5), complex(3, 0.1), complex(0.01, 0.5), complex(-0.5, -0.7),
		0.5, -0.5, 0.3i, -0.7i, // off every cut
		2, -2, 1.5, -1.5, 3, -3, // the real rays (and, for acosh, the cut (-inf, 1])
		2i, -2i, 1.5i, -1.5i, 3i, -3i, // the imaginary rays
	}
	env := &rsBigEnv{}
	for _, name := range []string{"asin", "acos", "atan", "asinh", "acosh", "atanh"} {
		for _, z := range points {
			bz, ok := rsBigFromComplex(z)
			if !ok {
				t.Fatal(z)
			}
			v, _, okV := env.bigInverse(name, bz)
			if !okV {
				t.Errorf("%s(%v) declined", name, z)
				continue
			}
			got, okC := v.c128()
			want := cmplxInverseValue(name, z)
			if !okC || cmplx.Abs(got-want) > 1e-12*(1+cmplx.Abs(want)) {
				t.Errorf("%s(%v): 256-bit %v, float64 helper %v", name, z, got, want)
			}
		}
	}
}
