package polynomial

// arctan, arctanh, arccot and arccoth on the unit circle (follow-up to Ferratica-bmhw9).
//
// math/cmplx.Atan can return NaN when a = 1 - x^2 - y^2 is exactly 0 in floating point, and cmplx.Atanh
// (-i atan(i u)) inherits it. That is every point of the unit circle whose rounding happens to give a == 0,
// such as 1/(-0.6 - 0.8i) = -0.5999999999999999 + 0.8i, although the functions are analytic there (their only
// singularities on the circle are +-i for arctan and +-1 for arctanh). cmplxAtan and cmplxAtanh
// (inverse_function_cuts.go) return the finite principal value at such points, and every evaluator goes through
// them.
//
// The references here are independent of math/cmplx's Atan: the explicit logarithms
//
//	atan u = (log(1 + i u) - log(1 - i u))/(2i)        atanh u = (log(1 + u) - log(1 - u))/2
//
// which are the principal values off the cuts, and the exact real part +-pi/4 of arctan on the circle.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"testing"
)

func unitCircleAtanLog(u complex128) complex128 {
	return (cmplx.Log(1+1i*u) - cmplx.Log(1-1i*u)) / 2i
}

func unitCircleAtanhLog(u complex128) complex128 {
	return (cmplx.Log(1+u) - cmplx.Log(1-u)) / 2
}

// unitCirclePoints are floating-point numbers of modulus 1 to rounding, off both axes: the Pythagorean points
// p/r + i q/r in every quadrant and both orders, the reciprocal of each (a different floating-point number of
// the same kind: 1/(-0.6-0.8i) has real part -0.5999999999999999), and cos t + i sin t on a grid of angles.
func unitCirclePoints() []complex128 {
	var pts []complex128
	add := func(z complex128) {
		pts = append(pts, z, 1/z)
	}
	for _, t := range [][3]float64{{3, 4, 5}, {5, 12, 13}, {8, 15, 17}, {7, 24, 25}, {20, 21, 29}, {9, 40, 41}} {
		a, b := t[0]/t[2], t[1]/t[2]
		for _, sa := range []float64{1, -1} {
			for _, sb := range []float64{1, -1} {
				add(complex(sa*a, sb*b))
				add(complex(sa*b, sb*a))
			}
		}
	}
	for k := 1; k < 360; k++ {
		if k%90 == 0 {
			continue // the axes: +-1 and +-i are the branch points of arctanh and arctan
		}
		s, c := math.Sincos(float64(k) * math.Pi / 180)
		add(complex(c, s))
	}
	return pts
}

func unitCircleFinite(z complex128) bool {
	return !cmplx.IsNaN(z) && !cmplx.IsInf(z)
}

// Select the original regression inputs independently of the installed math/cmplx
// (Ferratica-8h1lf). Round each square before subtraction. A fused
// multiply-subtract can retain a nonzero residual at every one of these points.
// For atanh the argument to atan is i*z, so the two coordinates swap roles.
func unitCircleAtanZeroDenominator(z complex128) bool {
	x, y := real(z), imag(z)
	return 1-float64(x*x) == float64(y*y)
}

// TestCmplxAtanFiniteOnUnitCircle: at every unit-circle point the helpers are finite and equal the explicit
// logarithms, arctan has real part +-pi/4, and the point set contains the historical regression inputs,
// including the two reciprocals that TestInverseOffCutUnchangedBmhw9 met.
func TestCmplxAtanFiniteOnUnitCircle(t *testing.T) {
	pts := unitCirclePoints()
	zeroAtan, zeroAtanh := 0, 0
	for _, z := range pts {
		if unitCircleAtanZeroDenominator(z) {
			zeroAtan++
		}
		if unitCircleAtanZeroDenominator(1i * z) {
			zeroAtanh++
		}
		got := cmplxAtan(z)
		if want := unitCircleAtanLog(z); !unitCircleFinite(got) || !bmhw9Close(got, want, 1e-14) {
			t.Errorf("cmplxAtan(%v) = %v, want %v", z, got, want)
		}
		// +-pi/4 to the conditioning of a point that is only on the circle to rounding (1e-16 over its
		// distance from +-i, at least 0.017 here).
		if want := math.Copysign(math.Pi/4, real(z)); math.Abs(real(got)-want) > 1e-13 {
			t.Errorf("Re cmplxAtan(%v) = %v, want %v on the unit circle", z, real(got), want)
		}
		got = cmplxAtanh(z)
		if want := unitCircleAtanhLog(z); !unitCircleFinite(got) || !bmhw9Close(got, want, 1e-14) {
			t.Errorf("cmplxAtanh(%v) = %v, want %v", z, got, want)
		}
		if want := math.Copysign(math.Pi/4, imag(z)); math.Abs(imag(got)-want) > 1e-13 {
			t.Errorf("Im cmplxAtanh(%v) = %v, want %v on the unit circle", z, imag(got), want)
		}
	}
	if zeroAtan < 10 || zeroAtanh < 10 {
		t.Errorf("only %d atan and %d atanh regression inputs among %d points", zeroAtan, zeroAtanh, len(pts))
	}
	for _, u := range []complex128{-0.6 - 0.8i, -0.6 + 0.8i} {
		z := 1 / u // at run time: the constant 1/(-0.6-0.8i) is folded exactly, to -0.6+0.8i
		if !unitCircleAtanZeroDenominator(z) {
			t.Errorf("the rounded atan denominator at %v should be zero", z)
		}
	}
}

// TestCmplxAtanUnchangedWhereMathCmplxIsFinite: for |u| <= 1e8 the helpers are math/cmplx bit for bit wherever
// math/cmplx returns a number, and they keep its answer for arguments that are not finite.
func TestCmplxAtanUnchangedWhereMathCmplxIsFinite(t *testing.T) {
	var pts []complex128
	for _, re := range []float64{-5e7, -2.3, -1, -0.6, -1e-9, 0, 1e-9, 0.4, 0.9, 1, 1.7, 3.1, 5e7} {
		for _, im := range []float64{-5e7, -2.2, -1, -0.8, -0.15, 0, 0.15, 0.8, 1, 2.2, 5e7} {
			pts = append(pts, complex(re, im))
		}
	}
	pts = append(pts, unitCirclePoints()...)
	same := func(a, b complex128) bool {
		return math.Float64bits(real(a)) == math.Float64bits(real(b)) && math.Float64bits(imag(a)) == math.Float64bits(imag(b))
	}
	for _, z := range pts {
		if want := cmplx.Atan(z); !cmplx.IsNaN(want) && !same(cmplxAtan(z), want) {
			t.Errorf("cmplxAtan(%v) = %v, math/cmplx has %v", z, cmplxAtan(z), want)
		}
		if want := cmplx.Atanh(z); !cmplx.IsNaN(want) && !same(cmplxAtanh(z), want) {
			t.Errorf("cmplxAtanh(%v) = %v, math/cmplx has %v", z, cmplxAtanh(z), want)
		}
	}
	nan, inf := math.NaN(), math.Inf(1)
	for _, z := range []complex128{complex(nan, 1), complex(1, nan), complex(nan, nan)} {
		if got := cmplxAtan(z); !cmplx.IsNaN(got) {
			t.Errorf("cmplxAtan(%v) = %v, want NaN", z, got)
		}
		if got := cmplxAtanh(z); !cmplx.IsNaN(got) {
			t.Errorf("cmplxAtanh(%v) = %v, want NaN", z, got)
		}
	}
	for _, z := range []complex128{complex(inf, 1), complex(-inf, -2), complex(1, inf), complex(3, -inf)} {
		if got, want := cmplxAtan(z), cmplx.Atan(z); !same(got, want) {
			t.Errorf("cmplxAtan(%v) = %v, math/cmplx has %v", z, got, want)
		}
	}
}

// TestCmplxAtanNextToBranchPoint: math/cmplx's other NaN, b = x^2 + (y-1)^2 == 0 by underflow of x^2 beside
// the branch point i (and its mirror images). The value is finite: with u = x + i, atan u = (log(1 + i u) -
// log(1 - i u))/(2i) and 1 + i u = i x, 1 - i u = 2 - i x, so Re = pi/4 (to x/4) and Im = log(2/|x|)/2.
func TestCmplxAtanNextToBranchPoint(t *testing.T) {
	for _, x := range []float64{1e-170, 1e-200, 1e-300, -1e-170, -1e-200, -1e-300} {
		for _, y := range []float64{1, -1} {
			z := complex(x, y)
			got := cmplxAtan(z)
			want := complex(math.Copysign(math.Pi/4, x), y*0.5*math.Log(2/math.Abs(x)))
			if !unitCircleFinite(got) || !bmhw9Close(got, want, 1e-14) {
				t.Errorf("cmplxAtan(%v) = %v, want %v", z, got, want)
			}
			// atanh(i z) = i atan(z): the same point for arctanh, next to its branch points +-1.
			gotH := cmplxAtanh(complex(-y, x))
			wantH := complex(-imag(want), real(want))
			if !unitCircleFinite(gotH) || !bmhw9Close(gotH, wantH, 1e-14) {
				t.Errorf("cmplxAtanh(%v) = %v, want %v", complex(-y, x), gotH, wantH)
			}
		}
	}
}

// TestCmplxAtanLargeFiniteArguments: the far field. math/cmplx.Atan returns NaN when x^2 or y^2 overflows
// (|x| or |y| above 1.3e154), and from about |u| = 1e16 with x > 0 it returns -pi/2 for +pi/2 (reducePi of
// the rounded quotient), with the imaginary part lost to cancellation long before. The value is +-pi/2 - 1/u
// to far below rounding, with the sign of x; the reference correction -1/u = (-x + i y)/(x^2 + y^2) is computed
// in big.Float, where nothing overflows. atanh u = -i atan(i u) is checked at the rotated point.
func TestCmplxAtanLargeFiniteArguments(t *testing.T) {
	big1 := func(v float64) *big.Float { return new(big.Float).SetPrec(200).SetFloat64(v) }
	nan, wrongSheet := 0, 0
	for _, z := range []complex128{
		// overflow of a square: NaN in math/cmplx
		complex(1e308, 1), complex(-1e308, 1), complex(1e308, -1), complex(1e160, 1e160), complex(-1e160, 1e160),
		complex(1e200, -3e250), complex(-1e200, 3), complex(1.7e308, 1.7e308), complex(-1.7e308, -1.7e308),
		complex(1e-300, 1e200), complex(-1e-300, 1e200), complex(1e-300, -1e200), complex(2, 1e155), complex(1e155, 2),
		// finite in math/cmplx, on the wrong sheet for x > 0
		complex(3e120, 4e120), complex(1e101, -1e101), complex(1e20, 1e20), complex(1e17, -3), complex(-1e20, 1e20),
		// finite in math/cmplx and on the right sheet, the imaginary part lost or inaccurate
		complex(1e9, 1), complex(-1e9, 1), complex(1e9, -5e8), complex(2e8, 0.5), complex(3, 1e9), complex(-3, -1e12),
		// one part tiny: its quotient by r^2 is still a number
		complex(1e-150, 1e9), complex(1e9, 1e-150), complex(-1e-150, -1e9), complex(1e140, 1e-140),
	} {
		got := cmplxAtan(z)
		switch legacy := cmplx.Atan(z); {
		case cmplx.IsNaN(legacy):
			nan++
		case real(legacy)*real(z) < 0:
			wrongSheet++
		}
		x, y := big1(real(z)), big1(imag(z))
		r2 := new(big.Float).Add(new(big.Float).Mul(x, x), new(big.Float).Mul(y, y))
		dre, _ := new(big.Float).Quo(x, r2).Float64() // Re 1/u
		dim, _ := new(big.Float).Quo(y, r2).Float64() // -Im 1/u
		want := complex(math.Copysign(math.Pi/2, real(z))-dre, dim)
		near := func(got, want float64) bool {
			return !math.IsNaN(got) && math.Abs(got-want) <= 1e-14*math.Abs(want)
		}
		if !near(real(got), real(want)) || !near(imag(got), imag(want)) {
			t.Errorf("cmplxAtan(%v) = %v, want %v", z, got, want)
		}
		// atanh(w) with i w = z, that is w = -i z: atanh w = -i atan z.
		w := complex(imag(z), -real(z))
		if got := cmplxAtanh(w); !near(real(got), imag(want)) || !near(imag(got), -real(want)) {
			t.Errorf("cmplxAtanh(%v) = %v, want %v", w, got, complex(imag(want), -real(want)))
		}
	}
	if nan < 10 || wrongSheet < 3 {
		t.Errorf("math/cmplx.Atan is NaN at %d and on the wrong sheet at %d of these points: the premise of this test changed",
			nan, wrongSheet)
	}
	// A real argument keeps math.Atan at any size.
	for _, x := range []float64{1e9, -1e9, 1e200, -1e308} {
		if got := cmplxAtan(complex(x, 0)); real(got) != math.Atan(x) || imag(got) != 0 {
			t.Errorf("cmplxAtan(%v) = %v, want math.Atan", x, got)
		}
	}
}

// TestCmplxAtanFarFieldJoinsMathCmplx: just inside and just outside |u| = 1e8, where the helper changes from
// math/cmplx to the expansion at infinity, the two agree to rounding in the real part and to the absolute
// accuracy of math/cmplx's quotient form (1e-16) in the imaginary part.
func TestCmplxAtanFarFieldJoinsMathCmplx(t *testing.T) {
	for _, dir := range []complex128{1, complex(0.6, 0.8), complex(-0.6, 0.8), complex(0.8, -0.6), complex(1e-3, 1), complex(-1, 1e-3)} {
		dir /= complex(cmplx.Abs(dir), 0)
		for _, r := range []float64{0.5e8, 0.99e8, 1.01e8, 2e8} {
			z := dir * complex(r, 0)
			got, legacy := cmplxAtan(z), cmplx.Atan(z)
			if math.Abs(real(got)-real(legacy)) > 4e-16 || math.Abs(imag(got)-imag(legacy)) > 4e-16 {
				t.Errorf("cmplxAtan(%v) = %v, math/cmplx has %v", z, got, legacy)
			}
		}
	}
}

// unitCircleRows are the four functions that reach math/cmplx's arctangent, with the reference value and
// derivative at u.
var unitCircleRows = []struct {
	fn    string
	base  string // the 256-bit base function, applied to u or 1/u
	recip bool
	// whether evalComplexAST and cevalRadicalSum implement the function at all (neither has arccot, and
	// cevalRadicalSum has no arccoth)
	inComplexAST, inRadicalSum bool
	value                      func(u complex128) complex128
	deriv                      func(u complex128) complex128
}{
	{"arctan", "atan", false, true, true, unitCircleAtanLog, func(u complex128) complex128 { return 1 / (1 + u*u) }},
	{"arccot", "atan", true, false, false, func(u complex128) complex128 { return unitCircleAtanLog(1 / u) }, func(u complex128) complex128 { return -1 / (1 + u*u) }},
	{"arctanh", "atanh", false, true, true, unitCircleAtanhLog, func(u complex128) complex128 { return 1 / (1 - u*u) }},
	{"arccoth", "atanh", true, true, false, func(u complex128) complex128 { return unitCircleAtanhLog(1 / u) }, func(u complex128) complex128 { return 1 / (1 - u*u) }},
}

// TestEvaluatorsFiniteOnUnitCircle: cdEval (default mode), the rendered verifier (rsEval), evalComplexAST and
// cevalRadicalSum return the principal value, and the first two its derivative, at every unit-circle point,
// for arctan, arccot, arctanh and arccoth (each evaluator for the functions it implements). Before the fix each of them returned NaN (or, from NaN, declined)
// at the points where math/cmplx does.
func TestEvaluatorsFiniteOnUnitCircle(t *testing.T) {
	const tol = 1e-11
	pts := unitCirclePoints()
	for _, row := range unitCircleRows {
		e := bmhw9Parse(t, row.fn+"(x)")
		t.Run(row.fn, func(t *testing.T) {
			for _, z := range pts {
				wantV, wantD := row.value(z), row.deriv(z)
				got, err := cdEval(e, "x", map[string]complex128{"x": z})
				if err != nil {
					t.Errorf("cdEval at %v: %v", z, err)
				} else if !bmhw9Close(got.v, wantV, tol) || !bmhw9Close(got.d, wantD, tol) {
					t.Errorf("cdEval at %v: (%v, %v), want (%v, %v)", z, got.v, got.d, wantV, wantD)
				}
				env := newRsEnv(nil, nil, "x")
				env.syms["x"] = rsDual{z, 1}
				if r, ok := env.rsEval(e); !ok {
					t.Errorf("rsEval at %v: declined", z)
				} else if !bmhw9Close(r.v, wantV, tol) || !bmhw9Close(r.d, wantD, tol) {
					t.Errorf("rsEval at %v: (%v, %v), want (%v, %v)", z, r.v, r.d, wantV, wantD)
				}
				if v, ok := evalComplexAST(e, map[string]complex128{"x": z}); !row.inComplexAST {
					if ok {
						t.Errorf("evalComplexAST now evaluates %s: set inComplexAST", row.fn)
					}
				} else if !ok {
					t.Errorf("evalComplexAST at %v: not evaluated", z)
				} else if !bmhw9Close(v, wantV, tol) {
					t.Errorf("evalComplexAST at %v: %v, want %v", z, v, wantV)
				}
				if v, ok := cevalRadicalSum(e, z); !row.inRadicalSum {
					if ok {
						t.Errorf("cevalRadicalSum now evaluates %s: set inRadicalSum", row.fn)
					}
				} else if !ok {
					t.Errorf("cevalRadicalSum at %v: not evaluated", z)
				} else if !bmhw9Close(v, wantV, tol) {
					t.Errorf("cevalRadicalSum at %v: %v, want %v", z, v, wantV)
				}
			}
		})
	}
}

// TestBigInverseFiniteOnUnitCircle: the 256-bit recheck. bigInverse lifts atan from complex128 off the cuts,
// so it declined (NaN does not convert) at the points where math/cmplx.Atan is NaN; bigAtanh is computed at
// the working precision and never had the defect. Both must now evaluate every point, to the lift's float64
// resolution for atan.
func TestBigInverseFiniteOnUnitCircle(t *testing.T) {
	env := &rsBigEnv{}
	for _, row := range unitCircleRows {
		for _, z := range unitCirclePoints() {
			arg := z
			if row.recip {
				arg = 1 / z
			}
			bz, ok := rsBigFromComplex(arg)
			if !ok {
				t.Fatal(arg)
			}
			v, _, okV := env.bigInverse(row.base, bz)
			if !okV {
				t.Errorf("%s(%v) declined by the 256-bit evaluator", row.base, arg)
				continue
			}
			got, okC := v.c128()
			want := row.value(z)
			if row.recip {
				want = unitCircleRows[map[string]int{"atan": 0, "atanh": 2}[row.base]].value(arg)
			}
			if !okC || !bmhw9Close(got, want, 1e-12) {
				t.Errorf("%s(%v): 256-bit %v, want %v", row.base, arg, got, want)
			}
		}
	}
}

// TestHighPrecisionVerifierOnUnitCircle: the 256-bit verifier certifies d/dx arctan(x) = 1/(1+x^2) and
// d/dx arctanh(x) = 1/(1-x^2) at unit-circle samples, and refutes a wrong integrand there, instead of
// losing the samples.
func TestHighPrecisionVerifierOnUnitCircle(t *testing.T) {
	var pts []complex128
	for _, z := range unitCirclePoints() {
		if unitCircleAtanZeroDenominator(z) || unitCircleAtanZeroDenominator(1i*z) {
			pts = append(pts, z)
		}
		if len(pts) == 8 {
			break
		}
	}
	if len(pts) < 8 {
		t.Fatalf("only %d defect points", len(pts))
	}
	for _, row := range []struct{ answer, integrand, wrong string }{
		{"arctan(x)", "1/(1+x^2)", "1/(1-x^2)"},
		{"arctanh(x)", "1/(1-x^2)", "1/(1+x^2)"},
	} {
		t.Run(fmt.Sprint(row.answer), func(t *testing.T) {
			hpCertified(t, row.answer, row.integrand, pts, 1e-12)
			hpRefuted(t, row.answer, row.wrong, pts)
		})
	}
}
