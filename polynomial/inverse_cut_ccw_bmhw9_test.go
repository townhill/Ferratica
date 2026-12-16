package polynomial

// Ferratica-bmhw9: the inverse trigonometric and hyperbolic functions take their value ON a cut by
// counter-clockwise continuity (Kahan; Mathematica's ArcSin[2] = pi/2 - 1.317i), user decision 2026-11-07,
// and every evaluator carries a derivative of the SAME branch as the value. NIST Handbook 4.23(ii) and
// 4.37(ii) say only "two-valued on the cuts".
//
// The table below restates that decision independently of the implementation. With u = x + i*y, the
// value on a cut is the limit from
//
//	asin, acos, atanh   [1, inf): BELOW      (-inf, -1]: ABOVE
//	acosh               (-inf, 1]: ABOVE
//	atan, asinh         [i, i*inf): the RIGHT    (-i*inf, -i]: the LEFT
//
// and arcsec, arccsc, arccot, arcsech, arccsch, arccoth are the base function at the exact reciprocal 1/u
// (acos, asin, atan, acosh, asinh, atanh). The expected values are therefore math/cmplx evaluated OFF the
// cut at the counter-clockwise side offset (1e-12), and the expected derivatives are finite differences,
// not formulas.

import (
	"fmt"
	"math"
	"math/cmplx"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

const bmhw9Offset = 1e-12

var bmhw9Base = map[string]func(complex128) complex128{
	"asin": cmplx.Asin, "acos": cmplx.Acos, "atan": cmplx.Atan,
	"asinh": cmplx.Asinh, "acosh": cmplx.Acosh, "atanh": cmplx.Atanh,
}

// bmhw9Side is the offset from w to the counter-clockwise side of the cut of base that w lies on, and false
// when w is on no cut of base.
func bmhw9Side(base string, w complex128) (complex128, bool) {
	re, im := real(w), imag(w)
	switch base {
	case "asin", "acos", "atanh":
		if im == 0 && re > 1 {
			return complex(0, -bmhw9Offset), true
		}
		if im == 0 && re < -1 {
			return complex(0, bmhw9Offset), true
		}
	case "acosh":
		if im == 0 && re < 1 {
			return complex(0, bmhw9Offset), true
		}
	case "atan", "asinh":
		if re == 0 && im > 1 {
			return complex(bmhw9Offset, 0), true
		}
		if re == 0 && im < -1 {
			return complex(-bmhw9Offset, 0), true
		}
	}
	return 0, false
}

// bmhw9Reciprocal is the exact reciprocal of an exact real or exact imaginary number.
func bmhw9Reciprocal(u complex128) complex128 {
	if imag(u) == 0 {
		return complex(1/real(u), 0)
	}
	return complex(0, -1/imag(u))
}

// bmhw9Limit is base(w) read from the counter-clockwise side: math/cmplx at w plus the side offset, off the
// cut. It requires w to be on a cut.
func bmhw9Limit(t *testing.T, base string, w complex128) complex128 {
	t.Helper()
	side, ok := bmhw9Side(base, w)
	if !ok {
		t.Fatalf("%s: %v is not on a cut", base, w)
	}
	return bmhw9Base[base](w + side)
}

func bmhw9Parse(t *testing.T, src string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("%s did not parse: %v", src, errs)
	}
	return e
}

type bmhw9Case struct {
	fn      string // as written in the source
	base    string // base function of the table
	recip   bool   // fn(u) = base(1/u)
	imagArg bool   // the argument is i*x, not x
	xs      []float64
}

var bmhw9OnCutCases = []bmhw9Case{
	{"arcsin", "asin", false, false, []float64{1.5, 2, 3, -1.5, -2, -3}},
	{"arccos", "acos", false, false, []float64{1.5, 2, 3, -1.5, -2, -3}},
	{"arctanh", "atanh", false, false, []float64{1.5, 2, 3, -1.5, -2, -3}},
	{"arccosh", "acosh", false, false, []float64{-3, -1.5, -0.5, 0.25, 0.9}},
	{"arctan", "atan", false, true, []float64{1.5, 2, 3, -1.5, -2, -3}},
	{"arcsinh", "asinh", false, true, []float64{1.5, 2, 3, -1.5, -2, -3}},
	{"arcsec", "acos", true, false, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	{"arccsc", "asin", true, false, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	{"arccoth", "atanh", true, false, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	{"arccot", "atan", true, true, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	{"arccsch", "asinh", true, true, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	{"arcsech", "acosh", true, false, []float64{1.5, 2, 4, -0.5, -2, -4}},
}

func (c bmhw9Case) arg(x float64) complex128 {
	if c.imagArg {
		return complex(0, x)
	}
	return complex(x, 0)
}

func (c bmhw9Case) baseArg(x float64) complex128 {
	if c.recip {
		return bmhw9Reciprocal(c.arg(x))
	}
	return c.arg(x)
}

func (c bmhw9Case) source() string {
	if c.imagArg {
		return c.fn + "(i*x)"
	}
	return c.fn + "(x)"
}

// limit is the counter-clockwise limit value at x.
func (c bmhw9Case) limit(t *testing.T, x float64) complex128 {
	return bmhw9Limit(t, c.base, c.baseArg(x))
}

func bmhw9Close(a, b complex128, tol float64) bool {
	return cmplx.Abs(a-b) <= tol*(1+cmplx.Abs(b))
}

// TestInverseOnCutValueAndDerivativeBmhw9: for every function and cut segment, in the default mode and
// the real-axis mode of cdEval, the value is the counter-clockwise limit and the derivative is both the
// finite difference of the RETURNED value along the cut and the finite difference of the analytic function
// from the counter-clockwise side.
func TestInverseOnCutValueAndDerivativeBmhw9(t *testing.T) {
	const h = 1e-6
	const tol = 1e-6
	for _, c := range bmhw9OnCutCases {
		e := bmhw9Parse(t, c.source())
		for _, mode := range []string{"default", "real-axis"} {
			eval := func(x float64) cdual {
				env := map[string]complex128{"x": complex(x, 0)}
				if mode == "real-axis" {
					env[cdRealAxisKey] = 0
				}
				got, err := cdEval(e, "x", env)
				if err != nil {
					t.Fatalf("%s at x=%v (%s): %v", c.source(), x, mode, err)
				}
				return got
			}
			for _, x := range c.xs {
				t.Run(fmt.Sprintf("%s/x=%v/%s", c.fn, x, mode), func(t *testing.T) {
					got := eval(x)
					want := c.limit(t, x)
					if !bmhw9Close(got.v, want, tol) {
						t.Errorf("value %v, want the counter-clockwise limit %v", got.v, want)
					}
					along := (eval(x+h).v - eval(x-h).v) / complex(2*h, 0)
					if !bmhw9Close(got.d, along, tol) {
						t.Errorf("derivative %v is not the finite difference of the returned value along the cut, %v", got.d, along)
					}
					side := (c.limit(t, x+h) - c.limit(t, x-h)) / complex(2*h, 0)
					if !bmhw9Close(got.d, side, tol) {
						t.Errorf("derivative %v is not the analytic derivative from the counter-clockwise side, %v", got.d, side)
					}
				})
			}
		}
	}
}

// TestInverseOnCutValueIndependentOfZeroSignBmhw9: the same exact number reached by operations that leave a
// -0 or a +0 gives the same counter-clockwise value, for real-axis and imaginary-axis cuts.
func TestInverseOnCutValueIndependentOfZeroSignBmhw9(t *testing.T) {
	real2 := []string{"2", "-(-2)", "(-1)*(-2)", "4/2", "(-2)*(-1)", "0-(-2)", "-(0-2)", "1+1", "(-4)/(-2)"}
	imag2 := []string{"2*i", "i*2", "-(-2*i)", "(-2)*(-i)", "(-i)*(-2)", "0-(-2*i)", "-(0-2*i)", "i+i", "4*i/2"}
	rows := []struct {
		fn      string
		base    string
		spelled []string
		arg     complex128 // the exact value every spelling denotes
	}{
		{"arcsin", "asin", real2, 2}, {"arccos", "acos", real2, 2}, {"arctanh", "atanh", real2, 2},
		{"arcsin", "asin", mapNegate(real2), -2}, {"arccos", "acos", mapNegate(real2), -2}, {"arctanh", "atanh", mapNegate(real2), -2},
		{"arccosh", "acosh", mapNegate(real2), -2},
		{"arctan", "atan", imag2, 2i}, {"arcsinh", "asinh", imag2, 2i},
		{"arctan", "atan", mapNegate(imag2), -2i}, {"arcsinh", "asinh", mapNegate(imag2), -2i},
	}
	for _, row := range rows {
		want := bmhw9Limit(t, row.base, row.arg)
		for _, spelling := range row.spelled {
			src := row.fn + "(" + spelling + ")"
			t.Run(src, func(t *testing.T) {
				e := bmhw9Parse(t, src)
				for _, mode := range []string{"default", "real-axis"} {
					env := map[string]complex128{"x": complex(0.3, 0.7)}
					if mode == "real-axis" {
						env = map[string]complex128{"x": 0.3, cdRealAxisKey: 0}
					}
					got, err := cdEval(e, "x", env)
					if err != nil {
						t.Fatal(err)
					}
					if !bmhw9Close(got.v, want, 1e-6) {
						t.Errorf("%s mode: %v, want %v", mode, got.v, want)
					}
				}
			})
		}
	}
}

// mapNegate wraps every spelling in a negation, so a spelling of 2 becomes a spelling of -2.
func mapNegate(spellings []string) []string {
	out := make([]string, len(spellings))
	for i, s := range spellings {
		out[i] = "-(" + s + ")"
	}
	return out
}

// bmhw9Atan and bmhw9Atanh are math/cmplx's Atan and Atanh, and where math/cmplx returns NaN for a finite
// argument (1 - x^2 - y^2 == 0 in floating point: points of the unit circle such as 1/(-0.6-0.8i), see
// inverse_atan_unit_circle_test.go) the explicit logarithms, which are the same principal value off the cuts.
// A NaN reference could never be met, by any evaluator.
func bmhw9Atan(z complex128) complex128 {
	if v := cmplx.Atan(z); !cmplx.IsNaN(v) || cmplx.IsNaN(z) {
		return v
	}
	return (cmplx.Log(1+1i*z) - cmplx.Log(1-1i*z)) / 2i
}

func bmhw9Atanh(z complex128) complex128 {
	if v := cmplx.Atanh(z); !cmplx.IsNaN(v) || cmplx.IsNaN(z) {
		return v
	}
	return (cmplx.Log(1+z) - cmplx.Log(1-z)) / 2
}

// bmhw9Legacy is the value and derivative of today's evaluators OFF the cuts: math/cmplx for the value and
// the radicals of the previous derivative rules.
func bmhw9Legacy(fn string, z complex128) (complex128, complex128) {
	w := 1 / z
	dw := -1 / (z * z)
	switch fn {
	case "asin":
		return cmplx.Asin(z), 1 / cmplx.Sqrt(1-z*z)
	case "acos":
		return cmplx.Acos(z), -1 / cmplx.Sqrt(1-z*z)
	case "asinh":
		return cmplx.Asinh(z), 1 / cmplx.Sqrt(1+z*z)
	case "acosh":
		return cmplx.Acosh(z), 1 / (cmplx.Sqrt(z-1) * cmplx.Sqrt(z+1))
	case "atan":
		return bmhw9Atan(z), 1 / (1 + z*z)
	case "atanh":
		return bmhw9Atanh(z), 1 / (1 - z*z)
	case "acoth":
		return bmhw9Atanh(w), 1 / (1 - z*z)
	case "acot":
		return bmhw9Atan(w), dw / (1 + w*w)
	case "asec":
		return cmplx.Acos(w), -dw / cmplx.Sqrt(1-w*w)
	case "acsc":
		return cmplx.Asin(w), dw / cmplx.Sqrt(1-w*w)
	case "asech":
		r := cmplx.Sqrt(w-1) * cmplx.Sqrt(w+1)
		return cmplx.Log(w + r), dw / r
	case "acsch":
		return cmplx.Asinh(w), dw / cmplx.Sqrt(1+w*w)
	}
	return cmplx.NaN(), cmplx.NaN()
}

var bmhw9Spelling = map[string]string{
	"asin": "arcsin", "acos": "arccos", "asinh": "arcsinh", "acosh": "arccosh", "atan": "arctan", "atanh": "arctanh",
	"acoth": "arccoth", "acot": "arccot", "asec": "arcsec", "acsc": "arccsc", "asech": "arcsech", "acsch": "arccsch",
}

// TestInverseOffCutUnchangedBmhw9: away from every cut the value is math/cmplx's and the derivative equals
// the one the evaluator computed before, to rounding. Complex points off both axes, and exact real and exact
// imaginary points that lie on no cut of the function.
func TestInverseOffCutUnchangedBmhw9(t *testing.T) {
	var grid []complex128
	for _, re := range []float64{-2.3, -1.1, -0.6, 0.4, 0.9, 1.7, 3.1} {
		for _, im := range []float64{-2.2, -0.8, -0.15, 0.15, 0.8, 2.2} {
			grid = append(grid, complex(re, im))
		}
	}
	axis := map[string][]complex128{
		"asin":  {0.3, -0.6, 0.9, 0.4i, -1.7i, 2.5i},
		"acos":  {0.3, -0.6, 0.9, 0.4i, -1.7i, 2.5i},
		"atanh": {0.3, -0.6, 0.9, 0.4i, -1.7i, 2.5i},
		"asinh": {0.3, -2.5, 1.7, 0.4i, -0.9i},
		"atan":  {0.3, -2.5, 1.7, 0.4i, -0.9i},
		"acosh": {1.5, 4, 0.4i, -2i, 3i},
		"acoth": {1.5, -3, 0.5i, -2i},
		"acot":  {0.4, -3, 2i, -1.5i},
		"asec":  {1.5, -4, 0.5i, -2i},
		"acsc":  {1.5, -4, 0.5i, -2i},
		"asech": {0.5, 0.9, 0.5i, -3i},
		"acsch": {0.5, -3, 2i, -1.5i},
	}
	for _, fn := range []string{"asin", "acos", "asinh", "acosh", "atan", "atanh", "acoth", "acot", "asec", "acsc", "asech", "acsch"} {
		src := bmhw9Spelling[fn] + "(x)"
		e := bmhw9Parse(t, src)
		points := append(append([]complex128{}, grid...), axis[fn]...)
		for _, z := range points {
			wantV, wantD := bmhw9Legacy(fn, z)
			got, err := cdEval(e, "x", map[string]complex128{"x": z})
			if err != nil {
				t.Errorf("%s at %v: %v", src, z, err)
				continue
			}
			if !bmhw9Close(got.v, wantV, 1e-11) || !bmhw9Close(got.d, wantD, 1e-11) {
				t.Errorf("%s at %v: (value, derivative) = (%v, %v), want (%v, %v)", src, z, got.v, got.d, wantV, wantD)
			}
		}
	}
}

// TestEvalComplexASTInverseOnCutBmhw9: evalComplexAST (the numeric root-sum evaluator) reads atan, atanh,
// arccoth, arcsech and arccsch on a cut by the same counter-clockwise rule.
func TestEvalComplexASTInverseOnCutBmhw9(t *testing.T) {
	rows := []struct {
		src  string
		base string
		w    complex128 // the argument of the base function, exact
	}{
		{"arctan(2*i)", "atan", 2i}, {"arctan(-2*i)", "atan", -2i}, {"arctan(3*i)", "atan", 3i},
		{"arctanh(2)", "atanh", 2}, {"arctanh(-2)", "atanh", -2}, {"arctanh(3)", "atanh", 3},
		{"arccoth(0.5)", "atanh", 2}, {"arccoth(-0.5)", "atanh", -2}, {"arccoth(1/3)", "atanh", 3},
		{"arcsech(2)", "acosh", 0.5}, {"arcsech(-0.5)", "acosh", -2}, {"arcsech(-4)", "acosh", -0.25},
		{"arccsch(0.5*i)", "asinh", -2i}, {"arccsch(-0.5*i)", "asinh", 2i}, {"arccsch(i/3)", "asinh", -3i},
	}
	for _, row := range rows {
		t.Run(row.src, func(t *testing.T) {
			got, ok := evalComplexAST(bmhw9Parse(t, row.src), map[string]complex128{})
			if !ok {
				t.Fatal("not evaluated")
			}
			want := bmhw9Limit(t, row.base, row.w)
			if !bmhw9Close(got, want, 1e-6) {
				t.Errorf("%v, want the counter-clockwise limit %v", got, want)
			}
		})
	}
}

// TestRsEnvInverseHyperbolicOnCutBmhw9: the rendered verifier's arcsech and arccsch evaluate a value on the cut
// of the base function (it is noted, TestRsEnvNotesArcsechArccschCuts1n986, so that the caller discards the
// sample, but not declined here); it takes the counter-clockwise value and a derivative of the same branch.
func TestRsEnvInverseHyperbolicOnCutBmhw9(t *testing.T) {
	cases := []bmhw9Case{
		{"arcsech", "acosh", true, false, []float64{1.5, 2, 4, -0.5, -2, -4}},
		{"arccsch", "asinh", true, true, []float64{0.3, 0.5, 0.8, -0.3, -0.5, -0.8}},
	}
	const h = 1e-6
	for _, c := range cases {
		e := bmhw9Parse(t, c.source())
		eval := func(x float64) rsDual {
			env := newRsEnv(nil, nil, "x")
			env.syms["x"] = rsDual{complex(x, 0), 1}
			got, ok := env.rsEval(e)
			if !ok {
				t.Fatalf("%s at %v: declined", c.source(), x)
			}
			return got
		}
		for _, x := range c.xs {
			t.Run(fmt.Sprintf("%s/x=%v", c.fn, x), func(t *testing.T) {
				got := eval(x)
				want := c.limit(t, x)
				if !bmhw9Close(got.v, want, 1e-6) {
					t.Errorf("value %v, want %v", got.v, want)
				}
				along := (eval(x+h).v - eval(x-h).v) / complex(2*h, 0)
				if !bmhw9Close(got.d, along, 1e-6) {
					t.Errorf("derivative %v is not the finite difference of the returned value, %v", got.d, along)
				}
			})
		}
	}
}

// TestRsEnvDeclinesInverseCutsBmhw9 pins the rendered verifier's policy, which this change leaves alone: a
// sample ON a cut of asin, acos, atan, atanh, asinh, acosh, arccot, arcsec, arccsc or arccoth is flagged
// (minCut) so that the caller discards it, whatever value is computed there.
func TestRsEnvDeclinesInverseCutsBmhw9(t *testing.T) {
	rows := []struct {
		src string
		x   float64
	}{
		{"arcsin(x)", 3}, {"arcsin(x)", -3}, {"arccos(x)", 3}, {"arctanh(x)", -3}, {"arccosh(x)", -3},
		{"arctan(i*x)", 3}, {"arcsinh(i*x)", -3},
		{"arcsec(x)", 0.5}, {"arccsc(x)", -0.5}, {"arccoth(x)", 0.5}, {"arccot(i*x)", 0.5},
	}
	for _, row := range rows {
		env := newRsEnv(nil, nil, "x")
		env.syms["x"] = rsDual{complex(row.x, 0), 1}
		_, ok := env.rsEval(bmhw9Parse(t, row.src))
		if ok && env.minCut >= rsCutTol {
			t.Errorf("%s at %v is on a cut but was neither declined nor flagged: minCut = %v", row.src, row.x, env.minCut)
		}
	}
}

// TestCevalRadicalSumInverseOnCutBmhw9: the complex evaluator of the radical-sum verifier uses the same
// counter-clockwise values.
func TestCevalRadicalSumInverseOnCutBmhw9(t *testing.T) {
	rows := []struct {
		src  string
		base string
		x    complex128
	}{
		{"arcsin(x)", "asin", 2}, {"arcsin(x)", "asin", -2}, {"arccos(x)", "acos", 2}, {"arccos(x)", "acos", -3},
		{"arctanh(x)", "atanh", 2}, {"arctanh(x)", "atanh", -3}, {"arctan(x)", "atan", 2i}, {"arctan(x)", "atan", -3i},
	}
	for _, row := range rows {
		t.Run(fmt.Sprintf("%s/x=%v", row.src, row.x), func(t *testing.T) {
			got, ok := cevalRadicalSum(bmhw9Parse(t, row.src), row.x)
			if !ok {
				t.Fatal("not evaluated")
			}
			want := bmhw9Limit(t, row.base, row.x)
			if !bmhw9Close(got, want, 1e-6) {
				t.Errorf("%v, want %v", got, want)
			}
		})
	}
}

func bmhw9Verdict(t *testing.T, answer, integrand string, xs []float64) cdVerdict {
	t.Helper()
	points := make([]complex128, len(xs))
	for i, x := range xs {
		points[i] = complex(x, 0)
	}
	v, err := verifyByComplexADAtRealAxis(answer, integrand, "x", nil, points)
	if err != nil {
		t.Fatalf("d/dx %s vs %s: %v", answer, integrand, err)
	}
	return v
}

func bmhw9Certified(t *testing.T, answer, integrand string, xs []float64) {
	t.Helper()
	v := bmhw9Verdict(t, answer, integrand, xs)
	if v.checked != len(xs) || v.worst > 1e-9 {
		t.Errorf("d/dx [%s] vs [%s]: checked %d of %d, worst relative error %.3g; want certified (excluded %v)",
			answer, integrand, v.checked, len(xs), v.worst, v.excluded)
	}
}

func bmhw9Refuted(t *testing.T, answer, integrand string, xs []float64) {
	t.Helper()
	v := bmhw9Verdict(t, answer, integrand, xs)
	if v.checked != len(xs) || v.worst < 1e-3 {
		t.Errorf("d/dx [%s] vs [%s]: checked %d of %d, worst relative error %.3g; want refuted (excluded %v)",
			answer, integrand, v.checked, len(xs), v.worst, v.excluded)
	}
}

var (
	bmhw9Above1 = []float64{1.5, 2, 3}    // [1, inf)
	bmhw9Below1 = []float64{-1.5, -2, -3} // (-inf, -1]
	bmhw9Both1  = []float64{1.5, 2, 3, -1.5, -2, -3}
)

// TestRealAxisVerifierArcsinArccosBmhw9: under real-line counting arcsin(x) IS an antiderivative of
// 1/sqrt(1-x^2) on x > 1 and on x < -1 (the integrand read by the principal sqrt, closed on top), and arccos
// of -1/sqrt(1-x^2). The value-level rows pin WHICH side the returned value is: the explicit logarithm
// -i*log(i*x+sqrt(1-x^2)) is the counter-clockwise arcsin on both rays, so arcsin(x)^2/2 certifies against
// it, and against the other side it is refuted.
func TestRealAxisVerifierArcsinArccosBmhw9(t *testing.T) {
	t.Run("arcsin is an antiderivative of 1/sqrt(1-x^2)", func(t *testing.T) {
		bmhw9Certified(t, "arcsin(x)", "1/sqrt(1-x^2)", bmhw9Both1)
		bmhw9Refuted(t, "-arcsin(x)", "1/sqrt(1-x^2)", bmhw9Both1)
		// The explicit counter-clockwise answer on x > 1 is pi/2 - i*log(x+sqrt(x^2-1)); the conjugate is wrong.
		bmhw9Certified(t, "pi/2-i*log(x+sqrt(x^2-1))", "1/sqrt(1-x^2)", bmhw9Above1)
		bmhw9Refuted(t, "pi/2+i*log(x+sqrt(x^2-1))", "1/sqrt(1-x^2)", bmhw9Above1)
	})
	t.Run("arccos is an antiderivative of -1/sqrt(1-x^2)", func(t *testing.T) {
		bmhw9Certified(t, "arccos(x)", "-1/sqrt(1-x^2)", bmhw9Both1)
		bmhw9Refuted(t, "arccos(x)", "1/sqrt(1-x^2)", bmhw9Both1)
	})
	t.Run("arcsin value is the counter-clockwise side", func(t *testing.T) {
		explicit := "-i*log(i*x+sqrt(1-x^2))"
		bmhw9Certified(t, "arcsin(x)^2/2", explicit+"/sqrt(1-x^2)", bmhw9Both1)
		aboveOnPositive := "(pi/2+i*log(x+sqrt(x^2-1)))" // the ABOVE value on [1, inf)
		bmhw9Refuted(t, "arcsin(x)^2/2", aboveOnPositive+"/sqrt(1-x^2)", bmhw9Above1)
		belowOnNegative := "(-pi/2-i*log(-x+sqrt(x^2-1)))" // the BELOW value on (-inf, -1]
		bmhw9Refuted(t, "arcsin(x)^2/2", belowOnNegative+"/sqrt(1-x^2)", bmhw9Below1)
	})
	t.Run("arccos value is the counter-clockwise side", func(t *testing.T) {
		explicit := "(pi/2+i*log(i*x+sqrt(1-x^2)))" // pi/2 - arcsin
		bmhw9Certified(t, "arccos(x)^2/2", "-"+explicit+"/sqrt(1-x^2)", bmhw9Both1)
		aboveOnPositive := "(-i*log(x+sqrt(x^2-1)))" // the ABOVE value of arccos on [1, inf)
		bmhw9Refuted(t, "arccos(x)^2/2", "-"+aboveOnPositive+"/sqrt(1-x^2)", bmhw9Above1)
	})
}

// TestRealAxisVerifierArcsecArccscBmhw9: arcsec(x) = arccos(1/x) and arccsc(x) = arcsin(1/x) on the finite cut
// (-1, 0) and (0, 1), where 1/x is a real number of modulus above 1. d arcsec/dx = 1/(|x| sqrt(x^2-1)), read
// with the principal sqrt of the negative x^2-1.
func TestRealAxisVerifierArcsecArccscBmhw9(t *testing.T) {
	positive := []float64{0.3, 0.5, 0.8}
	negative := []float64{-0.3, -0.5, -0.8}
	t.Run("derivative", func(t *testing.T) {
		bmhw9Certified(t, "arcsec(x)", "1/(x*sqrt(x^2-1))", positive)
		bmhw9Certified(t, "arcsec(x)", "-1/(x*sqrt(x^2-1))", negative)
		bmhw9Certified(t, "arccsc(x)", "-1/(x*sqrt(x^2-1))", positive)
		bmhw9Certified(t, "arccsc(x)", "1/(x*sqrt(x^2-1))", negative)
		bmhw9Refuted(t, "arcsec(x)", "-1/(x*sqrt(x^2-1))", positive)
	})
	t.Run("arcsec value is the counter-clockwise side", func(t *testing.T) {
		explicit := "(pi/2+i*log(i/x+sqrt(1-1/x^2)))" // arccos(1/x) from the counter-clockwise side
		bmhw9Certified(t, "arcsec(x)^2/2", explicit+"/(x*sqrt(x^2-1))", positive)
		bmhw9Certified(t, "arcsec(x)^2/2", "-"+explicit+"/(x*sqrt(x^2-1))", negative)
		wrong := "(-i*log(1/x+sqrt(1/x^2-1)))" // the ABOVE value of arccos(w) on w > 1
		bmhw9Refuted(t, "arcsec(x)^2/2", wrong+"/(x*sqrt(x^2-1))", positive)
	})
}

// TestRealAxisVerifierArctanArctanhBmhw9: arctanh on the real rays and arctan(i*x) on the imaginary rays
// beyond the branch points, against the explicit logarithms (1/2)(log(1+z) - log(1-z)) and
// (1/(2i))(log(1+iz) - log(1-iz)), which are the counter-clockwise values.
func TestRealAxisVerifierArctanArctanhBmhw9(t *testing.T) {
	t.Run("arctanh", func(t *testing.T) {
		bmhw9Certified(t, "arctanh(x)", "1/(1-x^2)", bmhw9Both1)
		explicit := "(log(1+x)-log(1-x))/2"
		bmhw9Certified(t, "arctanh(x)^2/2", explicit+"/(1-x^2)", bmhw9Both1)
		aboveOnPositive := "(log(sqrt((x+1)/(x-1)))+i*pi/2)" // arctanh(2) read from above
		bmhw9Refuted(t, "arctanh(x)^2/2", aboveOnPositive+"/(1-x^2)", bmhw9Above1)
	})
	t.Run("arctan on the imaginary axis", func(t *testing.T) {
		bmhw9Certified(t, "arctan(i*x)", "i/(1-x^2)", bmhw9Both1)
		explicit := "((log(1-x)-log(1+x))/(2*i))"
		bmhw9Certified(t, "arctan(i*x)^2/2", explicit+"*i/(1-x^2)", bmhw9Both1)
		leftOnUpper := "(-pi/2+i*log(sqrt((x+1)/(x-1))))" // the LEFT value on [i, i*inf)
		bmhw9Refuted(t, "arctan(i*x)^2/2", leftOnUpper+"*i/(1-x^2)", bmhw9Above1)
	})
}

// TestRealAxisVerifierArcsinhArccoshBmhw9: arcsinh(i*x) on the imaginary rays (an antiderivative of
// i/sqrt(1-x^2)) and arccosh on (-inf, 1].
func TestRealAxisVerifierArcsinhArccoshBmhw9(t *testing.T) {
	t.Run("arcsinh on the imaginary axis", func(t *testing.T) {
		bmhw9Certified(t, "arcsinh(i*x)", "i/sqrt(1-x^2)", bmhw9Both1)
		explicit := "log(i*x+sqrt(1-x^2))"
		bmhw9Certified(t, "arcsinh(i*x)^2/2", explicit+"*i/sqrt(1-x^2)", bmhw9Both1)
		leftOnUpper := "(-log(x+sqrt(x^2-1))+i*pi/2)" // the LEFT value on [i, i*inf)
		bmhw9Refuted(t, "arcsinh(i*x)^2/2", leftOnUpper+"*i/sqrt(1-x^2)", bmhw9Above1)
	})
	t.Run("arccosh on (-inf, 1]", func(t *testing.T) {
		xs := []float64{-3, -1.5, -0.5, 0.25, 0.9}
		bmhw9Certified(t, "arccosh(x)", "1/(sqrt(x-1)*sqrt(x+1))", xs)
		explicit := "log(x+sqrt(x+1)*sqrt(x-1))"
		bmhw9Certified(t, "arccosh(x)^2/2", explicit+"/(sqrt(x-1)*sqrt(x+1))", xs)
	})
}

// TestInverseOnCutOtherSpellingsBmhw9: the alias spellings reach the same code.
func TestInverseOnCutOtherSpellingsBmhw9(t *testing.T) {
	pairs := [][2]string{{"asin", "arcsin"}, {"acos", "arccos"}, {"atan", "arctan"}, {"asinh", "arcsinh"},
		{"acosh", "arccosh"}, {"atanh", "arctanh"}, {"acot", "arccot"}, {"asec", "arcsec"}, {"acsc", "arccsc"},
		{"acoth", "arccoth"}, {"asech", "arcsech"}, {"asech", "arsech"}, {"acsch", "arccsch"}, {"acsch", "arcsch"}}
	for _, pair := range pairs {
		for _, arg := range []string{"x", "i*x"} {
			short := bmhw9Parse(t, pair[0]+"("+arg+")")
			long := bmhw9Parse(t, pair[1]+"("+arg+")")
			for _, x := range []float64{0.5, 2, -2, -0.5} {
				env := map[string]complex128{"x": complex(x, 0)}
				a, errA := cdEval(short, "x", env)
				b, errB := cdEval(long, "x", env)
				if (errA == nil) != (errB == nil) || (errA == nil && (a != b)) {
					t.Errorf("%s vs %s at %v(%s): (%v, %v) against (%v, %v)", pair[0], pair[1], x, arg, a, errA, b, errB)
				}
			}
		}
	}
}

// TestInverseCCWHelperBmhw9: cmplxInverseValue, the one helper behind every evaluator, against the table.
func TestInverseCCWHelperBmhw9(t *testing.T) {
	for _, c := range bmhw9OnCutCases {
		name := map[string]string{
			"arcsin": "asin", "arccos": "acos", "arctanh": "atanh", "arccosh": "acosh", "arctan": "atan",
			"arcsinh": "asinh", "arcsec": "asec", "arccsc": "acsc", "arccoth": "acoth", "arccot": "acot",
			"arccsch": "acsch", "arcsech": "asech",
		}[c.fn]
		for _, x := range c.xs {
			got := cmplxInverseValue(name, c.arg(x))
			if want := c.limit(t, x); !bmhw9Close(got, want, 1e-6) {
				t.Errorf("%s(%v) = %v, want the counter-clockwise limit %v", name, c.arg(x), got, want)
			}
		}
	}
	// The exact reciprocal has a +0 zero part for either sign of u, where a Go complex division has -0 for
	// a negative real u.
	for _, u := range []complex128{-0.5, 0.5, -4, 4} {
		if r := cmplxReciprocalExact(u); imag(r) != 0 || math.Signbit(imag(r)) || real(r) != 1/real(u) {
			t.Errorf("cmplxReciprocalExact(%v) = %v", u, r)
		}
	}
	for _, u := range []complex128{0.5i, -0.5i, 4i} {
		if r := cmplxReciprocalExact(u); real(r) != 0 || math.Signbit(real(r)) || imag(r) != -1/imag(u) {
			t.Errorf("cmplxReciprocalExact(%v) = %v", u, r)
		}
	}
}
