package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"
	"time"
)

// Reference values for F1(al; be, bp; al+1; X, Y), computed independently of cmplxAppellF1Gamma1
// with composite Gauss-Legendre on the Euler integral NIST Handbook 16.15.1 (and, for al < 0, on
// the regularized continuation 1 + al Int_0^1 u^(al-1) (g(u)-1) du); two resolutions agree to
// about 1e-15 (Ferratica-swnq).
var appellF1Reference = []struct {
	name       string
	al, be, bp float64
	x, y       complex128
	want       complex128
}{
	{"R1", 1.0 / 3, -1.0 / 3, 2, complex(0.3, 0.2), complex(-0.4, 0.1), complex(8.321662586925219e-01, 1.416825134710384e-02)},
	{"R2", 1.0 / 3, -4.0 / 3, 2, complex(2.5, 0.7), complex(-3.0, -1.2), complex(3.994165743701317e-01, -3.319383286543763e-02)},
	{"R3", 2.0 / 3, 0.5, -2.5, complex(-5, 0.3), complex(0.9, -0.8), complex(2.460609031639901e-01, 1.298115128185309e-01)},
	{"R4", 0.25, -0.5, 1, complex(1.5, -0.25), complex(4, 0.5), complex(7.097322665713027e-01, 3.708014529900096e-01)},
	{"R5", -2.0 / 3, -1.0 / 3, 2, complex(1.2, 0.6), complex(-2, 0.3), complex(6.930500908663802e+00, -3.338263542999022e-01)},
	{"R6", -1.0 / 3, 0.5, 1.5, complex(-0.3, 0.2), complex(0.25, -0.1), complex(8.704839981268641e-01, 4.438292148444617e-02)},
	{"R7", 1.0 / 3, 0.5, 5.0 / 6, complex(2.5, 0.7), complex(-3.0, -1.2), complex(7.851828499811746e-01, 1.296820147805228e-01)},
}

func TestAppellF1Gamma1_IndependentReferenceValues(t *testing.T) {
	for _, tc := range appellF1Reference {
		got, ok := cmplxAppellF1Gamma1(tc.al, tc.be, tc.bp, tc.x, tc.y)
		if !ok {
			t.Fatalf("%s: evaluator declined", tc.name)
		}
		rel := cmplx.Abs(got-tc.want) / cmplx.Abs(tc.want)
		if rel > 1e-11 {
			t.Errorf("%s: got %v want %v (rel err %.3g)", tc.name, got, tc.want, rel)
		}
	}
}

// The Kronrod nodes and weights are typed constants; polynomial exactness pins them: K15 is exact
// through degree 22 and G7 through degree 13.
func TestAppellQuadGK_RuleConstantsPolynomialExactness(t *testing.T) {
	for k := 0; k <= 22; k++ {
		kk := k
		f := func(v float64) complex128 { return complex(math.Pow(v, float64(kk)), 0) }
		got, _, _ := appellQK15(f, -1, 1)
		want := 0.0
		if kk%2 == 0 {
			want = 2 / float64(kk+1)
		}
		if math.Abs(real(got)-want) > 1e-15 {
			t.Errorf("K15 on x^%d: got %.17g want %.17g", kk, real(got), want)
		}
	}
	// The embedded Gauss rule is read through the error estimate: for a degree <= 13 polynomial
	// K15 == G7, so the raw difference (before QUADPACK's sharpening, which is 0 then) vanishes.
	for k := 0; k <= 13; k++ {
		kk := k
		f := func(v float64) complex128 { return complex(math.Pow(v, float64(kk)), 0) }
		_, e, _ := appellQK15(f, -1, 1)
		if e > 1e-14 {
			t.Errorf("G7 not exact on x^%d: error estimate %.3g", kk, e)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Reductions against the independent cmplxHyp2F1 (DLMF 15.2, 15.10.1 Taylor stepping).
// ---------------------------------------------------------------------------------------------

func relDiff(a, b complex128) float64 {
	d := cmplx.Abs(b)
	if d < 1e-300 {
		d = 1
	}
	return cmplx.Abs(a-b) / d
}

func TestAppellF1Gamma1_ReducesToGauss2F1WhenBetaPrimeIsZero(t *testing.T) {
	// F1(al; be, 0; al+1; X, Y) = 2F1(al, be; al+1; X): the Y series is 1.
	pts := []struct{ x, y complex128 }{
		{complex(0.3, 0.2), complex(-0.4, 0.1)},
		{complex(2.5, 0.7), complex(-3, -1.2)},
		{complex(-5, 0.3), complex(0.9, -0.8)},
		{complex(1.4, -0.6), complex(7, 2)},
	}
	for _, al := range []float64{1.0 / 3, 2.0 / 3, -1.0 / 3, 0.25} {
		for _, be := range []float64{-4.0 / 3, 0.5, 2} {
			for _, p := range pts {
				got, ok := cmplxAppellF1Gamma1(al, be, 0, p.x, p.y)
				if !ok {
					t.Fatalf("al=%v be=%v X=%v: F1 declined", al, be, p.x)
				}
				want, _, ok := cmplxHyp2F1(al, be, al+1, p.x)
				if !ok {
					t.Fatalf("al=%v be=%v X=%v: 2F1 declined", al, be, p.x)
				}
				if r := relDiff(got, want); r > 1e-11 {
					t.Errorf("al=%v be=%v X=%v: F1=%v 2F1=%v rel %.3g", al, be, p.x, got, want, r)
				}
			}
		}
	}
}

func TestAppellF1Gamma1_ReducesToGauss2F1WhenXEqualsY(t *testing.T) {
	// F1(al; be, bp; al+1; X, X) = 2F1(al, be+bp; al+1; X): the two binomial series multiply.
	for _, al := range []float64{1.0 / 3, 0.5, -2.0 / 3} {
		for _, X := range []complex128{complex(0.3, 0.2), complex(2.5, 0.7), complex(-4, -0.4), complex(1.5, -1.1)} {
			for _, bb := range [][2]float64{{-1.0 / 3, 2}, {0.5, 5.0 / 6}, {-0.7, -1.9}} {
				got, ok := cmplxAppellF1Gamma1(al, bb[0], bb[1], X, X)
				if !ok {
					t.Fatalf("al=%v betas=%v X=%v: F1 declined", al, bb, X)
				}
				want, _, ok := cmplxHyp2F1(al, bb[0]+bb[1], al+1, X)
				if !ok {
					t.Fatalf("al=%v betas=%v X=%v: 2F1 declined", al, bb, X)
				}
				if r := relDiff(got, want); r > 1e-11 {
					t.Errorf("al=%v betas=%v X=%v: F1=%v 2F1=%v rel %.3g", al, bb, X, got, want, r)
				}
			}
		}
	}
}

func TestAppellF1Gamma1_NIST16_16_1(t *testing.T) {
	// F1(al; be, bp; be+bp; x, y) = (1-y)^(-al) 2F1(al, be; be+bp; (x-y)/(1-y)) (NIST Handbook
	// 16.16.1, p.414). With al=1/3, be=1/2, bp=5/6 the third parameter be+bp = 4/3 = al+1, so the
	// gamma = al+1 evaluator applies. The identity holds on principal branches exactly while
	// |arg(1-x) - arg(1-y)| < pi (otherwise (x-y)/(1-y) crosses the 2F1 cut inside the domain), so the
	// precondition is asserted, and two of the three points have |x|,|y| > 1.
	al, be, bp := 1.0/3, 0.5, 5.0/6
	pts := []struct{ x, y complex128 }{
		{complex(0.3, 0.2), complex(-0.4, 0.1)},
		{complex(2.5, 0.7), complex(-3, -1.2)},
		{complex(-5, 0.3), complex(4, 0.5)},
	}
	for _, p := range pts {
		if d := math.Abs(cmplx.Phase(1-p.x) - cmplx.Phase(1-p.y)); d >= math.Pi-1e-3 {
			t.Fatalf("test point (%v,%v) violates the branch precondition (phase gap %.4f)", p.x, p.y, d)
		}
		got, ok := cmplxAppellF1Gamma1(al, be, bp, p.x, p.y)
		if !ok {
			t.Fatalf("(%v,%v): F1 declined", p.x, p.y)
		}
		z := (p.x - p.y) / (1 - p.y)
		g, _, ok := cmplxHyp2F1(al, be, be+bp, z)
		if !ok {
			t.Fatalf("(%v,%v): 2F1 declined at z=%v", p.x, p.y, z)
		}
		want := cmplx.Pow(1-p.y, complex(-al, 0)) * g
		if r := relDiff(got, want); r > 1e-11 {
			t.Errorf("(%v,%v): F1=%v via 16.16.1 %v rel %.3g", p.x, p.y, got, want, r)
		}
	}
}

func TestAppellF1Gamma1_GuardrailsAndPartialDerivatives(t *testing.T) {
	// gamma = al+1 a nonpositive integer: declined. al = 0 is the constant 1.
	for _, al := range []float64{-1, -2, -3} {
		if _, ok := cmplxAppellF1Gamma1(al, 0.5, 0.5, 0.1, 0.2); ok {
			t.Errorf("al=%v should decline (gamma nonpositive integer)", al)
		}
	}
	if v, ok := cmplxAppellF1Gamma1(0, 0.5, 0.5, 0.1, 0.2); !ok || v != 1 {
		t.Errorf("al=0 should be the constant 1, got %v ok=%v", v, ok)
	}
	// An argument on the cut [1,inf), or within 1e-6 of the branch point 1, is declined.
	for _, xy := range [][2]complex128{{1, 0}, {2, 0.3}, {0.2, complex(5, 0)}, {0.2, complex(1, 1e-8)}, {complex(1+1e-8, 0), 0}} {
		if _, ok := cmplxAppellF1Gamma1(1.0/3, 0.5, 0.5, xy[0], xy[1]); ok {
			t.Errorf("(%v,%v) is on the cut or at the branch point and should decline", xy[0], xy[1])
		}
	}
	// dF/dX and dF/dY from the shifted-parameter formulas agree with central differences.
	const h = 1e-6
	al, be, bp := 1.0/3, -1.0/3, 2.0
	X, Y := complex(0.7, 0.4), complex(-1.3, 0.6)
	f, fx, fy, ok := cmplxAppellF1Grad(al, be, bp, X, Y)
	if !ok || f == 0 {
		t.Fatal("cmplxAppellF1Grad declined or returned zero")
	}
	fp, _ := cmplxAppellF1Gamma1(al, be, bp, X+h, Y)
	fm, _ := cmplxAppellF1Gamma1(al, be, bp, X-h, Y)
	if r := relDiff((fp-fm)/complex(2*h, 0), fx); r > 1e-7 {
		t.Errorf("dF/dX mismatch: %.3g", r)
	}
	gp, _ := cmplxAppellF1Gamma1(al, be, bp, X, Y+h)
	gm, _ := cmplxAppellF1Gamma1(al, be, bp, X, Y-h)
	if r := relDiff((gp-gm)/complex(2*h, 0), fy); r > 1e-7 {
		t.Errorf("dF/dY mismatch: %.3g", r)
	}
}

// ---------------------------------------------------------------------------------------------
// cdEval / string-derivative support for AppellF1.
// ---------------------------------------------------------------------------------------------

func TestCdEval_AppellF1DerivativeMatchesCentralDifferenceOfValue(t *testing.T) {
	exprs := []string{
		"AppellF1(1/3, -1/3, 2, 4/3, -0.3*x^2, -0.5*x)",
		"AppellF1(2/3, 1/2, -5/2, 5/3, 0.4*x, -0.2*x^3)",
		"AppellF1(-1/3, 1/2, 3/2, 2/3, 2*x^2, 0.7*x)",
		"x*AppellF1(1/2, -1/3, 2, 3/2, -x^2, -x^2/2)",
	}
	pts := []complex128{complex(0.4, 0.3), complex(-0.5, 0.35), complex(0.3, -0.4), complex(-0.35, -0.25)}
	const h = 1e-5
	for _, s := range exprs {
		e := mustParseExpr(t, s)
		for _, x := range pts {
			got, err := cdEval(e, "x", map[string]complex128{"x": x})
			if err != nil {
				t.Fatalf("%s at %v: %v", s, x, err)
			}
			fp, err1 := cdEval(e, "x", map[string]complex128{"x": x + h})
			fm, err2 := cdEval(e, "x", map[string]complex128{"x": x - h})
			if err1 != nil || err2 != nil {
				t.Fatalf("%s at %v: neighbours undefined: %v %v", s, x, err1, err2)
			}
			num := (fp.v - fm.v) / complex(2*h, 0)
			if r := relDiff(got.d, num); r > 1e-7 {
				t.Errorf("%s at x=%v: AD derivative %v vs central difference %v (rel %.3g)", s, x, got.d, num, r)
			}
		}
	}
}

func TestCdEval_AppellF1RejectsWhatItCannotEvaluate(t *testing.T) {
	env := map[string]complex128{"x": complex(0.4, 0.2)}
	for _, tc := range []struct{ expr, why string }{
		{"AppellF1(1/3, -1/3, 2, 5/3, -x, -x)", "gamma != alpha+1"},
		{"AppellF1(x, -1/3, 2, x+1, -x, -x)", "parameter depends on x"},
		{"AppellF1(1/3, -1/3, 2, 4/3, 2, -x)", "argument on the cut"},
		{"AppellF1(-1, -1/3, 2, 0, -x, -x)", "gamma is a nonpositive integer"},
	} {
		if _, err := cdEval(mustParseExpr(t, tc.expr), "x", env); err == nil {
			t.Errorf("%s (%s): expected cdUndefined", tc.expr, tc.why)
		}
	}
}

func TestAppellF1StringDerivativeRule(t *testing.T) {
	// D[AppellF1(a,b1,b2,c,X,Y)] = (a*b1/c) AppellF1(a+1,b1+1,b2,c+1,X,Y) X' + (a*b2/c) AppellF1(a+1,b1,b2+1,c+1,X,Y) Y'.
	const f = "AppellF1(1/3, -1/3, 2, 4/3, -0.3*x^2, -0.5*x)"
	fe := mustParseExpr(t, f)
	d := computeDerivative(fe, "x")
	if d == "" {
		t.Fatal("computeDerivative returned no derivative for AppellF1")
	}
	de := mustParseExpr(t, d)
	for _, x := range []complex128{complex(0.4, 0.3), complex(-0.5, 0.35), complex(0.3, -0.4)} {
		env := map[string]complex128{"x": x}
		want, err := cdEval(fe, "x", env)
		if err != nil {
			t.Fatal(err)
		}
		got, err := cdEval(de, "x", env)
		if err != nil {
			t.Fatalf("derivative string %q did not evaluate at %v: %v", d, x, err)
		}
		if r := relDiff(got.v, want.d); r > 1e-11 {
			t.Errorf("x=%v: symbolic derivative %v vs AD derivative %v (rel %.3g)", x, got.v, want.d, r)
		}
	}
	// A non-constant parameter has no derivative rule; constant arguments differentiate to 0.
	if got := computeDerivative(mustParseExpr(t, "AppellF1(x, 1, 1, x+1, 0.2, 0.3)"), "x"); got != "" {
		t.Errorf("non-constant parameter should give no rule, got %q", got)
	}
	if got := computeDerivative(mustParseExpr(t, "AppellF1(1/3, 1, 1, 4/3, 0.2, 0.3)"), "x"); got != "0" {
		t.Errorf("constant arguments should give 0, got %q", got)
	}
}

// ---------------------------------------------------------------------------------------------
// The branch-aware verification helper.
// ---------------------------------------------------------------------------------------------

func TestBinomialHypergeometric_VerifyHelperCertifiesRefutesAndSkips(t *testing.T) {
	// Correct: Lemma B prefactor for a = -1 (the principal-branch-correct form).
	good := "(-1+x^3)^(1/3)/(1-x^3)^(1/3)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, x^3)"
	if v := verifyHypergeometricAnswerByComplexAD("(-1+x^3)^(1/3)", good, "x"); v == nil || !v.Valid || v.IsSkipped() {
		t.Fatalf("correct answer not certified: %+v", v)
	}
	// Bead 5bsf: the OLD output has the plain a^p prefactor, wrong by exp(2*pi*i/3) on part of the
	// plane. The helper must SEE that (a refutation, not a skip).
	old := "cbrt(-1)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, x^3)"
	if v := verifyHypergeometricAnswerByComplexAD("(-1+x^3)^(1/3)", old, "x"); v == nil || v.Valid || v.IsSkipped() {
		t.Fatalf("old cbrt(-1) prefactor must be refuted, got %+v", v)
	}
	// A sign error is refuted at both parameter sets of a parametric answer.
	bad := "-(a+b*x^3)^(1/3)/(1+b*x^3/a)^(1/3)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, -b*x^3/a)"
	if v := verifyHypergeometricAnswerByComplexAD("(a+b*x^3)^(1/3)", bad, "x"); v == nil || v.Valid || v.IsSkipped() {
		t.Fatalf("sign error must be refuted, got %+v", v)
	}
	// Insufficient evidence is a SKIP, never a pass: an integrand undefined at every sample point
	// (log of a zero base) leaves nothing checked.
	if v := verifyHypergeometricAnswerByComplexAD("log(0*x)", "x", "x"); v == nil || !v.IsSkipped() {
		t.Fatalf("nothing checkable should be skipped, got %+v", v)
	}
	// Thirteen free parameters are decided (the tables hold twelve values, hypergeometricExtraParamValue the
	// rest); only a pair beyond hypergeometricMaxFreeParams is a skip.
	thirteen := "a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13"
	if v := verifyHypergeometricAnswerByComplexAD(thirteen, "x*("+thirteen+")", "x"); v == nil || !v.Certifies() {
		t.Fatalf("thirteen parameters should certify, got %+v", v)
	}
	if v := verifyHypergeometricAnswerByComplexAD(thirteen, "x^2*("+thirteen+")", "x"); v == nil || !v.Refuted() {
		t.Fatalf("thirteen parameters should refute a wrong answer, got %+v", v)
	}
	var many []string
	for i := 1; i <= hypergeometricMaxFreeParams+1; i++ {
		many = append(many, fmt.Sprintf("q%d", i))
	}
	sum := strings.Join(many, "+")
	if v := verifyHypergeometricAnswerByComplexAD(sum, "x*("+sum+")", "x"); v == nil || !v.IsSkipped() {
		t.Fatalf("%d parameters should be skipped, got %+v", hypergeometricMaxFreeParams+1, v)
	}
}

func TestBinomialHypergeometric_VerifyByDifferentiationRoutesAppellF1(t *testing.T) {
	const integrand = "(-2+x^3)^(1/3)/(3-x^3)^2"
	in := mustParseExpr(t, integrand)
	answer, ok := buildAppellF1BinomialProductAntiderivative(in, "x")
	if !ok {
		t.Fatal("builder declined")
	}
	if v := VerifyByDifferentiation(integrand, answer, "x"); v == nil || !v.Valid || v.IsSkipped() {
		t.Fatalf("VerifyByDifferentiation should certify %q: %+v", answer, v)
	}
	// Flip the sign of the prefactor: refuted.
	if v := VerifyByDifferentiation(integrand, "-("+answer+")", "x"); v == nil || v.Valid {
		t.Fatalf("VerifyByDifferentiation must refute the negated answer: %+v", v)
	}
	// The plain a^p prefactor (Lemma B not applied) is wrong for a < 0 and must be refuted.
	plain := "(-2)^(1/3)*x/9*AppellF1(1/3, -1/3, 2, 4/3, x^3/2, x^3/3)"
	if v := VerifyByDifferentiation(integrand, plain, "x"); v == nil || v.Valid {
		t.Fatalf("plain (-2)^(1/3) prefactor must be refuted: %+v", v)
	}
	if !containsNamedSpecialFunction(answer) {
		t.Error("containsNamedSpecialFunction must recognize AppellF1(")
	}
}

// ---------------------------------------------------------------------------------------------
// Matcher and builder declines.
// ---------------------------------------------------------------------------------------------

func TestBinomialHypergeometric_MatcherSpellingsAndMerging(t *testing.T) {
	type want struct {
		m, n  string
		exps  []string // exponent of each base, in matcher order (non-integer first)
		cRat  string
		cSyms int
	}
	cases := map[string]want{
		"(a+b*x^3)^(1/3)/(c+d*x^3)^2":                     {"0", "3", []string{"1/3", "-2"}, "1", 0},
		"(c+d*x^3)^(-2)*cbrt(a+b*x^3)":                    {"0", "3", []string{"1/3", "-2"}, "1", 0},
		"1/((c+d*x^3)^2*(a+b*x^3)^(-1/3))":                {"0", "3", []string{"1/3", "-2"}, "1", 0},
		"-x^2*(1+x^3)^(1/3)/(2+x^3)":                      {"2", "3", []string{"1/3", "-1"}, "-1", 0},
		"3*sqrt(a+b*x^4)/x":                               {"-1", "4", []string{"1/2"}, "3", 0},
		"k*x^(1/2)*(a+b*x^2)^(1/3)":                       {"1/2", "2", []string{"1/3"}, "1", 1},
		"(a+b*x^3)^(1/3)*(b*x^3+a)^(1/3)":                 {"0", "3", []string{"2/3"}, "1", 0},
		"((a+b*x^3)^(1/3))^2/(c+d*x^3)":                   {"0", "3", []string{"2/3", "-1"}, "1", 0},
		"(a+b*x^3)^(1/3)/(a+b*x^3)^(1/3)*(a+c*x^3)^(1/2)": {"0", "3", []string{"1/2"}, "1", 0},
		"(a-b*x^3)^(1/3)":                                 {"0", "3", []string{"1/3"}, "1", 0},
	}
	for s, w := range cases {
		in, ok := matchBinomialProductIntegrand(mustParseExpr(t, s), "x")
		if !ok {
			t.Errorf("%s: matcher declined", s)
			continue
		}
		if in.m.RatString() != w.m || len(in.bases) != len(w.exps) || in.cRat.RatString() != w.cRat || len(in.cAST) != w.cSyms {
			t.Errorf("%s: got m=%s bases=%d c=%s cAST=%d, want %+v", s, in.m.RatString(), len(in.bases), in.cRat.RatString(), len(in.cAST), w)
			continue
		}
		if in.n != mustAtoi64(t, w.n) {
			t.Errorf("%s: n=%d want %s", s, in.n, w.n)
		}
		for i, e := range w.exps {
			if in.bases[i].p.RatString() != e {
				t.Errorf("%s: base %d exponent %s want %s", s, i, in.bases[i].p.RatString(), e)
			}
		}
	}
}

func mustAtoi64(t *testing.T, s string) int64 {
	t.Helper()
	var v int64
	for _, ch := range s {
		v = v*10 + int64(ch-'0')
	}
	return v
}

func TestBinomialHypergeometric_MatcherDeclines(t *testing.T) {
	for _, s := range []string{
		"(a+b*x^3)^2/(c+d*x^3)",                     // no non-integer exponent: rational
		"(1+x^3)^(1/3)*(2+x^3)^(1/2)*(3+x^3)^(1/2)", // three bases
		"(1+x^3)^(1/3)*(2+x^2)^(1/2)",               // different n
		"(a+b*x)^(1/3)*(c+d*x^2)^(1/2)",             // different n
		"sin(x)*(a+b*x^3)^(1/3)",                    // foreign factor
		"(x^3)^(1/3)/(1+x^3)",                       // A = 0: only one exponent group
		"(x^3+x^6)^(1/3)/(1+x^3)",                   // groups {3,6}, no constant term
		"(1+x+x^2)^(1/3)",                           // three exponent groups
		"(1+x^(1/2))^(1/3)",                         // fractional x-exponent inside a base
		"((1+x^3)^(1/3))^(1/2)*(2+x^3)^(1/2)",       // nested power with non-integer outer exponent
		"(a+b*x^3)^x",                               // exponent depends on x: not a binomial power
		"((a+b*x^3)^c)^(1/2)",                       // nested power under a symbolic exponent
	} {
		if _, ok := matchBinomialProductIntegrand(mustParseExpr(t, s), "x"); ok {
			t.Errorf("%s: matcher should decline", s)
		}
	}
	// A symbolic x-free exponent is admitted since Ferratica-cgs9b (Lemma A is formal in
	// p); see cgs9b_algebraic_coefficient_field_test.go for the family it serves.
	in, ok := matchBinomialProductIntegrand(mustParseExpr(t, "(a+b*x^3)^c"), "x")
	if !ok || len(in.bases) != 1 || in.bases[0].pSym == nil {
		t.Fatalf("(a+b*x^3)^c: expected a match with a symbolic exponent, got ok=%v in=%+v", ok, in)
	}
}

func TestBinomialHypergeometric_AppellF1BuilderDeclines(t *testing.T) {
	for _, tc := range []struct{ expr, why string }{
		{"x^(-4)*(1+x^3)^(1/3)/(2+x^3)", "s = -1 is a nonpositive integer"},
		{"x^(-1)*(1+x^3)^(1/3)/(2+x^3)", "s = 0"},
		{"(1+x^3)^(1/3)/(2+2*x^3)^2", "proportional bases"},
		{"(a+b*x^3)^(1/3)/(2*a+2*b*x^3)^2", "proportional symbolic bases"},
		{"(a+b*x^3)^(1/3)/(a+b*x^3)^2", "one base merged, not two"},
		{"(a-a+x^3)^(1/3)/(1+x^3)", "A is identically zero"},
		{"(x^3)^(1/3)/(1+x^3)", "A = 0"},
		{"(1+0*x^3)^(1/3)/(1+x^3)", "B is identically zero"},
		{"(1+x^3)^(1/3)", "one base belongs to the 2F1 route"},
	} {
		if got, ok := buildAppellF1BinomialProductAntiderivative(mustParseExpr(t, tc.expr), "x"); ok {
			t.Errorf("%s (%s): builder should decline, returned %q", tc.expr, tc.why, got)
		}
	}
}

func TestBinomialHypergeometric_Symbolic2F1BuilderDeclinesElementaryAndNumeric(t *testing.T) {
	for _, tc := range []struct{ expr, why string }{
		{"x^2*(a+b*x^3)^(1/3)", "s = 1 is an integer (elementary)"},
		{"(a+b*x^3)^2", "p is an integer"},
		{"(a+b*x^2)^(-1/2)", "s + p = 0 is an integer (arcsin/asinh)"},
		{"(1+x^3)^(1/3)", "fully rational coefficients belong to the numeric route"},
		{"x^(1/15)*(1-x)^(1/20)", "IncompleteBeta case belongs to the numeric route"},
		{"(a+b*x^3)^(1/3)/(c+d*x^3)^2", "two bases belong to the AppellF1 fallback"},
	} {
		if got, ok := buildSymbolicBinomialHypergeometric2F1(mustParseExpr(t, tc.expr), "x"); ok {
			t.Errorf("%s (%s): builder should decline, returned %q", tc.expr, tc.why, got)
		}
	}
}

// Every family member the builders accept must be certified; sweep parameter shapes, signs and n.
func TestBinomialHypergeometric_BuildersAcrossTheFamily(t *testing.T) {
	appell := []string{
		"(1+x^3)^(1/3)*(2+x^3)^(1/2)",
		"(-2+x^3)^(1/3)/(3-x^3)^2",
		"(2-3*x^3)^(4/3)/(3+x^3)^2",
		"(1+x^2)^(1/3)/(2+x^2)^2",
		"x^2*(1+x^5)^(1/3)*(3-2*x^5)^(-1/2)",
		"5*(1+x^4)^(-1/3)/(2-x^4)",
		"(a+b*x^3)^(1/3)*(c+d*x^3)^(1/2)",
		"(a-b*x^2)^(-1/3)/(c+d*x^2)^2",
		"k*sqrt(x)*(a+b*x)^(2/3)*(c+d*x)^(-3/2)",
		"(-a+b*x^3)^(1/3)/(c-d*x^3)",
	}
	for _, s := range appell {
		ans, ver, ok := appellF1BinomialProductCandidate(mustParseExpr(t, s), "x")
		if !ok {
			t.Errorf("%s: AppellF1 builder declined (ver=%+v)", s, ver)
			continue
		}
		if !strings.Contains(ans, "AppellF1(") || ver == nil || !ver.Valid || ver.IsSkipped() {
			t.Errorf("%s: answer %q not certified: %+v", s, ans, ver)
		}
	}
	gauss := []string{
		"(a+b*x^3)^(1/3)",
		"x*(a+b*x^4)^(1/3)",
		"(a-b*x^3)^(1/3)",
		"sqrt(-a+b*x^3)",
		"1/sqrt(a+b*x^4)",
		"3*k*x^(1/2)*(2*a+b*x^2)^(-2/3)",
		"(-a+b*x^5)^(3/2)/x^(1/5)",
	}
	for _, s := range gauss {
		ans, ver, ok := symbolicBinomial2F1Candidate(mustParseExpr(t, s), "x")
		if !ok {
			t.Errorf("%s: 2F1 builder declined (ver=%+v)", s, ver)
			continue
		}
		if !strings.Contains(ans, "Hypergeometric2F1(") || ver == nil || !ver.Valid || ver.IsSkipped() {
			t.Errorf("%s: answer %q not certified: %+v", s, ans, ver)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// End to end through IntegrateString / IntegrateExpr. Each parametric case runs the whole exact
// pipeline before the post-failure fallback (15-25 s each), so the parametric list is kept short.
// ---------------------------------------------------------------------------------------------

func requireCertified(t *testing.T, integrand, answer string) {
	t.Helper()
	ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x")
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Fatalf("answer for %q is not certified by branch-aware complex AD: %q -> %+v", integrand, answer, ver)
	}
}

func TestAppellF1_IntegrateString_UserIntegralsMatchRubi(t *testing.T) {
	cases := []struct{ integrand, rubi string }{
		{
			"(a+b*x^3)^(4/3)/(c+d*x^3)^2",
			"a*x*(a+b*x^3)^(1/3)*AppellF1(1/3,-4/3,2,4/3,-b*x^3/a,-d*x^3/c)/(c^2*(1+b*x^3/a)^(1/3))",
		},
		{
			"(a+b*x^3)^(1/3)/(c+d*x^3)^2",
			"x*(a+b*x^3)^(1/3)*AppellF1(1/3,-1/3,2,4/3,-b*x^3/a,-d*x^3/c)/(c^2*(1+b*x^3/a)^(1/3))",
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if !strings.Contains(got, "AppellF1(") {
				t.Fatalf("expected an AppellF1 antiderivative, got %q", got)
			}
			requireCertified(t, tc.integrand, got)
			if !RubiResultEquivalent(tc.integrand, "x", got, tc.rubi) {
				t.Errorf("RubiResultEquivalent rejected %q against %q", got, tc.rubi)
			}
			// The RUBI answer itself must satisfy the same certificate: the helper is not merely
			// agreeing with our own string.
			requireCertified(t, tc.integrand, tc.rubi)
		})
	}
}

func TestAppellF1_IntegrateString_RubiAppellVariations(t *testing.T) {
	for _, integrand := range []string{
		"(a+b*x^3)^(1/3)/(c+d*x^3)",
		"(a+b*x^3)^(4/3)/(c+d*x^3)",
		"1/((a+b*x^3)^(2/3)*(c+d*x^3))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if !strings.Contains(got, "AppellF1(") {
				t.Fatalf("expected an AppellF1 antiderivative, got %q", got)
			}
			requireCertified(t, integrand, got)
			if !RubiResultEquivalent(integrand, "x", got, got) {
				t.Errorf("RubiResultEquivalent rejected its own answer %q", got)
			}
		})
	}
}

func TestAppellF1_IntegrateString_NumericFamilyAcrossSignsAndDegrees(t *testing.T) {
	cases := []struct {
		integrand    string
		wantAppellF1 bool
	}{
		{"(-2+x^3)^(1/3)/(3-x^3)^2", true},
		{"(2-3*x^3)^(4/3)/(3+x^3)^2", true},
		{"(1+x^3)^(1/3)*(2+x^3)^(1/2)", true},
		{"(1+x^2)^(1/3)/(2+x^2)^2", true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if tc.wantAppellF1 && !strings.Contains(got, "AppellF1(") {
				t.Fatalf("expected an AppellF1 antiderivative, got %q", got)
			}
			requireCertified(t, tc.integrand, got)
		})
	}
}

// Elementary members of the family are found by the earlier routes; the F1 fallback must never
// preempt them (it runs only after every other route has failed).
func TestAppellF1_ElementarySiblingsAreNotPreempted(t *testing.T) {
	for _, integrand := range []string{
		"x*(1+x^3)^(1/3)/(2+x^3)",
		"1/((1+x^3)^(1/3)*(2+x^3))",
		"1/((a+b*x^3)^(1/3)*(c+d*x^3))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if strings.Contains(got, "AppellF1(") || strings.Contains(got, "Hypergeometric") {
				t.Fatalf("elementary integral %q was preempted by a special-function answer: %q", integrand, got)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("elementary integral %q reported non-elementary: %q", integrand, got)
			}
		})
	}
}

func TestBinomialHypergeometric_IntegrateString_SymbolicGauss2F1(t *testing.T) {
	for _, integrand := range []string{"(a+b*x^3)^(1/3)", "x*(a+b*x^4)^(1/3)"} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if !strings.Contains(got, "Hypergeometric2F1(") {
				t.Fatalf("expected a Hypergeometric2F1 antiderivative, got %q", got)
			}
			requireCertified(t, integrand, got)
		})
	}
}

// Ferratica-5bsf: a negative constant term made the plain a^p prefactor wrong by a cube
// root of unity on part of the plane. The pipeline's own output must now be certified.
func TestBinomialHypergeometric_NegativeBasePrefactor5bsf(t *testing.T) {
	for _, integrand := range []string{
		"(-1+x^3)^(1/3)",
		"x*(-2+x^3)^(2/3)",
		"(-2-3*x^3)^(1/2)",
		"(-3+2*x^4)^(1/4)",
		"(-1+x^3)^(-1/4)",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString error: %v", err)
			}
			if !strings.Contains(got, "Hypergeometric2F1(") {
				t.Fatalf("expected a Hypergeometric2F1 antiderivative, got %q", got)
			}
			requireCertified(t, integrand, got)
		})
	}
	// The positive-constant output is untouched (byte for byte).
	if got, err := IntegrateString("(2+x^3)^(1/3)", "x"); err != nil || got != "cbrt(2)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, -(((1/2)*x^3)))" {
		t.Errorf("positive-a output changed: %q (err %v)", got, err)
	}
}

func TestAppellF1_IntegrateExpr_OutcomeIsACertifiedSpecialFunctionNotAProof(t *testing.T) {
	const integrand = "(-2+x^3)^(1/3)/(3-x^3)^2"
	outcome, err := IntegrateExpr(integrand, "x", DefaultIntegrateOptions())
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr: %v %v", outcome, err)
	}
	if outcome.Status != IntegrationStatusSuccess || outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("status/semantics = %s/%s, want success/certified_special_function", outcome.Status, outcome.Semantics)
	}
	c := outcome.Certificate
	if c == nil || c.Engine != "service-postcore-special-function" || c.Method != "appell-f1-binomial-product" || !c.Verified {
		t.Fatalf("certificate = %+v", c)
	}
	if c.Verification == nil || !c.Verification.Valid || c.Verification.IsSkipped() {
		t.Fatalf("certificate verification = %+v", c.Verification)
	}
	if !strings.Contains(c.Reason, "NOT a proof that no elementary antiderivative exists") {
		t.Errorf("certificate reason must say this is not a non-elementarity proof: %q", c.Reason)
	}
}

// A cooperative time-limit abort is not a failure to search: the fallback must not rescue it.
func TestAppellF1_TimeLimitAbortIsNotRescued(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.TimeLimit = time.Nanosecond
	outcome, err := IntegrateExpr("(a+b*x^3)^(1/3)/(c+d*x^3)^2", "x", opts)
	if !errors.Is(err, errIntegrationTimeLimit) {
		t.Fatalf("expected errIntegrationTimeLimit, got outcome=%+v err=%v", outcome, err)
	}
	if outcome != nil && strings.Contains(outcome.Formatted, "AppellF1(") {
		t.Fatalf("a timed-out request was answered by the fallback: %q", outcome.Formatted)
	}
}

// Ferratica-5bsf, second family member: 1/sqrt(x^4-x) has a = -1, p = -1/2. The old
// hand-written string pinned by TestVerifyByDifferentiation_ChebyshevHypergeometricPositiveArgument
// (still accepted by VerifyByDifferentiation's theorem comparison, unchanged) is REFUTED by
// branch-aware complex AD at off-axis samples -- it is right only on part of the plane -- while the
// answer the pipeline now emits is certified, and VerifyByDifferentiation accepts it through the
// complex-AD hook. If the legacy acceptance is ever retired, this is the evidence for updating that pin.
func TestBinomialHypergeometric_QuarticNegativeBaseLegacyStringIsRefutedEmittedIsCertified(t *testing.T) {
	const integrand = "1/sqrt(x^4-x)"
	legacy := "(-1)^(-1/2)*x^(1/2)/(1/2)*Hypergeometric2F1(1/2, 1/6, 7/6, x^3)"
	if v := verifyHypergeometricAnswerByComplexAD(integrand, legacy, "x"); v == nil || v.Valid || v.IsSkipped() {
		t.Fatalf("legacy a^p prefactor string should be refuted off the real axis, got %+v", v)
	}
	got, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if !strings.Contains(got, "Hypergeometric2F1(") {
		t.Fatalf("expected Hypergeometric2F1, got %q", got)
	}
	requireCertified(t, integrand, got)
	if v := VerifyByDifferentiation(integrand, got, "x"); v == nil || !v.Valid || v.IsSkipped() {
		t.Fatalf("VerifyByDifferentiation should certify the emitted answer %q: %+v", got, v)
	}
}

// The AppellF1 fallback fires only when the pipeline produced no formula. An elementary answer
// whose algebraic verification was skipped comes back with Status "unsupported" (arcsin(x) for
// 1/(sqrt(1+x)*sqrt(1-x)), a RootSum for 1/((1-x^2)^(1/3)*(3+x^2))) and must be kept; the first
// wiring keyed on Status != Success and replaced both with AppellF1 (Ferratica-swnq).
func TestBinomialHypergeometric_FallbackOnlyWithoutAFormula(t *testing.T) {
	cases := []struct {
		outcome *IntegrationOutcome
		want    bool
	}{
		{nil, true},
		{&IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: ""}, true},
		{&IntegrationOutcome{Status: IntegrationStatusNonElementary, Formatted: "Non-elementary integral"}, true},
		{&IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: UndecidedIntegralText}, true},
		{&IntegrationOutcome{Status: IntegrationStatusUnsupported, Formatted: "arcsin(x)"}, false},
		{&IntegrationOutcome{Status: IntegrationStatusPartial, Formatted: "x + log(x)"}, false},
	}
	for i, tc := range cases {
		if got := outcomeHasNoAntiderivative(tc.outcome); got != tc.want {
			t.Errorf("case %d: outcomeHasNoAntiderivative = %v, want %v", i, got, tc.want)
		}
	}
	for _, expr := range []string{"1/(sqrt(1+x)*sqrt(1-x))", "1/((1-x^2)^(1/3)*(3+x^2))"} {
		got, err := IntegrateString(expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", expr, err)
		}
		if strings.Contains(got, "AppellF1(") {
			t.Errorf("IntegrateString(%q) = %q: the elementary answer was replaced by the AppellF1 fallback", expr, got)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Ferratica-swnq: negative al. The ray formula's weight t0^al amplifies cancellation
// catastrophically for al < 0 (al = -91/3 returned 6.5-0.39i for the exact 0.1727-0.1034i, with
// ok=true), so cmplxAppellF1Gamma1 applies the contiguous relation
//
//	F1(al; be, bp; al+1) = (1-X)^-be (1-Y)^-bp - be X/(al+1) F1(al+1; be+1, bp; al+2)
//	                       - bp Y/(al+1) F1(al+1; be, bp+1; al+2)
//
// (termwise from the series 16.13.1) until the shifted al is positive, and declines when the
// carried magnitude shows lost digits. The references below do not use any evaluator.
// ---------------------------------------------------------------------------------------------

// appellF1G1Terminating is F1(al; be, bp; al+1; X, Y) for be = -nb, bp = -nc (nonpositive integers):
// the series 16.13.1 terminates, F1 = sum_{m<=nb, k<=nc} al/(al+m+k) (be)_m/m! (bp)_k/k! X^m Y^k.
func appellF1G1Terminating(al float64, nb, nc int, X, Y complex128) complex128 {
	poch := func(s float64, n int) float64 { // (s)_n / n!
		v := 1.0
		for i := 0; i < n; i++ {
			v *= (s + float64(i)) / float64(i+1)
		}
		return v
	}
	var sum complex128
	for m := 0; m <= nb; m++ {
		for k := 0; k <= nc; k++ {
			c := al / (al + float64(m+k)) * poch(float64(-nb), m) * poch(float64(-nc), k)
			sum += complex(c, 0) * cmplx.Pow(X, complex(float64(m), 0)) * cmplx.Pow(Y, complex(float64(k), 0))
		}
	}
	return sum
}

func TestAppellF1Gamma1_NegativeAlphaTerminatingReferences(t *testing.T) {
	pts := []struct{ x, y complex128 }{
		{complex(0.8, 0.1), complex(-0.6, 0.2)},
		{complex(2.5, 0.7), complex(-3, -1.2)},
		{complex(-5, 0.3), complex(0.9, -0.8)},
	}
	for _, al := range []float64{-91.0 / 3, -61.0 / 3, -31.0 / 3, -10.0 / 3, -2.0 / 3, 1.0 / 3, 5.0 / 2} {
		for _, p := range pts {
			want := appellF1G1Terminating(al, 2, 1, p.x, p.y)
			got, ok := cmplxAppellF1Gamma1(al, -2, -1, p.x, p.y)
			if !ok {
				t.Errorf("al=%v (X,Y)=(%v,%v): evaluator declined (exact value %v)", al, p.x, p.y, want)
				continue
			}
			if r := relDiff(got, want); r > 1e-10 {
				t.Errorf("al=%v (X,Y)=(%v,%v): got %v want %v (rel err %.3g)", al, p.x, p.y, got, want, r)
			}
		}
	}
}

// The probe case of bead swnq: be = -1, bp = 0 gives 1 - (al/(al+1)) X exactly.
func TestAppellF1Gamma1_NegativeAlphaLinearProbe(t *testing.T) {
	X := complex(0.8, 0.1)
	for _, al := range []float64{-10.0 / 3, -31.0 / 3, -61.0 / 3, -91.0 / 3} {
		want := 1 - complex(al/(al+1), 0)*X
		got, ok := cmplxAppellF1Gamma1(al, -1, 0, X, 0)
		if !ok {
			t.Errorf("al=%v: evaluator declined (exact value %v)", al, want)
			continue
		}
		if r := relDiff(got, want); r > 1e-10 {
			t.Errorf("al=%v: got %v want %v (rel err %.3g)", al, got, want, r)
		}
	}
}

// A non-terminating check inside the bidisk (r ~ 0.81), against the direct series (a code path that
// shares nothing with the ray formula or the contiguous shift).
func TestAppellF1Gamma1_NegativeAlphaAgainstDirectSeriesInsideBidisk(t *testing.T) {
	X, Y := complex(-0.8, 0.1), complex(-0.6, 0.2)
	for _, al := range []float64{-31.0 / 3, -61.0 / 3} {
		want, seriesOK := appellF1G1Series(al, 0.5, 0.3, X, Y)
		if !seriesOK {
			t.Fatalf("al=%v: reference series did not converge within its degree cap", al)
		}
		got, ok := cmplxAppellF1Gamma1(al, 0.5, 0.3, X, Y)
		if !ok {
			t.Errorf("al=%v: evaluator declined (series value %v)", al, want)
			continue
		}
		if r := relDiff(got, want); r > 1e-9 {
			t.Errorf("al=%v: got %v want %v (rel err %.3g)", al, got, want, r)
		}
	}
}

// The guard's contract: whatever the evaluator returns with ok=true must be right. Sweep negative
// alpha and both signs of the exponents against the exact terminating value; a decline is allowed
// (it is a typed "cannot certify"), a wrong value is not.
func TestAppellF1Gamma1_NegativeAlphaNeverReturnsAWrongValue(t *testing.T) {
	pts := []struct{ x, y complex128 }{
		{complex(0.8, 0.1), complex(-0.6, 0.2)},
		{complex(-1.7, 0.4), complex(0.3, -0.9)},
		{complex(3, 1), complex(-2, 0.5)},
	}
	for _, al := range []float64{-40.0 / 3, -7.0 / 2, -1.0 / 5, -5.0 / 7} {
		for _, nn := range [][2]int{{1, 0}, {0, 2}, {3, 2}, {4, 1}} {
			for _, p := range pts {
				want := appellF1G1Terminating(al, nn[0], nn[1], p.x, p.y)
				got, ok := cmplxAppellF1Gamma1(al, -float64(nn[0]), -float64(nn[1]), p.x, p.y)
				if !ok {
					continue
				}
				if r := relDiff(got, want); r > 1e-9 {
					t.Errorf("al=%v n=%v (X,Y)=(%v,%v): ok=true but got %v want %v (rel err %.3g)", al, nn, p.x, p.y, got, want, r)
				}
			}
		}
	}
	// K = ceil(-al) beyond the cap is declined, not evaluated.
	if _, ok := cmplxAppellF1Gamma1(-64.5, -1, 0, complex(0.8, 0.1), 0); ok {
		t.Error("al=-64.5 (shift count 65 > 64) should decline")
	}
	// cmplxAppellF1Grad takes the same path for al < 0 and must agree with central differences.
	const h = 1e-6
	al, be, bp := -10.0/3, 0.5, 0.3
	X, Y := complex(0.7, 0.4), complex(-1.3, 0.6)
	f, fx, fy, ok := cmplxAppellF1Grad(al, be, bp, X, Y)
	if !ok || f == 0 {
		t.Fatal("cmplxAppellF1Grad declined or returned zero for al<0")
	}
	fp, _ := cmplxAppellF1Gamma1(al, be, bp, X+h, Y)
	fm, _ := cmplxAppellF1Gamma1(al, be, bp, X-h, Y)
	if r := relDiff((fp-fm)/complex(2*h, 0), fx); r > 1e-6 {
		t.Errorf("al<0 dF/dX mismatch: %.3g", r)
	}
	gp, _ := cmplxAppellF1Gamma1(al, be, bp, X, Y+h)
	gm, _ := cmplxAppellF1Gamma1(al, be, bp, X, Y-h)
	if r := relDiff((gp-gm)/complex(2*h, 0), fy); r > 1e-6 {
		t.Errorf("al<0 dF/dY mismatch: %.3g", r)
	}
}

// The guard is live: al = -31/3, be = -12, bp = -10 at X = -20+0.3i is a terminating series whose
// contiguous-shift recursion carries magnitude ~4.5e6 times the value (a genuine loss of ~7 digits;
// the unguarded value is off by ~1e-9). It must decline rather than return that number.
func TestAppellF1Gamma1_NegativeAlphaCancellationGuardDeclines(t *testing.T) {
	X, Y := complex(-20, 0.3), complex(0.9, -0.8)
	if v, ok := cmplxAppellF1Gamma1(-31.0/3, -12, -10, X, Y); ok || v != 0 {
		t.Errorf("expected a typed decline (0, false), got %v ok=%v (exact %v)", v, ok, appellF1G1Terminating(-31.0/3, 12, 10, X, Y))
	}
}
