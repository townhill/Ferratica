package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"os"
	"strings"
	"testing"

	"ferratica/ast"
)

// RUBI batch 23 rows that were undecided (RUBI_BATCH_23_26_INVESTIGATION.md, Ferratica-um4m5). Four
// unrelated mechanisms, one group of tests each:
//
//	M1  derivative-divides wrote (X^r)^k in its image instead of X^(r*k)          (4.3.0 rows 48-50)
//	M2  sympow-binomial refused the image request of a change of variables        (4.3.0 row 52)
//	M3  the Appell F1 ray formula lost every digit beside a singularity           (4.3.0 row 360)
//	M4  the 256-bit polylogarithm stopped at order 8                              (4.3.11 rows 46, 51, 56)

// ---- M1 ------------------------------------------------------------------------------------------------

// An integer power of a literal rational power is one power; nothing else is regrouped.
func TestDDIntegerPowerOfFoldsOnlyLiteralRationalPowers(t *testing.T) {
	text := func(e ast.Expr) string { return strings.TrimSpace(formatExpr(e)) }
	pow := func(base string, num, den int64) string {
		return text(ast.NewPower(mustParseOrNil(base), ast.NewNumberLiteral(big.NewRat(num, den))))
	}
	for _, r := range []struct {
		base string
		k    int64
		want string
	}{
		{"(b*u^p)^(1/2)", -1, pow("b*u^p", -1, 2)},
		{"(b*u^p)^(1/2)", -3, pow("b*u^p", -3, 2)},
		{"(b*u^p)^(3/2)", 2, pow("b*u^p", 3, 1)},
		{"(1+u)^(1/2)", 2, text(mustParseOrNil("1+u"))},
		{"(1+u)^(1/3)", 1, text(mustParseOrNil("(1+u)^(1/3)"))},
		// a symbolic inner exponent, a non-power base and sqrt(...) keep their grouping
		{"(b*u)^p", -1, pow("(b*u)^p", -1, 1)},
		{"1+u", -2, pow("1+u", -2, 1)},
		{"sqrt(1+u)", -1, pow("sqrt(1+u)", -1, 1)},
	} {
		if got := text(ddIntegerPowerOf(mustParseOrNil(r.base), r.k)); got != r.want {
			t.Errorf("(%s)^%d: got %s, want %s", r.base, r.k, got, r.want)
		}
	}
}

// (X^r)^k = X^(r*k) for an integer k on principal branches, at complex X, including X on the negative real
// axis and both signs of k; the converse regrouping (X^k)^r fails there, which is why it is not made.
func TestIntegerPowerOfRationalPowerIsExactOnPrincipalBranches(t *testing.T) {
	for _, X := range []complex128{-1.7, -0.3 + 0.9i, 2 - 3i, -4 - 0.01i, 0.2i} {
		for _, r := range []float64{0.5, 1.5, 1.0 / 3, -2.5} {
			for _, k := range []int{-3, -1, 2, 5} {
				lhs := cmplx.Pow(cmplx.Pow(X, complex(r, 0)), complex(float64(k), 0))
				rhs := cmplx.Pow(X, complex(r*float64(k), 0))
				if cmplx.Abs(lhs-rhs) > 1e-12*(1+cmplx.Abs(rhs)) {
					t.Errorf("X=%v r=%g k=%d: (X^r)^k = %v, X^(rk) = %v", X, r, k, lhs, rhs)
				}
			}
		}
	}
	X := complex(-1.7, 0)
	if conv := cmplx.Pow(cmplx.Pow(X, 2), 0.5); cmplx.Abs(conv-X) < 1 {
		t.Fatalf("(X^2)^(1/2) = %v unexpectedly equals X = %v", conv, X)
	}
}

func b23IsDecline(s string) bool {
	return strings.Contains(s, UndecidedIntegralText) || strings.Contains(s, "Non-elementary")
}

func b23CertifiedSpecialAnswer(t *testing.T, expr string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if !CertifiesSpecialFunctionAntiderivative(expr, got, "x") {
		t.Fatalf("%s: no certified special-function answer: %s", expr, got)
	}
	if CertifiesSpecialFunctionAntiderivative(expr, "(11/10)*("+got+")", "x") {
		t.Fatalf("%s: the certificate accepted an 11/10-scaled answer", expr)
	}
	return got
}

// The three rows and two variations of the family (cot, tanh).
func TestB23ReciprocalRadicalOfSymbolicTangentPower(t *testing.T) {
	params := []string{"b", "c", "d", "p"}
	for _, expr := range []string{
		"1/(b*tan(c+d*x)^p)^(1/2)",
		"1/(b*tan(c+d*x)^p)^(3/2)",
		"1/(b*tan(c+d*x)^p)^(5/2)",
		"1/(b*cot(c+d*x)^p)^(3/2)",
		"1/(b*tanh(c+d*x)^p)^(1/2)",
	} {
		t.Run(expr, func(t *testing.T) { b23CertifiedSpecialAnswer(t, expr, params) })
	}
}

// Two more of the family, about 30 s each (the exact core works on y^2 = b*tan^p before the fallback is reached).
func TestB23ReciprocalRadicalOfSymbolicTangentPowerSlow(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, expr := range []string{"1/(b*tan(c+d*x)^p)^(7/2)", "1/((b*tan(c+d*x)^p)^(1/2))^3"} {
		t.Run(expr, func(t *testing.T) { b23CertifiedSpecialAnswer(t, expr, []string{"b", "c", "d", "p"}) })
	}
}

// RUBI's own answer for row 48 is certified, and with the coefficient 2-p changed to 3-p it is not.
func TestB23TangentPowerReferenceAndTamper(t *testing.T) {
	const integrand = "1/(b*tan(c+d*x)^p)^(1/2)"
	ref := func(den string) string {
		return "2*Hypergeometric2F1(1, (2-p)/4, (6-p)/4, -tan(c+d*x)^2)*tan(c+d*x)/(d*(" + den + ")*(b*tan(c+d*x)^p)^(1/2))"
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("2-p"), "x"); !v.Certifies() {
		t.Fatalf("the reference answer is not certified: %s", v.Details)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("3-p"), "x"); v.Certifies() {
		t.Fatal("a tampered coefficient was certified")
	}
}

// q = -p/2 = -1 and -3 are the exceptional exponents of the 2F1 formula (zero denominator, pole of the lower
// parameter). They are elementary and must stay so.
func TestB23TangentPowerExceptionalExponentsStayElementary(t *testing.T) {
	for _, expr := range []string{"1/(b*tan(c+d*x)^2)^(1/2)", "1/(b*tan(c+d*x)^6)^(1/2)"} {
		got, err := IntegrateStringWithParams(expr, "x", []string{"b", "c", "d"})
		if err != nil || b23IsDecline(got) {
			t.Fatalf("%s: %q, %v", expr, got, err)
		}
		if containsNamedSpecialFunction(got) {
			t.Fatalf("%s: a special-function answer replaced the elementary one: %s", expr, got)
		}
	}
}

// ---- M2 ------------------------------------------------------------------------------------------------

// Row 52 and variations whose image (a*(b*u)^p)^n/(1 +- u^2) is a nested symbolic power.
func TestB23NestedSymbolicPowerOfTangent(t *testing.T) {
	for _, r := range []struct {
		expr   string
		params []string
	}{
		{"(a*(b*tan(c+d*x))^p)^n", []string{"a", "b", "c", "d", "n", "p"}},
		{"((b*tan(c+d*x))^p)^n", []string{"b", "c", "d", "n", "p"}},
		{"(a*(b*cot(c+d*x))^p)^n", []string{"a", "b", "c", "d", "n", "p"}},
		{"(a*(b*tanh(c+d*x))^p)^n", []string{"a", "b", "c", "d", "n", "p"}},
	} {
		t.Run(r.expr, func(t *testing.T) { b23CertifiedSpecialAnswer(t, r.expr, r.params) })
	}
}

// n*p = -1 and n*p = -3: the generic formula has a zero denominator, resp. a pole of the lower parameter. No
// answer carrying either may be printed; whatever is returned must be certified, elementary, or a decline.
func TestB23NestedPowerExceptionalProducts(t *testing.T) {
	for _, expr := range []string{"(a*(b*tan(c+d*x))^(-1/2))^2", "(a*(b*tan(c+d*x))^(-3/2))^2", "(a*(b*tan(c+d*x))^(1/2))^(-2)"} {
		got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d"})
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if b23IsDecline(got) {
			continue
		}
		if containsNamedSpecialFunction(got) && !CertifiesSpecialFunctionAntiderivative(expr, got, "x") {
			t.Fatalf("%s: uncertified special answer %s", expr, got)
		}
	}
}

// A leading minus is a factor of the product: the candidates for -f are minus the candidates for f in content.
// (The sign used to be dropped, and the certificate refuted every candidate.)
func TestSympowBinomialKeepsALeadingMinus(t *testing.T) {
	const kernel = "(a*(b*u)^p)^n/(d*(1+u^2))"
	params := []string{"a", "b", "d", "n", "p"}
	for _, expr := range []string{"-" + kernel, "(-1)*" + kernel, "(a*(b*u)^p)^n/(-d*(1+u^2))", "-(-" + kernel + ")"} {
		certified := false
		for _, cand := range sympowBinomialRun(mustParseOrNil(expr), "u", params) {
			if verifyHypergeometricAnswerByComplexAD(expr, cand, "u").Certifies() {
				certified = true
				break
			}
		}
		if !certified {
			t.Errorf("%s: no candidate is certified", expr)
		}
	}
}

// The exemption needs a substitution route on the stack; a bare frame count is not enough.
func TestChangeOfVariablesImageRequestNeedsTheSubstitutionFrame(t *testing.T) {
	for frames := 0; frames <= 3; frames++ {
		if changeOfVariablesImageRequest(frames) {
			t.Fatalf("frames=%d without a substitution route on the stack counted as an image request", frames)
		}
	}
}

// ---- M3 ------------------------------------------------------------------------------------------------

// The ray identity d/dt[t^al F1(al; be, bp; al+1; tX, tY)] = al t^(al-1) (1-tX)^(-be) (1-tY)^(-bp) at t = 1,
//
//	al*F1 + X*dF1/dX + Y*dF1/dY = al (1-X)^(-be) (1-Y)^(-bp),
//
// is a residual available at every point. ok=false when the evaluator declines.
func appellRayIdentityResidual(al, be, bp float64, X, Y complex128) (float64, bool) {
	f, fx, fy, ok := cmplxAppellF1Grad(al, be, bp, X, Y)
	if !ok {
		return 0, false
	}
	want := complex(al, 0) * cmplx.Pow(1-X, complex(-be, 0)) * cmplx.Pow(1-Y, complex(-bp, 0))
	return cmplx.Abs(complex(al, 0)*f+X*fx+Y*fy-want) / cmplx.Abs(want), true
}

// The bare identity behind row 360: F1(q+1; -q, 6; q+2; w/2, w) at the two images w = 1 + sin(theta) where the
// certificate reported 9.95 and 0.065, at their mirror images, and at a higher pole order (the cot^8 control).
func TestAppellF1RayBesideASingularityOfTheIntegrand(t *testing.T) {
	const q = 3.55
	for _, w := range []complex128{
		1.9823689 + 0.0309755i, 1.9205187 - 0.0359891i,
		1.9823689 - 0.0309755i, 1.9205187 + 0.0359891i,
		1.6 + 0.004i, 2.7 - 0.002i,
	} {
		for _, bp := range []float64{6, 8} {
			res, ok := appellRayIdentityResidual(q+1, -q, bp, w/2, w)
			if !ok {
				t.Errorf("w=%v bp=%g: declined, although one half disc avoids both cut rays", w, bp)
				continue
			}
			if res > 1e-9 {
				t.Errorf("w=%v bp=%g: ray identity off by %.3g", w, bp, res)
			}
		}
	}
}

// With a singularity close to the path on EACH side no single half disc is admissible; the path is cut between
// them, which helps only where the cut ray of the nearer singularity leaves the other part's half disc free (for
// X = 4+di, Y = 1.3-di it does not: the ray of 1/X runs just under the whole path, and the call is declined).
// Whatever is returned, the three terms of the ray identity are then accurate relative to their own size (where the two
// singularities pinch the path the function is genuinely huge and the identity cancels, so the residual is
// measured against the terms, not against the right-hand side).
func TestAppellF1RayWithSingularitiesOnBothSides(t *testing.T) {
	evaluated := 0
	defer func() {
		if evaluated == 0 {
			t.Error("every point was declined: the accuracy check never ran")
		}
	}()
	for _, d := range []float64{1e-1, 1e-2, 1e-3} {
		for _, pair := range [][2]complex128{
			{complex(4, d), complex(1.3, -d)}, {complex(1.3, d), complex(4, -d)}, // apart along the path
			{complex(2, d), complex(1.9, -d)}, // pinching
		} {
			X, Y := pair[0], pair[1]
			const al, be, bp = 1.3, 5.0, 6.0
			f, fx, fy, ok := cmplxAppellF1Grad(al, be, bp, X, Y)
			if !ok {
				continue // a typed decline is allowed; a wrong number is not
			}
			evaluated++
			want := complex(al, 0) * cmplx.Pow(1-X, complex(-be, 0)) * cmplx.Pow(1-Y, complex(-bp, 0))
			size := al*cmplx.Abs(f) + cmplx.Abs(X*fx) + cmplx.Abs(Y*fy) + cmplx.Abs(want)
			if res := cmplx.Abs(complex(al, 0)*f+X*fx+Y*fy-want) / size; res > 1e-8 {
				t.Errorf("X=%v Y=%v: ray identity off by %.3g of its terms", X, Y, res)
			}
		}
	}
}

// The guard: a value smaller than 1e-6 of the integral of |f| is a decline, as is a non-finite one.
func TestAppellRayWellConditioned(t *testing.T) {
	for _, r := range []struct {
		val  complex128
		work float64
		want bool
	}{
		{1, 1e5, true}, {1, 1e6, true}, {1, 2e6, false}, {0, 1, false}, {0, 0, true},
		{cmplx.NaN(), 1, false}, {1, math.Inf(1), false}, {complex(1e-3, 1e-3), 1e2, true},
	} {
		if got := appellRayWellConditioned(r.val, r.work); got != r.want {
			t.Errorf("val=%v work=%g: %v, want %v", r.val, r.work, got, r.want)
		}
	}
}

func TestAppellArcAdmissible(t *testing.T) {
	c, rho := 0.6, 0.4 // diameter [0.2, 1]
	for _, r := range []struct {
		sigma float64
		z     complex128
		want  bool
	}{
		{1, 2 + 0.1i, true},      // 1/z is below the axis: the upper half disc is free
		{-1, 2 + 0.1i, false},    // and the lower one holds the singularity
		{1, 2 - 0.1i, false},     //
		{-1, 2 - 0.1i, true},     //
		{1, 0.5, true},           // real z < 1: the ray [2, inf) is beyond the diameter
		{-1, -3, true},           // negative z: the ray is on the negative axis
		{1, 1.5, false},          // on the cut (callers decline before): refused
		{1, 0, true},             // no singularity
		{-1, 1.2 + 0.05i, false}, // 1/z = 0.83-0.035i, inside the lower half disc
		{-1, 0.1 + 0.2i, true},   // 1/z = 2-4i: its ray points away from the disc
	} {
		if got := appellArcAdmissible(r.sigma, c, rho, r.z); got != r.want {
			t.Errorf("sigma=%g z=%v: admissible=%v, want %v", r.sigma, r.z, got, r.want)
		}
	}
}

// The deformed contour gives the same integral as the straight one where both are well conditioned (Cauchy).
func TestAppellRayIntegralContourIndependent(t *testing.T) {
	al, be, bp := 1.7, 0.4, 2.0
	X, Y := 1.1+0.4i, 1.5+0.3i
	f := func(v complex128) complex128 {
		return cmplx.Pow(v, complex(al-1, 0)) * cmplx.Pow(1-v*X, complex(-be, 0)) * cmplx.Pow(1-v*Y, complex(-bp, 0))
	}
	t0 := 0.25 / cmplx.Abs(Y)
	straight, ok := appellQuadGK(func(v float64) complex128 { return f(complex(v, 0)) }, t0, 1, 1e-14, 4000)
	if !ok {
		t.Fatal("straight quadrature failed")
	}
	c, rho := 0.5*(1+t0), 0.5*(1-t0)
	if !appellArcAdmissible(1, c, rho, X, Y) {
		t.Fatal("upper half disc should be admissible")
	}
	arc, ok := appellQuadGK(func(th float64) complex128 {
		e := cmplx.Exp(complex(0, -th))
		return f(complex(c, 0)-complex(rho, 0)*e) * complex(0, rho) * e
	}, 0, math.Pi, 1e-14, 4000)
	if !ok || cmplx.Abs(arc-straight) > 1e-11*(1+cmplx.Abs(straight)) {
		t.Fatalf("arc %v vs straight %v", arc, straight)
	}
}

// The production path integral against a closed form, where the straight segment is ill conditioned and the
// semicircle must be taken: Int_a^b (1-vY)^(-6) dv = [(1-vY)^(-5)/(5Y)]_a^b, with 1/Y 0.0025 below (above) the path,
// so the upper (lower) arc is the admissible one. A wrong orientation or Jacobian of the arc fails here.
func TestAppellPathIntegralOnTheArcMatchesClosedForm(t *testing.T) {
	const a, b = 0.1, 1.0
	for _, Y := range []complex128{2 + 0.01i, 2 - 0.01i, 1.4 + 0.003i} {
		f := func(v complex128) complex128 { return cmplx.Pow(1-v*Y, -6) }
		prim := func(v float64) complex128 { return cmplx.Pow(1-complex(v, 0)*Y, -5) / (5 * Y) }
		want := prim(b) - prim(a)
		got, abs, ok := appellPathIntegral(f, a, b, 0, Y)
		if !ok {
			t.Fatalf("Y=%v: path integral failed", Y)
		}
		if cmplx.Abs(got-want) > 1e-11*cmplx.Abs(want) {
			t.Errorf("Y=%v: %v, closed form %v", Y, got, want)
		}
		if _, straightAbs, _ := appellQuadGKAbs(func(v float64) complex128 { return f(complex(v, 0)) }, a, b, 1e-14, 4000); abs >= straightAbs {
			t.Errorf("Y=%v: the arc was not taken (Int|f| %g, straight %g)", Y, abs, straightAbs)
		}
	}
}

// Row 360 and its neighbours: cot^4 passed before, cot^6 is the row, cot^8 the higher pole order.
func TestB23CotangentPowerTimesSymbolicSecantPower(t *testing.T) {
	for _, expr := range []string{
		"cot(e+f*x)^4*(b*sec(e+f*x))^m",
		"cot(e+f*x)^6*(b*sec(e+f*x))^m",
		"cot(e+f*x)^8*(b*sec(e+f*x))^m",
		"tan(e+f*x)^6*(b*csc(e+f*x))^m",
	} {
		t.Run(expr, func(t *testing.T) { b23CertifiedSpecialAnswer(t, expr, []string{"b", "e", "f", "m"}) })
	}
}

// RUBI's Gauss form of row 360 is certified; with -5/2 changed to -3/2 in the first parameter it is not.
func TestB23CotangentSecantReferenceAndTamper(t *testing.T) {
	const integrand = "cot(e+f*x)^6*(b*sec(e+f*x))^m"
	ref := func(a string) string {
		return "-1/5*(cos(e+f*x)^2)^((m-5)/2)*cot(e+f*x)^5*Hypergeometric2F1(" + a + ", (m-5)/2, -3/2, sin(e+f*x)^2)*(b*sec(e+f*x))^m/f"
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("-5/2"), "x"); !v.Certifies() {
		t.Fatalf("the reference answer is not certified: %s", v.Details)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, ref("-3/2"), "x"); v.Certifies() {
		t.Fatal("a tampered parameter was certified")
	}
}

// ---- M4 ------------------------------------------------------------------------------------------------

// Orders above the old bound of 8: agreement with the float64 evaluator on both sides of the unit circle, the
// duplication formula Li_s(z) + Li_s(-z) = 2^(1-s) Li_s(z^2) (termwise from the series 25.12.10, then by
// continuation off the cuts), which outside the unit circle compares three separate uses of the inversion
// formula, and a typed "unavailable" above the cost guard.
func TestBigPolylogHighOrders(t *testing.T) {
	env, _ := newRsBigEnv(nil)
	pts := []complex128{0.3 + 0.1i, -0.4 + 0.2i, 0.7 - 0.5i, 3 + 1i, -2.5 - 0.7i, 0.2 + 5i, -30 + 2i, 1.4 - 0.3i}
	for _, s := range []int{9, 10, 11, 12, 17, 40} {
		for _, z := range pts {
			zb, _ := rsBigFromComplex(z)
			got, ok := env.bigPolylog(s, zb)
			if !ok {
				t.Fatalf("s=%d z=%v unavailable", s, z)
			}
			if s <= 12 {
				want, err := cdEval(mustParseOrNil(fmt.Sprintf("polylog(%d, x)", s)), "x", map[string]complex128{"x": z})
				if err != nil {
					t.Fatal(err)
				}
				if g, _ := got.c128(); cmplx.Abs(g-want.v) > 1e-12*(1+cmplx.Abs(want.v)) {
					t.Errorf("s=%d z=%v big=%v float=%v", s, z, g, want.v)
				}
			}
			neg, ok1 := env.bigPolylog(s, rsBigNeg(zb))
			sq, ok2 := env.bigPolylog(s, rsBigMul(zb, zb))
			if !ok1 || !ok2 {
				continue // -z or z^2 in the annulus that is declined
			}
			scale := rsBFloat().SetMantExp(rsBFloat().SetInt64(1), 1-s)
			diff := rsBigSub(rsBigAdd(got, neg), rsBigScale(sq, scale))
			if d, _ := rsBigAbs(diff).Float64(); d > 1e-65 {
				t.Errorf("s=%d z=%v: duplication formula off by %g", s, z, d)
			}
		}
	}
	zb, _ := rsBigFromComplex(0.3 + 0.1i)
	if _, ok := env.bigPolylog(rsBigPolylogMaxOrder+1, zb); ok {
		t.Fatal("an order above the cost guard was evaluated")
	}
}

// tangentMoment is the closed form M_n = int x^n tan(c+d*x) dx with z = -exp(2*i*(c+d*x)),
//
//	M_n = i x^(n+1)/(n+1) + (1/d) sum_{k=0..n} (-1)^k n!/(n-k)! x^(n-k) Li_(k+1)(z)/(2 i d)^k,
//
// from int tan = i x - log(1-z)/d and d Li_k(z)/dx = 2 i d Li_(k-1)(z). scaleTop multiplies the Li_(n+1) term.
func tangentMoment(n int, scaleTop string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "i*x^%d/%d", n+1, n+1)
	fall := 1
	for k := 0; k <= n; k++ {
		if k > 0 {
			fall *= n - k + 1
		}
		sign := "+"
		if k%2 == 1 {
			sign = "-"
		}
		top := ""
		if k == n {
			top = scaleTop
		}
		fmt.Fprintf(&b, " %s %s%d*x^%d*polylog(%d, -exp(2*i*(c+d*x)))/(d*(2*i*d)^%d)", sign, top, fall, n-k, k+1, k)
	}
	return b.String()
}

// The closed form certifies for degrees 7 (order 8, as before), 8, 9 and 11. A changed top coefficient (945/2 ->
// 946/2 for degree 8, written as the factor 946/945) and an 11/10-scaled answer are not certified.
func TestTangentMomentClosedFormCertifiesAboveOrderEight(t *testing.T) {
	for _, n := range []int{7, 8, 9, 11} {
		integrand := fmt.Sprintf("x^%d*tan(c+d*x)", n)
		good := tangentMoment(n, "")
		if v := verifyHypergeometricAnswerByComplexAD(integrand, good, "x"); !v.Certifies() {
			t.Errorf("n=%d: closed form not certified: %s", n, v.Details)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, tangentMoment(n, "(946/945)*"), "x"); v.Certifies() {
			t.Errorf("n=%d: a changed Li_%d coefficient was certified", n, n+1)
		}
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+good+")", "x"); v.Certifies() {
			t.Errorf("n=%d: an 11/10-scaled answer was certified", n)
		}
	}
}

// The three rows, the decisive control without a cube root, and cot.
func TestB23PolynomialTangentMomentsOfDegreeEight(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	for _, expr := range []string{
		"x^8*tan(c+d*x)",
		"x^8*cot(c+d*x)",
		"x^2*(a+b*tan(c+d*x^(1/3)))",
		"x^2*(a+b*tan(c+d*x^(1/3)))^2",
		"x^2/(a+b*tan(c+d*x^(1/3)))",
	} {
		t.Run(expr, func(t *testing.T) {
			got := b23CertifiedSpecialAnswer(t, expr, params)
			if !strings.Contains(strings.ToLower(got), "polylog(9") {
				t.Fatalf("%s: expected an answer reaching Li_9, got %s", expr, got)
			}
		})
	}
}
