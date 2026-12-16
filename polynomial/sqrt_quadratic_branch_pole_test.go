package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"
)

// Ferratica-yhg4: a pole at ONE rational branch factor of a reducible radicand Q, in
// ∫ R(x, √Q) dx, and the placement of the certified decomposition ahead of the Euler chart.
//
// MATHEMATICS. Trager, Integration of Algebraic Functions, Appendix A.2.2 "Case 2: C/(W^k y)
// where W = P_j" (printed p.291, Trager/images/Appendix/page_288.png). For n=2, y²=Q squarefree
// with a rational root p, W = L = x − p, f = Q, g = Q'/2, h = Q/L, and D = L^j V (gcd(V,L)=1):
//
//	T = β √Q / L^j  has  T' = β (Q'/2 − j h)/(L^j y),
//
// and the choice β = N(p)/((1/2 − j) h(p) V(p)) makes (N − β V (Q'/2 − j h)) divisible by L, so
// (N/D)/y − T' = ((N − β V (Q'/2 − j h))/L) / (L^(j−1) V y). The pole is removed with NO new
// logarithmic term: an off-curve simple pole needs a log, a pole at a branch point never does.

// yhg4Samples are points with Im(x) = ±0.1 on BOTH sides of every real branch point and pole used
// below (±1, 1/2, −3/5, −2/3, 0, 2, −2, 3): off the real axis the principal branches are chosen
// continuously (Corless-Jeffrey 1996, p.28), so a mismatch is a wrong answer and not a sampling
// artifact. Real samples sit ON the cut of √Q and report a correct answer as sign-flipped.
var yhg4Samples = func() []complex128 {
	var xs []complex128
	for _, re := range []float64{-2.6, -1.7, -1.2, -0.9, -0.7, -0.6, -0.55, -0.3, -0.05, 0.15, 0.4, 0.45, 0.55, 0.8, 1.05, 1.4, 2.3, 3.3} {
		xs = append(xs, complex(re, 0.1), complex(re, -0.1))
	}
	return xs
}()

// yhg4RequireDifferentiatesTo fails unless D(answer) = integrand at every off-axis sample.
func yhg4RequireDifferentiatesTo(t *testing.T, answer, integrand string) {
	t.Helper()
	yhg4RequireDifferentiatesToAt(t, answer, integrand, yhg4Samples)
}

// yhg4RequireDifferentiatesToAt is yhg4RequireDifferentiatesTo at caller-chosen samples.
func yhg4RequireDifferentiatesToAt(t *testing.T, answer, integrand string, samples []complex128) {
	t.Helper()
	v, err := verifyByComplexADAt(answer, integrand, "x", nil, samples)
	if err != nil {
		t.Fatalf("complex AD error: %v\nanswer: %s", err, answer)
	}
	t.Logf("complex AD: worst=%.3e checked=%d/%d", v.worst, v.checked, len(samples))
	if v.checked < len(samples)-2 || v.worst > 1e-8 {
		t.Fatalf("D(answer) != integrand off the real axis: worst=%.3e checked=%d/%d excluded=%v\nanswer: %s\nintegrand: %s",
			v.worst, v.checked, len(samples), v.excluded, answer, integrand)
	}
	// Negative control: the same answer must NOT verify against 2*integrand, so the check above
	// measures the answer rather than passing vacuously.
	if w, werr := verifyByComplexADAt(answer, "2*("+integrand+")", "x", nil, samples); werr == nil && w.checked > 0 && w.worst < 1e-3 {
		t.Fatalf("negative control failed: answer also verifies against 2*integrand (worst=%.3e)", w.worst)
	}
}

// yhg4ScaledSamples are off-axis points on both sides of the branch points and pole at +-scale, in
// units of scale: scale*(re +- 0.1i) for re in {-1.4, -0.9, -0.5, 0.3, 0.9, 1.1, 1.4}.
func yhg4ScaledSamples(scale float64) []complex128 {
	var xs []complex128
	for _, re := range []float64{-1.4, -0.9, -0.5, 0.3, 0.9, 1.1, 1.4} {
		xs = append(xs, complex(re*scale, 0.1*scale), complex(re*scale, -0.1*scale))
	}
	return xs
}

// yhg4Decompose runs the direct quadratic-field decomposition, the way the existing direct tests do.
func yhg4Decompose(t *testing.T, integrand string) string {
	t.Helper()
	expr, err := parseStandaloneExpr(integrand)
	if err != nil {
		t.Fatal(err)
	}
	rf, ext, a, b, c, ok := sqrtQuadraticGeneralDataAnySign(expr, "x")
	if !ok {
		t.Fatalf("quadratic-field extraction declined %q", integrand)
	}
	got, ok := integrateSqrtQuadraticGeneralDecomposition(rf, ext, a, b, c, "x", expr)
	if !ok || strings.TrimSpace(got) == "" {
		t.Fatalf("direct quadratic-field decomposition declined %q", integrand)
	}
	return got
}

// The decomposition must answer every member, and each answer must differentiate back to the
// integrand on both sides of every branch point and pole.
func TestSqrtQuadraticBranchFactorPoleDecomposition(t *testing.T) {
	for _, tc := range []struct {
		name      string
		integrand string
		// wantNoLog: a pole at a branch point integrates algebraically, so when every pole of the
		// integrand is a branch point no pole-type log/atan may appear in the answer. (arcsin is
		// allowed: it is the base integral of 1/sqrt(Q) that a numerator of degree >= 1 over a
		// bounded Q legitimately produces, and has nothing to do with the pole.)
		wantNoLog bool
	}{
		{"simple pole at one branch point (j=1)", "1/((1-x)*sqrt(1-x^2))", true},
		{"merged RUBI (1+x)^(3/2)/sqrt(1-x)", "(1+x)*sqrt((1+x)*(1-x))/(1-x)", true},
		{"merged 186 s RUBI member", "(1-2*x)^2*sqrt((1-2*x)*(3+5*x))/((2+3*x)^2*(3+5*x))", false},
		{"double pole at one branch factor (j=2)", "x/((3+5*x)^2*sqrt((1-2*x)*(3+5*x)))", true},
		{"both branch factors, asymmetric powers", "1/((1-2*x)^2*(3+5*x)*sqrt((1-2*x)*(3+5*x)))", true},
		{"irreducible Q, unchanged path", "1/((x^2+1)*sqrt(x^2+1))", true},
		{"triple pole at one branch factor (j=3)", "(2+x)/((1-x)^3*sqrt(1-x^2))", true},

		// Variations over the family: other branch point, other powers, numerators of higher
		// degree, unbounded Q (a>0), a branch pole together with an off-curve pole, and a
		// radicand whose roots are not symmetric.
		{"other branch point", "1/((1+x)*sqrt(1-x^2))", true},
		{"higher numerator at a branch pole", "x^3/((1-x)^2*sqrt(1-x^2))", true},
		{"both branch poles", "(1+2*x)/((1-x)^2*(1+x)^3*sqrt(1-x^2))", true},
		{"unbounded Q, pole at a root", "1/((x-1)^2*sqrt(x^2-1))", true},
		{"unbounded Q, root at 0", "(x+3)/(x^2*sqrt(x^2-4*x))", true},
		{"asymmetric radicand, high power", "(x-2)/((3+5*x)^3*sqrt((1-2*x)*(3+5*x)))", true},
		{"branch pole beside an off-curve pole", "1/((3+5*x)^2*(2+3*x)*sqrt((1-2*x)*(3+5*x)))", false},
		{"branch pole beside a repeated off-curve pole", "1/((1-2*x)*(2+3*x)^2*sqrt((1-2*x)*(3+5*x)))", false},
		{"radicand with a rational root and a leading coefficient", "(1+x)/((2*x-3)^2*sqrt(3*(2*x-3)*(x+5)))", true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got := yhg4Decompose(t, tc.integrand)
			yhg4RequireDifferentiatesTo(t, got, tc.integrand)
			if tc.wantNoLog {
				for _, banned := range []string{"log(", "atan(", "arctan(", "atanh("} {
					if strings.Contains(got, banned) {
						t.Fatalf("a pole at a branch point must integrate algebraically, but the answer has %q:\n%s", banned, got)
					}
				}
			}
		})
	}
}

// yhg4ReductionIdentity checks sqrtQuadBranchFactorHermiteReduction EXACTLY as a differential
// identity, independently of how the terms are rendered:
//
//	D(Σ terms) = (N/D − N'/D')/y        on y² = Q.
//
// The right-hand side is rebuilt from the returned (N', D') and compared with the derivative of the
// returned terms by complex AD at off-axis points.
func yhg4ReductionIdentity(t *testing.T, N, D, Q uPoly, terms []string, N2, D2 uPoly) {
	t.Helper()
	answer := "0"
	if len(terms) > 0 {
		answer = strings.Join(terms, " + ")
	}
	qText := quadString(uAt(Q, 2), uAt(Q, 1), uAt(Q, 0), "x")
	want := fmt.Sprintf("((%s)/(%s) - (%s)/(%s))/sqrt(%s)",
		uToString(N, "x"), uToString(D, "x"), uToString(N2, "x"), uToString(D2, "x"), qText)
	v, err := verifyByComplexADAt(answer, want, "x", nil, yhg4Samples)
	if err != nil {
		t.Fatalf("complex AD error: %v\nterms: %s", err, answer)
	}
	if v.checked < len(yhg4Samples)-2 || v.worst > 1e-8 {
		t.Fatalf("D(terms) != (N/D - N'/D')/y: worst=%.3e checked=%d/%d excluded=%v\nterms: %s\nwant:  %s",
			v.worst, v.checked, len(yhg4Samples), v.excluded, answer, want)
	}
}

func yhg4Lin(p int64) uPoly { return uPoly{big.NewRat(-p, 1), big.NewRat(1, 1)} } // x - p

func yhg4Poly(coeffs ...int64) uPoly { // ascending
	out := make(uPoly, len(coeffs))
	for i, c := range coeffs {
		out[i] = big.NewRat(c, 1)
	}
	return uTrim(out)
}

// The worked check of the derivation, with the exact outputs: Q = 1-x^2, N/D = 1/(x-1).
func TestSqrtQuadBranchFactorHermiteReductionWorkedCheck(t *testing.T) {
	Q := yhg4Poly(1, 0, -1)
	N, D := uOne(), yhg4Lin(1)
	terms, N2, D2, ok := sqrtQuadBranchFactorHermiteReduction(N, D, Q, "x")
	if !ok {
		t.Fatal("declined the worked check")
	}
	if len(terms) != 1 || terms[0] != "(1)*sqrt(((-1)*x^2 + (0)*x + (1)))/(x - (1))" {
		t.Fatalf("terms = %q, want the single term (1)*sqrt(Q)/(x - (1))", terms)
	}
	if !uIsZero(N2) || uDeg(D2) != 0 {
		t.Fatalf("reduced differential = (%s)/(%s), want 0/const", uToString(N2, "x"), uToString(D2, "x"))
	}
	// d/dx[sqrt(1-x^2)/(x-1)] = 1/((x-1)*sqrt(1-x^2)).
	yhg4RequireDifferentiatesTo(t, terms[0], "1/((x-1)*sqrt(1-x^2))")
}

// Exact differential identity over a family: both branch factors, every pole order, numerators of
// every degree, leading coefficients and non-monic radicands, and a V that shares nothing with L.
func TestSqrtQuadBranchFactorHermiteReductionIdentity(t *testing.T) {
	mul := func(ps ...uPoly) uPoly {
		out := uOne()
		for _, p := range ps {
			out = uMul(out, p)
		}
		return out
	}
	pow := func(p uPoly, n int) uPoly { return uPowExact(p, n) }
	for _, tc := range []struct {
		name string
		Q    uPoly
		N, D uPoly
	}{
		{"1-x^2, L=x-1 j=1", yhg4Poly(1, 0, -1), yhg4Poly(1), yhg4Lin(1)},
		{"1-x^2, L=x+1 j=2", yhg4Poly(1, 0, -1), yhg4Poly(2, 1), pow(yhg4Lin(-1), 2)},
		{"1-x^2, both, j=3 and j=2", yhg4Poly(1, 0, -1), yhg4Poly(2, 1, 5, -3), mul(pow(yhg4Lin(1), 3), pow(yhg4Lin(-1), 2))},
		{"x^2-4, V off curve", yhg4Poly(-4, 0, 1), yhg4Poly(1, 0, 3), mul(pow(yhg4Lin(2), 2), yhg4Poly(1, 0, 1))},
		{"x^2-4x, root 0", yhg4Poly(0, -4, 1), yhg4Poly(3, 1), mul(pow(yhg4Poly(0, 1), 2), yhg4Lin(7))},
		{"-10x^2-x+3 (non-monic), j=2 at x=-3/5", yhg4Poly(3, -1, -10), yhg4Poly(0, 1), pow(yhg4Poly(3, 5), 2)},
		{"-10x^2-x+3, both with an off-curve factor", yhg4Poly(3, -1, -10), yhg4Poly(1),
			mul(pow(yhg4Poly(1, -2), 2), yhg4Poly(3, 5), yhg4Poly(2, 3))},
		{"improper numerator", yhg4Poly(1, 0, -1), yhg4Poly(1, 2, 3, 4, 5, 6), pow(yhg4Lin(1), 2)},
		{"numerator vanishing at the pole (beta=0)", yhg4Poly(1, 0, -1), mul(yhg4Lin(1), yhg4Poly(1, 1)), pow(yhg4Lin(1), 2)},
		{"no branch factor in D", yhg4Poly(1, 0, -1), yhg4Poly(1), yhg4Poly(1, 0, 1)},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			terms, N2, D2, ok := sqrtQuadBranchFactorHermiteReduction(tc.N, tc.D, tc.Q, "x")
			if !ok {
				t.Fatalf("declined an exact rational input")
			}
			// Afterwards D' has no rational branch factor of Q left.
			rest := uClone(tc.Q)
			for uDeg(rest) >= 1 {
				root, found := findRationalRoot(rest)
				if !found {
					break
				}
				linear := uPoly{new(big.Rat).Neg(root), big.NewRat(1, 1)}
				if _, r := uDivMod(D2, linear); uIsZero(r) {
					t.Fatalf("D' = %s still divisible by x - (%s)", uToString(D2, "x"), ratLit(root))
				}
				q, _ := uDivMod(rest, linear)
				rest = uTrim(q)
			}
			yhg4ReductionIdentity(t, tc.N, tc.D, tc.Q, terms, N2, D2)
		})
	}
}

// Nothing to do, or nothing safe to do: the input comes back unchanged, or the function declines.
func TestSqrtQuadBranchFactorHermiteReductionBoundary(t *testing.T) {
	// No rational root: unchanged, ok=true.
	Q := yhg4Poly(1, 0, 1) // x^2+1
	N, D := yhg4Poly(1, 3), mulU(yhg4Poly(1, 0, 1), yhg4Lin(2))
	terms, N2, D2, ok := sqrtQuadBranchFactorHermiteReduction(N, D, Q, "x")
	if !ok || len(terms) != 0 || !uEqual(N2, N) || !uEqual(D2, D) {
		t.Fatalf("irreducible Q must return the input unchanged: ok=%v terms=%v N=%s D=%s", ok, terms, uToString(N2, "x"), uToString(D2, "x"))
	}
	// Rational roots, but D carries none of them: unchanged.
	Q = yhg4Poly(1, 0, -1)
	N, D = yhg4Poly(1), yhg4Poly(2, 0, 1)
	terms, N2, D2, ok = sqrtQuadBranchFactorHermiteReduction(N, D, Q, "x")
	if !ok || len(terms) != 0 || !uEqual(N2, N) || !uEqual(D2, D) {
		t.Fatalf("D without a branch factor must return the input unchanged: ok=%v terms=%v", ok, terms)
	}
	// Q with a repeated root, a zero D, or a constant Q: decline.
	if _, _, _, ok := sqrtQuadBranchFactorHermiteReduction(uOne(), yhg4Lin(1), mulU(yhg4Lin(1), yhg4Lin(1)), "x"); ok {
		t.Fatal("non-squarefree Q must decline")
	}
	if _, _, _, ok := sqrtQuadBranchFactorHermiteReduction(uOne(), uZero(), yhg4Poly(1, 0, -1), "x"); ok {
		t.Fatal("zero denominator must decline")
	}
	if _, _, _, ok := sqrtQuadBranchFactorHermiteReduction(uOne(), yhg4Lin(1), yhg4Poly(3), "x"); ok {
		t.Fatal("constant Q must decline")
	}
}

func mulU(a, b uPoly) uPoly { return uMul(a, b) }

// End to end through the public service: the merged genus-0 members must reach the certified
// decomposition (not the Euler chart) and differentiate back to the ORIGINAL integrand, with its
// separate radicals, on both sides of every branch point and pole. Wall time is logged, not asserted.
func TestSqrtQuadraticBranchPoleEndToEnd(t *testing.T) {
	for _, integrand := range []string{
		"(1-2*x)^(5/2)/((2+3*x)^2*sqrt(3+5*x))",
		"(1-2*x)^(5/2)*sqrt(3+5*x)/(2+3*x)^2",
		"sqrt(1-2*x)*sqrt(3+5*x)/(2+3*x)^2",
		"(1+x)^(3/2)/(x^2*sqrt(1-x))",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.CollectTrace = true
			start := time.Now()
			out, err := IntegrateExpr(integrand, "x", opts)
			elapsed := time.Since(start)
			if err != nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if out == nil || out.Status != IntegrationStatusSuccess {
				t.Fatalf("status = %+v, want success", out)
			}
			if out.Certificate == nil || out.Certificate.Method != "bounded-rational-sqrt-quadratic-decomposition" {
				t.Fatalf("certificate = %+v, want Method bounded-rational-sqrt-quadratic-decomposition", out.Certificate)
			}
			t.Logf("%s: %.2fs method=%s\n  answer=%s", integrand, elapsed.Seconds(), out.Certificate.Method, out.Formatted)
			yhg4RequireDifferentiatesTo(t, out.Formatted, integrand)
		})
	}
}

// An odd half-integer power spells the same function field as an explicit sqrt
// (g^((2k+1)/2) = g^k*sqrt(g)). The early certified decomposition must see both spellings, or the
// two would land on different routes (Euler chart versus decomposition) and return different
// answers for one integrand. Both must take the decomposition and agree byte for byte.
func TestSqrtQuadraticEarlyDecompositionSeesHalfIntegerPowers(t *testing.T) {
	for _, pair := range [][2]string{
		{"1/((1-x^2)^(3/2)*(1+x^2))", "1/((1-x^2)*sqrt(1-x^2)*(1+x^2))"},
		{"1/((1-x^2)^(5/2)*(1+x^2))", "1/((1-x^2)^2*sqrt(1-x^2)*(1+x^2))"},
		{"x/((1-4*x^2)^(3/2)*(2+x^2))", "x/((1-4*x^2)*sqrt(1-4*x^2)*(2+x^2))"},
	} {
		pair := pair
		t.Run(pair[0], func(t *testing.T) {
			var answers [2]string
			for i, integrand := range pair {
				opts := DefaultIntegrateOptions()
				opts.CollectTrace = true
				out, err := IntegrateExpr(integrand, "x", opts)
				if err != nil {
					t.Fatalf("%s: %v", integrand, err)
				}
				if out == nil || out.Status != IntegrationStatusSuccess || out.Certificate == nil ||
					out.Certificate.Method != "bounded-rational-sqrt-quadratic-decomposition" {
					t.Fatalf("%s: want success through bounded-rational-sqrt-quadratic-decomposition, got %+v", integrand, out)
				}
				yhg4RequireDifferentiatesTo(t, out.Formatted, integrand)
				answers[i] = out.Formatted
			}
			if answers[0] != answers[1] {
				t.Fatalf("the two spellings disagree\n  %s -> %s\n  %s -> %s", pair[0], answers[0], pair[1], answers[1])
			}
		})
	}
}

// yhg4LargeRadicand returns 1 - x^2/M^2 as a uPoly (roots +-M) and its integrand source text.
func yhg4LargeRadicand(m *big.Int) (uPoly, string) {
	m2 := new(big.Int).Mul(m, m)
	q := uPoly{big.NewRat(1, 1), new(big.Rat), new(big.Rat).SetFrac(big.NewInt(-1), m2)}
	return q, fmt.Sprintf("sqrt(1-x^2/%s)", m2)
}

// The reason rationalRootsOfLowDegree exists: findRationalRoot clears denominators and enumerates
// divisors up to divisorMagnitudeCap = 2^40, so a radicand 1 - x^2/M^2 with M > 2^20 (cleared constant
// term M^2 > 2^40) is declined for coefficient SIZE alone, although its roots +-M are rational. The
// cap is a legitimate guardrail for arbitrary-degree pole denominators; a quadratic radicand needs none.
func TestFindRationalRootDeclinesLargeCoefficientRadicand(t *testing.T) {
	for _, m := range []int64{1 << 20, 1<<21 + 1, 1 << 21} {
		q, _ := yhg4LargeRadicand(big.NewInt(m))
		_, found := findRationalRoot(q)
		want := m <= 1<<20 // M^2 <= 2^40 is within the cap
		if found != want {
			t.Fatalf("M=%d: findRationalRoot found=%v, want %v (cap 2^40 on the cleared constant term M^2)", m, found, want)
		}
	}
}

// Poles at a branch point whose location is a LARGE rational: exact and cap-free.
func TestSqrtQuadraticBranchFactorPoleLargeCoefficients(t *testing.T) {
	for _, m := range []int64{1 << 21, 1<<21 + 1} {
		M := big.NewInt(m)
		_, radical := yhg4LargeRadicand(M)
		for _, integrand := range []string{
			fmt.Sprintf("1/((x-%d)*%s)", m, radical),
			fmt.Sprintf("(x+%d)/((x-%d)^2*%s)", m, m, radical),
		} {
			integrand := integrand
			t.Run(integrand, func(t *testing.T) {
				got := yhg4Decompose(t, integrand)
				yhg4RequireDifferentiatesToAt(t, got, integrand, yhg4ScaledSamples(float64(m)))
				for _, banned := range []string{"log(", "atan(", "arctan(", "atanh("} {
					if strings.Contains(got, banned) {
						t.Fatalf("a pole at a branch point must integrate algebraically, but the answer has %q:\n%s", banned, got)
					}
				}
			})
		}
	}
}

// rationalRootsOfLowDegree is exact and cap-free: rational roots of a linear or quadratic, smaller
// first; none (ok) for a negative or non-square discriminant; not ok for a double root or degree > 2.
func TestRationalRootsOfLowDegree(t *testing.T) {
	rat := func(p, q int64) *big.Rat { return big.NewRat(p, q) }
	bigM := func(m int64) uPoly { q, _ := yhg4LargeRadicand(big.NewInt(m)); return q }
	for _, tc := range []struct {
		name   string
		q      uPoly
		want   []*big.Rat
		wantOK bool
	}{
		{"x^2 - 1", yhg4Poly(-1, 0, 1), []*big.Rat{rat(-1, 1), rat(1, 1)}, true},
		{"-10x^2 - x + 3", yhg4Poly(3, -1, -10), []*big.Rat{rat(-3, 5), rat(1, 2)}, true},
		{"x^2 + 1 (negative discriminant)", yhg4Poly(1, 0, 1), nil, true},
		{"x^2 - 2 (irrational roots)", yhg4Poly(-2, 0, 1), nil, true},
		{"2x - 3", yhg4Poly(-3, 2), []*big.Rat{rat(3, 2)}, true},
		{"(x-1)^2 (double root)", yhg4Poly(1, -2, 1), nil, false},
		{"x^3 - x (degree 3)", yhg4Poly(0, -1, 0, 1), nil, false},
		{"constant", yhg4Poly(3), nil, false},
		{"zero", uZero(), nil, false},
		{"x^2 - x (root 0)", yhg4Poly(0, -1, 1), []*big.Rat{rat(0, 1), rat(1, 1)}, true},
		{"x^2/4 - 9/25 (fractional coefficients)", uPoly{rat(-9, 25), new(big.Rat), rat(1, 4)}, []*big.Rat{rat(-6, 5), rat(6, 5)}, true},
		{"1 - x^2/M^2, M=2^21", bigM(1 << 21), []*big.Rat{rat(-(1 << 21), 1), rat(1<<21, 1)}, true},
		{"1 - x^2/M^2, M=2^21+1", bigM(1<<21 + 1), []*big.Rat{rat(-(1<<21 + 1), 1), rat(1<<21+1, 1)}, true},
		{"1 - x^2/M^2, M=2^20", bigM(1 << 20), []*big.Rat{rat(-(1 << 20), 1), rat(1<<20, 1)}, true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, ok := rationalRootsOfLowDegree(tc.q)
			if ok != tc.wantOK {
				t.Fatalf("ok = %v, want %v (roots %v)", ok, tc.wantOK, got)
			}
			if len(got) != len(tc.want) {
				t.Fatalf("roots = %v, want %v", got, tc.want)
			}
			for i := range got {
				if got[i].Cmp(tc.want[i]) != 0 {
					t.Fatalf("roots = %v, want %v", got, tc.want)
				}
				if v := uEval(tc.q, got[i]); v.Sign() != 0 {
					t.Fatalf("Q(%s) = %s, not a root", got[i], v)
				}
			}
		})
	}
}

// The reduction itself, as an exact differential identity, for a radicand with large coefficients:
// before rationalRootsOfLowDegree the branch step saw "no rational root" and returned the input.
func TestSqrtQuadBranchFactorHermiteReductionLargeCoefficients(t *testing.T) {
	for _, m := range []int64{1 << 21, 1<<21 + 1} {
		M := big.NewInt(m)
		Q, _ := yhg4LargeRadicand(M)
		L := uPoly{big.NewRat(-m, 1), big.NewRat(1, 1)} // x - M
		for _, tc := range []struct {
			name string
			N, D uPoly
		}{
			{"simple pole at +M", uOne(), L},
			{"double pole at +M", uPoly{big.NewRat(m, 1), big.NewRat(1, 1)}, uMul(L, L)},
			{"pole at -M", uOne(), uPoly{big.NewRat(m, 1), big.NewRat(1, 1)}},
		} {
			tc, m := tc, m
			t.Run(fmt.Sprintf("M=%d/%s", m, tc.name), func(t *testing.T) {
				terms, N2, D2, ok := sqrtQuadBranchFactorHermiteReduction(tc.N, tc.D, Q, "x")
				if !ok || len(terms) == 0 {
					t.Fatalf("ok=%v terms=%v: the branch pole at +-M must be reduced", ok, terms)
				}
				if !uIsZero(N2) && uDeg(uGCD(N2, tc.D)) != 0 {
					t.Fatalf("D' = %s still shares a branch factor", uToString(D2, "x"))
				}
				answer := strings.Join(terms, " + ")
				qText := quadString(uAt(Q, 2), uAt(Q, 1), uAt(Q, 0), "x")
				want := fmt.Sprintf("((%s)/(%s) - (%s)/(%s))/sqrt(%s)",
					uToString(tc.N, "x"), uToString(tc.D, "x"), uToString(N2, "x"), uToString(D2, "x"), qText)
				yhg4RequireDifferentiatesToAt(t, answer, want, yhg4ScaledSamples(float64(m)))
			})
		}
	}
}
