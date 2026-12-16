package polynomial

// Ferratica-salv: the pre-exact root-sum routes returned
//
//	Sum_{z: z^n+1=0} (A(z)/(n*z^(n-1)))*log(x - z)
//
// for ANY polynomial numerator A, and tryRootSum then stamped the candidate verified by theorem. The
// residue formula is a statement about the PROPER part. Bronstein, Symbolic Integration I, Thm 2.7.1
// (printed pp.54-55): A/D = P + sum_alpha H_11(alpha)/(x - alpha) with P the QUOTIENT of A by D and,
// for D squarefree, H_11(alpha) = A(alpha)/D'(alpha). So for deg A >= n the answer must also carry
// the integral of the quotient, and x^12/(x^11+1) is NOT sum (z^12/(11 z^10)) log(x - z): that sum
// differentiates to -x/(x^11+1) (x^12 = x*(x^11+1) - x).
//
// The checks here do not trust the routine's own machinery:
//
//  1. the polynomial part is compared, as a function, against the integral of a quotient computed
//     below with big.Rat long division;
//  2. the whole answer is differentiated by explicit complex128 arithmetic: the Sigma is expanded
//     into a plain sum over the n roots exp(i*pi*(2k+1)/n) of x^n+1 (or the n-th roots of unity for
//     x^n-1), written down here and not recovered by the package's root finder, and the principal
//     branch complex AD (cdEval, the engine under verifyByComplexADAt) compares its derivative with
//     the integrand at points on both sides of the real axis;
//  3. the branch-aware rendered verifier (verifyRenderedRootSumNumeric, bv3j) is asked as well.
//
// The old wrong strings are also built here and must be refuted by (2) and (3), so neither check is
// vacuous.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// salvSamplePoints are off the real axis on both sides, away from the unit circle where the roots
// of x^n -+ 1 sit, and at several moduli (inside, near and outside the circle).
var salvSamplePoints = []complex128{
	complex(0.7, 0.1), complex(-0.6, 0.15), complex(0.3, -0.2),
	complex(-0.9, -0.1), complex(1.4, 0.3), complex(0.05, -0.4),
	complex(-1.3, 0.5), complex(0.2, 0.8),
}

// salvRoots returns the n roots of x^n = s for s = -1 (x^n + 1 = 0) or s = +1 (x^n - 1 = 0).
func salvRootsOfUnity(n int, negative bool) []complex128 {
	out := make([]complex128, n)
	for k := 0; k < n; k++ {
		angle := 2 * math.Pi * float64(k) / float64(n)
		if negative {
			angle = math.Pi * float64(2*k+1) / float64(n)
		}
		out[k] = complex(math.Cos(angle), math.Sin(angle))
	}
	return out
}

// salvBalancedGroup returns s[start:end] where s[start] == '(' and end is just past its matching ')'.
func salvBalancedGroup(s string, start int) (int, bool) {
	if start >= len(s) || s[start] != '(' {
		return 0, false
	}
	depth := 0
	for i := start; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i + 1, true
			}
		}
	}
	return 0, false
}

// salvExpandRootSums rewrites every block "Σ_{b:<cond>=0} (COEFF)*log(VAR - b)" of answer into the
// explicit sum over the supplied numeric roots, COEFF(b := root)*log(VAR - root), parenthesised.
// Only the shape these emitters write is understood; anything else fails the test loudly.
func salvExpandRootSums(t *testing.T, answer, variable string, roots []complex128) string {
	t.Helper()
	var out strings.Builder
	rest := answer
	for {
		idx := strings.Index(rest, "Σ_{")
		if idx < 0 {
			out.WriteString(rest)
			return out.String()
		}
		out.WriteString(rest[:idx])
		body := rest[idx+len("Σ_{"):]
		colon := strings.Index(body, ":")
		closeBrace := strings.Index(body, "}")
		if colon < 1 || closeBrace < colon {
			t.Fatalf("unrecognised root-sum header in %q", answer)
		}
		bound := strings.TrimSpace(body[:colon])
		after := strings.TrimLeft(body[closeBrace+1:], " ")
		end, ok := salvBalancedGroup(after, 0)
		if !ok {
			t.Fatalf("no parenthesised coefficient after the header in %q", answer)
		}
		coeff := after[:end]
		tail := "*log(" + variable + " - " + bound + ")"
		if !strings.HasPrefix(after[end:], tail) {
			t.Fatalf("unexpected log factor %q after the coefficient in %q", after[end:], answer)
		}
		boundRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(bound) + `\b`)
		terms := make([]string, 0, len(roots))
		for _, r := range roots {
			lit := fmt.Sprintf("(%.17f%+.17f*i)", real(r), imag(r))
			terms = append(terms, boundRe.ReplaceAllString(coeff, lit)+"*log("+variable+" - "+lit+")")
		}
		out.WriteString("(" + strings.Join(terms, " + ") + ")")
		rest = after[end+len(tail):]
	}
}

// salvDerivativeError returns the worst error of d/dx(answer) against the integrand over
// salvSamplePoints, with the Sigma blocks expanded over the given roots, and the number of points
// actually compared. The principal-branch complex AD of cdEval does the differentiation. The error
// is |D(answer) - integrand| / (1 + |integrand|): a purely relative error would blame the summation
// of n terms of size O(1) that cancel to an integrand of size 1e-9 (x^22/(x^11+1) at |x| = 0.4) for
// rounding that is far below any wrong answer's discrepancy, which is of the order of the missing
// polynomial part.
func salvDerivativeError(t *testing.T, answer, integrand, variable string, roots []complex128) (float64, int) {
	t.Helper()
	expanded := salvExpandRootSums(t, answer, variable, roots)
	aAST, errs := parser.Parse(expanded)
	if len(errs) > 0 || aAST == nil {
		t.Fatalf("expanded answer for %q does not parse: %v", answer, errs)
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	worst, checked := 0.0, 0
	for _, x := range salvSamplePoints {
		env := map[string]complex128{"i": complex(0, 1), variable: x}
		got, err := cdEval(aAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating d/d%s of %q at %v: %v", variable, answer, x, err)
		}
		want, err := cdEval(iAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating %q at %v: %v", integrand, x, err)
		}
		if e := cmplx.Abs(got.d-want.v) / (1 + cmplx.Abs(want.v)); e > worst {
			worst = e
		}
		checked++
	}
	return worst, checked
}

func salvRequireDerivative(t *testing.T, answer, integrand, variable string, roots []complex128) {
	t.Helper()
	worst, checked := salvDerivativeError(t, answer, integrand, variable, roots)
	if checked != len(salvSamplePoints) {
		t.Fatalf("only %d of %d sample points were comparable for %q", checked, len(salvSamplePoints), answer)
	}
	if !(worst < 1e-8) {
		t.Fatalf("d/d%s of %q differs from %q: worst relative error %.3e", variable, answer, integrand, worst)
	}
}

// salvRenderedSpelling puts the compact spelling "Σ_{z:P=0}" into the spaced one the rendered
// verifier reads, "Σ_{z: P = 0}".
func salvRenderedSpelling(s string) string {
	s = regexp.MustCompile(`Σ_\{(\w):`).ReplaceAllString(s, "Σ_{$1: ")
	return strings.ReplaceAll(s, "=0}", " = 0}")
}

// salvCase is x^n+1 in the denominator with an explicit coefficient list for the numerator, so the
// expected quotient is computed independently of the package.
type salvCase struct {
	num   string
	n     int
	coefs map[int]int64
}

func (c salvCase) expr() string { return "(" + c.num + ")/(x^" + fmt.Sprint(c.n) + "+1)" }

// salvQuotientRemainder divides the numerator by x^n+1: x^d = x^(d-n)*(x^n+1) - x^(d-n).
func (c salvCase) quotientRemainder() (quot, rem map[int]*big.Rat) {
	a := map[int]*big.Rat{}
	maxDeg := 0
	for d, v := range c.coefs {
		a[d] = big.NewRat(v, 1)
		if d > maxDeg {
			maxDeg = d
		}
	}
	quot = map[int]*big.Rat{}
	for d := maxDeg; d >= c.n; d-- {
		coef, ok := a[d]
		if !ok || coef.Sign() == 0 {
			continue
		}
		cc := new(big.Rat).Set(coef)
		quot[d-c.n] = new(big.Rat).Add(ratOrZero(quot[d-c.n]), cc)
		a[d] = new(big.Rat)
		a[d-c.n] = new(big.Rat).Sub(ratOrZero(a[d-c.n]), cc)
	}
	rem = map[int]*big.Rat{}
	for d, v := range a {
		if d < c.n && v.Sign() != 0 {
			rem[d] = v
		}
	}
	return quot, rem
}

func ratOrZero(r *big.Rat) *big.Rat {
	if r == nil {
		return new(big.Rat)
	}
	return r
}

// salvIntegralAt evaluates the integral of sum quot[d] x^d (constant term 0) at x.
func salvIntegralAt(quot map[int]*big.Rat, x complex128) complex128 {
	var sum complex128
	for d, v := range quot {
		f, _ := v.Float64()
		term := complex(f/float64(d+1), 0)
		for k := 0; k < d+1; k++ {
			term *= x
		}
		sum += term
	}
	return sum
}

func salvPolyCases() []salvCase {
	m := func(n, deg int) salvCase {
		return salvCase{num: fmt.Sprintf("x^%d", deg), n: n, coefs: map[int]int64{deg: 1}}
	}
	return []salvCase{
		m(5, 5), m(5, 6), m(5, 11),
		m(7, 7), m(7, 10),
		m(10, 10), m(10, 13),
		m(11, 11), m(11, 12), m(11, 22), m(11, 25),
		// mixed numerators: improper leading part plus proper lower terms
		{num: "3*x^12-2*x^3+1", n: 11, coefs: map[int]int64{12: 3, 3: -2, 0: 1}},
		{num: "x^15+x^11+x", n: 11, coefs: map[int]int64{15: 1, 11: 1, 1: 1}},
		// the quotient has a nonzero constant term and the leading coefficient is negative
		{num: "2-x^12", n: 11, coefs: map[int]int64{12: -1, 0: 2}},
		{num: "x^22+1", n: 11, coefs: map[int]int64{22: 1, 0: 1}},
		{num: "2*x^23-5*x^11+x^2", n: 11, coefs: map[int]int64{23: 2, 11: -5, 2: 1}},
		{num: "4*x^7-x^5+3*x^2-1", n: 5, coefs: map[int]int64{7: 4, 5: -1, 2: 3, 0: -1}},
		// n = 13, 15 (within the rendered verifier's rsMaxRootDegree = 18) and n = 20 (beyond it: the
		// independent expansion still applies)
		m(13, 13), m(13, 30), m(15, 17), m(20, 20), m(20, 45),
	}
}

// TestBinomialRootSumKeepsPolynomialPart is the acceptance test: for every numerator of degree >=
// n the integrator's answer contains the integral of the quotient, differentiates to the integrand,
// and (for n <= rsMaxRootDegree) is confirmed by the branch-aware rendered verifier.
func TestBinomialRootSumKeepsPolynomialPart(t *testing.T) {
	for _, c := range salvPolyCases() {
		c := c
		t.Run(fmt.Sprintf("n=%d/%s", c.n, c.num), func(t *testing.T) {
			expr := c.expr()
			ans, err := IntegrateString(expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", expr, err)
			}
			quot, rem := c.quotientRemainder()
			if len(quot) == 0 {
				t.Fatalf("test case %q is proper; it belongs in the proper family", expr)
			}

			// (1) the polynomial part, compared as a function with the independent quotient integral.
			idx := strings.Index(ans, "Σ_{")
			prefix := ans
			if idx >= 0 {
				prefix = ans[:idx]
			}
			if len(rem) == 0 && idx >= 0 {
				t.Fatalf("remainder is zero but %q carries a root sum", ans)
			}
			if len(rem) != 0 && idx < 0 {
				t.Fatalf("remainder is nonzero but %q carries no root sum", ans)
			}
			prefix = strings.TrimSuffix(strings.TrimSpace(prefix), "+")
			prefix = strings.TrimSpace(prefix)
			if prefix == "" {
				t.Fatalf("answer %q has no polynomial part, the quotient is nonzero", ans)
			}
			pAST, perrs := parser.Parse(prefix)
			if len(perrs) > 0 || pAST == nil {
				t.Fatalf("polynomial part %q of %q does not parse: %v", prefix, ans, perrs)
			}
			for _, x := range salvSamplePoints {
				got, derr := cdEval(pAST, "x", map[string]complex128{"x": x})
				if derr != nil {
					t.Fatalf("evaluating polynomial part %q at %v: %v", prefix, x, derr)
				}
				want := salvIntegralAt(quot, x)
				if d := cmplx.Abs(got.v - want); d > 1e-9*(1+cmplx.Abs(want)) {
					t.Fatalf("polynomial part %q at x=%v is %v, want the integral of the quotient %v", prefix, x, got.v, want)
				}
			}

			// (2) the whole answer, differentiated by explicit complex arithmetic.
			salvRequireDerivative(t, ans, expr, "x", salvRootsOfUnity(c.n, true))

			// (3) the branch-aware rendered verifier (it declines above root degree rsMaxRootDegree).
			if c.n <= rsMaxRootDegree && idx >= 0 {
				if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(ans), "x"); v != renderedMatch {
					t.Fatalf("rendered verifier on %q: %v, want Match", ans, v)
				}
			}
		})
	}
}

// salvOldWrongAnswer is the spelling the unfixed route returned: the residue formula applied to the
// UNREDUCED numerator, with no polynomial part.
func salvOldWrongAnswer(c salvCase) string {
	var terms []string
	for _, d := range sortedDegreesDesc(c.coefs) {
		v := c.coefs[d]
		mono := "1"
		switch {
		case d == 1:
			mono = "z"
		case d > 1:
			mono = fmt.Sprintf("z^%d", d)
		}
		terms = append(terms, fmt.Sprintf("(%d)*%s", v, mono))
	}
	return fmt.Sprintf("Σ_{z:z^%d+1=0} ((%s)/(%d*z^%d))*log(x - z)", c.n, strings.Join(terms, " + "), c.n, c.n-1)
}

func sortedDegreesDesc(m map[int]int64) []int {
	out := make([]int, 0, len(m))
	for d := range m {
		out = append(out, d)
	}
	for i := 1; i < len(out); i++ {
		for j := i; j > 0 && out[j] > out[j-1]; j-- {
			out[j], out[j-1] = out[j-1], out[j]
		}
	}
	return out
}

// TestBinomialRootSumOldWrongAnswersAreRefuted shows both independent checks reject the answers the
// route used to return, so a passing TestBinomialRootSumKeepsPolynomialPart is not vacuous. The two
// literal strings are the observed outputs of the unfixed route.
func TestBinomialRootSumOldWrongAnswersAreRefuted(t *testing.T) {
	observed := map[string]string{
		"x^12/(x^11+1)": "Σ_{z:z^11+1=0} ((z^12)/(11*z^10))*log(x - z)",
		"x^11/(x^11+1)": "Σ_{z:z^11+1=0} ((z^11)/(11*z^10))*log(x - z)",
	}
	for expr, wrong := range observed {
		if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(wrong), "x"); v != renderedMismatch {
			t.Errorf("rendered verifier on the old answer %q for %q: %v, want Mismatch", wrong, expr, v)
		}
		worst, _ := salvDerivativeError(t, wrong, expr, "x", salvRootsOfUnity(11, true))
		if worst < 1e-3 {
			t.Errorf("explicit derivative check accepted the old answer %q for %q (worst %.3e)", wrong, expr, worst)
		}
	}

	// The same for the whole family: the improper cases with n <= rsMaxRootDegree (rendered) and every case
	// (explicit expansion).
	for _, c := range salvPolyCases() {
		wrong := salvOldWrongAnswer(c)
		expr := c.expr()
		if worst, _ := salvDerivativeError(t, wrong, expr, "x", salvRootsOfUnity(c.n, true)); worst < 1e-3 {
			t.Errorf("explicit derivative check accepted the old answer %q for %q (worst %.3e)", wrong, expr, worst)
		}
		if c.n <= rsMaxRootDegree {
			if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(wrong), "x"); v != renderedMismatch {
				t.Errorf("rendered verifier on the old answer %q for %q: %v, want Mismatch", wrong, expr, v)
			}
		}
	}
}

// TestBinomialRootSumDerivativeCheckSeesSmallMutations: the explicit derivative check refutes a
// single wrong coefficient in either part of an otherwise correct answer, so its acceptance of the
// fixed answers is evidence and not an artefact of a loose tolerance.
func TestBinomialRootSumDerivativeCheckSeesSmallMutations(t *testing.T) {
	const expr = "x^12/(x^11+1)"
	ans, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatal(err)
	}
	salvRequireDerivative(t, ans, expr, "x", salvRootsOfUnity(11, true))
	for _, m := range [][2]string{
		{"(1/2)*x^2", "(1/3)*x^2"},
		{"(1/2)*x^2", "(1/2)*x^3"},
		{"((-z)/(11*z^10))", "((-z)/(11*z^9))"},
		{"((-z)/(11*z^10))", "((-2*z)/(11*z^10))"},
		{"((-z)/(11*z^10))", "((z)/(11*z^10))"},
	} {
		if !strings.Contains(ans, m[0]) {
			t.Fatalf("answer %q does not contain %q; update the mutation list", ans, m[0])
		}
		mutated := strings.Replace(ans, m[0], m[1], 1)
		if worst, _ := salvDerivativeError(t, mutated, expr, "x", salvRootsOfUnity(11, true)); worst < 1e-3 {
			t.Errorf("mutation %q -> %q was accepted (worst %.3e): %q", m[0], m[1], worst, mutated)
		}
		if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(mutated), "x"); v == renderedMatch {
			t.Errorf("rendered verifier matched the mutation %q -> %q: %q", m[0], m[1], mutated)
		}
	}
	// A wrong logarithm argument is outside the shape the explicit expansion understands; the
	// rendered verifier still refutes it.
	flipped := strings.Replace(ans, "log(x - z)", "log(x + z)", 1)
	if flipped == ans {
		t.Fatalf("answer %q has no log(x - z)", ans)
	}
	if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(flipped), "x"); v == renderedMatch {
		t.Errorf("rendered verifier matched %q", flipped)
	}
}

// TestBinomialRootSumProperNumeratorsUnchanged pins the compact spelling of the PROPER cases
// byte for byte (they are the outputs of the route before this change), and checks them the same
// independent ways.
func TestBinomialRootSumProperNumeratorsUnchanged(t *testing.T) {
	for _, tc := range []struct {
		expr string
		n    int
		want string
	}{
		{"1/(x^11+1)", 11, "Σ_{z:z^11+1=0} (1/(11*z^10))*log(x - z)"},
		{"x/(x^11+1)", 11, "Σ_{z:z^11+1=0} (z/(11*z^10))*log(x - z)"},
		{"x^3/(x^11+1)", 11, "Σ_{z:z^11+1=0} ((z^3)/(11*z^10))*log(x - z)"},
		{"(x^2+1)/(x^5+1)", 5, "Σ_{z:z^5+1=0} ((z^2 + 1)/(5*z^4))*log(x - z)"},
		{"(2*x^4-x+3)/(x^5+1)", 5, "Σ_{z:z^5+1=0} ((2*z^4 - z + 3)/(5*z^4))*log(x - z)"},
		{"(x^9+x)/(x^10+1)", 10, "Σ_{z:z^10+1=0} ((z^9 + z)/(10*z^9))*log(x - z)"},
		{"(1+x)^9/(x^10+1)", 10, "Σ_{z:z^10+1=0} (((z + 1)^9)/(10*z^9))*log(x - z)"},
		{"(x+1)^6/(x^7+1)", 7, "Σ_{z:z^7+1=0} (((z + 1)^6)/(7*z^6))*log(x - z)"},
		{"x^2/(1+x^5)", 5, "Σ_{z:z^5+1=0} ((z^2)/(5*z^4))*log(x - z)"},
		{"1/(x^300+1)", 300, "Σ_{z:z^300+1=0} (1/(300*z^299))*log(x - z)"},
		{"x^200/(x^300+1)", 300, "Σ_{z:z^300+1=0} ((z^200)/(300*z^299))*log(x - z)"},
		// A numerator spelled with degree >= n whose polynomial has degree < n is proper: the
		// decision is on the polynomial, so the original spelling is kept.
		{"(x^12-x^12+1)/(x^11+1)", 11, "Σ_{z:z^11+1=0} ((z^12 - z^12 + 1)/(11*z^10))*log(x - z)"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
		}
		if got != tc.want {
			t.Errorf("%q changed:\n got %q\nwant %q", tc.expr, got, tc.want)
		}
		if tc.n <= 20 {
			salvRequireDerivative(t, got, tc.expr, "x", salvRootsOfUnity(tc.n, true))
		}
	}
}

// directBinomialRoute runs the recogniser alone (no AST normalisation, no later routes) on a parsed
// expression.
func directBinomialRoute(t *testing.T, expr, variable string) (string, bool) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	return tryIntegrateOneOverXnPlusOneSymbolicSum(parsed, variable)
}

// TestBinomialRootSumRouteEdgeCases covers the recogniser's own decisions.
func TestBinomialRootSumRouteEdgeCases(t *testing.T) {
	t.Run("ZeroRemainderHasNoRootSum", func(t *testing.T) {
		const expr = "((x^11+1)*x^2)/(x^11+1)"
		got, ok := directBinomialRoute(t, expr, "x")
		if !ok {
			t.Fatalf("recogniser declined %q", expr)
		}
		if strings.Contains(got, "Σ_") {
			t.Fatalf("remainder is zero, so no root sum is due: %q", got)
		}
		salvRequireDerivative(t, got, expr, "x", nil)
	})

	// Thm 2.7.1 states gcd(A, D) = 1, but the final formula does not need it: at a common root
	// A(alpha) = 0, so that residue is 0 and the quotient is unchanged by cancelling the gcd.
	t.Run("NumeratorSharingRootsWithDenominator", func(t *testing.T) {
		for _, tc := range []struct {
			expr string
			n    int
		}{
			{"((x+1)*x^12)/(x^11+1)", 11},
			{"((x^2+1)*x^9)/(x^10+1)", 10},
			{"((x^2+1)*(x^3-x)*x^8)/(x^10+1)", 10},
			{"((x+1)*(x^4-x^3+x^2-x+1)*(x^3+2))/(x^5+1)", 5},
		} {
			got, ok := directBinomialRoute(t, tc.expr, "x")
			if !ok {
				t.Fatalf("recogniser declined %q", tc.expr)
			}
			salvRequireDerivative(t, got, tc.expr, "x", salvRootsOfUnity(tc.n, true))
		}
	})

	t.Run("CancelledDegreeIsProper", func(t *testing.T) {
		const expr = "(x^12-x^12+1)/(x^11+1)"
		got, ok := directBinomialRoute(t, expr, "x")
		if !ok {
			t.Fatalf("recogniser declined %q", expr)
		}
		const want = "Σ_{z:z^11+1=0} ((z^12 - z^12 + 1)/(11*z^10))*log(x - z)"
		if got != want {
			t.Fatalf("got %q want %q", got, want)
		}
	})

	t.Run("PureCancellationDeclines", func(t *testing.T) {
		// The numerator is the zero polynomial; the route must not invent an answer.
		if got, ok := directBinomialRoute(t, "(x^12-x^12)/(x^11+1)", "x"); ok {
			t.Fatalf("zero numerator accepted: %q", got)
		}
	})

	// OVERRIDE (CLAUDE.md section 7): the route does not expand a numerator whose degree bound
	// exceeds binomialRootSumMaxNumeratorDegree. That is a decline, not a verdict, and the exact core
	// takes over; this pins that the decline happens and that a moderate improper numerator is still
	// answered.
	t.Run("LargeNumeratorDegreeDeclinesNotMisanswers", func(t *testing.T) {
		for _, expr := range []string{"x^5000/(x^11+1)", "(x+1)^2000/(x^11+1)", "(x^3+1)^1700/(x^11+1)"} {
			if got, ok := directBinomialRoute(t, expr, "x"); ok {
				t.Fatalf("recogniser answered %q beyond its degree bound: %q", expr, truncateForMessage(got))
			}
		}
		const modest = "x^1000/(x^11+1)"
		got, ok := directBinomialRoute(t, modest, "x")
		if !ok {
			t.Fatalf("recogniser declined %q within its degree bound", modest)
		}
		salvRequireDerivative(t, got, modest, "x", salvRootsOfUnity(11, true))
	})

	t.Run("ExponentBeyondInt64Declines", func(t *testing.T) {
		// 2^64 + 11 would wrap to 11 under int64 truncation and be answered as x^11+1.
		if got, ok := directBinomialRoute(t, "x^12/(x^18446744073709551627+1)", "x"); ok {
			t.Fatalf("huge exponent accepted: %q", truncateForMessage(got))
		}
	})

	t.Run("NonPolynomialNumeratorDeclines", func(t *testing.T) {
		for _, expr := range []string{"sin(x)/(x^11+1)", "(x^12/3)/(x^11+1)", "a*x^12/(x^11+1)"} {
			if got, ok := directBinomialRoute(t, expr, "x"); ok {
				t.Fatalf("recogniser accepted %q: %q", expr, got)
			}
		}
	})
}

func truncateForMessage(s string) string {
	if len(s) > 120 {
		return s[:120] + "..."
	}
	return s
}

// TestBinomialRootSumBoundVariableDiffersFromVariable: with the integration variable named z the
// summand log(z - z) would be log(0). The bound root variable is renamed instead.
func TestBinomialRootSumBoundVariableDiffersFromVariable(t *testing.T) {
	for _, tc := range []struct {
		expr string
		n    int
	}{
		{"1/(z^11+1)", 11},
		{"z^3/(z^11+1)", 11},
		{"z^12/(z^11+1)", 11},
		{"(z^15+z^11+z)/(z^11+1)", 11},
	} {
		got, ok := directBinomialRoute(t, tc.expr, "z")
		if !ok {
			t.Fatalf("recogniser declined %q", tc.expr)
		}
		if strings.Contains(got, "log(z - z)") {
			t.Fatalf("bound variable captured the integration variable in %q", got)
		}
		salvRequireDerivative(t, got, tc.expr, "z", salvRootsOfUnity(tc.n, true))
	}
}

// TestBinomialRootSumThroughIntegrateExpr: the pre-exact candidate carries the quotient too, and the
// certificate that says "verified by the rational root-sum theorem" is now true.
func TestBinomialRootSumThroughIntegrateExpr(t *testing.T) {
	for _, c := range []salvCase{
		{num: "x^12", n: 11, coefs: map[int]int64{12: 1}},
		{num: "x^11", n: 11, coefs: map[int]int64{11: 1}},
		{num: "x^15+x^11+x", n: 11, coefs: map[int]int64{15: 1, 11: 1, 1: 1}},
	} {
		expr := c.expr()
		outcome, err := IntegrateExpr(expr, "x", nil)
		if err != nil || outcome == nil {
			t.Fatalf("IntegrateExpr(%q): %v %v", expr, outcome, err)
		}
		if outcome.Status != IntegrationStatusSuccess {
			t.Fatalf("status for %q: %q", expr, outcome.Status)
		}
		if outcome.Certificate == nil || outcome.Certificate.Method != "rational-root-sum-xn-plus-1" || !outcome.Certificate.Verified {
			t.Fatalf("certificate for %q: %#v", expr, outcome.Certificate)
		}
		salvRequireDerivative(t, outcome.Formatted, expr, "x", salvRootsOfUnity(c.n, true))
		if v := verifyRenderedRootSumNumeric(expr, salvRenderedSpelling(outcome.Formatted), "x"); v != renderedMatch {
			t.Fatalf("rendered verifier on %q: %v, want Match", outcome.Formatted, v)
		}
	}
}

// --- sibling emitters (audit of Ferratica-salv) ---------------------------------------

// tryIntegrateXMinusOneOverXnMinusOneSymbolicSum recognises only the numerator x - 1, of degree 1 <
// n for every n >= 10, so it is proper by construction. A wider numerator does not match.
func TestXMinusOneOverXnMinusOneRouteIsProperByConstruction(t *testing.T) {
	for _, n := range []int{10, 11, 12, 15} {
		expr := fmt.Sprintf("(x-1)/(x^%d-1)", n)
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		got, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(parsed, "x")
		if !ok {
			t.Fatalf("declined %q", expr)
		}
		salvRequireDerivative(t, got, expr, "x", salvRootsOfUnity(n, false))
	}
	for _, expr := range []string{"x^11/(x^11-1)", "(x^2-1)/(x^11-1)", "(x^12-1)/(x^11-1)", "(x-1)*x^10/(x^11-1)"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if got, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(parsed, "x"); ok {
			t.Fatalf("recogniser accepted %q: %q", expr, got)
		}
	}
}

// tryIntegrateProperRationalSimpleRootSymbolicSum declines when deg numerator >= deg denominator.
func TestProperRationalSimpleRootSymbolicSumDeclinesImproper(t *testing.T) {
	for _, expr := range []string{"x^3/(a*x^3-b)", "x^4/(a*x^3-b)", "(x^3+x)/(a*x^3-b)"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if got, ok := tryIntegrateProperRationalSimpleRootSymbolicSum(parsed, "x"); ok {
			t.Fatalf("accepted the improper %q: %q", expr, got)
		}
	}
	parsed, errs := parser.Parse("x^2/(a*x^3-b)")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	if _, ok := tryIntegrateProperRationalSimpleRootSymbolicSum(parsed, "x"); !ok {
		t.Fatalf("declined the proper x^2/(a*x^3-b)")
	}
}

// tryIntegrateRationalOverSimpleLinearFactors declines when the numerator degree bound reaches the
// number of linear factors.
func TestRationalOverSimpleLinearFactorsDeclinesImproper(t *testing.T) {
	for _, expr := range []string{"x^3/((x-a)*(x-b)*(x-c))", "(x^2+x^3)/((x-a)*(x-b)*(x-c))", "x^2/((x-a)*(x-b))"} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", expr, errs)
		}
		if got, ok := tryIntegrateRationalOverSimpleLinearFactors(parsed, "x", nil); ok {
			t.Fatalf("accepted the improper %q: %q", expr, got)
		}
	}
	parsed, errs := parser.Parse("x^2/((x-a)*(x-b)*(x-c))")
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse: %v", errs)
	}
	if _, ok := tryIntegrateRationalOverSimpleLinearFactors(parsed, "x", nil); !ok {
		t.Fatalf("declined the proper x^2/((x-a)(x-b)(x-c))")
	}
}

// tryIntegrateSquarefreeRationalSymbolicSumHighDegree divides first, so the quotient is integrated
// and only the remainder enters the sum. The denominator x^12 - 2 has the known roots
// 2^(1/12)*exp(2*pi*i*k/12).
func TestSquarefreeHighDegreeRootSumKeepsQuotient(t *testing.T) {
	const numExpr, denExpr = "x^25+3*x^14-x+4", "x^12-2"
	num, err := BuildPolyOverField(salvParseExpr(t, numExpr), "x")
	if err != nil {
		t.Fatal(err)
	}
	den, err := BuildPolyOverField(salvParseExpr(t, denExpr), "x")
	if err != nil {
		t.Fatal(err)
	}
	got, ok := tryIntegrateSquarefreeRationalSymbolicSumHighDegree(num, den, "x")
	if !ok {
		t.Fatalf("declined (%s)/(%s)", numExpr, denExpr)
	}
	idx := strings.Index(got, "Σ_{")
	if idx <= 0 {
		t.Fatalf("expected a polynomial part before the root sum, got %q", got)
	}
	scale := math.Pow(2, 1.0/12)
	roots := salvRootsOfUnity(12, false)
	for i := range roots {
		roots[i] *= complex(scale, 0)
	}
	salvRequireDerivative(t, got, "("+numExpr+")/("+denExpr+")", "x", roots)
}

func salvParseExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(s)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return parsed
}

// The trace description of the x^n+1 route (the "Method" step of the structured pre-exact
// candidate) says what the route now does: it handles P(x)/(x^n+1) and carries the quotient, not
// just 1/(x^n+1) (review finding).
func TestBinomialRootSumTraceDescribesTheGeneralNumerator(t *testing.T) {
	outcome, err := IntegrateExpr("x^12/(x^11+1)", "x", nil)
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr: %v %v", outcome, err)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "rational-root-sum-xn-plus-1" {
		t.Fatalf("certificate: %#v", outcome.Certificate)
	}
	var method string
	for _, e := range outcome.Trace {
		if strings.Contains(e.Title+e.Description+e.Message, "Detected") {
			method += e.Title + " " + e.Description + " " + e.Message + "\n"
		}
	}
	if method == "" {
		t.Fatalf("no \"Detected ...\" step in the trace of %d entries: %#v", len(outcome.Trace), outcome.Trace)
	}
	if strings.Contains(method, "Detected 1/(x^n+1)") {
		t.Errorf("the trace still describes only 1/(x^n+1): %s", method)
	}
	if !strings.Contains(method, "P(x)/(x^n+1)") || !strings.Contains(method, "quotient") {
		t.Errorf("the trace does not describe the general numerator and the quotient: %s", method)
	}
}
