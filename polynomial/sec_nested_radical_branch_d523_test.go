package polynomial

// Ferratica-d523: tryIntegrateSecNestedRadicalCharlwood (a theorem-only route, so nothing
// downstream differentiates its output) returned, for
//
//	f = sqrt(-sqrt(-1+sec(x)) + sqrt(1+sec(x))),
//
//	Sum_{r: r^8+1=0} ((-8*2^(1/4)*r^4)/(8*r^7)) * log(((1-tan(x/2))/(1+tan(x/2)))^(1/4) - r),
//
// which is an antiderivative only where tan(x/2) > 0: at x = -0.4 it differentiates to 1.3179 against
// f(-0.4) = f(0.4) = 1.0731 (f is even). The derivation in the doc comment of the route: with
// R1 = sqrt(-1+sec x), R2 = sqrt(1+sec x), t = tan(x/2), u = f/2^(1/4), s = R1/R2 one has
// R2^2 - R1^2 = 2, u^4 = (1-s)/(1+s) and s^2 = t^2 identically, so eps = s/t = R1/(R2*t) satisfies
// eps^2 = 1 and is a locally constant sign (sign(x) on the real line); then
//
//	F = eps * sum_r c_r log((u - r)/(1 - r))
//
// satisfies D(F) = f identically and is continuous across x = 0 (F(0) = 0). The sources are
// Bronstein, Symbolic Integration I, Thm 2.7.1 (printed pp.54-55) for the rational part and
// Corless-Jeffrey, The Unwinding Number (1996), p.28 and Thm 5 p.31 for the branch.
//
// WHAT THESE TESTS DO NOT TRUST. The root sum is expanded here, by test-only code, into an explicit
// sum over the eight numbers exp(i*pi*(2k+1)/8) written down below (not recovered by the package's
// root finder), and the principal-branch complex AD of cdEval (the engine under verifyByComplexADAt)
// differentiates the result. The branch-aware rendered verifier (verifyRenderedRootSumNumeric) is
// asked as well, on the answer exactly as IntegrateString prints it. The OLD string is rebuilt and
// must be refuted by both, so neither check is vacuous, and the quadrature check below compares the
// answer with the integrand's definite integral, not with any derivative.

import (
	"fmt"
	"math"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

const d523Integrand = "sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x)))"

// d523OldAnswer is the string the route used to return, character for character.
const d523OldAnswer = "Σ_{r:r^8+1=0} (((-8*sqrt(sqrt(2))*r^4))/(8*r^7))*log((((1-tan((1/2)*x))/(1+tan((1/2)*x)))^(1/4))-r)"

// d523RealPoints are on both sides of 0, inside (-pi/2, pi/2) where the integrand is real.
var d523RealPoints = []complex128{
	-1.3, -0.9, -0.4, -0.1, 0.1, 0.4, 0.9, 1.3,
}

// d523OffAxisPoints are off the real axis on both sides of 0 (the integrand is even, so the sign of
// the real part is the interesting one) and at several moduli.
var d523OffAxisPoints = []complex128{
	complex(0.4, 0.1), complex(0.4, -0.1), complex(-0.4, 0.1), complex(-0.4, -0.1),
	complex(1.2, 0.3), complex(1.2, -0.3), complex(-1.2, 0.3), complex(-1.2, -0.3),
	complex(0.3, 0.8), complex(-0.3, -0.8),
}

// d523Roots are the eight roots of r^8 + 1: exp(i*pi*(2k+1)/8).
func d523Roots() []complex128 {
	out := make([]complex128, 8)
	for k := range out {
		a := math.Pi * float64(2*k+1) / 8
		out[k] = complex(math.Cos(a), math.Sin(a))
	}
	return out
}

func d523BalancedGroup(s string, start int) (int, bool) {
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

// d523Expand rewrites the one block "Σ_{b:cond=0} (COEFF)*log(ARG)" of answer, which must run to the
// end of the string, into the explicit sum (COEFF(b:=root)*log(ARG(b:=root)) + ...), keeping
// whatever precedes the Σ (the prefactor and its "*") untouched. Only this shape is understood;
// anything else fails the test loudly.
func d523Expand(t *testing.T, answer string) string {
	t.Helper()
	idx := strings.Index(answer, "Σ_{")
	if idx < 0 {
		t.Fatalf("no root-sum block in %q", answer)
	}
	prefix := answer[:idx]
	body := answer[idx+len("Σ_{"):]
	colon := strings.Index(body, ":")
	closeBrace := strings.Index(body, "}")
	if colon < 1 || closeBrace < colon {
		t.Fatalf("unrecognised root-sum header in %q", answer)
	}
	bound := strings.TrimSpace(body[:colon])
	if cond := strings.TrimSpace(body[colon+1 : closeBrace]); !strings.HasSuffix(cond, "^8+1=0") {
		t.Fatalf("root-sum condition %q is not <z>^8+1=0 in %q", cond, answer)
	}
	after := strings.TrimLeft(body[closeBrace+1:], " ")
	end, ok := d523BalancedGroup(after, 0)
	if !ok {
		t.Fatalf("no parenthesised coefficient after the header in %q", answer)
	}
	coeff := after[:end]
	logPart := after[end:]
	if !strings.HasPrefix(logPart, "*log(") || !strings.HasSuffix(logPart, ")") {
		t.Fatalf("unexpected log factor %q in %q", logPart, answer)
	}
	if close, ok := d523BalancedGroup(logPart, len("*log")); !ok || close != len(logPart) {
		t.Fatalf("log factor %q is not a single call to the end of the answer %q", logPart, answer)
	}
	arg := logPart[len("*log(") : len(logPart)-1]
	boundRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(bound) + `\b`)
	terms := make([]string, 0, 8)
	for _, r := range d523Roots() {
		lit := fmt.Sprintf("(%.17f%+.17f*i)", real(r), imag(r))
		terms = append(terms, boundRe.ReplaceAllString(coeff, lit)+"*log("+boundRe.ReplaceAllString(arg, lit)+")")
	}
	return prefix + "(" + strings.Join(terms, " + ") + ")"
}

// d523Rendered puts the compact spelling "Σ_{r:P=0}" into the spaced one the rendered verifier reads,
// "Σ_{r: P = 0}" (canonicalising the emitters' output is tracked by Ferratica-7ijn; until
// then the verifier cannot read the compact form).
func d523Rendered(s string) string {
	s = regexp.MustCompile(`Σ_\{(\w):`).ReplaceAllString(s, "Σ_{$1: ")
	return strings.ReplaceAll(s, "=0}", " = 0}")
}

func d523Parse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("does not parse: %q: %v", s, errs)
	}
	return e
}

// d523Derivative checks D(answer) = integrand at xs by the explicit expansion and cdEval, requiring
// that no point was excluded (an excluded point reads as worst = 0, indistinguishable from a pass).
func d523Derivative(t *testing.T, answer, integrand, variable string, xs []complex128) float64 {
	t.Helper()
	v, err := verifyByComplexADAt(d523Expand(t, answer), integrand, variable, nil, xs)
	if err != nil {
		t.Fatalf("verifyByComplexADAt(%q): %v", answer, err)
	}
	if v.checked != len(xs) {
		t.Fatalf("only %d of %d points were checked for %q: %v", v.checked, len(xs), answer, v.excluded)
	}
	return v.worst
}

// d523Value is the answer's value at a point (explicit expansion + cdEval).
func d523Value(t *testing.T, answer, variable string, x complex128) complex128 {
	t.Helper()
	e := d523Parse(t, d523Expand(t, answer))
	d, err := cdEval(e, variable, map[string]complex128{strings.ToLower(variable): x})
	if err != nil {
		t.Fatalf("cdEval(%q) at %v: %v", answer, x, err)
	}
	return d.v
}

func d523Integrate(t *testing.T, expr, variable string) string {
	t.Helper()
	got, err := IntegrateString(expr, variable)
	if err != nil {
		t.Fatalf("IntegrateString(%q): %v", expr, err)
	}
	if !strings.Contains(got, "Σ_{") {
		t.Fatalf("expected a root-sum answer for %q, got %q", expr, got)
	}
	return got
}

// (1) The new answer differentiates to the integrand on BOTH sides of 0, on the real axis and off it.
func TestSecNestedRadicalD523_NewAnswerDifferentiatesToIntegrand(t *testing.T) {
	got := d523Integrate(t, d523Integrand, "x")
	t.Logf("answer: %s", got)

	t.Run("real points on both sides of zero", func(t *testing.T) {
		if w := d523Derivative(t, got, d523Integrand, "x", d523RealPoints); w > 1e-9 {
			t.Fatalf("worst relative error %.3e over the real points for %q", w, got)
		}
		// Each point alone, so a failure names the side.
		for _, x := range d523RealPoints {
			if w := d523Derivative(t, got, d523Integrand, "x", []complex128{x}); w > 1e-9 {
				t.Errorf("x = %v: relative error %.3e", real(x), w)
			}
		}
	})
	t.Run("off-axis points on both sides of zero", func(t *testing.T) {
		for _, x := range d523OffAxisPoints {
			if w := d523Derivative(t, got, d523Integrand, "x", []complex128{x}); w > 1e-9 {
				t.Errorf("x = %v: relative error %.3e", x, w)
			}
		}
	})
	t.Run("rendered verifier", func(t *testing.T) {
		if verdict := verifyRenderedRootSumNumeric(d523Integrand, d523Rendered(got), "x"); verdict != renderedMatch {
			t.Fatalf("verifyRenderedRootSumNumeric = %v for %q", verdict, got)
		}
	})
	t.Run("route and pipeline agree", func(t *testing.T) {
		// The route's own string (before any later display canonicalisation) must satisfy the same
		// derivative check, so the pipeline cannot be hiding a defect in the emitter.
		direct, ok := tryIntegrateSecNestedRadicalCharlwood(d523Parse(t, d523Integrand), "x")
		if !ok {
			t.Fatalf("the route declined %q", d523Integrand)
		}
		pts := append(append([]complex128{}, d523RealPoints...), d523OffAxisPoints...)
		if w := d523Derivative(t, direct, d523Integrand, "x", pts); w > 1e-9 {
			t.Fatalf("worst relative error %.3e for the route's own string %q", w, direct)
		}
	})
}

// (4) The old string is refuted: right for x > 0, wrong for x < 0 (so the checks above are not
// vacuous), and the rendered verifier sees it now that it can evaluate sec.
func TestSecNestedRadicalD523_OldAnswerIsRefuted(t *testing.T) {
	right := d523Derivative(t, d523OldAnswer, d523Integrand, "x", []complex128{0.4})
	if right > 1e-9 {
		t.Fatalf("the old answer should still be right at x = +0.4, relative error %.3e", right)
	}
	// 1.3179 against 1.0731 at x = -0.4: relative error 0.2282.
	wrong := d523Derivative(t, d523OldAnswer, d523Integrand, "x", []complex128{-0.4})
	if wrong < 0.2 || wrong > 0.25 {
		t.Fatalf("the old answer's relative error at x = -0.4 is %.4f, want about 0.228", wrong)
	}
	for _, x := range []complex128{-1.3, -0.9, -0.1} {
		if w := d523Derivative(t, d523OldAnswer, d523Integrand, "x", []complex128{x}); w < 0.01 {
			t.Errorf("the old answer should be refuted at x = %v, relative error only %.3e", real(x), w)
		}
	}
	if verdict := verifyRenderedRootSumNumeric(d523Integrand, d523Rendered(d523OldAnswer), "x"); verdict != renderedMismatch {
		t.Fatalf("verifyRenderedRootSumNumeric(old) = %v, want Mismatch", verdict)
	}
}

// (2) Continuity at 0. F(0) = 0 and F is odd; F' = f is continuous, so (F(h)-F(-h))/(2h) -> f(0) =
// 2^(1/4). The integrand has a |x| kink at 0 (R1 = sqrt(sec x - 1) ~ |x|/sqrt 2, f = 2^(1/4)*(1 -
// |x|/4 + ...)), so F = 2^(1/4)*(x - x|x|/8 + ...) is C^1 but not analytic, and the difference
// quotient converges at rate O(h) with the known constant 2^(1/4)/8. The unshifted candidate
// eps*G(u) jumps by 2*G(1) = 5.21 at 0, which is why the shift is part of the answer.
func TestSecNestedRadicalD523_ContinuousAtZero(t *testing.T) {
	got := d523Integrate(t, d523Integrand, "x")
	f0 := math.Pow(2, 0.25)
	F := func(x float64) complex128 { return d523Value(t, got, "x", complex(x, 0)) }

	// F(+-h) -> 0 (h = 1e-4: the removable 0/0 of R1/(R2*tan(x/2)) loses about 1e-16/h^2 relative).
	for _, h := range []float64{1e-2, 1e-3, 1e-4} {
		want := f0 * h * (1 - h/8)
		for _, sgn := range []float64{1, -1} {
			v := F(sgn * h)
			// The next term of F is O(h^3) (about 0.012*h^3 at h = 1e-2); the removable 0/0 adds
			// rounding noise of about 1e-8 relative.
			if cmplx.Abs(v-complex(sgn*want, 0)) > 0.05*h*h*h+1e-11 {
				t.Errorf("F(%+g) = %v, want about %.10g", sgn*h, v, sgn*want)
			}
		}
		if cmplx.Abs(F(h)+F(-h)) > 1e-9 {
			t.Errorf("F is not odd at h = %g: F(h)+F(-h) = %v", h, F(h)+F(-h))
		}
	}
	if v := F(1e-4); math.Abs(real(v)) > 1.3e-4 || math.Abs(imag(v)) > 1e-12 {
		t.Errorf("F(1e-4) = %v, want about 1.19e-4 and real", v)
	}

	// The difference quotient tends to f(0) at rate h*2^(1/4)/8.
	for _, h := range []float64{1e-2, 1e-3} {
		q := (F(h) - F(-h)) / complex(2*h, 0)
		if e := math.Abs(real(q) - f0); e > 0.2*h || e < 0.1*h {
			t.Errorf("h = %g: |(F(h)-F(-h))/(2h) - 2^(1/4)| = %.3e, want about %.3e", h, e, f0*h/8)
		}
		if math.Abs(imag(q)) > 1e-9 {
			t.Errorf("h = %g: the difference quotient has imaginary part %.3e", h, imag(q))
		}
	}

	// The unshifted candidate jumps at 0 by 2*G(1) (G(1) = 2.6058): the shift is necessary.
	unshifted := strings.Replace(got, ")/(1-r))", "))", 1)
	if unshifted == got {
		t.Fatalf("could not build the unshifted spelling from %q", got)
	}
	jump := d523Value(t, unshifted, "x", 1e-3) - d523Value(t, unshifted, "x", -1e-3)
	if math.Abs(real(jump)-5.2115) > 0.05 {
		t.Errorf("the unshifted candidate's jump at 0 is %v, want about 5.2115", jump)
	}
}

// (3) The definite integral over [-0.6, 0.6] equals composite Simpson quadrature of the integrand
// (N = 2000, so 0 is a panel endpoint: the kink of f at 0 does not enter a panel). This compares
// the answer with the integral of f itself, not with any derivative of the answer.
func TestSecNestedRadicalD523_DefiniteIntegralByQuadrature(t *testing.T) {
	got := d523Integrate(t, d523Integrand, "x")
	// The integrand in plain float64 on (-pi/2, pi/2), where sec >= 1 and every radicand is
	// nonnegative. sec(x) - 1 = 2 sin^2(x/2)/cos(x) is used for R1 so that no cancellation enters
	// near 0. Independent of cdEval, which declines at the branch point sqrt(0) at x = 0.
	fv := func(x float64) float64 {
		c := math.Cos(x)
		sn := math.Sin(x / 2)
		r1 := math.Sqrt(2 * sn * sn / c)
		r2 := math.Sqrt(1 + 1/c)
		return math.Sqrt(r2 - r1)
	}
	simpson := func(a, b float64, n int) float64 {
		h := (b - a) / float64(n)
		s := fv(a) + fv(b)
		for i := 1; i < n; i++ {
			c := 2.0
			if i%2 == 1 {
				c = 4
			}
			s += c * fv(a+float64(i)*h)
		}
		return s * h / 3
	}
	for _, a := range []float64{0.6, 1.1, 0.25} {
		want := simpson(-a, a, 2000)
		v := d523Value(t, got, "x", complex(a, 0)) - d523Value(t, got, "x", complex(-a, 0))
		if math.Abs(real(v)-want) > 1e-8 || math.Abs(imag(v)) > 1e-8 {
			t.Errorf("F(%g) - F(%g) = %v, Simpson quadrature of the integrand gives %.12g", a, -a, v, want)
		}
	}
	// One-sided pieces too: F(a) - F(0) over [0, a] and F(0) - F(-a) over [-a, 0], so a constant
	// error confined to one side (the old behaviour) cannot cancel.
	a := 0.8
	right := simpson(0, a, 1000)
	left := simpson(-a, 0, 1000)
	if v := d523Value(t, got, "x", complex(a, 0)); math.Abs(real(v)-right) > 1e-8 {
		t.Errorf("F(%g) = %v, quadrature over [0, %g] gives %.12g", a, v, a, right)
	}
	if v := d523Value(t, got, "x", complex(-a, 0)); math.Abs(real(v)+left) > 1e-8 {
		t.Errorf("F(%g) = %v, minus the quadrature over [%g, 0] gives %.12g", -a, v, -a, -left)
	}
	// And the old string fails the same check, so the quadrature is not vacuous.
	oldVal := d523Value(t, d523OldAnswer, "x", complex(a, 0)) - d523Value(t, d523OldAnswer, "x", complex(-a, 0))
	if math.Abs(real(oldVal)-simpson(-a, a, 2000)) < 1e-3 {
		t.Errorf("the old answer should fail the quadrature check, got %v", oldVal)
	}
}

// (5) Variations the recognizer accepts. Every spelling denotes the same function, so the emitted
// answer must differentiate to the SPELLED integrand; other variable names must work (including r,
// the name of the bound root variable); and look-alikes that are different functions are declined.
func TestSecNestedRadicalD523_Variations(t *testing.T) {
	cases := []struct {
		name, integrand, variable string
	}{
		{"canonical", "sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x)))", "x"},
		{"subtraction", "sqrt(sqrt(1+sec(x))-sqrt(sec(x)-1))", "x"},
		{"sec minus one, sec plus one", "sqrt(-sqrt(sec(x)-1)+sqrt(sec(x)+1))", "x"},
		{"one over cos", "sqrt(sqrt(1+1/cos(x))-sqrt(1/cos(x)-1))", "x"},
		{"minus-one product", "sqrt(-1*sqrt(-1+sec(x))+sqrt(1+sec(x)))", "x"},
		{"variable t", "sqrt(-sqrt(-1+sec(t))+sqrt(1+sec(t)))", "t"},
		{"variable y", "sqrt(sqrt(1+sec(y))-sqrt(sec(y)-1))", "y"},
		{"variable theta", "sqrt(-sqrt(-1+sec(theta))+sqrt(1+sec(theta)))", "theta"},
		{"variable r is the bound name", "sqrt(-sqrt(-1+sec(r))+sqrt(1+sec(r)))", "r"},
		{"variable w", "sqrt(-sqrt(-1+sec(w))+sqrt(1+sec(w)))", "w"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			parsed := d523Parse(t, tc.integrand)
			direct, ok := tryIntegrateSecNestedRadicalCharlwood(parsed, tc.variable)
			if !ok {
				t.Fatalf("the route declined %q", tc.integrand)
			}
			if tc.variable == "r" && strings.Contains(direct, "Σ_{r:") {
				t.Fatalf("the bound root variable collides with the integration variable r: %q", direct)
			}
			pts := append(append([]complex128{}, d523RealPoints...), d523OffAxisPoints...)
			if w := d523Derivative(t, direct, tc.integrand, tc.variable, pts); w > 1e-9 {
				t.Fatalf("worst relative error %.3e for %q", w, direct)
			}
			// The same set of spellings through the whole pipeline: whatever route answers must be
			// right, and when the pipeline answers with a root sum the rendered verifier agrees.
			got, err := IntegrateString(tc.integrand, tc.variable)
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if strings.Contains(got, "Σ_{") {
				if w := d523Derivative(t, got, tc.integrand, tc.variable, pts); w > 1e-9 {
					t.Fatalf("pipeline answer %q: worst relative error %.3e", got, w)
				}
				if verdict := verifyRenderedRootSumNumeric(tc.integrand, d523Rendered(got), tc.variable); verdict != renderedMatch {
					t.Fatalf("verifyRenderedRootSumNumeric = %v for %q", verdict, got)
				}
			}
		})
	}

	// Different functions the recognizer must not claim (it would return the wrong antiderivative).
	for _, other := range []string{
		"sqrt(sqrt(1+sec(x))+sqrt(sec(x)-1))",     // the sum, not the difference
		"sqrt(-sqrt(-1+sec(x))+sqrt(sec(x)))",     // not 1+sec
		"sqrt(-sqrt(-1+sec(2*x))+sqrt(1+sec(x)))", // different arguments
		"sqrt(-sqrt(-1+sec(x))+sqrt(1+sec(x)))+1", // not the bare radical
		"sqrt(-sqrt(-1+csc(x))+sqrt(1+csc(x)))",   // csc, not sec
		// (-1) - sec(x) is -(1+sec x), NOT sec x - 1: the radicand of the second radical is
		// -(1+sec x), so these are different functions (review finding, Ferratica-d523).
		// The recognizer used to accept the Sub(-1, sec(x)) spelling as sec(x) - 1 and the route
		// stamped the Charlwood antiderivative onto them (worst relative error 0.67 against
		// the integrand at the d523 points, an independent cmath oracle giving f(0.4) =
		// 1.3203+0.5469i against F'(0.4) = 1.0731).
		"sqrt(sqrt(1+sec(x))-sqrt(-1-sec(x)))",
		"sqrt(-sqrt(-1-sec(x))+sqrt(1+sec(x)))",
		"sqrt(sqrt(1+sec(x))-sqrt((-1)-sec(x)))",
		"sqrt(sqrt(1+sec(x))+sqrt(-1-sec(x)))",
		"sqrt(sqrt(1+sec(x))-sqrt(-1-1/cos(x)))",
		"sqrt(sqrt(1+sec(x))-sqrt(-2-sec(x)))", // -2 - sec x
		"sqrt(sqrt(1+sec(x))-sqrt(1-sec(x)))",  // 1 - sec x = -(sec x - 1)
	} {
		if got, ok := tryIntegrateSecNestedRadicalCharlwood(d523Parse(t, other), "x"); ok {
			t.Errorf("the route must decline %q, it returned %q", other, got)
		}
	}
}

// (6) The recognizer accepts sec(x) - 1 only. (-1) - sec(x) = -(1 + sec x) is a different radicand,
// so sqrt(sqrt(1+sec x) - sqrt(-1-sec x)) is a DIFFERENT integrand (on the real line its second
// radical is i*sqrt(1+sec x)); the route used to claim it and the theorem-only certificate stamped
// the Charlwood antiderivative on it, with worst relative error 0.67 against the integrand
// (review finding, Ferratica-d523). Through the whole pipeline the look-alike must not be
// answered by the Charlwood route, nor carry its certificate.
func TestSecNestedRadicalD523_LookAlikesAreNotCertifiedByTheCharlwoodRoute(t *testing.T) {
	for _, other := range []string{
		"sqrt(sqrt(1+sec(x))-sqrt(-1-sec(x)))",
		"sqrt(-sqrt(-1-sec(x))+sqrt(1+sec(x)))",
	} {
		other := other
		t.Run(other, func(t *testing.T) {
			outcome, err := IntegrateExpr(other, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q): %v", other, err)
			}
			if outcome == nil {
				t.Fatalf("IntegrateExpr(%q) returned no outcome", other)
			}
			if outcome.Certificate != nil && outcome.Certificate.Method == "sec-nested-radical-fourth-root-rationalized" {
				t.Fatalf("the Charlwood route claimed %q: %s", other, outcome.Formatted)
			}
			if strings.Contains(outcome.Formatted, "/(1-r))") && outcome.Status == IntegrationStatusSuccess {
				t.Fatalf("the Charlwood antiderivative was returned for %q: %s", other, outcome.Formatted)
			}
		})
	}
}

// (7) The certificate explains the answer that is returned. The verification text of the
// theorem-only registration became Certificate.Verification.Details and the trace; it used to
// state the refuted eps = +1 derivation ("u=((1-t)/(1+t))^(1/4) reduces it exactly", the
// sqrt(z^2) = z step that fails for x < 0) next to the new eps*(G(u)-G(1)) answer.
func TestSecNestedRadicalD523_CertificateStatesTheCorrectDerivation(t *testing.T) {
	outcome, err := IntegrateExpr(d523Integrand, "x", nil)
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr(%q): %v %v", d523Integrand, outcome, err)
	}
	cert := outcome.Certificate
	if cert == nil || cert.Method != "sec-nested-radical-fourth-root-rationalized" || !cert.Verified {
		t.Fatalf("certificate: %#v", cert)
	}
	if cert.Verification == nil {
		t.Fatalf("no verification record: %#v", cert)
	}
	text := cert.Reason + "\n" + cert.Verification.Details
	for _, stale := range []string{
		"u=((1-t)/(1+t))^(1/4) reduces it exactly",
		"the integrand becomes 2*2^(1/4)*((1-t)/(1+t))^(1/4)/(1+t^2)",
	} {
		if strings.Contains(text, stale) {
			t.Errorf("the certificate still states the refuted derivation %q:\n%s", stale, text)
		}
	}
	for _, required := range []string{
		"eps^2=1",          // the locally constant sign that the old derivation took to be +1
		"u=f/2^(1/4)",      // the substitution actually used
		"G(1)",             // the continuity shift at x=0
		"locally constant", // why eps may be pulled out of the derivative
		"Thm 2.7.1",        // the source of the rational part
	} {
		if !strings.Contains(text, required) {
			t.Errorf("the certificate does not mention %q:\n%s", required, text)
		}
	}
}
