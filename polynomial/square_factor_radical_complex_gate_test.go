package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// The square-factor route (sfz4) gated its sign-carried candidate F(x, sqrt(P)/(±S)) by the real-sample
// derivative check alone, which binds every parameter to a POSITIVE value. When the reduced integral's log
// part carries a constant radical of the parameters that is imaginary for every positive binding, no
// sample evaluates, the check abstains and the route declined an elementary integrand:
// (1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3) returned "Non-elementary integral" (status partial) although
// P = S^2*Q with Q quadratic. Its primitive carries sqrt(-2*a-2*b) from the residue at x = 0. The route now
// decides an abstaining sign-carried candidate by the both-sign principal-branch complex-AD certificate
// (squareFactorCarriedCandidateVerifies). The direct candidate S*sqrt(Q) is branch-local and keeps the
// real gate only.

// TestSquareFactorCarriedCandidateGate pins the gate on hand-derived answers. With y = sqrt(P)/(x+1) and
// P = (x-a)*(x+1)^2, y^2 = x-a, so for c^2 = -a
//
//	d/dx (1/c)*log((y-c)/(y+c)) = 2*y'/(y^2-c^2) = 1/(x*y) = (x+1)/(x*sqrt(P)).
//
// For a > 0 the constant c = sqrt(-a) is imaginary, so no real sample evaluates.
func TestSquareFactorCarriedCandidateGate(t *testing.T) {
	const integrand = "(x+1)/(x*sqrt((x-a)*(x+1)^2))"
	const carried = "1/sqrt(-a)*log((sqrt((x-a)*(x+1)^2)/(x+1) - sqrt(-a))/(sqrt((x-a)*(x+1)^2)/(x+1) + sqrt(-a)))"
	// The same primitive with y spelled S-locally as sqrt(x-a): exact only where sqrt((x-a)*(x+1)^2) =
	// (x+1)*sqrt(x-a) (Corless-Jeffrey 1996, Thm 5(b), p.31), so not an antiderivative on all of C.
	const branchLocal = "1/sqrt(-a)*log((sqrt(x-a) - sqrt(-a))/(sqrt(x-a) + sqrt(-a)))"
	// A parameter-free instance (a = -3, c = sqrt(3)) where the real samples DO evaluate.
	const integrandQ = "(x+1)/(x*sqrt((x+3)*(x+1)^2))"
	const carriedQ = "1/sqrt(3)*log((sqrt((x+3)*(x+1)^2)/(x+1) - sqrt(3))/(sqrt((x+3)*(x+1)^2)/(x+1) + sqrt(3)))"

	params := func(s string) []string {
		e, errs := parser.Parse(s)
		if len(errs) > 0 || e == nil {
			t.Fatalf("parse %q: %v", s, errs)
		}
		return collectFreeParams(e, "x")
	}
	tamper := func(s string) string { return "(101/100)*(" + s + ")" }

	// The premise of the fix: the real check cannot sample the parametric answer at all.
	if v := verifyAntiderivativeNumericVerdict(integrand, carried, "x", params(integrand)); v != numericDerivativeAbstain {
		t.Fatalf("real verdict on the parametric carried answer = %v, want Abstain (the case this gate exists for)", v)
	}
	if v := verifyAntiderivativeNumericVerdict(integrandQ, carriedQ, "x", nil); v != numericDerivativePass {
		t.Fatalf("real verdict on the parameter-free carried answer = %v, want Pass", v)
	}

	cases := []struct {
		name, integrand, answer string
		want                    bool
	}{
		{"parametric carried answer: real abstains, complex certifies", integrand, carried, true},
		{"parametric tamper 101/100: complex refutes", integrand, tamper(carried), false},
		{"parametric branch-local spelling: complex refutes", integrand, branchLocal, false},
		{"parameter-free carried answer: real passes", integrandQ, carriedQ, true},
		{"parameter-free tamper 101/100: real fails", integrandQ, tamper(carriedQ), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := squareFactorCarriedCandidateVerifies(tc.integrand, tc.answer, "x", params(tc.integrand)); got != tc.want {
				t.Fatalf("squareFactorCarriedCandidateVerifies(%q, %q) = %v, want %v", tc.integrand, tc.answer, got, tc.want)
			}
		})
	}
}

// squareFactorComplexGateCheckAnswer requires the answer to be the sign-carried form (it spells the
// integrand's own radical), certified by principal-branch complex AD with no confirmed Mismatch in the
// wider both-sign rendered sweep (the route's own acceptance, squareFactorCarriedCandidateVerifies), and a
// 101/100 tamper of it to be refuted. The real check is not consulted: on these rows it cannot evaluate a
// single sample.
func squareFactorComplexGateCheckAnswer(t *testing.T, integrand, radical, answer string) {
	t.Helper()
	if strings.TrimSpace(answer) == "" || strings.Contains(answer, "Non-elementary") || strings.HasPrefix(answer, "Undecided") {
		t.Fatalf("expected an elementary primitive for %q, got %q", integrand, answer)
	}
	// The original radical sqrt(P), never S·sqrt(Q): as the text the route prints, or, since the
	// exact core now answers these integrands itself (Ferratica-oc2bi) and prints P
	// expanded, as a sqrt whose radicand equals P as a polynomial.
	if !strings.Contains(answer, radical) && !squareFactorAnswerCarriesRadicand(t, answer, radical) {
		t.Fatalf("primitive for %q = %q does not carry the original radical %q", integrand, answer, radical)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("primitive for %q = %q: complex AD did not certify: %s", integrand, answer, v.Details)
	}
	if v := verifyRenderedAnswerNumeric(integrand, answer, "x"); v == renderedMismatch {
		t.Fatalf("primitive for %q = %q: the both-sign rendered sweep confirmed a Mismatch", integrand, answer)
	}
	tampered := "(101/100)*(" + answer + ")"
	if !verifyHypergeometricAnswerByComplexAD(integrand, tampered, "x").Refuted() {
		t.Fatalf("primitive for %q: the 101/100 tamper control was not refuted", integrand)
	}
}

// Route-level rows the real gate cannot sample and the complex gate decides: each declined before
// (ok=false, the real check abstained on every candidate) and now returns the sign-carried form. The
// primitives carry constant parameter radicals such as sqrt(-2*a-2*b) and sqrt(a-b) (the reproducer) or
// sqrt((a-b)^4*(a+b)/2) (the fifth power). Rows where the real samples DO evaluate, e.g.
// (1/x+x)/sqrt((x-2)*(c*x+d)^3), are unchanged and pinned end to end below.
var squareFactorComplexGateRouteCases = []string{
	"(1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3)",
	"(1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^5)",
	"(1/x+x)/sqrt((x-3)*((a-b)*x+a+b)^3)",
	"(x^2+1)/(x*sqrt((x-2)*((a-b)*x+a+b)^3))",
	"1/(x*sqrt((x-2)*((a-b)*x+a+b)^3))",
}

// squareFactorAnswerCarriesRadicand reports whether some sqrt in answer has a radicand equal, as a
// polynomial in x over the parameters, to the radicand of radical = "sqrt(P)": the same radical with
// P written differently (expanded by the exact core, factored by the route).
func squareFactorAnswerCarriesRadicand(t *testing.T, answer, radical string) bool {
	t.Helper()
	want, err := parseStandalonePoly(strings.TrimSuffix(strings.TrimPrefix(radical, "sqrt("), ")"), "x")
	if err != nil || want == nil {
		return false
	}
	parsed, errs := parser.Parse(answer)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if found || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
				if got, gerr := parseStandalonePoly(strings.TrimSpace(formatExpr(n.Args[0])), "x"); gerr == nil && got != nil &&
					got.Degree() == want.Degree() && got.Sub(want).IsZero() {
					found = true
					return
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(parsed)
	return found
}

// squareFactorComplexGateRadical returns the formatted radicand of the integrand's single sqrt, as the
// route matches it, wrapped as sqrt(...).
func squareFactorComplexGateRadical(t *testing.T, integrand string) string {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q: %v", integrand, errs)
	}
	radical := ""
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && radical == "" {
				radical = "sqrt(" + strings.TrimSpace(formatExpr(n.Args[0])) + ")"
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(parsed)
	if radical == "" {
		t.Fatalf("no sqrt in %q", integrand)
	}
	return radical
}

func init() {
	for _, integrand := range squareFactorComplexGateRouteCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-complex-gate-route", integrand), func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", integrand, errs)
			}
			got, ok := tryIntegrateSquareFactorRadicalReduction(parsed, "x", nil)
			if !ok {
				t.Fatalf("square-factor route declined %q", integrand)
			}
			squareFactorComplexGateCheckAnswer(t, integrand, squareFactorComplexGateRadical(t, integrand), got)
		})
	}
}

func TestSquareFactorRadicalRouteComplexGate(t *testing.T) {
	for _, integrand := range squareFactorComplexGateRouteCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical-complex-gate-route", integrand),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

// End-to-end rows. The reproducer printed "Non-elementary integral" (IntegrateExpr status partial,
// semantics partial_residual: the generic core declines it and so did the route); it now ships the
// sign-carried primitive. (1/x+x)/sqrt((x-2)*(c*x+d)^3) is the two-parameter control that the real gate
// already decided. The fifth-power and 1/x route rows above are answered end to end by the exact core and
// never reach the route, so they are pinned at the route level only.
var squareFactorComplexGatePipelineCases = []string{
	"(1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3)",
	"(1/x+x)/sqrt((x-2)*(c*x+d)^3)",
}

func init() {
	for _, integrand := range squareFactorComplexGatePipelineCases {
		integrand := integrand
		BLRegisterSubprocCase(blPolySubprocKey("square-factor-radical-complex-gate-pipeline", integrand), func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
			}
			squareFactorComplexGateCheckAnswer(t, integrand, squareFactorComplexGateRadical(t, integrand), got)
		})
	}
}

// The reproducer spends most of its time in the exact field certificate of the shipped answer
// (preExactExactFieldCertificate); 50 s was measured on a loaded machine, hence the LAST-RESORT hang bound.
func TestSquareFactorRadicalPipelineComplexGate(t *testing.T) {
	for _, integrand := range squareFactorComplexGatePipelineCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("square-factor-radical-complex-gate-pipeline", integrand),
				parallelLoadTimeout(300*time.Second))
		})
	}
}
