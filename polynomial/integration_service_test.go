package polynomial

import (
	"strings"
	"testing"
)

func TestIntegrateExpr_ElementarySuccess(t *testing.T) {
	outcome, err := IntegrateExpr("x^2", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected success status, got %q", outcome.Status)
	}
	if strings.TrimSpace(outcome.Formatted) != "(1/3)*x^3" {
		t.Fatalf("unexpected formatted result %q", outcome.Formatted)
	}
	if outcome.Certificate == nil || !outcome.Certificate.Verified {
		t.Fatalf("expected verified certificate, got %#v", outcome.Certificate)
	}
	switch outcome.Certificate.Engine {
	case "exact-core":
		if len(outcome.Assumptions) == 0 || outcome.Assumptions[0].Kind != "base_field" {
			t.Fatalf("expected base-field assumption, got %#v", outcome.Assumptions)
		}
		if outcome.UsedHeuristics {
			t.Fatalf("did not expect heuristic marker for exact-core plain polynomial integral: %#v", outcome)
		}
		if len(outcome.Trace) == 0 {
			t.Fatalf("expected structured trace entries for exact-core path, got %#v", outcome.Trace)
		}
		if outcome.Certificate.TraceEntries != len(outcome.Trace) {
			t.Fatalf("expected certificate trace count %d, got %d", len(outcome.Trace), outcome.Certificate.TraceEntries)
		}
	case "service-preexact-candidate":
		if outcome.Certificate.Method != "affine-rational-power-direct" {
			t.Fatalf("expected affine-power theorem method for pre-exact polynomial path, got %#v", outcome.Certificate)
		}
	default:
		t.Fatalf("expected exact-core or theorem pre-exact certificate engine, got %q", outcome.Certificate.Engine)
	}
}

func TestIntegrateExpr_RationalBaseCaseAvoidsDuplicateVerification(t *testing.T) {
	outcome, err := IntegrateExpr("1/(x^3+x+1)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected success status, got %q (%#v)", outcome.Status, outcome)
	}
	if strings.TrimSpace(outcome.Formatted) == "" || strings.TrimSpace(outcome.Formatted) == "Non-elementary integral" {
		t.Fatalf("expected formatted exact result, got %q", outcome.Formatted)
	}
	if outcome.Certificate == nil || outcome.Certificate.Engine != "exact-core" {
		t.Fatalf("expected exact-core certificate, got %#v", outcome.Certificate)
	}
	if !outcome.Certificate.Verified {
		t.Fatalf("expected verified certificate, got %#v", outcome.Certificate)
	}
	if outcome.UsedHeuristics {
		t.Fatalf("did not expect heuristic marker for neutral-formatting-only differences: %#v", outcome)
	}
}

func TestIntegrateExpr_SpecialFunctionSuccess(t *testing.T) {
	outcome, err := IntegrateExpr("sin(x)/x", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected success status, got %q", outcome.Status)
	}
	if !strings.Contains(outcome.Formatted, "Si(") {
		t.Fatalf("expected Si-based output, got %q", outcome.Formatted)
	}
	if outcome.Certificate == nil || !outcome.Certificate.Verified {
		t.Fatalf("expected verified special-function certificate, got %#v", outcome.Certificate)
	}
	if !outcome.UsedHeuristics {
		t.Fatalf("expected heuristic marker for special-function fallback")
	}
	if outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("expected certified special-function semantics, got %q", outcome.Semantics)
	}
	if len(outcome.Extensions) == 0 || outcome.Extensions[0].Type != "tan" {
		t.Fatalf("expected recorded tangent extension metadata, got %#v", outcome.Extensions)
	}
}

func TestIntegrateExpr_LiStructuredCandidate(t *testing.T) {
	outcome, err := IntegrateExpr("1/log(x)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected success status, got %q", outcome.Status)
	}
	if strings.TrimSpace(outcome.Formatted) != "li(x)" {
		t.Fatalf("expected li(x) output, got %q", outcome.Formatted)
	}
	if outcome.Certificate == nil {
		t.Fatal("expected certificate for li candidate")
	}
	if outcome.Certificate.Engine != "service-candidate" {
		t.Fatalf("expected service-candidate engine, got %q", outcome.Certificate.Engine)
	}
	if outcome.Certificate.Method != "li-phase15-structured-candidate" {
		t.Fatalf("expected li structured candidate method, got %q", outcome.Certificate.Method)
	}
	if !outcome.Certificate.Verified {
		t.Fatalf("expected verified li candidate, got %#v", outcome.Certificate)
	}
	if len(outcome.Trace) == 0 {
		t.Fatalf("expected trace entries for structured li candidate")
	}
	foundCandidateSection := false
	for _, entry := range outcome.Trace {
		if entry.Type == IntegrationTraceSectionStart && entry.Title == "Structured Special-Function Candidate" {
			foundCandidateSection = true
			break
		}
	}
	if !foundCandidateSection {
		t.Fatalf("expected structured candidate trace section, got %#v", outcome.Trace)
	}
}

func TestIntegrateExpr_PreExactRationalRootSumCandidate(t *testing.T) {
	for _, tc := range []struct {
		expr string
		sum  string
	}{
		{expr: "1/(x^5+1)", sum: "Σ_{z:z^5+1=0}"},
		{expr: "1/(x^15+1)", sum: "Σ_{z:z^15+1=0}"},
		{expr: "(x^2+1)/(x^5+1)", sum: "Σ_{z:z^5+1=0}"},
	} {
		outcome, err := IntegrateExpr(tc.expr, "x", nil)
		if err != nil {
			t.Fatalf("IntegrateExpr(%q) returned error: %v", tc.expr, err)
		}
		if outcome == nil {
			t.Fatalf("IntegrateExpr(%q) returned nil outcome", tc.expr)
		}
		if outcome.Status != IntegrationStatusSuccess {
			t.Fatalf("expected success status for %q, got %q", tc.expr, outcome.Status)
		}
		if !strings.Contains(outcome.Formatted, tc.sum) {
			t.Fatalf("expected symbolic root-sum output %q, got %q", tc.sum, outcome.Formatted)
		}
		if outcome.Certificate == nil || outcome.Certificate.Engine != "service-preexact-candidate" {
			t.Fatalf("expected preexact candidate certificate for %q, got %#v", tc.expr, outcome.Certificate)
		}
		if outcome.Certificate.Method != "rational-root-sum-xn-plus-1" {
			t.Fatalf("expected rational-root-sum-xn-plus-1 method for %q, got %#v", tc.expr, outcome.Certificate)
		}
		if !outcome.Certificate.Verified {
			t.Fatalf("expected theorem-backed verified certificate for %q, got %#v", tc.expr, outcome.Certificate)
		}
	}
}

func TestIntegrateExpr_PreExactElementaryCandidates(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantMethod string
	}{
		{name: "ChainRuleLogSquare", expr: "1/(x*(1+log(x)^2))", wantToken: "arctan(log(x))", wantMethod: "primitive-log-square"},
		{name: "QuadraticChainLog", expr: "log(x)/(x*(1+log(x)^2))", wantToken: "log(1 + log(x)^2)", wantMethod: "quadratic-chain-log"},
		{name: "ArctanLogChainRule", expr: "arctan(log(x))/x", wantToken: "(log(x))*arctan(log(x))", wantMethod: "chain-rule"},
		{name: "ArcUnitDenominatorChain", expr: "1/(x+sqrt(1-x^2))", wantToken: "arcsin(x)", wantMethod: "arc-unit-denominator-chain"},
		{name: "DependentLogAffine", expr: "1/(x*log(x)*log(2*x))", wantToken: "log(log(x)/log(2*x))", wantMethod: "dependent-log-affine"},
		{name: "Degree6RealBinomialRational", expr: "1/(x^6+1)", wantToken: "arctan(", wantMethod: "degree6-real-binomial-rational"},
		{name: "LCMRadicalBaseVar", expr: "1/(sqrt(x)+x^(1/3))", wantToken: "log(", wantMethod: "lcm-radical-basevar"},
		{name: "LCMRadicalBaseVarRootSumBackSubstitution", expr: "x/(1+x^(1/2)+x^(1/3)+x^(1/4))", wantToken: "Σ_{", wantMethod: "lcm-radical-basevar"},
		{name: "LCMRadicalBaseVarHighDegreeSquarefree", expr: "x/(1+x^(1/2)+x^(1/3)+x^(1/4)+x^6)", wantToken: "Σ_{", wantMethod: "lcm-radical-basevar"},
		{name: "CubeRootBaseVarRational", expr: "1/(1+x^(2/3))", wantToken: "arctan(cbrt(x))", wantMethod: "lcm-radical-basevar"},
		{name: "ChebyshevElementary", expr: "x^2*(1+x^3)^(1/4)", wantToken: "(1 + x^3)^(5/4)", wantMethod: "chebyshev-differential-binomial"},
		{name: "ChebyshevHypergeometric", expr: "x*(1+x^3)^(1/4)", wantToken: "Hypergeometric2F1(", wantMethod: "chebyshev-differential-binomial"},
		{name: "ChebyshevIncompleteBetaN1", expr: "x^(1/15)*(1-x)^(1/20)", wantToken: "IncompleteBeta(", wantMethod: "chebyshev-differential-binomial"},
		// Ferratica-23vv changed this expectation. It used to pin the Chebyshev route's
		// (2/3)*log((sqrt(1 + x^(3/2))/x^(3/4) + 1)/(sqrt(1 + x^(3/2))/x^(3/4) - 1)); principal-branch
		// complex AD refutes that string off the real axis (relative error 2 at x = -1.2 - 3i, found
		// by the acceptance gate's refuter and independently by a Python cmath central-difference
		// oracle), because it splits the radical sqrt(x^2 + sqrt(x)) into factors that are not
		// branch-equal on C. The route that ships now returns the atanh form
		// (4/3)*atanh(x/sqrt(x^2 + sqrt(x))), which checks out at all 22 off-axis samples.
		{name: "ChebyshevRationalExponentReduction", expr: "1/sqrt(x^2+sqrt(x))", wantToken: "atanh(", wantMethod: "nested-radical-inverse-pullback"},
		{name: "AffineConstPower", expr: "x^sqrt(2)", wantToken: "exp(", wantMethod: "affine-constant-power"},
		{name: "RationalRootSumHighDegree", expr: "1/(x^300+1)", wantToken: "Σ_{z:z^300+1=0}", wantMethod: "rational-root-sum-xn-plus-1"},
		{name: "ArcsinOfSqrt", expr: "arcsin(sqrt(x))", wantToken: "arcsin", wantMethod: "arcsin-of-sqrt"},
		{name: "SqrtOneMinusX2Arcsin", expr: "sqrt(1-x^2)*arcsin(x)", wantToken: "arcsin(x)^2", wantMethod: "sqrt-one-minus-x2-arcsin-ibp"},
		{name: "ArctanSqrtConstMinusX2", expr: "arctan(sqrt(1-x^2))", wantToken: "arctan(", wantMethod: "arctan-sqrt-const-minus-x2"},
		{name: "SqrtArctanIBP", expr: "sqrt(x)*arctan(x)", wantToken: "arctan(", wantMethod: "sqrt-arctan-ibp"},
		{name: "ShiftedSinRatio", expr: "sin(129*x)/sin(129*x+3)", wantToken: "cos(3)", wantMethod: "shifted-sin-ratio-direct"},
		{name: "TanOverAffinePlusTan", expr: "tan(x)/(1+tan(x))", wantToken: "log(cos(x) + sin(x))", wantMethod: "tan-over-affine-plus-tan"},
		{name: "NestedRadicalChain", expr: "x/sqrt(1+sqrt(x^2+1))", wantToken: "(1 + sqrt(x^2 + 1))^(3/2)", wantMethod: "nested-radical-chain-k52b"},
		{name: "NestedRadicalOnePlusSqrtMonomial", expr: "x/sqrt(sqrt(x)+1)", wantToken: "sqrt(1 + sqrt(x))^7", wantMethod: "nested-radical-one-plus-sqrt-monomial"},
		{name: "NestedRadicalMonomial", expr: "x/sqrt(x + sqrt(x))", wantToken: "arcsinh", wantMethod: "nested-radical-monomial-k52b"},
		{name: "NestedRadicalPolynomial", expr: "(x+1)/sqrt(x + sqrt(x))", wantToken: "arcsinh", wantMethod: "nested-radical-polynomial-k52b"},
		{name: "NestedRadicalTimesSqrt", expr: "x*sqrt(x + sqrt(x))", wantToken: "arcsinh", wantMethod: "nested-radical-times-sqrt-k52b"},
		{name: "NestedRadical", expr: "1/sqrt(x + sqrt(x))", wantToken: "arcsinh", wantMethod: "nested-radical-k52b"},
		{name: "NestedRadicalQuartic", expr: "1/sqrt(x^2 + sqrt(x^4+1))", wantToken: "arctanh(", wantMethod: "nested-radical-quartic-k52b"},
		{name: "ShiftedNestedRadicalChain", expr: "1/sqrt(x+sqrt(x+1))", wantToken: "log(2*sqrt", wantMethod: "shifted-nested-radical-chain"},
		{name: "ShiftedNestedRadicalChainLift", expr: "x/sqrt(x^2+sqrt(x^2+1))", wantToken: "sqrt(x^2 + sqrt(x^2 + 1))", wantMethod: "shifted-nested-radical-chain"},
		{name: "ShiftedNestedRadicalAffine", expr: "x/sqrt(x+sqrt(x+1))", wantToken: "sqrt(x+sqrt(x+1))", wantMethod: "shifted-nested-radical-affine"},
		{name: "ShiftedNestedRadicalSqrt", expr: "sqrt(x+sqrt(x+1))", wantToken: "sqrt(x+sqrt(x+1))", wantMethod: "shifted-nested-radical-sqrt"},
		{name: "NestedRadicalQuotientRationalized", expr: "sqrt(1+x)/(x+sqrt(1+sqrt(1+x)))", wantToken: "sqrt(5)", wantMethod: "nested-radical-quotient-rationalized"},
		{name: "ShiftedNestedRadicalPoleReduction", expr: "sqrt(x+sqrt(1+x))/x^2", wantToken: "atanh(", wantMethod: "shifted-nested-radical-pole-reduction"},
		{name: "ReciprocalShiftedNestedRadicalPoleReduction", expr: "sqrt(1/x+sqrt(1+1/x))", wantToken: "x*sqrt", wantMethod: "reciprocal-shifted-nested-radical-pole-reduction"},
		{name: "ErfcLinear", expr: "erfc(x)", wantToken: "erfc(", wantMethod: "erf-erfc-linear"},
		{name: "PureTrigWeierstrassDirect", expr: "1/(1+sin(x)^3)", wantToken: "log(", wantMethod: "pure-trig-weierstrass-direct"},
		{name: "Sin6EvenPowerReduction", expr: "sin(x)^6", wantToken: "x", wantMethod: "trig-even-power-reduction"},
		{name: "Cos6EvenPowerReduction", expr: "cos(x)^6", wantToken: "x", wantMethod: "trig-even-power-reduction"},
		{name: "Tan4EvenPowerReduction", expr: "tan(x)^4", wantToken: "tan(", wantMethod: "trig-even-power-reduction"},
		{name: "Tan6EvenPowerReduction", expr: "tan(x)^6", wantToken: "tan(", wantMethod: "trig-even-power-reduction"},
		{name: "TrigOddPowerProduct", expr: "sin(x)^5*cos(x)^7", wantToken: "cos(x)^12", wantMethod: "trig-odd-power-product"},
		{name: "HyperbolicSqrtPowerDerivative", expr: "sinh(x)*sqrt(cosh(x))", wantToken: "cosh(x)", wantMethod: "sqrt-power-derivative"},
		{name: "HyperbolicSqrtLogDerivative", expr: "cosh(x)/sqrt(sinh(x))", wantToken: "sqrt(sinh(x))", wantMethod: "sqrt-log-derivative"},
		{name: "HyperbolicOddPowerProductCosh", expr: "sinh(x)^3*cosh(x)^2", wantToken: "cosh(x)^5", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicOddPowerProductSinh", expr: "sinh(x)^2*cosh(x)^3", wantToken: "sinh(x)^5", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicOddPureSinh", expr: "sinh(x)^5", wantToken: "cosh(x)^5", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicOddPureCosh", expr: "cosh(x)^5", wantToken: "sinh(x)^5", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicDoubleAngleOddFamily", expr: "sinh(x)^2*cosh(x)^2*sinh(2*x)", wantToken: "cosh(x)^6", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicReciprocalCoshEven", expr: "1/cosh(x)^4", wantToken: "tanh(x)^3", wantMethod: "hyperbolic-elementary-specials"},
		{name: "HyperbolicReciprocalSinhOdd", expr: "1/sinh(x)^3", wantToken: "cosh(x)/sinh(x)^2", wantMethod: "hyperbolic-elementary-specials"},
		{name: "ExpTimesHyperbolic", expr: "exp(x)*sinh(x)", wantToken: "exp(2*x)", wantMethod: "exp-times-hyperbolic"},
		{name: "ExpOfArcsinChain", expr: "exp(arcsin(x))", wantToken: "sqrt(1 - x^2)", wantMethod: "exp-of-arcsin-chain"},
		{name: "LinearTimesTrigIBP", expr: "x*cos(x)", wantToken: "x*sin(x)", wantMethod: "linear-times-trig-ibp"},
		{name: "LogTimesTrigSiCi", expr: "sin(x)*log(x)", wantToken: "Ci(", wantMethod: "log-times-trig-sici"},
		{name: "LogTimesDerivative", expr: "log(cos(x))*sin(x)", wantToken: "log(cos(x))", wantMethod: "log-times-derivative"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected success outcome, got %#v (err=%v)", outcome, err)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || (outcome.Certificate.Method != tc.wantMethod &&
				!((tc.name == "ChebyshevElementary" || tc.name == "HyperbolicSqrtLogDerivative") &&
					outcome.Certificate.Method == "rational-power-derivative")) {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
		})
	}
}

func TestIntegrateExpr_TrigEdgeFamilies_NoArtifacts(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
	}{
		{name: "TripleCosProduct", expr: "cos(x)*cos(2*x)*cos(3*x)", wantToken: "sin("},
		{name: "Sin6PowerReduction", expr: "sin(x)^6", wantToken: "x"},
		{name: "Cos6PowerReduction", expr: "cos(x)^6", wantToken: "x"},
		{name: "Tan4PowerReduction", expr: "tan(x)^4", wantToken: "x"},
		{name: "Tan6PowerReduction", expr: "tan(x)^6", wantToken: "x"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr(%q) returned error: %v", tc.expr, err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected success outcome for %q, got %#v", tc.expr, outcome)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output for %q, got %q", tc.wantToken, tc.expr, outcome.Formatted)
			}
			if strings.Contains(outcome.Formatted, "arctan(tan(") {
				t.Fatalf("unexpected half-angle arctan artifact for %q: %q", tc.expr, outcome.Formatted)
			}
			ver := VerifyByDifferentiation(tc.expr, outcome.Formatted, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q: %#v", tc.expr, ver)
			}
		})
	}
}

func TestIntegrateExpr_PreExactNonElementaryCandidates(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantMethod string
	}{
		{name: "NestedExpTower", expr: "exp(exp(exp(x)))", wantMethod: "hyperexp-nested-exp-tower-non-elementary"},
		{name: "NestedExpTowerAffine", expr: "5*exp(exp(exp(2*x+1)))", wantMethod: "hyperexp-nested-exp-tower-non-elementary"},
		{name: "ExpOfExp", expr: "exp(exp(x))", wantMethod: "hyperexp-exp-of-exp-non-elementary"},
		{name: "AffineTimesExpOfAffineExp", expr: "3*exp((2*x+1)*exp(5*x-3))", wantMethod: "hyperexp-affine-times-exp-of-affine-exp-non-elementary"},
		{name: "TrigReciprocalNonconstantResidue", expr: "log(x)/sin(x)", wantMethod: "trig-reciprocal-nonconstant-residue"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusNonElementary {
				t.Fatalf("expected non-elementary outcome, got %#v (err=%v)", outcome, err)
			}
			if strings.TrimSpace(outcome.Formatted) != "Non-elementary integral" {
				t.Fatalf("expected canonical non-elementary string, got %q", outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
			if outcome.Certificate.Engine != "service-preexact-candidate" {
				t.Fatalf("expected pre-exact certificate engine, got %#v", outcome.Certificate)
			}
			if outcome.Certificate.Reason == "" {
				t.Fatalf("expected theorem-backed reason, got %#v", outcome.Certificate)
			}
		})
	}
}

func TestIntegrateExpr_StructuredSpecialCandidates_EiErfSiCi(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantEngine string
		wantMethod string
	}{
		{name: "Ei", expr: "exp(-x)/x", wantToken: "Ei(", wantEngine: "service-preexact-candidate", wantMethod: "hyperexp-rational-linear-pole-ei"},
		{name: "Erf", expr: "exp(-x^2)", wantToken: "erf(", wantEngine: "service-candidate", wantMethod: "erf-phase4-structured-candidate"},
		{name: "Si", expr: "sin(x)/x", wantToken: "Si(", wantEngine: "service-preexact-candidate", wantMethod: "sici-phase5-direct"},
		{name: "LogTimesSin", expr: "sin(x)*log(x)", wantToken: "Ci(", wantEngine: "service-preexact-candidate", wantMethod: "log-times-trig-sici"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil {
				t.Fatal("IntegrateExpr returned nil outcome")
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected success status, got %q", outcome.Status)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Engine != tc.wantEngine {
				t.Fatalf("expected %s certificate, got %#v", tc.wantEngine, outcome.Certificate)
			}
			if outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
			if !outcome.Certificate.Verified {
				t.Fatalf("expected verified service candidate, got %#v", outcome.Certificate)
			}
		})
	}
}

func TestIntegrateExpr_PreExactSpecialCandidates_Slater1F1(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantMethod string
		// wantCertified: Ferratica-x6img. Answers of the form C*x^(m+1)/(m+1)*Hypergeometric1F1(a, a+1, w)
		// are certified exactly by the Kummer M rule; the Whittaker M answer has no exact verifier.
		wantCertified bool
	}{
		{name: "QuadraticExponential", expr: "exp(x^2)", wantToken: "Hypergeometric1F1(", wantMethod: "slater-1f1-quadratic-exp", wantCertified: true},
		{name: "AffineQuadraticExponential", expr: "2*exp(3*x^2+2*x+5)", wantToken: "Hypergeometric1F1(", wantMethod: "slater-1f1-quadratic-exp"},
		{name: "WhittakerMMonomialExpPower", expr: "exp(x^3)", wantToken: "WhittakerM(", wantMethod: "whittakerm-phase18-monomial-exp-power"},
		{name: "MonomialExpPower", expr: "x*exp(x^3)", wantToken: "Hypergeometric1F1(", wantMethod: "slater-1f1-monomial-exp-power", wantCertified: true},
		{name: "ScaledMonomialExpPower", expr: "3*x^2*exp(5*x^4)", wantToken: "Hypergeometric1F1(", wantMethod: "slater-1f1-monomial-exp-power", wantCertified: true},
		{name: "NegativeHalfPowerMonomialExpPower", expr: "exp(x)/sqrt(x)", wantToken: "Hypergeometric1F1(", wantMethod: "slater-1f1-monomial-exp-power", wantCertified: true},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
			if outcome.Certificate.Engine != "service-preexact-candidate" {
				t.Fatalf("expected preexact candidate engine, got %#v", outcome.Certificate)
			}
			// THE HONEST LABEL (Ferratica-x3lna, Ferratica-b6rkh, Ferratica-x6img).
			// These routes used to be reported Verified because VerifyByDifferentiation spelled its
			// real-axis finite-difference agreement "verified"; the field comparison cannot build a 1F1
			// or a Whittaker M, so that sample was the only evidence, and x3lna/b6rkh relabelled the
			// answers elementary_pending_review with Verified=false (a sampled agreement is not a
			// certificate). x6img then added an EXACT verifier for the Kummer M family
			// C*x^(m+1)/(m+1)*Hypergeometric1F1(a, a+1, w): by DLMF 13.2.2/13.3.17/13.6.1,
			// z*M'(a,a+1,z) = a*(e^z - M(a,a+1,z)), so D(M(a,a+1,w)) is checked in closed form. Those
			// cases (wantCertified) are now genuinely certified. The Whittaker M route has no exact
			// verifier and keeps the pending-review label. A wrong route text would still fail either
			// way: the verifier would refute it and the route would decline.
			ver := outcome.Certificate.Verification
			if ver == nil || ver.Refuted() || !ver.AcceptsUnskipped() {
				t.Fatalf("the record must accept the answer without refuting it, got %#v", ver)
			}
			if tc.wantCertified {
				if !outcome.Certificate.Verified || !ver.Certifies() {
					t.Fatalf("a Kummer M answer must be certified exactly, got %#v", outcome.Certificate)
				}
				if outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction || ver.Kind() != VerdictVerified {
					t.Fatalf("expected certified special function / verified, got verdict %v and semantics %v", ver.Kind(), outcome.Semantics)
				}
				if !strings.HasPrefix(ver.Details, "✓ verified exactly: D(M(a,a+1,w))") {
					t.Fatalf("expected the Kummer M exact verifier record, got %q", ver.Details)
				}
				return
			}
			// The route's own numeric agreement never certifies. The final branch-aware complex-AD check of a
			// pending special-function answer can (Ferratica-ksb37): then the outcome carries THAT
			// record and says so, and otherwise the label is the special-function pending one.
			if outcome.Certificate.Verified || ver.Certifies() {
				if !certifiedByFinalComplexADKsb37(outcome) {
					t.Fatalf("a numeric-only agreement must not be labelled verified, got %#v", outcome.Certificate)
				}
				return
			}
			if !ver.Unreviewed() || outcome.Semantics != IntegrationSemanticSpecialFunctionPendingReview {
				t.Fatalf("expected the pending-review label, got verdict %v and semantics %v", ver.Kind(), outcome.Semantics)
			}
			if k := ver.Kind(); k != VerdictRouteRecomputation && k != VerdictNumericallyConsistent {
				t.Fatalf("expected a route-recomputation or numerically-consistent record, got %v", k)
			}
		})
	}
}

func TestIntegrateExpr_Slater1F1DoesNotOverrideErfPath(t *testing.T) {
	outcome, err := IntegrateExpr("exp(-x^2)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil || outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
	}
	if !strings.Contains(outcome.Formatted, "erf(") {
		t.Fatalf("expected erf-based output, got %q", outcome.Formatted)
	}
	if outcome.Certificate == nil || outcome.Certificate.Method != "erf-phase4-structured-candidate" {
		t.Fatalf("expected erf structured candidate, got %#v", outcome.Certificate)
	}
}

func TestIntegrateExpr_SlaterCandidatesDoNotOverrideElementaryExpPowerFamilies(t *testing.T) {
	testCases := []string{
		"x*exp(x)",
		"x^2*exp(x)",
		"x*exp(x^2)",
		"x^3*exp(x^2)",
		"exp(x)",
	}

	for _, expr := range testCases {
		t.Run(expr, func(t *testing.T) {
			outcome, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
			}
			if strings.Contains(outcome.Formatted, "Hypergeometric1F1(") || strings.Contains(outcome.Formatted, "WhittakerM(") {
				t.Fatalf("expected elementary exp-family output, got %q", outcome.Formatted)
			}
		})
	}
}

func TestIntegrateExpr_StructuredSpecialCandidates_Elliptic(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantMethod string
	}{
		{name: "EllipticF", expr: "1/sqrt(1-x^4)", wantToken: "EllipticF(", wantMethod: "ellipticf-phase6-structured-candidate"},
		{name: "EllipticE", expr: "sqrt(1 - 1/2*sin(x)^2)", wantToken: "EllipticE(", wantMethod: "elliptice-phase11-structured-candidate"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
		})
	}
}

func TestIntegrateExpr_StructuredSpecialCandidates_PolylogOscillatoryFamilies(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantMethod string
	}{
		{name: "Li2", expr: "log(1-x)/x", wantToken: "Li_2(", wantMethod: "li2-phase7-structured-candidate"},
		{name: "Fresnel", expr: "sin(x^2)", wantToken: "FresnelS(", wantMethod: "fresnel-phase9-structured-candidate"},
		// No Clausen row: the structured Clausen candidate is right only where its log's argument is positive,
		// so it declines every integrand it matches on the real line (Ferratica-lowhx,
		// clausen_principal_branch_lowhx_test.go).
		{name: "Ti2", expr: "arctan(x)/x", wantToken: "Ti_2(", wantMethod: "ti2-phase14-structured-candidate"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.name == "Fresnel" {
				// sin(x^2) is answered first by the pre-exact trig-power-sici-fresnel route
				// (Ferratica-mdz9k, checked below); switch it off here so this test keeps
				// exercising the post-core phase-9 candidate.
				saved := disabledSubstitutionRoutes
				disabledSubstitutionRoutes = map[string]bool{"trig-power-sici-fresnel": true}
				defer func() { disabledSubstitutionRoutes = saved }()
			}
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
		})
	}
	// With every route on, the pre-exact Fresnel route answers sin(x^2), certified.
	outcome, err := IntegrateExpr("sin(x^2)", "x", nil)
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess ||
		!strings.Contains(outcome.Formatted, "FresnelS(") || outcome.Certificate == nil || !outcome.Certificate.Verified {
		t.Fatalf("sin(x^2) with the pre-exact Fresnel route: %#v (err=%v)", outcome, err)
	}
}

func TestIntegrateExpr_StructuredSpecialCandidates_GammaAndBetaFamilies(t *testing.T) {
	testCases := []struct {
		name       string
		expr       string
		wantToken  string
		wantMethod string
	}{
		{name: "GammaInc", expr: "exp(-x)*x^(-2/3)", wantToken: "GammaInc(", wantMethod: "whittakerw-phase18-structured-candidate"},
		{name: "GammaIncShifted", expr: "exp(-(x+1))*(x+1)^(a-1)", wantToken: "GammaInc(", wantMethod: "whittakerw-phase18-structured-candidate"},
		{name: "IncompleteBeta", expr: "x^(-1/2)*(1-x)^(-1/3)", wantToken: "IncompleteBeta(", wantMethod: "chebyshev-differential-binomial"},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr returned error: %v", err)
			}
			if outcome == nil || outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("expected successful outcome, got %#v (err=%v)", outcome, err)
			}
			if !strings.Contains(outcome.Formatted, tc.wantToken) {
				t.Fatalf("expected %q in formatted output, got %q", tc.wantToken, outcome.Formatted)
			}
			if outcome.Certificate == nil || outcome.Certificate.Method != tc.wantMethod {
				t.Fatalf("expected method %q, got %#v", tc.wantMethod, outcome.Certificate)
			}
		})
	}
}

func TestIntegrateExpr_AllowHeuristicsFalseLeavesExactStatus(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.AllowHeuristics = false

	outcome, err := IntegrateExpr("sin(x)/x", "x", opts)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	if outcome.Status != IntegrationStatusUnsupported {
		t.Fatalf("expected unsupported exact-only status, got %q", outcome.Status)
	}
	if outcome.Formatted != "Non-elementary integral" {
		t.Fatalf("expected exact-only formatted placeholder, got %q", outcome.Formatted)
	}
	if outcome.UsedHeuristics {
		t.Fatalf("heuristics should be disabled, got %#v", outcome)
	}
}

// The post-failure fallback chain of integrateExprPipeline labels every answer UsedHeuristics, so
// with heuristics off none of it runs: each of these special-function integrands keeps the exact
// core's status (f3afbf6bd's partial-fractions route had answered the Si/Ci rows, derivative-divides
// the li row). With heuristics on the same integrands are answered.
func TestIntegrateExpr_AllowHeuristicsFalseSkipsPostFailureFallbacks(t *testing.T) {
	for _, expr := range []string{"sin(x)/x", "cos(x)/x", "sin(2*x+1)/x", "cos(x)/x^2", "1/log(x)"} {
		t.Run(expr, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.AllowHeuristics = false
			off, err := IntegrateExpr(expr, "x", opts)
			if err != nil || off == nil {
				t.Fatalf("heuristics off: outcome %v, err %v", off, err)
			}
			if off.UsedHeuristics || off.Status == IntegrationStatusSuccess {
				t.Fatalf("heuristics off: status %q, UsedHeuristics %v, method %v: %q",
					off.Status, off.UsedHeuristics, off.Certificate, off.Formatted)
			}
			on, err := IntegrateExpr(expr, "x", DefaultIntegrateOptions())
			if err != nil || on == nil || on.Status != IntegrationStatusSuccess {
				t.Fatalf("heuristics on: outcome %v, err %v", on, err)
			}
		})
	}
}

func TestIntegrateExpr_RecordsParameterAssumption(t *testing.T) {
	outcome, err := IntegrateExpr("exp(a*x)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if outcome == nil {
		t.Fatal("IntegrateExpr returned nil outcome")
	}
	found := false
	for _, asm := range outcome.Assumptions {
		if asm.Kind == "parameters" && strings.Contains(asm.Text, "D(a) = 0") {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("expected parameter assumption for a, got %#v", outcome.Assumptions)
	}
}

func TestIntegrateExpr_CollectTraceOptionFalse(t *testing.T) {
	opts := DefaultIntegrateOptions()
	opts.CollectTrace = false
	outcome, err := IntegrateExpr("x^2", "x", opts)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	if len(outcome.Trace) != 0 {
		t.Fatalf("expected no structured trace, got %#v", outcome.Trace)
	}
	if outcome.Certificate == nil || outcome.Certificate.TraceEntries != 0 {
		t.Fatalf("expected zero certificate trace count, got %#v", outcome.Certificate)
	}
}

func TestClassifyIntegrationOutcome_NonElementary(t *testing.T) {
	outcome := &IntegrationOutcome{
		ExactResult: &IntegrationResult{
			RationalPartNum:   NewPolyOverFieldZero(),
			RationalPartDen:   NewPolyOverFieldConst(rationalOne),
			IsElementary:      false,
			NonElementaryPart: NewRationalFunc(polyOne, polyOne),
		},
	}
	if got := classifyIntegrationOutcome(outcome); got != IntegrationStatusNonElementary {
		t.Fatalf("expected non-elementary status, got %q", got)
	}
	if got := classifyIntegrationOutcomeSemantics(outcome); got != IntegrationSemanticProvedNonElementary {
		t.Fatalf("expected proved non-elementary semantics, got %q", got)
	}
}

func TestClassifyIntegrationOutcome_Partial(t *testing.T) {
	outcome := &IntegrationOutcome{
		ExactResult: &IntegrationResult{
			RationalPartNum:   NewPolyOverFieldConst(rationalOne),
			RationalPartDen:   NewPolyOverFieldConst(rationalOne),
			IsElementary:      false,
			NonElementaryPart: NewRationalFunc(polyOne, polyOne),
		},
		Residuals: []IntegrationResidual{{
			Expr:     "1/x",
			Variable: "x",
			Reason:   "synthetic residual",
		}},
	}
	if got := classifyIntegrationOutcome(outcome); got != IntegrationStatusPartial {
		t.Fatalf("expected partial status, got %q", got)
	}
	if got := classifyIntegrationOutcomeSemantics(outcome); got != IntegrationSemanticPartialResidual {
		t.Fatalf("expected partial residual semantics, got %q", got)
	}
}

func TestClassifyIntegrationOutcome_CertifiedSpecialFunction(t *testing.T) {
	outcome := &IntegrationOutcome{
		Status:    IntegrationStatusSuccess,
		Formatted: "Si(x)",
		Certificate: &IntegrationCertificate{
			Verified: true,
			Verification: &VerificationResult{
				Valid: true,
			},
		},
	}
	if got := classifyIntegrationOutcomeSemantics(outcome); got != IntegrationSemanticCertifiedSpecialFunction {
		t.Fatalf("expected certified special-function semantics, got %q", got)
	}
}

func TestClassifyIntegrationOutcome_UnsupportedSpecialFunction(t *testing.T) {
	outcome := &IntegrationOutcome{
		Status:    IntegrationStatusUnsupported,
		Formatted: "Hypergeometric1F1(1/2,3/2,x^2)",
	}
	if got := classifyIntegrationOutcomeSemantics(outcome); got != IntegrationSemanticUnsupportedSpecialFunction {
		t.Fatalf("expected unsupported special-function semantics, got %q", got)
	}
}

func TestIntegrateString_WrapsIntegrateExpr(t *testing.T) {
	outcome, err := IntegrateExpr("log(x)/(1+x^2)", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	got, err := IntegrateString("log(x)/(1+x^2)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if got != outcome.Formatted {
		t.Fatalf("expected IntegrateString to return %q, got %q", outcome.Formatted, got)
	}
}

func TestIntegrateStringWithParams_WrapsIntegrateExpr(t *testing.T) {
	params := []string{"a"}
	outcome, err := IntegrateExpr("exp(a*x)", "x", &IntegrateOptions{
		Params:          params,
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
	})
	if err != nil {
		t.Fatalf("IntegrateExpr returned error: %v", err)
	}
	got, err := IntegrateStringWithParams("exp(a*x)", "x", params)
	if err != nil {
		t.Fatalf("IntegrateStringWithParams returned error: %v", err)
	}
	if got != outcome.Formatted {
		t.Fatalf("expected IntegrateStringWithParams to return %q, got %q", outcome.Formatted, got)
	}
}

func TestIntegrateStringWithVerification_UsesServiceVerification(t *testing.T) {
	got, err := IntegrateStringWithVerification("sin(x)/x", "x", nil)
	if err != nil {
		t.Fatalf("IntegrateStringWithVerification returned error: %v", err)
	}
	if !strings.Contains(got, "Si(") {
		t.Fatalf("expected verified Si output, got %q", got)
	}
}

// TestIntegrateStringWithVerification_PrintsThePublicText pins the Codex finding on PR #235: the
// verification overload prints what IntegrateString prints, so a decline reads as
// UndecidedIntegralText and only a proved verdict as "Non-elementary integral".
func TestIntegrateStringWithVerification_PrintsThePublicText(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"erf(FresnelC(x))", UndecidedIntegralText}, // a decline
		{"x^x", "Non-elementary integral"},          // proved by the decided hyperexponential Risch DE
	} {
		plain, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("%s: IntegrateString: %v", tc.expr, err)
		}
		verified, err := IntegrateStringWithVerification(tc.expr, "x", nil)
		if err != nil {
			t.Fatalf("%s: IntegrateStringWithVerification: %v", tc.expr, err)
		}
		if strings.TrimSpace(plain) != tc.want || strings.TrimSpace(verified) != tc.want {
			t.Fatalf("%s: IntegrateString %q, IntegrateStringWithVerification %q, want both %q", tc.expr, plain, verified, tc.want)
		}
	}
}

func TestIntegrateString_WrapsStructuredLiCandidate(t *testing.T) {
	got, err := IntegrateString("1/log(x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if got != "li(x)" {
		t.Fatalf("expected li(x), got %q", got)
	}
}
