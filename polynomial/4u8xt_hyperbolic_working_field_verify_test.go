package polynomial

import (
	"math"
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-4u8xt: the service-level exact core integrates hyperbolic integrands by rewriting
// sinh/cosh to E = exp(u) (rewriteHyperbolicPhase). Integrate records the rewritten integrand in
// IntegrationResult.WorkingNum/WorkingDen/WorkingField, and the core's verifier must compare against
// THAT integrand: the pre-rewrite fNum/fDen carry sinh(x) as an independent symbol, so every correct
// result used to be reported as a mismatch ("Not decided" in steps mode).

var hyperbolicWorkingFieldCases = []string{
	"x*sinh(x)",
	"sinh(x)^2",
	"x*cosh(2*x)",
	"cosh(x)^3",
	"x^2*sinh(3*x)",
}

// hyperbolicNumericDerivativeMatches checks d/dx(answer) = integrand at several points by a centred
// finite difference (the answers are hyperbolic, so the points stay small enough to keep it well
// conditioned).
func hyperbolicNumericDerivativeMatches(t *testing.T, integrand, answer string) bool {
	t.Helper()
	ri, errR := parser.Parse(answer)
	ii, errI := parser.Parse(integrand)
	if errR != nil || errI != nil || ri == nil || ii == nil {
		t.Fatalf("cannot parse %q / %q: %v %v", answer, integrand, errR, errI)
	}
	const h = 1e-5
	checked := 0
	for _, x0 := range []float64{0.3, 0.8, -0.6, 1.2} {
		fp, e1 := evalNumericExprFloat64(ri, map[string]float64{"x": x0 + h})
		fm, e2 := evalNumericExprFloat64(ri, map[string]float64{"x": x0 - h})
		g, e3 := evalNumericExprFloat64(ii, map[string]float64{"x": x0})
		if e1 != nil || e2 != nil || e3 != nil {
			continue
		}
		if math.Abs((fp-fm)/(2*h)-g) > 1e-4*(1+math.Abs(g)) {
			return false
		}
		checked++
	}
	return checked >= 3
}

func hyperbolicExactCore(t *testing.T, integrand string) *integrationExactCore {
	t.Helper()
	opts := DefaultIntegrateOptions()
	opts.Verify = true
	core, err := integrateExprExactCore(integrand, "x", opts, NoOpTracer{})
	if err != nil {
		t.Fatalf("%s: exact core failed: %v", integrand, err)
	}
	if core == nil || core.Result == nil {
		t.Fatalf("%s: exact core returned no result", integrand)
	}
	return core
}

func TestHyperbolicWorkingFieldVerifyExactCore(t *testing.T) {
	for _, integrand := range hyperbolicWorkingFieldCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			core := hyperbolicExactCore(t, integrand)
			res := core.Result
			if !res.IsElementary {
				t.Fatalf("expected an elementary result, got %q", res.NonElementaryReason)
			}
			if res.WorkingNum == nil || res.WorkingDen == nil || res.WorkingField == nil {
				t.Fatalf("expected the hyperbolic rewrite to record Working* (the premise of this test)")
			}
			ver := core.Verification
			if ver == nil {
				t.Fatal("exact core produced no verification record")
			}
			if !ver.AcceptsUnskipped() || !ver.Certifies() {
				t.Fatalf("core verification must certify against the working integrand; kind=%v details=%q err=%v",
					ver.Kind(), ver.Details, ver.Error)
			}
			answer := strings.TrimSpace(FormatIntegrationResultWithMode(res, "x", AlgebraicLogDisplayExplicit))
			// The core prints in its internal tower variable (E = exp(u)); the public layer maps it
			// back through VarSubstitutions, which is what the numeric check needs too.
			if len(res.VarSubstitutions) == 0 {
				t.Fatalf("expected display substitutions for the rewritten tower variable, answer %q", answer)
			}
			for name, repl := range res.VarSubstitutions {
				answer = regexp.MustCompile(`\b`+regexp.QuoteMeta(name)+`\b`).ReplaceAllString(answer, "("+repl+")")
			}
			if !hyperbolicNumericDerivativeMatches(t, integrand, answer) {
				t.Fatalf("printed answer %q does not differentiate back to %q", answer, integrand)
			}
		})
	}
}

// A wrong candidate must still be rejected when verified against the working integrand: using
// WorkingNum/Den/Field changes WHICH integrand is compared, not how strictly.
func TestHyperbolicWorkingFieldVerifyStillRejectsWrongCandidate(t *testing.T) {
	for _, integrand := range hyperbolicWorkingFieldCases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			core := hyperbolicExactCore(t, integrand)
			res := core.Result
			if res.WorkingNum == nil || res.WorkingDen == nil || res.WorkingField == nil {
				t.Fatalf("expected Working* to be recorded")
			}
			good := VerifyIntegrationResult(res, res.WorkingNum, res.WorkingDen, res.WorkingField,
				verificationOptionsForStringResult(res))
			if !good.Certifies() {
				t.Fatalf("control: the true result must certify; kind=%v details=%q", good.Kind(), good.Details)
			}
			wrong := *res
			if res.RationalPartNum == nil || res.RationalPartNum.IsZero() {
				t.Fatalf("expected a nonzero rational part to perturb")
			}
			// Doubling the numerator doubles the rational part, whose derivative is nonzero.
			wrong.RationalPartNum = res.RationalPartNum.Add(res.RationalPartNum)
			bad := VerifyIntegrationResult(&wrong, res.WorkingNum, res.WorkingDen, res.WorkingField,
				verificationOptionsForStringResult(&wrong))
			if bad.AcceptsUnskipped() {
				t.Fatalf("a perturbed candidate was accepted: kind=%v details=%q", bad.Kind(), bad.Details)
			}
		})
	}
}

// Without a hyperbolic rewrite Working* stays nil and the pre-rewrite inputs are verified exactly as
// before.
func TestHyperbolicWorkingFieldVerifyNonRewrittenUnchanged(t *testing.T) {
	core := hyperbolicExactCore(t, "x*exp(x)")
	res := core.Result
	if !res.IsElementary {
		t.Fatalf("expected elementary, got %q", res.NonElementaryReason)
	}
	if res.WorkingNum != nil || res.WorkingDen != nil || res.WorkingField != nil {
		t.Fatalf("x*exp(x) has no rewrite; Working* must stay nil")
	}
	if ver := core.Verification; ver == nil || !ver.AcceptsUnskipped() {
		t.Fatalf("x*exp(x) must still verify unskipped; got %#v", ver)
	}
}
