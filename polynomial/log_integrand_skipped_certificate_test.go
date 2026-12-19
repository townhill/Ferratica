package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// log(x+sqrt(x^2+1)) shipped the correct x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1) with Semantics
// "unsupported": the string re-verification after the exact algebraic core is skipped for a sqrt/log
// answer (skipHeuristicVerificationAfterExactAlgebraicCore), and certifySkippedAnswerExactly could not
// upgrade the skip because the exact field certificate refused every integrand with a log call. The
// certificate now admits log, ln and asinh in the integrand on that path
// (preExactExactFieldCertificateWith).

const logIntegrandUpgradeReason = "skipped verification replaced by an exact field certificate"

func TestLogIntegrandSkippedAnswerIsCertified(t *testing.T) {
	cases := []struct{ expr, formatted string }{
		{"log(x+sqrt(x^2+1))", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"ln(x+sqrt(x^2+1))", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"asinh(x)", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"log(x+sqrt(x^2-1))", "x*log(x + sqrt(x^2 - 1)) - sqrt(x^2 - 1)"},
		{"log(2*x+sqrt(4*x^2+3))", "x*log(2*x + sqrt(4*x^2 + 3)) - (1/2)*sqrt(4*x^2 + 3)"},
		{"log(x+sqrt(x^2+a))", "x*log(x + sqrt(x^2 + a)) - sqrt(x^2 + a)"},
	}
	for _, c := range cases {
		text, note, o, err := IntegrateStringWithRenderModeOutcome(c.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText)
		if err != nil || o == nil {
			t.Errorf("%s: %v", c.expr, err)
			continue
		}
		if text != c.formatted {
			t.Errorf("%s: shipped answer changed:\n got  %s\n want %s", c.expr, text, c.formatted)
		}
		if note != "" {
			t.Errorf("%s: unexpected note %q", c.expr, note)
		}
		if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary ||
			o.Certificate == nil || !o.Certificate.Verified || !o.Certificate.Verification.Certifies() {
			t.Errorf("%s: status=%v semantics=%v certificate=%+v", c.expr, o.Status, o.Semantics, o.Certificate)
			continue
		}
		// The answer must have come through the skipped-answer upgrade: without the algebraic core
		// linked, another route answers and this test would say nothing about the fix.
		if !strings.Contains(o.Certificate.Reason, logIntegrandUpgradeReason) {
			t.Errorf("%s: not certified by the skipped-answer upgrade: %q", c.expr, o.Certificate.Reason)
		}
	}
}

// The same family with the answers the engine prints in other spellings: certified, by whichever route.
func TestLogIntegrandSkippedAnswerVariations(t *testing.T) {
	for _, e := range []string{"x*log(x+sqrt(x^2+1))", "log(sqrt(x+1)+sqrt(x))", "log(x+sqrt(x^2+1))^2", "3*log(x+sqrt(x^2+4))", "log(x+sqrt(x^2+1))+x"} {
		o, err := IntegrateExpr(e, "x", DefaultIntegrateOptions())
		if err != nil || o == nil {
			t.Errorf("%s: %v", e, err)
			continue
		}
		if o.Status != IntegrationStatusSuccess || o.Semantics != IntegrationSemanticProvedElementary ||
			o.Certificate == nil || !o.Certificate.Verified {
			t.Errorf("%s: status=%v semantics=%v formatted=%s", e, o.Status, o.Semantics, o.Formatted)
		}
	}
}

func TestLogIntegrandCertificateAcceptsExactPairs(t *testing.T) {
	pairs := [][2]string{
		{"log(x+sqrt(x^2+1))", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"log(x+sqrt(x^2+1))", "x*asinh(x) - sqrt(x^2 + 1)"},
		{"asinh(x)", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"arcsinh(2*x)", "x*arcsinh(2*x) - sqrt(4*x^2 + 1)/2"},
		{"x*log(x+sqrt(x^2+1))", "(2*x^2+1)/4*log(x + sqrt(x^2 + 1)) - x*sqrt(x^2 + 1)/4"},
		{"log(x+sqrt(x^2+a))", "x*log(x + sqrt(x^2 + a)) - sqrt(x^2 + a)"},
		{"log(x+sqrt(x^2+a)) + 2", "x*log(x + sqrt(x^2 + a)) - sqrt(x^2 + a) + 2*x"},
		{"log(x)", "x*log(x) - x"},
		{"log(x^2)", "x*log(x^2) - 2*x"},
	}
	for _, p := range pairs {
		cert, ok := preExactExactFieldCertificateWith(p[0], p[1], "x", true)
		if !ok || !cert.Certifies() {
			t.Errorf("int %s = %s: not certified", p[0], p[1])
		}
		// The pre-exact gate and its other callers keep the narrower contract.
		if _, ok := preExactExactFieldCertificate(p[0], p[1], "x"); ok {
			t.Errorf("int %s = %s: certified without integrandLogs", p[0], p[1])
		}
	}
}

// A decline is "not handled": the skip stays. These must never be certified.
func TestLogIntegrandCertificateDeclines(t *testing.T) {
	big := "log(x+sqrt(x^2+1))" + strings.Repeat(" + x", 60)
	bigAnswer := "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1)" + strings.Repeat(" + x^2/2", 60)
	pairs := []struct{ why, expr, answer string }{
		// Wrong answers.
		{"off by x", "log(x+sqrt(x^2+1))", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1) + x"},
		{"other root", "log(x+sqrt(x^2+1))", "x*log(x - sqrt(x^2 + 1)) - sqrt(x^2 + 1)"},
		{"log(-x) is not log(x)", "log(-x)", "x*log(x) - x"},
		// Log identities that fail on the principal branch for x < 0 by a multiple of 2*pi*i
		// (Corless-Jeffrey 1996, Theorems 1-3): in the integrand the constant would put the answer
		// off by c*x. Logs are free generators, so none is used.
		{"log(x^2) = 2*log(x)", "log(x^2)", "2*x*log(x) - 2*x"},
		{"log(1/x) = -log(x)", "log(1/x)", "-x*log(x) + x"},
		{"log(u*v) = log(u) + log(v)", "log(x*(x+1))", "x*log(x) + (x+1)*log(x+1) - 2*x"},
		// Work cap (CLAUDE.md section 7): exp next to an integrand log, two parameters, over 90 nodes.
		{"exp present", "log(x+sqrt(x^2+1)) + exp(x)", "x*log(x + sqrt(x^2 + 1)) - sqrt(x^2 + 1) + exp(x)"},
		{"two parameters", "log(x+sqrt(x^2+a)) + b", "x*log(x + sqrt(x^2 + a)) - sqrt(x^2 + a) + b*x"},
		{"node cap", big, bigAnswer},
		// Calls not admitted in the integrand.
		{"arctan in the integrand", "arctan(x) + sqrt(x)", "x*arctan(x) - log(x^2+1)/2 + (2/3)*x*sqrt(x)"},
		{"acosh in the integrand", "acosh(x)", "x*acosh(x) - sqrt(x^2 - 1)"},
	}
	for _, p := range pairs {
		if cert, ok := preExactExactFieldCertificateWith(p.expr, p.answer, "x", true); ok {
			t.Errorf("%s: int %s = %s certified (%v)", p.why, p.expr, p.answer, cert.Verdict)
		}
	}
	if astNodeCountOfText(t, big) <= preExactLogIntegrandCertMaxNodes {
		t.Fatalf("the node-cap case is under the cap")
	}
}

func astNodeCountOfText(t *testing.T, text string) int {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("parse %q", text)
	}
	return astNodeCount(parsed)
}
