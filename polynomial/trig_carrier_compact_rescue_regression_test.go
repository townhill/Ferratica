package polynomial

import (
	"math"
	"strings"
	"testing"
	"time"
)

// Regression: the exact trig-radical carrier route (integrate_trig_carrier_algebraic.go)
// could return an ENORMOUS but certified primitive for a carrier image whose combined form
// has a compact standard antiderivative. For ∫sec(x)/√(sec⁴x−1) the u=sin image is a 3-term
// separation of 1/(u·√(2−u²)); the separated/forced-Euler reduction integrated it into a
// ~1000-char Möbius-chart sum that back-substituted to a ~1300-char trig primitive whose log
// arguments go negative across the whole principal interval. That form is a valid
// antiderivative on its own branch but real-branch-broken, and — the reported symptom — it
// made RubiResultEquivalent's symbolic verifier spin for minutes (a hang) building the
// trig+radical compositum.
//
// Fix: integrateTrigCarrierAlgebraicImage prefers the compact standard-pipeline primitive
// when the certified presentation is pathologically large and a verified-equivalent compact
// form exists (preferCompactStandardPrimitive), selected from the exact small-conic
// structural class before Euler expansion. These tests pin: a compact, correct primitive,
// and — decisively — that RubiResultEquivalent TERMINATES on this integrand.
func TestTrigCarrierCompactRescue(t *testing.T) {
	// Each integrand's u=sin/cos carrier image reduces to a single-quadratic-radical
	// conic; the carrier must not return the swollen separated presentation.
	cases := []string{
		"sec(x)/sqrt(-1+sec(x)^4)",     // RUBI Charlwood #41 (Ferratica-fkuo)
		"csc(x)/sqrt(-1+csc(x)^4)",     // sin/cos mirror
		"sec(2*x)/sqrt(-1+sec(2*x)^4)", // scaled base angle
	}
	for _, integrand := range cases {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				r, err := IntegrateString(integrand, "x")
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- r
			}()
			var result string
			select {
			case result = <-done:
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not terminate", integrand)
			}
			if result == "" || IsNoElementaryAnswerOutput(result) || len(result) > 256 {
				t.Fatalf("expected a compact elementary primitive for %q, got (len=%d) %q", integrand, len(result), result)
			}
		})
	}
}

// TestTrigCarrierCompactRescueRubiTerminates pins the actual reported symptom: the RUBI
// equivalence check on the sec integrand must terminate quickly (it formerly spun for
// minutes on the swollen primitive). The Charlwood expectation is a differently-branched
// atanh form, so equivalence itself may legitimately report non-equal; only termination is
// asserted here.
func TestTrigCarrierCompactRescueRubiTerminates(t *testing.T) {
	integrand := "sec(x)/sqrt(-1+sec(x)^4)"
	expected := "-atanh(cos(x)*cot(x)*sqrt(-1+sec(x)^4)/sqrt(2))/sqrt(2)"
	result, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	done := make(chan bool, 1)
	go func() {
		_ = RubiResultEquivalent(integrand, "x", result, expected)
		done <- true
	}()
	select {
	case <-done:
	case <-time.After(parallelLoadTimeout(45 * time.Second)):
		t.Fatalf("RubiResultEquivalent hung on the carrier primitive %q", result)
	}
}

// TestExactCoreCarrierSwellTerminates pins the formal negative-definite carrier route.
// The radicand 4-5 sec²x=-1-5 tan²x has no real branch, but it defines a genus-zero
// quadratic field over the algebraic closure and is elementary. It must therefore reach
// the direct C2/C3 decomposition before the generic tower can swell.
func TestExactCoreCarrierSwellTerminates(t *testing.T) {
	const integrand = "(4-5*sec(x)^2)^(3/2)"
	done := make(chan string, 1)
	go func() {
		r, err := IntegrateString(integrand, "x")
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- r
	}()
	select {
	case got := <-done:
		if strings.HasPrefix(got, "ERR:") {
			t.Fatalf("IntegrateString(%q) errored: %s", integrand, got)
		}
		if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
			t.Fatalf("expected a formal elementary primitive for %q, got %q", integrand, got)
		}
	case <-time.After(parallelLoadTimeout(10 * time.Second)):
		t.Fatalf("IntegrateString(%q) did not take the pre-core formal carrier route", integrand)
	}
}

// TestTrigCarrierCompactRescueCorrect confirms the compact primitive is a genuine
// antiderivative on the principal branch: its derivative matches the integrand pointwise
// (the branch-agnostic finite-difference check the whole-expression verifier cannot make
// because the compact log form and the integrand disagree by a constant off the principal
// interval).
func TestTrigCarrierCompactRescueCorrect(t *testing.T) {
	integrand := "sec(x)/sqrt(-1+sec(x)^4)"
	result, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	iAST, e1 := parseStandaloneExpr(integrand)
	rAST, e2 := parseStandaloneExpr(result)
	if e1 != nil || e2 != nil {
		t.Fatalf("parse error: %v %v", e1, e2)
	}
	const h = 1e-6
	for _, x := range []float64{0.2, 0.4, 0.6, 0.8, 1.0, 1.3} {
		g, eg := evalNumericExprFloat64(iAST, map[string]float64{"x": x})
		fp, ep := evalNumericExprFloat64(rAST, map[string]float64{"x": x + h})
		fm, em := evalNumericExprFloat64(rAST, map[string]float64{"x": x - h})
		if eg != nil || ep != nil || em != nil {
			t.Fatalf("x=%.2f eval error (%v,%v,%v)", x, eg, ep, em)
		}
		d := (fp - fm) / (2 * h)
		if math.Abs(d-g) > 1e-3 {
			t.Fatalf("x=%.2f: dResult=%.6f != integrand=%.6f (primitive %q)", x, d, g, result)
		}
	}
}

// Ferratica-v154: compact conic presentation is selected by exact structural
// complexity. Both quadratic-family members return verified compact primitives in the same
// request-local work context, independent of scheduler load.
func TestTrigCarrierCompactRescueSmallConicUsesStructuralWork(t *testing.T) {
	for _, image := range []string{
		"1/(u*sqrt(2-u^2))",
		"1/(u*sqrt(3-u^2))",
	} {
		image := image
		t.Run(image, func(t *testing.T) {
			if !carrierCompactRescueStructurallySmallConic(image, "u") {
				t.Fatalf("expected a structurally bounded quadratic conic: %q", image)
			}
			done := make(chan string, 1)
			go func() {
				longEuler := strings.Repeat("u+", 300) + "0"
				got, ok := preferCompactStandardPrimitive(image, "u", longEuler, newIntegrationRouteWork())
				if !ok {
					done <- ""
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.TrimSpace(got) == "" {
					t.Fatal("structurally bounded compact rescue declined")
				}
				if !verifyAntiderivativeNumeric(image, got, "u", nil) {
					t.Fatalf("compact conic primitive failed numeric verification: %q", got)
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatal("structurally bounded compact conic rescue did not terminate")
			}
		})
	}
}
