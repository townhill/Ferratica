package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Ferratica-91se7: IntegratePrimitive reduces the top logarithm t, integrates the residual
// p - Dq ∈ k in the subfield, and used to drop the subfield's PROOF that the residual has no
// elementary integral. With t a logarithm over k that proof is a proof for the whole integrand
// (Bronstein p.136), so the core now reports the Theorem 5.8.1 obstruction, the service runs the
// polylogarithm route first and skips the elementary-only searches. RUBI 3.3's
// x^3*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m)) took 100-150 s before (three parallel-Risch
// phase-4 solves, each stopped by its work budget) and about 2.5 s after.

// rubi33TwoLogParams is the parameter list of the RUBI 3.3 rows: i is NOT a parameter there, the
// harness reads it as the imaginary unit.
var rubi33TwoLogParams = []string{"a", "b", "c", "d", "e", "f", "g", "h", "j", "m", "n"}

func TestPrimitiveSubfieldResidualCarriesObstruction91se7(t *testing.T) {
	withI := append(append([]string(nil), rubi33TwoLogParams...), "i")
	for _, tc := range []struct {
		expr       string
		params     []string
		obstructed bool
	}{
		// The two reported rows (RUBI 3.3 lines 385 and 386), as the harness runs them.
		{"x^3*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))", rubi33TwoLogParams, true},
		{"x^2*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))", rubi33TwoLogParams, true},
		// The same family with i a real parameter, and other members of RUBI 3.3's two-log rows.
		{"x^3*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))", withI, true},
		{"(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))", rubi33TwoLogParams, true},
		{"x*(a+b*log(c*(d+e*x)^n))^2*(f+g*log(h*(i+j*x)^m))", rubi33TwoLogParams, true},
		// Numeric members: the residual over Q(x)(log(x+1)) needs log(x+2)/(x+1), a dilogarithm.
		{"x^2*log(x+1)*log(x+2)", nil, true},
		{"log(x+1)*log(2*x+3)", nil, true},
		// Elementary controls: one logarithm (log(2*x+2) = log(2) + log(x+1)), so no obstruction
		// and the core still integrates them.
		{"x*log(x+1)*log(2*x+2)", nil, false},
		{"x^2*log(x+1)^2", nil, false},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		core, err := integrateExprExactCore(tc.expr, "x", opts, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("exact core for %q (params %v): %v", tc.expr, tc.params, err)
		}
		if got := core.Result.hasPrimitiveLimitedIntegrationObstruction(); got != tc.obstructed {
			t.Errorf("%q (params %v): obstruction %v, want %v (certificate %v)",
				tc.expr, tc.params, got, tc.obstructed, core.Result.NonElementaryCertificate)
		}
		if !tc.obstructed && !core.Result.IsElementary {
			t.Errorf("%q: lost the elementary integral", tc.expr)
		}
		// The certificate does not turn into a printed verdict: NonElementaryReason stays empty.
		if tc.obstructed && strings.TrimSpace(core.Result.NonElementaryReason) != "" {
			t.Errorf("%q: the lifted certificate set NonElementaryReason %q", tc.expr, core.Result.NonElementaryReason)
		}
	}
}

// subfieldResidualCertificate carries a decided negative only across a logarithm (Definition 5.1.3,
// p.133); across a nonelementary primitive Bronstein p.136 gives no equivalence, and a bare "not
// elementary" is a failure to decide, never a proof.
func TestSubfieldResidualCertificateRequiresLogarithmAndProof91se7(t *testing.T) {
	cert := newNoSolution(primitiveLimitedIntegrationStep, "Theorem 5.8.1, p.158", "test obstruction")
	proved := &IntegrationResult{IsElementary: false, NonElementaryCertificate: cert}
	fieldWithTop := func(typ ExtensionType) *DifferentialField {
		return &DifferentialField{BaseVar: "x", Extensions: []*Extension{{Var: "t1", Type: ExtensionLog}, {Var: "t2", Type: typ}}}
	}
	for _, tc := range []struct {
		name  string
		field *DifferentialField
		base  *IntegrationResult
		want  *NoSolutionCertificate
	}{
		{"logarithm, proved", fieldWithTop(ExtensionLog), proved, cert},
		{"erf", fieldWithTop(ExtensionErf), proved, nil},
		{"Ei", fieldWithTop(ExtensionEi), proved, nil},
		{"Li_2", fieldWithTop(ExtensionLi2), proved, nil},
		{"generic primitive", fieldWithTop(ExtensionPrimitive), proved, nil},
		{"arctan", fieldWithTop(ExtensionArctan), proved, nil},
		{"undecided base", fieldWithTop(ExtensionLog), &IntegrationResult{IsElementary: false}, nil},
		{"reason only", fieldWithTop(ExtensionLog), &IntegrationResult{IsElementary: false, NonElementaryReason: "x"}, nil},
		{"elementary base", fieldWithTop(ExtensionLog), &IntegrationResult{IsElementary: true, NonElementaryCertificate: cert}, nil},
		{"nil base", fieldWithTop(ExtensionLog), nil, nil},
		{"nil field", nil, proved, nil},
		{"no extension", &DifferentialField{BaseVar: "x"}, proved, nil},
	} {
		if got := subfieldResidualCertificate(tc.field, tc.base); got != tc.want {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.want)
		}
	}
}

// rubi33TwoLogBoundedKey names the end-to-end case for the process-isolated guard (BLRunBounded):
// on expiry the child is killed, so no integration outlives the test and loads later shard tests.
const rubi33TwoLogBoundedKey = "rubi33-two-log-91se7"

func init() { BLRegisterSubprocCase(rubi33TwoLogBoundedKey, checkRubi33TwoLogRow91se7) }

// The reported x^3 row end to end: answered, equivalent to RUBI's answer (RUBI 3.3 line 385), and
// fast. About 2.5 s after the fix, 100-150 s before; the bound only catches the old cost.
func TestRubi33TwoLogRowAnswersQuickly91se7(t *testing.T) {
	BLRunBounded(t, rubi33TwoLogBoundedKey, parallelLoadTimeout(45*time.Second))
}

func checkRubi33TwoLogRow91se7(t *testing.T) {
	const (
		expr = "x^3*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))"
		rubi = "1/4*a*g*i^3*m*x/j^3+1/4*b*d^3*f*n*x/e^3-5/16*b*d^3*g*m*n*x/e^3-5/16*b*g*i^3*m*n*x/j^3-5/24*b*d*g*i^2*m*n*x/(e*j^2)-5/24*b*d^2*g*i*m*n*x/(e^2*j)+3/32*b*d^2*g*m*n*x^2/e^2+3/32*b*g*i^2*m*n*x^2/j^2+1/12*b*d*g*i*m*n*x^2/(e*j)-7/144*b*d*g*m*n*x^3/e-7/144*b*g*i*m*n*x^3/j+1/32*b*g*m*n*x^4+1/16*b*d^4*g*m*n*log(d+e*x)/e^4+1/8*b*d^2*g*i^2*m*n*log(d+e*x)/(e^2*j^2)+1/12*b*d^3*g*i*m*n*log(d+e*x)/(e^3*j)+1/4*b*g*i^3*m*(d+e*x)*log(c*(d+e*x)^n)/(e*j^3)-1/8*g*i^2*m*x^2*(a+b*log(c*(d+e*x)^n))/j^2+1/12*g*i*m*x^3*(a+b*log(c*(d+e*x)^n))/j-1/16*g*m*x^4*(a+b*log(c*(d+e*x)^n))+1/16*b*g*i^4*m*n*log(i+j*x)/j^4+1/12*b*d*g*i^3*m*n*log(i+j*x)/(e*j^3)+1/8*b*d^2*g*i^2*m*n*log(i+j*x)/(e^2*j^2)-1/4*g*i^4*m*(a+b*log(c*(d+e*x)^n))*log(e*(i+j*x)/(e*i-d*j))/j^4+1/4*b*d^3*g*n*(i+j*x)*log(h*(i+j*x)^m)/(e^3*j)-1/8*b*d^2*n*x^2*(f+g*log(h*(i+j*x)^m))/e^2+1/12*b*d*n*x^3*(f+g*log(h*(i+j*x)^m))/e-1/16*b*n*x^4*(f+g*log(h*(i+j*x)^m))-1/4*b*d^4*n*log(-j*(d+e*x)/(e*i-d*j))*(f+g*log(h*(i+j*x)^m))/e^4+1/4*x^4*(a+b*log(c*(d+e*x)^n))*(f+g*log(h*(i+j*x)^m))-1/4*b*g*i^4*m*n*polylog(2,-j*(d+e*x)/(e*i-d*j))/j^4-1/4*b*d^4*g*m*n*polylog(2,e*(i+j*x)/(e*i-d*j))/e^4"
	)
	answer, err := IntegrateStringWithParams(expr, "x", rubi33TwoLogParams)
	if err != nil {
		t.Fatalf("%q: %v", expr, err)
	}
	if !RubiResultEquivalent(expr, "x", answer, rubi) {
		t.Fatalf("%q: answer %q is not equivalent to RUBI's", expr, answer)
	}
}
