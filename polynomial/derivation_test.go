package polynomial

import "testing"

// Steps-mode model and recorder (Ferratica-6ebwt).

// The nil recorder is the shipped run's recorder: every operation is a no-op that allocates
// nothing.
func TestNilStepRecorderAllocatesNothing6ebwt(t *testing.T) {
	var field *DifferentialField
	allocs := testing.AllocsPerRun(1000, func() {
		r := field.recorder()
		s := r.Begin("tan.reduced", StepAlgorithm{Name: "IntegrateHypertangentReduced", Box: "Bronstein p.169"})
		s.AddInput("p", FieldValue{Tower: "x"})
		s.AddWork("m", "1")
		s.AddOutput("q", FieldValue{})
		r.End(s)
		_ = r.Steps()
	})
	if allocs != 0 {
		t.Fatalf("nil recorder allocated %v times per run", allocs)
	}
	f := NewDifferentialField("x")
	if f.recorder() != nil || f.GetSubField() != nil {
		t.Fatalf("a new field must carry no recorder")
	}
}

func TestStepRecorderBuildsTheStepTree6ebwt(t *testing.T) {
	r := newStepRecorder()
	a := r.Begin("a", StepAlgorithm{Name: "IntegrateHypertangent"})
	b := r.Begin("a.b", StepAlgorithm{Name: "IntegrateHypertangentReduced"})
	c := r.Begin("a.b.c", StepAlgorithm{Name: "CoupledDESystem"})
	c.AddWork("RdeNormalDenominator", "e_n = x")
	// An early return leaves c open; closing b closes it too.
	r.End(b)
	d := r.Begin("a.d", StepAlgorithm{Name: "IntegrateHypertangentPolynomial"})
	r.End(d)
	r.End(a)
	e := r.Begin("e", StepAlgorithm{Name: "IntegrateRationalFunction"})
	r.End(e)
	roots := r.Steps()
	if len(roots) != 2 || roots[0] != a || roots[1] != e {
		t.Fatalf("roots %v", roots)
	}
	if len(a.Children) != 2 || a.Children[0] != b || a.Children[1] != d || len(b.Children) != 1 || b.Children[0] != c {
		t.Fatalf("tree a=%v b=%v", a.Children, b.Children)
	}
	if len(c.Work) != 1 || c.Work[0].Value != "e_n = x" {
		t.Fatalf("work %v", c.Work)
	}
}

// The recorder belongs to the request: a subfield and a clone carry it.
func TestStepRecorderFollowsTheField6ebwt(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddLogExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t1"); err != nil {
		t.Fatal(err)
	}
	r := newStepRecorder()
	field.steps = r
	if field.GetSubField().recorder() != r {
		t.Fatalf("GetSubField dropped the recorder")
	}
	if cloneDifferentialField(field).recorder() != r {
		t.Fatalf("cloneDifferentialField dropped the recorder")
	}
}

// The verdict language of spec §1.3: "proved not elementary" only with a certificate.
func TestDerivationVerdictNeedsACertificate6ebwt(t *testing.T) {
	cert := &NoSolutionCertificate{Step: "IntegrateHypertangentReduced (Bronstein p.169)", Theorem: "Theorem 5.10.3, p.167 (proof pp.168-169)"}
	for _, tc := range []struct {
		name     string
		result   *IntegrationResult
		verified bool
		want     DerivationVerdict
	}{
		{"nil", nil, false, DerivationUndecided},
		{"verified", &IntegrationResult{IsElementary: true}, true, DerivationElementary},
		{"unverified", &IntegrationResult{IsElementary: true}, false, DerivationUndecided},
		{"certified", &IntegrationResult{IsElementary: false, NonElementaryCertificate: cert}, false, DerivationProvedNotElementary},
		{"bare false", &IntegrationResult{IsElementary: false}, false, DerivationUndecided},
	} {
		d := derivationFromResult(newStepRecorder(), tc.result, tc.verified)
		if d.Verdict != tc.want {
			t.Errorf("%s: verdict %s, want %s", tc.name, d.Verdict, tc.want)
		}
		if (d.Verdict == DerivationProvedNotElementary) != (d.Certificate != nil) {
			t.Errorf("%s: certificate %v with verdict %s", tc.name, d.Certificate, d.Verdict)
		}
		if d.Verdict == DerivationUndecided && d.StoppedAt == "" {
			t.Errorf("%s: an undecided derivation must say where it stopped", tc.name)
		}
	}
}

// A derivation run attaches its Derivation; the shipped run attaches none; and the recorder
// changes no verdict. The derivation run may take the book's path (the rational case follows the
// box p.52 there, Ferratica-k3wnj), so its answer can differ from the shipped run's by a
// constant; both are verified.
func TestDerivationRunChangesNoResult6ebwt(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want DerivationVerdict
	}{
		{"x^2", DerivationElementary},
		{"1/(x^3-1)", DerivationElementary},
		{"x*log(x)", DerivationElementary},
		{"sin(x)/x", DerivationProvedNotElementary},
		{"cos(x)/x", DerivationProvedNotElementary},
	} {
		base := &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}
		plain, err := integrateExprExactCore(tc.expr, "x", base, nil)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if plain.Derivation != nil {
			t.Fatalf("%s: the shipped run attached a derivation", tc.expr)
		}
		rec := &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true, steps: newStepRecorder()}
		run, err := integrateExprExactCore(tc.expr, "x", rec, nil)
		if err != nil {
			t.Fatalf("%s (recorded): %v", tc.expr, err)
		}
		if run.Derivation == nil || run.Derivation.Verdict != tc.want {
			t.Fatalf("%s: derivation %+v, want verdict %s", tc.expr, run.Derivation, tc.want)
		}
		if plain.Result.IsElementary != run.Result.IsElementary {
			t.Fatalf("%s: the recorder changed the verdict", tc.expr)
		}
		if plain.Result.IsElementary && (!plain.Verification.Certifies() || !run.Verification.Certifies()) {
			t.Fatalf("%s: both answers must be verified: %+v / %+v", tc.expr, plain.Verification, run.Verification)
		}
	}
}
