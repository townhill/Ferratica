package polynomial

import (
	"strings"
	"testing"
)

func TestBlumFeasibilityStrings(t *testing.T) {
	out, err := CFeasibilityString("[x^2+1]", "[x]")
	if err != nil {
		t.Fatalf("CFeasibilityString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_feasible", "domain = C"} {
		if !strings.Contains(out, want) {
			t.Fatalf("complex feasibility output %q missing %q", out, want)
		}
	}

	out, err = RFeasibilityString("[x^2+1]", "[x]")
	if err != nil {
		t.Fatalf("RFeasibilityString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_infeasible", "domain = R"} {
		if !strings.Contains(out, want) {
			t.Fatalf("real feasibility output %q missing %q", out, want)
		}
	}

	out, err = FeasibilityString("[x^2+1]", "[x]", "real")
	if err != nil {
		t.Fatalf("FeasibilityString returned error: %v", err)
	}
	if !strings.Contains(out, "status = proved_infeasible") {
		t.Fatalf("unexpected feasibility output: %q", out)
	}
}

func TestNullstellensatzString_InfeasibleSystem(t *testing.T) {
	out, err := NullstellensatzString("[x, x-1]", "[x]")
	if err != nil {
		t.Fatalf("NullstellensatzString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_infeasible", "certificate = [", "g1 =", "g2 ="} {
		if !strings.Contains(out, want) {
			t.Fatalf("nullstellensatz output %q missing %q", out, want)
		}
	}
}

func TestAlphaTheoryAndCertificationStrings(t *testing.T) {
	out, err := AlphaTheoryString("[1,0,-2]", "1.4142135623730951", 6)
	if err != nil {
		t.Fatalf("AlphaTheoryString returned error: %v", err)
	}
	for _, want := range []string{"status = certified_approximate", "method = smale_alpha", "safe = true"} {
		if !strings.Contains(out, want) {
			t.Fatalf("alpha_theory output %q missing %q", out, want)
		}
	}

	out, err = CertifyRootString("[1,0,-2]", "1.4142135623730951", 6)
	if err != nil {
		t.Fatalf("CertifyRootString returned error: %v", err)
	}
	if !strings.Contains(out, "status = certified_approximate") {
		t.Fatalf("unexpected certify_root output: %q", out)
	}
}

func TestHomotopyRootString(t *testing.T) {
	out, err := HomotopyRootString("[1,0,-1]", "[1,0,-2]", "1", 6, "16", "1e-10", "12")
	if err != nil {
		t.Fatalf("HomotopyRootString returned error: %v", err)
	}
	for _, want := range []string{"status = certified_approximate", "method = certified_straight_line_homotopy", "root = "} {
		if !strings.Contains(out, want) {
			t.Fatalf("homotopy_root output %q missing %q", out, want)
		}
	}
}

func TestBlumLinearConditionStrings(t *testing.T) {
	out, err := CondLinearString("[[1,0],[0,2]]", 6)
	if err != nil {
		t.Fatalf("CondLinearString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_feasible", "condition = 2", "sigma_min = 1", "distance_singular = 1"} {
		if !strings.Contains(out, want) {
			t.Fatalf("cond_linear output %q missing %q", out, want)
		}
	}

	out, err = DistanceSingularString("[[1,0],[0,2]]", 6)
	if err != nil {
		t.Fatalf("DistanceSingularString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_feasible", "sigma_min = 1", "distance_singular = 1"} {
		if !strings.Contains(out, want) {
			t.Fatalf("distance_singular output %q missing %q", out, want)
		}
	}
}

func TestBlumSystemConditionStrings(t *testing.T) {
	out, err := MuNormString("[1,0,-1]", "1", 6)
	if err != nil {
		t.Fatalf("MuNormString returned error: %v", err)
	}
	for _, want := range []string{"status = certified_approximate", "mu_norm = ", "rho = "} {
		if !strings.Contains(out, want) {
			t.Fatalf("mu_norm output %q missing %q", out, want)
		}
	}

	out, err = SystemConditionString("[x1-1,x2-1]", "[x1,x2]", "[1,1]", 6)
	if err != nil {
		t.Fatalf("SystemConditionString returned error: %v", err)
	}
	for _, want := range []string{"status = certified_approximate", "degrees = [1, 1]", "mu_norm = ", "rho = "} {
		if !strings.Contains(out, want) {
			t.Fatalf("system_condition output %q missing %q", out, want)
		}
	}
}

func TestRootDiagnosticsString(t *testing.T) {
	out, err := RootDiagnosticsString("[1,-2,1]")
	if err != nil {
		t.Fatalf("RootDiagnosticsString returned error: %v", err)
	}
	for _, want := range []string{"status = proved_infeasible", "repeated_root = true", "squarefree_degree = 1"} {
		if !strings.Contains(out, want) {
			t.Fatalf("root_diagnostics output %q missing %q", out, want)
		}
	}
}
