package polynomial

import (
	"strings"
	"testing"
)

func TestM373NonlinearJacobianAndContractionData(t *testing.T) {
	jac, err := NonlinearJacobianDataString("[x/2+y/4,y/3]", "[x,y]", "[0,0]", 6)
	if err != nil {
		t.Fatalf("NonlinearJacobianDataString returned error: %v", err)
	}
	for _, want := range []string{"jacobian = [[0.5, 0.25], [0, 0.333333]]", "infinity_norm = 0.75"} {
		if !strings.Contains(jac, want) {
			t.Fatalf("jacobian output missing %q: %s", want, jac)
		}
	}

	cert, err := NonlinearContractionBoxDataString("[x/2+y/4,y/3]", "[x,y]", "[[0,1],[0,1]]", 6)
	if err != nil {
		t.Fatalf("NonlinearContractionBoxDataString returned error: %v", err)
	}
	for _, want := range []string{"is_contraction = true", "lipschitz_bound = 0.75"} {
		if !strings.Contains(cert, want) {
			t.Fatalf("contraction output missing %q: %s", want, cert)
		}
	}
}

func TestM373AddNxAndStoppingData(t *testing.T) {
	iter, err := AddNxSystemIterationString("[x^2-2]", "[x]", "[1]", "[[-0.5]]", 6, "1e-6", "5")
	if err != nil {
		t.Fatalf("AddNxSystemIterationString returned error: %v", err)
	}
	for _, want := range []string{"method = M373 add-Nx", "iterations = 5"} {
		if !strings.Contains(iter, want) {
			t.Fatalf("add-Nx output missing %q: %s", want, iter)
		}
	}

	stop, err := NonlinearStoppingDataString("[0,0]", "[0.1,0.05]", "[0.01,0.02]", "0.5", 6)
	if err != nil {
		t.Fatalf("NonlinearStoppingDataString returned error: %v", err)
	}
	for _, want := range []string{"a_posteriori_error_bound = 0.1", "residual_inf_norm = 0.02"} {
		if !strings.Contains(stop, want) {
			t.Fatalf("stopping output missing %q: %s", want, stop)
		}
	}
}

func TestM373ContractionBoxProvesAffineSymbolically(t *testing.T) {
	// g' = 0 at the corners and centre of [0,1], but |g'| exceeds 1 inside.
	for _, tc := range []struct{ g, vars, box string }{
		{"[100*(x*(x-1)*(x-1/2))^2]", "[x]", "[[0,1]]"},
		{"[x/2, 10*x*y*(1-x)*(1-y)]", "[x,y]", "[[0,1],[0,1]]"},
		{"[sin(x)/2]", "[x]", "[[0,1]]"},
	} {
		if out, err := NonlinearContractionBoxDataString(tc.g, tc.vars, tc.box, 6); err == nil {
			t.Fatalf("NonlinearContractionBoxDataString(%s) certified a non-affine map:\n%s", tc.g, out)
		}
	}
}

func TestM373ContractionBoxRequiresSelfMap(t *testing.T) {
	cases := []struct {
		g, vars, box string
		want         []string
	}{
		// L = 1/2, but g([0,1]) = [100, 100.5]: the fixed point 200 is outside.
		{"[x/2+100]", "[x]", "[[0,1]]", []string{"status = proved_infeasible", "maps_box_into_itself = false", "is_contraction = false"}},
		{"[x/2+y/4+1, y/3]", "[x,y]", "[[0,1],[0,1]]", []string{"maps_box_into_itself = false", "is_contraction = false"}},
		{"[x/2+y/4, y/3]", "[x,y]", "[[0,1],[0,1]]", []string{"status = proved_feasible", "maps_box_into_itself = true", "is_contraction = true"}},
		{"[-x/2+1, y/2]", "[x,y]", "[[0,1],[0,1]]", []string{"maps_box_into_itself = true", "is_contraction = true"}},
		// Affine in disguise: (x+1)^2 - x^2 - 3x/2 = x/2 + 1 maps [0,2] into [1,2].
		{"[(x+1)^2-x^2-3*x/2]", "[x]", "[[0,2]]", []string{"maps_box_into_itself = true", "is_contraction = true"}},
		// Maps into the box but L = 1.
		{"[1-x]", "[x]", "[[0,1]]", []string{"status = proved_infeasible", "maps_box_into_itself = true", "is_contraction = false"}},
	}
	for _, tc := range cases {
		out, err := NonlinearContractionBoxDataString(tc.g, tc.vars, tc.box, 6)
		if err != nil {
			t.Fatalf("NonlinearContractionBoxDataString(%s) error: %v", tc.g, err)
		}
		assertM373Fields(t, tc.g, out, tc.want...)
	}
}
