package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestRootSystemDataG2Exceptional(t *testing.T) {
	got, err := RootSystemDataString("G2", "")
	if err != nil {
		t.Fatalf("RootSystemDataString returned error: %v", err)
	}
	for _, want := range []string{
		"root_system = G2",
		"cartan_matrix = [[2, -1], [-3, 2]]",
		"dynkin_bonds = [1-2:triple arrow 2->1]",
		"root_count = 12",
		"positive_root_count = 6",
		"weyl_group_order = 12",
		"dual_root_system = G2",
		"axioms_verified = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestRootSystemDataF4Exceptional(t *testing.T) {
	got, err := RootSystemDataString("F", "4")
	if err != nil {
		t.Fatalf("RootSystemDataString returned error: %v", err)
	}
	for _, want := range []string{
		"root_system = F4",
		"dynkin_bonds = [1-2:single, 2-3:double arrow 2->3, 3-4:single]",
		"root_count = 48",
		"positive_root_count = 24",
		"weyl_group_order = 1152",
		"axioms_verified = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestRootSystemValidationE6(t *testing.T) {
	got, err := RootSystemValidateString("E6", "")
	if err != nil {
		t.Fatalf("RootSystemValidateString returned error: %v", err)
	}
	for _, want := range []string{
		"spans_E = true",
		"reduced_only_pm_multiples = true",
		"closed_under_all_root_reflections = true",
		"crystallographic_integrality = true",
		"root_count = 72",
		"positive_root_count = 36",
		"axioms_verified = true",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestRootSystemLowRankClassificationAndDuality(t *testing.T) {
	classification, err := RootSystemClassificationString("D2", "")
	if err != nil {
		t.Fatalf("RootSystemClassificationString returned error: %v", err)
	}
	for _, want := range []string{
		"root_system = D2",
		"reducible low-rank D2 = A1 + A1",
		"irreducible = false",
		"reducible = true",
	} {
		if !strings.Contains(classification, want) {
			t.Fatalf("expected %q in output:\n%s", want, classification)
		}
	}

	diagram, err := RootSystemDynkinDiagramString("D2", "")
	if err != nil {
		t.Fatalf("RootSystemDynkinDiagramString returned error: %v", err)
	}
	if !strings.Contains(diagram, "connected_components = [[1], [2]]") {
		t.Fatalf("expected disconnected D2 components, got:\n%s", diagram)
	}

	dual, err := DualRootSystemString("B", "3")
	if err != nil {
		t.Fatalf("DualRootSystemString returned error: %v", err)
	}
	for _, want := range []string{
		"dual_root_system = C3",
		"dual_cartan_matrix = [[2, -1, 0], [-1, 2, -1], [0, -2, 2]]",
	} {
		if !strings.Contains(dual, want) {
			t.Fatalf("expected %q in output:\n%s", want, dual)
		}
	}
}

func TestRootReflectionAndWeylAction(t *testing.T) {
	reflection, err := RootReflectionString("A2", "", "[1,1]", "1")
	if err != nil {
		t.Fatalf("RootReflectionString returned error: %v", err)
	}
	for _, want := range []string{
		"pairing_with_alpha1_coroot = 1",
		"reflected_simple_coordinates = [0, 1]",
	} {
		if !strings.Contains(reflection, want) {
			t.Fatalf("expected %q in output:\n%s", want, reflection)
		}
	}

	action, err := WeylActionString("A2", "", "[1,2,1]", "[1,0]")
	if err != nil {
		t.Fatalf("WeylActionString returned error: %v", err)
	}
	for _, want := range []string{
		"application_order = left_to_right",
		"steps = [s1:[-1, 0], s2:[-1, -1], s1:[0, -1]]",
		"output_simple_coordinates = [0, -1]",
	} {
		if !strings.Contains(action, want) {
			t.Fatalf("expected %q in output:\n%s", want, action)
		}
	}
}

// TestRootSystemLabelWithoutComponentsIsRejected_ep8cj: a label made only of product
// separators (x, X, *, ×, +) has no components. It used to build an empty root system, which
// panicked in lieRootGramMatrix (Ferratica-ep8cj).
func TestRootSystemLabelWithoutComponentsIsRejected_ep8cj(t *testing.T) {
	labels := []string{"x", "X", "xx", "+", "++", "*", "×", " x "}
	apis := []struct {
		name string
		call func(label string) (string, error)
	}{
		{"RootSystemDataString", func(l string) (string, error) { return RootSystemDataString(l, "") }},
		{"RootSystemValidateString", func(l string) (string, error) { return RootSystemValidateString(l, "") }},
		{"RootSystemCartanMatrixString", func(l string) (string, error) { return RootSystemCartanMatrixString(l, "") }},
		{"RootSystemDynkinDiagramString", func(l string) (string, error) { return RootSystemDynkinDiagramString(l, "") }},
		{"DualRootSystemString", func(l string) (string, error) { return DualRootSystemString(l, "") }},
		{"RootSystemClassificationString", func(l string) (string, error) { return RootSystemClassificationString(l, "") }},
		{"RootReflectionString", func(l string) (string, error) { return RootReflectionString(l, "", "[1]", "1") }},
		{"WeylActionString", func(l string) (string, error) { return WeylActionString(l, "", "1", "[1]") }},
	}
	for _, label := range labels {
		for _, api := range apis {
			label, api := label, api
			t.Run(api.name+"/"+label, func(t *testing.T) {
				defer func() {
					if r := recover(); r != nil {
						t.Fatalf("%s(%q) panicked: %v", api.name, label, r)
					}
				}()
				out, err := api.call(label)
				if err == nil {
					t.Fatalf("%s(%q) returned no error, output: %q", api.name, label, out)
				}
			})
		}
	}

	controls := []struct {
		name string
		call func() (string, error)
	}{
		{"A2xB2", func() (string, error) { return RootSystemDataString("A2xB2", "") }},
		{"A2+A1", func() (string, error) { return RootSystemDataString("A2+A1", "") }},
		{"sl3", func() (string, error) { return RootSystemDataString("sl3", "") }},
		{"A/2", func() (string, error) { return RootSystemDataString("A", "2") }},
		{"classification A2xB2", func() (string, error) { return RootSystemClassificationString("A2xB2", "") }},
	}
	for _, c := range controls {
		c := c
		t.Run("control/"+c.name, func(t *testing.T) {
			if _, err := c.call(); err != nil {
				t.Fatalf("control %s failed: %v", c.name, err)
			}
		})
	}
}

// Ferratica-07mt0: every connected component of the Dynkin diagram
// needs its own length scale (Hall Prop 8.3 / 8.32(1)).
func TestRootSystemProductsVerifyAxiomsInEitherOrder_07mt0(t *testing.T) {
	labels := []string{"A2xB2", "B2xA2", "A1xC3", "C3xA1", "A1xG2", "G2xA1", "A1xF4", "F4xA1",
		"B2xG2", "G2xB2", "A2xB2xG2", "G2xA1xB3", "C2xD4", "E6xG2"}
	for _, label := range labels {
		label := label
		t.Run(label, func(t *testing.T) {
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("panic for %s: %v", label, r)
				}
			}()
			data, err := RootSystemDataString(label, "")
			if err != nil {
				t.Fatalf("RootSystemDataString: %v", err)
			}
			if !strings.Contains(data, "axioms_verified = true") {
				t.Fatalf("data for %s lacks axioms_verified = true:\n%s", label, data)
			}
			val, err := RootSystemValidateString(label, "")
			if err != nil {
				t.Fatalf("RootSystemValidateString: %v", err)
			}
			for _, want := range []string{"axioms_verified = true", "crystallographic_integrality = true"} {
				if !strings.Contains(val, want) {
					t.Fatalf("validate for %s lacks %q:\n%s", label, want, val)
				}
			}
		})
	}
}

func TestLieRootGramMatrixPerComponentScale_07mt0(t *testing.T) {
	for _, label := range []string{"A1xG2", "G2xA1"} {
		rs, err := parseLieRootSystemSpec(label, "")
		if err != nil {
			t.Fatal(err)
		}
		gram := lieRootGramMatrix(rs.Cartan)
		n := len(gram)
		g2 := []int{1, 2}
		a1 := 0
		if label == "G2xA1" {
			g2, a1 = []int{0, 1}, 2
		}
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				if gram[i][j].Cmp(gram[j][i]) != 0 {
					t.Fatalf("%s: gram not symmetric at (%d,%d): %v vs %v", label, i, j, gram[i][j], gram[j][i])
				}
			}
		}
		for _, k := range g2 {
			if gram[a1][k].Sign() != 0 || gram[k][a1].Sign() != 0 {
				t.Fatalf("%s: A1/G2 blocks not orthogonal at %d", label, k)
			}
		}
		ratio := new(big.Rat).Quo(gram[g2[1]][g2[1]], gram[g2[0]][g2[0]])
		if ratio.Cmp(big.NewRat(3, 1)) != 0 && ratio.Cmp(big.NewRat(1, 3)) != 0 {
			t.Fatalf("%s: G2 squared-length ratio = %v, want 3 or 1/3", label, ratio)
		}
	}
}
