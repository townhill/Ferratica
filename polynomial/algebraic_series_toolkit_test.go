package polynomial

import (
	"strings"
	"testing"
)

func TestAlgebraicSeriesDataCatalanBranchAndDFinite(t *testing.T) {
	got, err := AlgebraicSeriesDataString("y-1-x*y^2", "x", "y")
	if err != nil {
		t.Fatalf("AlgebraicSeriesDataString failed: %v", err)
	}
	for _, want := range []string{
		"The Concrete Tetrahedron Theorem 6.1",
		"degree_y = 2",
		"algebraic_extension = K(x)[y]/<m(x,y)>",
		"D(y)=-(D_xm)/(D_ym)",
		"branch_point_polynomial = Res_y(m,D_ym)",
		"quadratic_dfinite_equation =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestAlgebraicToDFiniteQuadraticSqrt(t *testing.T) {
	got, err := AlgebraicToDFiniteString("y^2-(1+x)", "x", "y")
	if err != nil {
		t.Fatalf("AlgebraicToDFiniteString failed: %v", err)
	}
	for _, want := range []string{
		"The Concrete Tetrahedron Theorem 6.1",
		"method = reduce y' in K(x)[y]/<m>",
		"dfinite_equation =",
		"D_x(y)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestPuiseuxNewtonSquareRootBranch(t *testing.T) {
	got, err := PuiseuxNewtonString("y^2-x", "x", "y")
	if err != nil {
		t.Fatalf("PuiseuxNewtonString failed: %v", err)
	}
	for _, want := range []string{
		"Puiseux/Newton polygon construction",
		"points = [(0,1), (2,0)]",
		"edge_1_alpha = 1/2",
		"edge_1_initial_equation =",
		"a^2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestPuiseuxNewtonCuspBranch(t *testing.T) {
	got, err := PuiseuxNewtonString("y^2-x^3", "x", "y")
	if err != nil {
		t.Fatalf("PuiseuxNewtonString failed: %v", err)
	}
	for _, want := range []string{
		"points = [(0,3), (2,0)]",
		"edge_1_alpha = 3/2",
		"a^2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestAlgebraicClosureDataResultantFormulas(t *testing.T) {
	got, err := AlgebraicClosureDataString()
	if err != nil {
		t.Fatalf("AlgebraicClosureDataString failed: %v", err)
	}
	for _, want := range []string{
		"The Concrete Tetrahedron Theorem 6.3",
		"sum = a(x)+b(x) is annihilated by Res_z(p(x,y-z), q(x,z))",
		"product = a(x)*b(x) is annihilated by Res_z(z^deg_y(p)*p(x,y/z), q(x,z))",
		"composition = if b(0)=0, then a(b(x)) is annihilated by Res_z(p(z,y), q(x,z))",
		"branch_points = roots of Res_y(m(x,y), D_y m(x,y))",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
