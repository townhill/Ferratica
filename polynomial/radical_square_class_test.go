package polynomial

// Tests for radical_square_class.go (Ferratica-34h2): exact square testing and Kummer
// square-class solving over F = Q(params)(x). These are the algebraic core that
// radical_branch_transport.go's completeness claim rests on -- see that file's header comment.

import (
	"math/big"
	"testing"

	"ferratica/parser"
)

// buildSquareClassRF parses expr and builds it as a RationalFunc over Q(params)(x), failing the
// test on any error (mirrors the spec's NewFieldBuilderWithParams(...).BuildNormalized(...)
// pattern).
func buildSquareClassRF(t *testing.T, expr string, params []string) *RationalFunc {
	t.Helper()
	e, errs := parser.Parse(expr)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	fb := NewFieldBuilderWithParams("x", params)
	rf, err := fb.BuildNormalized(e)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	return rf
}

func TestExactSquareRootRF(t *testing.T) {
	trueCases := []struct {
		expr   string
		params []string
	}{
		{"a^4*x^2", []string{"a"}},
		{"4*a^2*x^2/(x+1)^2", []string{"a"}},
		{"x^2-2*x+1", nil},
		{"9/4", nil},
	}
	for _, tc := range trueCases {
		r := buildSquareClassRF(t, tc.expr, tc.params)
		root, ok := exactSquareRootRF(r)
		if !ok {
			t.Fatalf("exactSquareRootRF(%s): expected true, got false", tc.expr)
		}
		check := root.Mul(root).Sub(r)
		if check == nil || !check.Simplify().IsZero() {
			t.Fatalf("exactSquareRootRF(%s): root=%s does not square back (root^2-r = %v)", tc.expr, root.String(), check)
		}
	}

	falseCases := []struct {
		expr   string
		params []string
	}{
		{"a*x^2", []string{"a"}},
		{"2", nil},
		{"-4", nil},
		{"(x+1)^3", nil},
		{"x", nil},
	}
	for _, tc := range falseCases {
		r := buildSquareClassRF(t, tc.expr, tc.params)
		if _, ok := exactSquareRootRF(r); ok {
			t.Fatalf("exactSquareRootRF(%s): expected false, got true", tc.expr)
		}
	}
}

func TestSquareClassIndependence(t *testing.T) {
	for _, tc := range []struct {
		name   string
		gens   []string
		params []string
		indep  bool
	}{
		{"linear-triple", []string{"x", "x+1", "x+2"}, nil, true},
		{"x-and-cube", []string{"x", "x^3"}, nil, false},
		{"x-and-2x", []string{"x", "2*x"}, nil, true},
		{"x-and-4x", []string{"x", "4*x"}, nil, false},
		{"ax-and-x", []string{"a*x", "x"}, []string{"a"}, true},
		{"a2x-and-x", []string{"a^2*x", "x"}, []string{"a"}, false},
		{"x-and-negx", []string{"x", "-x"}, nil, true},
		{"x-negx-negone", []string{"x", "-x", "-1"}, nil, false},
	} {
		gens := make([]*RationalFunc, len(tc.gens))
		for i, g := range tc.gens {
			gens[i] = buildSquareClassRF(t, g, tc.params)
		}
		solver := &squareClassSolver{gens: gens}
		indep, ok := solver.independent()
		if !ok {
			t.Fatalf("%s: independent() failed (ok=false)", tc.name)
		}
		if indep != tc.indep {
			t.Fatalf("%s: independent() = %v, want %v", tc.name, indep, tc.indep)
		}
	}
}

func TestSquareClassExpress(t *testing.T) {
	t.Run("triple-product", func(t *testing.T) {
		gens := []*RationalFunc{
			buildSquareClassRF(t, "x", nil),
			buildSquareClassRF(t, "x+1", nil),
			buildSquareClassRF(t, "x+2", nil),
		}
		M := buildSquareClassRF(t, "x*(x+1)*(x+2)", nil)
		solver := &squareClassSolver{gens: gens}
		e, c, found, ok := solver.express(M)
		if !ok || !found {
			t.Fatalf("express: found=%v ok=%v", found, ok)
		}
		if !(e[0] && e[1] && e[2]) {
			t.Fatalf("express: e = %v, want (1,1,1)", e)
		}
		cc := c.Mul(c).Simplify()
		if !cc.Sub(NewRationalOne()).Simplify().IsZero() {
			t.Fatalf("express: c^2 = %s, want 1", cc.String())
		}
	})

	t.Run("parametric-square", func(t *testing.T) {
		gens := []*RationalFunc{
			buildSquareClassRF(t, "a", []string{"a"}),
			buildSquareClassRF(t, "a*x", []string{"a"}),
		}
		M := buildSquareClassRF(t, "a^2*x", []string{"a"})
		solver := &squareClassSolver{gens: gens}
		e, c, found, ok := solver.express(M)
		if !ok || !found {
			t.Fatalf("express: found=%v ok=%v", found, ok)
		}
		if !(e[0] && e[1]) {
			t.Fatalf("express: e = %v, want (1,1)", e)
		}
		cc := c.Mul(c).Simplify()
		if !cc.Sub(NewRationalOne()).Simplify().IsZero() {
			t.Fatalf("express: c^2 = %s, want 1", cc.String())
		}
	})

	t.Run("shifted-quadratic", func(t *testing.T) {
		gens := []*RationalFunc{
			buildSquareClassRF(t, "x+100", nil),
			buildSquareClassRF(t, "x+99", nil),
		}
		M := buildSquareClassRF(t, "x^2+199*x+9900", nil)
		solver := &squareClassSolver{gens: gens}
		e, c, found, ok := solver.express(M)
		if !ok || !found {
			t.Fatalf("express: found=%v ok=%v", found, ok)
		}
		if !(e[0] && e[1]) {
			t.Fatalf("express: e = %v, want (1,1)", e)
		}
		cc := c.Mul(c).Simplify()
		if !cc.Sub(NewRationalOne()).Simplify().IsZero() {
			t.Fatalf("express: c^2 = %s, want 1", cc.String())
		}
	})

	t.Run("not-found", func(t *testing.T) {
		gens := []*RationalFunc{buildSquareClassRF(t, "x", nil)}
		M := buildSquareClassRF(t, "x+1", nil)
		solver := &squareClassSolver{gens: gens}
		_, _, found, ok := solver.express(M)
		if !ok {
			t.Fatalf("express: ok=false, want ok=true found=false")
		}
		if found {
			t.Fatalf("express: found=true, want false (x+1 is not in the square class of x)")
		}
	})

	t.Run("scaled-linear", func(t *testing.T) {
		gens := []*RationalFunc{buildSquareClassRF(t, "2*x", nil)}
		M := buildSquareClassRF(t, "8*x", nil)
		solver := &squareClassSolver{gens: gens}
		e, c, found, ok := solver.express(M)
		if !ok || !found {
			t.Fatalf("express: found=%v ok=%v", found, ok)
		}
		if !e[0] {
			t.Fatalf("express: e = %v, want (1)", e)
		}
		cc := c.Mul(c).Simplify()
		four := NewRationalConst(big.NewRat(4, 1))
		if !cc.Sub(four).Simplify().IsZero() {
			t.Fatalf("express: c^2 = %s, want 4", cc.String())
		}
	})
}
