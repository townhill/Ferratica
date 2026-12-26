package polynomial

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

func linearlyIrreducible(t *testing.T, text string) bool {
	t.Helper()
	e, err := parseStandaloneExpr(text)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	g := newSpGens()
	p, err := spFromAST(e, g, false)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	vars, degs := spVarDegrees(p)
	return linearIrreducible(p, vars, degs)
}

func TestLinearIrreducible(t *testing.T) {
	for _, c := range []struct {
		text string
		want bool
	}{
		{"x+y", true}, {"x*y+1", true}, {"y^40+u*y^32+3", true}, {"x*(y^2+1)+y^3-2", true}, {"x*y*z+x+y+1", true}, {"x*(y+z)+y-z", true}, {"3*x+2", true},
		{"x*y+x+y+1", false}, {"x*(y^2-1)+(y-1)*(y+5)", false}, {"(x+y^3)*(y^2+z)", false}, {"(x+1)*(y*z-2)", false},
		{"x^2-y^2", false}, {"x^2+y^2", false}, // no variable of degree 1: not decided here
	} {
		if got := linearlyIrreducible(t, c.text); got != c.want {
			t.Errorf("%s: %v, want %v", c.text, got, c.want)
		}
	}
}

// No product of two polynomials is ever taken for an irreducible one.
func TestLinearIrreducibleNeverHoldsForProducts(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	polynomial := func(vars []string, terms, degree int) string {
		var out []string
		for range terms {
			term := fmt.Sprintf("(%d)", 1+r.Intn(12)-6*r.Intn(2))
			for range r.Intn(degree + 1) {
				term += "*" + vars[r.Intn(len(vars))]
			}
			out = append(out, term)
		}
		return "(" + strings.Join(out, "+") + ")"
	}
	for range 400 {
		others := []string{"y", "z"}
		a, b := polynomial(others, 1+r.Intn(3), 3), polynomial(others, 1+r.Intn(3), 3)
		// A factor that surely is no constant and no monomial.
		h := fmt.Sprintf("(%s^%d+%d*%s+%d)", "y", 1+r.Intn(5), r.Intn(4), "z", 1+r.Intn(5))
		text := fmt.Sprintf("(x*%s+%s+x*y^7+z^6)*%s", a, b, h)
		if linearlyIrreducible(t, text) {
			t.Fatalf("%s is a product", text)
		}
	}
}

// Polynomials of degree 1 in one variable and of a high degree in another.
func TestFactorPolynomialsOfDegreeOne(t *testing.T) {
	for _, c := range [][2]string{
		{"y^40+u*y^32", "y^32*(y^8 + u)"}, {"(y^40+u*y^32+1)*(y-u)", "-(u - y)*(y^40 + u*y^32 + 1)"}, {"x*y^30*z^20+7", "(x*y^30*z^20 + 7)"},
	} {
		got, err := FactorExprString(c[0])
		if err != nil {
			t.Errorf("%s: %v", c[0], err)
			continue
		}
		if got.Text != c[1] {
			t.Errorf("%s: %s, want %s", c[0], got.Text, c[1])
		}
	}
}
