package polynomial

import (
	"maps"
	"math/rand"
	"slices"
	"strings"
	"testing"
	"time"
)

// factorsOf factors text and returns the factors with their multiplicities.
func factorsOf(t *testing.T, text string) map[string]int {
	t.Helper()
	res, err := FactorExprString(text)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	if difference, _, err := ExpandFlatString("(" + res.Text + ") - (" + text + ")"); err != nil || difference != "0" {
		t.Errorf("%s: the product %s differs by %s (%v)", text, res.Text, difference, err)
	}
	out := map[string]int{}
	for _, f := range res.Factors {
		out[f.Factor] = f.Multiplicity
	}
	return out
}

// TestFactorHomogeneousPolynomials has the lemniscate, on which the factorizer did not finish.
func TestFactorHomogeneousPolynomials(t *testing.T) {
	started := time.Now()
	for _, c := range []struct{ text, want string }{
		{"r^4*(c^2+s^2)^2 - a^2*r^2*(c^2-s^2)", "r^2*(c^4*r^2 + 2*c^2*r^2*s^2 + r^2*s^4 - a^2*c^2 + a^2*s^2)"},
		{"r^2*(c^2+s^2)^2 - a^2*(c^2-s^2)", "(c^4*r^2 + 2*c^2*r^2*s^2 + r^2*s^4 - a^2*c^2 + a^2*s^2)"},
		{"r^2*(c^2+s^2)^2 - a^2*(c^4-s^4)", "-(c^2 + s^2)*(a^2*c^2 - a^2*s^2 - c^2*r^2 - r^2*s^2)"},
		// A variable of weight 2 or 3 may not be set to 1.
		{"x^2-y", "(x^2 - y)"},
		{"x^3-y^2", "(x^3 - y^2)"},
		{"x^6-y^4", "(x^3 + y^2)*(x^3 - y^2)"},
		{"x^35-y^21", "(x^5 - y^3)*(x^30 + x^25*y^3 + x^20*y^6 + x^15*y^9 + x^10*y^12 + x^5*y^15 + y^18)"},
		{"4*x^2*y^2-9*z^4", "(2*x*y + 3*z^2)*(2*x*y - 3*z^2)"},
		{"x^5*y^2-z^3*w", "(x^5*y^2 - w*z^3)"},
	} {
		res, err := FactorExprString(c.text)
		if err != nil || res.Text != c.want {
			t.Errorf("%s: %+v (%v), want %s", c.text, res, err, c.want)
		}
		factorsOf(t, c.text)
	}
	if took := time.Since(started); took > 20*time.Second {
		t.Errorf("took %s", took)
	}
}

// TestFactorProductsOfHomogeneousPolynomials multiplies polynomials in u = p/q, irreducible over Q, with monomials p and q without
// a common variable whose exponents have no common divisor, and wants each of them back. The exponents of 2 and more are the ones
// that may not be set to 1.
func TestFactorProductsOfHomogeneousPolynomials(t *testing.T) {
	random := rand.New(rand.NewSource(29))
	monomials := [][2]string{{"x^2*z", "y^3*w"}, {"x^2", "y^3"}, {"x*y", "z*w"}, {"x^4", "y*z^2"}, {"x^3*y^2", "1"}, {"x^3", "y^5*z^2"}, {"a^2*b^2*c", "d^4"}}
	inU := []string{"(P - 2*Q)", "(P + Q)", "(3*P + 5*Q)", "(P^2 + P*Q + 7*Q^2)", "(P^2 - 2*Q^2)", "(P^3 - 5*Q^3)", "(2*P^2 + 3*Q^2)"}
	for range 60 {
		pq := monomials[random.Intn(len(monomials))]
		write := strings.NewReplacer("P", "("+pq[0]+")", "Q", "("+pq[1]+")")
		count := map[string]int{}
		var product []string
		for range 2 + random.Intn(3) {
			f := write.Replace(inU[random.Intn(len(inU))])
			product = append(product, f)
			own := factorsOf(t, f)
			for name, m := range own {
				if m != 1 || len(own) != 1 {
					t.Fatalf("%s is irreducible, got %v", f, own)
				}
				count[name]++
			}
		}
		text := strings.Join(product, "*")
		if got := factorsOf(t, text); !maps.Equal(got, count) {
			t.Errorf("%s: factors %v, want %v", text, got, count)
		}
	}
}

func TestSolvePowersOfTheUnknown(t *testing.T) {
	at := map[string]complex128{"a": 1.3, "b": 0.35, "c": 0.8, "s": 0.4, "t": 0.3}
	denominator := "/(2*c^4 + 4*c^2*s^2 + 2*s^4)"
	root := "sqrt(4*a^2*c^6 + 4*a^2*c^4*s^2 - 4*a^2*c^2*s^4 - 4*a^2*s^6))" + denominator
	needs := "c^2 + s^2 != 0"
	for _, r := range []solveRow{
		{"r^4*(c^2+s^2)^2 = a^2*r^2*(c^2-s^2)", "r", []string{"0", "(0 + " + root, "(0 - " + root}, []string{"", needs, needs}, at},
		{"x^3 = a", "x", []string{"cbrt(a)", "((-1 + sqrt(-3))/2)*cbrt(a)", "((-1 - sqrt(-3))/2)*cbrt(a)"}, nil, at},
		{"a*x^5 = x", "x", []string{"0", "(1/a)^(1/4)", "-(1/a)^(1/4)", "i*(1/a)^(1/4)", "-i*(1/a)^(1/4)"}, []string{"", "a != 0", "a != 0", "a != 0", "a != 0"}, at},
		{"x^4 + a*x^2 + b = 0", "x", []string{"sqrt((-a + sqrt(a^2 - 4*b))/(2))", "-sqrt((-a + sqrt(a^2 - 4*b))/(2))",
			"sqrt((-a - sqrt(a^2 - 4*b))/(2))", "-sqrt((-a - sqrt(a^2 - 4*b))/(2))"}, nil, at},
		// Rational coefficients, where the roots of degree 6 have no other closed form.
		{"x^6 - 3*x^3 + 1 = 0", "x", []string{
			"cbrt((3 + sqrt(5))/2)", "((-1 + sqrt(-3))/2)*cbrt((3 + sqrt(5))/2)", "((-1 - sqrt(-3))/2)*cbrt((3 + sqrt(5))/2)",
			"cbrt((3 - sqrt(5))/2)", "((-1 + sqrt(-3))/2)*cbrt((3 - sqrt(5))/2)", "((-1 - sqrt(-3))/2)*cbrt((3 - sqrt(5))/2)"}, nil, at},
		// These still come from the factors.
		{"x^3 - a^2*x = 0", "x", []string{"0", "a", "-a"}, nil, at},
		{"b*x^3 + a*b*x = 0", "x", []string{"0", "(0 + sqrt(-4*a))/(2)", "(0 - sqrt(-4*a))/(2)"}, nil, at},
	} {
		checkSolveRow(t, r)
	}
	// The lemniscate itself: r^2 = a^2*cos(2*t).
	res, err := SolveEquationString("(r^2*cos(t)^2+r^2*sin(t)^2)^2 = a^2*(r^2*cos(t)^2-r^2*sin(t)^2)", "r")
	if err != nil || len(res.Solutions) != 3 || !slices.Contains(res.Solutions, "0") {
		t.Fatalf("lemniscate: %+v (%v)", res, err)
	}
	for _, s := range res.Solutions[1:] {
		v, ok := systemValue("("+s+")^2 - a^2*cos(2*t)", at)
		if !ok || real(v)*real(v)+imag(v)*imag(v) > 1e-20 {
			t.Errorf("%s: %v", s, v)
		}
	}
}
