package polynomial

// A proof over an algebraic curve treats the builder's constants as indeterminates. These integrands are elementary at
// the values the constants really take, so "Non-elementary" is false for them (Ferratica-hei75, PR 560 review).

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// TestAlgebraicProofsHoldAtTheConstantsValues: each integrand is an elementary one plus a term whose coefficient is a
// locally constant expression that is 0 on an interval (Re x > 0, or everywhere on the real line).
func TestAlgebraicProofsHoldAtTheConstantsValues(t *testing.T) {
	vanishing := []string{
		"(log(x^2)-2*log(x))",
		"(log((x^2+1)^2)-2*log(x^2+1))",
		"(arctan(x^2+1)+arccot(x^2+1)-pi/2)",
		"(arctan(x)+arccot(x)-pi/2)",
		"(exp(1)-e)",
	}
	shapes := []string{
		"sqrt(x^4+x^2+C*x)/x",           // sqrt(x^4+x^2)/x
		"sqrt(x^4+x^3+C*x)/x",           // sqrt(x^4+x^3)/x
		"(4*x^3+1)/sqrt(x^4+x+C*x^3)",   // D(2*sqrt(x^4+x))
		"(5*x^4+1)/(x^5+x+C*x^2)^(1/3)", // D((3/2)*(x^5+x)^(2/3))
		"1/sqrt(x^4+2*x^2+1+C*x)",       // 1/(x^2+1)
	}
	for _, c := range vanishing {
		for _, shape := range shapes {
			integrand := strings.ReplaceAll(shape, "C", c)
			t.Run(integrand, func(t *testing.T) {
				t.Parallel()
				got, err := IntegrateString(integrand, "x")
				if err == nil && strings.Contains(got, "Non-elementary") {
					t.Errorf("false proof %q: the integral is elementary where the constant is 0", got)
				}
			})
		}
	}
}

// TestAlgebraicProofsKeepTranscendentalConstants: one constant of known transcendental value is an indeterminate, and
// a declared parameter always is, so these proofs stand.
func TestAlgebraicProofsKeepTranscendentalConstants(t *testing.T) {
	for _, integrand := range []string{
		"sqrt(x^4+x^2+pi*x)/x",
		"sqrt(x^4+x^2+e*x)/x",
		"sqrt(x^4+x^2+log(2)*x)/x",
		"sqrt(x^4+x^2+exp(2)*x)/x",
		"sqrt(x^4+x^2+exp(-1/3)*x)/x",
		"sqrt(x^4+x^2+a*x)/x",
	} {
		got, err := IntegrateString(integrand, "x")
		if err != nil || !strings.Contains(got, "Non-elementary") {
			t.Errorf("%s: want the proof that it has no elementary antiderivative, got %q, %v", integrand, got, err)
		}
	}
}

// TestAlgebraicProofsKeepAlgebraicNumbers: the core computes with the relation of an algebraic number, so its proof
// stands. x/((x+c)*sqrt(x^4+1)) has the residue c/sqrt(c^4+1) up to sign at x = -c.
func TestAlgebraicProofsKeepAlgebraicNumbers(t *testing.T) {
	for _, integrand := range []string{
		"x/((x+sqrt(2))*sqrt(1+x^4))",
		"x/((x+2^(1/3))*sqrt(1+x^4))",
		"x/((x+2^(1/4))*sqrt(1+x^4))",
		"x*(x^2+1)^(1/3)/(x-sqrt(2))",
	} {
		t.Run(integrand, func(t *testing.T) {
			t.Parallel()
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("%s: %v", integrand, err)
			}
			if !strings.Contains(got, "Non-elementary") {
				t.Fatalf("%s: the proof is lost: %s", integrand, got)
			}
		})
	}
}

// TestAlgebraicProofsAtAlgebraicRelations: with a constant that is 0 by a relation between algebraic numbers, the
// integrand is elementary and no proof may say otherwise.
func TestAlgebraicProofsAtAlgebraicRelations(t *testing.T) {
	for _, zero := range []string{
		"(sqrt(2)*sqrt(3)-sqrt(6))", "((sqrt(2)+1)*(sqrt(2)-1)-1)", "(2^(1/3)*3^(1/3)-6^(1/3))", "((1+i)*(1-i)-2)",
		"(sqrt(3+2*sqrt(2))-1-sqrt(2))", "((2^(1/4))^2-sqrt(2))",
	} {
		for _, shape := range []string{"sqrt(x^4+x^2+C*x)/x", "1/sqrt(x+1)+C/sqrt(x^3+x+1)"} {
			integrand := strings.ReplaceAll(shape, "C", zero)
			t.Run(integrand, func(t *testing.T) {
				t.Parallel()
				if got, err := IntegrateString(integrand, "x"); err == nil && strings.Contains(got, "Non-elementary") {
					t.Fatalf("%s: false proof %q", integrand, got)
				}
			})
		}
	}
}

// TestAlgebraicConstantsFormField decides the relations themselves, as a field stores them.
func TestAlgebraicConstantsFormField(t *testing.T) {
	number := func(name, relation string) *AlgebraicNumber {
		e, errs := parser.Parse(relation)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", relation, errs)
		}
		r, err := NewFieldBuilder("x").Build(e)
		if err != nil {
			t.Fatalf("%s: %v", relation, err)
		}
		return &AlgebraicNumber{MinimalPoly: r.Num, Rep: NewPolyVar(name)}
	}
	c, d, g := number("c", "c^2-2"), number("d", "d^2-3"), number("g", "g^2-6")
	for _, tc := range []struct {
		name    string
		numbers []*AlgebraicNumber
		want    bool
	}{
		{"none", nil, true},
		{"sqrt(2)", []*AlgebraicNumber{c}, true},
		{"sqrt(2), sqrt(3)", []*AlgebraicNumber{c, d}, true},
		{"sqrt(2), sqrt(3), sqrt(6)", []*AlgebraicNumber{c, d, g}, false},
		{"2^(1/3)", []*AlgebraicNumber{number("h", "h^3-2")}, true},
		{"2^(1/3), 3^(1/3)", []*AlgebraicNumber{number("h", "h^3-2"), number("k", "k^3-3")}, true},
		{"2^(1/4) over sqrt(2)", []*AlgebraicNumber{c, number("q", "q^2-c")}, true},
		{"sqrt(3+2*sqrt(2)) over sqrt(2)", []*AlgebraicNumber{c, number("q", "q^2-3-2*c")}, false},
		{"a square", []*AlgebraicNumber{number("q", "q^2-4")}, false},
		{"sqrt(a)", []*AlgebraicNumber{number("q", "q^2-a")}, true},
	} {
		field := NewFieldBuilderWithParams("x", []string{"a"}).Field
		field.ConstField = &ConstantFieldSpec{AlgebraicConstants: tc.numbers}
		if got := algebraicConstantsFormField(field, nil); got != tc.want {
			t.Errorf("%s: %v, want %v", tc.name, got, tc.want)
		}
	}
}
