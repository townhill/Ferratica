package polynomial

import "testing"

func r2v09Poly(t *testing.T, expr string) *PolyMV {
	t.Helper()
	r := mustParseRational(t, expr)
	if !r.Den.IsConstant() {
		t.Fatalf("%q is not a polynomial", expr)
	}
	return r.Num
}

// assertGCDIs checks that g is a gcd of a and b whose expected value is want, up to a unit of
// Q: g divides both, and want and g divide each other.
func assertGCDIs(t *testing.T, a, b, g, want *PolyMV) {
	t.Helper()
	for _, operand := range []*PolyMV{a, b} {
		if _, err := PolyMVExactDiv(operand, g); err != nil {
			t.Fatalf("gcd %v does not divide %v: %v", g, operand, err)
		}
	}
	if _, err := PolyMVExactDiv(want, g); err != nil {
		t.Fatalf("gcd %v does not divide the expected gcd %v: %v", g, want, err)
	}
	if _, err := PolyMVExactDiv(g, want); err != nil {
		t.Fatalf("expected gcd %v does not divide the computed gcd %v: %v", want, g, err)
	}
}

func TestPolyMVGCDWithVariablesAbsentFromOneOperand(t *testing.T) {
	cases := []struct {
		name, a, b, want string
	}{
		{
			name: "numerator over K against a power of x^4+2 (the r2v09 shape)",
			a:    "y3*y2*x^8 - 64*y3*x^6 + 10*y3*y2*x^4 + 128*x^3 + 384*y3*x^2",
			b:    "2*x^8 + 8*x^4 + 8",
			want: "1",
		},
		{
			name: "common factor in the shared variable",
			a:    "(x^2 + 1)*(y*x + y^2 + 3)",
			b:    "(x^2 + 1)*(x - 5)",
			want: "x^2 + 1",
		},
		{
			name: "common factor divides every coefficient of the private variables",
			a:    "(x^4 + 2)*(y2*y3*x^3 + y3^2*x + y2 + 7)",
			b:    "(x^4 + 2)^2*x",
			want: "x^4 + 2",
		},
		{
			name: "a factor of only some coefficients is not common",
			a:    "(x^4 + 2)*y*x + (x - 1)*y^2",
			b:    "(x^4 + 2)*(x - 1)",
			want: "1",
		},
		{
			name: "private variables on both sides",
			a:    "(x + 1)*(y + x)",
			b:    "(x + 1)*(z - x)",
			want: "x + 1",
		},
		{
			name: "private variable sorting below the shared one",
			a:    "(x + 3)*(a*x + a^2 + 1)",
			b:    "(x + 3)^2",
			want: "x + 3",
		},
		{
			name: "two shared variables",
			a:    "(x*u + 1)*(y*x + u*y^2 + 2)",
			b:    "(x*u + 1)*(x - u)",
			want: "x*u + 1",
		},
		{
			name: "operands in the other order",
			a:    "(x^2 + 1)*(x - 5)",
			b:    "(x^2 + 1)*(y*x + y^2 + 3)",
			want: "x^2 + 1",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Arrange
			a, b, want := r2v09Poly(t, tc.a), r2v09Poly(t, tc.b), r2v09Poly(t, tc.want)

			// Act
			g, decided := polyMVGCDDecided(a, b)

			// Assert
			if !decided {
				t.Fatalf("gcd(%s, %s) was not decided", tc.a, tc.b)
			}
			assertGCDIs(t, a, b, g, want)
		})
	}
}

func TestPolyMVCoefficientsOverVariablesRegroups(t *testing.T) {
	// Arrange: p = (x^2 + 1)*y*z + 3*x*y + (x - 2), regrouped over the variable x.
	p := r2v09Poly(t, "(x^2 + 1)*y*z + 3*x*y + x - 2")

	// Act
	coeffs := polyMVCoefficientsOverVariables(p, map[string]bool{"x": true})

	// Assert
	want := map[string]bool{"x^2 + 1": true, "3*x": true, "x - 2": true}
	if len(coeffs) != len(want) {
		t.Fatalf("got %d coefficients %v, want %d", len(coeffs), coeffs, len(want))
	}
	for _, c := range coeffs {
		if !want[c.String()] {
			t.Fatalf("unexpected coefficient %v (all: %v)", c, coeffs)
		}
	}
}

func TestPolyMVGCDByAbsentVariablesDeclinesEqualVariableSets(t *testing.T) {
	a, b := r2v09Poly(t, "x*y + 1"), r2v09Poly(t, "x^2*y - 3")
	if _, ok := polyMVGCDByAbsentVariables(newPolyMVGCDContext(), a, b, 0); ok {
		t.Fatal("the rule applies only when one operand has a variable the other lacks")
	}
}
