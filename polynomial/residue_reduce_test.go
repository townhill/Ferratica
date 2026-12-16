package polynomial

import (
	"fmt"
	"math/big"
	"testing"
)

func TestResidueReduce(t *testing.T) {
	// Example: Integral of 1 / (x^2 - 2) dx
	// f = 1 / (x^2 - 2)
	// num = 1
	// den = x^2 - 2
	// D = d/dx

	num := NewPolyOverFieldConst(rationalOne)

	den := NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(1, 1)), 2)
	den = den.Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))

	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x": NewRationalFunc(polyOne, polyOne), // D(x) = 1
		},
	}

	logParts, isElem, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("ResidueReduce failed: %v", err)
	}

	if !isElem {
		t.Errorf("Expected elementary integral")
	}

	fmt.Printf("LogParts: %d\n", len(logParts))
	for i, part := range logParts {
		fmt.Printf("Part %d:\n", i)
		fmt.Printf("  CoeffPoly (s_i): %v\n", polyToString(part.CoeffPoly))
		fmt.Printf("  ArgPoly (g_i): %v\n", polyToString(part.ArgPoly))
	}

	// Expected:
	// s_i(z) should be related to roots +/- 1/sqrt(8)?
	// Let's trace:
	// d = x^2 - 2
	// a = 1
	// Dd = 2x
	// R = res_x(x^2 - 2, 1 - z*2x)
	//   = res_x(x^2 - 2, -2zx + 1)
	//   = (-2z)^2 * ( (1/(-2z))^2 - 2 ) ? No.
	// Resultant(A, B) where deg(A)=2, deg(B)=1.
	// R = LC(A)^deg(B) * B(root1) * B(root2)
	//   = 1^1 * (1 - 2z*sqrt(2)) * (1 - 2z*(-sqrt(2)))
	//   = (1 - 2z*sqrt(2)) * (1 + 2z*sqrt(2))
	//   = 1 - 8z^2
	// So r(z) = 1 - 8z^2.
	// Roots are z = +/- 1/sqrt(8).
	// Factorization over Q: 1 - 8z^2 is irreducible over Q?
	// No, 1 - 8z^2. Roots are +/- 1/(2sqrt(2)). Not in Q.
	// So it is irreducible over Q.
	// So we expect 1 LogPart with s_1(z) = -8z^2 + 1 (or similar).
	// And g_1(x, z) = gcd(x^2 - 2, 1 - 2zx).
	// This gcd depends on z.

	if len(logParts) != 1 {
		t.Errorf("Expected 1 LogPart, got %d", len(logParts))
	} else {
		s := logParts[0].CoeffPoly
		if s.Degree() != 2 {
			t.Errorf("Expected degree 2 for s_i, got %d", s.Degree())
		}
	}
}
