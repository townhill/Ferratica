package polynomial

import (
	"math/big"
	"testing"
)

func polyFromCoeffMap(varName string, coeffs map[int]int64) *PolyOverField {
	out := NewPolyOverFieldZero()
	for exp, c := range coeffs {
		if c == 0 {
			continue
		}
		coeff := NewRationalConst(big.NewRat(c, 1))
		if exp == 0 {
			out = out.Add(NewPolyOverFieldConst(coeff))
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(varName, coeff, exp))
	}
	return normalizePolyOverFieldInput(out)
}

func TestTryPolyDivideNewtonMonic_Exact(t *testing.T) {
	varName := "x"

	B := polyFromCoeffMap(varName, map[int]int64{
		18: 1,
		9:  3,
		1:  -2,
		0:  5,
	})
	QWant := polyFromCoeffMap(varName, map[int]int64{
		25: 1,
		11: -7,
		2:  3,
		0:  1,
	})
	RWant := polyFromCoeffMap(varName, map[int]int64{
		7: 4,
		1: -2,
		0: 6,
	})
	A := B.Mul(QWant).Add(RWant)

	qNewton, rNewton, ok := tryPolyDivideNewton(A, B, varName)
	if !ok {
		t.Fatalf("expected Newton division path to succeed")
	}
	if !qNewton.Sub(QWant).IsZero() {
		t.Fatalf("Newton quotient mismatch\nwant: %s\ngot:  %s", QWant, qNewton)
	}
	if !rNewton.Sub(RWant).IsZero() {
		t.Fatalf("Newton remainder mismatch\nwant: %s\ngot:  %s", RWant, rNewton)
	}

	q, r, err := PolyDivide(A, B)
	if err != nil {
		t.Fatalf("PolyDivide returned error: %v", err)
	}
	if !q.Sub(QWant).IsZero() {
		t.Fatalf("PolyDivide quotient mismatch\nwant: %s\ngot:  %s", QWant, q)
	}
	if !r.Sub(RWant).IsZero() {
		t.Fatalf("PolyDivide remainder mismatch\nwant: %s\ngot:  %s", RWant, r)
	}
}

func TestTryPolyDivideNewtonMonic_FallbackOnNonMonic(t *testing.T) {
	varName := "x"

	B := polyFromCoeffMap(varName, map[int]int64{
		18: 2,
		3:  1,
		0:  1,
	})
	QWant := polyFromCoeffMap(varName, map[int]int64{
		17: 1,
		6:  -3,
		0:  4,
	})
	RWant := polyFromCoeffMap(varName, map[int]int64{
		2: 5,
		0: -1,
	})
	A := B.Mul(QWant).Add(RWant)

	if _, _, ok := tryPolyDivideNewton(A, B, varName); ok {
		t.Fatalf("expected Newton path to reject non-monic divisor")
	}

	q, r, err := PolyDivide(A, B)
	if err != nil {
		t.Fatalf("PolyDivide returned error: %v", err)
	}
	if !q.Sub(QWant).IsZero() {
		t.Fatalf("fallback quotient mismatch\nwant: %s\ngot:  %s", QWant, q)
	}
	if !r.Sub(RWant).IsZero() {
		t.Fatalf("fallback remainder mismatch\nwant: %s\ngot:  %s", RWant, r)
	}
}

func TestPolyInverseModXkNewton(t *testing.T) {
	varName := "x"
	f := polyFromCoeffMap(varName, map[int]int64{
		2: 3,
		1: 2,
		0: 1,
	})
	const k = 10
	inv, ok := polyInverseModXkNewton(f, k, varName)
	if !ok {
		t.Fatalf("expected inverse modulo x^k to exist")
	}
	check := polyTruncateXk(f.Mul(inv), k, varName)
	one := NewPolyOverFieldConst(rationalOne)
	if !check.Sub(one).IsZero() {
		t.Fatalf("f*inv mod x^k != 1\nf: %s\ninv: %s\ncheck: %s", f, inv, check)
	}
}
