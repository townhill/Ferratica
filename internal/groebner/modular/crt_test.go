package modular

import (
	"math/big"
	"slices"
	"testing"
)

// modImage returns the reduced image of the one-variable integer polynomial vals·x^exps modulo p,
// dropping the terms that vanish (as a modular basis would), made monic by the caller's choice of
// a leading value 1.
func modImage(exps []uint16, vals []*big.Int, p uint64) ModPoly {
	var g ModPoly
	for i, v := range vals {
		if r := modInt(v, p); r != 0 {
			g.Exps = append(g.Exps, exps[i])
			g.Coeffs = append(g.Coeffs, uint32(r))
		}
	}
	return g
}

// TestCRTDifferingSupports folds three primes whose images of x³ + A x² + B x + C have different
// supports (B ≡ 0 mod q1, C ≡ 0 mod q2), in several orders: every CRT value must equal the true
// coefficient modulo the product, and the support must be the union.
func TestCRTDifferingSupports(t *testing.T) {
	const q1, q2, q3 = 1073741827, 1073741831, 2147483647
	exps := []uint16{3, 2, 1, 0}
	A := big.NewInt(-123456789012345)
	B := new(big.Int).Mul(big.NewInt(q1), big.NewInt(98765))
	C := new(big.Int).Mul(big.NewInt(q2), big.NewInt(-4321))
	vals := []*big.Int{big.NewInt(1), A, B, C}
	cmp := func(a, b []uint16) int { return int(a[0]) - int(b[0]) }
	for _, ps := range [][]uint64{{q1, q2, q3}, {q2, q1, q3}, {q3, q2, q1}, {q1, q3, q2}} {
		c := newClass([]ModPoly{modImage(exps, vals, ps[0])}, 1, cmp, pool{workers: 1, serialBelow: defaultSerialBelow})
		m := big.NewInt(1)
		union := map[uint16]bool{}
		for _, p := range ps {
			img := modImage(exps, vals, p)
			for _, e := range img.Exps {
				union[e] = true
			}
			c.fold([]modResult{{p: p, basis: []ModPoly{img}}})
			m.Mul(m, new(big.Int).SetUint64(p))
			if c.m.Cmp(m) != 0 {
				t.Fatalf("%v: M = %v, want %v", ps, &c.m, m)
			}
			e := &c.elems[0]
			var want []uint16
			for _, x := range exps {
				if union[x] {
					want = append(want, x)
				}
			}
			if !slices.Equal(e.exps, want) {
				t.Fatalf("%v after %d: support %v, want %v", ps, p, e.exps, want)
			}
			for j, x := range e.exps {
				v := vals[slices.Index(exps, x)]
				w := new(big.Int).Mod(v, m)
				if e.vals[j].Cmp(w) != 0 {
					t.Fatalf("%v after %d: value of x^%d is %v, want %v", ps, p, x, &e.vals[j], w)
				}
			}
		}
		if e := &c.elems[0]; e.open != 4 {
			t.Fatalf("%v: %d open coefficients, want 4", ps, e.open)
		}
	}
}

// TestCRTSettledCoefficients: a settled coefficient that the next prime contradicts is reopened
// with the CRT value it stood for; one that agrees stays settled; one whose denominator the next
// prime divides is reopened.
func TestCRTSettledCoefficients(t *testing.T) {
	const q1, q2, q3 = 1073741827, 1073741831, 2147483647
	exps := []uint16{3, 2, 1, 0}
	A, B, C := big.NewInt(-1234567), big.NewInt(42), big.NewInt(7)
	vals := []*big.Int{big.NewInt(1), A, B, C}
	cmp := func(a, b []uint16) int { return int(a[0]) - int(b[0]) }
	c := newClass([]ModPoly{modImage(exps, vals, q1)}, 1, cmp, pool{workers: 1, serialBelow: defaultSerialBelow})
	for _, p := range []uint64{q1, q2} {
		c.fold([]modResult{{p: p, basis: []ModPoly{modImage(exps, vals, p)}}})
	}
	e := &c.elems[0]
	m12 := new(big.Int).Mul(big.NewInt(q1), big.NewInt(q2))
	// The right value for x²; for x a wrong integer that agrees modulo q1·q2; for 1 the fraction
	// (C·q3 + q1·q2)/q3, in lowest terms, which agrees with C modulo q1·q2 but has the denominator q3.
	wrong := new(big.Int).Add(B, m12)
	settle := func(j int, q *big.Rat) {
		e.rats[j] = q
		e.open--
	}
	settle(1, new(big.Rat).SetInt(A))
	settle(2, new(big.Rat).SetInt(wrong))
	u := new(big.Int).Mul(C, big.NewInt(q3))
	settle(3, new(big.Rat).SetFrac(u.Add(u, m12), big.NewInt(q3)))
	if e.rats[3].Denom().Cmp(big.NewInt(q3)) != 0 {
		t.Fatal("test setup: the x^0 value lost its denominator q3")
	}
	if residue(e.rats[3], m12).Cmp(new(big.Int).Mod(C, m12)) != 0 {
		t.Fatal("test setup: the x^0 value does not agree with C modulo q1·q2")
	}
	c.fold([]modResult{{p: q3, basis: []ModPoly{modImage(exps, vals, q3)}}})
	m := new(big.Int).Mul(m12, big.NewInt(q3))
	if e.rats[1] == nil || e.rats[1].Cmp(new(big.Rat).SetInt(A)) != 0 {
		t.Fatalf("the right value was reopened: %v", e.rats[1])
	}
	for _, j := range []int{2, 3} {
		if e.rats[j] != nil {
			t.Fatalf("term %d: a value the new prime contradicts stayed settled: %v", j, e.rats[j])
		}
		want := new(big.Int).Mod(vals[j], m)
		if e.vals[j].Cmp(want) != 0 {
			t.Fatalf("term %d reopened with %v, want %v", j, &e.vals[j], want)
		}
	}
	if e.open != 3 { // the leading 1 and x^1, x^0
		t.Fatalf("%d open coefficients, want 3", e.open)
	}
}
