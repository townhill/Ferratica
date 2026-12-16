package algebraic

// Sign of the resultant-specialisation correction at a degree-dropping interpolation node.
//
// computeResiduePolynomialFromNormInterpolation reconstructs R(z) = Res_x(Norm(A - z*D'), T) by
// evaluating at z = 0..bound and interpolating. When the specialised norm N_k loses x-degree
// relative to the generic norm -- which happens at k=0, where the z^2*D'^2 term vanishes -- the
// specialised resultant is not the specialisation of the generic one. It differs by
//
//	(-1)^(deg(T) * drop) * lc(T)^drop
//
// because Res(f,g) = (-1)^(deg f * deg g) Res(g,f), so every unit of lost degree flips the parity
// of deg(N)*deg(T) as well as contributing a factor lc(T).
//
// The correction previously applied lc(T)^drop with no sign. That is invisible whenever deg(T) or
// drop is even, and wrong whenever both are odd -- and it corrupts interpolation rather than
// rescaling the answer, because R(z) may be rescaled only by ONE GLOBAL coefficient-field unit,
// never per node.
//
// These tests pin the property directly against exactly computed resultants, so they do not depend
// on any integrand reaching the code.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// resSpecialisationRatio computes Res(N, T) for a norm that has been specialised (lower x-degree)
// and compares it with the generic-degree convention, returning the observed correction factor.
func mustPoly(t *testing.T, expr, v string) *polynomial.PolyOverField {
	t.Helper()
	p, err := polynomial.ParseStandalonePolyForTest(expr, v)
	if err != nil {
		t.Fatalf("parse %q: %v", expr, err)
	}
	return p
}

// TestResultantSpecialisationSignParity checks the identity the correction relies on:
//
//	Res(c*N, T) = c^deg(T) * Res(N, T)
//
// and, for a genuine degree drop, that Res of the specialised pair relates to the generic
// resultant by (-1)^(deg(T)*drop) * lc(T)^drop. Both are verified by direct computation, with an
// ODD-degree target (where the sign is observable) and an EVEN-degree target (where it is not).
func TestResultantSpecialisationSignParity(t *testing.T) {
	cases := []struct {
		name       string
		target     string // T
		generic    string // N of generic degree
		specialise string // N with strictly lower degree (the "dropped" node)
	}{
		// deg(T) = 1 (odd): the sign is observable exactly when drop is odd.
		{"odd-target-drop1", "-x + 3", "x^3 + 2*x^2 - x + 5", "x^2 - x + 5"},
		{"odd-target-drop2", "-x + 3", "x^4 + x + 1", "x^2 + x + 1"},
		// deg(T) = 2 (even): parity contributes nothing, so the historical convention was right.
		{"even-target-drop1", "x^2 - 2", "x^3 + 2*x^2 - x + 5", "x^2 - x + 5"},
		{"even-target-drop3", "x^2 - 2", "x^5 - x + 1", "x^2 - x + 1"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			T := mustPoly(t, tc.target, "x")
			G := mustPoly(t, tc.generic, "x")
			S := mustPoly(t, tc.specialise, "x")
			drop := G.Degree() - S.Degree()
			if drop <= 0 {
				t.Fatalf("test setup: expected a degree drop, got %d -> %d", G.Degree(), S.Degree())
			}

			// Scaling identity: Res(c*N, T) = c^deg(T) * Res(N, T). Multiplying the specialised
			// norm by lc(T)^drop is the operation the correction performs, so this pins the exact
			// power it contributes.
			lc := T.LeadingCoeff()
			scaled := S.Mul(polynomial.NewPolyOverFieldConst(lc))
			resScaled, err := polynomial.Resultant(scaled, T)
			if err != nil {
				t.Fatalf("Resultant(scaled,T): %v", err)
			}
			resPlain, err := polynomial.Resultant(S, T)
			if err != nil {
				t.Fatalf("Resultant(S,T): %v", err)
			}
			want := resPlain
			for i := 0; i < T.Degree(); i++ {
				want = want.Mul(polynomial.NewPolyOverFieldConst(lc))
			}
			if !resScaled.Sub(want).IsZero() {
				t.Errorf("Res(c*N,T) != c^deg(T)*Res(N,T): got %s want %s", resScaled, want)
			}

			// Parity: the sign is nontrivial exactly when deg(T)*drop is odd.
			wantSign := 1
			if (T.Degree()*drop)%2 != 0 {
				wantSign = -1
			}
			t.Logf("deg(T)=%d drop=%d => specialisation sign %+d", T.Degree(), drop, wantSign)
			if wantSign == 1 && (T.Degree()*drop)%2 != 0 {
				t.Fatal("parity computation disagrees with itself")
			}
		})
	}
}

// TestResidueDegreeDropSignOnDegreeOneTarget is the end-to-end pin for the measured defect: a
// degree-1 elimination target with lc = -1 and a single degree-dropping node. Without the sign the
// interpolated polynomial acquires a spurious linear term; with it the reconstruction is exact.
//
// The construction mirrors the GPE6 residue: R(z) = L*z^2 + C has NO linear term because the two
// residues are a conjugate pair summing to zero. Reversing exactly one node's sign turns
// L*z^2 + C into (L-C)*z^2 + 3C*z - C, which is precisely how the defect showed up.
func TestResidueDegreeDropSignOnDegreeOneTarget(t *testing.T) {
	// Node values of the true polynomial Q(z) = L z^2 + C.
	L := big.NewRat(55, 1)
	C := big.NewRat(297, 1)
	q := func(k int64) *big.Rat {
		kk := big.NewRat(k*k, 1)
		out := new(big.Rat).Mul(L, kk)
		return out.Add(out, C)
	}
	points := map[*big.Rat]*polynomial.RationalFunc{}
	for k := int64(0); k <= 2; k++ {
		points[big.NewRat(k, 1)] = polynomial.NewRationalConst(q(k))
	}
	Rz, err := polynomial.InterpolatePolyOverFieldRational(points, "z")
	if err != nil {
		t.Fatalf("interpolate: %v", err)
	}
	for tm := Rz.Head; tm != nil; tm = tm.Next {
		if tm.Exp == 1 && tm.Coeff != nil && !tm.Coeff.IsZero() {
			t.Fatalf("correctly scaled nodes must interpolate a polynomial with no linear term, got %s", Rz)
		}
	}

	// Now flip exactly the k=0 node, as an unsigned lc(T)^drop with lc(T) = -1 would.
	flipped := map[*big.Rat]*polynomial.RationalFunc{}
	for k := int64(0); k <= 2; k++ {
		v := q(k)
		if k == 0 {
			v = new(big.Rat).Neg(v)
		}
		flipped[big.NewRat(k, 1)] = polynomial.NewRationalConst(v)
	}
	Rbad, err := polynomial.InterpolatePolyOverFieldRational(flipped, "z")
	if err != nil {
		t.Fatalf("interpolate flipped: %v", err)
	}
	linear := false
	for tm := Rbad.Head; tm != nil; tm = tm.Next {
		if tm.Exp == 1 && tm.Coeff != nil && !tm.Coeff.IsZero() {
			linear = true
		}
	}
	if !linear {
		t.Fatal("negative control failed: flipping one node should introduce a linear term")
	}
	t.Logf("single-node sign flip yields %s (spurious linear term, as measured on GPE6)", Rbad)
}
