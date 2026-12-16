package polynomial

// HyperellipticInfinityPellUnit is the Pell unit behind the torsion of [∞₊ − ∞₋] on y² = Q(x) over
// K = Q(params), for a caller that builds the logarithmic term itself (Ferratica-umy91).
//
// parametricInfinityTermResult finishes an anti-invariant differential with residues ONLY at
// infinity, and it emits r·s·log(A + (B/s)·y) only when s = sqrt(lc Q) lies in K. The algebraic
// package needs the same unit in two situations that function does not cover: the residues at
// infinity come together with finite residues (the finite log part is subtracted first), and
// sqrt(lc Q) need not lie in K (the term is then Trager's RootSum over s² = lc Q). Both need only
// the certificate itself, which this exposes.
//
// THE CERTIFICATE (Trager Ch.6 Sec 6.1-6.3, decided by decideParametricInfinityTorsion). With
// Qt = Q/lc(Q) monic, A² − Qt·B² = C for a nonzero C ∈ K, deg A = Order. For s² = lc(Q) the function
// f = A + (B/s)·y satisfies f·f̄ = C, so it is a unit at every finite place and
// div(f) = Order·(∞₋ − ∞₊) up to the labelling of the two places; Order is the order of the class.
// The decision pins Order by two good reductions (Thm 6.4 / Cor 6.5) and then finds the unit as a
// convergent of the continued fraction of sqrt(Qt) over K((1/x)) (every Pell solution is one).
//
// ok = false is "no unit": the class is non-torsion, the decision declined for resources, or Q is
// outside the contract (even degree >= 4, squarefree, coefficients in K). Why says which. It is
// never a verdict for the caller: a non-torsion class proves non-elementarity only together with
// the residue argument the caller does not make here.
func HyperellipticInfinityPellUnit(Q *PolyOverField) (A, B *PolyOverField, C *RationalFunc, order int, why string, ok bool) {
	if Q == nil || Q.IsZero() {
		return nil, nil, nil, 0, "empty radicand", false
	}
	dec := decideParametricInfinityTorsion(Q)
	if !dec.decided {
		return nil, nil, nil, 0, dec.description, false
	}
	if !dec.torsion {
		return nil, nil, nil, 0, "the class [∞₊ − ∞₋] is non-torsion: " + dec.description, false
	}
	if dec.pellA == nil || dec.pellB == nil || dec.pellC == nil || dec.pellC.IsZero() || dec.order < 1 {
		return nil, nil, nil, 0, "torsion without a usable Pell certificate (internal inconsistency)", false
	}
	return dec.pellA, dec.pellB, dec.pellC, dec.order, dec.description, true
}
