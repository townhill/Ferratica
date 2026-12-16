package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// Compact Lie group metadata.
//
// Source: Hall, "Lie Groups, Lie Algebras, and Representations", Chapters 11-13
// (CAS New Math Sources/Lie theory/). Cited results:
//
//   - Theorem 11.30 (Weyl Integral Formula)
//   - Proposition 13.10: pi_1(SO(n)) = Z/2 for n >= 3; pi_1(SO(2)) = Z
//   - Proposition 13.11: SU(n) is simply connected for n >= 2; pi_1(U(n)) = Z
//   - Proposition 13.12: the compact symplectic group Sp(n) is simply connected
//   - Corollary 13.20: when K is simply connected, every algebraically integral element is
//     analytically integral, so the two notions of "dominant integral" agree
//
// NOTHING here is tabulated from a reference table. The rank, root count, dimension, Weyl group
// order and the centre are all computed from the root system or the Cartan matrix; the familiar
// closed forms appear only in the tests, as independent cross-checks.

// lieCompactData bundles the computed invariants of the compact form.
type lieCompactData struct {
	rs        *lieRootSystem
	rank      int
	numRoots  int
	dimension int
	weylOrder *big.Int
	center    AbelianGroupDecomposition
	centerErr error
}

// lieWeylOrderFromOrbit computes |W| as the size of the Weyl orbit of rho.
//
// rho has all Dynkin labels equal to 1, so it is strictly dominant and therefore REGULAR: its
// stabiliser in W is trivial and the orbit is a torsor, giving |orbit| = |W| exactly. This is an
// honest computation of the group order rather than a formula lookup.
func lieWeylOrderFromOrbit(rs *lieRootSystem, limit int) (*big.Int, bool) {
	// NOTE lieWeylOrbit's second return is TRUNCATED, not "complete": a true value means the
	// enumeration hit the limit and the orbit is partial. Reading it the other way round reports
	// every orbit as unusable (which is at least safe) -- or, with the opposite mistake, would
	// return a partial orbit as the group order.
	orbit, truncated := lieWeylOrbit(rs, lieOnesWeight(rs.Rank), limit)
	if truncated || orbit == nil {
		return nil, false
	}
	return big.NewInt(int64(len(orbit))), true
}

// lieCenterOfSimplyConnected computes Z(K~) = P/Q as the cokernel of the Cartan matrix.
//
// The Cartan matrix expresses each simple root in the fundamental-weight basis, alpha_j =
// sum_i a_ij omega_i, so it IS the inclusion matrix of the root lattice Q into the weight lattice
// P. The centre of the simply connected compact group is P/Q, and its abelian group structure is
// the cokernel, obtained here from the integer Smith normal form. This distinguishes Z/4 from
// Z/2 x Z/2 for D_n (odd vs even rank), which a determinant alone cannot.
func lieCenterOfSimplyConnected(rs *lieRootSystem) (AbelianGroupDecomposition, error) {
	n := rs.Rank

	m := make([][]*big.Int, n)
	for i := 0; i < n; i++ {
		m[i] = make([]*big.Int, n)
		for j := 0; j < n; j++ {
			m[i][j] = big.NewInt(int64(rs.Cartan[i][j]))
		}
	}
	res, err := IntegerSmithNormalForm(m)
	if err != nil {
		return AbelianGroupDecomposition{}, err
	}
	return res.Cokernel, nil
}

func lieFormatAbelianGroup(g AbelianGroupDecomposition) string {
	var parts []string
	for i := 0; i < g.FreeRank; i++ {
		parts = append(parts, "Z")
	}
	for _, t := range g.Torsion {
		if t == nil || t.Cmp(big.NewInt(1)) == 0 {
			continue
		}
		parts = append(parts, "Z/"+t.String())
	}
	if len(parts) == 0 {
		return "trivial"
	}
	return strings.Join(parts, " x ")
}

func lieCompactDataFor(familyRaw, rankRaw string, orbitLimit int) (*lieCompactData, error) {
	family, rank, err := parseLieFamilyRank(familyRaw, rankRaw)
	if err != nil {
		return nil, err
	}
	rs, err := newLieRootSystem(family, rank)
	if err != nil {
		return nil, err
	}
	numRoots := 2 * len(rs.PositiveRoots)
	center, centerErr := lieCenterOfSimplyConnected(rs)
	out := &lieCompactData{
		rs:        rs,
		rank:      rank,
		numRoots:  numRoots,
		dimension: rank + numRoots,
		center:    center,
		centerErr: centerErr,
	}
	// |W| grows factorially (it is 2^(n-1) n! already for D_n), so enumerating the orbit of rho
	// stops being cheap quickly. Above this rank the enumeration is not attempted at all rather
	// than run up to the limit and discarded: the centre and the dimension, which need no orbit,
	// are still returned. Raising the bound only costs time, never correctness.
	const maxOrbitRank = 6
	if rank <= maxOrbitRank {
		if w, ok := lieWeylOrderFromOrbit(rs, orbitLimit); ok {
			out.weylOrder = w
		}
	}
	return out, nil
}

// LieCompactGroupDataString summarises the compact form: maximal torus, roots, dimension, Weyl
// group order, centre of the simply connected form, and the fundamental group of the adjoint form.
func LieCompactGroupDataString(familyRaw, rankRaw string) (string, error) {
	d, err := lieCompactDataFor(familyRaw, rankRaw, 200000)
	if err != nil {
		return "", err
	}
	fields := []string{
		fmt.Sprintf("family = %s", d.rs.Family),
		fmt.Sprintf("rank = maximal torus dimension = %d", d.rank),
		fmt.Sprintf("roots = %d", d.numRoots),
		fmt.Sprintf("dim K = rank + #roots = %d", d.dimension),
	}
	if d.weylOrder != nil {
		fields = append(fields, fmt.Sprintf("|W| = %s", d.weylOrder.String()))
	} else {
		fields = append(fields, "|W| = (orbit too large to enumerate at this rank)")
	}
	if d.centerErr != nil {
		fields = append(fields, fmt.Sprintf("center of the simply connected form = P/Q = "+
			"(not computed: %v)", d.centerErr))
	} else {
		fields = append(fields,
			fmt.Sprintf("center of the simply connected form = P/Q = %s", lieFormatAbelianGroup(d.center)),
			fmt.Sprintf("pi_1 of the adjoint form = P/Q = %s", lieFormatAbelianGroup(d.center)))
	}
	fields = append(fields, "pi_1 of the simply connected form = trivial")
	return strings.Join(fields, "; "), nil
}

// LieMaximalTorusString reports the maximal torus of the compact form.
//
// Hall Chapter 11 (torus theorem): every element of a connected compact group lies in some
// maximal torus, and all maximal tori are conjugate. The torus has dimension equal to the rank.
func LieMaximalTorusString(familyRaw, rankRaw string) (string, error) {
	d, err := lieCompactDataFor(familyRaw, rankRaw, 200000)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(
		"%s: maximal torus T = (S^1)^%d, dim T = rank = %d; dim K = %d, so dim K/T = %d "+
			"(torus theorem: all maximal tori are conjugate and their union is K)",
		d.rs.Family, d.rank, d.rank, d.dimension, d.dimension-d.rank), nil
}

// LieWeylGroupOrderString reports |W|, computed as the orbit of rho.
func LieWeylGroupOrderString(familyRaw, rankRaw string) (string, error) {
	d, err := lieCompactDataFor(familyRaw, rankRaw, 2000000)
	if err != nil {
		return "", err
	}
	if d.weylOrder == nil {
		return "", fmt.Errorf(
			"lie_weyl_group_order: the Weyl orbit of rho for %s exceeds the enumeration bound", d.rs.Family)
	}
	return fmt.Sprintf(
		"%s: |W| = %s (computed as the orbit of rho, which is regular so its stabiliser is trivial)",
		d.rs.Family, d.weylOrder.String()), nil
}

// LieWeylIntegralFormulaString states Hall Theorem 11.30 for this group, with |W| filled in.
func LieWeylIntegralFormulaString(familyRaw, rankRaw string) (string, error) {
	d, err := lieCompactDataFor(familyRaw, rankRaw, 2000000)
	if err != nil {
		return "", err
	}
	order := "|W|"
	if d.weylOrder != nil {
		order = d.weylOrder.String()
	}
	return fmt.Sprintf(
		"%s (Hall Thm 11.30): integral_K f(x) dx = (1/%s) * integral_T rho(t) * "+
			"integral_{K/T} f(y t y^-1) d[y] dt, where rho(t) = det(Ad_{t^-1}|_f - I) on the "+
			"orthogonal complement f of the Cartan subalgebra; for CLASS functions this collapses "+
			"to (1/%s) * integral_T f(t) |delta(t)|^2 dt with delta the Weyl denominator",
		d.rs.Family, order, order), nil
}

// LieAnalyticIntegralityString decides analytic integrality for a chosen compact form.
//
// Hall Corollary 13.20: for the SIMPLY CONNECTED form the analytically integral elements are
// exactly the algebraically integral ones, i.e. the whole weight lattice P. For the ADJOINT form
// the characters of the maximal torus are the root lattice Q, so a weight descends only when it
// lies in Q. This is precisely why the half-integer-spin representations of SU(2) do not descend
// to SO(3) = SU(2)/{+-I}.
func LieAnalyticIntegralityString(familyRaw, rankRaw, formRaw, weightRaw string) (string, error) {
	rs, weight, err := parseHighestWeightInput(familyRaw, rankRaw, weightRaw)
	if err != nil {
		return "", err
	}
	form := strings.ToLower(strings.TrimSpace(formRaw))
	switch form {
	case "sc", "simply_connected", "simplyconnected", "universal":
		form = "simply_connected"
	case "adjoint", "ad", "centerless":
		form = "adjoint"
	default:
		return "", fmt.Errorf(
			"lie_analytic_integrality: form must be simply_connected or adjoint, got %q", formRaw)
	}

	algebraic := lieWeightIntegral(weight)
	if !algebraic {
		return fmt.Sprintf(
			"%s: %s is NOT algebraically integral (its Dynkin labels are not all integers), so it is "+
				"analytically integral for no compact form", rs.Family, formatLieRatVector(weight)), nil
	}
	if form == "simply_connected" {
		return fmt.Sprintf(
			"%s: %s is analytically integral for the simply connected form (Hall Cor 13.20: for a "+
				"simply connected K the analytically integral elements are exactly the algebraically "+
				"integral ones, the full weight lattice P)", rs.Family, formatLieRatVector(weight)), nil
	}
	_, inRootLattice := lieFundamentalToSimpleInt(rs, weight)
	if inRootLattice {
		return fmt.Sprintf(
			"%s: %s IS analytically integral for the adjoint form (it lies in the root lattice Q, "+
				"which is the character lattice of the adjoint form's maximal torus)",
			rs.Family, formatLieRatVector(weight)), nil
	}
	return fmt.Sprintf(
		"%s: %s is algebraically integral but NOT analytically integral for the adjoint form (it lies "+
			"in P but not in the root lattice Q, so the representation does not descend from the "+
			"simply connected form)", rs.Family, formatLieRatVector(weight)), nil
}

// LieFundamentalGroupString reports pi_1 of a named classical compact group, with its citation.
func LieFundamentalGroupString(groupRaw, nRaw string) (string, error) {
	name := strings.ToUpper(strings.TrimSpace(strings.Trim(groupRaw, "\"'")))
	n, err := lieParsePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("lie_fundamental_group: %w", err)
	}
	switch name {
	case "SU":
		if n < 2 {
			return "", fmt.Errorf("lie_fundamental_group: SU(n) needs n >= 2")
		}
		return fmt.Sprintf("pi_1(SU(%d)) = trivial: SU(n) is simply connected for all n >= 2 "+
			"(Hall Prop 13.11)", n), nil
	case "U":
		return fmt.Sprintf("pi_1(U(%d)) = Z (Hall Prop 13.11)", n), nil
	case "SO":
		if n == 2 {
			return "pi_1(SO(2)) = Z: SO(2) is a circle (Hall Prop 13.10)", nil
		}
		if n < 2 {
			return "", fmt.Errorf("lie_fundamental_group: SO(n) needs n >= 2")
		}
		return fmt.Sprintf("pi_1(SO(%d)) = Z/2 for n >= 3 (Hall Prop 13.10); its double cover "+
			"Spin(%d) is simply connected", n, n), nil
	case "SP":
		return fmt.Sprintf("pi_1(Sp(%d)) = trivial: the COMPACT symplectic group is simply "+
			"connected for all n >= 1 (Hall Prop 13.12)", n), nil
	case "SPIN":
		if n < 3 {
			return "", fmt.Errorf("lie_fundamental_group: Spin(n) is considered for n >= 3")
		}
		return fmt.Sprintf("pi_1(Spin(%d)) = trivial: Spin(n) is the simply connected double "+
			"cover of SO(%d)", n, n), nil
	}
	return "", fmt.Errorf(
		"lie_fundamental_group: unknown compact group %q (supported: SU, U, SO, Sp, Spin)", groupRaw)
}

// LieCharacterOrthogonalityString evaluates the inner product <chi_lambda, chi_mu> of two
// irreducible characters.
//
// Hall Chapter 12: the irreducible characters are orthonormal in L^2(K), so the inner product is
// 1 when the highest weights agree and 0 otherwise. It is computed here rather than asserted:
// <chi_lambda, chi_mu> is the multiplicity of the TRIVIAL module in V(lambda) tensor V(mu)*, which
// the tensor decomposition already produces exactly.
func LieCharacterOrthogonalityString(familyRaw, rankRaw, lambdaRaw, muRaw string) (string, error) {
	rs, lambda, err := parseHighestWeightInput(familyRaw, rankRaw, lambdaRaw)
	if err != nil {
		return "", err
	}
	mu, err := parseRatList(muRaw, "second highest weight")
	if err != nil {
		return "", err
	}
	if len(mu) != rs.Rank {
		return "", fmt.Errorf("second highest weight must have length %d, got %d", rs.Rank, len(mu))
	}
	for _, w := range [][]*big.Rat{lambda, mu} {
		if !lieWeightIntegral(w) || !lieWeightDominant(w) {
			return "", fmt.Errorf(
				"lie_character_orthogonality: both highest weights must be dominant integral")
		}
	}

	muDual := lieDualLabels(lieFamilyLetter(rs.Family), rs.Rank, mu)
	constituents, err := lieDecomposeTensor(rs, lambda, muDual)
	if err != nil {
		return "", err
	}
	inner := 0
	zero := lieZeroWeightLabels(rs.Rank)
	for _, c := range constituents {
		if lieVecEqual(c.labels, zero) {
			inner = c.mult
			break
		}
	}

	same := lieVecEqual(lambda, mu)
	expected := 0
	if same {
		expected = 1
	}
	if inner != expected {
		return "", fmt.Errorf(
			"lie_character_orthogonality: computed <chi_%s, chi_%s> = %d but orthonormality of "+
				"irreducible characters (Hall Ch.12) requires %d",
			formatLieRatVector(lambda), formatLieRatVector(mu), inner, expected)
	}
	return fmt.Sprintf(
		"%s: <chi_%s, chi_%s> = %d (computed as the multiplicity of the trivial module in "+
			"V(lambda) tensor V(mu)*; the irreducible characters are orthonormal, Hall Ch.12)",
		rs.Family, formatLieRatVector(lambda), formatLieRatVector(mu), inner), nil
}
