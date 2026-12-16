package polynomial

import "fmt"

// LinearConstraintsResult holds the output of the LinearConstraints algorithm.
//
// Bronstein §7.1, lines 8109-8129:
// Given a, b ∈ k[t] and g_1, ..., g_m ∈ k(t), produces:
//   - Q: polynomial parts q_1, ..., q_m ∈ k[t]
//   - M: constraint matrix such that any constant solution satisfies M·c = 0
type LinearConstraintsResult struct {
	Q []*PolyOverField // polynomial parts q_i = poly_part(d·g_i / d)
	M *RFMatrix        // constraint matrix from the remainder coefficients
}

// LinearConstraints implements the algorithm from Bronstein §7.1 (lines 8109-8129).
//
// Given a derivation D on k(t) and a, b ∈ k[t], g_1, ..., g_m ∈ k(t), returns
// q_1, ..., q_m ∈ k[t] and a matrix M with entries in k such that for any
// constant solution c_1, ..., c_m and polynomial solution p of
// aDp + bp = c_1·g_1 + ... + c_m·g_m, the c_i satisfy M·c = 0 and p satisfies
// aDp + bp = c_1·q_1 + ... + c_m·q_m.
func LinearConstraints(gNums, gDens []*PolyOverField) (*LinearConstraintsResult, error) {
	m := len(gNums)
	if m != len(gDens) {
		return nil, fmt.Errorf("LinearConstraints: gNums and gDens must have same length")
	}
	if m == 0 {
		return &LinearConstraintsResult{
			Q: nil,
			M: &RFMatrix{Rows: 0, Cols: 0},
		}, nil
	}

	// Step 1: d ← lcm(denominator(g_1), ..., denominator(g_m))
	denoms := make([]*PolyOverField, m)
	for i, d := range gDens {
		denoms[i] = normalizePolyOverFieldInput(d)
		if denoms[i].IsZero() {
			return nil, fmt.Errorf("LinearConstraints: g_%d has zero denominator", i+1)
		}
	}
	d, err := PolyLCMList(denoms)
	if err != nil {
		return nil, fmt.Errorf("LinearConstraints: lcm computation failed: %w", err)
	}

	// Step 2: For each i, compute d·g_i = d·(gNums[i]/gDens[i])
	// Then PolyDivide(d·g_i, d) → (q_i, r_i)
	qList := make([]*PolyOverField, m)
	rList := make([]*PolyOverField, m)

	for i := 0; i < m; i++ {
		num := normalizePolyOverFieldInput(gNums[i])
		// d·g_i = (d / gDens[i]) * gNums[i]
		dOverDi, rem, err := PolyDivide(d, denoms[i])
		if err != nil {
			return nil, fmt.Errorf("LinearConstraints: division d/denom_%d failed: %w", i+1, err)
		}
		if !rem.IsZero() {
			return nil, fmt.Errorf("LinearConstraints: d not multiple of denom_%d", i+1)
		}
		dgi := dOverDi.Mul(num) // d·g_i

		// PolyDivide(d·g_i, d) → (q_i, r_i)
		qi, ri, err := PolyDivide(dgi, d)
		if err != nil {
			return nil, fmt.Errorf("LinearConstraints: PolyDivide for g_%d failed: %w", i+1, err)
		}
		qList[i] = qi
		rList[i] = ri
	}

	// Step 3: Build constraint matrix M from coefficients of r_1, ..., r_m
	// M has rows indexed by degree (0..N) and columns indexed by g_i (1..m)
	maxDeg := -1
	for _, r := range rList {
		r = normalizePolyOverFieldInput(r)
		if !r.IsZero() && r.Degree() > maxDeg {
			maxDeg = r.Degree()
		}
	}

	var M *RFMatrix
	if maxDeg < 0 {
		// All remainders are zero — no constraints
		M = &RFMatrix{Rows: 0, Cols: m}
	} else {
		M = NewRFMatrix(maxDeg+1, m)
		for row := 0; row <= maxDeg; row++ {
			for col := 0; col < m; col++ {
				M.Set(row, col, getCoeffAtDegree(rList[col], row))
			}
		}
	}

	return &LinearConstraintsResult{Q: qList, M: M}, nil
}

// ParSPDEResult holds the output of the ParSPDE algorithm.
type ParSPDEResult struct {
	ABar *PolyOverField   // ā (possibly reduced a)
	BBar *PolyOverField   // b̄ = b + Da
	QBar []*PolyOverField // q̄_i = z_i - Dr_i
	R    []*PolyOverField // r_i (remainders from ExtendedEuclidean)
	NBar int              // n̄ = n - deg(a)
}

// ParSPDE implements the Parametric SPDE algorithm from Bronstein §7.1,
// Theorem 7.1.2 (lines 8416-8428).
//
// Given D on k[t], integer n, and a, b, q_1, ..., q_m ∈ k[t] with deg(a) > 0
// and gcd(a, b) = 1, returns (ā, b̄, q̄_1, ..., q̄_m, r_1, ..., r_m, n̄) such that
// for any solution c_1, ..., c_m ∈ Const(k) and q ∈ k[t] of degree at most n of
// aDq + bq = c_1·q_1 + ... + c_m·q_m, p = (q - c_1·r_1 - ... - c_m·r_m) / a
// has degree at most n̄ and satisfies āDp + b̄p = c_1·q̄_1 + ... + c_m·q̄_m.
func ParSPDE(a, b *PolyOverField, qList []*PolyOverField, D *DiffOperator, fieldVar string, n int) (*ParSPDEResult, error) {
	a = normalizePolyOverFieldInput(a)
	b = normalizePolyOverFieldInput(b)
	if a.IsZero() || a.Degree() <= 0 {
		return nil, fmt.Errorf("ParSPDE: a must have positive degree")
	}

	m := len(qList)
	rList := make([]*PolyOverField, m)
	zList := make([]*PolyOverField, m)

	// Step 1: For each i, solve b·r_i + a·z_i = q_i with deg(r_i) < deg(a)
	for i := 0; i < m; i++ {
		qi := normalizePolyOverFieldInput(qList[i])
		ri, zi, err := ExtendedEuclidean(b, a, qi)
		if err != nil {
			return nil, fmt.Errorf("ParSPDE: ExtendedEuclidean for q_%d failed: %w", i+1, err)
		}
		rList[i] = ri
		zList[i] = zi
	}

	// Step 2: Compute Da
	Da, err := D.DerivPolyOverField(a)
	if err != nil {
		return nil, fmt.Errorf("ParSPDE: D(a) failed: %w", err)
	}

	// Step 3: Compute q̄_i = z_i - Dr_i for each i
	qBar := make([]*PolyOverField, m)
	for i := 0; i < m; i++ {
		Dri, err := D.DerivPolyOverField(rList[i])
		if err != nil {
			return nil, fmt.Errorf("ParSPDE: D(r_%d) failed: %w", i+1, err)
		}
		qBar[i] = zList[i].Sub(Dri)
	}

	return &ParSPDEResult{
		ABar: a,
		BBar: b.Add(Da), // b̄ = b + Da
		QBar: qBar,
		R:    rList,
		NBar: n - a.Degree(),
	}, nil
}
