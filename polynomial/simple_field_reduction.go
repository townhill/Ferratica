package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
)

const (
	simplePresentationLLLMaxBits       = 20000
	simplePresentationMaxCandidates    = 16
	simplePresentationMaxTraceMoments  = 48
	simplePresentationMaxReductionDeg  = 160
	simplePresentationMinImproveFactor = 2
)

type simplePresentationReduction struct {
	MinPoly   *PolyOverField
	Elements  []*PolyOverField
	OldGenRep *PolyOverField
	Improved  bool
}

// reduceSimpleFieldPresentation tries to replace K=Q(theta), theta root of minPoly, by a
// smaller exact primitive element eta=h(theta). LLL is used only as a proposal mechanism: a
// candidate is accepted only if {1,eta,...,eta^(n-1)} is an invertible Q-basis and the old
// generator plus all carried elements are exactly transported to the new field.
func reduceSimpleFieldPresentation(minPoly *PolyOverField, elements []*PolyOverField) (*simplePresentationReduction, bool) {
	if minPoly == nil || minPoly.Degree() < 2 {
		return &simplePresentationReduction{MinPoly: minPoly, Elements: clonePolySlice(elements), OldGenRep: NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 1)}, true
	}
	D := minPoly.Degree()
	if D > simplePresentationMaxReductionDeg {
		return &simplePresentationReduction{MinPoly: minPoly, Elements: clonePolySlice(elements), OldGenRep: NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 1)}, true
	}
	oldSize := rationalPolyCoeffSize(minPoly)
	// Genuine polred: LLL-reduce the equation order ℤ[θ] under the positive-definite Minkowski
	// (T2) form built from the numeric complex embeddings, then fall back to the cheaper
	// indefinite trace-moment / shift heuristics.
	candidates := lllT2MinkowskiPrimitiveCandidates(minPoly)
	candidates = append(candidates, lllTraceMomentPrimitiveCandidates(minPoly)...)
	candidates = append(candidates, centeredGeneratorCandidates(minPoly)...)
	candidates = append(candidates, shiftedGeneratorCandidates(D)...)

	var best *simplePresentationReduction
	bestSize := oldSize
	for _, cand := range candidates {
		red, ok := buildSimplePresentationFromCandidate(minPoly, elements, cand)
		if !ok || red == nil || red.MinPoly == nil {
			continue
		}
		size := rationalPolyCoeffSize(red.MinPoly)
		if size*simplePresentationMinImproveFactor >= bestSize {
			continue
		}
		best = red
		bestSize = size
	}
	if best != nil {
		best.Improved = true
		return best, true
	}
	return &simplePresentationReduction{
		MinPoly:   minPoly,
		Elements:  clonePolySlice(elements),
		OldGenRep: NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), 1),
	}, true
}

func buildSimplePresentationFromCandidate(minPoly *PolyOverField, elements []*PolyOverField, etaCoeffs []*big.Rat) (*simplePresentationReduction, bool) {
	D := minPoly.Degree()
	if len(etaCoeffs) != D || rationalVectorIsConstant(etaCoeffs) {
		return nil, false
	}
	Lold := &lField{g: minPoly, tvar: "t"}
	eta := ratCoeffsToPolyOverField(etaCoeffs, "t")

	powers := make([]*PolyOverField, D+1)
	powers[0] = Lold.one()
	for i := 1; i <= D; i++ {
		powers[i] = Lold.mul(powers[i-1], eta)
	}
	A := make([][]*big.Rat, D)
	for r := 0; r < D; r++ {
		A[r] = make([]*big.Rat, D)
		for c := 0; c < D; c++ {
			A[r][c] = polyOverFieldToCoordVec(powers[c], D)[r]
		}
	}
	Ainv, inv := ratMatInverse(A)
	if !inv {
		return nil, false
	}
	coeffsMin := ratMatVec(Ainv, polyOverFieldToCoordVec(powers[D], D))
	newMin := NewPolyOverFieldMonomial("t", NewRationalConst(big.NewRat(1, 1)), D)
	for j := 0; j < D; j++ {
		if coeffsMin[j] == nil || coeffsMin[j].Sign() == 0 {
			continue
		}
		neg := new(big.Rat).Neg(coeffsMin[j])
		if j == 0 {
			newMin = newMin.Add(NewPolyOverFieldConst(NewRationalConst(neg)))
		} else {
			newMin = newMin.Add(NewPolyOverFieldMonomial("t", NewRationalConst(neg), j))
		}
	}
	if newMin.Degree() != D || !isSquarefreeOverQ(newMin) {
		return nil, false
	}

	oldTheta := make([]*big.Rat, D)
	for i := range oldTheta {
		oldTheta[i] = new(big.Rat)
	}
	oldTheta[1] = big.NewRat(1, 1)
	oldGenRep := ratCoeffsToPolyOverField(ratMatVec(Ainv, oldTheta), "t")

	Lnew := &lField{g: newMin, tvar: "t"}
	oldCoef, _, okOld := rationalCoeffsByDegree(minPoly)
	if !okOld || !Lnew.evalRat(oldCoef, oldGenRep).IsZero() {
		return nil, false
	}

	newElems := make([]*PolyOverField, 0, len(elements))
	for _, el := range elements {
		oldCoords := polyOverFieldToCoordVec(el, D)
		mapped := ratCoeffsToPolyOverField(ratMatVec(Ainv, oldCoords), "t")
		// Verify transport: el(theta_old) equals mapped(eta) after substituting theta_old.
		reconstructed, ok := Lnew.evalPoly(el, oldGenRep)
		if !ok {
			return nil, false
		}
		if !Lnew.reduce(reconstructed.Sub(mapped)).IsZero() {
			return nil, false
		}
		newElems = append(newElems, Lnew.reduce(mapped))
	}

	return &simplePresentationReduction{
		MinPoly:   newMin,
		Elements:  newElems,
		OldGenRep: Lnew.reduce(oldGenRep),
		Improved:  true,
	}, true
}

// lllT2MinkowskiPrimitiveCandidates implements the core of polred: it LLL-reduces the equation
// order ℤ[θ] (θ a root of the monic minPoly) under the positive-definite Minkowski T2 form
// T2(x) = Σ_k |σ_k(x)|², where σ_k are the complex embeddings (roots of minPoly). Real roots
// contribute one coordinate, each complex-conjugate pair contributes (√2·Re, √2·Im) once, so the
// embedding has degree D and T2 is the squared Euclidean norm. The basis row for θ^i is
// [ e_i (the coefficient block) | round(scale · embedding(θ^i)) ]; after LLL the coefficient
// block of each short row gives a small-height primitive-element candidate η = Σ c_i θ^i.
// Numerics only PROPOSE — every candidate is verified exactly downstream.
func lllT2MinkowskiPrimitiveCandidates(minPoly *PolyOverField) [][]*big.Rat {
	coef, D, ok := rationalCoeffsByDegree(minPoly)
	if !ok || D < 2 || coef[D].Sign() == 0 || D > simplePresentationMaxReductionDeg {
		return nil
	}
	// Descending monic float coefficients for the root finder.
	lead := new(big.Rat).Set(coef[D])
	desc := make([]float64, D+1)
	for i := 0; i <= D; i++ {
		f, _ := new(big.Rat).Quo(coef[D-i], lead).Float64()
		desc[i] = f
		if math.IsInf(f, 0) || math.IsNaN(f) {
			return nil
		}
	}
	res, err := bairstowRootsPolynomial(desc, 0.3141, -0.7182, 1e-13, 400)
	if err != nil || res == nil || len(res.Roots) != D {
		return nil
	}
	roots := res.Roots

	// Representatives: real roots (single coordinate) and one per conjugate pair (Im > 0).
	imTol := func(r complex128) float64 { return 1e-7 * (1 + cmplx.Abs(r)) }
	var reps []int
	for k, r := range roots {
		if math.Abs(imag(r)) <= imTol(r) {
			reps = append(reps, k)
		} else if imag(r) > 0 {
			reps = append(reps, k)
		}
	}
	// Precompute powers r_k^i for each representative root.
	powTable := make([][]complex128, len(reps))
	for kk, k := range reps {
		powTable[kk] = make([]complex128, D)
		powTable[kk][0] = 1
		for i := 1; i < D; i++ {
			powTable[kk][i] = powTable[kk][i-1] * roots[k]
		}
	}
	// embedding(θ^i): real D-vector.
	embedding := func(i int) []float64 {
		out := make([]float64, 0, D)
		for kk, k := range reps {
			ri := powTable[kk][i]
			if math.Abs(imag(roots[k])) <= imTol(roots[k]) {
				out = append(out, real(ri))
			} else {
				out = append(out, math.Sqrt2*real(ri), math.Sqrt2*imag(ri))
			}
		}
		return out
	}
	embDim := 0
	for _, k := range reps {
		if math.Abs(imag(roots[k])) <= imTol(roots[k]) {
			embDim++
		} else {
			embDim += 2
		}
	}
	if embDim != D {
		return nil // conjugate structure not resolved at this precision
	}

	const scaleBits = 24
	scale := new(big.Float).SetMantExp(big.NewFloat(1), scaleBits)
	basis := make([][]*big.Int, D)
	for i := 0; i < D; i++ {
		row := make([]*big.Int, D+embDim)
		for j := 0; j < D; j++ {
			row[j] = new(big.Int)
		}
		row[i].SetInt64(1)
		emb := embedding(i)
		for j, e := range emb {
			if math.IsInf(e, 0) || math.IsNaN(e) {
				return nil
			}
			bf := new(big.Float).Mul(big.NewFloat(e), scale)
			z, _ := bf.Int(nil)
			row[D+j] = z
		}
		basis[i] = row
	}
	reduced, err := LLLReduceIntBasisBounded(basis, simplePresentationLLLMaxBits)
	if err != nil {
		return nil
	}
	var out [][]*big.Rat
	seen := map[string]bool{}
	for _, rrow := range reduced {
		if len(out) >= simplePresentationMaxCandidates {
			break
		}
		c := make([]*big.Rat, D)
		for i := 0; i < D; i++ {
			c[i] = new(big.Rat).SetInt(rrow[i])
		}
		if rationalVectorIsConstant(c) {
			continue
		}
		key := rationalVectorKey(c)
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, c)
	}
	return out
}

func lllTraceMomentPrimitiveCandidates(minPoly *PolyOverField) [][]*big.Rat {
	D := minPoly.Degree()
	if D < 2 {
		return nil
	}
	momentCount := D
	if momentCount > simplePresentationMaxTraceMoments {
		momentCount = simplePresentationMaxTraceMoments
	}
	moments, ok := tracePowerSums(minPoly, D-1+momentCount)
	if !ok {
		return nil
	}
	colDens := make([]*big.Int, momentCount)
	for j := 0; j < momentCount; j++ {
		colDens[j] = big.NewInt(1)
		for i := 0; i < D; i++ {
			colDens[j] = lllLCM(colDens[j], moments[i+j].Denom())
		}
	}
	basis := make([][]*big.Int, D)
	for i := 0; i < D; i++ {
		row := make([]*big.Int, D+momentCount)
		for j := 0; j < D; j++ {
			row[j] = new(big.Int)
		}
		row[i].SetInt64(1)
		for j := 0; j < momentCount; j++ {
			scaled := new(big.Rat).Mul(moments[i+j], new(big.Rat).SetInt(colDens[j]))
			row[D+j] = new(big.Int).Set(scaled.Num())
		}
		basis[i] = row
	}
	reduced, err := LLLReduceIntBasisBounded(basis, simplePresentationLLLMaxBits)
	if err != nil {
		return nil
	}
	var out [][]*big.Rat
	seen := map[string]bool{}
	for _, row := range reduced {
		if len(out) >= simplePresentationMaxCandidates {
			break
		}
		c := make([]*big.Rat, D)
		for i := 0; i < D; i++ {
			c[i] = new(big.Rat).SetInt(row[i])
		}
		if rationalVectorIsConstant(c) {
			continue
		}
		key := rationalVectorKey(c)
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, c)
	}
	return out
}

func shiftedGeneratorCandidates(D int) [][]*big.Rat {
	var out [][]*big.Rat
	for _, shift := range []int64{-12, -10, -8, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 8, 10, 12} {
		c := make([]*big.Rat, D)
		for i := range c {
			c[i] = new(big.Rat)
		}
		c[0] = big.NewRat(shift, 1)
		c[1] = big.NewRat(1, 1)
		out = append(out, c)
	}
	return out
}

func centeredGeneratorCandidates(minPoly *PolyOverField) [][]*big.Rat {
	D := minPoly.Degree()
	moments, ok := tracePowerSums(minPoly, 1)
	if !ok || len(moments) < 2 {
		return nil
	}
	mean := new(big.Rat).Quo(moments[1], big.NewRat(int64(D), 1))
	if mean.Sign() == 0 {
		return nil
	}
	var out [][]*big.Rat
	for _, delta := range []int64{0, -1, 1, -2, 2} {
		c := make([]*big.Rat, D)
		for i := range c {
			c[i] = new(big.Rat)
		}
		c[0] = new(big.Rat).Neg(mean)
		if delta != 0 {
			c[0].Add(c[0], big.NewRat(delta, 1))
		}
		c[1] = big.NewRat(1, 1)
		out = append(out, c)
	}
	return out
}

func tracePowerSums(minPoly *PolyOverField, maxPower int) ([]*big.Rat, bool) {
	coef, n, ok := rationalCoeffsByDegree(minPoly)
	if !ok || n < 1 || coef[n].Sign() == 0 {
		return nil, false
	}
	lead := new(big.Rat).Set(coef[n])
	a := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		a[i] = new(big.Rat).Quo(coef[i], lead)
	}
	s := make([]*big.Rat, maxPower+1)
	s[0] = big.NewRat(int64(n), 1)
	for k := 1; k <= maxPower; k++ {
		sum := new(big.Rat)
		limit := k - 1
		if limit > n-1 {
			limit = n - 1
		}
		for j := 1; j <= limit; j++ {
			sum.Add(sum, new(big.Rat).Mul(a[n-j], s[k-j]))
		}
		if k <= n {
			sum.Add(sum, new(big.Rat).Mul(big.NewRat(int64(k), 1), a[n-k]))
		} else {
			sum.Add(sum, new(big.Rat).Mul(a[0], s[k-n]))
		}
		s[k] = new(big.Rat).Neg(sum)
	}
	return s, true
}

func rationalPolyCoeffSize(p *PolyOverField) int {
	coef, _, ok := rationalCoeffsByDegree(p)
	if !ok {
		return 1 << 30
	}
	return minPolyCoeffSize(coef)
}

func rationalVectorIsConstant(v []*big.Rat) bool {
	if len(v) == 0 {
		return true
	}
	for i := 1; i < len(v); i++ {
		if v[i] != nil && v[i].Sign() != 0 {
			return false
		}
	}
	return true
}

func rationalVectorKey(v []*big.Rat) string {
	out := ""
	for _, x := range v {
		if x == nil {
			out += "0;"
		} else {
			out += x.RatString() + ";"
		}
	}
	return out
}

func clonePolySlice(in []*PolyOverField) []*PolyOverField {
	out := make([]*PolyOverField, len(in))
	copy(out, in)
	return out
}
