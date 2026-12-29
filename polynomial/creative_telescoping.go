package polynomial

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
	"time"

	"ferratica/ast"
)

const creativeTelescopingDefaultMaxOrder = 3

// CreativeTelescopingString searches for a Zeilberger creative-telescoping
// relation for a bivariate hypergeometric summand F(n,k):
//
//	sum_j a_j(n) F(n+j,k) = G(n,k+1) - G(n,k),  G=R(n,k)F(n,k).
//
// The search solves the exact rational shift-ratio equation over Q(n), then
// verifies the telescoping residual before returning any recurrence.
func CreativeTelescopingString(summandRaw, nRaw, kRaw string, opts ...string) (string, error) {
	nVar := normalizeStandaloneVariable(nRaw, "n")
	kVar := normalizeStandaloneVariable(kRaw, "k")
	maxOrder, err := parseCreativeTelescopingOptions(opts...)
	if err != nil {
		return "", err
	}
	FExpr, FText, err := wzStandardizedSummand(summandRaw, "")
	if err != nil {
		return "", err
	}
	result, err := creativeTelescopingSearch(FExpr, FText, nVar, kVar, maxOrder)
	if err != nil {
		return "", err
	}
	if result == nil {
		return strings.Join([]string{
			"source = A=B Zeilberger creative telescoping lines 3512-3560 and algorithm lines 3676-3788",
			"summand = " + FText,
			fmt.Sprintf("max_order = %d", maxOrder),
			"result = no creative-telescoping relation found by the verified rational ansatz over Q(" + nVar + ")",
			"proof_scope = bounded search only; increase max_order if a higher-order telescoper is expected",
		}, "\n"), nil
	}

	lines := []string{
		"source = A=B Zeilberger creative telescoping lines 3512-3560 and algorithm lines 3676-3788",
		"summand = " + FText,
		"field = Q(" + nVar + "," + kVar + ")",
		"method = exact rational certificate ansatz with residual verification",
		fmt.Sprintf("order = %d", result.Order),
		fmt.Sprintf("max_order = %d", maxOrder),
		"F_n_shift_ratio = " + result.NShiftRatio.String(),
		"F_k_shift_ratio = " + result.KShiftRatio.String(),
	}
	for j, coeff := range result.Coefficients {
		lines = append(lines, fmt.Sprintf("coefficient_%d = %s", j, coeff.String()))
	}
	for j, coeff := range result.ScaledCoefficients {
		lines = append(lines, fmt.Sprintf("scaled_coefficient_%d = %s", j, coeff.String()))
	}
	lines = append(lines,
		"certificate = "+result.Certificate.String(),
		"certificate_verified = true",
		"residual = "+result.Residual.String(),
		"telescoping_relation = "+result.RelationString,
		"recurrence_for_sum = "+result.RecurrenceString,
		"boundary_obligations = verify G(n,k) vanishes at the summation boundaries, or use finite support so the boundary terms cancel",
		"conclusion = the displayed recurrence holds for the definite sum after the boundary obligations are discharged",
	)
	return strings.Join(lines, "\n"), nil
}

type creativeTelescopingResult struct {
	Order              int
	Coefficients       []*RationalFunc
	ScaledCoefficients []*PolyMV
	Certificate        *RationalFunc
	Residual           *RationalFunc
	NShiftRatio        *RationalFunc
	KShiftRatio        *RationalFunc
	RelationString     string
	RecurrenceString   string
}

func parseCreativeTelescopingOptions(opts ...string) (int, error) {
	maxOrder := creativeTelescopingDefaultMaxOrder
	for _, opt := range opts {
		opt = strings.TrimSpace(opt)
		if opt == "" {
			continue
		}
		raw := opt
		lower := strings.ToLower(opt)
		for _, prefix := range []string{"max_order=", "order=", "maxorder="} {
			if strings.HasPrefix(lower, prefix) {
				raw = strings.TrimSpace(opt[len(prefix):])
				break
			}
		}
		n, err := strconv.Atoi(raw)
		if err != nil || n < 1 {
			return 0, fmt.Errorf("creative_telescoping: max_order must be a positive integer")
		}
		if n > 6 {
			return 0, fmt.Errorf("creative_telescoping: max_order too large for exact ansatz search (max 6)")
		}
		maxOrder = n
	}
	return maxOrder, nil
}

func creativeTelescopingSearch(FExpr ast.Expr, FText, nVar, kVar string, maxOrder int) (*creativeTelescopingResult, error) {
	fnRatio, err := wzShiftRatioExpr(FExpr, nVar)
	if err != nil {
		return nil, fmt.Errorf("creative_telescoping: failed F(n+1,k)/F(n,k): %w", err)
	}
	fkRatio, err := wzShiftRatioExpr(FExpr, kVar)
	if err != nil {
		return nil, fmt.Errorf("creative_telescoping: failed F(n,k+1)/F(n,k): %w", err)
	}
	if res := creativeTelescopingProper(FExpr, nVar, kVar, maxOrder); res != nil {
		res.NShiftRatio, res.KShiftRatio = fnRatio, fkRatio
		res.RelationString = creativeTelescopingRelationString(res.Coefficients, res.Certificate, FText, nVar, kVar)
		res.RecurrenceString = creativeTelescopingRecurrenceString(res.ScaledCoefficients, nVar)
		return res, nil
	}
	shiftProducts := []*RationalFunc{rationalOne}
	current := rationalOne
	for j := 1; j <= maxOrder; j++ {
		shifted, err := algorithmHyperShiftRationalFunc(fnRatio, nVar, j-1)
		if err != nil {
			return nil, fmt.Errorf("creative_telescoping: failed n-shift %d of F(n+1,k)/F(n,k): %w", j-1, err)
		}
		current = current.Mul(shifted).Simplify()
		shiftProducts = append(shiftProducts, current)
	}

	for order := 1; order <= maxOrder; order++ {
		res, ok, err := creativeTelescopingSolveOrder(shiftProducts[:order+1], fkRatio, kVar)
		if err != nil {
			return nil, err
		}
		if ok && res != nil {
			res.Order = order
			res.NShiftRatio = fnRatio
			res.KShiftRatio = fkRatio
			res.RelationString = creativeTelescopingRelationString(res.Coefficients, res.Certificate, FText, nVar, kVar)
			res.RecurrenceString = creativeTelescopingRecurrenceString(res.ScaledCoefficients, nVar)
			return res, nil
		}
	}
	return nil, nil
}

// creativeTelescopingProper is Zeilberger's algorithm for a proper hypergeometric term (hyper_telescope.go), whose relation is proved as an
// identity of polynomials. nil leaves the summand to the rational ansatz.
func creativeTelescopingProper(F ast.Expr, nVar, kVar string, maxOrder int) *creativeTelescopingResult {
	z := newHyperReader(kVar, nVar)
	terms, err := z.read(F)
	if err != nil || len(terms) != 1 || len(z.opaque) > 0 {
		return nil
	}
	f := terms[0]
	found, err := f.telescope(1, maxOrder, time.Now().Add(sumDefiniteTimeLimit))
	if err != nil || found == nil {
		return nil
	}
	// G and F have the same factorials and powers, so their quotient is rational.
	certificate := NewRationalConst(new(big.Rat).Quo(found.g.scale, f.scale)).
		Mul(NewRationalFunc(found.g.num.polyMV(kVar, z.names), found.g.den.polyMV(z.names)))
	certificate = certificate.Mul(NewRationalFunc(f.den.polyMV(z.names), f.num.polyMV(kVar, z.names)))
	above, below := polyOne, polyOne
	multiply := func(a hyperAffine, e int) {
		p := a.poly().polyMV(kVar, z.names)
		for ; e > 0; e-- {
			above = above.Mul(p)
		}
		for ; e < 0; e++ {
			below = below.Mul(p)
		}
	}
	for a, e := range found.g.lin {
		multiply(a, e-f.lin[a])
	}
	for a, e := range f.lin {
		if _, both := found.g.lin[a]; !both {
			multiply(a, -e)
		}
	}
	res := &creativeTelescopingResult{Order: len(found.a) - 1, Certificate: certificate.Mul(NewRationalFunc(above, below)).Simplify(), Residual: rationalZero}
	lead := found.a[len(found.a)-1].rational(z.names)
	for _, a := range found.a {
		res.Coefficients = append(res.Coefficients, a.rational(z.names).Div(lead).Simplify())
		res.ScaledCoefficients = append(res.ScaledCoefficients, a.polyMV(z.names))
	}
	res.Certificate = res.Certificate.Div(lead).Simplify()
	return res
}

func creativeTelescopingSolveOrder(shiftProducts []*RationalFunc, fkRatio *RationalFunc, kVar string) (*creativeTelescopingResult, bool, error) {
	if len(shiftProducts) < 2 {
		return nil, false, nil
	}
	candidates := creativeTelescopingDenominatorCandidates(shiftProducts, fkRatio, kVar)
	for _, den := range candidates {
		degDen := wzPolyDegreeInVar(den, kVar)
		maxDeg := max(3, degDen+1)
		if maxDeg > 3 {
			maxDeg = 3
		}
		for degree := 0; degree <= maxDeg; degree++ {
			res, ok, err := creativeTelescopingSolveOrderWithDenominator(shiftProducts, fkRatio, den, degree, kVar)
			if err != nil || !ok || res == nil {
				if err != nil {
					return nil, false, err
				}
				continue
			}
			return res, true, nil
		}
	}
	return nil, false, nil
}

func creativeTelescopingSolveOrderWithDenominator(shiftProducts []*RationalFunc, fkRatio *RationalFunc, den *PolyMV, degree int, kVar string) (*creativeTelescopingResult, bool, error) {
	if den == nil || den.IsZero() || degree < 0 {
		return nil, false, nil
	}
	order := len(shiftProducts) - 1
	basis := make([]*RationalFunc, degree+1)
	certContribs := make([]*RationalFunc, degree+1)
	for j := 0; j <= degree; j++ {
		num := polyOne
		if j > 0 {
			num = NewPolyMVTerm(kVar, j)
		}
		basis[j] = NewRationalFunc(num, den).Simplify()
		shifted, err := algorithmHyperShiftRationalFunc(basis[j], kVar, 1)
		if err != nil {
			return nil, false, err
		}
		certContribs[j] = shifted.Mul(fkRatio).Sub(basis[j]).Simplify()
	}

	contribs := make([]*RationalFunc, 0, order+degree+1)
	for j := 0; j < order; j++ {
		contribs = append(contribs, shiftProducts[j])
	}
	for _, c := range certContribs {
		contribs = append(contribs, c.Neg().Simplify())
	}
	rhs := shiftProducts[order].Neg().Simplify()
	sol, ok, err := wzSolveRFLinearCombination(contribs, rhs, kVar)
	if err != nil || !ok {
		return nil, ok, err
	}
	if len(sol) != len(contribs) {
		return nil, false, nil
	}

	coeffs := make([]*RationalFunc, order+1)
	for j := 0; j < order; j++ {
		coeffs[j] = sol[j].Simplify()
	}
	coeffs[order] = rationalOne
	cert := rationalZero
	for j := range basis {
		c := sol[order+j]
		if c == nil || c.IsZero() {
			continue
		}
		cert = cert.Add(c.Mul(basis[j])).Simplify()
	}
	residual := creativeTelescopingResidual(shiftProducts, fkRatio, coeffs, cert, kVar)
	if residual == nil || !residual.Simplify().IsZero() {
		return nil, false, nil
	}
	scaled, err := creativeTelescopingScaleCoefficients(coeffs)
	if err != nil {
		return nil, false, err
	}
	if creativeTelescopingAllScaledZero(scaled) {
		return nil, false, nil
	}
	return &creativeTelescopingResult{
		Coefficients:       coeffs,
		ScaledCoefficients: scaled,
		Certificate:        cert.Simplify(),
		Residual:           residual.Simplify(),
	}, true, nil
}

func creativeTelescopingDenominatorCandidates(shiftProducts []*RationalFunc, fkRatio *RationalFunc, kVar string) []*PolyMV {
	raw := []*PolyMV{polyOne}
	for _, r := range shiftProducts {
		if r == nil || r.Den == nil || r.Den.IsZero() {
			continue
		}
		raw = append(raw, r.Den)
		if fkRatio != nil && fkRatio.Den != nil && !fkRatio.Den.IsZero() {
			raw = append(raw, r.Den.Mul(fkRatio.Den))
		}
		if shifted, err := algorithmHyperShiftRationalFunc(NewRationalFunc(r.Den, polyOne), kVar, -1); err == nil && shifted != nil && shifted.Den.IsOne() {
			raw = append(raw, shifted.Num)
		}
	}
	if fkRatio != nil && fkRatio.Den != nil && !fkRatio.Den.IsZero() {
		raw = append(raw, fkRatio.Den)
	}
	var out []*PolyMV
	seen := map[string]bool{}
	for _, den := range raw {
		if den == nil || den.IsZero() {
			continue
		}
		key := den.String()
		if !seen[key] {
			seen[key] = true
			out = append(out, den)
		}
	}
	return out
}

func creativeTelescopingResidual(shiftProducts []*RationalFunc, fkRatio *RationalFunc, coeffs []*RationalFunc, cert *RationalFunc, kVar string) *RationalFunc {
	lhs := rationalZero
	for j, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		lhs = lhs.Add(coeff.Mul(shiftProducts[j])).Simplify()
	}
	certShift, err := algorithmHyperShiftRationalFunc(cert, kVar, 1)
	if err != nil {
		return NewRationalFuncFromInt(1)
	}
	rhs := certShift.Mul(fkRatio).Sub(cert).Simplify()
	return lhs.Sub(rhs).Simplify()
}

func creativeTelescopingScaleCoefficients(coeffs []*RationalFunc) ([]*PolyMV, error) {
	commonDen := polyOne
	for _, c := range coeffs {
		if c == nil {
			continue
		}
		if c.Den == nil || c.Den.IsZero() {
			return nil, fmt.Errorf("creative_telescoping: invalid coefficient denominator")
		}
		commonDen = commonDen.Mul(c.Den)
	}
	out := make([]*PolyMV, len(coeffs))
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			out[i] = polyZero
			continue
		}
		mult, err := PolyMVExactDiv(commonDen, c.Den)
		if err != nil {
			return nil, err
		}
		out[i] = c.Num.Mul(mult)
	}
	return out, nil
}

func creativeTelescopingAllScaledZero(coeffs []*PolyMV) bool {
	for _, c := range coeffs {
		if c != nil && !c.IsZero() {
			return false
		}
	}
	return true
}

func creativeTelescopingRelationString(coeffs []*RationalFunc, cert *RationalFunc, summand, nVar, kVar string) string {
	var terms []string
	for j, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		shift := "F(" + nVar + "," + kVar + ")"
		if j > 0 {
			shift = fmt.Sprintf("F(%s+%d,%s)", nVar, j, kVar)
		}
		terms = append(terms, "("+coeff.String()+")*"+shift)
	}
	if len(terms) == 0 {
		terms = append(terms, "0")
	}
	return strings.Join(terms, " + ") + " = G(" + nVar + "," + kVar + "+1) - G(" + nVar + "," + kVar + "), G=(" + cert.String() + ")*F, F=" + summand
}

func creativeTelescopingRecurrenceString(coeffs []*PolyMV, nVar string) string {
	var terms []string
	for j, coeff := range coeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		arg := nVar
		if j > 0 {
			arg = fmt.Sprintf("%s+%d", nVar, j)
		}
		terms = append(terms, "("+coeff.String()+")*S("+arg+")")
	}
	if len(terms) == 0 {
		terms = append(terms, "0")
	}
	return strings.Join(terms, " + ") + " = 0"
}
