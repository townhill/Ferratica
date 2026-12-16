package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

func CFeasibilityString(polysRaw, varsRaw string) (string, error) {
	polys, vars, err := parseBlumPolynomialSystem(polysRaw, varsRaw)
	if err != nil {
		return "", err
	}
	res, err := complexPolynomialFeasibility(polys, vars)
	if err != nil {
		return "", err
	}
	return formatBlumFeasibilityResult(res), nil
}

func RFeasibilityString(polysRaw, varsRaw string) (string, error) {
	polys, vars, err := parseBlumPolynomialSystem(polysRaw, varsRaw)
	if err != nil {
		return "", err
	}
	res, err := realPolynomialFeasibility(polys, vars)
	if err != nil {
		return "", err
	}
	return formatBlumFeasibilityResult(res), nil
}

func FeasibilityString(polysRaw, varsRaw string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: feasibility([polys], [vars][, domain])")
	}
	domain := "C"
	if len(optArgs) == 1 {
		domain = strings.TrimSpace(optArgs[0])
	}
	switch strings.ToLower(domain) {
	case "c", "complex", "cc":
		return CFeasibilityString(polysRaw, varsRaw)
	case "r", "real", "rr":
		return RFeasibilityString(polysRaw, varsRaw)
	default:
		return "", fmt.Errorf("feasibility: domain must be C/complex or R/real")
	}
}

func NullstellensatzString(polysRaw, varsRaw string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: nullstellensatz([polys], [vars][, max_degree])")
	}
	polys, vars, err := parseBlumPolynomialSystem(polysRaw, varsRaw)
	if err != nil {
		return "", err
	}
	feas, err := complexPolynomialFeasibility(polys, vars)
	if err != nil {
		return "", err
	}
	if feas.Status == blumStatusProvedFeasible {
		return formatBlumFeasibilityResult(&blumFeasibilityResult{
			Status:    blumStatusProvedFeasible,
			Domain:    "C",
			Method:    "hilbert_nullstellensatz",
			Notes:     []string{"system has a complex root, so no infeasibility certificate exists"},
			BasisSize: feas.BasisSize,
		}), nil
	}
	maxDegree, err := nullstellensatzDegreeBound(polys, vars)
	if err != nil {
		return "", err
	}
	if len(optArgs) == 1 {
		maxDegree, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid maximum degree: %w", err)
		}
	}
	gs, degree, err := nullstellensatzCertificate(polys, vars, maxDegree)
	if err != nil {
		return "", err
	}
	certificate := make([]string, len(gs))
	for i, g := range gs {
		certificate[i] = fmt.Sprintf("g%d = %s", i+1, g.String())
	}
	return formatBlumFeasibilityResult(&blumFeasibilityResult{
		Status:      blumStatusProvedInfeasible,
		Domain:      "C",
		Method:      "effective_nullstellensatz",
		BasisSize:   feas.BasisSize,
		Certificate: append([]string{fmt.Sprintf("degree = %d", degree)}, certificate...),
	}), nil
}

func parseBlumPolynomialSystem(polysRaw, varsRaw string) ([]*PolyMV, []string, error) {
	polyExprs, err := parseBracketCSVList(polysRaw)
	if err != nil {
		return nil, nil, fmt.Errorf("invalid polynomial list: %w", err)
	}
	vars, err := parseBracketCSVList(varsRaw)
	if err != nil {
		return nil, nil, fmt.Errorf("invalid variable list: %w", err)
	}
	for i := range vars {
		vars[i] = strings.TrimSpace(vars[i])
		if vars[i] == "" {
			return nil, nil, fmt.Errorf("empty variable at index %d", i)
		}
		if !isStandaloneIdentifier(vars[i]) {
			return nil, nil, fmt.Errorf("invalid variable %q", vars[i])
		}
	}
	if len(vars) == 0 {
		return nil, nil, fmt.Errorf("variable list must be non-empty")
	}
	polys := make([]*PolyMV, 0, len(polyExprs))
	for _, expr := range polyExprs {
		expr = strings.TrimSpace(expr)
		if expr == "" {
			continue
		}
		p, err := parseStandalonePolyMV(expr, vars[0])
		if err != nil {
			return nil, nil, fmt.Errorf("%s: %w", expr, err)
		}
		if p == nil || p.IsZero() {
			continue
		}
		polys = append(polys, p)
	}
	if len(polys) == 0 {
		return nil, nil, fmt.Errorf("polynomial list must contain a non-zero polynomial")
	}
	return polys, vars, nil
}

func complexPolynomialFeasibility(polys []*PolyMV, vars []string) (*blumFeasibilityResult, error) {
	basis, err := blumReducedGroebnerBasis(polys, vars)
	if err != nil {
		return nil, err
	}
	if solveBasisHasNonZeroConstant(basis) {
		return &blumFeasibilityResult{
			Status:    blumStatusProvedInfeasible,
			Domain:    "C",
			Method:    "groebner_constant_basis",
			BasisSize: len(basis),
			Notes:     []string{"reduced Groebner basis contains a non-zero constant"},
		}, nil
	}
	return &blumFeasibilityResult{
		Status:    blumStatusProvedFeasible,
		Domain:    "C",
		Method:    "hilbert_nullstellensatz",
		BasisSize: len(basis),
		Notes:     []string{"reduced Groebner basis has no non-zero constant"},
	}, nil
}

func realPolynomialFeasibility(polys []*PolyMV, vars []string) (*blumFeasibilityResult, error) {
	cRes, err := complexPolynomialFeasibility(polys, vars)
	if err != nil {
		return nil, err
	}
	if cRes.Status == blumStatusProvedInfeasible {
		return &blumFeasibilityResult{
			Status:    blumStatusProvedInfeasible,
			Domain:    "R",
			Method:    "complex_obstruction",
			BasisSize: cRes.BasisSize,
			Notes:     []string{"complex infeasibility implies real infeasibility"},
		}, nil
	}
	if len(vars) == 1 {
		count, err := univariateRealCommonRootCount(polys, vars[0])
		if err != nil {
			return nil, err
		}
		status := blumStatusProvedInfeasible
		note := "squarefree gcd has no real roots"
		if count > 0 {
			status = blumStatusProvedFeasible
			note = fmt.Sprintf("squarefree gcd has %d real root(s)", count)
		}
		return &blumFeasibilityResult{
			Status: status,
			Domain: "R",
			Method: "sturm_on_common_gcd",
			Notes:  []string{note},
		}, nil
	}
	branches, err := solveZeroDimensionalRecursive(polys, vars, map[string]*RationalFunc{}, map[string]string{})
	if err == nil && len(branches) > 0 {
		return &blumFeasibilityResult{
			Status: blumStatusProvedFeasible,
			Domain: "R",
			Method: "exact_rational_solution_branch",
			Notes:  []string{fmt.Sprintf("found %d exact real/rational branch(es)", len(branches))},
		}, nil
	}
	if err != nil && !errors.Is(err, errSolveNotZeroDimensional) {
		return nil, err
	}
	return &blumFeasibilityResult{
		Status: blumStatusSemidecidableUnknown,
		Domain: "R",
		Method: "exact_real_feasibility_not_implemented_for_general_multivariate_case",
		Notes:  []string{"complex feasibility holds, but the current exact real decision procedure is only complete for univariate systems or exact rational branches"},
	}, nil
}

func blumReducedGroebnerBasis(polys []*PolyMV, vars []string) ([]*PolyMV, error) {
	order := MonomialOrder{Kind: MonomialOrderLex, Vars: vars}
	return ReducedGroebnerBasis(polys, order)
}

func univariateRealCommonRootCount(polys []*PolyMV, varName string) (int, error) {
	if len(polys) == 0 {
		return 0, nil
	}
	var gcd *PolyOverField
	for _, p := range polys {
		q, err := PolyMVToPolyOverFieldSafe(p, varName)
		if err != nil {
			return 0, err
		}
		q = normalizePolyOverFieldInput(q)
		if q == nil || q.IsZero() {
			continue
		}
		if gcd == nil {
			gcd = q
			continue
		}
		gcd, err = PolyGCD(gcd, q)
		if err != nil {
			return 0, err
		}
	}
	if gcd == nil || gcd.IsZero() || gcd.Degree() <= 0 {
		return 0, nil
	}
	seq, squarefree, err := buildSturmSequenceSquarefree(gcd)
	if err != nil {
		return 0, err
	}
	bound, err := cauchyBoundRational(squarefree)
	if err != nil {
		return 0, err
	}
	lo := new(big.Rat).Neg(new(big.Rat).Set(bound))
	hi := new(big.Rat).Set(bound)
	count, err := sturmCountOnInterval(seq, lo, hi)
	if err != nil {
		return 0, err
	}
	return count, nil
}

func nullstellensatzDegreeBound(polys []*PolyMV, vars []string) (int, error) {
	D := 3
	for _, p := range polys {
		if deg := blumPolyMVTotalDegree(p); deg > D {
			D = deg
		}
	}
	bound := big.NewInt(1)
	base := big.NewInt(int64(D))
	for i := 0; i < len(vars); i++ {
		bound.Mul(bound, base)
	}
	if bound.Sign() <= 0 {
		return 1, nil
	}
	if !bound.IsInt64() {
		return 0, fmt.Errorf("nullstellensatz: effective degree bound %s exceeds machine-sized search; provide an explicit smaller max_degree", bound.String())
	}
	maxInt := int64(^uint(0) >> 1)
	if bound.Int64() > maxInt {
		return 0, fmt.Errorf("nullstellensatz: effective degree bound %s exceeds machine-sized search; provide an explicit smaller max_degree", bound.String())
	}
	return int(bound.Int64()), nil
}

func blumPolyMVTotalDegree(p *PolyMV) int {
	d := polyMVToDense(p)
	maxDeg := 0
	for key := range d {
		exps := decodeMonomial(key)
		total := 0
		for _, exp := range exps {
			total += exp
		}
		if total > maxDeg {
			maxDeg = total
		}
	}
	return maxDeg
}

type nullstellensatzUnknown struct {
	polyIndex int
	key       string
	poly      densePoly
	product   densePoly
}

func nullstellensatzCertificate(polys []*PolyMV, vars []string, maxDegree int) ([]*PolyMV, int, error) {
	polyDense := make([]densePoly, len(polys))
	for i, p := range polys {
		polyDense[i] = polyMVToDense(p)
	}
	for degree := 0; degree <= maxDegree; degree++ {
		monomials := enumerateMonomialKeys(vars, degree)
		unknowns := make([]nullstellensatzUnknown, 0, len(polys)*len(monomials))
		rowKeysSet := map[string]struct{}{"": {}}
		for i := range polys {
			for _, key := range monomials {
				mono := densePolyOne()
				if key != "" {
					mono = densePoly{key: big.NewRat(1, 1)}
				}
				prod := densePolyMul(polyDense[i], mono)
				unknowns = append(unknowns, nullstellensatzUnknown{polyIndex: i, key: key, poly: mono, product: prod})
				for rowKey := range prod {
					rowKeysSet[rowKey] = struct{}{}
				}
			}
		}
		rowKeys := make([]string, 0, len(rowKeysSet))
		for key := range rowKeysSet {
			rowKeys = append(rowKeys, key)
		}
		sort.Strings(rowKeys)
		M := make([][]*big.Rat, len(rowKeys))
		b := make([]*big.Rat, len(rowKeys))
		for r, key := range rowKeys {
			M[r] = make([]*big.Rat, len(unknowns))
			for c := range unknowns {
				M[r][c] = big.NewRat(0, 1)
			}
			if key == "" {
				b[r] = big.NewRat(1, 1)
			} else {
				b[r] = big.NewRat(0, 1)
			}
		}
		rowIndex := make(map[string]int, len(rowKeys))
		for i, key := range rowKeys {
			rowIndex[key] = i
		}
		for c, unknown := range unknowns {
			for key, coeff := range unknown.product {
				M[rowIndex[key]][c] = new(big.Rat).Set(coeff)
			}
		}
		sol, err := SolveLinearSystemBigRat(M, b)
		if err != nil {
			continue
		}
		gsDense := make([]densePoly, len(polys))
		for c, value := range sol {
			if value == nil || value.Sign() == 0 {
				continue
			}
			unknown := unknowns[c]
			gsDense[unknown.polyIndex] = densePolyAddCoefficient(gsDense[unknown.polyIndex], unknown.key, value)
		}
		gs := make([]*PolyMV, len(polys))
		combined := densePoly(nil)
		for i := range polys {
			gs[i] = densePolyToPolyMV(gsDense[i])
			combined = densePolyAdd(combined, densePolyMul(gsDense[i], polyDense[i]))
		}
		if densePolyIsOne(combined) {
			return gs, degree, nil
		}
	}
	return nil, 0, fmt.Errorf("nullstellensatz: no certificate found up to degree %d", maxDegree)
}

func enumerateMonomialKeys(vars []string, maxDegree int) []string {
	keys := make([]string, 0)
	exps := make([]int, len(vars))
	var walk func(int, int)
	walk = func(pos, remaining int) {
		if pos == len(vars) {
			expMap := make(map[string]int)
			for i, exp := range exps {
				if exp != 0 {
					expMap[vars[i]] = exp
				}
			}
			keys = append(keys, encodeMonomial(expMap))
			return
		}
		for exp := 0; exp <= remaining; exp++ {
			exps[pos] = exp
			walk(pos+1, remaining-exp)
		}
	}
	for total := 0; total <= maxDegree; total++ {
		walk(0, total)
	}
	return keys
}

func formatBlumFeasibilityResult(res *blumFeasibilityResult) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	fields := []string{formatStatus(res.Status)}
	if res.Domain != "" {
		fields = append(fields, fmt.Sprintf("domain = %s", res.Domain))
	}
	if res.Method != "" {
		fields = append(fields, fmt.Sprintf("method = %s", res.Method))
	}
	if res.BasisSize > 0 {
		fields = append(fields, fmt.Sprintf("basis_size = %d", res.BasisSize))
	}
	if len(res.Certificate) > 0 {
		fields = append(fields, fmt.Sprintf("certificate = [%s]", strings.Join(res.Certificate, ", ")))
	}
	if len(res.Notes) > 0 {
		fields = append(fields, fmt.Sprintf("notes = [%s]", strings.Join(res.Notes, "; ")))
	}
	return formatBlumFields(fields...)
}
