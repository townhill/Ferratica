package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// RelativeHomologyResult records the chain-level quotient C(X,A)=C(X)/C(A)
// and the homology groups in the long exact sequence of a pair.
type RelativeHomologyResult struct {
	XRanks             []int
	ARanks             []int
	QuotientRanks      []int
	SubcomplexIndices  [][]int
	QuotientBoundaries [][][]*big.Int
	ConnectingMatrices [][][]*big.Int
	XHomology          *ChainComplexHomologyResult
	AHomology          *ChainComplexHomologyResult
	RelativeHomology   *ChainComplexHomologyResult
	Reduced            bool
}

// RelativeChainHomologyString computes H_*(X,A) from boundary matrices for X
// and zero-based basis indices for the subcomplex A in each degree.
func RelativeChainHomologyString(boundaryListRaw, subcomplexRaw string, reduced bool) (string, error) {
	boundaries, err := parseIntegerMatrixListLiteral(boundaryListRaw)
	if err != nil {
		return "", err
	}
	if len(boundaries) == 0 {
		return "", fmt.Errorf("relative_homology requires at least one boundary matrix for raw chain-complex input")
	}
	ranks, err := chainRanksFromBoundaries(boundaries)
	if err != nil {
		return "", err
	}
	subcomplex, err := parseIntegerIndexLevels(subcomplexRaw)
	if err != nil {
		return "", err
	}
	res, err := RelativeChainHomology(boundaries, ranks, subcomplex, reduced)
	if err != nil {
		return "", err
	}
	return formatRelativeHomologyResult(res), nil
}

// RelativeSimplicialHomologyString computes H_*(X,A) for a finite simplicial
// pair from facet lists, verifying that A is a subcomplex of X.
func RelativeSimplicialHomologyString(xFacetsRaw, aFacetsRaw string, reduced bool) (string, error) {
	xData, err := buildSimplicialComplexFromFacets(xFacetsRaw)
	if err != nil {
		return "", fmt.Errorf("X: %w", err)
	}
	aData, err := buildSimplicialComplexFromFacets(aFacetsRaw)
	if err != nil {
		return "", fmt.Errorf("A: %w", err)
	}
	subcomplex, err := simplicialSubcomplexIndices(xData, aData)
	if err != nil {
		return "", err
	}
	res, err := RelativeChainHomology(xData.Boundaries, simplicialCounts(xData.Simplices), subcomplex, reduced)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("X_simplex_counts = %s; A_simplex_counts = %s; %s",
		formatIntList(simplicialCounts(xData.Simplices)),
		formatIntList(simplicialCounts(aData.Simplices)),
		formatRelativeHomologyResult(res)), nil
}

// MayerVietorisSimplicialString constructs the chain-level Mayer-Vietoris
// exact sequence for X=A union B and reports the four homology summaries.
func MayerVietorisSimplicialString(aFacetsRaw, bFacetsRaw string, reduced bool) (string, error) {
	aData, err := buildSimplicialComplexFromFacets(aFacetsRaw)
	if err != nil {
		return "", fmt.Errorf("A: %w", err)
	}
	bData, err := buildSimplicialComplexFromFacets(bFacetsRaw)
	if err != nil {
		return "", fmt.Errorf("B: %w", err)
	}
	xData, err := simplicialUnionData(aData, bData)
	if err != nil {
		return "", err
	}
	iData, err := simplicialIntersectionData(aData, bData)
	if err != nil {
		return "", err
	}

	aHom, err := simplicialHomologyResultForData(aData, reduced)
	if err != nil {
		return "", err
	}
	bHom, err := simplicialHomologyResultForData(bData, reduced)
	if err != nil {
		return "", err
	}
	xHom, err := simplicialHomologyResultForData(xData, reduced)
	if err != nil {
		return "", err
	}
	iHom := emptySimplicialHomology(reduced)
	iCounts := []int{0}
	if iData != nil {
		iCounts = simplicialCounts(iData.Simplices)
		iHom, err = simplicialHomologyResultForData(iData, reduced)
		if err != nil {
			return "", err
		}
	}
	if err := verifyMayerVietorisCoverRanks(aData, bData, iData, xData); err != nil {
		return "", err
	}
	return fmt.Sprintf("cover_chain_exact = verified; intersection_simplex_counts = %s; A_simplex_counts = %s; B_simplex_counts = %s; X_simplex_counts = %s; long_exact_sequence = %s; %s; %s; %s; %s",
		formatIntList(iCounts),
		formatIntList(simplicialCounts(aData.Simplices)),
		formatIntList(simplicialCounts(bData.Simplices)),
		formatIntList(simplicialCounts(xData.Simplices)),
		formatMayerVietorisLongExactSequence(maxSimplicialDimension(xData)),
		formatNamedHomologySummary("intersection", iHom),
		formatNamedHomologySummary("A", aHom),
		formatNamedHomologySummary("B", bHom),
		formatNamedHomologySummary("X", xHom)), nil
}

// RelativeChainHomology constructs C(X,A) by deleting the verified subcomplex
// basis columns/rows degreewise. This covers the standard cellular/simplicial
// case where C_k(A) is spanned by a subset of the chosen C_k(X) basis.
func RelativeChainHomology(boundaries [][][]*big.Int, ranks []int, subcomplex [][]int, reduced bool) (*RelativeHomologyResult, error) {
	if err := validateBoundaryDimensions(boundaries, ranks); err != nil {
		return nil, err
	}
	if err := validateBoundaryCompositionsWithRanks(boundaries, ranks); err != nil {
		return nil, err
	}
	padded, err := normalizeSubcomplexIndices(subcomplex, ranks)
	if err != nil {
		return nil, err
	}
	complements := complementIndexLevels(padded, ranks)
	if err := validateSubcomplexClosure(boundaries, padded, complements); err != nil {
		return nil, err
	}
	aRanks := make([]int, len(ranks))
	qRanks := make([]int, len(ranks))
	for k := range ranks {
		aRanks[k] = len(padded[k])
		qRanks[k] = len(complements[k])
	}
	aBoundaries := make([][][]*big.Int, len(boundaries))
	qBoundaries := make([][][]*big.Int, len(boundaries))
	connecting := make([][][]*big.Int, len(boundaries))
	for k := 1; k < len(ranks); k++ {
		d := boundaries[k-1]
		aBoundaries[k-1] = submatrixByIndices(d, padded[k-1], padded[k])
		qBoundaries[k-1] = submatrixByIndices(d, complements[k-1], complements[k])
		connecting[k-1] = submatrixByIndices(d, padded[k-1], complements[k])
	}

	xHom, err := ChainComplexHomologyWithRanks(boundaries, ranks, reduced)
	if err != nil {
		return nil, fmt.Errorf("X homology: %w", err)
	}
	aHom, err := ChainComplexHomologyWithRanks(aBoundaries, aRanks, reduced)
	if err != nil {
		return nil, fmt.Errorf("A homology: %w", err)
	}
	relHom, err := ChainComplexHomologyWithRanks(qBoundaries, qRanks, reduced)
	if err != nil {
		return nil, fmt.Errorf("relative homology: %w", err)
	}
	return &RelativeHomologyResult{
		XRanks:             append([]int(nil), ranks...),
		ARanks:             aRanks,
		QuotientRanks:      qRanks,
		SubcomplexIndices:  padded,
		QuotientBoundaries: qBoundaries,
		ConnectingMatrices: connecting,
		XHomology:          xHom,
		AHomology:          aHom,
		RelativeHomology:   relHom,
		Reduced:            reduced,
	}, nil
}

func parseIntegerMatrixListLiteral(raw string) ([][][]*big.Int, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("matrix list: %w", err)
	}
	out := make([][][]*big.Int, len(items))
	for i, item := range items {
		matrix, err := parseIntegerMatrixLiteral(item)
		if err != nil {
			return nil, fmt.Errorf("matrix list item %d: %w", i, err)
		}
		out[i] = matrix
	}
	return out, nil
}

func parseIntegerIndexLevels(raw string) ([][]int, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("index levels: %w", err)
	}
	levels := make([][]int, len(items))
	for i, item := range items {
		values, err := parseIntegerIndexList(item)
		if err != nil {
			return nil, fmt.Errorf("index level %d: %w", i, err)
		}
		levels[i] = values
	}
	return levels, nil
}

func parseIntegerIndexList(raw string) ([]int, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(items))
	for i, item := range items {
		expr, err := parseStandaloneExpr(item)
		if err != nil {
			return nil, err
		}
		rat, ok := evalNumericRat(expr)
		if !ok || rat == nil || !rat.IsInt() || !rat.Num().IsInt64() {
			return nil, fmt.Errorf("index %q must be an exact machine-sized integer", item)
		}
		out[i] = int(rat.Num().Int64())
	}
	sort.Ints(out)
	return out, nil
}

func normalizeSubcomplexIndices(subcomplex [][]int, ranks []int) ([][]int, error) {
	if len(subcomplex) > len(ranks) {
		return nil, fmt.Errorf("subcomplex has %d degrees but X has %d", len(subcomplex), len(ranks))
	}
	out := make([][]int, len(ranks))
	for k := range ranks {
		if k < len(subcomplex) {
			out[k] = append([]int(nil), subcomplex[k]...)
		}
		sort.Ints(out[k])
		seen := make(map[int]bool, len(out[k]))
		for _, idx := range out[k] {
			if idx < 0 || idx >= ranks[k] {
				return nil, fmt.Errorf("subcomplex index %d in degree %d is outside [0,%d)", idx, k, ranks[k])
			}
			if seen[idx] {
				return nil, fmt.Errorf("subcomplex repeats index %d in degree %d", idx, k)
			}
			seen[idx] = true
		}
	}
	return out, nil
}

func complementIndexLevels(subcomplex [][]int, ranks []int) [][]int {
	out := make([][]int, len(ranks))
	for k, rank := range ranks {
		inA := make(map[int]bool, len(subcomplex[k]))
		for _, idx := range subcomplex[k] {
			inA[idx] = true
		}
		for i := 0; i < rank; i++ {
			if !inA[i] {
				out[k] = append(out[k], i)
			}
		}
	}
	return out
}

func validateSubcomplexClosure(boundaries [][][]*big.Int, subcomplex, complements [][]int) error {
	for k := 1; k < len(subcomplex); k++ {
		d := boundaries[k-1]
		for _, col := range subcomplex[k] {
			for _, row := range complements[k-1] {
				if len(d) > 0 && d[row][col].Sign() != 0 {
					return fmt.Errorf("subcomplex is not closed: d_%d sends A basis %d to non-A basis %d with coefficient %s", k, col, row, d[row][col])
				}
			}
		}
	}
	return nil
}

func submatrixByIndices(A [][]*big.Int, rows, cols []int) [][]*big.Int {
	M := zeroBigIntMatrix(len(rows), len(cols))
	for i, row := range rows {
		for j, col := range cols {
			M[i][j] = new(big.Int).Set(A[row][col])
		}
	}
	return M
}

func simplicialSubcomplexIndices(xData, aData *simplicialComplexData) ([][]int, error) {
	xRanks := simplicialCounts(xData.Simplices)
	out := make([][]int, len(xRanks))
	for dim, aSimplices := range aData.Simplices {
		if dim >= len(xData.Simplices) {
			if len(aSimplices) > 0 {
				return nil, fmt.Errorf("A has %d-simplices but X has dimension %d", dim, len(xData.Simplices)-1)
			}
			continue
		}
		xIndex := make(map[string]int, len(xData.Simplices[dim]))
		for i, simplex := range xData.Simplices[dim] {
			xIndex[simplexKey(simplex)] = i
		}
		for _, simplex := range aSimplices {
			idx, ok := xIndex[simplexKey(simplex)]
			if !ok {
				return nil, fmt.Errorf("A simplex [%s] is not a simplex of X", simplexKey(simplex))
			}
			out[dim] = append(out[dim], idx)
		}
		sort.Ints(out[dim])
	}
	return out, nil
}

func simplicialUnionData(aData, bData *simplicialComplexData) (*simplicialComplexData, error) {
	facets := append([][]int{}, aData.Facets...)
	for _, facet := range bData.Facets {
		facets = append(facets, append([]int(nil), facet...))
	}
	return buildSimplicialComplexFromFacetSlices(facets)
}

func simplicialIntersectionData(aData, bData *simplicialComplexData) (*simplicialComplexData, error) {
	maxDim := len(aData.Simplices)
	if len(bData.Simplices) > maxDim {
		maxDim = len(bData.Simplices)
	}
	levels := make([][][]int, maxDim)
	any := false
	for dim := 0; dim < maxDim; dim++ {
		bSet := map[string][]int{}
		if dim < len(bData.Simplices) {
			for _, simplex := range bData.Simplices[dim] {
				bSet[simplexKey(simplex)] = simplex
			}
		}
		if dim < len(aData.Simplices) {
			for _, simplex := range aData.Simplices[dim] {
				if common, ok := bSet[simplexKey(simplex)]; ok {
					levels[dim] = append(levels[dim], append([]int(nil), common...))
					any = true
				}
			}
		}
	}
	if !any {
		return nil, nil
	}
	for len(levels) > 0 && len(levels[len(levels)-1]) == 0 {
		levels = levels[:len(levels)-1]
	}
	return buildSimplicialComplexFromSimplexLevels(levels)
}

func verifyMayerVietorisCoverRanks(aData, bData, iData, xData *simplicialComplexData) error {
	maxDim := maxSimplicialDimension(xData)
	for dim := 0; dim <= maxDim; dim++ {
		a, b, inter, x := simplicialLevelLen(aData, dim), simplicialLevelLen(bData, dim), 0, simplicialLevelLen(xData, dim)
		if iData != nil {
			inter = simplicialLevelLen(iData, dim)
		}
		if a+b-inter != x {
			return fmt.Errorf("Mayer-Vietoris cover rank check failed in degree %d: %d + %d - %d != %d", dim, a, b, inter, x)
		}
	}
	return nil
}

func simplicialLevelLen(data *simplicialComplexData, dim int) int {
	if data == nil || dim < 0 || dim >= len(data.Simplices) {
		return 0
	}
	return len(data.Simplices[dim])
}

func maxSimplicialDimension(data *simplicialComplexData) int {
	if data == nil || len(data.Simplices) == 0 {
		return 0
	}
	return len(data.Simplices) - 1
}

func emptySimplicialHomology(reduced bool) *ChainComplexHomologyResult {
	return &ChainComplexHomologyResult{
		ChainRanks:          []int{0},
		Groups:              []AbelianGroupDecomposition{{}},
		BettiNumbers:        []int{0},
		EulerCharacteristic: 0,
		Reduced:             reduced,
	}
}

func formatRelativeHomologyResult(res *RelativeHomologyResult) string {
	parts := []string{
		"short_exact_chain_sequence = verified",
		"long_exact_sequence = " + formatRelativeLongExactSequence(len(res.QuotientRanks)-1),
		"X_chain_ranks = " + formatIntList(res.XRanks),
		"A_chain_ranks = " + formatIntList(res.ARanks),
		"quotient_chain_ranks = " + formatIntList(res.QuotientRanks),
	}
	for k, matrix := range res.QuotientBoundaries {
		parts = append(parts, fmt.Sprintf("relative_d_%d = %s", k+1, formatBigIntMatrix(matrix)))
	}
	for k, matrix := range res.ConnectingMatrices {
		parts = append(parts, fmt.Sprintf("connecting_delta_%d = %s", k+1, formatBigIntMatrix(matrix)))
	}
	parts = append(parts,
		formatNamedHomologySummary("X", res.XHomology),
		formatNamedHomologySummary("A", res.AHomology),
		formatNamedHomologySummary("relative", res.RelativeHomology),
	)
	return strings.Join(parts, "; ")
}

func formatNamedHomologySummary(name string, res *ChainComplexHomologyResult) string {
	parts := []string{
		fmt.Sprintf("%s_chain_ranks = %s", name, formatIntList(res.ChainRanks)),
		fmt.Sprintf("%s_betti = %s", name, formatIntList(res.BettiNumbers)),
	}
	for k, group := range res.Groups {
		parts = append(parts, fmt.Sprintf("%s_H_%d = %s", name, k, formatAbelianGroup(group)))
	}
	return strings.Join(parts, "; ")
}

func formatRelativeLongExactSequence(maxDegree int) string {
	if maxDegree < 0 {
		return "0"
	}
	terms := []string{}
	for k := maxDegree; k >= 0; k-- {
		terms = append(terms,
			fmt.Sprintf("H_%d(A)", k),
			fmt.Sprintf("H_%d(X)", k),
			fmt.Sprintf("H_%d(X,A)", k),
		)
		if k > 0 {
			terms = append(terms, fmt.Sprintf("H_%d(A)", k-1))
		}
	}
	return strings.Join(compactConsecutiveDuplicateStrings(terms), " -> ")
}

func formatMayerVietorisLongExactSequence(maxDegree int) string {
	terms := []string{}
	for k := maxDegree; k >= 0; k-- {
		terms = append(terms,
			fmt.Sprintf("H_%d(A_cap_B)", k),
			fmt.Sprintf("H_%d(A)+H_%d(B)", k, k),
			fmt.Sprintf("H_%d(A_union_B)", k),
		)
		if k > 0 {
			terms = append(terms, fmt.Sprintf("H_%d(A_cap_B)", k-1))
		}
	}
	return strings.Join(compactConsecutiveDuplicateStrings(terms), " -> ")
}

func compactConsecutiveDuplicateStrings(values []string) []string {
	out := make([]string, 0, len(values))
	for _, value := range values {
		if len(out) == 0 || out[len(out)-1] != value {
			out = append(out, value)
		}
	}
	return out
}
