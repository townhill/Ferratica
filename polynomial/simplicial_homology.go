package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

type simplicialComplexData struct {
	Facets     [][]int
	Simplices  [][][]int
	Boundaries [][][]*big.Int
}

func SimplicialHomologyString(facetsRaw string, reduced bool) (string, error) {
	data, err := buildSimplicialComplexFromFacets(facetsRaw)
	if err != nil {
		return "", err
	}
	homology, err := simplicialHomologyResultForData(data, reduced)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("simplex_counts = %s; facets = %s; %s",
		formatIntList(simplicialCounts(data.Simplices)),
		formatSimplices(data.Facets),
		formatChainComplexHomologyResult(homology)), nil
}

func SimplicialBoundaryString(facetsRaw, degreeRaw string) (string, error) {
	degree, err := strconv.Atoi(strings.TrimSpace(degreeRaw))
	if err != nil || degree < 1 {
		return "", fmt.Errorf("simplicial_boundary degree must be a positive integer")
	}
	data, err := buildSimplicialComplexFromFacets(facetsRaw)
	if err != nil {
		return "", err
	}
	if degree > len(data.Boundaries) {
		return "", fmt.Errorf("simplicial_boundary degree %d exceeds complex dimension %d", degree, len(data.Simplices)-1)
	}
	return formatBigIntMatrix(data.Boundaries[degree-1]), nil
}

func buildSimplicialComplexFromFacets(raw string) (*simplicialComplexData, error) {
	facets, err := parseSimplicialFacetMatrix(raw)
	if err != nil {
		return nil, err
	}
	return buildSimplicialComplexFromFacetSlices(facets)
}

func buildSimplicialComplexFromFacetSlices(facets [][]int) (*simplicialComplexData, error) {
	if len(facets) == 0 {
		return nil, fmt.Errorf("simplicial complex requires at least one facet")
	}
	simplicesByKey := make(map[string][]int)
	for _, facet := range facets {
		if len(facet) == 0 {
			return nil, fmt.Errorf("simplicial facets must not be empty")
		}
		for mask := 1; mask < (1 << len(facet)); mask++ {
			face := make([]int, 0, len(facet))
			for i, v := range facet {
				if mask&(1<<i) != 0 {
					face = append(face, v)
				}
			}
			sort.Ints(face)
			simplicesByKey[simplexKey(face)] = face
		}
	}
	maxDim := 0
	for _, simplex := range simplicesByKey {
		if len(simplex)-1 > maxDim {
			maxDim = len(simplex) - 1
		}
	}
	simplices := make([][][]int, maxDim+1)
	for _, simplex := range simplicesByKey {
		dim := len(simplex) - 1
		simplices[dim] = append(simplices[dim], simplex)
	}
	for dim := range simplices {
		sort.Slice(simplices[dim], func(i, j int) bool {
			return simplexKey(simplices[dim][i]) < simplexKey(simplices[dim][j])
		})
	}
	boundaries := make([][][]*big.Int, maxDim)
	for degree := 1; degree <= maxDim; degree++ {
		boundaries[degree-1] = simplicialBoundaryMatrix(simplices[degree-1], simplices[degree])
	}
	return &simplicialComplexData{Facets: facets, Simplices: simplices, Boundaries: boundaries}, nil
}

func buildSimplicialComplexFromSimplexLevels(levels [][][]int) (*simplicialComplexData, error) {
	if len(levels) == 0 || len(levels[0]) == 0 {
		return nil, fmt.Errorf("simplicial complex requires at least one vertex")
	}
	simplices := make([][][]int, len(levels))
	for dim := range levels {
		seen := make(map[string]bool, len(levels[dim]))
		for _, simplex := range levels[dim] {
			cp := append([]int(nil), simplex...)
			sort.Ints(cp)
			key := simplexKey(cp)
			if seen[key] {
				continue
			}
			seen[key] = true
			simplices[dim] = append(simplices[dim], cp)
		}
		sort.Slice(simplices[dim], func(i, j int) bool {
			return simplexKey(simplices[dim][i]) < simplexKey(simplices[dim][j])
		})
	}
	for dim := 1; dim < len(simplices); dim++ {
		lower := make(map[string]bool, len(simplices[dim-1]))
		for _, simplex := range simplices[dim-1] {
			lower[simplexKey(simplex)] = true
		}
		for _, simplex := range simplices[dim] {
			for i := range simplex {
				face := append([]int(nil), simplex[:i]...)
				face = append(face, simplex[i+1:]...)
				if !lower[simplexKey(face)] {
					return nil, fmt.Errorf("simplex %s is missing face %s", simplexKey(simplex), simplexKey(face))
				}
			}
		}
	}
	boundaries := make([][][]*big.Int, len(simplices)-1)
	for degree := 1; degree < len(simplices); degree++ {
		boundaries[degree-1] = simplicialBoundaryMatrix(simplices[degree-1], simplices[degree])
	}
	facets := maximalSimplices(simplices)
	return &simplicialComplexData{Facets: facets, Simplices: simplices, Boundaries: boundaries}, nil
}

func simplicialHomologyResultForData(data *simplicialComplexData, reduced bool) (*ChainComplexHomologyResult, error) {
	if data == nil || len(data.Simplices) == 0 {
		return nil, fmt.Errorf("missing simplicial complex data")
	}
	ranks := simplicialCounts(data.Simplices)
	return ChainComplexHomologyWithRanks(data.Boundaries, ranks, reduced)
}

func maximalSimplices(simplices [][][]int) [][]int {
	var facets [][]int
	for dim := range simplices {
		for _, candidate := range simplices[dim] {
			maximal := true
			for higher := dim + 1; higher < len(simplices) && maximal; higher++ {
				for _, simplex := range simplices[higher] {
					if simplexContains(simplex, candidate) {
						maximal = false
						break
					}
				}
			}
			if maximal {
				facets = append(facets, append([]int(nil), candidate...))
			}
		}
	}
	sort.Slice(facets, func(i, j int) bool {
		return simplexKey(facets[i]) < simplexKey(facets[j])
	})
	return facets
}

func simplexContains(simplex, face []int) bool {
	i, j := 0, 0
	for i < len(simplex) && j < len(face) {
		if simplex[i] == face[j] {
			i++
			j++
			continue
		}
		if simplex[i] > face[j] {
			return false
		}
		i++
	}
	return j == len(face)
}

func parseSimplicialFacetMatrix(raw string) ([][]int, error) {
	matrix, err := parseIntegerMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([][]int, len(matrix))
	for i := range matrix {
		seen := make(map[int]bool, len(matrix[i]))
		out[i] = make([]int, len(matrix[i]))
		for j := range matrix[i] {
			if !matrix[i][j].IsInt64() {
				return nil, fmt.Errorf("facet vertex (%d,%d) is too large", i, j)
			}
			v := int(matrix[i][j].Int64())
			if seen[v] {
				return nil, fmt.Errorf("facet %d repeats vertex %d", i, v)
			}
			seen[v] = true
			out[i][j] = v
		}
		sort.Ints(out[i])
	}
	return out, nil
}

func simplicialBoundaryMatrix(lower, upper [][]int) [][]*big.Int {
	rowIndex := make(map[string]int, len(lower))
	for i, simplex := range lower {
		rowIndex[simplexKey(simplex)] = i
	}
	M := zeroBigIntMatrix(len(lower), len(upper))
	for col, simplex := range upper {
		for i := range simplex {
			face := make([]int, 0, len(simplex)-1)
			face = append(face, simplex[:i]...)
			face = append(face, simplex[i+1:]...)
			sign := int64(1)
			if i%2 == 1 {
				sign = -1
			}
			M[rowIndex[simplexKey(face)]][col].Add(M[rowIndex[simplexKey(face)]][col], big.NewInt(sign))
		}
	}
	return M
}

func simplicialCounts(simplices [][][]int) []int {
	counts := make([]int, len(simplices))
	for i := range simplices {
		counts[i] = len(simplices[i])
	}
	return counts
}

func simplexKey(simplex []int) string {
	parts := make([]string, len(simplex))
	for i, v := range simplex {
		parts[i] = strconv.Itoa(v)
	}
	return strings.Join(parts, ",")
}

func formatSimplices(simplices [][]int) string {
	if len(simplices) == 0 {
		return "[]"
	}
	parts := make([]string, len(simplices))
	for i, simplex := range simplices {
		entries := make([]string, len(simplex))
		for j, v := range simplex {
			entries[j] = strconv.Itoa(v)
		}
		parts[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
