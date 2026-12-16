package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

type spectralBidegree struct {
	P int
	Q int
}

type spectralDifferential struct {
	Source spectralBidegree
	Target spectralBidegree
	Matrix [][]*big.Rat
	Rank   int
}

func SpectralSequencePageString(entriesRaw, rRaw, differentialsRaw string) (string, error) {
	r, err := strconv.Atoi(strings.TrimSpace(rRaw))
	if err != nil || r < 1 {
		return "", fmt.Errorf("spectral sequence page r must be a positive integer")
	}
	entries, err := parseSpectralEntries(entriesRaw)
	if err != nil {
		return "", err
	}
	diffs, err := parseSpectralDifferentials(differentialsRaw, r)
	if err != nil {
		return "", err
	}
	next, err := advanceSpectralSequencePage(entries, diffs, r)
	if err != nil {
		return "", err
	}
	return formatSpectralSequencePage(entries, next, diffs, r), nil
}

func parseSpectralEntries(raw string) (map[spectralBidegree]int, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("entries: %w", err)
	}
	if len(items) == 0 {
		return nil, fmt.Errorf("entries must not be empty")
	}
	entries := make(map[spectralBidegree]int, len(items))
	for idx, item := range items {
		fields, err := parseBracketCSVList(item)
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", idx, err)
		}
		if len(fields) != 3 {
			return nil, fmt.Errorf("entry %d must be [p,q,dimension]", idx)
		}
		p, err := parseExactIntField(fields[0], "p")
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", idx, err)
		}
		q, err := parseExactIntField(fields[1], "q")
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", idx, err)
		}
		dim, err := parseExactIntField(fields[2], "dimension")
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", idx, err)
		}
		if dim < 0 {
			return nil, fmt.Errorf("entry %d has negative dimension", idx)
		}
		key := spectralBidegree{P: p, Q: q}
		if _, exists := entries[key]; exists {
			return nil, fmt.Errorf("duplicate spectral entry (%d,%d)", p, q)
		}
		entries[key] = dim
	}
	return entries, nil
}

func parseSpectralDifferentials(raw string, r int) ([]spectralDifferential, error) {
	items, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("differentials: %w", err)
	}
	diffs := make([]spectralDifferential, 0, len(items))
	for idx, item := range items {
		fields, err := parseBracketCSVList(item)
		if err != nil {
			return nil, fmt.Errorf("differential %d: %w", idx, err)
		}
		if len(fields) != 3 {
			return nil, fmt.Errorf("differential %d must be [source_p,source_q,matrix]", idx)
		}
		p, err := parseExactIntField(fields[0], "source_p")
		if err != nil {
			return nil, fmt.Errorf("differential %d: %w", idx, err)
		}
		q, err := parseExactIntField(fields[1], "source_q")
		if err != nil {
			return nil, fmt.Errorf("differential %d: %w", idx, err)
		}
		matrix, err := parseRationalMatrixLiteral(fields[2])
		if err != nil {
			return nil, fmt.Errorf("differential %d matrix: %w", idx, err)
		}
		source := spectralBidegree{P: p, Q: q}
		target := spectralBidegree{P: p - r, Q: q + r - 1}
		diffs = append(diffs, spectralDifferential{
			Source: source,
			Target: target,
			Matrix: matrix,
			Rank:   rationalMatrixRank(matrix),
		})
	}
	return diffs, nil
}

func advanceSpectralSequencePage(entries map[spectralBidegree]int, diffs []spectralDifferential, r int) (map[spectralBidegree]int, error) {
	outgoing := make(map[spectralBidegree]spectralDifferential, len(diffs))
	incoming := make(map[spectralBidegree]spectralDifferential, len(diffs))
	for _, diff := range diffs {
		sourceDim, ok := entries[diff.Source]
		if !ok {
			return nil, fmt.Errorf("d_%d source (%d,%d) has no page entry", r, diff.Source.P, diff.Source.Q)
		}
		targetDim, ok := entries[diff.Target]
		if !ok {
			return nil, fmt.Errorf("d_%d target (%d,%d) has no page entry", r, diff.Target.P, diff.Target.Q)
		}
		if len(diff.Matrix) != targetDim {
			return nil, fmt.Errorf("d_%d from (%d,%d) has %d rows but target dimension is %d", r, diff.Source.P, diff.Source.Q, len(diff.Matrix), targetDim)
		}
		if targetDim > 0 && len(diff.Matrix[0]) != sourceDim {
			return nil, fmt.Errorf("d_%d from (%d,%d) has %d columns but source dimension is %d", r, diff.Source.P, diff.Source.Q, len(diff.Matrix[0]), sourceDim)
		}
		if _, exists := outgoing[diff.Source]; exists {
			return nil, fmt.Errorf("duplicate d_%d differential with source (%d,%d)", r, diff.Source.P, diff.Source.Q)
		}
		if _, exists := incoming[diff.Target]; exists {
			return nil, fmt.Errorf("duplicate d_%d differential with target (%d,%d)", r, diff.Target.P, diff.Target.Q)
		}
		outgoing[diff.Source] = diff
		incoming[diff.Target] = diff
	}
	for _, first := range diffs {
		second, ok := outgoing[first.Target]
		if !ok {
			continue
		}
		composite := multiplyRationalMatrices(second.Matrix, first.Matrix)
		if !rationalMatrixIsZero(composite) {
			return nil, fmt.Errorf("d_%d^2 is nonzero from (%d,%d): %s", r, first.Source.P, first.Source.Q, formatRationalMatrix(composite))
		}
	}
	next := make(map[spectralBidegree]int, len(entries))
	for key, dim := range entries {
		outRank := 0
		if diff, ok := outgoing[key]; ok {
			outRank = diff.Rank
		}
		inRank := 0
		if diff, ok := incoming[key]; ok {
			inRank = diff.Rank
		}
		nextDim := dim - outRank - inRank
		if nextDim < 0 {
			return nil, fmt.Errorf("negative E_%d dimension at (%d,%d): %d - %d - %d", r+1, key.P, key.Q, dim, outRank, inRank)
		}
		next[key] = nextDim
	}
	return next, nil
}

func parseExactIntField(raw, name string) (int, error) {
	expr, err := parseStandaloneExpr(raw)
	if err != nil {
		return 0, err
	}
	rat, ok := evalNumericRat(expr)
	if !ok || rat == nil || !rat.IsInt() || !rat.Num().IsInt64() {
		return 0, fmt.Errorf("%s must be an exact machine-sized integer", name)
	}
	return int(rat.Num().Int64()), nil
}

func multiplyRationalMatrices(A, B [][]*big.Rat) [][]*big.Rat {
	if len(A) == 0 || len(B) == 0 || len(A[0]) != len(B) {
		return nil
	}
	out := zeroRationalMatrix(len(A), len(B[0]))
	for i := range A {
		for j := range B[0] {
			sum := new(big.Rat)
			for k := range B {
				sum.Add(sum, new(big.Rat).Mul(A[i][k], B[k][j]))
			}
			out[i][j] = sum
		}
	}
	return out
}

func rationalMatrixIsZero(A [][]*big.Rat) bool {
	for i := range A {
		for j := range A[i] {
			if A[i][j].Sign() != 0 {
				return false
			}
		}
	}
	return true
}

func formatSpectralSequencePage(entries, next map[spectralBidegree]int, diffs []spectralDifferential, r int) string {
	keys := sortedSpectralKeys(entries)
	entryParts := make([]string, len(keys))
	nextParts := make([]string, len(keys))
	for i, key := range keys {
		entryParts[i] = fmt.Sprintf("E_%d(%d,%d)=%d", r, key.P, key.Q, entries[key])
		nextParts[i] = fmt.Sprintf("E_%d(%d,%d)=%d", r+1, key.P, key.Q, next[key])
	}
	diffParts := make([]string, len(diffs))
	for i, diff := range diffs {
		diffParts[i] = fmt.Sprintf("d_%d(%d,%d)->(%d,%d): rank=%d, matrix=%s",
			r, diff.Source.P, diff.Source.Q, diff.Target.P, diff.Target.Q, diff.Rank, formatRationalMatrix(diff.Matrix))
	}
	if len(diffParts) == 0 {
		diffParts = []string{"none"}
	}
	return fmt.Sprintf("convention = homological d_r:E_r(p,q)->E_r(p-r,q+r-1); d_%d_squared = verified; page = [%s]; differentials = [%s]; next_page = [%s]",
		r, strings.Join(entryParts, "; "), strings.Join(diffParts, "; "), strings.Join(nextParts, "; "))
}

func sortedSpectralKeys(entries map[spectralBidegree]int) []spectralBidegree {
	keys := make([]spectralBidegree, 0, len(entries))
	for key := range entries {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool {
		if keys[i].P != keys[j].P {
			return keys[i].P < keys[j].P
		}
		return keys[i].Q < keys[j].Q
	})
	return keys
}
