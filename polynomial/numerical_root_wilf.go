package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type exactComplexRat struct {
	Re *big.Rat
	Im *big.Rat
}

type rationalRectangle struct {
	XMin *big.Rat
	XMax *big.Rat
	YMin *big.Rat
	YMax *big.Rat
}

type wilfBoundaryRoot struct {
	Side      int
	Intervals []rationalInterval
}

type wilfCountResult struct {
	Count           int
	VariationSum    int
	BoundaryRoots   []wilfBoundaryRoot
	BoundaryPresent bool
}

type wilfIsolationBox struct {
	Rect  rationalRectangle
	Count int
}

func WilfCountString(coeffsRaw, xminRaw, xmaxRaw, yminRaw, ymaxRaw string) (string, error) {
	coeffsDesc, rect, err := parseWilfInputs(coeffsRaw, xminRaw, xmaxRaw, yminRaw, ymaxRaw)
	if err != nil {
		return "", err
	}
	res, err := wilfCountRectangle(coeffsDesc, rect)
	if err != nil {
		return "", err
	}
	return formatWilfCountResult(res), nil
}

func WilfIsolateString(coeffsRaw, xminRaw, xmaxRaw, yminRaw, ymaxRaw string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: wilf_isolate(coeffs, xmin, xmax, ymin, ymax[, max_depth])")
	}
	maxDepth := 8
	if len(optArgs) == 1 {
		var err error
		maxDepth, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid max depth: %w", err)
		}
	}
	coeffsDesc, rect, err := parseWilfInputs(coeffsRaw, xminRaw, xmaxRaw, yminRaw, ymaxRaw)
	if err != nil {
		return "", err
	}
	boxes, boundary, err := wilfIsolateRectangle(coeffsDesc, rect, maxDepth)
	if err != nil {
		return "", err
	}
	return formatWilfIsolationResult(boxes, boundary, maxDepth), nil
}

func parseWilfInputs(coeffsRaw, xminRaw, xmaxRaw, yminRaw, ymaxRaw string) ([]*big.Rat, rationalRectangle, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return nil, rationalRectangle{}, fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffsDesc) < 2 {
		return nil, rationalRectangle{}, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	xmin, err := parseStandaloneExactRat(xminRaw)
	if err != nil {
		return nil, rationalRectangle{}, fmt.Errorf("invalid xmin: %w", err)
	}
	xmax, err := parseStandaloneExactRat(xmaxRaw)
	if err != nil {
		return nil, rationalRectangle{}, fmt.Errorf("invalid xmax: %w", err)
	}
	ymin, err := parseStandaloneExactRat(yminRaw)
	if err != nil {
		return nil, rationalRectangle{}, fmt.Errorf("invalid ymin: %w", err)
	}
	ymax, err := parseStandaloneExactRat(ymaxRaw)
	if err != nil {
		return nil, rationalRectangle{}, fmt.Errorf("invalid ymax: %w", err)
	}
	if xmin.Cmp(xmax) >= 0 || ymin.Cmp(ymax) >= 0 {
		return nil, rationalRectangle{}, fmt.Errorf("rectangle bounds must satisfy xmin < xmax and ymin < ymax")
	}
	return coeffsDesc, rationalRectangle{
		XMin: cloneBigRat(xmin),
		XMax: cloneBigRat(xmax),
		YMin: cloneBigRat(ymin),
		YMax: cloneBigRat(ymax),
	}, nil
}

func wilfCountRectangle(coeffsDesc []*big.Rat, rect rationalRectangle) (*wilfCountResult, error) {
	sideData, err := wilfSideData(coeffsDesc, rect)
	if err != nil {
		return nil, err
	}
	result := &wilfCountResult{}
	for _, side := range sideData {
		if len(side.boundaryRoots) > 0 {
			result.BoundaryPresent = true
			result.BoundaryRoots = append(result.BoundaryRoots, wilfBoundaryRoot{
				Side:      side.side,
				Intervals: side.boundaryRoots,
			})
			continue
		}
		diff, err := sturmCountOnInterval(side.seq, big.NewRat(0, 1), side.length)
		if err != nil {
			return nil, err
		}
		result.VariationSum -= diff
	}
	if !result.BoundaryPresent {
		if result.VariationSum%2 != 0 {
			return nil, fmt.Errorf("Wilf count produced odd variation sum %d", result.VariationSum)
		}
		result.Count = result.VariationSum / 2
	}
	return result, nil
}

func wilfIsolateRectangle(coeffsDesc []*big.Rat, rect rationalRectangle, maxDepth int) ([]wilfIsolationBox, []wilfBoundaryRoot, error) {
	countRes, err := wilfCountRectangle(coeffsDesc, rect)
	if err != nil {
		return nil, nil, err
	}
	if countRes.BoundaryPresent {
		return nil, countRes.BoundaryRoots, nil
	}
	if countRes.Count == 0 {
		return nil, nil, nil
	}
	if countRes.Count == 1 || maxDepth == 0 {
		return []wilfIsolationBox{{Rect: rect, Count: countRes.Count}}, nil, nil
	}
	mx := midpointRat(rect.XMin, rect.XMax)
	my := midpointRat(rect.YMin, rect.YMax)
	children := []rationalRectangle{
		{XMin: cloneBigRat(rect.XMin), XMax: cloneBigRat(mx), YMin: cloneBigRat(rect.YMin), YMax: cloneBigRat(my)},
		{XMin: cloneBigRat(mx), XMax: cloneBigRat(rect.XMax), YMin: cloneBigRat(rect.YMin), YMax: cloneBigRat(my)},
		{XMin: cloneBigRat(rect.XMin), XMax: cloneBigRat(mx), YMin: cloneBigRat(my), YMax: cloneBigRat(rect.YMax)},
		{XMin: cloneBigRat(mx), XMax: cloneBigRat(rect.XMax), YMin: cloneBigRat(my), YMax: cloneBigRat(rect.YMax)},
	}
	boxes := make([]wilfIsolationBox, 0, countRes.Count)
	boundaryRoots := make([]wilfBoundaryRoot, 0)
	for _, child := range children {
		childBoxes, childBoundary, err := wilfIsolateRectangle(coeffsDesc, child, maxDepth-1)
		if err != nil {
			return nil, nil, err
		}
		boxes = append(boxes, childBoxes...)
		boundaryRoots = append(boundaryRoots, childBoundary...)
	}
	return boxes, boundaryRoots, nil
}

type wilfSideSequence struct {
	side          int
	length        *big.Rat
	seq           []*PolyOverField
	boundaryRoots []rationalInterval
}

func wilfSideData(coeffsDesc []*big.Rat, rect rationalRectangle) ([]wilfSideSequence, error) {
	q1 := exactComplexRat{Re: cloneBigRat(rect.XMin), Im: cloneBigRat(rect.YMin)}
	q2 := exactComplexRat{Re: cloneBigRat(rect.XMax), Im: cloneBigRat(rect.YMin)}
	q3 := exactComplexRat{Re: cloneBigRat(rect.XMax), Im: cloneBigRat(rect.YMax)}
	q4 := exactComplexRat{Re: cloneBigRat(rect.XMin), Im: cloneBigRat(rect.YMax)}
	one := exactComplexRat{Re: big.NewRat(1, 1), Im: big.NewRat(0, 1)}
	iUnit := exactComplexRat{Re: big.NewRat(0, 1), Im: big.NewRat(1, 1)}
	minusOne := exactComplexRat{Re: big.NewRat(-1, 1), Im: big.NewRat(0, 1)}
	minusI := exactComplexRat{Re: big.NewRat(0, 1), Im: big.NewRat(-1, 1)}
	width := new(big.Rat).Sub(rect.XMax, rect.XMin)
	height := new(big.Rat).Sub(rect.YMax, rect.YMin)
	sides := []struct {
		side   int
		start  exactComplexRat
		step   exactComplexRat
		length *big.Rat
	}{
		{side: 1, start: q1, step: one, length: cloneBigRat(width)},
		{side: 2, start: q2, step: iUnit, length: cloneBigRat(height)},
		{side: 3, start: q3, step: minusOne, length: cloneBigRat(width)},
		{side: 4, start: q4, step: minusI, length: cloneBigRat(height)},
	}
	out := make([]wilfSideSequence, 0, 4)
	for _, side := range sides {
		reDesc, imDesc, err := transformPolynomialToSide(coeffsDesc, side.start, side.step)
		if err != nil {
			return nil, err
		}
		fR := polyOverFieldFromDescendingRationalCoeffs(reDesc, "t")
		fI := polyOverFieldFromDescendingRationalCoeffs(imDesc, "t")
		if fR.IsZero() || fI.IsZero() {
			other := fR
			if other.IsZero() {
				other = fI
			}
			boundary, err := isolateDistinctRealRootsInRange(other, big.NewRat(0, 1), side.length)
			if err != nil {
				return nil, err
			}
			out = append(out, wilfSideSequence{
				side:          side.side,
				length:        side.length,
				seq:           nil,
				boundaryRoots: boundary,
			})
			continue
		}
		seq, gcd, err := buildSturmSequenceFromPair(fR, fI)
		if err != nil {
			return nil, err
		}
		var boundary []rationalInterval
		if gcd != nil && !gcd.IsZero() && !polyOverFieldIsConstant(gcd) {
			boundary, err = isolateDistinctRealRootsInRange(gcd, big.NewRat(0, 1), side.length)
			if err != nil {
				return nil, err
			}
		}
		out = append(out, wilfSideSequence{
			side:          side.side,
			length:        side.length,
			seq:           seq,
			boundaryRoots: boundary,
		})
	}
	return out, nil
}

func buildSturmSequenceFromPair(f1, f2 *PolyOverField) ([]*PolyOverField, *PolyOverField, error) {
	f1 = normalizePolyOverFieldInput(f1)
	f2 = normalizePolyOverFieldInput(f2)
	if f1 == nil || f1.IsZero() || f2 == nil || f2.IsZero() {
		return nil, nil, fmt.Errorf("Wilf side sequence requires non-zero real and imaginary polynomials")
	}
	g, err := PolyGCD(f1, f2)
	if err != nil {
		return nil, nil, fmt.Errorf("Wilf side gcd failed: %w", err)
	}
	if g != nil && !g.IsZero() && !polyOverFieldIsConstant(g) {
		return nil, g, nil
	}
	seq := []*PolyOverField{f1, f2}
	prev := f1
	curr := f2
	for !curr.IsZero() && !polyOverFieldIsConstant(curr) {
		_, rem, err := PolyDivide(prev, curr)
		if err != nil {
			return nil, nil, fmt.Errorf("Wilf side division failed: %w", err)
		}
		if rem == nil || rem.IsZero() {
			break
		}
		next := rem.Neg()
		seq = append(seq, next)
		prev = curr
		curr = next
	}
	return seq, nil, nil
}

func isolateDistinctRealRootsInRange(p *PolyOverField, lo, hi *big.Rat) ([]rationalInterval, error) {
	if p == nil || p.IsZero() || polyOverFieldIsConstant(p) {
		return nil, nil
	}
	_, squarefree, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return nil, err
	}
	roots, irrationalPart, err := extractSquarefreeRationalRoots(squarefree)
	if err != nil {
		return nil, err
	}
	intervals := make([]rationalInterval, 0, len(roots))
	for _, root := range roots {
		if root.Cmp(lo) >= 0 && root.Cmp(hi) <= 0 {
			intervals = append(intervals, rationalInterval{Lo: cloneBigRat(root), Hi: cloneBigRat(root)})
		}
	}
	if !polyOverFieldIsConstant(irrationalPart) {
		seq, _, err := buildSturmSequenceSquarefree(irrationalPart)
		if err != nil {
			return nil, err
		}
		count, err := sturmCountOnInterval(seq, lo, hi)
		if err != nil {
			return nil, err
		}
		if count > 0 {
			irr, err := isolateDistinctRealRootsSturm(seq, lo, hi, count)
			if err != nil {
				return nil, err
			}
			intervals = append(intervals, irr...)
		}
	}
	sort.Slice(intervals, func(i, j int) bool {
		if cmp := intervals[i].Lo.Cmp(intervals[j].Lo); cmp != 0 {
			return cmp < 0
		}
		return intervals[i].Hi.Cmp(intervals[j].Hi) < 0
	})
	return intervals, nil
}

func transformPolynomialToSide(coeffsDesc []*big.Rat, start, step exactComplexRat) ([]*big.Rat, []*big.Rat, error) {
	if len(coeffsDesc) == 0 {
		return nil, nil, fmt.Errorf("coefficient vector must not be empty")
	}
	poly := []exactComplexRat{{Re: cloneBigRat(coeffsDesc[0]), Im: big.NewRat(0, 1)}}
	for _, coeff := range coeffsDesc[1:] {
		next := make([]exactComplexRat, len(poly)+1)
		for i, term := range poly {
			next[i] = addExactComplexRat(next[i], mulExactComplexRat(term, start))
			next[i+1] = addExactComplexRat(next[i+1], mulExactComplexRat(term, step))
		}
		next[0] = addExactComplexRat(next[0], exactComplexRat{Re: cloneBigRat(coeff), Im: big.NewRat(0, 1)})
		poly = next
	}
	reDesc := make([]*big.Rat, len(poly))
	imDesc := make([]*big.Rat, len(poly))
	for i, coeff := range poly {
		reDesc[len(poly)-1-i] = cloneBigRat(coeff.Re)
		imDesc[len(poly)-1-i] = cloneBigRat(coeff.Im)
	}
	return trimLeadingZeroRatCoeffs(reDesc), trimLeadingZeroRatCoeffs(imDesc), nil
}

func addExactComplexRat(a, b exactComplexRat) exactComplexRat {
	return exactComplexRat{
		Re: new(big.Rat).Add(zeroIfNilRat(a.Re), zeroIfNilRat(b.Re)),
		Im: new(big.Rat).Add(zeroIfNilRat(a.Im), zeroIfNilRat(b.Im)),
	}
}

func mulExactComplexRat(a, b exactComplexRat) exactComplexRat {
	ar, ai := zeroIfNilRat(a.Re), zeroIfNilRat(a.Im)
	br, bi := zeroIfNilRat(b.Re), zeroIfNilRat(b.Im)
	return exactComplexRat{
		Re: new(big.Rat).Sub(new(big.Rat).Mul(ar, br), new(big.Rat).Mul(ai, bi)),
		Im: new(big.Rat).Add(new(big.Rat).Mul(ar, bi), new(big.Rat).Mul(ai, br)),
	}
}

func zeroIfNilRat(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return r
}

func trimLeadingZeroRatCoeffs(coeffsDesc []*big.Rat) []*big.Rat {
	idx := 0
	for idx < len(coeffsDesc)-1 && (coeffsDesc[idx] == nil || coeffsDesc[idx].Sign() == 0) {
		idx++
	}
	out := make([]*big.Rat, len(coeffsDesc)-idx)
	for i := range out {
		out[i] = cloneBigRat(coeffsDesc[idx+i])
	}
	return out
}

func midpointRat(a, b *big.Rat) *big.Rat {
	sum := new(big.Rat).Add(a, b)
	return sum.Quo(sum, big.NewRat(2, 1))
}

func cloneBigRat(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(r)
}

func formatWilfCountResult(res *wilfCountResult) string {
	if res == nil {
		return "{}"
	}
	if res.BoundaryPresent {
		return fmt.Sprintf("{boundary_roots = %s, warning = %q}", formatWilfBoundaryRoots(res.BoundaryRoots), "rectangle boundary contains roots; shift or subdivide before applying Wilf count")
	}
	return fmt.Sprintf("{count = %d, variation_sum = %d}", res.Count, res.VariationSum)
}

func formatWilfIsolationResult(boxes []wilfIsolationBox, boundary []wilfBoundaryRoot, maxDepth int) string {
	if len(boundary) > 0 {
		return fmt.Sprintf("{boundary_roots = %s, warning = %q, max_depth = %d}", formatWilfBoundaryRoots(boundary), "boundary roots detected; Wilf isolation requires shifting the offending boundary", maxDepth)
	}
	return fmt.Sprintf("{count = %d, boxes = %s, max_depth = %d}", len(boxes), formatWilfBoxes(boxes), maxDepth)
}

func formatWilfBoundaryRoots(boundary []wilfBoundaryRoot) string {
	if len(boundary) == 0 {
		return "[]"
	}
	parts := make([]string, len(boundary))
	for i, side := range boundary {
		parts[i] = fmt.Sprintf("{side = %d, t = %s}", side.Side, formatRationalIntervals(side.Intervals))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatWilfBoxes(boxes []wilfIsolationBox) string {
	if len(boxes) == 0 {
		return "[]"
	}
	sort.Slice(boxes, func(i, j int) bool {
		if cmp := boxes[i].Rect.XMin.Cmp(boxes[j].Rect.XMin); cmp != 0 {
			return cmp < 0
		}
		if cmp := boxes[i].Rect.YMin.Cmp(boxes[j].Rect.YMin); cmp != 0 {
			return cmp < 0
		}
		if cmp := boxes[i].Rect.XMax.Cmp(boxes[j].Rect.XMax); cmp != 0 {
			return cmp < 0
		}
		return boxes[i].Rect.YMax.Cmp(boxes[j].Rect.YMax) < 0
	})
	parts := make([]string, len(boxes))
	for i, box := range boxes {
		parts[i] = fmt.Sprintf("{rect = [%s,%s] + i[%s,%s], count = %d}",
			box.Rect.XMin.RatString(),
			box.Rect.XMax.RatString(),
			box.Rect.YMin.RatString(),
			box.Rect.YMax.RatString(),
			box.Count,
		)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
