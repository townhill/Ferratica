package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

const subproductInterpolationThreshold = 8

type normalizedRatPoint struct {
	x *big.Rat
	y *big.Rat
}

type normalizedRFPoint struct {
	x *big.Rat
	y *RationalFunc
}

type subproductNode struct {
	start int
	end   int
	poly  *PolyOverField
	left  *subproductNode
	right *subproductNode
}

func normalizeRatInterpolationPoints(points map[*big.Rat]*big.Rat) ([]normalizedRatPoint, error) {
	if len(points) == 0 {
		return nil, nil
	}
	normalized := make([]normalizedRatPoint, 0, len(points))
	indexByX := make(map[string]int, len(points))
	for xi, yi := range points {
		if xi == nil || yi == nil {
			return nil, fmt.Errorf("interpolation points must be non-nil")
		}
		xVal := new(big.Rat).Set(xi)
		yVal := new(big.Rat).Set(yi)
		key := xVal.RatString()
		if idx, ok := indexByX[key]; ok {
			if normalized[idx].y.Cmp(yVal) != 0 {
				return nil, fmt.Errorf("duplicate x-value %s has conflicting y-values", key)
			}
			continue
		}
		indexByX[key] = len(normalized)
		normalized = append(normalized, normalizedRatPoint{x: xVal, y: yVal})
	}
	sort.Slice(normalized, func(i, j int) bool {
		return normalized[i].x.Cmp(normalized[j].x) < 0
	})
	return normalized, nil
}

func normalizeRFInterpolationPoints(points map[*big.Rat]*RationalFunc) ([]normalizedRFPoint, error) {
	if len(points) == 0 {
		return nil, nil
	}
	normalized := make([]normalizedRFPoint, 0, len(points))
	indexByX := make(map[string]int, len(points))
	for xi, yi := range points {
		if xi == nil || yi == nil {
			return nil, fmt.Errorf("interpolation points must be non-nil")
		}
		xVal := new(big.Rat).Set(xi)
		yVal := yi.Simplify()
		key := xVal.RatString()
		if idx, ok := indexByX[key]; ok {
			if !normalized[idx].y.Sub(yVal).IsZero() {
				return nil, fmt.Errorf("duplicate x-value %s has conflicting y-values", key)
			}
			continue
		}
		indexByX[key] = len(normalized)
		normalized = append(normalized, normalizedRFPoint{x: xVal, y: yVal})
	}
	sort.Slice(normalized, func(i, j int) bool {
		return normalized[i].x.Cmp(normalized[j].x) < 0
	})
	return normalized, nil
}

func buildSubproductTree(xs []*big.Rat, variable string) *subproductNode {
	if len(xs) == 0 {
		return nil
	}
	var build func(start, end int) *subproductNode
	build = func(start, end int) *subproductNode {
		if end-start == 1 {
			leafPoly := NewPolyOverFieldVar(variable).Sub(NewPolyOverFieldConst(NewRationalConst(xs[start])))
			return &subproductNode{
				start: start,
				end:   end,
				poly:  leafPoly,
			}
		}
		mid := start + (end-start)/2
		left := build(start, mid)
		right := build(mid, end)
		return &subproductNode{
			start: start,
			end:   end,
			poly:  left.poly.Mul(right.poly),
			left:  left,
			right: right,
		}
	}
	return build(0, len(xs))
}

func evaluatePolyAtPointsSubproduct(f *PolyOverField, xs []*big.Rat, variable string) ([]*big.Rat, error) {
	if len(xs) == 0 {
		return nil, nil
	}
	root := buildSubproductTree(xs, variable)
	values := make([]*big.Rat, len(xs))

	var evalRec func(node *subproductNode, poly *PolyOverField) error
	evalRec = func(node *subproductNode, poly *PolyOverField) error {
		if node == nil {
			return nil
		}
		if node.end-node.start == 1 {
			val, ok := primitiveCancellationEvalAtRat(poly, xs[node.start])
			if !ok {
				return fmt.Errorf("failed evaluating interpolation polynomial at x=%s", xs[node.start].RatString())
			}
			values[node.start] = val
			return nil
		}
		_, remLeft, err := PolyDivide(poly, node.left.poly)
		if err != nil {
			return err
		}
		_, remRight, err := PolyDivide(poly, node.right.poly)
		if err != nil {
			return err
		}
		if err := evalRec(node.left, remLeft); err != nil {
			return err
		}
		return evalRec(node.right, remRight)
	}

	if err := evalRec(root, f); err != nil {
		return nil, err
	}
	return values, nil
}

func interpolateRatPointsSubproduct(points []normalizedRatPoint, variable string) (*PolyOverField, error) {
	rfPoints := make([]normalizedRFPoint, 0, len(points))
	for _, p := range points {
		rfPoints = append(rfPoints, normalizedRFPoint{
			x: p.x,
			y: NewRationalConst(p.y),
		})
	}
	return interpolateRFPointsSubproduct(rfPoints, variable)
}

func interpolateRFPointsSubproduct(points []normalizedRFPoint, variable string) (*PolyOverField, error) {
	n := len(points)
	if n == 0 {
		return NewPolyOverFieldZero(), nil
	}

	// Use general fast CRA (MCA 10.22) first: interpolation is precisely CRT
	// with linear moduli (z - x_i). Keep the previous derivative/subproduct path
	// as a fallback in case a future non-field coefficient corner case appears.
	if viaCRT, err := interpolateRFPointsFastCRT(points, variable); err == nil {
		return viaCRT, nil
	}

	xs := make([]*big.Rat, n)
	for i, p := range points {
		xs[i] = p.x
	}

	root := buildSubproductTree(xs, variable)
	if root == nil {
		return NewPolyOverFieldZero(), nil
	}

	MPrime, err := root.poly.Differentiate()
	if err != nil {
		return nil, err
	}
	MPrimeAtXi, err := evaluatePolyAtPointsSubproduct(MPrime, xs, variable)
	if err != nil {
		return nil, err
	}

	weights := make([]*RationalFunc, n)
	for i := 0; i < n; i++ {
		if MPrimeAtXi[i] == nil || MPrimeAtXi[i].Sign() == 0 {
			return nil, fmt.Errorf("interpolation points must be distinct")
		}
		inv := NewRationalConst(new(big.Rat).Inv(MPrimeAtXi[i]))
		weights[i] = points[i].y.Mul(inv).Simplify()
	}

	var assemble func(node *subproductNode) *PolyOverField
	assemble = func(node *subproductNode) *PolyOverField {
		if node.end-node.start == 1 {
			return NewPolyOverFieldConst(weights[node.start])
		}
		left := assemble(node.left)
		right := assemble(node.right)
		return left.Mul(node.right.poly).Add(right.Mul(node.left.poly))
	}

	return assemble(root), nil
}

func interpolateRFPointsFastCRT(points []normalizedRFPoint, variable string) (*PolyOverField, error) {
	moduli := make([]*PolyOverField, len(points))
	residues := make([]*PolyOverField, len(points))
	z := NewPolyOverFieldVar(variable)
	for i, p := range points {
		moduli[i] = z.Sub(NewPolyOverFieldConst(NewRationalConst(p.x)))
		residues[i] = NewPolyOverFieldConst(p.y)
	}
	return FastChineseRemainderPolyOverField(moduli, residues)
}

func interpolateRatPointsLagrange(points []normalizedRatPoint, variable string) (*PolyOverField, error) {
	if len(points) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	res := NewPolyOverFieldZero()
	z := NewPolyOverFieldVar(variable)

	for i, pi := range points {
		term := NewPolyOverFieldConst(NewRationalConst(pi.y))
		denom := big.NewRat(1, 1)
		for j, pj := range points {
			if i == j {
				continue
			}
			factor := z.Sub(NewPolyOverFieldConst(NewRationalConst(pj.x)))
			term = term.Mul(factor)
			diff := new(big.Rat).Sub(pi.x, pj.x)
			denom.Mul(denom, diff)
		}
		term = term.Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Inv(denom))))
		res = res.Add(term)
	}
	return res, nil
}

func interpolateRFPointsLagrange(points []normalizedRFPoint, variable string) (*PolyOverField, error) {
	if len(points) == 0 {
		return NewPolyOverFieldZero(), nil
	}
	res := NewPolyOverFieldZero()
	z := NewPolyOverFieldVar(variable)

	for i, pi := range points {
		term := NewPolyOverFieldConst(pi.y)
		denom := big.NewRat(1, 1)
		for j, pj := range points {
			if i == j {
				continue
			}
			factor := z.Sub(NewPolyOverFieldConst(NewRationalConst(pj.x)))
			term = term.Mul(factor)
			diff := new(big.Rat).Sub(pi.x, pj.x)
			denom.Mul(denom, diff)
		}
		term = term.Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Inv(denom))))
		res = res.Add(term)
	}
	return res, nil
}
