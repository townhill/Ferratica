package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

type mobiusTransformInt struct {
	A *big.Int
	B *big.Int
	C *big.Int
	D *big.Int
}

func DescartesVariationsString(coeffsRaw string) (string, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	if len(coeffsDesc) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	return fmt.Sprintf("{variations = %d}", signVariationsDesc(coeffsDesc)), nil
}

func BudanCountString(coeffsRaw, aRaw, bRaw string) (string, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	a, err := parseStandaloneExactRat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid left endpoint: %w", err)
	}
	b, err := parseStandaloneExactRat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right endpoint: %w", err)
	}
	if a.Cmp(b) == 0 {
		return "", fmt.Errorf("interval endpoints must be distinct")
	}
	if a.Cmp(b) > 0 {
		a, b = b, a
	}
	aShift := shiftPolyDescRat(coeffsDesc, a)
	bShift := shiftPolyDescRat(coeffsDesc, b)
	va := signVariationsDesc(aShift)
	vb := signVariationsDesc(bShift)
	return fmt.Sprintf("{upper_bound = %d, var_a = %d, var_b = %d}", va-vb, va, vb), nil
}

func CauchyUpperBoundString(coeffsRaw string) (string, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	bound, err := cauchyPositiveUpperBoundInt(coeffsDesc)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{upper_bound = %s}", bound.RatString()), nil
}

func VincentIsolateString(coeffsRaw string) (string, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	intervals, err := vincentIsolateAllReal(coeffsDesc)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{count = %d, intervals = %s}", len(intervals), formatRationalIntervals(intervals)), nil
}

func vincentIsolateAllReal(coeffsDesc []*big.Rat) ([]rationalInterval, error) {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	if len(coeffsDesc) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}

	work := cloneRatSlice(coeffsDesc)
	intervals := make([]rationalInterval, 0)
	for len(work) > 1 && work[len(work)-1].Sign() == 0 {
		intervals = append(intervals, rationalInterval{Lo: big.NewRat(0, 1), Hi: big.NewRat(0, 1)})
		work = cloneRatSlice(work[:len(work)-1])
	}
	if len(work) < 2 {
		sortRationalIntervals(intervals)
		return intervals, nil
	}

	pos, err := vincentIsolatePositive(work)
	if err != nil {
		return nil, err
	}
	negPoly := reflectPolynomialDesc(work)
	neg, err := vincentIsolatePositive(negPoly)
	if err != nil {
		return nil, err
	}
	for _, iv := range neg {
		intervals = append(intervals, rationalInterval{
			Lo: new(big.Rat).Neg(cloneBigRat(iv.Hi)),
			Hi: new(big.Rat).Neg(cloneBigRat(iv.Lo)),
		})
	}
	intervals = append(intervals, pos...)
	sortRationalIntervals(intervals)
	return intervals, nil
}

func vincentIsolatePositive(coeffsDesc []*big.Rat) ([]rationalInterval, error) {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	if len(coeffsDesc) < 2 {
		return nil, nil
	}
	state := vincentState{
		Poly: trimLeadingZeroRatCoeffs(coeffsDesc),
		Map:  identityMobius(),
	}
	var intervals []rationalInterval
	if err := vincentIsolatePositiveRecursive(state, &intervals, 0); err != nil {
		return nil, err
	}
	sortRationalIntervals(intervals)
	return intervals, nil
}

type vincentState struct {
	Poly []*big.Rat
	Map  mobiusTransformInt
}

func vincentIsolatePositiveRecursive(state vincentState, intervals *[]rationalInterval, depth int) error {
	if len(state.Poly) < 2 {
		return nil
	}
	poly := leadingPositiveRatDesc(state.Poly)
	if len(poly) < 2 {
		return nil
	}
	if depth > 256 {
		return fmt.Errorf("vincent recursion exceeded depth 256")
	}

	lowerShift, err := cauchyPositiveLowerShift(poly)
	if err != nil {
		return err
	}
	if lowerShift.Sign() > 0 {
		poly = shiftPolyDescRat(poly, new(big.Rat).SetInt(lowerShift))
		state.Map = composeMobius(state.Map, shiftMobius(lowerShift))
	}

	poly, exactOnes, err := stripUnitRoots(poly)
	if err != nil {
		return err
	}
	for i := 0; i < exactOnes; i++ {
		root := applyMobiusRat(state.Map, big.NewRat(1, 1))
		*intervals = append(*intervals, rationalInterval{Lo: root, Hi: cloneBigRat(root)})
	}
	if len(poly) < 2 {
		return nil
	}

	vars := signVariationsDesc(poly)
	if vars == 0 {
		return nil
	}
	if vars == 1 {
		iv, err := vincentFinalInterval(state.Map, poly)
		if err != nil {
			return err
		}
		*intervals = append(*intervals, iv)
		return nil
	}

	leftPoly := mobiusTransformPolyDesc(poly, unitFractionMobius())
	rightPoly := shiftPolyDescRat(poly, big.NewRat(1, 1))
	leftState := vincentState{Poly: leftPoly, Map: composeMobius(state.Map, unitFractionMobius())}
	rightState := vincentState{Poly: rightPoly, Map: composeMobius(state.Map, shiftMobius(big.NewInt(1)))}
	if err := vincentIsolatePositiveRecursive(leftState, intervals, depth+1); err != nil {
		return err
	}
	if err := vincentIsolatePositiveRecursive(rightState, intervals, depth+1); err != nil {
		return err
	}
	return nil
}

func stripUnitRoots(coeffsDesc []*big.Rat) ([]*big.Rat, int, error) {
	poly := trimLeadingZeroRatCoeffs(coeffsDesc)
	count := 0
	for len(poly) > 1 {
		value := evalRatPolyDesc(poly, big.NewRat(1, 1))
		if value.Sign() != 0 {
			break
		}
		var rem *big.Rat
		poly, rem = divideByXMinusOneDesc(poly)
		if rem.Sign() != 0 {
			return nil, 0, fmt.Errorf("unit-root deflation failed")
		}
		count++
	}
	return poly, count, nil
}

func vincentFinalInterval(m mobiusTransformInt, poly []*big.Rat) (rationalInterval, error) {
	if len(poly) == 2 && poly[0].Sign() != 0 {
		local := new(big.Rat).Neg(cloneBigRat(poly[1]))
		local.Quo(local, poly[0])
		root := applyMobiusRat(m, local)
		return rationalInterval{Lo: root, Hi: cloneBigRat(root)}, nil
	}
	lo := applyMobiusRat(m, big.NewRat(0, 1))
	if m.C.Sign() == 0 {
		ub, err := cauchyPositiveUpperBoundInt(poly)
		if err != nil {
			return rationalInterval{}, err
		}
		hi := applyMobiusRat(m, ub)
		return rationalInterval{Lo: lo, Hi: hi}, nil
	}
	hi := new(big.Rat).SetFrac(new(big.Int).Set(m.A), new(big.Int).Set(m.C))
	if lo.Cmp(hi) > 0 {
		lo, hi = hi, lo
	}
	return rationalInterval{Lo: lo, Hi: hi}, nil
}

func identityMobius() mobiusTransformInt {
	return mobiusTransformInt{A: big.NewInt(1), B: big.NewInt(0), C: big.NewInt(0), D: big.NewInt(1)}
}

func shiftMobius(k *big.Int) mobiusTransformInt {
	return mobiusTransformInt{A: big.NewInt(1), B: new(big.Int).Set(k), C: big.NewInt(0), D: big.NewInt(1)}
}

func unitFractionMobius() mobiusTransformInt {
	return mobiusTransformInt{A: big.NewInt(0), B: big.NewInt(1), C: big.NewInt(1), D: big.NewInt(1)}
}

func composeMobius(left, right mobiusTransformInt) mobiusTransformInt {
	return mobiusTransformInt{
		A: new(big.Int).Add(new(big.Int).Mul(left.A, right.A), new(big.Int).Mul(left.B, right.C)),
		B: new(big.Int).Add(new(big.Int).Mul(left.A, right.B), new(big.Int).Mul(left.B, right.D)),
		C: new(big.Int).Add(new(big.Int).Mul(left.C, right.A), new(big.Int).Mul(left.D, right.C)),
		D: new(big.Int).Add(new(big.Int).Mul(left.C, right.B), new(big.Int).Mul(left.D, right.D)),
	}
}

func applyMobiusRat(m mobiusTransformInt, x *big.Rat) *big.Rat {
	num := new(big.Rat).Add(new(big.Rat).Mul(new(big.Rat).SetInt(m.A), x), new(big.Rat).SetInt(m.B))
	den := new(big.Rat).Add(new(big.Rat).Mul(new(big.Rat).SetInt(m.C), x), new(big.Rat).SetInt(m.D))
	return num.Quo(num, den)
}

func mobiusTransformPolyDesc(coeffsDesc []*big.Rat, m mobiusTransformInt) []*big.Rat {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	numLin := []*big.Rat{new(big.Rat).SetInt(m.B), new(big.Rat).SetInt(m.A)}
	denLin := []*big.Rat{new(big.Rat).SetInt(m.D), new(big.Rat).SetInt(m.C)}
	acc := []*big.Rat{cloneBigRat(coeffsDesc[0])}
	denPow := []*big.Rat{big.NewRat(1, 1)}
	for _, coeff := range coeffsDesc[1:] {
		denPow = mulRatPolyAsc(denPow, denLin)
		acc = addRatPolyAsc(mulRatPolyAsc(acc, numLin), scaleRatPolyAsc(denPow, coeff))
	}
	return trimLeadingZeroRatCoeffs(ascToDescRat(acc))
}

func shiftPolyDescRat(coeffsDesc []*big.Rat, shift *big.Rat) []*big.Rat {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	acc := []*big.Rat{cloneBigRat(coeffsDesc[0])}
	linear := []*big.Rat{cloneBigRat(shift), big.NewRat(1, 1)}
	for _, coeff := range coeffsDesc[1:] {
		acc = addRatPolyAsc(mulRatPolyAsc(acc, linear), []*big.Rat{cloneBigRat(coeff)})
	}
	return trimLeadingZeroRatCoeffs(ascToDescRat(acc))
}

func divideByXMinusOneDesc(coeffsDesc []*big.Rat) ([]*big.Rat, *big.Rat) {
	n := len(coeffsDesc) - 1
	quot := make([]*big.Rat, n)
	quot[0] = cloneBigRat(coeffsDesc[0])
	for i := 1; i < n; i++ {
		quot[i] = new(big.Rat).Add(cloneBigRat(coeffsDesc[i]), quot[i-1])
	}
	rem := cloneBigRat(coeffsDesc[n])
	if n > 0 {
		rem.Add(rem, quot[n-1])
	}
	return trimLeadingZeroRatCoeffs(quot), rem
}

func cauchyPositiveLowerShift(coeffsDesc []*big.Rat) (*big.Int, error) {
	recip := reverseRatDesc(coeffsDesc)
	ub, err := cauchyPositiveUpperBoundInt(recip)
	if err != nil {
		return nil, err
	}
	if ub.Sign() == 0 {
		return big.NewInt(0), nil
	}
	one := big.NewRat(1, 1)
	lower := new(big.Rat).Quo(one, ub)
	return floorRat(lower), nil
}

func cauchyPositiveUpperBoundInt(coeffsDesc []*big.Rat) (*big.Rat, error) {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	if len(coeffsDesc) < 2 {
		return nil, fmt.Errorf("cauchy bound requires degree at least 1")
	}
	coeffsDesc = leadingPositiveRatDesc(coeffsDesc)
	lead := coeffsDesc[0]
	type negCoeff struct {
		k   int
		val *big.Rat
	}
	negatives := make([]negCoeff, 0)
	for i := 1; i < len(coeffsDesc); i++ {
		c := new(big.Rat).Quo(cloneBigRat(coeffsDesc[i]), lead)
		if c.Sign() < 0 {
			negatives = append(negatives, negCoeff{k: i, val: new(big.Rat).Neg(c)})
		}
	}
	if len(negatives) == 0 {
		return big.NewRat(0, 1), nil
	}
	lambda := big.NewRat(int64(len(negatives)), 1)
	maxU := big.NewInt(1)
	for _, neg := range negatives {
		target := new(big.Rat).Mul(lambda, neg.val)
		u := integerRootCeilRat(target, neg.k)
		if u.Cmp(maxU) > 0 {
			maxU = u
		}
	}
	return new(big.Rat).SetInt(maxU), nil
}

func integerRootCeilRat(target *big.Rat, k int) *big.Int {
	if target.Sign() <= 0 {
		return big.NewInt(0)
	}
	one := big.NewInt(1)
	hi := big.NewInt(1)
	for compareIntPowerToRat(hi, k, target) < 0 {
		hi.Mul(hi, big.NewInt(2))
	}
	lo := big.NewInt(0)
	for new(big.Int).Sub(hi, lo).Cmp(one) > 0 {
		mid := new(big.Int).Add(lo, hi)
		mid.Rsh(mid, 1)
		if compareIntPowerToRat(mid, k, target) >= 0 {
			hi = mid
		} else {
			lo = mid
		}
	}
	return hi
}

func compareIntPowerToRat(x *big.Int, k int, target *big.Rat) int {
	pow := new(big.Int).Exp(x, big.NewInt(int64(k)), nil)
	left := new(big.Int).Mul(pow, target.Denom())
	return left.Cmp(target.Num())
}

func signVariationsDesc(coeffsDesc []*big.Rat) int {
	prevSign := 0
	variations := 0
	for _, c := range coeffsDesc {
		if c == nil || c.Sign() == 0 {
			continue
		}
		sign := c.Sign()
		if prevSign != 0 && sign != prevSign {
			variations++
		}
		prevSign = sign
	}
	return variations
}

func reflectPolynomialDesc(coeffsDesc []*big.Rat) []*big.Rat {
	coeffsDesc = trimLeadingZeroRatCoeffs(coeffsDesc)
	deg := len(coeffsDesc) - 1
	out := make([]*big.Rat, len(coeffsDesc))
	for i, c := range coeffsDesc {
		power := deg - i
		out[i] = cloneBigRat(c)
		if power%2 != 0 {
			out[i].Neg(out[i])
		}
	}
	return trimLeadingZeroRatCoeffs(out)
}

func leadingPositiveRatDesc(coeffsDesc []*big.Rat) []*big.Rat {
	out := cloneRatSlice(trimLeadingZeroRatCoeffs(coeffsDesc))
	if len(out) > 0 && out[0].Sign() < 0 {
		for i := range out {
			out[i].Neg(out[i])
		}
	}
	return out
}

func evalRatPolyDesc(coeffsDesc []*big.Rat, x *big.Rat) *big.Rat {
	acc := big.NewRat(0, 1)
	for _, coeff := range coeffsDesc {
		acc.Mul(acc, x)
		acc.Add(acc, coeff)
	}
	return acc
}

func cloneRatSlice(in []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(in))
	for i := range in {
		out[i] = cloneBigRat(in[i])
	}
	return out
}

func reverseRatDesc(in []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(in))
	for i := range in {
		out[i] = cloneBigRat(in[len(in)-1-i])
	}
	return trimLeadingZeroRatCoeffs(out)
}

func addRatPolyAsc(a, b []*big.Rat) []*big.Rat {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewRat(0, 1)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Add(out[i], b[i])
		}
	}
	return trimTrailingZeroRatAsc(out)
}

func mulRatPolyAsc(a, b []*big.Rat) []*big.Rat {
	if len(a) == 0 || len(b) == 0 {
		return []*big.Rat{big.NewRat(0, 1)}
	}
	out := make([]*big.Rat, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewRat(0, 1)
	}
	for i := range a {
		for j := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return trimTrailingZeroRatAsc(out)
}

func scaleRatPolyAsc(poly []*big.Rat, scale *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(poly))
	for i := range poly {
		out[i] = new(big.Rat).Mul(poly[i], scale)
	}
	return trimTrailingZeroRatAsc(out)
}

func trimTrailingZeroRatAsc(in []*big.Rat) []*big.Rat {
	last := len(in) - 1
	for last > 0 && (in[last] == nil || in[last].Sign() == 0) {
		last--
	}
	out := make([]*big.Rat, last+1)
	for i := range out {
		if in[i] == nil {
			out[i] = big.NewRat(0, 1)
		} else {
			out[i] = cloneBigRat(in[i])
		}
	}
	return out
}

func ascToDescRat(in []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(in))
	for i := range in {
		out[len(in)-1-i] = cloneBigRat(in[i])
	}
	return out
}

func sortRationalIntervals(intervals []rationalInterval) {
	sort.Slice(intervals, func(i, j int) bool {
		if cmp := intervals[i].Lo.Cmp(intervals[j].Lo); cmp != 0 {
			return cmp < 0
		}
		return intervals[i].Hi.Cmp(intervals[j].Hi) < 0
	})
}
