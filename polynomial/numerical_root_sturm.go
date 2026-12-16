package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type rationalInterval struct {
	Lo *big.Rat
	Hi *big.Rat
}

func SturmSequenceString(coeffsRaw string) (string, error) {
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	p := polyOverFieldFromDescendingRationalCoeffs(coeffsDesc, "x")
	if p.IsZero() {
		return "", fmt.Errorf("coefficient vector must not define the zero polynomial")
	}
	seq, _, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return "", err
	}
	parts := make([]string, len(seq))
	for i, term := range seq {
		parts[i] = term.String()
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}

func SturmCountString(coeffsRaw, aRaw, bRaw string) (string, error) {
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

	p := polyOverFieldFromDescendingRationalCoeffs(coeffsDesc, "x")
	if p.IsZero() {
		return "", fmt.Errorf("coefficient vector must not define the zero polynomial")
	}
	seq, squarefree, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return "", err
	}
	va, err := sturmVariationAt(seq, a)
	if err != nil {
		return "", err
	}
	vb, err := sturmVariationAt(seq, b)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("{count = %d, V(a) = %d, V(b) = %d, squarefree = %s}", va-vb, va, vb, squarefree.String()), nil
}

func SturmIsolateString(coeffsRaw string, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: sturm_isolate(coeffs[, bound])")
	}
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	p := polyOverFieldFromDescendingRationalCoeffs(coeffsDesc, "x")
	if p.IsZero() {
		return "", fmt.Errorf("coefficient vector must not define the zero polynomial")
	}
	_, squarefree, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return "", err
	}

	rationalRoots, irrationalPart, err := extractSquarefreeRationalRoots(squarefree)
	if err != nil {
		return "", err
	}

	var bound *big.Rat
	if len(optArgs) == 1 {
		bound, err = parseStandaloneExactRat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid bound: %w", err)
		}
		if bound.Sign() <= 0 {
			return "", fmt.Errorf("bound must be > 0")
		}
	} else {
		bound, err = cauchyBoundRational(squarefree)
		if err != nil {
			return "", err
		}
	}

	lo := new(big.Rat).Neg(new(big.Rat).Set(bound))
	hi := new(big.Rat).Set(bound)
	for {
		sign, err := evalPolyOverFieldAtRatSign(irrationalPart, lo)
		if err != nil {
			return "", err
		}
		if sign != 0 {
			break
		}
		lo.Sub(lo, big.NewRat(1, 1))
	}
	for {
		sign, err := evalPolyOverFieldAtRatSign(irrationalPart, hi)
		if err != nil {
			return "", err
		}
		if sign != 0 {
			break
		}
		hi.Add(hi, big.NewRat(1, 1))
	}

	intervals := make([]rationalInterval, 0, len(rationalRoots))
	for _, root := range rationalRoots {
		intervals = append(intervals, rationalInterval{Lo: new(big.Rat).Set(root), Hi: new(big.Rat).Set(root)})
	}

	if !polyOverFieldIsConstant(irrationalPart) {
		irrSeq, _, err := buildSturmSequenceSquarefree(irrationalPart)
		if err != nil {
			return "", err
		}
		cur := new(big.Rat).Set(lo)
		for cur.Cmp(hi) < 0 {
			next := nextUnitCut(cur, hi)
			count, err := sturmCountOnInterval(irrSeq, cur, next)
			if err != nil {
				return "", err
			}
			if count > 0 {
				irrIntervals, err := isolateDistinctRealRootsSturm(irrSeq, cur, next, count)
				if err != nil {
					return "", err
				}
				intervals = append(intervals, irrIntervals...)
			}
			cur = next
		}
	}

	sort.Slice(intervals, func(i, j int) bool {
		if cmp := intervals[i].Lo.Cmp(intervals[j].Lo); cmp != 0 {
			return cmp < 0
		}
		return intervals[i].Hi.Cmp(intervals[j].Hi) < 0
	})

	return fmt.Sprintf("{count = %d, bound = %s, intervals = %s, squarefree = %s}", len(intervals), bound.RatString(), formatRationalIntervals(intervals), squarefree.String()), nil
}

func buildSturmSequenceSquarefree(p *PolyOverField) ([]*PolyOverField, *PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return nil, nil, fmt.Errorf("sturm sequence requires a non-zero polynomial")
	}
	dp, err := p.Differentiate()
	if err != nil {
		return nil, nil, fmt.Errorf("sturm sequence derivative failed: %w", err)
	}
	g, err := squarefreeGCD(p, dp)
	if err != nil {
		return nil, nil, fmt.Errorf("sturm squarefree gcd failed: %w", err)
	}
	squarefree := p
	if g != nil && !g.IsZero() && !g.IsOne() {
		q, rem, err := PolyDivide(p, g)
		if err != nil {
			return nil, nil, fmt.Errorf("sturm squarefree division failed: %w", err)
		}
		if rem != nil && !rem.IsZero() {
			return nil, nil, fmt.Errorf("sturm squarefree division left a non-zero remainder")
		}
		squarefree = q
	}
	if polyOverFieldIsConstant(squarefree) {
		return []*PolyOverField{squarefree}, squarefree, nil
	}
	seq := []*PolyOverField{squarefree}
	curr, err := squarefree.Differentiate()
	if err != nil {
		return nil, nil, fmt.Errorf("sturm derivative failed: %w", err)
	}
	seq = append(seq, curr)
	prev := squarefree
	for !curr.IsZero() && !polyOverFieldIsConstant(curr) {
		_, rem, err := PolyDivide(prev, curr)
		if err != nil {
			return nil, nil, fmt.Errorf("sturm division failed: %w", err)
		}
		if rem == nil || rem.IsZero() {
			break
		}
		next := rem.Neg()
		seq = append(seq, next)
		prev = curr
		curr = next
	}
	if !curr.IsZero() && polyOverFieldIsConstant(curr) {
		return seq, squarefree, nil
	}
	return seq, squarefree, nil
}

func sturmCountOnInterval(seq []*PolyOverField, a, b *big.Rat) (int, error) {
	va, err := sturmVariationAt(seq, a)
	if err != nil {
		return 0, err
	}
	vb, err := sturmVariationAt(seq, b)
	if err != nil {
		return 0, err
	}
	return va - vb, nil
}

func sturmVariationAt(seq []*PolyOverField, x *big.Rat) (int, error) {
	prevSign := 0
	variations := 0
	for _, p := range seq {
		sign, err := evalPolyOverFieldAtRatSign(p, x)
		if err != nil {
			return 0, err
		}
		if sign == 0 {
			continue
		}
		if prevSign != 0 && sign != prevSign {
			variations++
		}
		prevSign = sign
	}
	return variations, nil
}

func isolateDistinctRealRootsSturm(seq []*PolyOverField, lo, hi *big.Rat, count int) ([]rationalInterval, error) {
	if count <= 0 {
		return nil, nil
	}
	if count == 1 {
		return []rationalInterval{{Lo: new(big.Rat).Set(lo), Hi: new(big.Rat).Set(hi)}}, nil
	}
	mid := new(big.Rat).Add(lo, hi)
	mid.Quo(mid, big.NewRat(2, 1))
	leftCount, err := sturmCountOnInterval(seq, lo, mid)
	if err != nil {
		return nil, err
	}
	rightCount := count - leftCount
	out := make([]rationalInterval, 0, count)
	if leftCount > 0 {
		left, err := isolateDistinctRealRootsSturm(seq, lo, mid, leftCount)
		if err != nil {
			return nil, err
		}
		out = append(out, left...)
	}
	if rightCount > 0 {
		right, err := isolateDistinctRealRootsSturm(seq, mid, hi, rightCount)
		if err != nil {
			return nil, err
		}
		out = append(out, right...)
	}
	return out, nil
}

func nextUnitCut(cur, hi *big.Rat) *big.Rat {
	nextInt := floorRat(cur)
	nextInt.Add(nextInt, big.NewInt(1))
	next := new(big.Rat).SetInt(nextInt)
	if next.Cmp(hi) > 0 {
		return new(big.Rat).Set(hi)
	}
	return next
}

func extractSquarefreeRationalRoots(p *PolyOverField) ([]*big.Rat, *PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || polyOverFieldIsConstant(p) {
		return nil, p, nil
	}
	coeffsAsc, err := polyOverFieldCoeffsAscendingRat(p)
	if err != nil {
		return nil, nil, err
	}
	integerCoeffs, err := integerizePolynomialCoeffs(coeffsAsc)
	if err != nil {
		return nil, nil, err
	}
	if len(integerCoeffs) < 2 {
		return nil, p, nil
	}

	roots := make([]*big.Rat, 0)
	seen := make(map[string]struct{})
	work := p

	zero := big.NewRat(0, 1)
	if val, err := evalPolyOverFieldAtRat(work, zero); err == nil && val.Sign() == 0 {
		roots = append(roots, big.NewRat(0, 1))
		linear := polyOverFieldFromDescendingRationalCoeffs([]*big.Rat{big.NewRat(1, 1), big.NewRat(0, 1)}, "x")
		q, rem, err := PolyDivide(work, linear)
		if err != nil {
			return nil, nil, err
		}
		if rem != nil && !rem.IsZero() {
			return nil, nil, fmt.Errorf("failed to remove rational root 0 exactly")
		}
		work = q
		coeffsAsc, err = polyOverFieldCoeffsAscendingRat(work)
		if err != nil {
			return nil, nil, err
		}
		integerCoeffs, err = integerizePolynomialCoeffs(coeffsAsc)
		if err != nil {
			return nil, nil, err
		}
	}

	if polyOverFieldIsConstant(work) {
		sort.Slice(roots, func(i, j int) bool { return roots[i].Cmp(roots[j]) < 0 })
		return roots, work, nil
	}

	constAbs := new(big.Int).Abs(integerCoeffs[0])
	leadAbs := new(big.Int).Abs(integerCoeffs[len(integerCoeffs)-1])
	numDivs, err := positiveDivisorsBigInt(constAbs)
	if err != nil {
		return nil, nil, err
	}
	denDivs, err := positiveDivisorsBigInt(leadAbs)
	if err != nil {
		return nil, nil, err
	}
	candidates := make([]*big.Rat, 0)
	for _, num := range numDivs {
		for _, den := range denDivs {
			cand := new(big.Rat).SetFrac(num, den)
			key := cand.RatString()
			if _, ok := seen[key]; !ok {
				seen[key] = struct{}{}
				candidates = append(candidates, cand)
			}
			neg := new(big.Rat).Neg(new(big.Rat).Set(cand))
			key = neg.RatString()
			if _, ok := seen[key]; !ok {
				seen[key] = struct{}{}
				candidates = append(candidates, neg)
			}
		}
	}
	sort.Slice(candidates, func(i, j int) bool { return candidates[i].Cmp(candidates[j]) < 0 })
	for _, cand := range candidates {
		val, err := evalPolyOverFieldAtRat(work, cand)
		if err != nil {
			return nil, nil, err
		}
		if val.Sign() != 0 {
			continue
		}
		roots = append(roots, new(big.Rat).Set(cand))
		linear := polyOverFieldFromDescendingRationalCoeffs([]*big.Rat{big.NewRat(1, 1), new(big.Rat).Neg(new(big.Rat).Set(cand))}, "x")
		q, rem, err := PolyDivide(work, linear)
		if err != nil {
			return nil, nil, err
		}
		if rem != nil && !rem.IsZero() {
			return nil, nil, fmt.Errorf("failed to remove rational root %s exactly", cand.RatString())
		}
		work = q
		if polyOverFieldIsConstant(work) {
			break
		}
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i].Cmp(roots[j]) < 0 })
	return roots, work, nil
}

func polyOverFieldFromDescendingRationalCoeffs(coeffs []*big.Rat, variable string) *PolyOverField {
	n := len(coeffs) - 1
	out := NewPolyOverFieldZero()
	for i, coeff := range coeffs {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		exp := n - i
		term := NewPolyOverFieldMonomial(variable, NewRationalConst(coeff), exp)
		out = out.Add(term)
	}
	return out
}

func polyOverFieldIsConstant(p *PolyOverField) bool {
	p = normalizePolyOverFieldInput(p)
	return p == nil || p.IsZero() || p.Head == nil
}

func parseExactRationalVectorLiteral(raw string) ([]*big.Rat, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("vector must use [...] syntax")
	}
	inner := strings.TrimSpace(raw[1 : len(raw)-1])
	if inner == "" {
		return nil, fmt.Errorf("vector must not be empty")
	}
	parts, err := splitNumericBracketArgs(inner)
	if err != nil {
		return nil, err
	}
	out := make([]*big.Rat, len(parts))
	for i, part := range parts {
		r, err := parseStandaloneExactRat(part)
		if err != nil {
			return nil, fmt.Errorf("vector entry %d: %w", i+1, err)
		}
		out[i] = r
	}
	return out, nil
}

func parseStandaloneExactRat(raw string) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(strings.TrimSpace(raw))
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil {
		return nil, fmt.Errorf("expected an exact rational expression")
	}
	return rat, nil
}

func polyOverFieldCoeffsAscendingRat(p *PolyOverField) ([]*big.Rat, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return []*big.Rat{big.NewRat(0, 1)}, nil
	}
	deg := p.Degree()
	coeffs := make([]*big.Rat, deg+1)
	if p.Const != nil && !p.Const.IsZero() {
		r, err := constantRationalFuncToRat(p.Const)
		if err != nil {
			return nil, err
		}
		coeffs[0] = r
	}
	for t := p.Head; t != nil; t = t.Next {
		r, err := constantRationalFuncToRat(t.Coeff)
		if err != nil {
			return nil, err
		}
		coeffs[t.Exp] = r
	}
	for i := range coeffs {
		if coeffs[i] == nil {
			coeffs[i] = big.NewRat(0, 1)
		}
	}
	return coeffs, nil
}

func evalPolyOverFieldAtRat(p *PolyOverField, x *big.Rat) (*big.Rat, error) {
	coeffs, err := polyOverFieldCoeffsAscendingRat(p)
	if err != nil {
		return nil, err
	}
	return evalPolyAtRat(coeffs, x), nil
}

func evalPolyOverFieldAtRatSign(p *PolyOverField, x *big.Rat) (int, error) {
	value, err := evalPolyOverFieldAtRat(p, x)
	if err != nil {
		return 0, err
	}
	return value.Sign(), nil
}

func constantRationalFuncToRat(r *RationalFunc) (*big.Rat, error) {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1), nil
	}
	if !r.IsConstant() {
		return nil, fmt.Errorf("expected a constant rational coefficient, got %s", r.String())
	}
	if r.Num == nil || r.Num.Const == nil || r.Den == nil || r.Den.Const == nil {
		return nil, fmt.Errorf("malformed constant rational coefficient")
	}
	return new(big.Rat).Quo(new(big.Rat).Set(r.Num.Const), new(big.Rat).Set(r.Den.Const)), nil
}

func integerizePolynomialCoeffs(coeffsAsc []*big.Rat) ([]*big.Int, error) {
	if len(coeffsAsc) == 0 {
		return nil, fmt.Errorf("coefficient list must not be empty")
	}
	lcm := big.NewInt(1)
	for _, coeff := range coeffsAsc {
		if coeff == nil {
			continue
		}
		lcm = lcmBigInt(lcm, coeff.Denom())
	}
	ints := make([]*big.Int, len(coeffsAsc))
	var gcd *big.Int
	for i, coeff := range coeffsAsc {
		if coeff == nil {
			ints[i] = big.NewInt(0)
			continue
		}
		scaled := new(big.Rat).Mul(coeff, new(big.Rat).SetInt(lcm))
		if !scaled.IsInt() {
			return nil, fmt.Errorf("failed to clear denominators exactly")
		}
		ints[i] = new(big.Int).Set(scaled.Num())
		if ints[i].Sign() != 0 {
			if gcd == nil {
				gcd = new(big.Int).Abs(new(big.Int).Set(ints[i]))
			} else {
				gcd = gcdBigInt(gcd, new(big.Int).Abs(new(big.Int).Set(ints[i])))
			}
		}
	}
	if gcd != nil && gcd.Sign() != 0 && gcd.Cmp(big.NewInt(1)) > 0 {
		for i := range ints {
			ints[i].Quo(ints[i], gcd)
		}
	}
	return ints, nil
}

func positiveDivisorsBigInt(n *big.Int) ([]*big.Int, error) {
	if n == nil || n.Sign() == 0 {
		return []*big.Int{big.NewInt(1)}, nil
	}
	if n.Sign() < 0 {
		n = new(big.Int).Abs(n)
	}
	if n.Cmp(big.NewInt(1)) == 0 {
		return []*big.Int{big.NewInt(1)}, nil
	}
	factors, err := FactorIntMCA(n)
	if err != nil {
		return nil, err
	}
	type primeExp struct {
		p *big.Int
		e int
	}
	parts := make([]primeExp, 0, len(factors))
	for _, f := range factors {
		if f.Prime == nil || f.Exp <= 0 {
			continue
		}
		if f.Prime.Cmp(big.NewInt(-1)) == 0 {
			continue
		}
		parts = append(parts, primeExp{p: new(big.Int).Set(f.Prime), e: f.Exp})
	}
	divs := []*big.Int{big.NewInt(1)}
	for _, part := range parts {
		next := make([]*big.Int, 0, len(divs)*(part.e+1))
		power := big.NewInt(1)
		for k := 0; k <= part.e; k++ {
			for _, d := range divs {
				next = append(next, new(big.Int).Mul(d, power))
			}
			power = new(big.Int).Mul(power, part.p)
		}
		divs = next
	}
	sort.Slice(divs, func(i, j int) bool { return divs[i].Cmp(divs[j]) < 0 })
	return divs, nil
}

func cauchyBoundRational(p *PolyOverField) (*big.Rat, error) {
	coeffsAsc, err := polyOverFieldCoeffsAscendingRat(p)
	if err != nil {
		return nil, err
	}
	if len(coeffsAsc) < 2 {
		return big.NewRat(1, 1), nil
	}
	lead := coeffsAsc[len(coeffsAsc)-1]
	if lead == nil || lead.Sign() == 0 {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	maxScaled := big.NewRat(0, 1)
	absLead := new(big.Rat).Abs(new(big.Rat).Set(lead))
	for i := 0; i < len(coeffsAsc)-1; i++ {
		coeff := coeffsAsc[i]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		scaled := new(big.Rat).Quo(new(big.Rat).Abs(new(big.Rat).Set(coeff)), absLead)
		if scaled.Cmp(maxScaled) > 0 {
			maxScaled = scaled
		}
	}
	bound := new(big.Rat).Add(big.NewRat(1, 1), maxScaled)
	ceil := new(big.Int).Quo(bound.Num(), bound.Denom())
	if new(big.Rat).SetInt(ceil).Cmp(bound) < 0 {
		ceil.Add(ceil, big.NewInt(1))
	}
	if ceil.Sign() <= 0 {
		ceil.SetInt64(1)
	}
	return new(big.Rat).SetInt(ceil), nil
}

func floorRat(r *big.Rat) *big.Int {
	if r == nil {
		return big.NewInt(0)
	}
	q := new(big.Int).Quo(new(big.Int).Set(r.Num()), new(big.Int).Set(r.Denom()))
	if r.Sign() < 0 {
		tmp := new(big.Rat).SetInt(q)
		if tmp.Cmp(r) > 0 {
			q.Sub(q, big.NewInt(1))
		}
	}
	return q
}

func formatRationalIntervals(intervals []rationalInterval) string {
	if len(intervals) == 0 {
		return "[]"
	}
	parts := make([]string, len(intervals))
	for i, iv := range intervals {
		if iv.Lo.Cmp(iv.Hi) == 0 {
			parts[i] = "[" + iv.Lo.RatString() + ", " + iv.Hi.RatString() + "]"
		} else {
			parts[i] = "(" + iv.Lo.RatString() + ", " + iv.Hi.RatString() + ")"
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
