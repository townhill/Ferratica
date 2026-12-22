package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Hilbert transform of a rational function,
//
//	H f(x) = (1/pi) PV int_{-inf}^{inf} f(t)/(t - x) dt,
//
// the convention of Debnath and Bhatta, Integral Transforms and Their Applications, 3rd ed.,
// eq. (9.2.1) (p.400, PDF p.427), and of NIST DLMF 1.14.41. Under it H cos(a t) = -sin(a x)
// (9.2.12, p.402). Erdélyi, Tables of Integral Transforms Vol. II (1954), Ch. XV (p.239), uses
// the same convention, and its entries 15.2 (6)-(7) (p.244) are the base case below.
// Poularikas's handbook, section 7.2 eq. 7.1, uses the opposite sign.
//
// Scope: f = N/D rational in t over Q(i)(parameters) with deg N < deg D (f decays, so the
// integral converges at infinity) and no pole on the real line. Anything else is declined with
// an error: a real pole makes H f a distribution, and a polynomial part does not decay (Table
// B-7 entry 1, H 1 = 0, holds only as a symmetric limit at infinity and is not extended here).
//
// Method. Split f = f_+ + f_-, collecting the poles in the upper and lower half-planes. Table
// B-7 entries 3-4 (p.659, PDF p.686) give H[(t + a)^(-1)] = i (x + a)^(-1) for Im a > 0 and
// -i (x + a)^(-1) for Im a < 0, and the derivative rule (9.3.4), H{f'} = d/dx H f (Theorem
// 9.3.1, p.403), carries them to every power. Hence
//
//	H f = i (f_- - f_+).
//
// It is the unique rational g vanishing at infinity with f - i g = 2 f_- free of poles in the
// closed upper half-plane and f + i g = 2 f_+ free of poles in the closed lower half-plane:
// the difference of two such g would be a pole-free rational function vanishing at infinity.
// This is the analytic-signal relation f_c = f - i H f of section 9.4, eq. (9.4.7) (p.407). An
// answer over Q(i) is checked against it before it is returned; a quadratic block over
// Q(i)(delta) is checked by rebuilding its partial fractions exactly, and every one-sided block
// by a second half-plane count (verify).
//
// The split is exact (hilbert_halfplane.go): the denominator is factored over Q(i) by a
// certified factorization, each irreducible factor is placed by a Sturm/Cauchy-index count, and
// a quadratic factor with one root on each side is split over Q(i)(delta). With parameters, the
// denominator must factor over Q(parameters) into factors of degree at most 2 whose roots lie in
// Q(i)(parameters); the half-plane of each root rho then enters the answer as sgn(Im rho),
// written with re() and im() of the parameters when rho is affine in them. The answer holds
// wherever those signs are nonzero (no pole on the real line) and the printed expression is
// defined: where two poles merge, such as a = 1 in 1/((t^2+1)*(t^2+a^2)), the partial-fraction
// coefficients have a pole and the transform is the limit. No sign is ever guessed.

// HilbertTransformString returns the Hilbert transform of expr, a rational function of timeVar,
// as an expression in outVar. With "" for outVar it is x, or the first of x1, x2, ... when expr
// contains x as a parameter; an outVar that is given and occurs in expr is an error.
func HilbertTransformString(expr, timeVar, outVar string) (string, error) {
	t := normalizeStandaloneVariable(timeVar, "t")
	x := strings.TrimSpace(outVar)
	if x == "" {
		used := identifiersIn(expr)
		used[t] = true
		x = firstUnusedSymbol(used, "x")
	}
	for _, v := range []string{t, x} {
		if !isStandaloneIdentifier(v) || isReservedConstantSymbol(v) {
			return "", fmt.Errorf("%q is not a variable name", v)
		}
	}
	if t == x {
		return "", fmt.Errorf("the integration variable and the transform variable are both %s", t)
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	reader := &hilbertReader{t: t, params: map[string]bool{}}
	f, err := reader.read(parsed)
	if err != nil {
		return "", err
	}
	if reader.params[x] {
		return "", fmt.Errorf("the function already contains the transform variable %s", x)
	}
	if f, err = hfReduce(f); err != nil {
		return "", err
	}
	if len(f.num) == 0 {
		return "0", nil
	}
	if f.num.deg() >= f.den.deg() {
		return "", fmt.Errorf("the function does not decay at infinity (numerator degree %d, denominator degree %d): "+
			"the Hilbert transform of its polynomial part is not a convergent principal value", f.num.deg(), f.den.deg())
	}
	params := hilbertSortedKeys(reader.params)
	res, err := hilbertTransformRational(f, params, t)
	if err != nil {
		return "", err
	}
	return res.format(x)
}

// Block kinds of the partial-fraction split.
const (
	hbUpper = iota // every root in the upper half-plane: H = -i * block
	hbLower        // every root in the lower half-plane: H = +i * block
	hbDelta        // h^m, h quadratic over Q(i) with one root on each side
	hbRoot         // (t - rho)^m with rho depending on the parameters
)

// hilbertBlock is one factor D_j of the denominator D = prod D_j (pairwise coprime, monic).
type hilbertBlock struct {
	kind int
	den  hpoly
	h    hpoly // hbDelta: the quadratic
	m    int   // hbDelta, hbRoot: the multiplicity
	root hq    // hbRoot: the pole
}

// hilbertResult is H f as a sum of groups, each a rational function of x times a constant
// factor: 1, a radical, or a sign sgn(L).
type hilbertResult struct {
	groups  map[string]*hilbertGroup
	display []hilbertDisplayFactor
}

type hilbertGroup struct {
	kind int    // hgPlain, hgRadical or hgSign
	key  string // the factor as printed ("" for 1)
	sum  hfrac
}

const (
	hgPlain = iota
	hgRadical
	hgSign
)

func (r *hilbertResult) add(kind int, key string, term hfrac) error {
	g := r.groups[key]
	if g == nil {
		g = &hilbertGroup{kind: kind, key: key, sum: hfrac{nil, hpOne()}}
		r.groups[key] = g
	}
	sum, err := hfReduce(hfAdd(g.sum, term))
	if err != nil {
		return err
	}
	g.sum = sum
	return nil
}

func (r *hilbertResult) sortedGroups() []*hilbertGroup {
	out := make([]*hilbertGroup, 0, len(r.groups))
	for _, g := range r.groups {
		if len(g.sum.num) != 0 {
			out = append(out, g)
		}
	}
	sort.Slice(out, func(a, b int) bool {
		if out[a].kind != out[b].kind {
			return out[a].kind < out[b].kind
		}
		return out[a].key < out[b].key
	})
	return out
}

func hilbertTransformRational(f hfrac, params []string, t string) (*hilbertResult, error) {
	var blocks []hilbertBlock
	var display []hilbertDisplayFactor
	var err error
	if hpIsConst(f.den) {
		blocks, err = hilbertConstantBlocks(f.den, t)
		if err == nil {
			display, err = hilbertConstantDisplay(f.den, t)
		}
	} else {
		blocks, display, err = hilbertParametricBlocks(f.den, params, t)
	}
	if err != nil {
		return nil, err
	}
	parts, err := hilbertPartialFractions(f, blocks)
	if err != nil {
		return nil, err
	}
	res := &hilbertResult{groups: map[string]*hilbertGroup{}, display: display}
	for j, b := range blocks {
		if err := res.addBlock(b, parts[j], params); err != nil {
			return nil, err
		}
	}
	if err := res.verify(f, blocks); err != nil {
		return nil, err
	}
	return res, nil
}

// addBlock adds H[P/D_j] for one block.
func (r *hilbertResult) addBlock(b hilbertBlock, p hpoly, params []string) error {
	switch b.kind {
	case hbUpper:
		return r.add(hgPlain, "", hfrac{hpScale(p, hqI().neg()), b.den})
	case hbLower:
		return r.add(hgPlain, "", hfrac{hpScale(p, hqI()), b.den})
	case hbDelta:
		w0, err := hilbertDeltaBlock(b.h, b.m, p)
		if err != nil {
			return err
		}
		rad, err := hilbertDeltaRadical(b.h)
		if err != nil {
			return err
		}
		kind := hgRadical
		if rad.key == "" {
			kind = hgPlain
		}
		return r.add(kind, rad.key, hfrac{hpScale(w0, rad.gamma), b.den})
	case hbRoot:
		s, err := hilbertImSign(b.root, params)
		if err != nil {
			return err
		}
		// H[P/(t - rho)^m] = -i sgn(Im rho) P/(t - rho)^m, sgn(Im rho) = eps * sgn(L).
		term := hfrac{hpScale(p, hqI().neg().mul(hqInt(int64(s.eps)))), b.den}
		if s.key == "" {
			return r.add(hgPlain, "", term)
		}
		return r.add(hgSign, "sgn("+s.key+")", term)
	}
	return errors.New("internal error: unknown block kind")
}

// hilbertPartialFractions writes f = N/D, D = prod D_j monic, as sum P_j/D_j with deg P_j <
// deg D_j: P_j = N * (D/D_j)^(-1) mod D_j. The identity is checked exactly.
func hilbertPartialFractions(f hfrac, blocks []hilbertBlock) ([]hpoly, error) {
	prod := hpOne()
	for _, b := range blocks {
		prod = hpMul(prod, b.den)
	}
	if !hpEqual(prod, f.den) {
		return nil, errors.New("internal error: the blocks do not multiply to the denominator")
	}
	parts := make([]hpoly, len(blocks))
	check := hpoly(nil)
	for j, b := range blocks {
		cof, err := hpExactDiv(f.den, b.den)
		if err != nil {
			return nil, err
		}
		inv, err := hpInvMod(cof, b.den)
		if err != nil {
			return nil, err
		}
		_, pj, err := hpDivMod(hpMul(f.num, inv), b.den)
		if err != nil {
			return nil, err
		}
		parts[j] = pj
		check = hpAdd(check, hpMul(pj, cof))
	}
	if !hpEqual(check, f.num) {
		return nil, errors.New("internal error: the partial fractions do not add up to the function")
	}
	return parts, nil
}

// hilbertConstantBlocks splits a monic parameter-free denominator over Q(i) into the block of
// its upper-half-plane roots, the block of its lower-half-plane roots, and one block per
// quadratic factor with a root on each side.
func hilbertConstantBlocks(d hpoly, t string) ([]hilbertBlock, error) {
	factors, err := hilbertFactorGaussian(d)
	if err != nil {
		return nil, err
	}
	upper, lower := hpOne(), hpOne()
	var deltas []hilbertBlock
	for _, fac := range factors {
		realRoots, up, err := hilbertHalfPlaneCounts(fac.poly)
		if err != nil {
			return nil, err
		}
		if realRoots > 0 {
			return nil, fmt.Errorf("the function has a pole on the real line (a root of %s): "+
				"its Hilbert transform is not a classical principal value", hilbertPolyString(fac.poly, t))
		}
		n := fac.poly.deg()
		switch {
		case up == n:
			upper = hpMul(upper, hpPow(fac.poly, fac.mult))
		case up == 0:
			lower = hpMul(lower, hpPow(fac.poly, fac.mult))
		case n == 2:
			deltas = append(deltas, hilbertBlock{kind: hbDelta, den: hpPow(fac.poly, fac.mult), h: fac.poly, m: fac.mult})
		default:
			return nil, fmt.Errorf("the factor %s, irreducible over Q(i), has %d of its %d roots in the upper half-plane: "+
				"splitting it needs an algebraic extension of degree above 2, which is not implemented", hilbertPolyString(fac.poly, t), up, n)
		}
	}
	var blocks []hilbertBlock
	if upper.deg() > 0 {
		blocks = append(blocks, hilbertBlock{kind: hbUpper, den: upper})
	}
	if lower.deg() > 0 {
		blocks = append(blocks, hilbertBlock{kind: hbLower, den: lower})
	}
	return append(blocks, deltas...), nil
}

// hilbertParametricBlocks splits a monic denominator with parameters. It factors D over
// Q(parameters); a parameter-free factor is split by hilbertConstantBlocks, and a factor of
// degree 1 or 2 whose roots lie in Q(i)(parameters) gives one block (t - rho)^m per root.
func hilbertParametricBlocks(d hpoly, params []string, t string) ([]hilbertBlock, []hilbertDisplayFactor, error) {
	for _, c := range d {
		if !c.im.IsZero() {
			return nil, nil, errors.New("a denominator with both complex coefficients and parameters is not supported")
		}
	}
	factors, err := hilbertFactorOverQParams(d, params, t)
	if err != nil {
		return nil, nil, err
	}
	var blocks []hilbertBlock
	upper, lower := hpOne(), hpOne()
	for _, fac := range factors {
		q, err := hpMonic(fac.poly)
		if err != nil {
			return nil, nil, err
		}
		if hpIsConst(q) {
			sub, err := hilbertConstantBlocks(hpPow(q, fac.mult), t)
			if err != nil {
				return nil, nil, err
			}
			for _, b := range sub {
				switch b.kind {
				case hbUpper:
					upper = hpMul(upper, b.den)
				case hbLower:
					lower = hpMul(lower, b.den)
				default:
					blocks = append(blocks, b)
				}
			}
			continue
		}
		roots, err := hilbertParametricRoots(q, t)
		if err != nil {
			return nil, nil, err
		}
		for _, rho := range roots {
			blocks = append(blocks, hilbertBlock{kind: hbRoot, den: hpPow(hpLinear(rho), fac.mult), m: fac.mult, root: rho})
		}
	}
	if upper.deg() > 0 {
		blocks = append(blocks, hilbertBlock{kind: hbUpper, den: upper})
	}
	if lower.deg() > 0 {
		blocks = append(blocks, hilbertBlock{kind: hbLower, den: lower})
	}
	display := make([]hilbertDisplayFactor, 0, len(factors))
	for _, fac := range factors {
		df, err := newHilbertDisplayFactor(fac.poly)
		if err != nil {
			return nil, nil, err
		}
		display = append(display, df)
	}
	return blocks, display, nil
}

// hilbertParametricRoots returns the roots of a monic factor of degree 1 or 2 over
// Q(parameters) when they lie in Q(i)(parameters), and declines otherwise.
func hilbertParametricRoots(q hpoly, t string) ([]hq, error) {
	switch q.deg() {
	case 1:
		return []hq{q[0].neg()}, nil
	case 2:
		b, c := q[1].re, q[0].re
		disc := b.Mul(b).Sub(c.Mul(NewRationalConst(big.NewRat(4, 1))))
		half := NewRationalConst(big.NewRat(1, 2))
		mid := b.Neg().Mul(half)
		if s, ok := hilbertRFSquareRoot(disc.Neg()); ok {
			// Roots -b/2 +- i*s/2.
			off := s.Mul(half)
			return []hq{{mid, off}, {mid, off.Neg()}}, nil
		}
		if s, ok := hilbertRFSquareRoot(disc); ok {
			off := s.Mul(half)
			return []hq{hqReal(mid.Add(off)), hqReal(mid.Sub(off))}, nil
		}
	}
	return nil, fmt.Errorf("the roots of %s are not rational functions of the parameters and i: "+
		"their half-planes cannot be stated exactly", hilbertPolyString(q, t))
}

// verify checks the answer against the analytic-signal characterization.
func (r *hilbertResult) verify(f hfrac, blocks []hilbertBlock) error {
	for _, g := range r.groups {
		if len(g.sum.num) != 0 && g.sum.num.deg() >= g.sum.den.deg() {
			return errors.New("internal error: the transform does not vanish at infinity")
		}
	}
	// The one-sided blocks are recounted as a whole, independently of the per-factor counts.
	plainOnly := true
	for _, b := range blocks {
		switch b.kind {
		case hbUpper, hbLower:
			realRoots, up, err := hilbertHalfPlaneCounts(b.den)
			if err != nil {
				return err
			}
			want := 0
			if b.kind == hbUpper {
				want = b.den.deg()
			}
			if realRoots != 0 || up != want {
				return errors.New("internal error: a one-sided block failed its half-plane recount")
			}
		default:
			plainOnly = false
		}
	}
	if !plainOnly || len(r.groups) > 1 {
		// The quadratic blocks are checked inside hilbertDeltaBlock, and a parametric block's
		// sign is sgn(Im rho) by construction.
		return nil
	}
	// The whole answer lies in Q(i)(x): check (9.4.7) directly. f - i g must have every pole in
	// the open lower half-plane, and f + i g every pole in the open upper half-plane.
	g := hfrac{nil, hpOne()}
	for _, grp := range r.groups {
		g = grp.sum
	}
	for _, sign := range []int{-1, 1} {
		ig := hfrac{hpScale(g.num, hqI().mul(hqInt(int64(sign)))), g.den}
		side, err := hfReduce(hfAdd(f, ig))
		if err != nil {
			return err
		}
		if side.den.deg() < 1 {
			continue
		}
		realRoots, up, err := hilbertHalfPlaneCounts(side.den)
		if err != nil {
			return err
		}
		want := 0
		if sign > 0 {
			want = side.den.deg()
		}
		if realRoots != 0 || up != want {
			return errors.New("internal error: the transform fails the analytic-signal check (9.4.7)")
		}
	}
	return nil
}

// hilbertSign is sgn(Im rho) = eps * sgn(key); an empty key means the sign is the constant eps.
type hilbertSign struct {
	key string
	eps int
}

// hilbertImSign returns sgn(Im rho) for a root depending on the parameters. With rho = A + i B
// (A, B in Q(parameters), the formal coordinates), Im rho = Im A + Re B. When A and B are affine
// in the parameters this is a linear form in re() and im() of them, normalized to integer
// coefficients with a positive first coefficient; otherwise it is im(rho) itself.
func hilbertImSign(rho hq, params []string) (hilbertSign, error) {
	a, aOK := hilbertAffine(rho.re, params)
	b, bOK := hilbertAffine(rho.im, params)
	if !aOK || !bOK {
		text := hilbertCoeffString(rho)
		negText := hilbertCoeffString(rho.neg())
		// Prefer the form without a leading minus, im(a^2) to im(-a^2).
		if strings.HasPrefix(negText, "-") == strings.HasPrefix(text, "-") && negText < text ||
			!strings.HasPrefix(negText, "-") && strings.HasPrefix(text, "-") {
			return hilbertSign{key: "im(" + negText + ")", eps: -1}, nil
		}
		return hilbertSign{key: "im(" + text + ")", eps: 1}, nil
	}
	// Coefficients of re(p) and im(p) for each parameter p, then the constant.
	var coeffs []*big.Rat
	var atoms []string
	for k, p := range params {
		coeffs = append(coeffs, b[k+1], a[k+1])
		atoms = append(atoms, "re("+p+")", "im("+p+")")
	}
	constant := b[0]
	scale := new(big.Rat)
	for _, c := range coeffs {
		if c.Sign() != 0 {
			scale.Abs(c)
			break
		}
	}
	if scale.Sign() == 0 {
		if constant.Sign() == 0 {
			return hilbertSign{}, errors.New("the function has a pole on the real line for every value of the parameters")
		}
		return hilbertSign{eps: constant.Sign()}, nil
	}
	ints, ok := hilbertPrimitiveIntegers(append(append([]*big.Rat{}, coeffs...), constant))
	if !ok {
		return hilbertSign{}, errors.New("internal error: cannot normalize a sign condition")
	}
	eps := 1
	for _, c := range ints[:len(coeffs)] {
		if c.Sign() != 0 {
			eps = c.Sign()
			break
		}
	}
	var sb strings.Builder
	for k, c := range ints {
		if eps < 0 {
			c = new(big.Int).Neg(c)
		}
		atom := ""
		if k < len(atoms) {
			atom = atoms[k]
		}
		hilbertWriteSignedTerm(&sb, c, atom)
	}
	return hilbertSign{key: sb.String(), eps: eps}, nil
}

// hilbertAffine returns [c0, c1, ..., cn] with r = c0 + sum c_k p_k when r is affine in the
// parameters (a polynomial of total degree at most 1).
func hilbertAffine(r *RationalFunc, params []string) ([]*big.Rat, bool) {
	out := make([]*big.Rat, len(params)+1)
	for k := range out {
		out[k] = new(big.Rat)
	}
	if r.IsZero() {
		return out, true
	}
	if !r.Den.IsOne() && !(r.Den.Var == "" && r.Den.Const != nil) {
		return nil, false
	}
	denom := big.NewRat(1, 1)
	if r.Den.Const != nil {
		denom = r.Den.Const
	}
	for _, mono := range hilbertMonomials(r.Num) {
		total, which := 0, -1
		for v, e := range mono.exps {
			total += e
			for k, p := range params {
				if p == v {
					which = k
				}
			}
		}
		c := new(big.Rat).Quo(mono.coeff, denom)
		switch {
		case total == 0:
			out[0].Add(out[0], c)
		case total == 1 && which >= 0:
			out[which+1].Add(out[which+1], c)
		default:
			return nil, false
		}
	}
	return out, true
}

// hilbertPrimitiveIntegers scales rationals by a positive factor to coprime integers.
func hilbertPrimitiveIntegers(rs []*big.Rat) ([]*big.Int, bool) {
	l := big.NewInt(1)
	for _, r := range rs {
		d := r.Denom()
		g := new(big.Int).GCD(nil, nil, l, d)
		l.Mul(l, new(big.Int).Quo(d, g))
	}
	out := make([]*big.Int, len(rs))
	g := new(big.Int)
	for k, r := range rs {
		v := new(big.Rat).Mul(r, new(big.Rat).SetInt(l))
		if !v.IsInt() {
			return nil, false
		}
		out[k] = new(big.Int).Set(v.Num())
		g.GCD(nil, nil, g, new(big.Int).Abs(out[k]))
	}
	if g.Sign() == 0 {
		return out, true
	}
	for _, v := range out {
		v.Quo(v, g)
	}
	return out, true
}

// hilbertWriteSignedTerm appends c*atom (or the constant c when atom is empty) to a sum.
func hilbertWriteSignedTerm(sb *strings.Builder, c *big.Int, atom string) {
	if c.Sign() == 0 {
		return
	}
	abs := new(big.Int).Abs(c)
	switch {
	case sb.Len() == 0 && c.Sign() < 0:
		sb.WriteString("-")
	case sb.Len() > 0 && c.Sign() < 0:
		sb.WriteString(" - ")
	case sb.Len() > 0:
		sb.WriteString(" + ")
	}
	switch {
	case atom == "":
		sb.WriteString(abs.String())
	case abs.Cmp(big.NewInt(1)) == 0:
		sb.WriteString(atom)
	default:
		sb.WriteString(abs.String() + "*" + atom)
	}
}
