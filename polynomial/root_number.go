package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"
	"sync"

	"ferratica/ast"
	"ferratica/internal/ball"
	"ferratica/internal/f64eval"
)

// Algebraic numbers RootOf(P, k): the root with the index k of a polynomial P with rational coefficients.
//
// ORDER. The indices 0, ..., n-1 run over the n = deg P roots, counted with multiplicity: the real roots first in increasing
// order, then the others by real part and, for equal real parts, by imaginary part. A root of multiplicity m has m indices in a row.
//
// The order is proved, never read off floating-point numbers. P is factored over Q into certified irreducible factors, whose roots
// are simple and which share none. internal/ball encloses all roots in balls, a real root with the imaginary part 0 exactly, and
// the precision is raised until the balls are disjoint and every comparison is decided. Only equal real parts are never decided that
// way. Those of a conjugate pair are equal by construction. For two other roots a and b, 2*Re a = a + conj(a) and 2*Re b are roots of
//
//	S(t) = product over i < j of (t - (r_i + r_j)),
//
// with r_i the distinct roots of P, because conj(a) and conj(b) are roots of P too. Once the real roots of the squarefree part of S
// are isolated, the two are equal exactly when both enclosures meet the same single root of it.
//
// CANONICAL FORM. A root is stored as a root of its own irreducible factor, primitive with a positive leading coefficient, with
// the index in the order of that factor. Roots of degree 1 and 2 are written without RootOf. The tree of ast.NewRootNumber does not
// hold the symbol of P, so that a derivative, a substitution or a list of the symbols of an expression cannot see it.

// rootNumber is an irrational or rational algebraic number.
type rootNumber struct {
	poly  []*big.Rat   // irreducible and primitive, from the constant coefficient up, the leading one positive
	index int          // in the order of the roots of poly
	near  ball.Complex // holds this root and no other one of poly
	conj  int          // the index of the complex conjugate
}

const (
	// rootOrderMaxDegree bounds the polynomials whose roots are put in order (a documented limit, CLAUDE.md §7: the method has
	// none, but enclosing the roots of a polynomial of the degree n takes about n^2 operations per step).
	rootOrderMaxDegree = 64
	// rootEqualPartsMaxDegree bounds the number of distinct roots for which S is formed, whose degree is n*(n-1)/2.
	rootEqualPartsMaxDegree = 20
	rootWork                = 1 << 31
)

// rootPrecisions are the precisions in bits at which roots are enclosed, in turn.
var rootPrecisions = []uint{128, 256, 512, 1024, 2048, 4096, 8192, 16384}

type orderedRoots struct {
	roots []rootNumber
	err   error
}

var rootOrderCache = struct {
	sync.Mutex
	known map[string]orderedRoots
}{known: map[string]orderedRoots{}}

const rootOrderCacheSize = 512

func ballsMeet(c ball.Ctx, a, b ball.Complex) bool { return c.Sub(a, b).HasZero() }

func realsMeet(c ball.Ctx, a, b ball.Real) bool {
	return c.Sub(ball.FromReal(a), ball.FromReal(b)).HasZero()
}

func ratBalls(c ball.Ctx, p []*big.Rat) []ball.Complex {
	out := make([]ball.Complex, len(p))
	for i, q := range p {
		out[i] = ball.FromReal(c.Rat(q))
	}
	return out
}

// rootsInOrder are the roots of p in the order above, one entry per index.
func rootsInOrder(p []*big.Rat) ([]rootNumber, error) {
	p = dsRPPrimitive(p)
	if len(p) < 2 {
		return nil, fmt.Errorf("a constant has no roots to number")
	}
	if len(p)-1 > rootOrderMaxDegree {
		return nil, fmt.Errorf("the roots of a polynomial of degree %d are not put in order, only up to degree %d", len(p)-1, rootOrderMaxDegree)
	}
	key := dsRPKey(p)
	rootOrderCache.Lock()
	known, ok := rootOrderCache.known[key]
	rootOrderCache.Unlock()
	if ok {
		return known.roots, known.err
	}
	roots, err := computeRootsInOrder(p)
	rootOrderCache.Lock()
	if len(rootOrderCache.known) >= rootOrderCacheSize {
		clear(rootOrderCache.known)
	}
	rootOrderCache.known[key] = orderedRoots{roots, err}
	rootOrderCache.Unlock()
	return roots, err
}

func computeRootsInOrder(p []*big.Rat) ([]rootNumber, error) {
	factors, err := cvFactorQ(p)
	if err != nil {
		return nil, err
	}
	distinct := dsRPInt(1)
	for i := range factors {
		factors[i] = dsRPPrimitive(factors[i])
		distinct = dsRPMul(distinct, factors[i])
	}
	var last *ball.Stop
	for _, prec := range rootPrecisions {
		var ordered []placedRoot
		last = ball.Catch(func() { ordered = placeRoots(ball.NewCtx(prec, rootWork), factors, distinct) })
		if last == nil {
			return numberRoots(p, factors, ordered), nil
		}
		if last.Kind != ball.Precision {
			break
		}
	}
	return nil, fmt.Errorf("the roots were not put in order: %s", last.Reason)
}

type placedRoot struct {
	factor, conjugate int // conjugate is the position in the list before sorting, that of the root itself for a real one
	position          int
	at                ball.Complex
}

// placeRoots encloses the roots of the factors and sorts them. It ends with ball.Precision where a comparison is open.
func placeRoots(c ball.Ctx, factors [][]*big.Rat, distinct []*big.Rat) []placedRoot {
	var all []placedRoot
	for f, factor := range factors {
		balls := c.Roots(ratBalls(c, factor))
		for i := 0; i < len(balls); i++ {
			at := len(all)
			if balls[i].IsReal() {
				all = append(all, placedRoot{f, at, at, balls[i]})
				continue
			}
			// ball.Roots puts the conjugate next
			all = append(all, placedRoot{f, at + 1, at, balls[i]}, placedRoot{f, at, at + 1, balls[i+1]})
			i++
		}
	}
	for i := range all {
		for j := range i {
			if ballsMeet(c, all[i].at, all[j].at) {
				ball.Fail(ball.Precision, "two roots are not separated")
			}
		}
	}
	var sums []ball.Real // the real roots of S, once they are needed
	equalParts := func(a, b placedRoot) bool {
		if sums == nil {
			sums = realPartSums(c, distinct)
		}
		common := -1
		for _, r := range []placedRoot{a, b} {
			twice := c.Add(ball.FromReal(r.at.Re), ball.FromReal(r.at.Re)).Re
			met := -1
			for i, s := range sums {
				if !realsMeet(c, twice, s) {
					continue
				}
				if met >= 0 {
					ball.Fail(ball.Precision, "the real parts of two roots are not separated")
				}
				met = i
			}
			if met < 0 {
				ball.Fail(ball.Unsupported, "the real part of a root is not among the sums of two roots")
			}
			if common >= 0 && common != met {
				return false
			}
			common = met
		}
		return true
	}
	less := func(x, y ball.Real) int {
		sign, known := c.Sub(ball.FromReal(x), ball.FromReal(y)).Re.Sign()
		if !known {
			ball.Fail(ball.Precision, "the order of two roots is not decided")
		}
		return sign
	}
	slices.SortFunc(all, func(a, b placedRoot) int {
		switch {
		case a.position == b.position:
			return 0
		case a.at.IsReal() && b.at.IsReal():
			return less(a.at.Re, b.at.Re)
		case a.at.IsReal():
			return -1
		case b.at.IsReal():
			return 1
		case a.conjugate == b.position:
			return less(a.at.Im, b.at.Im)
		case !realsMeet(c, a.at.Re, b.at.Re):
			return less(a.at.Re, b.at.Re)
		case equalParts(a, b):
			return less(a.at.Im, b.at.Im)
		}
		ball.Fail(ball.Precision, "the real parts of two roots are not separated")
		return 0
	})
	return all
}

// realPartSums are the real roots of the squarefree part of S, the polynomial of the sums of two roots of p.
func realPartSums(c ball.Ctx, p []*big.Rat) []ball.Real {
	n := len(p) - 1
	if n > rootEqualPartsMaxDegree {
		ball.Fail(ball.Unsupported, "two roots of a polynomial of high degree may have the same real part")
	}
	s := pairSumPolynomial(p)
	s, _ = dsRPDivMod(s, dsRPGCD(s, dsRPDeriv(s)))
	var out []ball.Real
	if len(s) == 2 {
		return []ball.Real{c.Rat(new(big.Rat).Neg(new(big.Rat).Quo(s[0], s[1])))}
	}
	for _, r := range c.Roots(ratBalls(c, s)) {
		if r.IsReal() {
			out = append(out, r.Re)
		}
	}
	return out
}

// pairSumPolynomial is the monic polynomial with the roots r_i + r_j, i < j, for the roots r_i of p. With p_k the power sums of the
// roots, the power sums of the r_i + r_j are (sum over l of C(k,l)*p_l*p_(k-l) - 2^k*p_k)/2.
func pairSumPolynomial(p []*big.Rat) []*big.Rat {
	n := len(p) - 1
	m := n * (n - 1) / 2
	sums := cvPowerSums(cvPolyMonic(p), m)
	pair := make([]*big.Rat, m+1)
	term, weight := new(big.Rat), new(big.Rat)
	for k := range pair {
		total := new(big.Rat)
		binomial := big.NewInt(1)
		for l := 0; l <= k; l++ {
			term.Mul(sums[l], sums[k-l])
			total.Add(total, term.Mul(term, weight.SetInt(binomial)))
			binomial = new(big.Int).Div(new(big.Int).Mul(binomial, big.NewInt(int64(k-l))), big.NewInt(int64(l+1)))
		}
		twice := weight.SetInt(new(big.Int).Lsh(big.NewInt(1), uint(k)))
		total.Sub(total, term.Mul(twice, sums[k]))
		pair[k] = total.Quo(total, big.NewRat(2, 1))
	}
	return cvPolyFromPowerSums(pair, m)
}

// numberRoots writes the sorted roots with their multiplicity in p and their index within the own factor.
func numberRoots(p []*big.Rat, factors [][]*big.Rat, ordered []placedRoot) []rootNumber {
	multiplicity := make([]int, len(factors))
	for f, factor := range factors {
		rest := p
		for {
			quotient, remainder := dsRPDivMod(rest, factor)
			if len(remainder) > 0 {
				break
			}
			multiplicity[f]++
			rest = quotient
		}
	}
	within := make(map[int]int, len(ordered)) // position -> index in the factor
	count := make([]int, len(factors))
	for _, r := range ordered {
		within[r.position] = count[r.factor]
		count[r.factor]++
	}
	var out []rootNumber
	for _, r := range ordered {
		number := rootNumber{poly: factors[r.factor], index: within[r.position], near: r.at, conj: within[r.conjugate]}
		for range multiplicity[r.factor] {
			out = append(out, number)
		}
	}
	return out
}

// readRootNumber is the canonical form of an algebraic number of a tree.
func readRootNumber(e ast.Expr) (rootNumber, error) {
	_, coefficients, index, ok := ast.RootNumberParts(e)
	if !ok {
		return rootNumber{}, fmt.Errorf("not an algebraic number RootOf(P, k)")
	}
	roots, err := rootsInOrder(coefficients)
	if err != nil {
		return rootNumber{}, err
	}
	if index >= len(roots) {
		return rootNumber{}, fmt.Errorf("RootOf(P, %d): the polynomial has the roots 0 to %d", index, len(roots)-1)
	}
	return roots[index], nil
}

func (r rootNumber) degree() int  { return len(r.poly) - 1 }
func (r rootNumber) isReal() bool { return r.near.IsReal() }

// rational is the value of a root of degree 1.
func (r rootNumber) rational() (*big.Rat, bool) {
	if r.degree() != 1 {
		return nil, false
	}
	return new(big.Rat).Neg(new(big.Rat).Quo(r.poly[0], r.poly[1])), true
}

// at encloses the root at the precision of c.
func (r rootNumber) at(c ball.Ctx) ball.Complex {
	if q, ok := r.rational(); ok {
		return ball.FromReal(c.Rat(q))
	}
	return rootBallNear(c, r.poly, r.near)
}

// rootBallNear is the only root of p in the ball near. p has simple roots.
func rootBallNear(c ball.Ctx, p []*big.Rat, near ball.Complex) ball.Complex {
	found := -1
	roots := c.Roots(ratBalls(c, p))
	for i, r := range roots {
		if !ballsMeet(c, r, near) {
			continue
		}
		if found >= 0 {
			ball.Fail(ball.Precision, "two roots are not separated")
		}
		found = i
	}
	if found < 0 {
		ball.Fail(ball.Unsupported, "no root lies in the given ball")
	}
	return roots[found]
}

// expr writes the root: a number for degree 1, a square root for degree 2, otherwise RootOf(poly, index) in the symbol name.
func (r rootNumber) expr(name string) ast.Expr {
	if q, ok := r.rational(); ok {
		return ast.NewNumberLiteral(q)
	}
	if r.degree() == 2 {
		// (-b -+ sqrt(b^2 - 4*a*c))/(2*a), a > 0. The index 0 is the smaller root, or the one below the real axis.
		a, b, c := r.poly[2], r.poly[1], r.poly[0]
		twice := new(big.Rat).Mul(a, big.NewRat(2, 1))
		centre := new(big.Rat).Neg(new(big.Rat).Quo(b, twice))
		size := new(big.Rat).Sub(new(big.Rat).Mul(centre, centre), new(big.Rat).Quo(c, a))
		text, _ := dsSqrtRat(new(big.Rat).Abs(size))
		if size.Sign() < 0 {
			if text == "1" {
				text = "i"
			} else {
				text = "i*" + text
			}
		}
		sign := "-"
		if r.index == 1 {
			sign = "+"
		}
		switch {
		case centre.Sign() != 0:
			text = formatRat(centre) + " " + sign + " " + text
		case r.index == 0:
			text = "-" + text
		}
		if e, err := parseStandaloneExpr(text); err == nil {
			return e
		}
	}
	return ast.NewRootNumber(name, r.poly, r.index)
}

// key identifies the number.
func (r rootNumber) key() string { return fmt.Sprintf("%s;%d", dsRPKey(r.poly), r.index) }

// rootNumberValue is an approximation of an algebraic number of a tree with a relative error of about 2^-prec.
func rootNumberValue(e ast.Expr, prec uint) (re, im *big.Float, err error) {
	r, err := readRootNumber(e)
	if err != nil {
		return nil, nil, err
	}
	stopped := ball.Catch(func() {
		v := r.at(ball.NewCtx(prec+32, rootWork))
		re, im = v.Re.Mid(), v.Im.Mid()
	})
	if stopped != nil {
		return nil, nil, stopped
	}
	return re, im, nil
}

// holdsRootNumber reports an algebraic number RootOf(P, k) anywhere in e.
func holdsRootNumber(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return holdsRootNumber(n.Expr)
	case *ast.BinaryExpr:
		return holdsRootNumber(n.Left) || holdsRootNumber(n.Right)
	case *ast.CallExpr:
		return ast.IsRootNumber(n) || slices.ContainsFunc(n.Args, holdsRootNumber)
	}
	return false
}

// rootNumberFloat is the value of an algebraic number of a tree in float64.
func rootNumberFloat(e ast.Expr) (re, im float64, err error) {
	x, y, err := rootNumberValue(e, 64)
	if err != nil {
		return 0, 0, err
	}
	re, _ = x.Float64()
	im, _ = y.Float64()
	return re, im, nil
}

func init() { f64eval.RootNumber = rootNumberFloat }

// rootNumberText is RootOf(P, index) for the irreducible polynomial p, in the unknown x.
func rootNumberText(p []*big.Rat, index int) string {
	return fmt.Sprintf("RootOf(%s, %d)", strings.ReplaceAll(dsolvePolyText(dsRPPrimitive(p), "x"), " ", ""), index)
}

// readableRootNumbers reports whether every RootOf in e is an algebraic number whose degree is not too large to put its roots in order.
func readableRootNumbers(e ast.Expr) bool {
	ok := true
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		if c, isCall := e.(*ast.CallExpr); isCall && c.Callee != nil {
			if _, coefficients, _, isRoot := ast.RootNumberParts(c); isRoot {
				ok = ok && len(coefficients)-1 <= rootOrderMaxDegree
				return e
			}
			ok = ok && c.Callee.Name != "RootOf"
		}
		return mapChildrenAST(e, walk)
	}
	walk(e)
	return ok
}
