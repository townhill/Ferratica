package polynomial

import (
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Equations with several square roots of the unknown, sqrt(x+1) + sqrt(x+6) = 5, also one inside another.
//
// The equation is a polynomial P in x and in s_1, ..., s_k with s_i^2 = r_i. The roots are eliminated one after another, a
// root that is inside another after that one: P = A + B*s vanishes only where A^2 - B^2*r does, the resultant of P and
// s^2 - r. A common factor of A and B is an equation of its own. At the end there are polynomials in x, whose roots are
// candidates: A - B*s may be 0 there and not P.
//
// With numbers alone a candidate is tried in the equation as given, with principal square roots. A radicand that is a
// negative number is there computed with an imaginary part that is rounding; rootsOnTheCut keeps it from choosing the wrong side
// of the branch cut.
//
// With symbols each radicand at the candidate is written as rho^2*m with m squarefree, and sqrt(rho^2*m) = abs(rho)*sqrt(m)
// for real symbols. The equation is then an identity for some signs of the rho_i: for all of them the candidate is a solution, for some
// it is one under the conditions rho_i >= 0 or -rho_i >= 0, which are stated, and for none it is not.

const (
	maxSquareRoots = 3
	// The size of the polynomials after an elimination (CLAUDE.md section 7): beyond it the equation is declined.
	maxEliminatedDegree = 48
	maxEliminatedTerms  = 4000
)

// squareRootEquation is an equation num = 0 with the radicands of its square roots.
type squareRootEquation struct {
	g         *spGens
	x         int
	num       *spPoly
	roots     []int // the generators of the square roots; one inside another comes after it
	radicands map[int]*spFraction
}

// halfPower reads b^(p/2) with p odd.
func halfPower(e ast.Expr) (base ast.Expr, p int64, ok bool) {
	n, isPower := e.(*ast.BinaryExpr)
	if !isPower || n.Op != ast.BinaryPow {
		return nil, 0, false
	}
	q, rational := rationalConstant(n.Right)
	if !rational || q.Denom().Cmp(big.NewInt(2)) != 0 || !q.Num().IsInt64() || absInt64(q.Num().Int64()) > maxEliminatedDegree {
		return nil, 0, false
	}
	return n.Left, q.Num().Int64(), true
}

// readSquareRoots reads f, where the kernels of x are kernels. handled is false when some kernel is not a square root, and for one
// square root beside x, which reduce eliminates.
func readSquareRoots(f ast.Expr, x string, ks []int, kernels map[int]ast.Expr) (eq *squareRootEquation, handled bool, err error) {
	for _, gi := range ks {
		if _, _, ok := halfPower(kernels[gi]); !ok {
			return nil, false, nil
		}
	}
	// b^(p/2) is (b^(1/2))^p on the principal branch, both being exp(p/2*log(b)).
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	f = mapExprAST(f, func(n ast.Expr) ast.Expr {
		if base, p, ok := halfPower(n); ok && p != 1 && containsVariable(base, x) {
			return ast.NewPower(ast.NewPower(base, half), ast.NewNumberLiteral(big.NewRat(p, 1)))
		}
		return n
	})
	eq = &squareRootEquation{g: newSpGens(), x: -1, radicands: map[int]*spFraction{}}
	own := map[int]ast.Expr{}
	leaf := solveLeaf(eq.g, x, own, &eq.x)
	read := func(e ast.Expr) (*spFraction, error) {
		frac, err := spFractionFromAST(e, leaf)
		if err != nil {
			return nil, err
		}
		for _, p := range []**spPoly{&frac.num, &frac.den} {
			if gi, ok := eq.g.index["i"]; ok {
				*p = (*p).reduceImaginaryUnit(gi)
			}
			*p = reduceNumberRoots(*p, eq.g)
		}
		if frac.den.isZero() {
			return nil, fmt.Errorf("division by zero")
		}
		frac.num, frac.den = spCancelCommonFactor(frac.num, frac.den, eq.g)
		return frac, nil
	}
	frac, err := read(f)
	if err != nil {
		return nil, true, err
	}
	eq.num = frac.num
	inside := false
	for before := -1; before != len(eq.radicands); { // until the radicands have no new roots in them
		before = len(eq.radicands)
		for gi, kernel := range own {
			if eq.radicands[gi] != nil {
				continue
			}
			base, p, ok := halfPower(kernel)
			if !ok || p != 1 {
				return nil, false, nil
			}
			inside = inside || before > 0
			if eq.radicands[gi], err = read(base); err != nil {
				return nil, true, err
			}
		}
	}
	if len(ks) == 1 && !inside && len(eq.radicands) == 1 {
		if _, p, _ := halfPower(kernels[ks[0]]); p == 1 || p == -1 {
			return nil, false, nil
		}
	}
	if err := eq.mergeEqualRoots(); err != nil {
		return nil, true, err
	}
	if len(eq.radicands) > maxSquareRoots {
		return nil, true, fmt.Errorf("the unknown is in %d different square roots, and at most %d are eliminated", len(eq.radicands), maxSquareRoots)
	}
	eq.order()
	return eq, true, nil
}

// mergeEqualRoots gives square roots with equal radicands one generator.
func (eq *squareRootEquation) mergeEqualRoots() error {
	for {
		merged := false
		list := eq.sortedRoots()
		for i, a := range list {
			for _, b := range list[i+1:] {
				left, err1 := eq.radicands[a].num.mul(eq.radicands[b].den)
				right, err2 := eq.radicands[b].num.mul(eq.radicands[a].den)
				if err1 != nil || err2 != nil {
					return fmt.Errorf("the radicands are too large")
				}
				if difference := left.add(right, -1); merged || !difference.isZero() {
					continue
				}
				delete(eq.radicands, b)
				polys := []**spPoly{&eq.num}
				for _, r := range eq.radicands {
					polys = append(polys, &r.num, &r.den)
				}
				for _, p := range polys {
					var err error
					if *p, err = spReplaceGenerator(*p, b, a); err != nil {
						return err
					}
				}
				merged = true
			}
			if merged {
				break
			}
		}
		if !merged {
			return nil
		}
	}
}

func (eq *squareRootEquation) sortedRoots() []int {
	var out []int
	for gi := range eq.radicands {
		out = append(out, gi)
	}
	slices.Sort(out)
	return out
}

// spReplaceGenerator writes the generator from as to.
func spReplaceGenerator(p *spPoly, from, to int) (*spPoly, error) {
	coefficients, _ := spCoefficientsIn(p, from)
	out := spZero()
	for d, c := range coefficients {
		power, err := spGen(to).pow(d)
		if err != nil {
			return nil, err
		}
		if power, err = power.mul(c); err != nil {
			return nil, err
		}
		out = out.add(power, 1)
	}
	return out, nil
}

// order puts each root before those in its radicand.
func (eq *squareRootEquation) order() {
	left := eq.sortedRoots()
	for len(left) > 0 {
		at := slices.IndexFunc(left, func(gi int) bool {
			return !slices.ContainsFunc(left, func(other int) bool {
				r := eq.radicands[other]
				return other != gi && (spHasGenerator(r.num, gi) || spHasGenerator(r.den, gi))
			})
		})
		eq.roots = append(eq.roots, left[at])
		left = slices.Delete(left, at, at+1)
	}
}

// eliminate returns polynomials in x that vanish, one of them at least, at every solution.
func (eq *squareRootEquation) eliminate() ([]*spPoly, error) {
	equations := []*spPoly{eq.num}
	for _, root := range eq.roots {
		r := eq.radicands[root]
		var next []*spPoly
		for _, p := range equations {
			coefficients, degree := spCoefficientsIn(p, root)
			if degree == 0 {
				next = append(next, p)
				continue
			}
			parts := [2]*spPoly{spZero(), spZero()} // P*den^(degree/2) = parts[0] + parts[1]*s
			for d, c := range coefficients {
				numerator, err1 := r.num.pow(d / 2)
				denominator, err2 := r.den.pow(degree/2 - d/2)
				if err1 != nil || err2 != nil {
					return nil, errEliminationSize
				}
				term, err := spMultiplied(c, numerator, denominator)
				if err != nil {
					return nil, errEliminationSize
				}
				parts[d%2] = parts[d%2].add(term, 1)
			}
			if parts[1].isZero() {
				next = append(next, parts[0])
				continue
			}
			if parts[0].isZero() {
				next = append(next, parts[1], r.num)
				continue
			}
			a, b := spCancelCommonFactor(parts[0], parts[1], eq.g)
			if common, err := PolyMVExactDiv(spPlaceholderPolyMV(parts[0]), spPlaceholderPolyMV(a)); err != nil {
				a, b = parts[0], parts[1]
			} else if c, ok := spFromPlaceholders(common, eq.g); ok && !common.IsConstant() {
				next = append(next, c)
			} else if !ok {
				a, b = parts[0], parts[1]
			}
			a2, err1 := spMultiplied(a, a, r.den)
			b2, err2 := spMultiplied(b, b, r.num)
			if err1 != nil || err2 != nil {
				return nil, errEliminationSize
			}
			next = append(next, a2.add(b2, -1))
		}
		equations = nil
		for _, p := range next {
			if gi, ok := eq.g.index["i"]; ok {
				p = p.reduceImaginaryUnit(gi)
			}
			p = reduceNumberRoots(p, eq.g)
			p.normalize()
			if p.isZero() {
				return nil, errSolveReducesToZero
			}
			if _, degree := spCoefficientsIn(p, eq.x); degree > maxEliminatedDegree || len(p.terms) > maxEliminatedTerms {
				return nil, errEliminationSize
			}
			equations = append(equations, p)
		}
	}
	return equations, nil
}

var errEliminationSize = fmt.Errorf("%w: eliminating the square roots gives a polynomial above degree %d or %d terms", ErrSolveDeclined, maxEliminatedDegree, maxEliminatedTerms)

// solveSquareRoots solves f = 0 for x when the kernels ks of x are square roots; see the head of the file.
func (s *eqSolver) solveSquareRoots(f ast.Expr, x string, ks []int, kernels map[int]ast.Expr, depth int) (solutions []string, handled bool, err error) {
	eq, handled, err := readSquareRoots(f, x, ks, kernels)
	if err != nil {
		return nil, true, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	if !handled {
		return nil, false, nil
	}
	if eq.num.isZero() {
		return nil, true, errSolveReducesToZero
	}
	equations, err := eq.eliminate()
	if err != nil {
		return nil, true, err
	}
	var candidates []string
	for _, p := range equations {
		roots, err := s.rootsOfEliminated(p, eq, f, x)
		if err != nil {
			return nil, true, err
		}
		for _, r := range roots {
			if !slices.Contains(candidates, r) {
				candidates = append(candidates, r)
			}
		}
	}
	if !s.symbolic || depth > 0 {
		s.needsVerify, s.squareRoots = true, true
		return candidates, true, nil
	}
	for _, c := range candidates {
		conditions, holds, err := s.holdsWithSymbols(eq, c)
		if err != nil {
			return nil, true, err
		}
		if !holds {
			continue
		}
		if len(conditions) > 0 {
			s.known[c], s.conditional = conditions, true
		}
		solutions = append(solutions, c)
	}
	return solutions, true, nil
}

// rootsOfEliminated returns the roots of p that may be solutions of f = 0. A factor over Q whose roots have no expression in radicals
// is left out when none of them is a solution.
func (s *eqSolver) rootsOfEliminated(p *spPoly, eq *squareRootEquation, f ast.Expr, x string) ([]string, error) {
	if _, degree := spCoefficientsIn(p, eq.x); degree == 0 {
		return nil, nil
	}
	if !spOnlyGenerator(p, eq.x) {
		factors, err := exFactorize(p, eq.g, exConditionFactorBudget)
		if err != nil {
			return s.polyRoots(p, eq.x, eq.g)
		}
		var out []string
		for _, factor := range factors {
			coefficients, degree := spCoefficientsIn(factor.poly, eq.x)
			switch {
			case degree == 0:
			case degree == 1 && coefficients[0] == nil:
				out = append(out, "0")
			case degree == 1:
				out = append(out, quotientText(coefficients[0].neg(), coefficients[1], eq.g))
			default:
				roots, err := s.polyRoots(factor.poly, eq.x, eq.g)
				if err != nil {
					return nil, err
				}
				out = append(out, roots...)
			}
		}
		return out, nil
	}
	_, factors, err := spFactorize(p, eq.g)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	var out []string
	for _, factor := range factors {
		roots, err := s.polyRoots(factor.poly, eq.x, eq.g)
		if err == nil && !slices.ContainsFunc(roots, func(r string) bool { return strings.Contains(r, "RootOf(") }) {
			out = append(out, roots...)
			continue
		}
		// Numbers RootOf(P, k) are given only when it is not proved that none of them solves the equation.
		none := noRootSolves(factor.poly, eq, f, x)
		if !none && err == nil {
			out = append(out, roots...)
			continue
		}
		if !none {
			text, _ := factor.poly.format(eq.g)
			return nil, fmt.Errorf("%w: a solution has no closed form (a root of %s)", ErrSolveDeclined, text)
		}
	}
	return out, nil
}

// noRootSolves proves that f is not 0 at any root of p, an irreducible polynomial in x over Q. A root that lies on a branch cut
// without being real, or where f may be 0, is not decided.
func noRootSolves(p *spPoly, eq *squareRootEquation, f ast.Expr, x string) bool {
	parts, degree := spCoefficientsIn(p, eq.x)
	coefficients := make([]*big.Rat, degree+1)
	for d := range coefficients {
		coefficients[d] = new(big.Rat)
		if c := parts[d]; c != nil {
			coefficients[d].SetFrac(c.terms[""], c.den)
		}
	}
	return noRootVanishes(coefficients, f, x)
}

// rootsOnTheCut writes sqrt(u) as i*sqrt(-u) in a constant expression where u is a negative number up to rounding in its imaginary
// part. That part is taken as 0 below 1e-60 of u, in arithmetic of 77 digits.
func rootsOnTheCut(text string) string {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	small := new(big.Float).SetPrec(256).SetFloat64(1e-60)
	changed := false
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		base, power := ast.Expr(nil), int64(1)
		if call, ok := n.(*ast.CallExpr); ok && call.Callee.Name == "sqrt" && len(call.Args) == 1 {
			base = call.Args[0]
		} else if b, p, ok := halfPower(n); ok {
			base, power = b, p
		} else {
			return n
		}
		ev, err := NewAnswerEvaluator(ast.Format(base), "")
		if err != nil {
			return n
		}
		v := ev.Eval(nil)
		if v.Err != "" || v.Re.Sign() >= 0 || v.Im.Sign() == 0 {
			return n
		}
		bound := new(big.Float).Mul(small, new(big.Float).Abs(v.Re))
		if new(big.Float).Abs(v.Im).Cmp(bound) > 0 {
			return n
		}
		changed = true
		root := ast.NewMul(ast.NewVariable("i"), ast.NewCall("sqrt", ast.NewSub(ast.NewNumberLiteral(new(big.Rat)), base)))
		if power == 1 {
			return root
		}
		return ast.NewPower(root, ast.NewNumberLiteral(big.NewRat(power, 1)))
	})
	if !changed {
		return text
	}
	return ast.Format(e)
}

// spSubstitute writes generators of p as fractions.
func spSubstitute(p *spPoly, values map[int]*spFraction) (*spFraction, error) {
	out := &spFraction{p, spConst(big.NewRat(1, 1))}
	for gi, value := range values {
		coefficients, degree := spCoefficientsIn(out.num, gi)
		if degree == 0 {
			continue
		}
		sum := spZero()
		for d, c := range coefficients {
			a, err1 := value.num.pow(d)
			b, err2 := value.den.pow(degree - d)
			if err1 != nil || err2 != nil {
				return nil, errEliminationSize
			}
			term, err := spMultiplied(c, a, b)
			if err != nil {
				return nil, errEliminationSize
			}
			sum = sum.add(term, 1)
		}
		power, err := value.den.pow(degree)
		if err != nil {
			return nil, errEliminationSize
		}
		if power, err = power.mul(out.den); err != nil {
			return nil, errEliminationSize
		}
		out = &spFraction{sum, power}
	}
	return out, nil
}

// rootAtCandidate is a square root at a candidate: abs(rho)*sqrt(m).
type rootAtCandidate struct {
	rho  *spFraction
	m    *spPoly
	sign int // the index of the sign of rho, or -1 when rho is positive
}

// holdsWithSymbols decides whether the equation holds at a candidate, and under which conditions on real symbols.
func (s *eqSolver) holdsWithSymbols(eq *squareRootEquation, candidate string) (conditions []string, holds bool, err error) {
	undecided := func(why string) error {
		return fmt.Errorf("%w: whether %s solves the equation is not decided: %s", ErrSolveDeclined, candidate, why)
	}
	at, err := parseStandaloneExpr(candidate)
	if err != nil {
		return nil, false, err
	}
	g := eq.g
	value, err := spFractionFromAST(at, solveSymbolLeaf(g))
	if err != nil {
		return nil, false, undecided(err.Error())
	}
	values := map[int]*spFraction{eq.x: value}
	var roots []*rootAtCandidate
	var rhos []*spFraction // one for each sign
	seen := map[string]int{}
	signs := newSolveSigns()
	signs.g = g
	for _, root := range eq.roots {
		r := eq.radicands[root]
		if slices.ContainsFunc(eq.roots, func(other int) bool { return spHasGenerator(r.num, other) || spHasGenerator(r.den, other) }) {
			return nil, false, undecided("a square root is inside another")
		}
		num, err := spSubstitute(r.num, values)
		if err != nil {
			return nil, false, err
		}
		den, err := spSubstitute(r.den, values)
		if err != nil {
			return nil, false, err
		}
		if den.num.isZero() {
			return nil, false, nil
		}
		top, err1 := num.num.mul(den.den)
		bottom, err2 := num.den.mul(den.num)
		if err1 != nil || err2 != nil {
			return nil, false, errEliminationSize
		}
		top, bottom = spCancelCommonFactor(reduceSquareRoots(top, g), bottom, g)
		here := &rootAtCandidate{sign: -1}
		roots = append(roots, here)
		if top.isZero() {
			here.rho, here.m = &spFraction{spZero(), spConst(big.NewRat(1, 1))}, spConst(big.NewRat(1, 1))
			continue
		}
		if here.rho, here.m, err = radicandSquarePart(top, bottom, g); err != nil {
			return nil, false, undecided(err.Error())
		}
		both, err := here.rho.num.mul(here.rho.den)
		if err != nil {
			return nil, false, errEliminationSize
		}
		switch signs.sign(both, 0) {
		case 1:
			continue
		case -1:
			here.rho.num = here.rho.num.neg()
			continue
		}
		// rho and -rho share a sign.
		scale := spPrimitiveScale(both, g)
		both.scaleBy(new(big.Rat).Inv(scale))
		if scale.Sign() < 0 {
			here.rho.num = here.rho.num.neg()
		}
		key, _ := both.format(g)
		if _, known := seen[key]; !known {
			seen[key] = len(rhos)
			rhos = append(rhos, here.rho)
		}
		here.sign = seen[key]
	}
	// The roots of different squarefree parts are generators, named so that reduceSquareRoots knows them.
	var parts []*spPoly
	one := spConst(big.NewRat(1, 1))
	for _, root := range roots {
		if !spEqual(root.m, one) && !slices.ContainsFunc(parts, func(p *spPoly) bool { return spEqual(p, root.m) }) {
			parts = append(parts, root.m)
		}
	}
	var held []int // the choices of signs, bit j for a negative rho_j
	for choice := range 1 << len(rhos) {
		for j, root := range roots {
			v := &spFraction{root.rho.num, root.rho.den}
			if root.sign >= 0 && choice>>root.sign&1 == 1 {
				v.num = v.num.neg()
			}
			if !spEqual(root.m, one) {
				text, _ := root.m.format(g)
				gi, err := g.intern("sqrt("+text+")", false, true)
				if err != nil {
					return nil, false, err
				}
				if v.num, err = v.num.mul(spGen(gi)); err != nil {
					return nil, false, errEliminationSize
				}
			}
			values[eq.roots[j]] = v
		}
		result, err := spSubstitute(eq.num, values)
		if err != nil {
			return nil, false, err
		}
		if reduceNumberRoots(reduceSquareRoots(result.num, g), g).isZero() {
			held = append(held, choice)
		}
	}
	if len(held) == 0 {
		// Square roots of squarefree polynomials are independent when no product of them is a rational function. All else in the equation has
		// to be a symbol, or the numerator could be 0 in a way the expansion does not see.
		for _, name := range g.names {
			if !solveIsIdentifier(name) && !strings.HasPrefix(name, "\x00kernel:") && !slices.ContainsFunc(parts, func(p *spPoly) bool {
				text, _ := p.format(g)
				return name == "sqrt("+text+")"
			}) {
				return nil, false, undecided("the equation has " + name)
			}
		}
		if len(parts) == 3 {
			product, err := spMultiplied(parts...)
			if err != nil {
				return nil, false, errEliminationSize
			}
			if _, m, err := radicandSquarePart(product, one, g); err != nil || spEqual(m, one) {
				return nil, false, undecided("its square roots are dependent")
			}
		}
		return nil, false, nil
	}
	// The choices that hold have to be all with some signs fixed.
	fixed, all := 1<<len(rhos)-1, 1<<len(rhos)-1
	for _, choice := range held {
		fixed &= all &^ (choice ^ held[0])
	}
	free := 0
	for j := range rhos {
		if fixed>>j&1 == 0 {
			free++
		}
	}
	if len(held) != 1<<free {
		return nil, false, undecided("it does for some signs of the square roots only")
	}
	if fixed == 0 {
		return nil, true, nil
	}
	for _, name := range s.symbols {
		conditions = append(conditions, name+" real")
	}
	for j, rho := range rhos {
		if fixed>>j&1 == 0 {
			continue
		}
		num := rho.num.clone()
		if held[0]>>j&1 == 1 {
			num = num.neg()
		}
		text := positiveMultipleText(num, rho.den, g)
		if e, err := parseStandaloneExpr(text); err != nil || !signs.real(e) {
			return nil, false, undecided("whether " + text + " is real is not known")
		}
		conditions = append(conditions, text+" >= 0")
	}
	s.realSymbols = true
	return conditions, true, nil
}

// positiveMultipleText writes num/den without the positive rational number that divides it.
func positiveMultipleText(num, den *spPoly, g *spGens) string {
	num, den = num.clone(), den.clone()
	den.scaleBy(new(big.Rat).Inv(new(big.Rat).Abs(spPrimitiveScale(den, g))))
	num.scaleBy(new(big.Rat).Inv(new(big.Rat).Abs(spPrimitiveScale(num, g))))
	return quotientText(num, den, g)
}

// quotientText writes num/den in lowest terms, with integer coefficients and a positive leading one in the denominator.
func quotientText(num, den *spPoly, g *spGens) string {
	num, den = spCancelCommonFactor(num, den, g)
	num, den = num.clone(), den.clone()
	scale := spPrimitiveScale(den, g)
	den.scaleBy(new(big.Rat).Inv(scale))
	num.scaleBy(new(big.Rat).Inv(scale))
	num.normalize()
	den.scaleBy(new(big.Rat).SetInt(num.den))
	num.scaleBy(new(big.Rat).SetInt(num.den))
	text, terms := num.format(g)
	if spEqual(den, spConst(big.NewRat(1, 1))) {
		return text
	}
	if terms > 1 {
		text = "(" + text + ")"
	}
	denText, _ := den.format(g)
	return text + "/" + spParen(denText)
}

// radicandSquarePart writes top/bottom as rho^2*m with a squarefree polynomial m with integer coefficients.
func radicandSquarePart(top, bottom *spPoly, g *spGens) (rho *spFraction, m *spPoly, err error) {
	product, err := top.mul(bottom)
	if err != nil {
		return nil, nil, errEliminationSize
	}
	unit, factors, err := spFactorize(product, g)
	if err != nil {
		return nil, nil, err
	}
	// unit = n/d = n*d/d^2
	number := new(big.Int).Mul(unit.Num(), unit.Denom())
	outside := big.NewInt(1)
	for p := int64(2); p < 1000; p++ {
		square := big.NewInt(p * p)
		for {
			q, r := new(big.Int).QuoRem(number, square, new(big.Int))
			if r.Sign() != 0 {
				break
			}
			number = q
			outside.Mul(outside, big.NewInt(p))
		}
	}
	if root := new(big.Int).Sqrt(new(big.Int).Abs(number)); new(big.Int).Mul(root, root).CmpAbs(number) == 0 {
		outside.Mul(outside, root)
		number = big.NewInt(int64(number.Sign()))
	}
	numerator := spConst(new(big.Rat).SetFrac(outside, unit.Denom()))
	m = spConst(new(big.Rat).SetInt(number))
	for _, factor := range factors {
		power, err := factor.poly.pow(factor.mult / 2)
		if err != nil {
			return nil, nil, errEliminationSize
		}
		if numerator, err = numerator.mul(power); err != nil {
			return nil, nil, errEliminationSize
		}
		if factor.mult%2 == 1 {
			if m, err = m.mul(factor.poly); err != nil {
				return nil, nil, errEliminationSize
			}
		}
	}
	m.normalize()
	numerator, bottom = spCancelCommonFactor(numerator, bottom, g)
	return &spFraction{numerator, bottom}, m, nil
}
