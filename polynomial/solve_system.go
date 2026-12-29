package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

// Systems of equations in several unknowns, for 'solve ... --vars x,y' (cmd/linalg_cli.go).
//
// This file solves equations that are polynomial in the unknowns, with coefficients in
// K = Q(parameters), the other symbols, and finitely many solutions. The solutions are sought over
// the algebraic closure of K: complex solutions are solutions, as in the one-unknown solver, which
// lists sqrt(-1) for x^2 + 1. Systems with infinitely many solutions or with an unknown in a
// denominator go on to solve_system_families.go, and functions of the unknowns to
// solve_system_functions.go (solveWideSystem).
//
// Linear systems go to the row reduction of exact_linalg.go, which gives all three cases.
//
// Polynomial systems. Let F be the equations with their parameter denominators cleared and G the
// reduced Groebner basis of <F> in Q[unknowns, parameters] for the lexicographic order with the
// unknowns x1 > ... > xn above the parameters (the engine's exact Buchberger). F and G generate
// the same ideal of that polynomial ring, so they have the same common zeros for EVERY value of
// the parameters. Nothing more is assumed of G. The solutions are found last unknown first:
//
//	Suppose (a_{i+1}, ..., a_n) is given. Every solution of the system that continues it has x_i
//	a common root of the polynomials g(x_i, a_{i+1}, ..., a_n), g in G free of x_1..x_{i-1}. If
//	these all vanish identically, x_i is not determined (errExUndetermined: the families); otherwise
//	their gcd is computed by Euclid's algorithm and its roots are the candidates for x_i.
//
// At i = 1 every polynomial of G has been used, so a candidate tuple is a common zero of G, that
// is, a solution; and by construction every solution is reached. So the list is complete and
// contains nothing else. Each tuple is also substituted into the original equations and must
// give zero exactly.
//
// A root that is not in K becomes a generator of an exTower, and the computation continues in
// that ring: an identity there holds for every chain of roots, and Euclid's algorithm inverts
// leading coefficients, which must be units (exact_linalg.go). The roots are written by the
// one-unknown solver; when it has no closed form for them the problem is declined.
//
// With parameters, every element inverted on the way is recorded, and the list is the complete
// solution set wherever those conditions hold (the argument of exact_linalg.go: the computation
// specialises). A nonzero polynomial of G in the parameters alone means there is no solution
// unless it vanishes.

// SystemSolution is the solution set of a system in Variables, valid wherever Conditions hold.
//
//   - not Consistent: no solution.
//   - Solutions != nil: finitely many, Solutions[i][j] the value of Variables[j].
//   - otherwise (a linear system of deficient rank): Particular + span(Basis), both indexed by
//     the variables.
type SystemSolution struct {
	Variables  []string
	Consistent bool
	Solutions  [][]string
	Particular []string
	Basis      [][]string
	// Constants names the arbitrary constant of each vector of Basis: the first of c1, c2, ...
	// that neither the equations nor Variables use.
	Constants  []string
	Conditions []string
	// Free[i] lists the unknowns that Solutions[i] leaves free: each is its own value there, and
	// the solution is a family, one solution for every value of them. nil when no solution has a
	// free unknown.
	Free [][]string
	// Parameters names the integer parameters of general solutions (x = 2*n*pi).
	Parameters []string
	// SolutionConditions[i] lists what Solutions[i] needs beyond Conditions, on its free unknowns
	// and integer parameters: "y != 0", "n != 0". nil when no solution needs anything.
	SolutionConditions [][]string
	// Method is "linear", "groebner", "substitution" (functions of the unknowns were replaced by
	// symbols, solve_system_functions.go) or "single" (one equation the one-unknown solver took).
	Method string
}

type exSystem struct {
	c        *exCtx
	vars     []string
	isVar    map[int]int // generator index -> position in vars
	nums     []*spPoly   // the equations, as numerator = 0
	texts    []string    // the equations, as "(lhs) - (rhs)"
	levels   [][]*spPoly // Groebner basis elements by their first unknown
	branches []exBranch
	// families: an unknown that is not determined stays free (solve_system_families.go).
	families bool
	// rootTexts, when not nil, may name the roots of generator k of a branch itself
	// (solve_system_functions.go); ok = false leaves them to the one-unknown solver.
	rootTexts func(br exBranch, k int, constant string) (roots []string, ok bool)
	// maxTerms is that of the exTower of a linear system.
	maxTerms int
}

type exBranch struct {
	t    *exTower
	vals []exElem
	gens []int  // gens[k]: the position in vars of the unknown that generator k of t stands for
	free []bool // free[j]: unknown j is not determined, and its value is itself (families only)
}

type exVarTerm struct {
	exp   []int   // exponents of the unknowns, by position in vars
	coeff *spPoly // polynomial in the parameters
}

// varTerms writes p as a polynomial in the unknowns with coefficients in the parameters.
func (s *exSystem) varTerms(p *spPoly) []exVarTerm {
	byKey := map[string]*exVarTerm{}
	var keys []string
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		ve := make([]int, len(s.vars))
		var ri, re []int
		for j := range idx {
			if pos, ok := s.isVar[idx[j]]; ok {
				ve[pos] = exp[j]
			} else {
				ri, re = append(ri, idx[j]), append(re, exp[j])
			}
		}
		key := fmt.Sprint(ve)
		tm := byKey[key]
		if tm == nil {
			tm = &exVarTerm{exp: ve, coeff: spZero()}
			tm.coeff.den.Set(p.den)
			byKey[key] = tm
			keys = append(keys, key)
		}
		tm.coeff.terms[spKey(ri, re)] = new(big.Int).Set(c)
	}
	sort.Strings(keys)
	out := make([]exVarTerm, len(keys))
	for i, key := range keys {
		byKey[key].coeff.normalize()
		out[i] = *byKey[key]
	}
	return out
}

// systemReading is a system as readSystem reads it.
type systemReading struct {
	s     *exSystem
	exprs []ast.Expr // the equations, as lhs - rhs
	dens  []*spPoly  // the denominators of s.nums, without an unknown unless divided
	// polynomial: every equation is a polynomial in the unknowns over the field of the other symbols. The
	// equations that are not are missing in s.nums.
	polynomial bool
	divided    bool // some equation divides by an expression with an unknown
}

func readSystem(equations, vars []string, options systemOptions) (*systemReading, error) {
	if len(vars) == 0 {
		return nil, exInputErr("no unknowns: name them with --vars x,y")
	}
	if len(equations) == 0 {
		return nil, exInputErr("no equations")
	}
	s := &exSystem{c: newExCtx(), isVar: map[int]int{}, rootTexts: options.rootTexts, maxTerms: options.maxTerms}
	s.c.quadraticsByProof, s.c.otherOrderFirst = options.quadraticsByProof, options.otherOrderFirst
	for _, v := range vars {
		v = strings.TrimSpace(v)
		if !isStandaloneIdentifier(v) || exIsNumberSymbol(v) || v == "i" || v == "I" {
			return nil, exInputErr("%q is not a variable name", v)
		}
		gi, err := s.c.g.intern(v, false, true)
		if err != nil {
			return nil, err
		}
		if _, dup := s.isVar[gi]; dup {
			return nil, exInputErr("--vars names %s twice", v)
		}
		s.isVar[gi] = len(s.vars)
		s.vars = append(s.vars, v)
	}
	exprs := make([]ast.Expr, len(equations))
	for i, eq := range equations {
		lhs, rhs, err := splitEquation(eq)
		if err != nil {
			return nil, exInputErr("%v", err)
		}
		left, err := parseStandaloneExpr(lhs)
		if err != nil {
			return nil, exInputErr("cannot read %q: %v", lhs, err)
		}
		right, err := parseStandaloneExpr(rhs)
		if err != nil {
			return nil, exInputErr("cannot read %q: %v", rhs, err)
		}
		exprs[i] = ast.NewSub(left, right)
		s.texts = append(s.texts, "("+lhs+") - ("+rhs+")")
	}
	read := &systemReading{s: s, exprs: exprs, polynomial: true}
	for i, e := range exprs {
		frac, err := spFractionFromAST(e, spPolynomialLeaf(s.c.g))
		if err != nil {
			if strings.Contains(err.Error(), "division by zero") {
				return nil, exInputErr("equation %d: division by zero", i+1)
			}
			read.polynomial = false
			continue
		}
		for _, d := range systemDivisors(e) {
			names := map[string]bool{}
			collectSymbolNames(d, names)
			for _, v := range s.vars {
				read.divided = read.divided || names[v]
			}
		}
		s.c.requireNonzeroSp(frac.den)
		s.nums, read.dens = append(s.nums, frac.num), append(read.dens, frac.den)
	}
	return read, nil
}

// solveSystemOnce solves the equations for the unknowns vars, found last first. See the file comment for the
// method and what the result guarantees.
func solveSystemOnce(equations, vars []string, options systemOptions) (*SystemSolution, error) {
	read, err := readSystem(equations, vars, options)
	if err != nil {
		return nil, err
	}
	s := read.s
	wide := func() (*SystemSolution, error) {
		return solveWideSystem(read.exprs, s.texts, s.vars, identifiersIn(append(append([]string(nil), equations...), s.vars...)...))
	}
	if !read.polynomial {
		if single, ok := solveSingleFallback(equations, s.vars); ok {
			if single.err == nil {
				return single.res, nil
			}
			if res, err := wide(); err == nil {
				return res, nil
			}
			return nil, single.err
		}
	}
	if !read.polynomial || read.divided {
		return wide()
	}
	if err := s.c.checkConstants(); err != nil {
		return nil, err
	}
	res := &SystemSolution{Variables: s.vars}
	if s.isLinear() {
		res.Method = "linear"
		if err = s.solveLinear(res); err == nil {
			res.Constants = unusedConstantNames(len(res.Basis), append(append([]string(nil), equations...), s.vars...)...)
		}
	} else {
		res.Method = "groebner"
		err = s.solvePolynomial(res)
		var undetermined errExUndetermined
		if errors.As(err, &undetermined) {
			return wide()
		}
	}
	if err != nil {
		return nil, err
	}
	res.Conditions = s.c.conditions()
	return res, nil
}

type singleFallback struct {
	res *SystemSolution
	err error
}

// solveSingleFallback hands one equation in one unknown, with no other symbol, to the
// one-unknown solver when the equation is not polynomial.
func solveSingleFallback(equations, vars []string) (singleFallback, bool) {
	if len(equations) != 1 || len(vars) != 1 {
		return singleFallback{}, false
	}
	lhs, rhs, err := splitEquation(equations[0])
	if err != nil {
		return singleFallback{}, false
	}
	symbols, _, err := ExprSymbolsString("(" + lhs + ") - (" + rhs + ")")
	if err != nil || len(symbols) != 1 || symbols[0] != vars[0] {
		return singleFallback{}, false
	}
	sol, err := SolveEquationString(equations[0], vars[0])
	if err != nil {
		return singleFallback{err: err}, true
	}
	res := &SystemSolution{Variables: vars, Method: "single", Consistent: len(sol.Solutions) > 0, Solutions: [][]string{}}
	conditioned := false
	for i, v := range sol.Solutions {
		res.Solutions = append(res.Solutions, []string{v})
		conditions := []string{}
		if c := sol.Conditions[i]; c != "" {
			conditions, conditioned = strings.Split(c, " and "), true
		}
		res.SolutionConditions = append(res.SolutionConditions, conditions)
	}
	if !conditioned {
		res.SolutionConditions = nil
	}
	if len(sol.Parameters) > 0 {
		res.Parameters = sol.Parameters
	}
	return singleFallback{res: res}, true
}

func (s *exSystem) isLinear() bool {
	for _, p := range s.nums {
		for _, tm := range s.varTerms(p) {
			deg := 0
			for _, e := range tm.exp {
				deg += e
			}
			if deg > 1 {
				return false
			}
		}
	}
	return true
}

func (s *exSystem) solveLinear(res *SystemSolution) error {
	t := &exTower{c: s.c, maxTerms: s.maxTerms}
	n := len(s.vars)
	A := make([][]exElem, len(s.nums))
	b := make([]exElem, len(s.nums))
	for i, p := range s.nums {
		A[i] = make([]exElem, n)
		for j := range A[i] {
			A[i][j] = t.zero()
		}
		b[i] = t.zero()
		for _, tm := range s.varTerms(p) {
			coeff := t.fromK(s.c.toK(tm.coeff))
			at := -1
			for j, e := range tm.exp {
				if e == 1 {
					at = j
				}
			}
			if at < 0 {
				b[i] = t.neg(coeff)
			} else {
				A[i][at] = coeff
			}
		}
	}
	sol, err := t.linsolve(A, b)
	if err != nil {
		return err
	}
	res.Consistent = sol.consistent
	switch {
	case !sol.consistent:
		res.Solutions = [][]string{}
	case len(sol.basis) == 0:
		res.Solutions = t.formatVectors([][]exElem{sol.particular}, nil)
	default:
		res.Particular = t.formatVectors([][]exElem{sol.particular}, nil)[0]
		res.Basis = t.formatVectors(sol.basis, nil)
	}
	return nil
}

// errExUndetermined reports an unknown that the equations leave free.
type errExUndetermined struct{ variable string }

func (e errExUndetermined) Error() string {
	return fmt.Sprintf("the equations do not determine %s: the system has infinitely many solutions (a positive-dimensional solution set)", e.variable)
}

// order lists the unknowns and then the parameters, the order of the Groebner basis.
func (s *exSystem) order() []string {
	order := append([]string(nil), s.vars...)
	for gi, name := range s.c.g.names {
		if _, ok := s.isVar[gi]; !ok {
			order = append(order, name)
		}
	}
	return order
}

// loadBasis sorts the elements of a Groebner basis into levels by their first unknown. It
// returns the shortest element free of the unknowns, or nil if there is none.
func (s *exSystem) loadBasis(basis []string) (parameterOnly *spPoly, err error) {
	n := len(s.vars)
	s.levels = make([][]*spPoly, n)
	for _, text := range basis {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			return nil, err
		}
		g, err := spFromAST(parsed, s.c.g, false)
		if err != nil {
			return nil, err
		}
		if g.isZero() {
			continue
		}
		first := n
		gv, _ := spVarDegrees(g)
		for _, gi := range gv {
			if pos, ok := s.isVar[gi]; ok && pos < first {
				first = pos
			}
		}
		if first < n {
			s.levels[first] = append(s.levels[first], g)
		} else if parameterOnly == nil || len(g.terms) < len(parameterOnly.terms) {
			parameterOnly = g
		}
	}
	return parameterOnly, nil
}

// enumerate fills branches with the solutions of the basis in levels, and checks each exactly
// against the equations.
func (s *exSystem) enumerate() error {
	n := len(s.vars)
	s.branches = nil
	if err := s.descend(n-1, exBranch{t: &exTower{c: s.c}, vals: make([]exElem, n), free: make([]bool, n)}); err != nil {
		if errors.Is(err, errExNotUnit) {
			return fmt.Errorf("the solutions need a factorization over an algebraic extension, which is not available (%v)", err)
		}
		return err
	}
	for _, br := range s.branches {
		for k, p := range s.nums {
			if !exIsZero(s.eval(p, br, -1)[0]) {
				return fmt.Errorf("a candidate solution failed the exact check against equation %d, so the solution set is not established", k+1)
			}
		}
	}
	return nil
}

func (s *exSystem) solvePolynomial(res *SystemSolution) error {
	var texts []string
	for _, p := range s.nums {
		if !p.isZero() {
			text, _ := p.format(s.c.g)
			texts = append(texts, text)
		}
	}
	n := len(s.vars)
	if len(texts) == 0 {
		return errExUndetermined{s.vars[n-1]}
	}
	basis, err := GroebnerBasisStringsMethod(texts, s.order(), "lex", nil, GroebnerMethodBuchberger)
	if err != nil {
		return err
	}
	parameterOnly, err := s.loadBasis(basis)
	if err != nil {
		return err
	}
	if parameterOnly != nil {
		// The ideal contains a nonzero polynomial free of the unknowns: no solution where it
		// is nonzero (always, when it is a number).
		s.c.requireNonzeroSp(parameterOnly)
		res.Consistent, res.Solutions = false, [][]string{}
		return nil
	}
	if err := s.enumerate(); err != nil {
		return err
	}
	res.Solutions = [][]string{}
	seen := map[string]bool{}
	for _, br := range s.branches {
		rows, err := s.emit(br)
		if err != nil {
			return err
		}
		for _, row := range rows {
			if br.t.hasRadicals() {
				bindings := map[string]string{}
				for j, v := range s.vars {
					bindings[v] = "(" + row[j] + ")"
				}
				for k, text := range s.texts {
					if sub, err := SubsExprString(text, bindings); err == nil && !s.c.numericallyZero(sub) {
						return fmt.Errorf("a solution failed the numeric check of its printed form against equation %d, so the solution set is not established", k+1)
					}
				}
			}
			if key := strings.Join(row, "\x00"); !seen[key] {
				seen[key] = true
				res.Solutions = append(res.Solutions, row)
			}
		}
	}
	res.Consistent = len(res.Solutions) > 0
	exSortSolutions(res.Solutions)
	return nil
}

// exSortSolutions orders numeric solutions by the first unknown, then the second and so on,
// each by real part and then imaginary part. Solutions with a symbol in them have no such
// order and keep the order the elimination found them in, which is deterministic too.
func exSortSolutions(rows [][]string) {
	values := map[string][]complex128{}
	for _, row := range rows {
		vs := make([]complex128, len(row))
		for j, text := range row {
			ev, err := NewAnswerEvaluator(text, "")
			if err != nil {
				return
			}
			v := ev.Eval(nil)
			if v.Err != "" {
				return
			}
			re, _ := v.Re.Float64()
			im, _ := v.Im.Float64()
			vs[j] = complex(re, im)
		}
		values[strings.Join(row, "\x00")] = vs
	}
	sort.SliceStable(rows, func(a, b int) bool {
		va, vb := values[strings.Join(rows[a], "\x00")], values[strings.Join(rows[b], "\x00")]
		for j := range va {
			scale := 1e-12 * (1 + cmplx.Abs(va[j]) + cmplx.Abs(vb[j]))
			if d := real(va[j]) - real(vb[j]); math.Abs(d) > scale {
				return d < 0
			}
			if d := imag(va[j]) - imag(vb[j]); math.Abs(d) > scale {
				return d < 0
			}
		}
		return false
	})
}

// eval substitutes the values of the unknowns after position i into p and returns the result as
// a polynomial in unknown i over the tower, lowest degree first, without trailing zeros. With
// i = -1 every unknown is substituted and the result is the one coefficient [value].
func (s *exSystem) eval(p *spPoly, br exBranch, i int) []exElem {
	t := br.t
	out := []exElem{}
	for _, tm := range s.varTerms(p) {
		val := t.fromK(s.c.toK(tm.coeff))
		d := 0
		for j, e := range tm.exp {
			if j == i {
				d = e
				continue
			}
			for ; e > 0; e-- {
				val = t.mul(val, br.vals[j])
			}
		}
		for len(out) <= d {
			out = append(out, t.zero())
		}
		out[d] = t.add(out[d], val, 1)
	}
	if i < 0 {
		if len(out) == 0 {
			return []exElem{t.zero()}
		}
		return out[:1]
	}
	return exTrim(out)
}

func exTrim(p []exElem) []exElem {
	for len(p) > 0 && exIsZero(p[len(p)-1]) {
		p = p[:len(p)-1]
	}
	return p
}

// umonic divides a nonzero polynomial over the tower by its leading coefficient.
func (t *exTower) umonic(p []exElem) ([]exElem, error) {
	inv, err := t.inv(p[len(p)-1])
	if err != nil {
		return nil, err
	}
	out := make([]exElem, len(p))
	for k := range p {
		out[k] = t.mul(p[k], inv)
	}
	out[len(p)-1] = t.fromK(exOne)
	return out, nil
}

// udivmod divides a by the monic polynomial b.
func (t *exTower) udivmod(a, b []exElem) (q, r []exElem) {
	r = append([]exElem(nil), a...)
	db := len(b) - 1
	if len(r) > db {
		q = make([]exElem, len(r)-db)
	}
	for k := range q {
		q[k] = t.zero()
	}
	for len(r) > db {
		lead := r[len(r)-1]
		shift := len(r) - 1 - db
		q[shift] = lead
		for k := 0; k <= db; k++ {
			r[shift+k] = t.add(r[shift+k], t.mul(lead, b[k]), -1)
		}
		r = exTrim(r[:len(r)-1])
	}
	return q, exTrim(r)
}

// ugcd returns the monic gcd of the monic polynomial a and b over the tower. b is first reduced
// modulo a, which needs no inversion. After that every leading coefficient met is inverted, hence
// a unit, so the remainder sequence is the remainder sequence at every chain of roots.
func (t *exTower) ugcd(a, b []exElem) ([]exElem, error) {
	_, b = t.udivmod(b, a)
	for len(b) > 0 {
		mb, err := t.umonic(b)
		if err != nil {
			return nil, err
		}
		_, r := t.udivmod(a, mb)
		a, b = mb, r
	}
	return a, nil
}

func (s *exSystem) descend(i int, br exBranch) error {
	if i < 0 {
		s.branches = append(s.branches, br)
		return nil
	}
	t := br.t
	// The polynomials in unknown i at this partial solution, the cheapest leading coefficient
	// first: the gcd starts from one that is monic already when there is one.
	type candidate struct {
		p     []exElem
		score int
	}
	var cands []candidate
	for _, g := range s.levels[i] {
		p := s.eval(g, br, i)
		if len(p) == 0 {
			continue
		}
		score := 1 << 30 // a leading coefficient that is not a unit
		if _, norm, err := t.tryInv(p[len(p)-1]); err == nil {
			score = exScore(norm)
		}
		cands = append(cands, candidate{p, score})
	}
	with := func(t2 *exTower, value exElem, generator, free bool) error {
		next := exBranch{t: t2, vals: append([]exElem(nil), br.vals...), gens: br.gens, free: append([]bool(nil), br.free...)}
		next.vals[i], next.free[i] = value, free
		if generator {
			next.gens = append(br.gens[:len(br.gens):len(br.gens)], i)
		}
		return s.descend(i-1, next)
	}
	if len(cands) == 0 {
		if !s.families {
			return errExUndetermined{s.vars[i]}
		}
		return with(t, t.fromK(s.c.toK(spGen(s.c.g.index[s.vars[i]]))), false, true)
	}
	sort.SliceStable(cands, func(a, b int) bool {
		if cands[a].score != cands[b].score {
			return cands[a].score < cands[b].score
		}
		return len(cands[a].p) < len(cands[b].p)
	})
	h, err := t.umonic(cands[0].p)
	if err != nil {
		return err
	}
	for _, cand := range cands[1:] {
		if len(h) == 1 {
			break
		}
		if h, err = t.ugcd(h, cand.p); err != nil {
			return err
		}
	}
	if len(h) == 1 {
		return nil // a nonzero constant: this partial solution does not continue
	}
	if len(h) == 2 {
		return with(t, t.neg(h[0]), false, false)
	}
	if t.dim() == 1 {
		// Over K itself the polynomial is factored; each irreducible factor is a field extension.
		coef := make([]*RationalFunc, len(h))
		for k := range h {
			coef[k] = h[k][0]
		}
		factors, err := s.c.factorOverK(coef, s.c.freshName("solveUnknown"))
		if err != nil {
			return err
		}
		for _, f := range factors {
			if len(f.lower) == 1 {
				if err := with(t, t.fromK(f.lower[0].Neg()), false, false); err != nil {
					return err
				}
				continue
			}
			lower := make([]exElem, len(f.lower))
			for j := range lower {
				lower[j] = t.fromK(f.lower[j])
			}
			t2 := t.extend(lower)
			if err := with(t2, t2.gen(len(t2.deg)-1), true, false); err != nil {
				return err
			}
		}
		return nil
	}
	// Over an extension there is no factorization: adjoin a root of the squarefree part.
	deriv := make([]exElem, len(h)-1)
	for k := 1; k < len(h); k++ {
		deriv[k-1] = t.mul(h[k], t.fromK(NewRationalConst(big.NewRat(int64(k), 1))))
	}
	common, err := t.ugcd(h, exTrim(deriv))
	if err != nil {
		return err
	}
	if len(common) > 1 {
		h, _ = t.udivmod(h, common)
	}
	if len(h) == 2 {
		return with(t, t.neg(h[0]), false, false)
	}
	t2 := t.extend(h[:len(h)-1])
	return with(t2, t2.gen(len(t2.deg)-1), true, false)
}

// emit writes the solutions of one branch: one tuple for every chain of roots of the generators
// of its tower, the roots written by the one-unknown solver.
func (s *exSystem) emit(br exBranch) ([][]string, error) {
	t := br.t
	unknown := s.c.freshName("solveUnknown")
	var out [][]string
	var rec func(k int, gens []string) error
	rec = func(k int, gens []string) error {
		if k == len(t.deg) {
			row := make([]string, len(s.vars))
			for j := range row {
				row[j] = t.text(br.vals[j], gens)
			}
			out = append(out, row)
			return nil
		}
		sub := &exTower{c: t.c, deg: t.deg[:k], rel: t.rel[:k]}
		d := t.deg[k]
		terms := []string{fmt.Sprintf("%s^%d", unknown, d)}
		for j := 0; j < d; j++ {
			ct := sub.text(t.rel[k][j][:sub.dim()], gens)
			if ct == "0" {
				continue
			}
			switch j {
			case 0:
				terms = append(terms, "("+ct+")")
			case 1:
				terms = append(terms, "("+ct+")*"+unknown)
			default:
				terms = append(terms, fmt.Sprintf("(%s)*%s^%d", ct, unknown, j))
			}
		}
		if s.rootTexts != nil {
			constant := "" // the relation is unknown^d = constant
			if len(terms) == 2 && !exIsZero(t.rel[k][0]) {
				constant = sub.text(sub.neg(t.rel[k][0][:sub.dim()]), gens)
			}
			if roots, ok := s.rootTexts(br, k, constant); ok {
				for _, r := range roots {
					if err := rec(k+1, append(gens[:k:k], r)); err != nil {
						return err
					}
				}
				return nil
			}
		}
		equation := strings.Join(terms, " + ")
		shown := strings.ReplaceAll(equation, unknown, "t")
		if flat, _, err := ExpandFlatString(shown); err == nil {
			shown = flat
		}
		roots, err := solveEquationRoots(equation, unknown)
		if err != nil {
			return fmt.Errorf("the solutions involve the roots of %s, which have no exact expression here (%v)", shown, err)
		}
		// The relation is squarefree at every chain of roots (irreducible over K at the first
		// level, made squarefree in descend after it), so it has exactly d distinct roots.
		if len(roots.Parameters) > 0 || len(roots.Solutions) != d {
			return fmt.Errorf("the solver listed %d roots of %s, of degree %d, so the solution set is not established", len(roots.Solutions), shown, d)
		}
		for _, r := range roots.Solutions {
			if err := rec(k+1, append(gens[:k:k], r)); err != nil {
				return err
			}
		}
		return nil
	}
	if err := rec(0, nil); err != nil {
		return nil, err
	}
	return out, nil
}
