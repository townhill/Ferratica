package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sort"

	"ferratica/ast"
)

// Equations that Lambert's function solves (NIST Handbook 4.13: W(z) is a solution of w*e^w = z).
//
// Every solution of w*e^w = z with z != 0 is W_n(z) for exactly one integer n, and w = 0 is the only solution for
// z = 0 (NIST 4.13.1; the branches are those of ball.Ctx.LambertWn, with the cuts of Corless, Gonnet, Hare, Jeffrey
// and Knuth). An equation is brought to that form by equivalences only:
//
//	t^q * exp(s*(c*x + c0)) = R,  t = a*x + b,  q = 1 or 2,
//
// which is what a polynomial in x and K = exp(c*x + c0) with two powers of K is when one of their coefficients is a
// constant and the other a constant times t^q. With sigma = s*c/a and D = R*exp(-s*(c0 - c*b/a)) it reads
// t^q*exp(sigma*t) = D. For D = 0 the only solution is t = 0. Else, for q = 1, sigma*t = W_n(sigma*D); for q = 2 the
// equation is (t*exp(sigma*t/2))^2 = D, that is t*exp(sigma*t/2) = r or -r for one square root r of D, each of
// which is the case q = 1. The numbers a, c and the coefficient that is divided by have to be proved different
// from 0; with a symbol in one of them the equation is declined, because the solution then needs more cases.
//
// A logarithm. log(x) is the principal one (Corless and Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2), 1996,
// p.28): u = log(x) maps the numbers x != 0 one to one onto the strip -pi < Im u <= pi, with x = exp(u). So
// x*log(x) = 2 is u*exp(u) = 2 in that strip. The range of W_n (NIST 4.13, Figure 4.13.2; the curves between the
// branches are the solutions of Im(w*e^w) = 0, Re(w*e^w) < 0, that is xi = -eta*cot(eta) with eta/sin(eta) > 0) has
//
//	Im W_0 in (-pi, pi),   Im W_n in ((2n-2)*pi, (2n+1)*pi) for n >= 1,   Im W_n in ((2n-1)*pi, (2n+2)*pi) for n <= -2,
//
// and Im W_(-1) in (-3*pi, 0]. Only finitely many branches can meet the strip; each of them is decided by an
// enclosure of Im u, and a value that is not told from the edge of the strip declines the equation.
//
// A power with the unknown in base and exponent is the principal one, g^h = exp(h*log(g)). Then exp(v) = r is
// v = log(r) + 2*pi*i*n, so that x^x = 2 is x*log(x) = log(2) + 2*pi*i*n, with u*e^u = z_n in the strip. W_0(z_n)
// is always in it. A point w = xi + i*eta of the strip on another branch has Re(w*e^w) <= 1/e: there
// 0 < |eta| <= pi and xi < -eta*cot(eta) (or w <= -1 is real), so either xi < 0 and
// Re(w*e^w) = e^xi*(xi*cos(eta) - eta*sin(eta)) <= |xi|*e^xi <= 1/e, or xi >= 0, which needs cos(eta) < 0 and gives
// Re(w*e^w) <= 0. Hence for Re z_n = log|r| > 1/e the branch 0 gives all solutions. Otherwise the branches 1 and -1
// are listed with the condition that puts them into the strip.
//
// For a real unknown the real values are W_0(z) for real z >= -1/e and W_(-1)(z) for -1/e <= z < 0, which are
// the same number -1 at z = -1/e (NIST 4.13: Wp and Wm). The comparisons with -1/e and 0 are proved by enclosures or
// by exact simplification, never by a rounded value.

// errNotLambert says that an equation does not have the form that this file solves.
var errNotLambert = errors.New("not an equation for Lambert's function")

func lambertDecline(format string, args ...any) error {
	return fmt.Errorf("%w: "+format, append([]any{ErrSolveDeclined}, args...)...)
}

// lambertMaxBranches bounds the branches that are tried against the strip of the logarithm (CLAUDE.md §7: a
// larger number is declined, not left out).
const lambertMaxBranches = 40

type lambertSolver struct {
	x        string
	names    [2]string // the integer parameters: that of exp(v) = r, and that of the branch
	original ast.Expr  // lhs - rhs as it was written
	// family is set while the equation v = log(r) + 2*pi*i*n is solved: log(r), the 0 of r = 1 included.
	family     ast.Expr
	familyZero bool // log(r) is 0
}

// lambertRoots are the solutions v = (W_n(z)/rate - shift)/slope of t^q*exp(q*rate*t) = D with t = slope*v + shift.
type lambertRoots struct {
	args               []ast.Expr // z: one for q = 1, two for q = 2
	rate, slope, shift ast.Expr
	// zero is the constant whose vanishing is D = 0, when it holds a symbol; alwaysZero says that D is 0.
	zero       ast.Expr
	alwaysZero bool
	// simple: v = W_n(z) with one z.
	simple bool
}

func lambertNumber(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

// lambertTidy expands a constant and reads it again, so that 1*a/1 - 0 is a.
func lambertTidy(e ast.Expr) ast.Expr {
	text, err := spExpandedText(e)
	if err != nil {
		return e
	}
	tidy, err := parseStandaloneExpr(text)
	if err != nil {
		return e
	}
	return tidy
}

func lambertShow(e ast.Expr) string {
	if text, err := spExpandedText(e); err == nil {
		return text
	}
	return ast.Format(e)
}

// lambertCall is W_n(z): the principal branch is written with one argument.
func lambertCall(branch int, z ast.Expr) ast.Expr {
	if branch == 0 {
		return ast.NewCall("lambertw", z)
	}
	return ast.NewCall("lambertw", lambertNumber(int64(branch)), z)
}

func (r *lambertRoots) at(w ast.Expr) ast.Expr {
	return ast.NewDiv(ast.NewSub(ast.NewDiv(w, r.rate), r.shift), r.slope)
}

func lambertConstant(p *spPoly, g *spGens) (ast.Expr, error) {
	if p == nil {
		return lambertNumber(0), nil
	}
	text, _ := p.clone().format(g)
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, lambertDecline("a coefficient could not be read (%s)", text)
	}
	return e, nil
}

// lambertNonzero proves that a number the derivation divides by is not 0.
func lambertNonzero(e ast.Expr, what string) error {
	if names := freeSymbols(e); len(names) > 0 {
		return lambertDecline("%s (%s) holds the symbol %s, and the solution by cases on its vanishing is not supported", what, lambertShow(e), names[0])
	}
	zero, err := solveDecideZero(ast.Format(e))
	if err != nil {
		return lambertDecline("%s: %v", what, err)
	}
	if zero {
		return lambertDecline("%s (%s) is 0, and the equation is then not one for Lambert's function", what, lambertShow(e))
	}
	return nil
}

// lambertSqrt is one square root of a constant.
func lambertSqrt(d ast.Expr) ast.Expr {
	if q, ok := evalNumericRat(d); ok && q.Sign() > 0 {
		text, _ := dsSqrtRat(q)
		if root, err := parseStandaloneExpr(text); err == nil {
			return root
		}
	}
	return ast.NewCall("sqrt", d)
}

// lambertPowers writes a power with the unknown in base and exponent as the exponential it is.
func lambertPowers(f ast.Expr, x string) ast.Expr {
	return mapExprAST(f, func(n ast.Expr) ast.Expr {
		if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && containsVariable(b.Left, x) && containsVariable(b.Right, x) {
			return ast.NewCall("exp", ast.NewMul(b.Right, ast.NewCall("log", b.Left)))
		}
		return n
	})
}

// solveLambertEquation solves an equation that SolveEquationString declined, when it has the form above. The error
// is errNotLambert for any other equation, and a reason for one of that form that is declined.
func solveLambertEquation(equation, variable string) (*SolveResult, error) {
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		return nil, errNotLambert
	}
	left, errLeft := parseStandaloneExpr(lhs)
	right, errRight := parseStandaloneExpr(rhs)
	if errLeft != nil || errRight != nil {
		return nil, errNotLambert
	}
	f := ast.Expr(ast.NewSub(left, right))
	if !containsVariable(f, variable) {
		return nil, errNotLambert
	}
	symbols := map[string]bool{}
	collectSymbolNames(f, symbols)
	l := &lambertSolver{x: variable, original: f}
	free := 0
	for _, name := range solveIntegerNames {
		if !symbols[name] && free < len(l.names) {
			l.names[free] = name
			free++
		}
	}
	if free < len(l.names) {
		return nil, errNotLambert
	}
	res, err := l.solve(normalizeForSolve(lambertPowers(f, variable), variable), variable)
	if err != nil {
		return nil, err
	}
	return res, nil
}

// lambertResult is a SolveResult with its parallel lists.
func lambertResult(solutions, conditions, parameters []string) *SolveResult {
	res := &SolveResult{Solutions: []string{}, Parameters: []string{}, Conditions: []string{}}
	seen := map[string]bool{}
	for i, s := range solutions {
		condition := ""
		if i < len(conditions) {
			condition = conditions[i]
		}
		if seen[s+"\x00"+condition] {
			continue
		}
		seen[s+"\x00"+condition] = true
		res.Solutions, res.Conditions, res.members = append(res.Solutions, s), append(res.Conditions, condition), append(res.members, 0)
	}
	for _, p := range parameters {
		for _, s := range res.Solutions {
			if e, err := parseStandaloneExpr(s); err == nil && exprContainsSymbol(e, p) {
				res.Parameters = append(res.Parameters, p)
				break
			}
		}
	}
	return res
}

// solve classifies f = 0 in the unknown v by its one kernel.
func (l *lambertSolver) solve(f ast.Expr, v string) (*SolveResult, error) {
	g := newSpGens()
	kernels := map[int]ast.Expr{}
	xGen := -1
	frac, err := spFractionFromAST(f, solveLeaf(g, v, kernels, &xGen))
	if err != nil {
		return nil, errNotLambert
	}
	num := frac.num
	if gi, ok := g.index["i"]; ok {
		num = num.reduceImaginaryUnit(gi)
	}
	if num.isZero() {
		return nil, errNotLambert
	}
	hasX := xGen >= 0 && spHasGenerator(num, xGen)
	if xGen >= 0 && spHasGenerator(frac.den, xGen) {
		return nil, errNotLambert
	}
	var used []int
	for gi := range kernels {
		if spHasGenerator(frac.den, gi) {
			return nil, errNotLambert
		}
		if spHasGenerator(num, gi) {
			used = append(used, gi)
		}
	}
	if den, err := lambertConstant(frac.den, g); err != nil || len(freeSymbols(den)) > 0 {
		return nil, errNotLambert // a divisor with a symbol is a condition of its own
	}
	if len(used) != 1 {
		return nil, errNotLambert
	}
	call, ok := kernels[used[0]].(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil, errNotLambert
	}
	switch name := call.Callee.Name; {
	case name == "exp" && hasX && len(num.terms) == 1 && len(freeSymbols(l.monomialRest(num, g, xGen, used[0]))) == 0:
		return lambertResult([]string{"0"}, nil, nil), nil // c*v^p*exp(...)^q = 0, and exp has no zero
	case name == "exp" && hasX:
		roots, err := l.roots(num, g, xGen, used[0], call.Args[0], v)
		if err != nil {
			return nil, err
		}
		return l.direct(roots)
	case name == "exp":
		return l.exponential(num, g, used[0], call.Args[0], v)
	case name == "log" && hasX:
		if s, ok := call.Args[0].(*ast.Symbol); ok && s.Name == v {
			return l.logarithm(f, v)
		}
	}
	return nil, errNotLambert
}

// monomialRest is the only term of num without the powers of its two generators.
func (l *lambertSolver) monomialRest(num *spPoly, g *spGens, xGen, kGen int) ast.Expr {
	rest := &spPoly{terms: map[string]*big.Int{}, den: new(big.Int).Set(num.den)}
	for key, c := range num.terms {
		idx, exp := spKeyPairs(key)
		for j, gi := range idx {
			if gi == xGen || gi == kGen {
				exp[j] = 0
			}
		}
		rest.terms[spKey(idx, exp)] = new(big.Int).Set(c)
	}
	e, err := lambertConstant(rest, g)
	if err != nil {
		return ast.NewVariable("?") // an unread coefficient counts as a symbol
	}
	return e
}

// roots brings num, a polynomial in v and in K = exp(arg), to the form t^q*exp(sigma*t) = D.
func (l *lambertSolver) roots(num *spPoly, g *spGens, xGen, kGen int, arg ast.Expr, v string) (*lambertRoots, error) {
	byPower, _ := spCoefficientsIn(num, kGen)
	var powers []int
	for d, c := range byPower {
		if !c.isZero() {
			powers = append(powers, d)
		}
	}
	sort.Ints(powers)
	if len(powers) != 2 {
		return nil, errNotLambert
	}
	m := powers[1] - powers[0]
	high, low := byPower[powers[1]], byPower[powers[0]]
	inHigh, degreeHigh := spCoefficientsIn(high, xGen)
	inLow, degreeLow := spCoefficientsIn(low, xGen)
	var linear map[int]*spPoly
	var other *spPoly
	q, s := 0, int64(m)
	switch {
	case degreeHigh >= 1 && degreeLow == 0: // alpha*t^q*K^m + B = 0
		linear, q, other = inHigh, degreeHigh, low
	case degreeHigh == 0 && degreeLow >= 1: // A*K^m + beta*t^q = 0, that is t^q*K^(-m) = -A/beta
		linear, q, other, s = inLow, degreeLow, high, -int64(m)
	default:
		return nil, errNotLambert
	}
	coefficient := func(d int) *spPoly {
		if c := linear[d]; c != nil {
			return c
		}
		return spZero()
	}
	var slope, shift, lead ast.Expr
	var err error
	switch q {
	case 1:
		if slope, err = lambertConstant(coefficient(1), g); err != nil {
			return nil, err
		}
		if shift, err = lambertConstant(coefficient(0), g); err != nil {
			return nil, err
		}
		lead = lambertNumber(1)
		if err := lambertNonzero(slope, "the coefficient of "+v); err != nil {
			return nil, err
		}
	case 2:
		// p2*v^2 + p1*v + p0 is p2*(v + p1/(2*p2))^2 exactly when p1^2 = 4*p2*p0.
		square, err1 := coefficient(1).mul(coefficient(1))
		product, err2 := coefficient(2).mul(coefficient(0))
		if err1 != nil || err2 != nil {
			return nil, errNotLambert
		}
		product.scaleBy(big.NewRat(4, 1))
		if !square.add(product, -1).isZero() {
			return nil, errNotLambert
		}
		if lead, err = lambertConstant(coefficient(2), g); err != nil {
			return nil, err
		}
		middle, err := lambertConstant(coefficient(1), g)
		if err != nil {
			return nil, err
		}
		if err := lambertNonzero(lead, "the coefficient of "+v+"^2"); err != nil {
			return nil, err
		}
		slope, shift = lambertNumber(1), lambertTidy(ast.NewDiv(middle, ast.NewMul(lambertNumber(2), lead)))
	default:
		return nil, errNotLambert
	}

	// The argument of the exponential: c*v + c0.
	inner := map[int]ast.Expr{}
	argGen := -1
	argument, err := spFractionFromAST(arg, solveLeaf(g, v, inner, &argGen))
	if err != nil || len(inner) > 0 || argGen != xGen || spHasGenerator(argument.den, xGen) {
		return nil, errNotLambert
	}
	inArgument, degree := spCoefficientsIn(argument.num, xGen)
	if degree != 1 {
		return nil, errNotLambert
	}
	divisor, err := lambertConstant(argument.den, g)
	if err != nil {
		return nil, err
	}
	c1, err := lambertConstant(inArgument[1], g)
	if err != nil {
		return nil, err
	}
	c0, err := lambertConstant(inArgument[0], g)
	if err != nil {
		return nil, err
	}
	c, c0 := lambertTidy(ast.NewDiv(c1, divisor)), lambertTidy(ast.NewDiv(c0, divisor))
	if err := lambertNonzero(c, "the coefficient of "+v+" in the exponent"); err != nil {
		return nil, err
	}

	otherExpr, err := lambertConstant(other, g)
	if err != nil {
		return nil, err
	}
	out := &lambertRoots{slope: slope, shift: shift}
	sigma := lambertTidy(ast.NewMul(lambertNumber(s), ast.NewDiv(c, slope)))
	out.rate = lambertTidy(ast.NewDiv(sigma, lambertNumber(int64(q))))
	// D = R*exp(-s*(c0 - c*shift/slope)) with R = -other/lead.
	d := lambertTidy(ast.NewMul(lambertNumber(-1), ast.NewDiv(otherExpr, lead)))
	exponent := lambertTidy(ast.NewMul(lambertNumber(-s), ast.NewSub(c0, ast.NewDiv(ast.NewMul(c, shift), slope))))
	if lambertShow(exponent) != "0" {
		d = lambertTidy(ast.NewMul(d, ast.NewCall("exp", exponent)))
	}
	if q == 1 {
		out.args = []ast.Expr{lambertTidy(ast.NewMul(sigma, d))}
	} else {
		root := lambertSqrt(d)
		out.args = []ast.Expr{lambertTidy(ast.NewMul(out.rate, root)), lambertTidy(ast.NewMul(lambertNumber(-1), ast.NewMul(out.rate, root)))}
	}
	out.simple = q == 1 && lambertShow(out.rate) == "1" && lambertShow(slope) == "1" && lambertShow(shift) == "0"

	// D = 0 exactly when the constant coefficient other is 0.
	switch names := freeSymbols(otherExpr); {
	case l.family != nil:
		// other is log(r) + 2*pi*i*n up to a factor: it vanishes only for r = 1 at n = 0.
	case len(names) > 0:
		primitive := other.clone()
		primitive.scaleBy(new(big.Rat).Inv(spPrimitiveScale(other.clone(), g)))
		if out.zero, err = lambertConstant(primitive, g); err != nil {
			return nil, err
		}
	default:
		zero, err := solveDecideZero(ast.Format(otherExpr))
		if err != nil {
			return nil, lambertDecline("%v", err)
		}
		out.alwaysZero = zero
	}
	return out, nil
}

// exponential solves alpha*exp(h) + beta = 0, where h is not linear in the unknown: h = log(r) + 2*pi*i*n.
func (l *lambertSolver) exponential(num *spPoly, g *spGens, kGen int, h ast.Expr, v string) (*SolveResult, error) {
	if l.family != nil {
		return nil, errNotLambert // a second period needs a third integer
	}
	byPower, degree := spCoefficientsIn(num, kGen)
	if degree != 1 || byPower[0] == nil || byPower[0].isZero() {
		return nil, errNotLambert
	}
	alpha, err := lambertConstant(byPower[1], g)
	if err != nil {
		return nil, err
	}
	beta, err := lambertConstant(byPower[0], g)
	if err != nil {
		return nil, err
	}
	if err := lambertNonzero(alpha, "the coefficient of the exponential"); err != nil {
		return nil, err
	}
	if names := freeSymbols(beta); len(names) > 0 {
		return nil, lambertDecline("the value of the exponential holds the symbol %s, and the strip of the logarithm is not decided with it", names[0])
	}
	if zero, err := solveDecideZero(ast.Format(beta)); err != nil {
		return nil, lambertDecline("%v", err)
	} else if zero {
		return lambertResult(nil, nil, nil), nil // an exponential is never 0
	}
	r := lambertTidy(ast.NewMul(lambertNumber(-1), ast.NewDiv(beta, alpha)))
	l.family = ast.NewCall("log", r)
	if lambertShow(r) == "1" {
		l.family, l.familyZero = lambertNumber(0), true
	} else if zero, err := solveDecideZero(ast.Format(l.family)); err != nil {
		return nil, lambertDecline("%v", err)
	} else if zero {
		l.family, l.familyZero = lambertNumber(0), true
	}
	period, err := parseStandaloneExpr("2*pi*i*" + l.names[0])
	if err != nil {
		return nil, errNotLambert
	}
	return l.solve(ast.NewSub(h, ast.NewAdd(l.family, period)), v)
}

// direct lists the solutions of an equation in the unknown itself.
func (l *lambertSolver) direct(roots *lambertRoots) (*SolveResult, error) {
	if l.family != nil {
		if l.familyZero {
			return nil, lambertDecline("the member %s = 0 of the family has the single solution of w*exp(w) = 0, and the two integers are then not independent", l.names[0])
		}
		for _, z := range roots.args {
			for _, name := range freeSymbols(z) {
				if name != l.names[0] {
					return nil, lambertDecline("the argument of Lambert's function holds the symbol %s beside the integer %s", name, l.names[0])
				}
			}
		}
		var solutions []string
		for _, z := range roots.args {
			solutions = append(solutions, lambertShow(roots.at(ast.NewCall("lambertw", ast.NewVariable(l.names[1]), z))))
		}
		res := lambertResult(solutions, nil, l.names[:])
		res.real, res.realErr = l.realDirect(roots)
		return res, nil
	}
	var solutions, conditions []string
	origin := lambertShow(roots.at(lambertNumber(0)))
	switch {
	case roots.alwaysZero:
		solutions = []string{origin}
	default:
		needed, otherwise := "", ""
		if roots.zero != nil {
			needed, otherwise = lambertShow(roots.zero)+" != 0", lambertShow(roots.zero)+" = 0"
		}
		for _, z := range roots.args {
			solutions = append(solutions, lambertShow(roots.at(ast.NewCall("lambertw", ast.NewVariable(l.names[0]), z))))
			conditions = append(conditions, needed)
		}
		if roots.zero != nil {
			solutions, conditions = append(solutions, origin), append(conditions, otherwise)
		}
	}
	res := lambertResult(solutions, conditions, l.names[:1])
	res.real, res.realErr = l.realDirect(roots)
	return res, nil
}

// realBranches are the real values of W_n(z) over all n, for a constant z without symbols.
func realBranches(z ast.Expr) ([]ast.Expr, error) {
	sign, verdict := solveBallSign(z)
	if !provedRealConstant(z) {
		if verdict == signNotReal {
			return nil, nil // w*e^w is real for a real w
		}
		return nil, lambertDecline("whether %s is real is not decided", lambertShow(z))
	}
	if verdict != signProved {
		return nil, lambertDecline("the sign of %s is not decided", lambertShow(z))
	}
	switch {
	case sign == 0:
		return []ast.Expr{lambertNumber(0)}, nil
	case sign > 0:
		return []ast.Expr{lambertCall(0, z)}, nil
	}
	edge := ast.NewAdd(z, ast.NewCall("exp", lambertNumber(-1)))
	switch side, verdict := solveBallSign(edge); {
	case verdict == signProved && side > 0:
		return []ast.Expr{lambertCall(0, z), lambertCall(-1, z)}, nil
	case verdict == signProved && side < 0:
		return nil, nil
	case verdict == signProved || solveProvedZero(ast.Format(edge)):
		return []ast.Expr{lambertNumber(-1)}, nil // the two real branches meet at z = -1/e
	}
	return nil, lambertDecline("%s is not told from the branch point -1/e", lambertShow(z))
}

// realScale proves that v = (w/rate - shift)/slope is real exactly when w is.
func (r *lambertRoots) realScale() error {
	for _, e := range []ast.Expr{r.rate, r.slope, r.shift} {
		if names := freeSymbols(e); len(names) > 0 {
			return lambertDecline("the real solutions are not worked out with the symbol %s in %s", names[0], lambertShow(e))
		}
	}
	if !provedRealConstant(ast.NewMul(r.rate, r.slope)) || !provedRealConstant(ast.NewDiv(r.shift, r.slope)) {
		return lambertDecline("the coefficients are not proved real, and the real solutions were not separated")
	}
	return nil
}

// realDirect are the real solutions of an equation in the unknown itself.
func (l *lambertSolver) realDirect(roots *lambertRoots) (*SolveResult, error) {
	if err := roots.realScale(); err != nil {
		return nil, err
	}
	args := roots.args
	if l.family != nil {
		// z_n = z_0 + 2*pi*i*n*(a real factor) is real for n = 0 only, when log(r) is real.
		if !provedRealConstant(l.family) {
			return nil, lambertDecline("log of the value of the exponential is not proved real")
		}
		args = nil
		for _, z := range roots.args {
			args = append(args, lambertTidy(substituteSymbolAST(z, l.names[0], lambertNumber(0))))
		}
	}
	if roots.alwaysZero {
		return l.realList([]ast.Expr{roots.at(lambertNumber(0))}), nil
	}
	if roots.zero != nil {
		if len(args) != 1 {
			return nil, lambertDecline("the real solutions of a square with a symbol are not worked out")
		}
		z := lambertShow(args[0])
		return lambertResult(
			[]string{lambertShow(roots.at(lambertCall(0, args[0]))), lambertShow(roots.at(lambertCall(-1, args[0])))},
			[]string{z + " >= -exp(-1)", z + " > -exp(-1) and " + z + " < 0"}, nil), nil
	}
	var values []ast.Expr
	for _, z := range args {
		if names := freeSymbols(z); len(names) > 0 {
			return nil, lambertDecline("the real solutions are not worked out with the symbol %s", names[0])
		}
		branches, err := realBranches(z)
		if err != nil {
			return nil, err
		}
		for _, w := range branches {
			values = append(values, roots.at(w))
		}
	}
	return l.realList(values), nil
}

// realList writes the real solutions in increasing order. One that is a rational number is written as that number:
// a rational number at which the equation holds exactly is one of the real solutions, and it is the one that the
// enclosures do not tell from it when they tell all the others.
func (l *lambertSolver) realList(values []ast.Expr) *SolveResult {
	texts := make([]string, len(values))
	places := make([]float64, len(values))
	for i, v := range values {
		texts[i] = lambertShow(v)
		places[i], _ = solveBallFloat(v)
	}
	for i, v := range values {
		at, ok := solveBallFloat(v)
		if !ok {
			continue
		}
		q := smallRationalNear(at)
		if q == nil {
			continue
		}
		number := ast.NewNumberLiteral(q)
		if !solveProvedZero(ast.Format(substituteSymbolAST(l.original, l.x, number))) {
			continue
		}
		alone := true
		for j, w := range values {
			if j == i {
				continue
			}
			sign, verdict := solveBallSign(ast.NewSub(w, number))
			alone = alone && verdict == signProved && sign != 0
		}
		if alone {
			texts[i] = formatRat(q)
		}
	}
	order := make([]int, len(values))
	for i := range order {
		order[i] = i
	}
	sort.SliceStable(order, func(a, b int) bool { return places[order[a]] < places[order[b]] })
	sorted := make([]string, len(order))
	for i, k := range order {
		sorted[i] = texts[k]
	}
	res := lambertResult(sorted, nil, nil)
	res.isReal = true
	return res
}

// smallRationalNear is a fraction with a denominator up to 12 next to x, a candidate only.
func smallRationalNear(x float64) *big.Rat {
	if math.IsNaN(x) || math.Abs(x) > 1e9 {
		return nil
	}
	for q := int64(1); q <= 12; q++ {
		p := math.Round(x * float64(q))
		if math.Abs(x-p/float64(q)) <= 1e-10*(1+math.Abs(x)) {
			return big.NewRat(int64(p), q)
		}
	}
	return nil
}

// logarithm solves an equation in x and log(x) through u = log(x).
func (l *lambertSolver) logarithm(f ast.Expr, x string) (*SolveResult, error) {
	u := "solveLambertLog"
	inU := mapExprAST(f, func(n ast.Expr) ast.Expr {
		switch e := n.(type) {
		case *ast.Symbol:
			if e.Name == x {
				return ast.NewCall("exp", ast.NewVariable(u))
			}
		case *ast.CallExpr: // log(x), whose argument is exp(u) by now
			if e.Callee.Name != "log" || len(e.Args) != 1 {
				break
			}
			if inner, ok := e.Args[0].(*ast.CallExpr); ok && inner.Callee.Name == "exp" && len(inner.Args) == 1 {
				if s, ok := inner.Args[0].(*ast.Symbol); ok && s.Name == u {
					return ast.NewVariable(u)
				}
			}
		}
		return n
	})
	g := newSpGens()
	kernels := map[int]ast.Expr{}
	uGen := -1
	frac, err := spFractionFromAST(inU, solveLeaf(g, u, kernels, &uGen))
	if err != nil || len(kernels) != 1 || uGen < 0 || spHasGenerator(frac.den, uGen) {
		return nil, errNotLambert
	}
	num := frac.num
	if gi, ok := g.index["i"]; ok {
		num = num.reduceImaginaryUnit(gi)
	}
	var roots *lambertRoots
	for gi, kernel := range kernels {
		call, ok := kernel.(*ast.CallExpr)
		if !ok || call.Callee.Name != "exp" || len(call.Args) != 1 || spHasGenerator(frac.den, gi) || !spHasGenerator(num, uGen) {
			return nil, errNotLambert
		}
		if den, err := lambertConstant(frac.den, g); err != nil || len(freeSymbols(den)) > 0 {
			return nil, errNotLambert
		}
		if roots, err = l.roots(num, g, uGen, gi, call.Args[0], u); err != nil {
			return nil, err
		}
	}
	power := func(w ast.Expr) ast.Expr { return ast.NewCall("exp", lambertTidy(roots.at(w))) }
	if l.family != nil {
		return l.logarithmFamily(roots, power)
	}
	if roots.zero != nil {
		return nil, lambertDecline("the strip -pi < Im(log(%s)) <= pi is not decided with a symbol in the equation", x)
	}
	for _, e := range append([]ast.Expr{roots.rate, roots.slope, roots.shift}, roots.args...) {
		if names := freeSymbols(e); len(names) > 0 {
			return nil, lambertDecline("the strip -pi < Im(log(%s)) <= pi is not decided with the symbol %s in the equation", x, names[0])
		}
	}
	if err := roots.realScale(); err != nil {
		return nil, err
	}
	if roots.alwaysZero { // u = -shift/slope is real, and in the strip
		res := lambertResult([]string{lambertShow(power(lambertNumber(0)))}, nil, nil)
		res.real = l.realList([]ast.Expr{power(lambertNumber(0))})
		return res, nil
	}
	// Im u = Im W_n(z)/(rate*slope), and |Im W_n| >= (2*|n| - 2)*pi: no branch with 2*|n| - 2 > |rate*slope| is in the strip.
	scale, ok := solveBallFloat(ast.NewMul(roots.rate, roots.slope))
	if !ok || math.Abs(scale) > lambertMaxBranches {
		return nil, lambertDecline("more than %d branches of Lambert's function can meet the strip of the logarithm", lambertMaxBranches)
	}
	last := int(math.Abs(scale)/2) + 3 // two more than the bound, against the rounding of scale
	var solutions []string
	pi := ast.NewVariable("pi")
	for n := -last; n <= last; n++ {
		for _, z := range roots.args {
			height := ast.NewCall("im", roots.at(lambertCall(n, z)))
			below, belowVerdict := solveBallSign(ast.NewSub(pi, height))
			above, aboveVerdict := solveBallSign(ast.NewAdd(height, pi))
			switch {
			case belowVerdict == signProved && below < 0, aboveVerdict == signProved && above < 0:
			case belowVerdict == signProved && below > 0 && aboveVerdict == signProved && above > 0:
				solutions = append(solutions, lambertShow(power(lambertCall(n, z))))
			default:
				return nil, lambertDecline("the branch %d of Lambert's function at %s is not told from the edge of the strip -pi < Im(log(%s)) <= pi", n, lambertShow(z), x)
			}
		}
	}
	res := lambertResult(solutions, nil, nil)
	// x is real for a real u, and for Im u = pi; the solutions kept are inside the strip.
	var values []ast.Expr
	for _, z := range roots.args {
		branches, err := realBranches(z)
		if err != nil {
			res.realErr = err
			return res, nil
		}
		for _, w := range branches {
			values = append(values, power(w))
		}
	}
	res.real = l.realList(values)
	return res, nil
}

// logarithmFamily lists the solutions of u*exp(u) = log(r) + 2*pi*i*n in the strip, as x = exp(u).
func (l *lambertSolver) logarithmFamily(roots *lambertRoots, power func(ast.Expr) ast.Expr) (*SolveResult, error) {
	if !roots.simple {
		return nil, lambertDecline("the solutions in the strip of the logarithm are stated for u*exp(u) = c + 2*pi*i*%s only", l.names[0])
	}
	z := roots.args[0]
	for _, name := range freeSymbols(z) {
		if name != l.names[0] {
			return nil, lambertDecline("the strip of the logarithm is not decided with the symbol %s in the equation", name)
		}
	}
	solutions, conditions := []string{lambertShow(power(lambertCall(0, z)))}, []string{""}
	// Re z_n = Re log(r) > 1/e leaves the principal branch alone.
	far := false
	if sign, verdict := solveBallSign(ast.NewSub(ast.NewCall("re", l.family), ast.NewCall("exp", lambertNumber(-1)))); verdict == signProved && sign > 0 {
		far = true
	}
	if !far {
		also := ""
		if l.familyZero {
			also = " and " + l.names[0] + " != 0"
		}
		up, down := lambertCall(1, z), lambertCall(-1, z)
		solutions = append(solutions, lambertShow(power(up)), lambertShow(power(down)))
		conditions = append(conditions, "im("+lambertShow(up)+") <= pi"+also, "im("+lambertShow(down)+") > -pi"+also)
	}
	res := lambertResult(solutions, conditions, l.names[:1])
	if far && provedRealConstant(l.family) {
		// u is W_0(z_n), inside the strip: x is real for a real u, which needs z_n real, that is n = 0.
		res.real = l.realList([]ast.Expr{power(lambertCall(0, l.family))})
	} else {
		res.realErr = lambertDecline("the real solutions are worked out only where the principal branch gives all solutions (Re log(r) > 1/e for a real log(r))")
	}
	return res, nil
}
