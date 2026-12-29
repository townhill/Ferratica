package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"slices"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// Solving one equation in one unknown, for the command line ('solve "LHS = RHS" x').
//
// The equation is written as a rational function of the unknown x and of its kernels, the
// subexpressions through which x enters non-polynomially (exp(g), log(g), sin(g), g^(1/q), ...).
// Then, by cases on what the numerator depends on:
//
//	x only            polynomial roots: exact formulas up to degree 2 for any coefficients, and the
//	                  radical/RootOf solver of solve_string.go for rational coefficients;
//	one kernel K      the roots r of the polynomial in K, then K = r inverted (exp(g) = r gives
//	                  g = log(r) + 2*pi*i*n, cos(g) = r gives g = ±arccos(r) + 2*pi*n, ...) and the
//	                  equation g = value solved in turn;
//	several logarithms, linearly    the exponential of the equation (solve_log_sum.go);
//	sin, cos, tan of multiples of one argument   polynomials in sin and cos (solve_circular_multiples.go);
//	sin, cos, tan of one argument   the substitution w = tan(g/2), plus the point g = pi it misses;
//	exp of commensurable arguments  the substitution u = exp(g/D);
//	one radical g^(1/q) beside x    elimination of the radical by a resultant;
//	up to three square roots        elimination of one after another (solve_square_roots.go).
//
// Anything else is declined (ErrSolveDeclined); nothing is guessed.
//
// Steps that are not equivalences (clearing a denominator, raising to a power, inverting log or an
// inverse trigonometric function on its principal branch) can introduce candidates that are not
// solutions. After such a step the candidates are checked by evaluating the equation at each one
// (a derivation made of equivalences only is not checked); a candidate is dropped when the value is
// proved or clearly different from zero or the equation has no value there, and kept when the value
// is 0 to every bit computed. A value that is neither declines the whole problem. A factor in front of the
// equation does not change the decision (solve_against_zero.go).
// With free symbols in the equation no such check is possible. The divisors of the equation are then
// written at the candidate, which gives the conditions of the solution (solve_symbol_conditions.go), a sum of
// logarithms or square roots is checked by signs (solve_log_sum.go, solve_square_roots.go), and any other derivation that needs a check is declined. The check never adds a solution: every candidate comes from an exact derivation.

// ErrSolveDeclined reports that the solver has no method for the equation.
var ErrSolveDeclined = errors.New("solve declined")

// SolveResult lists the solutions; Parameters names the integer parameter of a general solution.
//
// Conditions is parallel to Solutions: Conditions[j] says which values of the integer parameter
// belong to Solutions[j], and is empty when all do. "n != 0" excludes a member at which the equation
// is undefined (Ferratica-dh7bu), and "n >= 0" the members that are not real
// (Ferratica-dwbd8). Several conditions are joined by " and ".
type SolveResult struct {
	Solutions  []string
	Parameters []string
	Conditions []string
	// members is parallel to Solutions: a value of the parameter that belongs to the solution.
	members []int64
	// real and realErr are those of a solver that works out the solutions for a real unknown on its own
	// (solve_lambert.go): that list, or the reason why it was not found. isReal says that Solutions is that list.
	real    *SolveResult
	realErr error
	isReal  bool
}

// UseRealSolutions puts the solutions for a real unknown in the place of all solutions, where the solver worked
// them out on its own. It is an error when that solver could not separate them. Any other result stays as it is,
// for Assume to judge its solutions one by one.
func (r *SolveResult) UseRealSolutions() error {
	if r.realErr != nil {
		return r.realErr
	}
	if r.real != nil {
		real := *r.real
		real.isReal = true
		*r = real
	}
	return nil
}

// assumptionWordsOfReals are the words about a symbol that make it a real number.
var assumptionWordsOfReals = map[string]bool{
	"real": true, "positive": true, "negative": true, "nonnegative": true, "nonpositive": true,
	"integer": true,
}

// AssumesRealUnknown reports that the assumptions, as AssumeStatements returned them, make the unknown a real
// number: a word such as "x real", or a comparison of order with the unknown in it.
func AssumesRealUnknown(variable string, assumptions []string) bool {
	variable = strings.TrimSpace(variable)
	for _, statement := range assumptions {
		sides, ops := splitComparisons(statement)
		if len(ops) == 0 {
			fields := strings.Fields(statement)
			if len(fields) == 2 && fields[0] == variable && assumptionWordsOfReals[fields[1]] {
				return true
			}
			continue
		}
		for i, op := range ops {
			if !assumptionIsOrder(op) || i+1 >= len(sides) {
				continue
			}
			for _, side := range sides[i : i+2] {
				if e, err := parseStandaloneExpr(strings.TrimSpace(side)); err == nil && exprContainsSymbol(e, variable) {
					return true
				}
			}
		}
	}
	return false
}

type eqSolver struct {
	param       string
	needsVerify bool
	symbolic    bool // the equation has symbols besides the variable, e and pi
	symbols     []string
	// clearedPole says that a denominator with the unknown in it was cleared. With numbers alone the
	// candidates are then checked like all others; with symbols the divisors are (solve_symbol_conditions.go).
	clearedPole bool
	realSymbols bool                // the solutions hold for real symbols
	known       map[string][]string // conditions of a candidate that its derivation needed
	settled     map[string][]string // the guards that those conditions cover
	also        []ast.Expr          // what a step divided by, beside the divisors of the equation
	conditional bool                // known has conditions that no divisor shows (solveEqualSines)
	// byPower lets polyRoots solve for a power of the unknown first (rootsByPower). It is set for the equation as given only:
	// in the half-tangent form of an equation another method finds shorter solutions when that one is declined.
	byPower bool
	// squareRoots: several square roots were eliminated, and complex candidates are tried with rootsOnTheCut.
	squareRoots bool
	// guards are the subexpressions of the equation that must not vanish for it to be defined:
	// divisors, bases of negative powers, arguments of log, and the cos or sin under tan, sec,
	// cot, csc (and their hyperbolic forms).
	guards []string
	fresh  int
	// guardZeroCache holds the zeros of each guard (nil: the solver declined); see guardZeros.
	guardZeroCache map[string]*SolveResult
}

const solveMaxDepth = 8

// errSolveReducesToZero says that the equation, or one derived from it, became 0 = 0.
var errSolveReducesToZero = fmt.Errorf("%w: the equation holds identically", ErrSolveDeclined)

// solveIntegerNames are the names of the integer parameter of a general solution: the first that
// the equation does not use.
var solveIntegerNames = []string{"n", "k", "m", "N", "K", "M"}

// SolveEquationString solves "lhs = rhs" (or "expr", meaning expr = 0) for variable.
//
// An equation with functions by cases is solved case by case (piecewise_solve.go), and so is one with
// abs, sign, max, min or heaviside that no other method takes.
func SolveEquationString(equation, variable string) (*SolveResult, error) {
	if e, err := casesDifference(equation); err == nil {
		return solveByCases(e, variable)
	}
	return solveOrBySteps(equation, variable, true)
}

// solveEquationRoots is SolveEquationString for a caller with conditions of its own on the symbols: what a
// solution needs of them is not worked out, and an equation whose solutions have to be checked for it is declined.
func solveEquationRoots(equation, variable string) (*SolveResult, error) {
	if e, err := casesDifference(equation); err == nil {
		return solveByCases(e, variable)
	}
	return solveOrBySteps(equation, variable, false)
}

func solveOrBySteps(equation, variable string, symbolConditions bool) (*SolveResult, error) {
	res, err := solveEquationWith(equation, variable, nil, symbolConditions)
	if err != nil {
		bySteps, ok, stepsErr := solveWithSteps(equation, variable)
		var region *solveRegionError
		switch {
		case ok && stepsErr == nil:
			return bySteps, nil
		case errors.As(stepsErr, &region):
			return nil, stepsErr
		}
		// Lambert's function (solve_lambert.go), for an equation that no other method takes.
		if errors.Is(err, ErrSolveDeclined) && !errors.Is(err, errSolveReducesToZero) {
			if byLambert, lambertErr := solveLambertEquation(equation, variable); lambertErr == nil {
				return byLambert, nil
			} else if !errors.Is(lambertErr, errNotLambert) {
				return nil, lambertErr
			}
		}
	}
	return res, err
}

// solveEquationGuarded is SolveEquationString for an equation that holds only where the
// expressions guards, in variable alone, do not vanish: they are treated like its own divisors.
func solveEquationGuarded(equation, variable string, guards []string) (*SolveResult, error) {
	return solveEquationWith(equation, variable, guards, false)
}

func solveEquationWith(equation, variable string, guards []string, statesConditions bool) (*SolveResult, error) {
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		return nil, err
	}
	left, err := parseStandaloneExpr(lhs)
	if err != nil {
		return nil, err
	}
	right, err := parseStandaloneExpr(rhs)
	if err != nil {
		return nil, err
	}
	f := ast.Expr(ast.NewSub(left, right))
	if !containsVariable(f, variable) {
		return nil, fmt.Errorf("%w: the equation does not contain %s", ErrSolveDeclined, variable)
	}
	symbols := map[string]bool{}
	collectSymbolNames(f, symbols)
	s := &eqSolver{known: map[string][]string{}, settled: map[string][]string{}}
	for _, name := range solveIntegerNames {
		if !symbols[name] {
			s.param = name
			break
		}
	}
	if s.param == "" {
		return nil, fmt.Errorf("%w: no free name for the integer parameter", ErrSolveDeclined)
	}
	s.guards = append(equationGuards(f, variable), guards...)
	for _, name := range sortedKeys(symbols) {
		if name != variable && name != "e" && name != "pi" {
			s.symbolic = true
			s.symbols = append(s.symbols, name)
		}
	}
	if s.symbolic {
		if at, holds := holdsForEveryUnknownAt(f, variable); holds {
			return nil, fmt.Errorf("%w: the equation holds for every %s at some real values of its symbols (%s), and a solution by cases is not supported", ErrSolveDeclined, variable, at)
		}
	}
	candidates, err := s.solve(f, variable, 0)
	if errors.Is(err, errSolveReducesToZero) {
		// The solver's field reads sqrt(x^2) as x, and squaring loses the sign, so the reduction is
		// checked on the equation as given (Ferratica-alaln).
		at, fails := identityFailsAt(f, variable)
		if !fails && radicalsMayCollapse(f, variable) {
			return nil, fmt.Errorf("%w: the equation reduces to 0 = 0 only up to the branch of a radical, and where it holds was not determined", ErrSolveDeclined)
		}
		if fails {
			return nil, fmt.Errorf("%w: the equation reduces to 0 = 0 but is false at %s = %g, and a solution set that is a region is not supported", ErrSolveDeclined, variable, at)
		}
	}
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{}
	var unique []string
	for _, c := range candidates {
		if strings.Contains(c, "RootOf(") {
			// RootOf(P, k) is a number (root_number.go) for a polynomial with rational coefficients of a bounded degree.
			if e, err := parseStandaloneExpr(c); err != nil || !readableRootNumbers(e) {
				return nil, fmt.Errorf("%w: a solution has no closed form (%s)", ErrSolveDeclined, c)
			}
		}
		if !seen[c] {
			seen[c] = true
			unique = append(unique, c)
		}
	}

	res := &SolveResult{Solutions: []string{}, Parameters: []string{}, Conditions: []string{}}
	fText := "(" + lhs + ") - (" + rhs + ")"
	s.needsVerify = s.needsVerify || s.clearedPole && !s.symbolic
	for _, c := range unique {
		families := []solveFamily{{text: c}}
		var needed []string
		if s.symbolic {
			if s.needsVerify || len(guards) > 0 || !statesConditions && (s.clearedPole || s.realSymbols || s.conditional) {
				return nil, fmt.Errorf("%w: the candidates cannot be checked with free symbols in the equation", ErrSolveDeclined)
			}
		}
		if s.symbolic && statesConditions {
			divisors, err := solveDivisors(f, s.guards, s.settled[c], variable)
			if err != nil {
				return nil, err
			}
			var signs *solveSigns
			if s.realSymbols {
				signs = newSolveSigns()
			}
			own, keep, err := symbolConditions(append(divisors, s.also...), variable, c, signs)
			if err != nil {
				return nil, err
			}
			if !keep {
				continue
			}
			needed = slices.Clone(s.known[c])
			for _, condition := range own {
				if !slices.Contains(needed, condition) {
					needed = append(needed, condition)
				}
			}
			if s.clearedPole {
				families[0].text = flipNegativeQuotient(c)
			}
		} else if !s.symbolic && s.needsVerify || len(guards) > 0 {
			// A family may lose members, or split into residue classes (Ferratica-dh7bu).
			if families, err = s.verifyFamilies(fText, variable, c); err != nil {
				return nil, err
			}
		}
		for _, f := range families {
			if f, err = s.restrictToRealMembers(f); err != nil {
				return nil, err
			}
			res.members = append(res.members, f.firstMember())
			res.Solutions = append(res.Solutions, f.text)
			res.Conditions = append(res.Conditions, joinConditions(f.condition(s.param), strings.Join(needed, " and ")))
		}
	}
	for _, c := range res.Solutions {
		names := map[string]bool{}
		if parsed, err := parseStandaloneExpr(c); err == nil {
			collectSymbolNames(parsed, names)
		}
		if names[s.param] {
			res.Parameters = []string{s.param}
		}
	}
	return res, nil
}

// equationGuards lists the subexpressions containing the variable that must be nonzero wherever
// the equation is defined (see eqSolver.guards).
func equationGuards(f ast.Expr, variable string) []string {
	seen := map[string]bool{}
	var out []string
	add := func(e ast.Expr) {
		if !containsVariable(e, variable) {
			return
		}
		if text := ast.Format(e); !seen[text] {
			seen[text] = true
			out = append(out, text)
		}
	}
	negative := func(e ast.Expr) bool {
		p, err := spFromAST(e, newSpGens(), false)
		if err != nil || len(p.terms) != 1 || p.terms[""] == nil {
			return false
		}
		return p.terms[""].Sign() < 0
	}
	mapExprAST(f, func(n ast.Expr) ast.Expr {
		switch node := n.(type) {
		case *ast.BinaryExpr:
			switch {
			case node.Op == ast.BinaryDiv:
				add(node.Right)
			case node.Op == ast.BinaryPow && negative(node.Right):
				add(node.Left)
			}
		case *ast.CallExpr:
			if len(node.Args) != 1 {
				break
			}
			switch node.Callee.Name {
			case "log", "ln":
				add(node.Args[0])
			case "tan", "sec":
				add(ast.NewCall("cos", node.Args[0]))
			case "cot", "csc":
				add(ast.NewCall("sin", node.Args[0]))
			case "tanh", "sech":
				add(ast.NewCall("cosh", node.Args[0]))
			case "coth", "csch":
				add(ast.NewCall("sinh", node.Args[0]))
			}
		}
		return n
	})
	return out
}

// splitEquation splits at the single top-level "=".
func splitEquation(equation string) (lhs, rhs string, err error) {
	depth, at := 0, -1
	for i, r := range equation {
		switch r {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '=':
			if depth == 0 {
				if at >= 0 {
					return "", "", fmt.Errorf("more than one = in %q", equation)
				}
				at = i
			}
		}
	}
	if at < 0 {
		return equation, "0", nil
	}
	lhs, rhs = strings.TrimSpace(equation[:at]), strings.TrimSpace(equation[at+1:])
	if lhs == "" || rhs == "" {
		return "", "", fmt.Errorf("an equation needs both sides: %q", equation)
	}
	return lhs, rhs, nil
}

// EquationSides splits an equation at each "=" outside parentheses. Inside them it belongs to a condition,
// as in piecewise(0, x = 1, x) = 2, or to a sign such as <=.
func EquationSides(equation string) []string {
	var sides []string
	depth, from := 0, 0
	for i, r := range equation {
		switch r {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '=':
			if depth <= 0 {
				sides = append(sides, equation[from:i])
				from = i + 1
			}
		}
	}
	return append(sides, equation[from:])
}

// verifyCandidate evaluates the equation at a candidate, at the given values of the parameter.
//
// A family is dropped or kept only when all members sampled agree; otherwise it declines (Ferratica-38a4b).
// The samples are evidence, not proof (CLAUDE.md section 7): the exact condition on the parameter is
// the open part of that bead.
//
// A guard that vanishes at every sample drops the candidate. One that vanishes at some samples
// and not at others declines: the members at which it vanishes were not excluded exactly
// (excludeGuardZeros), and neither dropping the family nor keeping it whole would be right
// (Ferratica-dh7bu).
func (s *eqSolver) verifyCandidate(fText, variable, candidate string, samples, far []float64) (bool, error) {
	// The candidate itself must have a value, or "no value" below would not mean a pole.
	if own, err := NewAnswerEvaluator(candidate, ""); err != nil {
		return false, fmt.Errorf("%w: candidate %s cannot be evaluated: %v", ErrSolveDeclined, candidate, err)
	} else if v := own.Eval(map[string]complex128{s.param: 0}); v.Err != "" {
		return false, fmt.Errorf("%w: candidate %s cannot be evaluated: %s", ErrSolveDeclined, candidate, v.Err)
	}
	// A point where a divisor vanishes is not a solution, even if the equation has a limit there
	// (sin(x)^2/sin(x) at x = pi). The equation itself cannot show this: with pi known to 256
	// bits, sin(pi) is 1e-77 and the quotient evaluates.
	for _, guard := range s.guards {
		text, err := SubsExprString(guard, map[string]string{variable: candidate})
		if err != nil {
			return false, err
		}
		gev, err := NewAnswerEvaluator(text, "")
		if err != nil {
			return false, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
		}
		vanished := 0
		for _, n := range samples {
			point := map[string]complex128{s.param: complex(n, 0)}
			v := gev.Eval(point)
			if v.Err != "" {
				vanished++
				continue
			}
			switch solveAgainstZero(text, point, v) {
			case zeroHolds, zeroNoValue:
				vanished++
			case zeroOpen:
				return false, fmt.Errorf("%w: at candidate %s the divisor %s is %s, neither zero nor clearly nonzero", ErrSolveDeclined, candidate, guard, v.sizeText())
			}
		}
		switch {
		case vanished == len(samples):
			return false, nil
		case vanished > 0:
			return false, fmt.Errorf("%w: the divisor %s vanishes at some members of the family %s, and they could not be excluded exactly", ErrSolveDeclined, guard, candidate)
		}
	}
	if !s.needsVerify {
		return true, nil // the derivation is made of equivalences, and only the guards were open
	}
	substituted, err := SubsExprString(fText, map[string]string{variable: candidate})
	if err != nil {
		return false, err
	}
	if s.squareRoots {
		substituted = rootsOnTheCut(substituted)
	}
	ev, err := NewAnswerEvaluator(substituted, "")
	if err != nil {
		return false, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	// The derivation may add members (squaring) and may restrict a family: (pi/4+n*pi)^2 solves
	// tan(sqrt(x)) = 1 only for n >= 0. So the members far out are sampled too.
	held, failed := 0, 0
	if !strings.Contains(candidate, s.param) && len(samples) > 0 {
		samples, far = samples[:1], nil // one solution and no family
	}
	for j, n := range append(append([]float64(nil), samples...), far...) {
		point := map[string]complex128{s.param: complex(n, 0)}
		v := ev.Eval(point)
		if v.Err != "" {
			if (cdUndefined{v.Err}).valueUndefined() {
				failed++ // no value there (a pole of the equation): not a solution
				continue
			}
			if j >= len(samples) {
				continue
			}
			// The evaluator also refuses functions it cannot evaluate, and its float64 fallback
			// refuses points where only a DERIVATIVE is singular (arcsin(1) is pi/2, a branch point
			// with a finite value). Neither says the equation fails there, so the candidate is not dropped
			// (Ferratica-lwyy8).
			return false, fmt.Errorf("%w: the equation cannot be evaluated at candidate %s (%s)", ErrSolveDeclined, candidate, v.Err)
		}
		switch solveAgainstZero(substituted, point, v) {
		case zeroFails, zeroNoValue:
			failed++
		case zeroHolds:
			held++
		default:
			if j < len(samples) {
				return false, fmt.Errorf("%w: candidate %s has residual %s, neither zero nor clearly nonzero", ErrSolveDeclined, candidate, v.sizeText())
			}
		}
	}
	if held > 0 && failed > 0 {
		return false, fmt.Errorf("%w: only some members of the family %s are solutions, and which integers %s they belong to was not determined", ErrSolveDeclined, candidate, s.param)
	}
	return failed == 0, nil
}

func (s *eqSolver) freshSymbol(prefix string) string {
	s.fresh++
	return fmt.Sprintf("%s%d", prefix, s.fresh)
}

// normalizeForSolve rewrites the x-dependent parts into the kernels the solver inverts.
func normalizeForSolve(f ast.Expr, x string) ast.Expr {
	rat := func(a, b int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(a, b)) }
	f = mapExprAST(f, func(n ast.Expr) ast.Expr {
		if !containsVariable(n, x) {
			return n
		}
		switch e := n.(type) {
		case *ast.CallExpr:
			if len(e.Args) != 1 {
				return n
			}
			u := e.Args[0]
			switch e.Callee.Name {
			case "sqrt":
				return ast.NewPower(u, rat(1, 2))
			// cot stays a kernel of its own: as 1/tan(u) it would have no zeros, and cot(u) = 0
			// where cos(u) = 0 (Ferratica-dh7bu).
			case "sec":
				return ast.NewDiv(rat(1, 1), ast.NewCall("cos", u))
			case "csc":
				return ast.NewDiv(rat(1, 1), ast.NewCall("sin", u))
			case "sinh", "cosh", "tanh", "coth", "sech", "csch":
				r, _ := hyperbolicAsExponentials(e)
				return r
			case "ln":
				return ast.NewCall("log", u)
			}
		case *ast.BinaryExpr:
			if e.Op == ast.BinaryPow && containsVariable(e.Right, x) && !containsVariable(e.Left, x) {
				if sym, ok := e.Left.(*ast.Symbol); ok && sym.Name == "e" {
					return ast.NewCall("exp", e.Right)
				}
				return ast.NewCall("exp", ast.NewMul(e.Right, ast.NewCall("log", e.Left)))
			}
		}
		return n
	})
	return f
}

// solveLeaf sends constants to coefficient generators, x to its generator and every other
// x-dependent non-arithmetic node to a kernel generator.
func solveLeaf(g *spGens, x string, kernels map[int]ast.Expr, xGen *int) spLeaf {
	return func(e ast.Expr) (*spPoly, bool, error) {
		if !containsVariable(e, x) {
			p, err := spFromAST(e, g, true)
			return p, true, err
		}
		kernel := false
		switch n := e.(type) {
		case *ast.Symbol:
			gi, err := g.intern(x, false, true)
			if err != nil {
				return nil, true, err
			}
			*xGen = gi
			return spGen(gi), true, nil
		case *ast.CallExpr:
			kernel = true
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow {
				_, small := spSmallInteger(n.Right)
				kernel = !small
			}
		}
		if !kernel {
			return nil, false, nil
		}
		gi, err := g.intern("\x00kernel:"+ast.Format(e), false, false)
		if err != nil {
			return nil, true, err
		}
		kernels[gi] = e
		return spGen(gi), true, nil
	}
}

// identitySamplePoints reach far out: sqrt((x+10)^2) = x+10 fails only for x < -10.
var identitySamplePoints = []float64{-2.17, -0.43, 0.29, 1.37, -7.31, 6.53, -23.9, 31.7, -211.3, 307.1, -5003.7, 7019.3, -1.3e6, 1.7e6}

// identityFailsAt looks for a real point where f is defined and not 0.
func identityFailsAt(f ast.Expr, x string) (at float64, fails bool) {
	ev, err := NewAnswerEvaluator(ast.Format(f), "")
	if err != nil {
		return 0, false
	}
	names := map[string]bool{}
	collectSymbolNames(f, names)
	for _, at := range identitySamplePoints {
		point, k := map[string]complex128{}, 0
		for _, name := range sortedKeys(names) {
			if name != "e" && name != "pi" && name != "i" {
				k++
				point[name] = complex(0.61+0.37*float64(k), 0)
			}
		}
		point[x] = complex(at, 0)
		v := ev.Eval(point)
		if v.Err != "" {
			continue
		}
		if solveAgainstZero(ast.Format(f), point, v) == zeroFails {
			return at, true
		}
	}
	return 0, false
}

// solve returns the candidate solutions of f = 0 in x.
func (s *eqSolver) solve(f ast.Expr, x string, depth int) ([]string, error) {
	if depth > solveMaxDepth {
		return nil, fmt.Errorf("%w: the kernels nest too deeply", ErrSolveDeclined)
	}
	f = normalizeForSolve(f, x)
	g := newSpGens()
	kernels := map[int]ast.Expr{}
	xGen := -1
	frac, err := spFractionFromAST(f, solveLeaf(g, x, kernels, &xGen))
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
	}
	num := frac.num
	if gi, ok := g.index["i"]; ok {
		num = num.reduceImaginaryUnit(gi)
	}
	if num.isZero() {
		return nil, errSolveReducesToZero
	}
	dependent := func(p *spPoly) (hasX bool, ks []int) {
		seen := map[int]bool{}
		for k := range p.terms {
			idx, _ := spKeyPairs(k)
			for _, gi := range idx {
				if gi == xGen {
					hasX = true
				} else if _, ok := kernels[gi]; ok && !seen[gi] {
					seen[gi] = true
					ks = append(ks, gi)
				}
			}
		}
		sort.Ints(ks)
		return hasX, ks
	}
	// The denominator as written decides whether a root of the numerator may be a pole; it is
	// read before the cancellation below, which can remove it altogether ((x^2-1)/(x-1) = 2 has
	// no solution, although x + 1 = 2 has x = 1).
	if denX, denK := dependent(frac.den); denX || len(denK) > 0 {
		s.clearedPole = true
	}
	// Lowest terms: a common factor of numerator and denominator contributes no solution, only
	// poles (the half-tangent substitution always leaves a power of 1 + w^2).
	num, frac.den = spCancelCommonFactor(num, frac.den, g)
	hasX, ks := dependent(num)
	s.byPower = depth == 0
	switch {
	case !hasX && len(ks) == 0:
		return nil, nil // a nonzero constant: no solution
	case hasX && len(ks) == 0:
		return s.polyRoots(num, xGen, g)
	case !hasX && len(ks) == 1 && !(s.symbolic && spIsLogarithm(kernels[ks[0]])):
		roots, err := s.polyRoots(num, ks[0], g)
		if err != nil {
			return nil, err
		}
		var out []string
		for _, r := range roots {
			var known, settled []string
			if value, err := parseStandaloneExpr(r); s.symbolic && depth == 0 && err == nil {
				key := ast.Format(kernels[ks[0]])
				never := "" // where tan(u) has a value, cos(u) is not 0, and likewise for cot(u) and sin(u)
				if call, ok := kernels[ks[0]].(*ast.CallExpr); ok {
					if divisor := map[string]string{"tan": "cos", "cot": "sin"}[call.Callee.Name]; divisor != "" {
						never = ast.Format(ast.NewCall(divisor, call.Args...))
					}
				}
				conditions, guards, keep, err := s.kernelConditions(func(n ast.Expr) ast.Expr {
					if ast.Format(n) == never {
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					}
					if ast.Format(n) == key {
						return value
					}
					return n
				}, x)
				switch {
				case err != nil: // the guards are tried at the solutions
				case !keep:
					continue
				default:
					known, settled = conditions, guards
				}
			}
			inner, values, err := s.invert(kernels[ks[0]], r, x)
			if err != nil {
				return nil, err
			}
			for _, v := range values {
				sols, err := s.solveEqual(inner, v, x, depth)
				if err != nil {
					return nil, err
				}
				for _, sol := range sols {
					s.known[sol], s.settled[sol] = known, settled
				}
				out = append(out, sols...)
			}
		}
		return out, nil
	}
	if !hasX {
		if solutions, handled, err := s.solveLogSum(num, g, ks, kernels, x, depth); handled {
			return solutions, err
		}
	}
	if solutions, handled, err := s.solveSquareRoots(f, x, ks, kernels, depth); handled {
		return solutions, err
	}
	return s.reduceOrEqualSines(f, x, hasX, num, g, ks, kernels, depth)
}

// spCancelCommonFactor divides num and den by their gcd. The gcd is a candidate until both exact
// divisions succeed (Brown 1971, Sec 4.3); on any failure the fraction is returned unchanged,
// which is still correct, because uncancelled poles are removed by verification.
func spCancelCommonFactor(num, den *spPoly, g *spGens) (*spPoly, *spPoly) {
	if len(den.terms) <= 1 && den.terms[""] != nil {
		return num, den
	}
	// The generators include kernels such as sin(x), whose names are not variable names: the
	// gcd is computed on placeholders, one per generator.
	n, d := spPlaceholderPolyMV(num), spPlaceholderPolyMV(den)
	gcd := PolyMVGCD(n, d)
	if gcd == nil || gcd.IsZero() || gcd.IsConstant() {
		return num, den
	}
	nq, err := PolyMVExactDiv(n, gcd)
	if err != nil {
		return num, den
	}
	dq, err := PolyMVExactDiv(d, gcd)
	if err != nil {
		return num, den
	}
	newNum, ok1 := spFromPlaceholders(nq, g)
	newDen, ok2 := spFromPlaceholders(dq, g)
	if !ok1 || !ok2 {
		return num, den
	}
	return newNum, newDen
}

// spPlaceholderPrefix names the variables of spPlaceholderPolyMV.
const spPlaceholderPrefix = "solveGenerator"

// spPlaceholderPolyMV is p with one placeholder variable per generator.
func spPlaceholderPolyMV(p *spPoly) *PolyMV {
	d := make(densePoly, len(p.terms))
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		m := make(map[string]int, len(idx))
		for j, gi := range idx {
			m[spPlaceholderPrefix+strconv.Itoa(gi)] = exp[j]
		}
		d[encodeMonomial(m)] = new(big.Rat).SetFrac(c, p.den)
	}
	if len(d) == 0 {
		return NewPolyConst(new(big.Rat))
	}
	return densePolyToPolyMV(d)
}

// spFromPlaceholders inverts spPlaceholderPolyMV.
func spFromPlaceholders(p *PolyMV, g *spGens) (*spPoly, bool) {
	out := spZero()
	for key, c := range polyMVToDense(p) {
		term := spConst(c)
		for name, e := range decodeMonomial(key) {
			gi, err := strconv.Atoi(strings.TrimPrefix(name, spPlaceholderPrefix))
			if err != nil || !strings.HasPrefix(name, spPlaceholderPrefix) || gi < 0 || gi >= len(g.names) {
				return nil, false
			}
			f, err := spGen(gi).pow(e)
			if err != nil {
				return nil, false
			}
			if term, err = term.mul(f); err != nil {
				return nil, false
			}
		}
		out = out.add(term, 1)
	}
	return out, true
}

// solveEqual solves inner = value, value being free of x.
func (s *eqSolver) solveEqual(inner ast.Expr, value, x string, depth int) ([]string, error) {
	v, err := parseStandaloneExpr(value)
	if err != nil {
		return nil, fmt.Errorf("%w: unreadable intermediate value %q", ErrSolveDeclined, value)
	}
	return s.solve(ast.NewSub(inner, v), x, depth+1)
}

// polyRoots returns the roots of the polynomial p in the generator gi; the other generators of p
// are coefficients.
func (s *eqSolver) polyRoots(p *spPoly, gi int, g *spGens) ([]string, error) {
	coeffs, deg := spCoefficientsIn(p, gi)
	rational := true
	for _, c := range coeffs {
		for k := range c.terms {
			if k != "" {
				rational = false
			}
		}
	}
	switch {
	case deg == 0:
		return nil, nil
	case rational:
		rats := make([]*big.Rat, deg+1)
		for d := range rats {
			rats[d] = new(big.Rat)
			if c := coeffs[d]; c != nil && !c.isZero() {
				rats[d].SetFrac(c.terms[""], c.den)
			}
		}
		lead := new(big.Rat).Set(rats[deg])
		for d := range rats {
			rats[d].Quo(rats[d], lead)
		}
		poly := buildPolyOverFieldFromRatCoeffs(rats, "x")
		roots, err := solveExtractRoots(poly)
		if err != nil {
			return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
		}
		// Completeness: the distinct roots number deg p - deg gcd(p, p').
		distinct := deg
		if dp, err := poly.Differentiate(); err != nil {
			return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
		} else if common, err := PolyGCD(poly, dp); err != nil {
			return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
		} else if common != nil && common.Degree() > 0 {
			distinct -= common.Degree()
		}
		if len(roots) != distinct {
			return nil, fmt.Errorf("%w: found %d of the %d distinct roots", ErrSolveDeclined, len(roots), distinct)
		}
		if slices.ContainsFunc(roots, func(r solveRoot) bool { return strings.Contains(r.display, "RootOf(") }) {
			if out, ok := s.rootsByPower(p, gi, g); ok && !slices.ContainsFunc(out, func(r string) bool { return strings.Contains(r, "RootOf(") }) {
				return out, nil
			}
		}
		out := make([]string, len(roots))
		for j, r := range roots {
			out[j] = r.display
		}
		return out, nil
	case deg <= 2:
		return quadraticRoots(coeffs, deg, g)
	}
	// Higher degree with symbolic coefficients: split into factors first. The factorization is an
	// identity in the generators as indeterminates, which is all that is needed here.
	// Before that the power of the unknown is taken out, and a quadratic that is proved irreducible is solved as it is.
	var out []string
	if rest, zero := spWithoutPowerOf(p, gi); zero {
		out = append(out, "0")
		p = rest
		if coeffs, deg = spCoefficientsIn(p, gi); deg == 0 {
			return out, nil
		}
	}
	if deg <= 2 {
		if primitive, ok := provedIrreducibleQuadratic(p, gi, g); ok {
			coeffs, deg = spCoefficientsIn(primitive, gi)
			roots, err := quadraticRoots(coeffs, deg, g)
			return append(out, roots...), err
		}
	}
	_, factors, err := spFactorize(p, g)
	if err != nil {
		return nil, fmt.Errorf("%w: degree %d with symbolic coefficients: %v", ErrSolveDeclined, deg, err)
	}
	for _, fac := range factors {
		_, d := spCoefficientsIn(fac.poly, gi)
		if d == 0 {
			continue
		}
		if d > 2 && !spOnlyGenerator(fac.poly, gi) {
			if roots, ok := s.rootsByPower(fac.poly, gi, g); ok {
				out = append(out, roots...)
				continue
			}
			return nil, fmt.Errorf("%w: an irreducible factor of degree %d with symbolic coefficients", ErrSolveDeclined, d)
		}
		roots, err := s.polyRoots(fac.poly, gi, g)
		if err != nil {
			return nil, err
		}
		out = append(out, roots...)
	}
	return out, nil
}

func spOnlyGenerator(p *spPoly, gi int) bool {
	for k := range p.terms {
		idx, _ := spKeyPairs(k)
		for _, j := range idx {
			if j != gi {
				return false
			}
		}
	}
	return true
}

// spCoefficientsIn splits p by the powers of the generator gi.
func spCoefficientsIn(p *spPoly, gi int) (map[int]*spPoly, int) {
	coeffs := map[int]*spPoly{}
	deg := 0
	for k, c := range p.terms {
		idx, exp := spKeyPairs(k)
		d := 0
		for j := range idx {
			if idx[j] == gi {
				d, exp[j] = exp[j], 0
			}
		}
		if coeffs[d] == nil {
			coeffs[d] = &spPoly{terms: map[string]*big.Int{}, den: new(big.Int).Set(p.den)}
		}
		coeffs[d].terms[spKey(idx, exp)] = new(big.Int).Set(c)
		if d > deg {
			deg = d
		}
	}
	return coeffs, deg
}

// quadraticRoots solves a polynomial of degree 1 or 2 with any coefficients.
func quadraticRoots(coeffs map[int]*spPoly, deg int, g *spGens) ([]string, error) {
	get := func(d int) *spPoly {
		if c := coeffs[d]; c != nil {
			return c
		}
		return spZero()
	}
	quotient := func(n, d *spPoly) (string, error) {
		inv, err := spReciprocal(d, g, true)
		if err != nil {
			return "", err
		}
		q, err := n.mul(inv)
		if err != nil {
			return "", err
		}
		if gi, ok := g.index["i"]; ok {
			q = q.reduceImaginaryUnit(gi)
		}
		text, _ := q.format(g)
		return text, nil
	}
	if deg == 1 {
		root, err := quotient(get(0).neg(), get(1))
		if err != nil {
			return nil, err
		}
		return []string{root}, nil
	}
	a, b, c := get(2), get(1), get(0)
	b2, err := b.mul(b)
	if err != nil {
		return nil, err
	}
	ac, err := a.mul(c)
	if err != nil {
		return nil, err
	}
	four := spConst(big.NewRat(4, 1))
	ac4, _ := ac.mul(four)
	disc := b2.add(ac4, -1)
	if gi, ok := g.index["i"]; ok {
		disc = disc.reduceImaginaryUnit(gi)
	}
	twoA, _ := a.mul(spConst(big.NewRat(2, 1)))
	if disc.isZero() {
		root, err := quotient(b.neg(), twoA)
		if err != nil {
			return nil, err
		}
		return []string{root}, nil
	}
	minusB, _ := b.neg().format(g)
	discText, _ := disc.format(g)
	denText, _ := twoA.format(g)
	return []string{
		"(" + minusB + " + sqrt(" + discText + "))/(" + denText + ")",
		"(" + minusB + " - sqrt(" + discText + "))/(" + denText + ")",
	}, nil
}

// Exact values of the inverse circular functions at rational arguments. By Niven's theorem the
// rational values of sin and cos at rational multiples of pi are 0, ±1/2, ±1, and those of tan are
// 0, ±1, so these tables are complete: any other rational argument stays as arcsin(r) etc.
var (
	exactArcsin = map[string]string{"0": "0", "1/2": "pi/6", "-1/2": "-pi/6", "1": "pi/2", "-1": "-pi/2"}
	exactArccos = map[string]string{"1": "0", "1/2": "pi/3", "0": "pi/2", "-1/2": "2*pi/3", "-1": "pi"}
	exactArctan = map[string]string{"0": "0", "1": "pi/4", "-1": "-pi/4"}
)

func inverseCircular(name string, table map[string]string, r string) string {
	if q, ok := new(big.Rat).SetString(strings.ReplaceAll(r, " ", "")); ok {
		if v, ok := table[q.RatString()]; ok {
			return v
		}
	}
	return name + "(" + r + ")"
}

// Exact zero decisions (Ferratica-lwyy8).
//
// constantVanishes and cosineVanishes choose between branches of the solution set: a wrong "zero"
// drops a solution or returns a value that is none. So "zero" is always a proof, and a number
// that is merely small is never one: atan(x) = pi/2 - 1/10^26 has the solution
// tan(pi/2 - 1/10^26), and acos(x) = 1/10^26 does not have the solution 1.
//
//   - Zero is proved by expansion: the expression is a polynomial in its symbols and kernels
//     (spFromAST), with i^2 = -1, and every coefficient cancels.
//   - Nonzero is proved in two ways. A nonzero polynomial in symbols alone is not zero: pi is
//     transcendental over Q(i) (Lindemann), and free symbols take generic values, as everywhere
//     in this file. Otherwise the value is proved or clearly different from zero (the decision
//     verifyCandidate uses).
//   - An expression with kernels that is 0 to every bit computed, and not by expansion, is neither,
//     and the equation is declined.

// solveConstantPoly expands a constant expression. symbolsOnly reports that every generator is a
// plain symbol (pi, i, a parameter), so that a nonzero polynomial is a nonzero number. It is
// false when both e and pi occur: their algebraic independence is not known.
func solveConstantPoly(text string) (p *spPoly, g *spGens, symbolsOnly bool, err error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, nil, false, err
	}
	parsed = mapExprAST(parsed, solveGaussianRationalForm)
	g = newSpGens()
	p, err = spFromAST(parsed, g, true)
	if err != nil {
		return nil, nil, false, err
	}
	if gi, ok := g.index["i"]; ok {
		p = p.reduceImaginaryUnit(gi)
	}
	symbolsOnly = true
	for j, name := range g.names {
		if g.inverse[j] || !solveIsIdentifier(name) {
			symbolsOnly = false
		}
	}
	if _, hasE := g.index["e"]; hasE {
		if _, hasPi := g.index["pi"]; hasPi {
			symbolsOnly = false
		}
	}
	return p, g, symbolsOnly, nil
}

// solveGaussianRationalForm rewrites two subexpressions that spFromAST would keep as opaque
// generators into Q(i), where the expansion decides them. Both are identities:
//
//   - sqrt(q) for a rational q whose absolute value is a rational square s^2: the principal
//     value is s for q >= 0 and s*i for q < 0.
//   - u/(a + b*i) with a, b rational and b != 0: u*(a - b*i)/(a^2 + b^2).
func solveGaussianRationalForm(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee.Name != "sqrt" || len(n.Args) != 1 {
			break
		}
		q, ok := solveGaussianRational(n.Args[0])
		if !ok || q[1].Sign() != 0 {
			break
		}
		abs := new(big.Rat).Abs(q[0])
		num, den := new(big.Int).Sqrt(abs.Num()), new(big.Int).Sqrt(abs.Denom())
		root := new(big.Rat).SetFrac(num, den)
		if new(big.Rat).Mul(root, root).Cmp(abs) != 0 {
			break
		}
		text := "(" + root.RatString() + ")"
		if q[0].Sign() < 0 {
			text += "*i"
		}
		if out, err := parseStandaloneExpr(text); err == nil {
			return out
		}
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryDiv {
			break
		}
		q, ok := solveGaussianRational(n.Right)
		if !ok || q[1].Sign() == 0 {
			break
		}
		norm := new(big.Rat).Add(new(big.Rat).Mul(q[0], q[0]), new(big.Rat).Mul(q[1], q[1]))
		re := new(big.Rat).Quo(q[0], norm)
		im := new(big.Rat).Quo(new(big.Rat).Neg(q[1]), norm)
		if out, err := parseStandaloneExpr("(" + re.RatString() + ") + (" + im.RatString() + ")*i"); err == nil {
			return ast.NewMul(n.Left, out)
		}
	}
	return e
}

// solveGaussianRational reads e as a + b*i with a and b rational.
func solveGaussianRational(e ast.Expr) ([2]*big.Rat, bool) {
	out := [2]*big.Rat{new(big.Rat), new(big.Rat)}
	g := newSpGens()
	p, err := spFromAST(e, g, true)
	if err != nil {
		return out, false
	}
	gi, hasI := g.index["i"]
	if len(g.names) > 1 || (len(g.names) == 1 && !hasI) {
		return out, false
	}
	if !hasI {
		gi = -1
	} else {
		p = p.reduceImaginaryUnit(gi)
	}
	coeffs, deg := spCoefficientsIn(p, gi)
	if deg > 1 {
		return out, false
	}
	for d, c := range coeffs {
		if v := c.terms[""]; v != nil {
			out[d] = new(big.Rat).SetFrac(v, c.den)
		}
	}
	return out, true
}

func solveIsIdentifier(name string) bool {
	for j, r := range name {
		letter := r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')
		if !letter && (j == 0 || r < '0' || r > '9') {
			return false
		}
	}
	return name != ""
}

// solveClearlyNonzero reads the value of a constant expression that expansion could not
// decide. An expression the evaluator cannot read (free symbols) is generically nonzero.
func solveClearlyNonzero(text string) error {
	ev, err := NewAnswerEvaluator(text, "")
	if err != nil {
		return nil
	}
	v := ev.Eval(map[string]complex128{})
	if v.Err != "" {
		return nil
	}
	if verdict := solveAgainstZero(text, nil, v); verdict == zeroHolds || verdict == zeroOpen {
		return fmt.Errorf("%w: %s is %s, not proved zero and not clearly nonzero", ErrSolveDeclined, text, v.sizeText())
	}
	return nil
}

// constantVanishes decides whether a constant expression is zero (see above).
func (s *eqSolver) constantVanishes(text string) (bool, error) {
	if p, _, symbolsOnly, err := solveConstantPoly(text); err == nil {
		if p.isZero() {
			return true, nil
		}
		if symbolsOnly {
			return false, nil
		}
	}
	return false, solveClearlyNonzero(text)
}

// cosineVanishes decides whether cos(r) = 0, that is whether r = (k + 1/2)*pi for an integer k.
// For r = c*pi with c rational that is read off c. Any other polynomial in symbols alone differs
// from every (k + 1/2)*pi by a nonzero polynomial, so cos(r) is not zero.
func (s *eqSolver) cosineVanishes(r string) (bool, error) {
	if p, g, symbolsOnly, err := solveConstantPoly(r); err == nil {
		if gi, ok := g.index["pi"]; ok && spOnlyGenerator(p, gi) {
			coeffs, deg := spCoefficientsIn(p, gi)
			if deg == 1 && len(coeffs) == 1 {
				c := new(big.Rat).SetFrac(coeffs[1].terms[spKey(nil, nil)], coeffs[1].den)
				c.Sub(c, big.NewRat(1, 2))
				return c.IsInt(), nil
			}
		}
		if symbolsOnly {
			return false, nil
		}
	}
	return false, solveClearlyNonzero("cos(" + r + ")")
}

// tangentOmits reports that r is one of the two values tan never takes. With w = exp(2*i*u),
// tan(u) = -i*(w - 1)/(w + 1): tan(u) = i forces w = 0 and tan(u) = -i forces w - 1 = w + 1, so
// tan(u) = r has no solution exactly when r^2 + 1 = 0.
func (s *eqSolver) tangentOmits(r string) (bool, error) {
	return s.constantVanishes("(" + r + ")^2 + 1")
}

// singlePeriod declines a value that already carries the integer parameter when a further period
// is about to be added to it (see invert).
func (s *eqSolver) singlePeriod(value string) error {
	if parsed, err := parseStandaloneExpr(value); err != nil || containsVariable(parsed, s.param) {
		return fmt.Errorf("%w: nested periodic functions need more than one integer parameter", ErrSolveDeclined)
	}
	return nil
}

// invert solves kernel = r for the kernel's argument: it returns that argument and the values it
// may take.
func (s *eqSolver) invert(kernel ast.Expr, r, x string) (ast.Expr, []string, error) {
	n := s.param
	period := func(base, step string) string { return base + " + " + step + "*" + n }
	// A value that already carries the integer parameter comes from an outer periodic inversion.
	// Inverting a periodic function at it needs a second, independent integer, and often a
	// restriction on the first (exp(exp(x)) = 1 needs log(2*pi*i*k) + 2*pi*i*m with k != 0). The
	// result has one unrestricted parameter, so such an equation is declined.
	if call, ok := kernel.(*ast.CallExpr); ok {
		switch call.Callee.Name {
		case "exp", "sin", "cos", "tan", "cot":
			if err := s.singlePeriod(r); err != nil {
				return nil, nil, err
			}
		}
	}
	switch k := kernel.(type) {
	case *ast.CallExpr:
		if len(k.Args) != 1 {
			break
		}
		u := k.Args[0]
		switch k.Callee.Name {
		case "exp":
			if r == "0" {
				return u, nil, nil
			}
			if r == "1" {
				return u, []string{"2*pi*i*" + n}, nil
			}
			return u, []string{period("log("+r+")", "2*pi*i")}, nil
		case "log":
			values, err := s.invertPrincipal("log", "exp("+r+")", r)
			return u, values, err
		case "sin":
			a := inverseCircular("arcsin", exactArcsin, r)
			if a == "pi/2" || a == "-pi/2" {
				// sin(u) = ±1: the two branches a and pi - a coincide modulo 2*pi.
				return u, []string{period(a, "2*pi")}, nil
			}
			return u, []string{period(a, "2*pi"), period("pi - ("+a+")", "2*pi")}, nil
		case "cos":
			a := inverseCircular("arccos", exactArccos, r)
			if a == "0" || a == "pi" {
				// cos(u) = ±1: the two branches a and -a coincide modulo 2*pi.
				return u, []string{period(a, "2*pi")}, nil
			}
			return u, []string{period(a, "2*pi"), period("-("+a+")", "2*pi")}, nil
		case "tan":
			if omitted, err := s.tangentOmits(r); err != nil {
				return nil, nil, err
			} else if omitted {
				return u, nil, nil
			}
			return u, []string{period(inverseCircular("arctan", exactArctan, r), "pi")}, nil
		case "cot":
			values, err := s.invertCotangent(r)
			return u, values, err
		case "arcsin", "asin":
			// arcsin(u) = ±pi/2 exactly when u = ±1: the step is an equivalence at these endpoints,
			// which are branch points, and needs no numeric check.
			for _, end := range [][2]string{{"pi/2", "1"}, {"-pi/2", "-1"}} {
				if hit, err := s.constantVanishes("(" + r + ") - (" + end[0] + ")"); err != nil {
					return nil, nil, err
				} else if hit {
					return u, []string{end[1]}, nil
				}
			}
			values, err := s.invertPrincipal("arcsin", "sin("+r+")", r)
			return u, values, err
		case "arccos", "acos":
			// arccos(u) = 0 exactly when u = 1, and arccos(u) = pi exactly when u = -1 (as above).
			for _, end := range [][2]string{{"0", "1"}, {"pi", "-1"}} {
				if hit, err := s.constantVanishes("(" + r + ") - (" + end[0] + ")"); err != nil {
					return nil, nil, err
				} else if hit {
					return u, []string{end[1]}, nil
				}
			}
			values, err := s.invertPrincipal("arccos", "cos("+r+")", r)
			return u, values, err
		case "arctan", "atan":
			// tan has no value where cos vanishes, so arctan(u) = r has no solution there
			// (arctan never reaches ±pi/2). The numeric check cannot see it: with pi known to 256
			// bits, tan(pi/2) is 1e77 and arctan of that is pi/2 to every digit.
			if pole, err := s.cosineVanishes(r); err != nil {
				return nil, nil, err
			} else if pole {
				return u, nil, nil
			}
			values, err := s.invertPrincipal("arctan", "tan("+r+")", r)
			return u, values, err
		}
	case *ast.BinaryExpr:
		if k.Op != ast.BinaryPow || containsVariable(k.Right, x) {
			break
		}
		// base^(±1/q) = r has the single candidate base = r^(±q). Other exponents p/q would need
		// the p-th roots of unity as well and are declined.
		if q, ok := unitFractionExponent(k.Right); ok {
			// base^(-1/q) = r is base^(1/q) = 1/r.
			root, index := r, q
			if q < 0 {
				root, index = "1/("+r+")", -q
			}
			principal, decided := solveIsPrincipalRoot(root, index)
			if decided && !principal {
				return k.Left, nil, nil
			}
			if v, ok := systemValue(root, nil); !decided && ok && cmplx.Abs(v) < 1e-10 {
				return nil, nil, fmt.Errorf("%w: whether %s is a principal root is not decided", ErrSolveDeclined, root)
			}
			s.needsVerify = s.needsVerify || !decided || s.symbolic
			return k.Left, []string{fmt.Sprintf("(%s)^(%d)", r, q)}, nil
		}
	}
	return nil, nil, fmt.Errorf("%w: no inverse for %s", ErrSolveDeclined, ast.Format(kernel))
}

// invertPrincipal gives the values of u with name(u) = r on the principal branch: candidate when r
// is a value of the function, and none when it is not. Where that is not proved the candidate has
// to be checked, as it always is beside other symbols. A proved step is an equivalence and is not
// checked: next to a branch cut the evaluator reads the value on the cut, and would drop the
// solution of log(x) = i*(1/10^30 - pi).
func (s *eqSolver) invertPrincipal(name, candidate, r string) ([]string, error) {
	principal, decided, err := solveIsPrincipalValue(name, r)
	if err != nil || decided && !principal {
		return nil, err
	}
	s.needsVerify = s.needsVerify || !decided || s.symbolic
	return []string{candidate}, nil
}

// unitFractionExponent reads an exponent ±1/q, q >= 2, and returns ±q.
func unitFractionExponent(e ast.Expr) (int, bool) {
	p, err := spFromAST(e, newSpGens(), false)
	if err != nil || len(p.terms) != 1 || p.terms[""] == nil {
		return 0, false
	}
	p.normalize()
	num, den := p.terms[""], p.den
	if !den.IsInt64() || den.Int64() < 2 || den.Int64() > 1<<15 || !num.IsInt64() {
		return 0, false
	}
	switch num.Int64() {
	case 1:
		return int(den.Int64()), true
	case -1:
		return -int(den.Int64()), true
	}
	return 0, false
}

// reduce handles an equation whose numerator depends on several kernels, or on x and a kernel.
func (s *eqSolver) reduce(f ast.Expr, x string, hasX bool, ks []int, kernels map[int]ast.Expr, depth int) ([]string, error) {
	callName := func(e ast.Expr) (string, ast.Expr) {
		if c, ok := e.(*ast.CallExpr); ok && len(c.Args) == 1 {
			return c.Callee.Name, c.Args[0]
		}
		return "", nil
	}
	allCalls := func(names ...string) bool {
		for _, gi := range ks {
			name, _ := callName(kernels[gi])
			found := false
			for _, want := range names {
				found = found || name == want
			}
			if !found {
				return false
			}
		}
		return true
	}
	rat := func(a, b int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(a, b)) }

	// tan and cot of one argument, and nothing else: cot(u) = 1/tan(u) wherever both have a value,
	// and the equation has none elsewhere (the guards sin(u) and cos(u) remove those points).
	if !hasX && allCalls("tan", "cot") {
		if rewritten, ok := solveCotangentAsTangent(f, kernels, ks); ok {
			s.needsVerify = true
			return s.solve(rewritten, x, depth+1)
		}
	}

	// sin, cos, tan, cot of one argument: w = tan(arg/2).
	if !hasX && allCalls("sin", "cos", "tan", "cot") {
		_, arg := callName(kernels[ks[0]])
		argText := ast.Format(arg)
		for _, gi := range ks {
			if _, a := callName(kernels[gi]); ast.Format(a) != argText {
				if solutions, handled, err := s.solveCircularMultiples(f, x, ks, kernels, depth); handled {
					return solutions, err
				}
				return nil, fmt.Errorf("%w: circular functions of different arguments", ErrSolveDeclined)
			}
		}
		w := s.freshSymbol("solveHalfTangent")
		wSym := ast.NewVariable(w)
		inW := mapExprAST(f, func(n ast.Expr) ast.Expr {
			name, a := callName(n)
			if a == nil || ast.Format(a) != argText {
				return n
			}
			if form := solveHalfTangentForm(name, wSym); form != nil {
				return form
			}
			return n
		})
		// The substitution divides by 1 + w^2 and 1 - w^2, so the candidates must be checked.
		s.needsVerify = true
		wRoots, err := s.solve(inW, w, depth+1)
		if err != nil {
			return nil, err
		}
		var values []string
		for _, r := range wRoots {
			if err := s.singlePeriod(r); err != nil {
				return nil, err
			}
			// w = tan(arg/2) never equals ±i (tangentOmits): such a root is a zero of the 1 + w^2
			// the substitution divided by, not a solution.
			if omitted, err := s.tangentOmits(r); err != nil {
				return nil, err
			} else if omitted {
				continue
			}
			half := inverseCircular("arctan", exactArctan, r)
			values = append(values, "2*("+half+") + 2*pi*"+s.param)
		}
		// w = tan(arg/2) misses arg = pi (mod 2*pi), which is w = infinity: the equation N(w)/D(w)
		// vanishes there exactly when deg N < deg D.
		wg := newSpGens()
		wGen := -1
		if frac, err := spFractionFromAST(normalizeForSolve(inW, w), solveLeaf(wg, w, map[int]ast.Expr{}, &wGen)); err == nil && wGen >= 0 {
			_, degN := spCoefficientsIn(frac.num, wGen)
			_, degD := spCoefficientsIn(frac.den, wGen)
			if degN < degD {
				values = append(values, "pi + 2*pi*"+s.param)
			}
		}
		var out []string
		for _, v := range values {
			sols, err := s.solveEqual(arg, v, x, depth)
			if err != nil {
				return nil, err
			}
			out = append(out, sols...)
		}
		return out, nil
	}

	// exp of rational multiples of one argument: u = exp(arg/D).
	if !hasX && allCalls("exp") {
		g := newSpGens()
		_, first := callName(kernels[ks[0]])
		base, err := spFromAST(first, g, true)
		if err != nil || base.isZero() {
			return nil, fmt.Errorf("%w: exponential of an unsupported argument", ErrSolveDeclined)
		}
		ratios := map[string]*big.Rat{}
		lcm := big.NewInt(1)
		for _, gi := range ks {
			_, a := callName(kernels[gi])
			p, err := spFromAST(a, g, true)
			if err != nil {
				return nil, fmt.Errorf("%w: %v", ErrSolveDeclined, err)
			}
			q, ok := spRationalRatio(p, base)
			if !ok {
				return nil, fmt.Errorf("%w: exponentials of incommensurable arguments", ErrSolveDeclined)
			}
			ratios[ast.Format(a)] = q
			lcm.Mul(lcm, new(big.Int).Quo(q.Denom(), new(big.Int).GCD(nil, nil, lcm, q.Denom())))
		}
		if !lcm.IsInt64() || lcm.Int64() > 1<<12 {
			return nil, fmt.Errorf("%w: exponent denominators too large", ErrSolveDeclined)
		}
		u := s.freshSymbol("solveExponential")
		asPowerOf := func(base ast.Expr) func(ast.Expr) ast.Expr {
			return func(n ast.Expr) ast.Expr {
				name, a := callName(n)
				if name != "exp" || a == nil {
					return n
				}
				q, ok := ratios[ast.Format(a)]
				if !ok {
					return n
				}
				power := new(big.Rat).Mul(q, new(big.Rat).SetInt(lcm))
				return ast.NewPower(base, ast.NewNumberLiteral(power))
			}
		}
		inU := mapExprAST(f, asPowerOf(ast.NewVariable(u)))
		uRoots, err := s.solve(inU, u, depth+1)
		if err != nil {
			return nil, err
		}
		inner := ast.NewDiv(first, ast.NewNumberLiteral(new(big.Rat).SetInt(lcm)))
		var out []string
		for _, r := range uRoots {
			if r == "0" {
				continue
			}
			if err := s.singlePeriod(r); err != nil {
				return nil, err
			}
			var known, settled []string
			if at, err := parseStandaloneExpr(r); s.symbolic && depth == 0 && err == nil {
				if conditions, guards, keep, err := s.kernelConditions(asPowerOf(at), x); err == nil {
					if !keep {
						continue
					}
					known, settled = conditions, guards
				}
			}
			value := "log(" + r + ") + 2*pi*i*" + s.param
			if r == "1" {
				value = "2*pi*i*" + s.param
			}
			sols, err := s.solveEqual(inner, value, x, depth)
			if err != nil {
				return nil, err
			}
			for _, sol := range sols {
				s.known[sol], s.settled[sol] = known, settled
			}
			out = append(out, sols...)
		}
		return out, nil
	}

	// One radical beside x: eliminate it. With s = base^(1/q), the equation P(x, s) = 0 and
	// s^q = base have the common root s, so Res_s(P, s^q - base) vanishes at every solution.
	if hasX && len(ks) == 1 {
		if pow, ok := kernels[ks[0]].(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
			if q, ok := unitFractionExponent(pow.Right); ok && q >= 2 {
				radical := s.freshSymbol("solveRadical")
				kernelText := ast.Format(pow)
				inS := mapExprAST(f, func(n ast.Expr) ast.Expr {
					if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow && ast.Format(b) == kernelText {
						return ast.NewVariable(radical)
					}
					return n
				})
				relation := ast.NewSub(ast.NewPower(ast.NewVariable(radical), rat(int64(q), 1)), pow.Left)
				res, err := ResultantString(solveNumeratorText(inS), ast.Format(relation), radical)
				if err != nil {
					return nil, fmt.Errorf("%w: eliminating the radical: %v", ErrSolveDeclined, err)
				}
				eliminated, err := parseStandaloneExpr(res)
				if err != nil {
					return nil, fmt.Errorf("%w: unreadable resultant", ErrSolveDeclined)
				}
				s.needsVerify = true
				return s.solve(eliminated, x, depth+1)
			}
		}
	}
	return nil, fmt.Errorf("%w: the unknown occurs in several unrelated kernels", ErrSolveDeclined)
}

// solveNumeratorText prints the numerator of a rational expression in symbols.
func solveNumeratorText(e ast.Expr) string {
	g := newSpGens()
	frac, err := spFractionFromAST(e, spPolynomialLeaf(g))
	if err != nil {
		return ast.Format(e)
	}
	text, _ := frac.num.format(g)
	return text
}

// spRationalRatio returns q with p = q*base, when there is such a rational q.
func spRationalRatio(p, base *spPoly) (*big.Rat, bool) {
	if p.isZero() || len(p.terms) != len(base.terms) {
		return nil, false
	}
	var q *big.Rat
	for k, c := range base.terms {
		d, ok := p.terms[k]
		if !ok {
			return nil, false
		}
		// (d/p.den) / (c/base.den)
		r := new(big.Rat).SetFrac(new(big.Int).Mul(d, base.den), new(big.Int).Mul(c, p.den))
		if q == nil {
			q = r
		} else if q.Cmp(r) != 0 {
			return nil, false
		}
	}
	return q, true
}
