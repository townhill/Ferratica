package polynomial

// Numeric constants whose exact value is known but does not show (Ferratica-55txl).
//
// The field builder writes sin(pi) with t = tan(pi/2) and reads t as a free constant, although it is a pole; the routes
// read sin(pi) as a symbol. cos(sin(pi)*x) then has the antiderivative sin(sin(pi)*x)/sin(pi), an identity in the symbol
// that divides by 0 at its value (Bronstein, Symbolic Integration I, §2.8 p.68: such a formula holds after substitution
// only where no division by 0 occurs). So the constants of the integrand get their values before any route runs:
//
//   - circular functions at multiples of pi/12 and exp at i times one, in radicals (exactConstantCallValue);
//   - exp, log and the hyperbolic functions where the value is 0 or 1 (valueAtZeroOrOne);
//   - inverse trigonometric functions where the value is a rational multiple of pi (exactInverseTrigValue);
//   - roots of negative numbers: cbrt(-1) is 1/2+i*sqrt(3)/2 (principal_root_values.go);
//   - every constant that is PROVED rational (rationalValueOfConstant), and the constant terms of a sum taken together:
//     x + cos(pi/7) - cos(2*pi/7) + cos(3*pi/7) - 1/2 is x.
//
// A numerical value only selects what is worth a proof. A constant without a proof keeps its spelling, and the refuter
// reads the answer (constant_hidden_zero.go, divisor_zero_on_interval.go).

import (
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// rationalCandidateDenominator and rationalCandidateError select the constants that are tested for a rational value:
	// those within the error of a fraction with a denominator up to the bound. A cost guard (CLAUDE.md §7): a constant
	// with a larger denominator keeps its spelling.
	rationalCandidateDenominator = 64
	rationalCandidateError       = 1e-11
	// exactConstantMaxNodes bounds the size of a constant that is read.
	exactConstantMaxNodes = 200
	// exactConstantMaxRadicalDegree bounds the product of the indices of the different radicals in a constant whose
	// minimal polynomial is computed (CLAUDE.md §7, a cost guard: the polynomials are factored, and the sum of ten square
	// roots has degree 1024). A constant above it keeps its spelling unless the zero test of the builder decides it.
	exactConstantMaxRadicalDegree = 32
	// rationalConstantBigError is the error at 256 bits of a constant of roots and circular functions, all of which the
	// evaluator computes to that precision. sqrt(10^24+1)-10^12 is 5e-13 and not 0.
	rationalConstantBigError = 1e-50
)

// exactIntegrandConstants returns e with the constants above replaced by their values (a new tree), and whether there
// were any. names are the variable and the parameters: with one that is called pi, e or i nothing is replaced.
func exactIntegrandConstants(e ast.Expr, names []string) (ast.Expr, bool) {
	for _, name := range names {
		if readsAsConstant(strings.ToLower(name)) {
			return e, false
		}
	}
	if e == nil || !holdsConstantFunction(e) {
		return e, false
	}
	return exactConstantsOf(e)
}

// valuedIntegrandConstants is exactIntegrandConstants on the text of an integrand.
func valuedIntegrandConstants(expr, variable string, params []string) (string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	valued, changed := exactIntegrandConstants(parsed, append([]string{variable}, params...))
	if !changed {
		return "", false
	}
	return strings.TrimSpace(formatExpr(valued)), true
}

// isConstantOfNumbers reports an expression without symbols other than pi, e and i.
func isConstantOfNumbers(e ast.Expr) bool {
	symbols := map[string]bool{}
	collectFreeSymbols(e, symbols)
	for name := range symbols {
		if !readsAsConstant(name) {
			return false
		}
	}
	return true
}

// holdsConstantFunction reports a call or a non-integer power of numbers alone in e.
func holdsConstantFunction(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		found = found || (isConstantFunction(n) && isConstantOfNumbers(n))
		return n
	})
	return found
}

func isConstantFunction(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := extractSimpleRationalLiteral(n.Right)
			return !ok || r == nil || !r.IsInt()
		}
	}
	return false
}

func exactConstantsOf(e ast.Expr) (ast.Expr, bool) {
	if !holdsConstantFunction(e) {
		return e, false
	}
	if isConstantOfNumbers(e) {
		if q, ok := rationalValueOfConstant(e); ok {
			return rationalAST(q), true
		}
		valued, changed := exactCallValues(e)
		if !changed {
			return e, false
		}
		return collectedConstant(valued), true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, changed := exactConstantsOf(n.Expr)
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, changed
	case *ast.CallExpr:
		args, any := make([]ast.Expr, len(n.Args)), false
		for i, a := range n.Args {
			arg, changed := exactConstantsOf(a)
			args[i], any = arg, any || changed
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, any
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			if sum, ok := sumWithRationalConstant(n); ok {
				rest, _ := exactConstantsOf(sum)
				return rest, true
			}
		}
		left, changedL := exactConstantsOf(n.Left)
		right, changedR := exactConstantsOf(n.Right)
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, changedL || changedR
	}
	return e, false
}

// signedSummand is a term of a sum with its sign.
type signedSummand struct {
	e        ast.Expr
	negative bool
}

func signedSummands(e ast.Expr, negative bool, terms []signedSummand) []signedSummand {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return signedSummands(n.Expr, negative != (n.Op == ast.UnaryMinus), terms)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			return signedSummands(n.Right, negative != (n.Op == ast.BinarySub), signedSummands(n.Left, negative, terms))
		}
	}
	return append(terms, signedSummand{e, negative})
}

func sumOfTerms(terms []signedSummand) ast.Expr {
	var sum ast.Expr
	for _, t := range terms {
		switch {
		case sum == nil && t.negative:
			sum = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t.e}
		case sum == nil:
			sum = t.e
		case t.negative:
			sum = ast.NewSub(sum, t.e)
		default:
			sum = ast.NewAdd(sum, t.e)
		}
	}
	return sum
}

// sumWithRationalConstant returns the sum e, which is not a constant, with its constant terms replaced by their value
// when that is rational and one of them is not a plain number.
func sumWithRationalConstant(e ast.Expr) (ast.Expr, bool) {
	var constants, others []signedSummand
	for _, t := range signedSummands(e, false, nil) {
		if isConstantOfNumbers(t.e) {
			constants = append(constants, t)
		} else {
			others = append(others, t)
		}
	}
	if len(constants) == 0 || len(others) == 0 {
		return e, false
	}
	constant := sumOfTerms(constants)
	if !holdsConstantFunction(constant) {
		return e, false
	}
	q, ok := rationalValueOfConstant(constant)
	if !ok {
		return e, false
	}
	if q.Sign() != 0 {
		others = append(others, signedSummand{ast.NewNumberLiteral(new(big.Rat).Abs(q)), q.Sign() < 0})
	}
	return sumOfTerms(others), true
}

// functionsAtZero and functionsAtOne hold the functions whose value at 0, or at 1, is 0 or 1. The circular functions are in
// exactConstantCallValue. coth(0), csch(0) and log(0) are poles and have no entry.
var (
	functionsAtZero = map[string]int64{
		"exp": 1, "cosh": 1, "sech": 1, "sinh": 0, "tanh": 0,
		"asinh": 0, "arcsinh": 0, "atanh": 0, "arctanh": 0, "erf": 0,
	}
	functionsAtOne = map[string]int64{"log": 0, "ln": 0, "acosh": 0, "arccosh": 0, "asech": 0, "arcsech": 0}
)

func valueAtZeroOrOne(name string, arg ast.Expr) (ast.Expr, bool) {
	at, ok := evalNumericRationalConstant(arg)
	if !ok || !at.IsInt() || at.Num().BitLen() > 1 || at.Sign() < 0 {
		return nil, false
	}
	values := functionsAtZero
	if at.Sign() != 0 {
		values = functionsAtOne
	}
	value, ok := values[name]
	if !ok {
		return nil, false
	}
	return ast.NewNumberLiteral(new(big.Rat).SetInt64(value)), true
}

// exactCallValues replaces the calls in a constant by their table values, and the roots of negative numbers by their
// principal values, from the inside out.
func exactCallValues(e ast.Expr) (ast.Expr, bool) {
	changed := false
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		if root, ok := principalRootValue(n); ok {
			changed = true
			return root
		}
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return n
		}
		name := strings.ToLower(strings.TrimSpace(call.Callee.Name))
		value, ok := ast.Expr(nil), false
		if name != "sqrt" { // sqrt(8) keeps its spelling: dependent_numeric_constants.go relates it
			value, ok = exactConstantCallValue(name, call.Args[0])
		}
		if !ok {
			value, ok = valueAtZeroOrOne(name, call.Args[0])
		}
		if !ok {
			value, ok = exactInverseTrigValue(n)
		}
		if !ok {
			return n
		}
		changed = true
		return value
	})
	if !changed {
		return e, false
	}
	return out, true
}

// collectedConstant does the arithmetic on a constant of rational numbers, roots of them, i and pi: 4*(pi/4) is pi. Any
// other constant is returned as it is.
func collectedConstant(e ast.Expr) ast.Expr {
	text, ok := exactConstantText(e)
	if !ok {
		return e
	}
	collected, err := parseStandaloneExpr(text)
	if err != nil || collected == nil {
		return e
	}
	return collected
}

// rationalValueOfConstant returns the value of a numeric constant that is proved to be rational: by arithmetic on the
// table values, by its minimal polynomial over Q, or by the zero test in a field with principal roots.
func rationalValueOfConstant(e ast.Expr) (*big.Rat, bool) {
	if afNodeCount(e) > exactConstantMaxNodes {
		return nil, false
	}
	valued, _ := exactCallValues(foldStepValues(e)) // abs(-2) is 2
	candidate, ok := rationalCandidate(valued)
	if !ok {
		return nil, false
	}
	difference := ast.NewSub(valued, ast.NewNumberLiteral(candidate))
	if v, ok := readExactRational(difference); ok && densePolyIsZero(v.num) {
		return candidate, true
	}
	if hasSmallMinimalPolynomial(valued) && equalAt256Bits(valued, candidate) {
		if number, err := cvBuild(valued); err == nil {
			// cvBuild is exact and declines the root of a negative number, whose principal value is not real.
			q, ok := number.rational()
			return q, ok && q.Cmp(candidate) == 0
		}
	}
	// The proof has to be about the principal values. The zero test of the algebraic builder reads cbrt(-1) as -1 and took
	// (cbrt(-1)+1)/10^12 for 0, with any small enough factor: no error bound on the value can replace the proof.
	if constantProvedZero(difference) {
		return candidate, true
	}
	return nil, false
}

// hasSmallMinimalPolynomial bounds the degree of a constant by the indices of its radicals.
func hasSmallMinimalPolynomial(e ast.Expr) bool {
	seen, degree := map[string]bool{}, 1
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		index := 1
		switch node := n.(type) {
		case *ast.CallExpr:
			if node.Callee != nil && strings.EqualFold(node.Callee.Name, "sqrt") {
				index = 2
			} else if node.Callee != nil && strings.EqualFold(node.Callee.Name, "cbrt") {
				index = 3
			}
		case *ast.BinaryExpr:
			if _, q, ok := extractRationalLiteralExponent(node.Right); ok && node.Op == ast.BinaryPow {
				index = q
			}
		}
		if text := formatExpr(n); index > 1 && !seen[text] && degree <= exactConstantMaxRadicalDegree {
			seen[text] = true
			degree *= min(index, exactConstantMaxRadicalDegree+1)
		}
		return n
	})
	return degree <= exactConstantMaxRadicalDegree
}

// equalAt256Bits reports whether the constant e is q to the precision of the 256-bit evaluator. A constant that it cannot
// evaluate passes: this only saves the work of a proof that would fail.
func equalAt256Bits(e ast.Expr, q *big.Rat) bool {
	env, ok := newRsBigEnv(nil)
	if !ok {
		return true
	}
	env.extended = true
	value, ok := env.evalTop(evaluableConstantForm(e))
	if !ok {
		return true
	}
	difference := rsBigAbs(rsBigSub(value.v, rsBigComplex{rsBFloat().SetRat(q), rsBFloat()}))
	bound := rsBFloat().Mul(rsBFloat().SetFloat64(rationalConstantBigError), rsBFloat().Add(rsBFloat().SetInt64(1), rsBigAbs(value.v)))
	return difference.Cmp(bound) <= 0
}

// rationalCandidate is the fraction with a small denominator that the value of e lies next to.
func rationalCandidate(e ast.Expr) (*big.Rat, bool) {
	z, ok := constantNumericValue(evaluableConstantForm(e), map[string]complex128{"i": 1i, imaginaryUnitSymbol: 1i})
	if !ok || math.Abs(real(z)) > 1/rationalCandidateError || math.Abs(imag(z)) > rationalCandidateError*(1+math.Abs(real(z))) {
		return nil, false
	}
	for den := int64(1); den <= rationalCandidateDenominator; den++ {
		num := math.Round(real(z) * float64(den))
		if math.Abs(num/float64(den)-real(z)) <= rationalCandidateError*(1+math.Abs(real(z))) {
			return big.NewRat(int64(num), den), true
		}
	}
	return nil, false
}

func rationalAST(q *big.Rat) ast.Expr {
	return numberAST(gaussianRat{new(big.Rat).Set(q), new(big.Rat)})
}

// answerHoldsZeroConstantDivisor reports a division by a constant that is 0, the logarithm of one, or a pole of a
// circular function at a multiple of pi in e, once the constants have their exact values. Such an answer has no value at
// any point. "" if there is none.
func answerHoldsZeroConstantDivisor(e ast.Expr, names []string) string {
	for _, name := range names {
		if readsAsConstant(strings.ToLower(name)) {
			return "" // the check reads pi as the number
		}
	}
	valued, _ := exactIntegrandConstants(e, names)
	if err := checkIntegrandDefinedSomewhere(valued); err != nil {
		return "with the exact values of its constants it has no value: " + err.Error()
	}
	return ""
}
