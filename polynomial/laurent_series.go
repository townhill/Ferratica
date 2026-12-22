package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

const defaultLaurentPoleSearchOrder = 12

type laurentSeriesData struct {
	coeffs      map[int]string
	poleOrder   int
	singularity string
	definedAtZ0 bool
	meromorphic bool
}

// LaurentSeriesString returns the truncated Laurent expansion of expr about z0,
// including powers from -(leftOrder) through rightOrder when the local behavior
// is rational or a finite-order pole that can be certified by limit data.
func LaurentSeriesString(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, leftOrder, rightOrder, err := parseComplexLaurentSeriesInputs(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr)
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, leftOrder, rightOrder)
	if err != nil {
		return "", err
	}
	return formatLaurentSeriesText(data.coeffs, formatSeriesBase(variable, pointAST)), nil
}

// ResidueString returns the coefficient of (z-z0)^(-1).
func ResidueString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, 1, 0)
	if err != nil {
		return "", err
	}
	if coeff, ok := data.coeffs[-1]; ok && strings.TrimSpace(coeff) != "" {
		return coeff, nil
	}
	return "0", nil
}

// PoleOrderString returns the finite pole order at z0, or 0 when the point is
// analytic/removable in the supported local model.
func PoleOrderString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, defaultLaurentPoleSearchOrder, 0)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%d", data.poleOrder), nil
}

// SingularityTypeString classifies the supported local behavior at z0.
func SingularityTypeString(expr, variable, pointExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	var cut *laurentBranchCutError
	if errors.As(err, &cut) {
		if cut.proved {
			return branchCutSingularity, nil
		}
		return "essential or unsupported", nil
	}
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, defaultLaurentPoleSearchOrder, 0)
	if err != nil {
		return "essential or unsupported", nil
	}
	return data.singularity, nil
}

// PrincipalPartString returns the negative-power part through order k.
func PrincipalPartString(expr, variable, pointExpr, orderExpr string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "z")
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	if err != nil {
		return "", err
	}
	order, err := parseNonNegativeIntExpr(orderExpr, "principal-part order")
	if err != nil {
		return "", err
	}
	data, err := complexLaurentSeriesData(expr, parsed, variable, pointAST, order, 0)
	if err != nil {
		return "", err
	}
	filtered := make(map[int]string)
	for exp, coeff := range data.coeffs {
		if exp < 0 {
			filtered[exp] = coeff
		}
	}
	return formatLaurentSeriesText(filtered, formatSeriesBase(variable, pointAST)), nil
}

func parseLaurentSeriesInputs(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr string) (ast.Expr, ast.Expr, int, int, error) {
	parsed, pointAST, err := parseLaurentPointInputs(expr, variable, pointExpr)
	if err != nil {
		return nil, nil, 0, 0, err
	}
	leftOrder, err := parseNonNegativeIntExpr(leftOrderExpr, "Laurent left order")
	if err != nil {
		return nil, nil, 0, 0, err
	}
	rightOrder, err := parseNonNegativeIntExpr(rightOrderExpr, "Laurent right order")
	if err != nil {
		return nil, nil, 0, 0, err
	}
	return parsed, pointAST, leftOrder, rightOrder, nil
}

func parseLaurentPointInputs(expr, variable, pointExpr string) (ast.Expr, ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	parsed = normalizeStandaloneExpr(rewriteComplexLiteralsForDisplay(parsed), variable)
	pointAST, err := parseStandaloneConstantAST(pointExpr, variable, "Laurent expansion point")
	if err != nil {
		return nil, nil, err
	}
	pointAST = normalizeStandaloneExpr(rewriteComplexLiteralsForDisplay(pointAST), variable)
	if laurentPointIsInfinite(pointAST) {
		return nil, nil, fmt.Errorf("Laurent data at infinity is not supported: the expansion point must be a finite constant")
	}
	return parsed, pointAST, nil
}

func laurentSeriesDataForExpr(exprRaw string, parsed ast.Expr, variable string, pointAST ast.Expr, leftOrder, rightOrder int) (*laurentSeriesData, error) {
	data, err := laurentSeriesDataUnguarded(exprRaw, parsed, variable, pointAST, leftOrder, rightOrder)
	if err != nil {
		return nil, err
	}
	// No coefficient may divide by an exact zero or sit on a pole (Ferratica-pidcf).
	if err := laurentGuardCoefficients(data.coeffs); err != nil {
		return nil, err
	}
	return data, nil
}

func laurentSeriesDataUnguarded(exprRaw string, parsed ast.Expr, variable string, pointAST ast.Expr, leftOrder, rightOrder int) (*laurentSeriesData, error) {
	// Hyperbolic functions through exp, Gamma-family poles through their recurrences
	// (limit_hyperbolic_gamma.go, Ferratica-tssux).
	if rewritten, changed := seriesRewriteHyperbolicAndGammaPoles(parsed, variable, pointAST); changed {
		parsed = normalizeStandaloneExpr(rewritten, variable)
		exprRaw = ast.Format(parsed)
	}
	// 1/sqrt(z^2) is 1/z only in the differential field: it has no Laurent expansion at 0
	// (series_principal_branch.go, Ferratica-1u0k4).
	if original, perr := parseStandaloneExpr(exprRaw); perr == nil {
		if err := laurentBranchDecline(exprRaw, original, variable, pointAST); err != nil {
			return nil, err
		}
	}
	// A finite limit does not make sqrt(x), arcsin(x) at 1 or abs(x) at 0 analytic
	// (laurent_branch_points.go, Ferratica-4swst).
	if why, found := laurentBranchPoint(parsed, variable, pointAST); found {
		return nil, &laurentNotMeromorphicError{point: ast.Format(pointAST), reason: why}
	}
	if isRational, err := isSeriesRationalCandidate(parsed, variable); err == nil && isRational {
		return rationalLaurentSeriesData(parsed, exprRaw, variable, pointAST, leftOrder, rightOrder)
	}

	// A circular function or exp whose argument is a multiple of pi/12 (times i for exp) at the
	// point is expanded at the origin of s = variable - point through the addition theorems
	// (laurent_special_argument_utlly.go, Ferratica-utlly).
	if shifted, shiftVar, ok := laurentShiftSpecialArguments(parsed, variable, pointAST); ok {
		origin := ast.NewNumberLiteral(big.NewRat(0, 1))
		return laurentSeriesDataForExpr(ast.Format(shifted), shifted, shiftVar, origin, leftOrder, rightOrder)
	}

	// Limit data can never certify meromorphy: x*sin(1/x) tends to 0 and
	// x*exp(1/x) is reported as 0 by the two-sided probe, yet neither has a
	// Laurent series. Refute the provable essential singularities first, by the
	// narrow structural rule of laurentNonMeromorphicComposition; everything it
	// does not cover is undecided and continues below.
	if why, found := laurentNonMeromorphicComposition(parsed, variable, pointAST); found {
		return nil, &laurentNotMeromorphicError{point: ast.Format(pointAST), reason: why}
	}

	definedAtPoint := expressionDefinedAtPoint(exprRaw, variable, pointAST)
	searchOrder := maxInt(leftOrder, defaultLaurentPoleSearchOrder)
	poleOrder, err := detectFinitePoleOrder(parsed, variable, pointAST, searchOrder)
	if err != nil {
		if seriesText, seriesErr := seriesTaylorString(parsed, variable, pointAST, rightOrder); seriesErr == nil {
			coeffs, coeffErr := parseDisplayedSeriesCoefficients(seriesText, formatSeriesBase(variable, pointAST), variable)
			if coeffErr == nil {
				return &laurentSeriesData{
					coeffs:      filterLaurentTextCoefficients(coeffs, leftOrder, rightOrder),
					poleOrder:   0,
					singularity: ternaryString(definedAtPoint, "analytic", "removable"),
					definedAtZ0: definedAtPoint,
					meromorphic: true,
				}, nil
			}
		}
		return nil, fmt.Errorf("laurent_series currently supports rational expressions or finite-order meromorphic singularities certified by symbolic limits")
	}

	coeffs, err := finitePoleLaurentCoefficients(parsed, variable, pointAST, poleOrder, leftOrder, rightOrder)
	if err != nil {
		return nil, err
	}
	singularity := ternaryString(definedAtPoint, "analytic", "removable")
	if poleOrder > 0 {
		singularity = fmt.Sprintf("pole of order %d", poleOrder)
	}
	return &laurentSeriesData{
		coeffs:      coeffs,
		poleOrder:   poleOrder,
		singularity: singularity,
		definedAtZ0: definedAtPoint,
		meromorphic: true,
	}, nil
}

func rationalLaurentSeriesData(parsed ast.Expr, exprRaw, variable string, pointAST ast.Expr, leftOrder, rightOrder int) (*laurentSeriesData, error) {
	// Coefficients canonical over the constant field, zero tests certified
	// (laurent_algebraic_point_pidcf.go, Ferratica-pidcf).
	expansion, err := laurentRationalExpansionAt(parsed, variable, pointAST, rightOrder, "Laurent")
	if err != nil {
		return nil, err
	}
	rawCoeffs, shiftedBuilder := expansion.coeffs, expansion.builder
	if len(rawCoeffs) == 0 {
		return &laurentSeriesData{
			coeffs:      map[int]string{0: "0"},
			poleOrder:   0,
			singularity: "analytic",
			definedAtZ0: true,
			meromorphic: true,
		}, nil
	}

	coeffs := make(map[int]string)
	poleOrder := 0
	for exp, coeff := range rawCoeffs {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		if exp < 0 && -exp > poleOrder {
			poleOrder = -exp
		}
		if exp < -leftOrder || exp > rightOrder {
			continue
		}
		coeffs[exp] = FinalizeOutput(coeff.String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       shiftedBuilder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
	}
	singularity := ternaryString(expressionDefinedAtPoint(exprRaw, variable, pointAST), "analytic", "removable")
	if poleOrder > 0 {
		singularity = fmt.Sprintf("pole of order %d", poleOrder)
	}
	return &laurentSeriesData{
		coeffs:      coeffs,
		poleOrder:   poleOrder,
		singularity: singularity,
		definedAtZ0: expressionDefinedAtPoint(exprRaw, variable, pointAST),
		meromorphic: true,
	}, nil
}

// laurentNotMeromorphicError reports that f is PROVABLY not meromorphic at the
// expansion point (Ferratica-bczyi): an essential or non-isolated
// singularity, or a branch cut through the point. It is a distinct type so that
// a caller can tell "refuted" from "undecided". laurentSeriesDataForExpr returns
// it before any limit search and never hands such an input to the analytic
// Taylor fallback, which presupposes an analytic or removable germ.
type laurentNotMeromorphicError struct {
	point  string
	reason string
}

func (e *laurentNotMeromorphicError) Error() string {
	return fmt.Sprintf("not meromorphic at %s: %s", e.point, e.reason)
}

// laurentAtomKind classifies the function h of a refutation atom h(u).
type laurentAtomKind int

const (
	// laurentAtomEntire: exp, sin, cos, sinh, cosh, or a^u with a a positive
	// rational constant other than 1.
	laurentAtomEntire laurentAtomKind = iota
	// laurentAtomAccumulating: tan, cot, sec, csc, tanh, coth, sech, csch.
	laurentAtomAccumulating
	// laurentAtomBranch: log and the principal asin, acos, atan, asinh, acosh,
	// atanh.
	laurentAtomBranch
	// laurentAtomPower: a constant power u^(p/q) with p/q not an integer
	// (sqrt, cbrt, or a literal rational exponent).
	laurentAtomPower
)

// laurentRefutationAtom is the single function application h(u) of a refuted
// expression. u is a rational function of x with a certified pole at z0.
type laurentRefutationAtom struct {
	key  string
	kind laurentAtomKind
	// num/den is p/q in lowest terms for laurentAtomPower.
	num, den *big.Int
}

var (
	laurentEntireFunctions       = map[string]bool{"exp": true, "sin": true, "cos": true, "sinh": true, "cosh": true}
	laurentAccumulatingFunctions = map[string]bool{
		"tan": true, "cot": true, "sec": true, "csc": true,
		"tanh": true, "coth": true, "sech": true, "csch": true,
	}
	// Only the inverse functions whose principal branch has a cut through the
	// image of a pole are listed. asec, acsc, acot, asech, acsch, acoth are
	// deliberately absent: asec(1/x) = acos(x) is analytic at 0.
	laurentBranchFunctions = map[string]bool{
		"log": true, "ln": true,
		"asin": true, "arcsin": true, "acos": true, "arccos": true, "atan": true, "arctan": true,
		"asinh": true, "arcsinh": true, "acosh": true, "arccosh": true, "atanh": true, "arctanh": true,
	}
)

// laurentNonMeromorphicComposition refutes meromorphy of expr at z0 in the
// following exact, narrow situation, and answers false ("undecided") for
// everything else. An undecided input falls through to the ordinary search; it
// is never a verdict.
//
// Write expr, after the package's normalization, as
//
//	(P) expr = R(x) * h(u)^k          or
//	(S) expr = R0(x) + R(x) * h(u)^k,
//
// where R and R0 are rational functions of x (certified exactly through
// parseStandaloneRational), R != 0, k is a nonzero integer, u is a RATIONAL
// function of x with a certified pole at z0 (rationalLaurentSeriesData; no limit
// probe), and h is one of the following. The refutation must hold for EVERY value
// of the parameters it prints about, so u contains no symbol but x and its
// leading Laurent coefficient at z0 is a nonzero rational constant, and R
// contains no symbol but x (R != 0 as a constant, not merely generically).
// Otherwise the rule does not fire. The functions h are
//
//	(i)   exp, sin, cos, sinh, cosh, or a^u with a a positive rational != 1:
//	      entire and transcendental, so h(u)^k has an essential singularity (for
//	      k < 0 its poles accumulate, so the singularity is not isolated either);
//	(ii)  tan, cot, sec, csc, tanh, coth, sech, csch: their poles accumulate at
//	      z0, so the singularity is not isolated;
//	(iii) log and the principal asin, acos, atan, asinh, acosh, atanh: under the
//	      principal-branch semantics of Corless-Jeffrey (pdf/, p.28) the value
//	      jumps across a cut that passes through z0, so no Laurent expansion
//	      exists;
//	(iv)  a constant power u^(p/q), p/q not an integer (sqrt, cbrt, a literal
//	      rational exponent), principal branch, and only when k*p/q is NOT an
//	      integer: (sqrt(u))^2 = u is meromorphic.
//
// Then h(u)^k is not meromorphic at z0, and neither is expr: for (P), if expr
// were meromorphic, h(u)^k = expr/R would be; for (S), h(u)^k = (expr-R0)/R.
//
// The rule is deliberately about ONE atom h(u). It never concludes anything from
// "some sub-expression is non-meromorphic": exp(1/x)*exp(-1/x) = 1,
// sin(1/x)^2+cos(1/x)^2 = 1, exp(log(1/x)) = 1/x and cos(sqrt(x)) (analytic at
// 0) all contain such a sub-expression yet are meromorphic. Two distinct atoms,
// an atom inside another function, an atom in a sum or in a denominator that has
// other terms, and a coefficient that is not a certified rational function are
// all "undecided".
func laurentNonMeromorphicComposition(expr ast.Expr, variable string, pointAST ast.Expr) (string, bool) {
	e := &laurentAtomExpander{variable: variable, pointAST: pointAST}
	terms, ok := e.expand(expr)
	if !ok || e.atom == nil {
		return "", false
	}
	k, haveK := 0, false
	for exponent, coeff := range terms {
		status := laurentCertifyRationalCoefficient(coeff, variable)
		if status == laurentCoefficientNotRational {
			return "", false
		}
		if exponent == 0 {
			continue // R0: any rational function, including 0
		}
		if status == laurentCoefficientUndecided {
			return "", false
		}
		if status == laurentCoefficientZero {
			continue // the atom's power cancelled
		}
		// R != 0 must hold as a constant independent of the parameters: a
		// coefficient such as a vanishes at a = 0, where the claim would be false.
		if !laurentOnlyVariableSymbols(coeff, variable) {
			return "", false
		}
		if haveK {
			return "", false // two different powers of h(u): not (P) or (S)
		}
		k, haveK = exponent, true
	}
	if !haveK {
		return "", false
	}
	if e.atom.kind == laurentAtomPower {
		kp := new(big.Int).Mul(big.NewInt(int64(k)), e.atom.num)
		if new(big.Int).Mod(kp, e.atom.den).Sign() == 0 {
			return "", false
		}
	}
	return fmt.Sprintf("the expression is R0 + R*h^%d with h = %s, R0 and R rational and R nonzero, and the operand of h is a rational function with a pole at %s",
		k, e.atom.key, ast.Format(pointAST)), true
}

// laurentOnlyVariableSymbols reports whether expr contains no symbol other than
// the variable (no parameter, no named constant). A refutation must hold for
// EVERY value of the parameters it prints about, so nothing it depends on may
// vanish or change at a special parameter value.
func laurentOnlyVariableSymbols(expr ast.Expr, variable string) bool {
	switch n := expr.(type) {
	case nil:
		return true
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return true
	case *ast.Symbol:
		return n.Name == variable
	case *ast.UnaryExpr:
		return laurentOnlyVariableSymbols(n.Expr, variable)
	case *ast.BinaryExpr:
		return laurentOnlyVariableSymbols(n.Left, variable) && laurentOnlyVariableSymbols(n.Right, variable)
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if !laurentOnlyVariableSymbols(arg, variable) {
				return false
			}
		}
		return true
	}
	return false
}

// laurentRationalOperandHasPole reports whether u is a rational function of the
// variable with a pole at the point that is certified for every value of the
// parameters: u contains no symbol other than the variable, and its leading
// Laurent coefficient at the point is a nonzero RATIONAL constant (so a/x, whose
// pole disappears at a = 0, is not certified). It is decided exactly by the
// rational Laurent expansion and uses no limit probe.
func laurentRationalOperandHasPole(u ast.Expr, variable string, pointAST ast.Expr) bool {
	if u == nil || !containsVariable(u, variable) || !laurentOnlyVariableSymbols(u, variable) {
		return false
	}
	if isRational, err := isSeriesRationalCandidate(u, variable); err != nil || !isRational {
		return false
	}
	text := ast.Format(u)
	data, err := rationalLaurentSeriesData(u, text, variable, pointAST, 0, 0)
	if err != nil || data == nil || data.poleOrder <= 0 {
		return false
	}
	full, err := rationalLaurentSeriesData(u, text, variable, pointAST, data.poleOrder, 0)
	if err != nil || full == nil {
		return false
	}
	leading, ok := full.coeffs[-data.poleOrder]
	if !ok {
		return false
	}
	parsed, err := parseStandaloneExpr(strings.TrimSpace(leading))
	if err != nil {
		return false
	}
	rat, ok := evalNumericRat(parsed)
	return ok && rat != nil && rat.Sign() != 0
}

// laurentMatchRefutationAtom recognizes a single h(u) of cases (i)-(iv) whose
// operand u is rational with a pole at the point.
func laurentMatchRefutationAtom(expr ast.Expr, variable string, pointAST ast.Expr) (*laurentRefutationAtom, bool) {
	switch n := expr.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, false
		}
		name := strings.ToLower(n.Callee.Name)
		atom := &laurentRefutationAtom{key: ast.Format(expr)}
		switch {
		case laurentEntireFunctions[name]:
			atom.kind = laurentAtomEntire
		case laurentAccumulatingFunctions[name]:
			atom.kind = laurentAtomAccumulating
		case laurentBranchFunctions[name]:
			atom.kind = laurentAtomBranch
		case name == "sqrt":
			atom.kind, atom.num, atom.den = laurentAtomPower, big.NewInt(1), big.NewInt(2)
		case name == "cbrt":
			atom.kind, atom.num, atom.den = laurentAtomPower, big.NewInt(1), big.NewInt(3)
		default:
			return nil, false
		}
		if !laurentRationalOperandHasPole(n.Args[0], variable, pointAST) {
			return nil, false
		}
		return atom, true
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, false
		}
		if exponent, ok := evalNumericRat(n.Right); ok && exponent != nil {
			if exponent.IsInt() || !laurentRationalOperandHasPole(n.Left, variable, pointAST) {
				return nil, false
			}
			return &laurentRefutationAtom{
				key: ast.Format(expr), kind: laurentAtomPower,
				num: new(big.Int).Set(exponent.Num()), den: new(big.Int).Set(exponent.Denom()),
			}, true
		}
		base, ok := evalNumericRat(n.Left)
		if !ok || base == nil || base.Sign() <= 0 || base.Cmp(big.NewRat(1, 1)) == 0 {
			return nil, false
		}
		if !laurentRationalOperandHasPole(n.Right, variable, pointAST) {
			return nil, false
		}
		return &laurentRefutationAtom{key: ast.Format(expr), kind: laurentAtomEntire}, true
	}
	return nil, false
}

type laurentCoefficientStatus int

const (
	// laurentCoefficientNotRational: not a certified rational function of x.
	laurentCoefficientNotRational laurentCoefficientStatus = iota
	// laurentCoefficientUndecided: rational, but over a field with algebraic
	// extensions, where this package cannot yet decide "is zero" exactly.
	laurentCoefficientUndecided
	laurentCoefficientZero
	laurentCoefficientNonzero
)

// laurentCertifyRationalCoefficient certifies that expr is a rational function
// of the variable (over Q and the declared parameters) and, when the coefficient
// field has no algebraic extension, decides exactly whether it is zero.
func laurentCertifyRationalCoefficient(expr ast.Expr, variable string) laurentCoefficientStatus {
	rf, builder, err := parseStandaloneRational(ast.Format(expr), variable)
	if err != nil {
		return laurentCoefficientNotRational
	}
	if rf == nil {
		return laurentCoefficientZero
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return laurentCoefficientNotRational
	}
	if builder != nil && builder.Field != nil && len(builder.Field.Extensions) > 0 {
		return laurentCoefficientUndecided
	}
	if rf.IsZero() {
		return laurentCoefficientZero
	}
	return laurentCoefficientNonzero
}

// laurentAtomExpander expands an expression as a Laurent polynomial in the
// single atom h(u) with rational-function coefficients: it returns a map
// k -> coefficient AST. Anything that does not fit (a second atom, an atom in a
// function argument, an atom in a multi-term denominator or base, a coefficient
// that is not rational) fails the expansion.
type laurentAtomExpander struct {
	variable string
	pointAST ast.Expr
	atom     *laurentRefutationAtom
}

const laurentAtomExpanderMaxTerms = 16

func laurentTermsAreConstant(terms map[int]ast.Expr) bool {
	_, hasZero := terms[0]
	return hasZero && len(terms) == 1
}

func (e *laurentAtomExpander) expand(expr ast.Expr) (map[int]ast.Expr, bool) {
	if atom, ok := laurentMatchRefutationAtom(expr, e.variable, e.pointAST); ok {
		if e.atom != nil && e.atom.key != atom.key {
			return nil, false
		}
		e.atom = atom
		return map[int]ast.Expr{1: ast.NewNumberLiteral(big.NewRat(1, 1))}, true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			break
		}
		inner, ok := e.expand(n.Expr)
		if !ok {
			return nil, false
		}
		if laurentTermsAreConstant(inner) {
			return map[int]ast.Expr{0: expr}, true
		}
		out := make(map[int]ast.Expr, len(inner))
		for k, c := range inner {
			out[k] = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), c)
		}
		return out, true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, ok := e.expand(n.Left)
			if !ok {
				return nil, false
			}
			right, ok := e.expand(n.Right)
			if !ok {
				return nil, false
			}
			if laurentTermsAreConstant(left) && laurentTermsAreConstant(right) {
				return map[int]ast.Expr{0: expr}, true
			}
			out := make(map[int]ast.Expr, len(left)+len(right))
			for k, c := range left {
				out[k] = c
			}
			for k, c := range right {
				switch {
				case out[k] == nil && n.Op == ast.BinarySub:
					out[k] = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), c)
				case out[k] == nil:
					out[k] = c
				case n.Op == ast.BinarySub:
					out[k] = ast.NewSub(out[k], c)
				default:
					out[k] = ast.NewAdd(out[k], c)
				}
			}
			return out, true
		case ast.BinaryMul:
			left, ok := e.expand(n.Left)
			if !ok {
				return nil, false
			}
			right, ok := e.expand(n.Right)
			if !ok {
				return nil, false
			}
			if laurentTermsAreConstant(left) && laurentTermsAreConstant(right) {
				return map[int]ast.Expr{0: expr}, true
			}
			if len(left)*len(right) > laurentAtomExpanderMaxTerms {
				return nil, false
			}
			out := make(map[int]ast.Expr, len(left)*len(right))
			for kl, cl := range left {
				for kr, cr := range right {
					prod := ast.NewMul(cl, cr)
					if prev := out[kl+kr]; prev != nil {
						out[kl+kr] = ast.NewAdd(prev, prod)
					} else {
						out[kl+kr] = prod
					}
				}
			}
			return out, true
		case ast.BinaryDiv:
			num, ok := e.expand(n.Left)
			if !ok {
				return nil, false
			}
			den, ok := e.expand(n.Right)
			if !ok {
				return nil, false
			}
			if laurentTermsAreConstant(num) && laurentTermsAreConstant(den) {
				return map[int]ast.Expr{0: expr}, true
			}
			// Only a MONOMIAL c*h^j with a certified nonzero rational c can be
			// divided out; (h+1) in a denominator is undecided.
			if len(den) != 1 {
				return nil, false
			}
			for j, c := range den {
				if laurentCertifyRationalCoefficient(c, e.variable) != laurentCoefficientNonzero {
					return nil, false
				}
				out := make(map[int]ast.Expr, len(num))
				for k, cn := range num {
					out[k-j] = ast.NewDiv(cn, c)
				}
				return out, true
			}
		case ast.BinaryPow:
			exponent, ok := evalNumericRat(n.Right)
			if !ok || exponent == nil || !exponent.IsInt() || !exponent.Num().IsInt64() {
				break
			}
			power := exponent.Num().Int64()
			if power < -64 || power > 64 {
				return nil, false
			}
			base, ok := e.expand(n.Left)
			if !ok {
				return nil, false
			}
			if laurentTermsAreConstant(base) {
				return map[int]ast.Expr{0: expr}, true
			}
			if power == 0 || len(base) != 1 {
				return nil, false
			}
			for j, c := range base {
				if power < 0 && laurentCertifyRationalCoefficient(c, e.variable) != laurentCoefficientNonzero {
					return nil, false
				}
				return map[int]ast.Expr{j * int(power): ast.NewPower(c, ast.NewNumberLiteral(big.NewRat(power, 1)))}, true
			}
		}
	}
	// Any other node is a coefficient: a constant, or a certified rational
	// function. A non-rational node (cos(sqrt(x)), exp(log(1/x)), a function
	// applied to an atom, a variable power) is not a coefficient.
	if !containsVariable(expr, e.variable) {
		return map[int]ast.Expr{0: expr}, true
	}
	if isRational, err := isSeriesRationalCandidate(expr, e.variable); err == nil && isRational {
		return map[int]ast.Expr{0: expr}, true
	}
	return nil, false
}

// detectFinitePoleOrder returns the least k >= 0 for which
// lim_{z->z0} (z-z0)^k f(z) is a finite VALUE (a sentinel such as "Does not
// exist" or "Infinity" is not one, see isFiniteLaurentLimit).
//
// The search is sound only for f meromorphic at z0, which it cannot establish
// (see laurentNonMeromorphicComposition), and a limit VALUE is only as reliable
// as the engine's rules (it used to report lim x/tan(x/2) = 0 and
// lim x*exp(a/x) = 0, fixed under bead packq), so only the order is used and a
// zero is never taken as evidence. "Does not exist" at a lower order
// is not evidence of an essential singularity either: the engine's limit is a
// real two-sided limit, so 1/x at 0 legitimately reports it at k = 0. If no k
// up to maxOrder gives a finite limit nothing is decided and an error is
// returned: declining is not a proof of anything.
func detectFinitePoleOrder(parsed ast.Expr, variable string, pointAST ast.Expr, maxOrder int) (int, error) {
	pointText := ast.Format(pointAST)
	for order := 0; order <= maxOrder; order++ {
		candidate := laurentPoleCorrectedExpr(parsed, variable, pointAST, order)
		if hasExplicitNonzeroOverZeroLimitObstruction(candidate, variable, pointAST) {
			continue
		}
		lim, err := limitStringLaurentProbe(candidate, variable, pointText)
		if err != nil {
			continue
		}
		if !isFiniteLaurentLimit(lim, variable) {
			continue
		}
		return order, nil
	}
	return 0, fmt.Errorf("no finite pole order detected through %d", maxOrder)
}

func finitePoleLaurentCoefficients(parsed ast.Expr, variable string, pointAST ast.Expr, poleOrder, leftOrder, rightOrder int) (map[int]string, error) {
	pointText := ast.Format(pointAST)
	corrected := laurentPoleCorrectedExpr(parsed, variable, pointAST, poleOrder)
	current := corrected
	// Gamma of a non-constant argument is opaque to the simplifier, so the factor (x - p)^k would
	// stay uncancelled and every coefficient would need L'Hopital on a growing quotient.
	if correctedAST, perr := parseStandaloneExpr(corrected); perr == nil {
		current = ast.Format(gammaFamilyRegularFormAtPoint(correctedAST, variable, pointAST))
	}
	coeffs := make(map[int]string)
	factorial := big.NewInt(1)
	maxDerivative := rightOrder + poleOrder
	for n := 0; n <= maxDerivative; n++ {
		lim, err := limitStringLaurentProbe(current, variable, pointText)
		if err != nil {
			return nil, err
		}
		if !isFiniteLaurentLimit(lim, variable) {
			return nil, fmt.Errorf("Laurent coefficient a_%d is undefined", n-poleOrder)
		}
		coeffText := lim
		if n > 0 {
			scale := new(big.Rat).SetFrac(big.NewInt(1), factorial)
			coeffText, err = multiplyStandaloneStrings(coeffText, scale.RatString(), variable)
			if err != nil {
				return nil, err
			}
		}
		coeffText = simplifyLaurentCoefficientText(coeffText, variable)
		exp := n - poleOrder
		if exp >= -leftOrder && exp <= rightOrder && strings.TrimSpace(coeffText) != "0" {
			coeffs[exp] = coeffText
		}
		if n < maxDerivative {
			current, err = DifferentiateString(current, variable)
			if err != nil {
				return nil, err
			}
			// Keep the derivative in lowest terms over its Gamma-family kernels.
			if currentAST, perr := parseStandaloneExpr(current); perr == nil {
				current = ast.Format(gammaFamilyRegularFormAtPoint(currentAST, variable, pointAST))
			}
			factorial.Mul(factorial, big.NewInt(int64(n+1)))
		}
	}
	return coeffs, nil
}

func expressionDefinedAtPoint(exprRaw, variable string, pointAST ast.Expr) bool {
	parsed, err := parseStandaloneExpr(exprRaw)
	if err != nil {
		return false
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	substituted := substituteSymbolAST(cloneExprAST(parsed), variable, cloneExprAST(pointAST))
	if containsDirectZeroDenominator(substituted) || laurentConstantUndefined(substituted) {
		return false
	}
	value := ast.Format(substituted)
	if rf, _, err := parseStandaloneRational(value, variable); err == nil && rf != nil && !containsVarInRationalFunc(rf, variable) {
		return true
	}
	simplified := simplifyStandaloneFormattedExpr(substituted, variable)
	return isFiniteLaurentLimit(simplified, variable)
}

// laurentLimitSentinels are the texts the limit engine emits INSTEAD of a value
// (limit_string.go: limitPositiveInfinity, limitNegativeInfinity,
// limitDoesNotExist; classifyPoleLimit, the oscillation/squeeze rule, the
// exp/power compositions and the complex-path obstruction return no others).
// "Does not exist" parses as the product Does*not*exist, which has no free
// variable, so a parse-based test alone counts it as a finite constant.
var laurentLimitSentinels = []string{limitPositiveInfinity, limitNegativeInfinity, limitDoesNotExist}

// isLaurentLimitSentinel reports whether text is exactly one of the engine's
// non-value results. It is checked before any parsing.
func isLaurentLimitSentinel(text string) bool {
	trimmed := strings.TrimSpace(text)
	for _, sentinel := range laurentLimitSentinels {
		if strings.EqualFold(trimmed, sentinel) {
			return true
		}
	}
	return false
}

// isFiniteLaurentLimit reports whether text is a finite VALUE independent of
// variable. Every non-value sentinel is rejected by exact comparison first; the
// substring guards below are a second line for spellings the engine does not
// currently produce (and for composite texts that embed one).
func isFiniteLaurentLimit(text, variable string) bool {
	trimmed := strings.TrimSpace(strings.ToLower(text))
	if trimmed == "" {
		return false
	}
	if isLaurentLimitSentinel(text) {
		return false
	}
	for _, bad := range []string{"inf", "infinity", "undefined", "dne", "nan", "pole", "does not exist", "unresolved", "indeterminate", "unable to determine"} {
		if strings.Contains(trimmed, bad) {
			return false
		}
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return false
	}
	return !containsVariable(parsed, variable)
}

func simplifyLaurentCoefficientText(text, variable string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return strings.TrimSpace(text)
	}
	return simplifyStandaloneFormattedExpr(parsed, variable)
}

func formatLaurentSeriesText(coeffs map[int]string, base string) string {
	if len(coeffs) == 0 {
		return "0"
	}
	exponents := make([]int, 0, len(coeffs))
	for exp := range coeffs {
		exponents = append(exponents, exp)
	}
	sort.Ints(exponents)
	terms := make([]string, 0, len(exponents))
	for _, exp := range exponents {
		coeff := strings.TrimSpace(coeffs[exp])
		if coeff == "" || coeff == "0" {
			continue
		}
		terms = append(terms, formatSeriesTerm(coeff, base, exp))
	}
	if len(terms) == 0 {
		return "0"
	}
	return normalizeSeriesSigns(strings.Join(terms, " + "))
}

func parseDisplayedSeriesCoefficients(seriesText, base, variable string) (map[int]string, error) {
	seriesText = strings.TrimSpace(seriesText)
	if seriesText == "" || seriesText == "0" {
		return map[int]string{}, nil
	}
	parsed, err := parseStandaloneExpr(seriesText)
	if err != nil {
		return nil, err
	}
	coeffs := make(map[int]string)
	var collect func(ast.Expr) error
	collect = func(expr ast.Expr) error {
		switch n := expr.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryAdd:
				if err := collect(n.Left); err != nil {
					return err
				}
				return collect(n.Right)
			case ast.BinarySub:
				if err := collect(n.Left); err != nil {
					return err
				}
				return collect(odeNegExpr(n.Right))
			}
		}
		exp, coeff, ok := extractDisplayedSeriesTerm(expr, variable, base)
		if !ok {
			return fmt.Errorf("failed to parse displayed series term %q", ast.Format(expr))
		}
		coeffs[exp] = coeff
		return nil
	}
	if err := collect(parsed); err != nil {
		return nil, err
	}
	return coeffs, nil
}

func extractDisplayedSeriesTerm(expr ast.Expr, variable, base string) (int, string, bool) {
	normalized := simplifyStandaloneFormattedExpr(expr, variable)
	parsed, err := parseStandaloneExpr(normalized)
	if err != nil {
		return 0, "", false
	}
	switch n := parsed.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.CallExpr:
		if containsVariable(parsed, variable) {
			return 0, "", false
		}
		return 0, normalized, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul {
			leftText := simplifyStandaloneFormattedExpr(n.Left, variable)
			rightText := simplifyStandaloneFormattedExpr(n.Right, variable)
			if exp, ok := matchSeriesBasePowerText(leftText, base); ok {
				return exp, rightText, true
			}
			if exp, ok := matchSeriesBasePowerText(rightText, base); ok {
				return exp, leftText, true
			}
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			exp, coeff, ok := extractDisplayedSeriesTerm(n.Expr, variable, base)
			if !ok {
				return 0, "", false
			}
			if coeff == "0" {
				return exp, coeff, true
			}
			return exp, simplifyLaurentCoefficientText("-("+coeff+")", variable), true
		}
	}
	if exp, ok := matchSeriesBasePowerText(normalized, base); ok {
		return exp, "1", true
	}
	return 0, "", false
}

func matchSeriesBasePowerText(text, base string) (int, bool) {
	compact := strings.ReplaceAll(strings.TrimSpace(text), " ", "")
	baseCompact := strings.ReplaceAll(strings.TrimSpace(base), " ", "")
	if compact == baseCompact {
		return 1, true
	}
	if compact == "("+baseCompact+")" {
		return 1, true
	}
	if strings.HasPrefix(compact, baseCompact+"^") {
		expText := strings.TrimPrefix(compact, baseCompact+"^")
		exp, err := parseStandaloneExpr(expText)
		if err != nil {
			return 0, false
		}
		rat, ok := evalNumericRat(exp)
		if !ok || rat == nil || !rat.IsInt() {
			return 0, false
		}
		return int(rat.Num().Int64()), true
	}
	if strings.HasPrefix(compact, "1/("+baseCompact+")") {
		return -1, true
	}
	if strings.HasPrefix(compact, "1/("+baseCompact+"^") && strings.HasSuffix(compact, ")") {
		expText := strings.TrimSuffix(strings.TrimPrefix(compact, "1/("+baseCompact+"^"), ")")
		exp, err := parseStandaloneExpr(expText)
		if err != nil {
			return 0, false
		}
		rat, ok := evalNumericRat(exp)
		if !ok || rat == nil || !rat.IsInt() {
			return 0, false
		}
		return -int(rat.Num().Int64()), true
	}
	return 0, false
}

func filterLaurentTextCoefficients(coeffs map[int]string, leftOrder, rightOrder int) map[int]string {
	out := make(map[int]string)
	for exp, coeff := range coeffs {
		if exp < -leftOrder || exp > rightOrder {
			continue
		}
		out[exp] = coeff
	}
	return out
}

func laurentPoleCorrectedExpr(parsed ast.Expr, variable string, pointAST ast.Expr, poleOrder int) string {
	baseAST := ast.NewSub(ast.NewVariable(variable), cloneExprAST(pointAST))
	corrected := cloneExprAST(parsed)
	if poleOrder > 0 {
		power := ast.Expr(baseAST)
		if poleOrder > 1 {
			power = ast.NewPower(cloneExprAST(baseAST), ast.NewNumberLiteral(big.NewRat(int64(poleOrder), 1)))
		}
		corrected = ast.NewMul(power, corrected)
	}
	corrected = normalizeStandaloneExpr(corrected, variable)
	corrected = cancelExactLaurentBasePowers(corrected, baseAST, variable)
	return simplifyStandaloneFormattedExpr(corrected, variable)
}

func containsDirectZeroDenominator(expr ast.Expr) bool {
	if expr == nil {
		return false
	}
	switch n := expr.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryDiv {
			if rat, ok := evalNumericRat(n.Right); ok && rat != nil && rat.Sign() == 0 {
				return true
			}
		}
		return containsDirectZeroDenominator(n.Left) || containsDirectZeroDenominator(n.Right)
	case *ast.UnaryExpr:
		return containsDirectZeroDenominator(n.Expr)
	case *ast.CallExpr:
		for _, arg := range n.Args {
			if containsDirectZeroDenominator(arg) {
				return true
			}
		}
	}
	return false
}

type pointEvaluationStatus int

const (
	pointEvaluationUnknown pointEvaluationStatus = iota
	pointEvaluationZero
	pointEvaluationNonzero
)

func hasExplicitNonzeroOverZeroLimitObstruction(exprText, variable string, pointAST ast.Expr) bool {
	parsed, err := parseStandaloneExpr(exprText)
	if err != nil {
		return false
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	numFactors, denFactors, ok := collectMulDivFactorsForCancellation(parsed, false)
	if !ok || len(denFactors) == 0 {
		return false
	}
	if evalProductAtPointStatus(denFactors, variable, pointAST) != pointEvaluationZero {
		return false
	}
	return evalProductAtPointStatus(numFactors, variable, pointAST) == pointEvaluationNonzero
}

func evalProductAtPointStatus(factors []ast.Expr, variable string, pointAST ast.Expr) pointEvaluationStatus {
	if len(factors) == 0 {
		return pointEvaluationNonzero
	}
	unknown := false
	for _, factor := range factors {
		switch evalExprAtPointStatus(factor, variable, pointAST) {
		case pointEvaluationZero:
			return pointEvaluationZero
		case pointEvaluationUnknown:
			unknown = true
		}
	}
	if unknown {
		return pointEvaluationUnknown
	}
	return pointEvaluationNonzero
}

func evalExprAtPointStatus(expr ast.Expr, variable string, pointAST ast.Expr) pointEvaluationStatus {
	return evalExprAtPointStatusMode(expr, variable, pointAST, false)
}

// evalExprAtPointStatusMode is evalExprAtPointStatus with the simplifier and the builder run in the
// caller's radical mode (see parseStandaloneRationalMode). A refused build is "unknown".
func evalExprAtPointStatusMode(expr ast.Expr, variable string, pointAST ast.Expr, branchSafe bool) pointEvaluationStatus {
	substituted := substituteSymbolAST(cloneExprAST(expr), variable, cloneExprAST(pointAST))
	text := simplifyStandaloneFormattedExprMode(substituted, variable, branchSafe)
	if rf, builder, err := parseStandaloneRationalMode(text, variable, branchSafe); err == nil && rf != nil && !containsVarInRationalFunc(rf, variable) {
		if builder != nil && IsZeroInField(rf, builder.Field) {
			return pointEvaluationZero
		}
		if rf.IsZero() {
			return pointEvaluationZero
		}
		return pointEvaluationNonzero
	}
	if !isFiniteLaurentLimit(text, variable) {
		return pointEvaluationUnknown
	}
	if strings.TrimSpace(text) == "0" {
		return pointEvaluationZero
	}
	return pointEvaluationNonzero
}

func cancelExactLaurentBasePowers(expr, base ast.Expr, variable string) ast.Expr {
	numFactors, denFactors, ok := collectMulDivFactorsForCancellation(expr, false)
	if !ok {
		return expr
	}
	base = normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(base)), variable)
	baseExpNum := 0
	baseExpDen := 0
	otherNum := make([]ast.Expr, 0, len(numFactors))
	otherDen := make([]ast.Expr, 0, len(denFactors))
	for _, factor := range numFactors {
		if exp, ok := extractLaurentBasePowerFactor(factor, base, variable); ok {
			baseExpNum += exp
			continue
		}
		otherNum = append(otherNum, factor)
	}
	for _, factor := range denFactors {
		if exp, ok := extractLaurentBasePowerFactor(factor, base, variable); ok {
			baseExpDen += exp
			continue
		}
		otherDen = append(otherDen, factor)
	}
	netExp := baseExpNum - baseExpDen
	if netExp > 0 {
		otherNum = append(otherNum, laurentBasePowerAST(base, netExp))
	} else if netExp < 0 {
		otherDen = append(otherDen, laurentBasePowerAST(base, -netExp))
	}
	return normalizeStandaloneExpr(rebuildMulDivExpr(otherNum, otherDen), variable)
}

func extractLaurentBasePowerFactor(factor, base ast.Expr, variable string) (int, bool) {
	factor = normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(factor)), variable)
	if ast.FormatS(factor) == ast.FormatS(base) {
		return 1, true
	}
	pow, ok := factor.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return 0, false
	}
	left := normalizeStandaloneExpr(rewriteNeutralElements(cloneExprAST(pow.Left)), variable)
	if ast.FormatS(left) != ast.FormatS(base) {
		return 0, false
	}
	expRat, ok := evalNumericRat(pow.Right)
	if !ok || expRat == nil || !expRat.IsInt() {
		return 0, false
	}
	exp := new(big.Int).Set(expRat.Num())
	if !exp.IsInt64() || exp.Sign() <= 0 {
		return 0, false
	}
	return int(exp.Int64()), true
}

func laurentBasePowerAST(base ast.Expr, exp int) ast.Expr {
	if exp <= 1 {
		return cloneExprAST(base)
	}
	return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(big.NewRat(int64(exp), 1)))
}
