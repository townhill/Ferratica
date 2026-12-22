package polynomial

// Branch cuts through the expansion point of the complex Laurent commands (Ferratica-1kxx3).
//
// A Laurent expansion needs f holomorphic on a punctured disk about the point. sqrt(z-1) at 0 is
// not: its principal branch jumps across z < 1, although it is analytic there on the real line. The
// real-line commands (series, series_coeff, inverse_series) keep the one-sided reading; the complex
// commands parse through parseComplexLaurentInputs, which declines.
//
// The cuts are those of the NIST Handbook 4.2(i), 4.23(ii), 4.37(ii) and 6.2(i), 6.2(ii); arccot,
// arcsec, arccsc and their hyperbolic forms are the base functions at the reciprocal argument.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

type laurentBranchCutError struct {
	atom     string
	variable string
	point    string
	// proved is set when the jump of the atom is known to be a jump of the whole expression.
	proved bool
}

func (e *laurentBranchCutError) Error() string {
	return fmt.Sprintf("%s is not certified holomorphic near %s = %s: a branch cut passes through the point, so there is no Laurent expansion of the principal value", e.atom, e.variable, e.point)
}

const branchCutSingularity = "non-isolated (a branch cut passes through the point)"

// parseComplexLaurentInputs is parseLaurentPointInputs for a complex variable. It declines when a
// branch cut passes through the point.
func parseComplexLaurentInputs(expr, variable, pointExpr string) (ast.Expr, ast.Expr, error) {
	parsed, pointAST, err := parseLaurentAnnulusInputs(expr, variable, pointExpr)
	if err != nil {
		return nil, nil, err
	}
	return mergeSquareRootsNear(logExpOnSheetOf(parsed, variable, pointAST), variable, pointAST), pointAST, nil
}

// parseLaurentAnnulusInputs is parseComplexLaurentInputs without the rewrites that hold near the point
// only: on an annulus about it log(exp(z)) may take several sheets.
func parseLaurentAnnulusInputs(expr, variable, pointExpr string) (ast.Expr, ast.Expr, error) {
	_, pointAST, err := parseLaurentPointInputs(expr, variable, pointExpr)
	if err != nil {
		return nil, nil, err
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeComplexFunctionExpr(rewriteComplexLiteralsForDisplay(parsed), variable)
	if cut := laurentBranchCutThrough(parsed, variable, pointAST); cut != nil {
		return nil, nil, cut
	}
	return parsed, pointAST, nil
}

func parseComplexLaurentSeriesInputs(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr string) (ast.Expr, ast.Expr, int, int, error) {
	_, _, leftOrder, rightOrder, err := parseLaurentSeriesInputs(expr, variable, pointExpr, leftOrderExpr, rightOrderExpr)
	if err != nil {
		return nil, nil, 0, 0, err
	}
	parsed, pointAST, err := parseComplexLaurentInputs(expr, variable, pointExpr)
	return parsed, pointAST, leftOrder, rightOrder, err
}

func laurentBranchCutThrough(expr ast.Expr, variable string, point ast.Expr) *laurentBranchCutError {
	atoms := laurentCutAtomsAt(expr, variable, point)
	if len(atoms) == 0 || evenInEveryCutRoot(expr, atoms, variable, point) {
		return nil
	}
	return &laurentBranchCutError{
		atom:     ast.Format(atoms[0].node),
		variable: variable,
		point:    ast.Format(point),
		proved:   jumpsAcrossCutAt(expr, variable, point),
	}
}

// laurentCutAtomsAt lists the calls and powers that are not certified holomorphic near the point
// because of a cut. A radical whose argument is 0 at the point is left to laurentBranchPoint.
func laurentCutAtomsAt(expr ast.Expr, variable string, point ast.Expr) []laurentBranchAtom {
	if expr == nil || !containsVariable(expr, variable) {
		return nil
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return laurentCutAtomsAt(n.Expr, variable, point)
	case *ast.BinaryExpr:
		out := append(laurentCutAtomsAt(n.Left, variable, point), laurentCutAtomsAt(n.Right, variable, point)...)
		if n.Op != ast.BinaryPow || !containsVariable(n.Left, variable) {
			return out
		}
		exponent, rational := evalNumericRationalConstant(n.Right)
		if rational && exponent.IsInt() || !argumentOnCutAt(n.Left, negativeRealCut, variable, point) {
			return out
		}
		atom := laurentBranchAtom{node: n, argument: n.Left}
		if rational && exponent.Denom().Cmp(big.NewInt(2)) == 0 && exponent.Num().IsInt64() {
			atom.halfPower = exponent.Num().Int64()
		}
		return append(out, atom)
	case *ast.CallExpr:
		var out []laurentBranchAtom
		for _, arg := range n.Args {
			out = append(out, laurentCutAtomsAt(arg, variable, point)...)
		}
		if n.Callee == nil || len(n.Args) == 0 {
			return out
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		argument := n.Args[len(n.Args)-1]
		if !containsVariable(argument, variable) {
			return out
		}
		cut := principalCutOf(name, n.Args)
		if !isNowhereHolomorphic(name) && (cut == nil || !argumentOnCutAt(argument, cut, variable, point)) {
			return out
		}
		atom := laurentBranchAtom{node: n, argument: argument}
		if name == "sqrt" {
			atom.halfPower = 1
		}
		return append(out, atom)
	}
	return nil
}

func isNowhereHolomorphic(name string) bool {
	switch name {
	case "abs", "modulus", "re", "im", "conj", "conjugate", "arg", "sgn", "sign", "signum", "floor", "ceil", "ceiling", "heaviside":
		return true
	}
	return false
}

// branchCutTest reports that the value lies on a cut. offsets[k] is the sign of (value - k) for
// k = -1, 0, 1, read along the axis of the cut.
type branchCutTest struct {
	imaginary bool
	contains  func(minusOne, zero, one int) bool
	// unbounded cuts reach infinity, so a pole of the argument meets them.
	unbounded bool
}

var (
	negativeRealCut = &branchCutTest{unbounded: true, contains: func(_, zero, _ int) bool { return zero < 0 }}
	nonPositiveCut  = &branchCutTest{unbounded: true, contains: func(_, zero, _ int) bool { return zero <= 0 }}
	belowOneCut     = &branchCutTest{unbounded: true, contains: func(_, _, one int) bool { return one <= 0 }}
	aboveOneCut     = &branchCutTest{unbounded: true, contains: func(_, _, one int) bool { return one >= 0 }}
	outsideUnitCut  = &branchCutTest{unbounded: true, contains: outsideUnit}
	insideUnitCut   = &branchCutTest{contains: insideUnit}
	outsideUnitIm   = &branchCutTest{unbounded: true, imaginary: true, contains: outsideUnit}
	insideUnitIm    = &branchCutTest{imaginary: true, contains: insideUnit}
	sechInverseCut  = &branchCutTest{unbounded: true, contains: func(_, zero, one int) bool { return zero <= 0 || one >= 0 }}
)

func outsideUnit(minusOne, _, one int) bool { return minusOne <= 0 || one >= 0 }
func insideUnit(minusOne, _, one int) bool  { return minusOne >= 0 && one <= 0 }

func principalCutOf(name string, args []ast.Expr) *branchCutTest {
	switch name {
	case "sqrt", "cbrt":
		return negativeRealCut // the branch point 0 is laurentBranchPoint's
	case "log", "ln", "ei", "expintegralei", "e1", "expint", "ci", "chi", "cosintegral", "coshintegral", "gammainc", "gammaupper":
		return nonPositiveCut
	case "acosh", "arccosh", "arcosh", "li", "logintegral":
		return belowOneCut
	case "asin", "arcsin", "acos", "arccos", "atanh", "arctanh", "artanh":
		return outsideUnitCut
	case "atan", "arctan", "asinh", "arcsinh", "arsinh":
		return outsideUnitIm
	case "acot", "arccot", "acsch", "arccsch", "arcsch":
		return insideUnitIm
	case "asec", "arcsec", "acsc", "arccsc", "acoth", "arccoth", "arcoth":
		return insideUnitCut
	case "asech", "arcsech", "arsech":
		return sechInverseCut
	case "polylog", "dilog", "li2", "hypergeometric2f1", "hyp2f1":
		return aboveOneCut
	}
	if isBesselLikeName(name) && len(args) == 2 {
		// J and I of integer order are entire.
		if order, ok := evalNumericRationalConstant(args[0]); !isBesselBranchCutLikeName(name) && ok && order.IsInt() {
			return nil
		}
		return nonPositiveCut
	}
	if isHypergeometricULikeName(name) || isWhittakerLikeName(name) {
		return nonPositiveCut
	}
	return nil
}

// argumentOnCutAt reports that the argument lies on the cut at the point, or that this could not be
// decided. With a symbolic parameter it reports a cut only when every real value of the parameter puts
// the argument on it (-a^2 - 1); otherwise the parameter is generic: log(z+a) is expanded at 0 for the a
// that are off the cut.
func argumentOnCutAt(argument ast.Expr, cut *branchCutTest, variable string, point ast.Expr) bool {
	at := substituteSymbolAST(cloneExprAST(argument), variable, point)
	if laurentConstantUndefined(at) {
		return cut.unbounded
	}
	value, err := evalStandaloneComplexConstExpr(normalizeStandaloneExprMode(at, variable, true))
	if err != nil {
		return errors.Is(err, errConstantSignUndecided) || onCutForEveryParameter(at, cut)
	}
	along, across := value.Re, value.Im
	if cut.imaginary {
		along, across = across, along
	}
	if sign, err := realExprSign(across); err != nil {
		return errors.Is(err, errConstantSignUndecided)
	} else if sign != 0 {
		return false
	}
	var signs [3]int
	for k := range signs {
		sign, err := realExprSign(ast.NewSub(along, ast.NewNumberLiteral(big.NewRat(int64(k-1), 1))))
		if err != nil {
			return errors.Is(err, errConstantSignUndecided)
		}
		signs[k] = sign
	}
	return cut.contains(signs[0], signs[1], signs[2])
}

// onCutForEveryParameter certifies that a real value with parameters lies on a cut of the real axis.
func onCutForEveryParameter(at ast.Expr, cut *branchCutTest) bool {
	symbols := map[string]bool{}
	collectSymbolNames(at, symbols)
	vars := sortedKeys(symbols)
	if cut.imaginary || !realOnRealLine(at, vars) {
		return false
	}
	var signs [3][]int
	for k := range signs {
		above := normalizeStandaloneExprMode(ast.NewSub(at, ast.NewNumberLiteral(big.NewRat(int64(k-1), 1))), "", true)
		below := normalizeStandaloneExprMode(ast.NewSub(ast.NewNumberLiteral(big.NewRat(int64(k-1), 1)), at), "", true)
		switch {
		case positiveDomain(above, vars) == domainWholeSpace:
			signs[k] = []int{1}
		case positiveDomain(below, vars) == domainWholeSpace:
			signs[k] = []int{-1}
		default:
			signs[k] = []int{-1, 0, 1}
		}
	}
	for _, minusOne := range signs[0] {
		for _, zero := range signs[1] {
			for _, one := range signs[2] {
				if minusOne >= zero && zero >= one && !cut.contains(minusOne, zero, one) {
					return false
				}
			}
		}
	}
	return true
}

// evenInEveryCutRoot certifies that no sign of a square root on its cut changes the value of expr,
// as in cos(sqrt(z)) at -1.
func evenInEveryCutRoot(expr ast.Expr, atoms []laurentBranchAtom, variable string, point ast.Expr) bool {
	roots := map[string]string{}
	for _, atom := range atoms {
		if atom.halfPower == 0 || len(laurentCutAtomsAt(atom.argument, variable, point)) > 0 {
			return false
		}
		if key := ast.Format(atom.argument); roots[key] == "" {
			roots[key] = fmt.Sprintf("branchCutRoot%d", len(roots))
		}
	}
	inRoots := mapExprAST(expr, func(n ast.Expr) ast.Expr {
		for _, atom := range atoms {
			if sameExprAST(n, atom.node) {
				root := &ast.Symbol{Name: roots[ast.Format(atom.argument)]}
				return ast.NewPower(root, ast.NewNumberLiteral(big.NewRat(atom.halfPower, 1)))
			}
		}
		return n
	})
	for _, root := range roots {
		if parityUnderSignChange(inRoots, []string{root}) != parityEven {
			return false
		}
	}
	return true
}

// logExpOnSheetOf writes log(exp(u)) as u + 2*pi*i*K, with the value K = floor((pi - Im u)/(2*pi))
// at the point (Corless-Jeffrey 1996, eq. (5)-(6), p.29). The caller has excluded the cuts, so K is
// constant near the point. An Im u too close to a cut for floating point is left alone.
func logExpOnSheetOf(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	const margin = 1e-6
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		call, ok := n.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "log") || !isExponentialCall(call.Args[0]) {
			return n
		}
		u := call.Args[0].(*ast.CallExpr).Args[0]
		value, err := evaluateConditionExprAtPoint(u, variable, point)
		if err != nil {
			return n
		}
		im, err := evalNumericExprFloat64(value.Im, nil)
		if err != nil {
			return n
		}
		turns := (math.Pi - im) / (2 * math.Pi)
		if math.Abs(turns-math.Round(turns)) < margin || math.Abs(turns) > 1e9 {
			return n
		}
		k := int64(math.Floor(turns))
		if k == 0 {
			return u
		}
		shift := ast.NewMul(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2*k, 1)), &ast.Symbol{Name: "pi"}), &ast.Symbol{Name: "i"})
		return ast.NewAdd(u, shift)
	})
}

// mergeSquareRootsNear writes sqrt(a)*sqrt(b) and sqrt(a)/sqrt(b) as +-sqrt(a*b) and +-sqrt(a/b), with
// the sign that holds at the point. Both sides are holomorphic near it when a, b and the merged
// radicand are off the cut and not 0 there, and their squares agree, so the sign is constant.
func mergeSquareRootsNear(expr ast.Expr, variable string, point ast.Expr) ast.Expr {
	offCut := func(u ast.Expr) bool {
		value, err := evaluateConditionExprAtPoint(u, variable, point)
		if err != nil {
			return false
		}
		onCut, err := complexExprIsOnNonPositiveRealAxis(value)
		return err == nil && !onCut
	}
	return mapExprAST(expr, func(n ast.Expr) ast.Expr {
		product, ok := n.(*ast.BinaryExpr)
		if !ok || product.Op != ast.BinaryMul && product.Op != ast.BinaryDiv {
			return n
		}
		a, okA := squareRootArgument(product.Left)
		b, okB := squareRootArgument(product.Right)
		if !okA || !okB || !containsVariable(a, variable) || !containsVariable(b, variable) {
			return n
		}
		radicand := &ast.BinaryExpr{Op: product.Op, Left: a, Right: b}
		if !offCut(a) || !offCut(b) || !offCut(radicand) {
			return n
		}
		merged := ast.NewCall("sqrt", radicand)
		ratio, ok := principalValue256(substituteSymbolAST(ast.NewDiv(cloneExprAST(n), cloneExprAST(merged)), variable, point))
		if !ok {
			return n
		}
		if ratio.re.Sign() < 0 {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: merged}
		}
		return merged
	})
}
