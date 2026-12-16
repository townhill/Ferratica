package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"math/big"
	"strings"
)

// TrigNumeratorDecomposition decomposes integrands of the form
// (a*sin(x) + b*cos(x) + c) / (d + e*sin(x) + f*cos(x))
//
// The technique writes the numerator as:
//
//	N = A*D + B*D' + K
//
// where D is the denominator and D' = d(D)/dx.
//
// This gives:
//
//	∫ N/D dx = A*x + B*log|D| + K*∫1/D dx
//
// For the specific case (a*sin + b*cos)/(c + d*sin):
//
//	D = c + d*sin(x)
//	D' = d*cos(x)
//	N = a*sin(x) + b*cos(x)
//
//	a*sin + b*cos = A*(c + d*sin) + B*d*cos + K
//
//	Matching coefficients:
//	sin: a = A*d        → A = a/d
//	cos: b = B*d        → B = b/d
//	const: 0 = A*c + K  → K = -A*c = -a*c/d
//
// Result: ∫(a*sin+b*cos)/(c+d*sin) dx = (a/d)*x + (b/d)*log|c+d*sin| + (-a*c/d)*∫1/(c+d*sin) dx
type TrigDecompResult struct {
	// PolynomialCoeff is A: coefficient of x in the result
	PolynomialCoeff *big.Rat
	// LogCoeff is B: coefficient of log|denominator|
	LogCoeff *big.Rat
	// RemainderCoeff is K: coefficient of ∫1/denominator dx
	RemainderCoeff *big.Rat
	// OriginalDenomConst is c in c + d*sin(x)
	OriginalDenomConst *big.Rat
	// OriginalDenomSinCoeff is d in c + d*sin(x)
	OriginalDenomSinCoeff *big.Rat
	// OriginalDenomCosCoeff is f in c + d*sin(x) + f*cos(x)
	OriginalDenomCosCoeff *big.Rat
}

// DecomposeTrigNumerator performs the decomposition for (a*sin + b*cos)/(c + d*sin)
// Returns nil if the form doesn't match or d=0.
func DecomposeTrigNumerator(numSinCoeff, numCosCoeff, denConst, denSinCoeff *big.Rat) *TrigDecompResult {
	return DecomposeTrigNumeratorGeneral(numSinCoeff, numCosCoeff, nil, denConst, denSinCoeff, nil)
}

// DecomposeTrigNumeratorGeneral decomposes
//
//	(a*sin(x)+b*cos(x)+n)/(c+d*sin(x)+f*cos(x))
//
// by writing the numerator as A*D + B*D' + K, where
// D=c+d*sin(x)+f*cos(x) and D'=d*cos(x)-f*sin(x).  This is the exact
// same-argument rational-trig reduction that leaves only K*∫1/D dx for the
// Weierstrass rational path.
func DecomposeTrigNumeratorGeneral(numSinCoeff, numCosCoeff, numConst, denConst, denSinCoeff, denCosCoeff *big.Rat) *TrigDecompResult {
	// Default to 0 if nil
	a := numSinCoeff
	if a == nil {
		a = big.NewRat(0, 1)
	}
	b := numCosCoeff
	if b == nil {
		b = big.NewRat(0, 1)
	}
	n := numConst
	if n == nil {
		n = big.NewRat(0, 1)
	}
	c := denConst
	if c == nil {
		c = big.NewRat(0, 1)
	}
	d := denSinCoeff
	if d == nil {
		d = big.NewRat(0, 1)
	}
	f := denCosCoeff
	if f == nil {
		f = big.NewRat(0, 1)
	}
	disc := new(big.Rat).Add(new(big.Rat).Mul(d, d), new(big.Rat).Mul(f, f))
	if disc.Sign() == 0 {
		return nil
	}

	// Solve [d -f; f d] [A;B] = [a;b].
	A := new(big.Rat).Quo(new(big.Rat).Add(new(big.Rat).Mul(a, d), new(big.Rat).Mul(b, f)), disc)

	B := new(big.Rat).Quo(new(big.Rat).Sub(new(big.Rat).Mul(b, d), new(big.Rat).Mul(a, f)), disc)

	// K = n - A*c.
	K := new(big.Rat).Sub(n, new(big.Rat).Mul(A, c))

	return &TrigDecompResult{
		PolynomialCoeff:       A,
		LogCoeff:              B,
		RemainderCoeff:        K,
		OriginalDenomConst:    c,
		OriginalDenomSinCoeff: d,
		OriginalDenomCosCoeff: f,
	}
}

// ExtractTrigCoefficients extracts sin and cos coefficients from a simple expression
// of the form a*sin(x) + b*cos(x) + c.
// Returns (sinCoeff, cosCoeff, constTerm, ok)
func ExtractTrigCoefficients(expr string, trigVar string) (*big.Rat, *big.Rat, *big.Rat, bool) {
	// Parse the expression using the parser package
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, nil, nil, false
	}

	// Try to identify sin, cos, and constant terms
	sinCoeff := big.NewRat(0, 1)
	cosCoeff := big.NewRat(0, 1)
	constTerm := big.NewRat(0, 1)

	ok := extractTrigCoeffsFromAST(parsed, trigVar, sinCoeff, cosCoeff, constTerm)
	if !ok {
		return nil, nil, nil, false
	}

	return sinCoeff, cosCoeff, constTerm, true
}

// extractTrigCoeffsFromAST recursively extracts trig coefficients from an AST node
func extractTrigCoeffsFromAST(node ast.Expr, trigVar string, sinCoeff, cosCoeff, constTerm *big.Rat) bool {
	if node == nil {
		return false
	}

	switch n := node.(type) {
	case *ast.NumberLiteral:
		// Constant term
		if n.Value != nil {
			constTerm.Add(constTerm, n.Value)
		}
		return true

	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			// Negation
			subSin := big.NewRat(0, 1)
			subCos := big.NewRat(0, 1)
			subConst := big.NewRat(0, 1)
			if !extractTrigCoeffsFromAST(n.Expr, trigVar, subSin, subCos, subConst) {
				return false
			}
			sinCoeff.Sub(sinCoeff, subSin)
			cosCoeff.Sub(cosCoeff, subCos)
			constTerm.Sub(constTerm, subConst)
			return true
		} else if n.Op == ast.UnaryPlus {
			return extractTrigCoeffsFromAST(n.Expr, trigVar, sinCoeff, cosCoeff, constTerm)
		}
		return false

	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			// Addition
			if !extractTrigCoeffsFromAST(n.Left, trigVar, sinCoeff, cosCoeff, constTerm) {
				return false
			}
			return extractTrigCoeffsFromAST(n.Right, trigVar, sinCoeff, cosCoeff, constTerm)

		case ast.BinarySub:
			// Subtraction
			if !extractTrigCoeffsFromAST(n.Left, trigVar, sinCoeff, cosCoeff, constTerm) {
				return false
			}
			subSin := big.NewRat(0, 1)
			subCos := big.NewRat(0, 1)
			subConst := big.NewRat(0, 1)
			if !extractTrigCoeffsFromAST(n.Right, trigVar, subSin, subCos, subConst) {
				return false
			}
			sinCoeff.Sub(sinCoeff, subSin)
			cosCoeff.Sub(cosCoeff, subCos)
			constTerm.Sub(constTerm, subConst)
			return true

		case ast.BinaryMul:
			// Multiplication: c * sin(x) or c * cos(x)
			// Check if one side is a number and other is sin/cos
			if leftNum, ok := n.Left.(*ast.NumberLiteral); ok {
				return addTrigTermWithCoeffAST(n.Right, trigVar, leftNum.Value, sinCoeff, cosCoeff, constTerm)
			}
			if rightNum, ok := n.Right.(*ast.NumberLiteral); ok {
				return addTrigTermWithCoeffAST(n.Left, trigVar, rightNum.Value, sinCoeff, cosCoeff, constTerm)
			}
			return false
		}
		return false

	case *ast.CallExpr:
		// Function call: sin(x) or cos(x)
		one := big.NewRat(1, 1)
		return addTrigTermWithCoeffAST(node, trigVar, one, sinCoeff, cosCoeff, constTerm)

	default:
		return false
	}
}

// addTrigTermWithCoeffAST adds a coefficient to the appropriate accumulator
func addTrigTermWithCoeffAST(node ast.Expr, trigVar string, coeff *big.Rat, sinCoeff, cosCoeff, constTerm *big.Rat) bool {
	if node == nil || coeff == nil {
		return false
	}

	if call, ok := node.(*ast.CallExpr); ok {
		if call.Callee == nil || len(call.Args) != 1 {
			return false
		}
		// Check the argument is just the variable
		argSym, ok := call.Args[0].(*ast.Symbol)
		if !ok || argSym.Name != trigVar {
			return false
		}

		switch call.Callee.Name {
		case "sin":
			sinCoeff.Add(sinCoeff, coeff)
			return true
		case "cos":
			cosCoeff.Add(cosCoeff, coeff)
			return true
		}
	}

	if num, ok := node.(*ast.NumberLiteral); ok {
		// Just a constant
		product := new(big.Rat).Mul(coeff, num.Value)
		constTerm.Add(constTerm, product)
		return true
	}

	return false
}

// TryTrigDecomposition attempts to decompose a trig integral and returns simpler parts
// Returns (polyPart, logArg, logCoeff, remainderCoeff, ok)
// If successful, the integral is:
//
//	polyPart*x + logCoeff*log(logArg) + remainderCoeff*∫1/den dx
func TryTrigDecomposition(numExpr, denExpr string, trigVar string) (*big.Rat, string, *big.Rat, *big.Rat, bool) {
	// Extract numerator coefficients
	numSin, numCos, numConst, ok := ExtractTrigCoefficients(numExpr, trigVar)
	if !ok {
		return nil, "", nil, nil, false
	}

	// Extract denominator coefficients
	denSin, denCos, denConst, ok := ExtractTrigCoefficients(denExpr, trigVar)
	if !ok {
		return nil, "", nil, nil, false
	}

	// Perform decomposition
	result := DecomposeTrigNumeratorGeneral(numSin, numCos, numConst, denConst, denSin, denCos)
	if result == nil {
		return nil, "", nil, nil, false
	}

	return result.PolynomialCoeff, denExpr, result.LogCoeff, result.RemainderCoeff, true
}

func TrySymbolicTrigDecomposition(numExpr, denExpr string, trigVar string) (string, bool) {
	numSin, numCos, numConst, ok := ExtractSymbolicTrigCoefficients(numExpr, trigVar)
	if !ok || !symbolicTrigIsZero(numConst) {
		return "", false
	}
	denSin, denCos, denConst, ok := ExtractSymbolicTrigCoefficients(denExpr, trigVar)
	if !ok || !symbolicTrigIsZero(denConst) || (symbolicTrigIsZero(denSin) && symbolicTrigIsZero(denCos)) {
		return "", false
	}

	denom := symbolicTrigAdd(symbolicTrigMul(denSin, denSin), symbolicTrigMul(denCos, denCos))
	if symbolicTrigIsZero(denom) {
		return "", false
	}
	aCoeff := symbolicTrigDiv(
		symbolicTrigAdd(symbolicTrigMul(numSin, denSin), symbolicTrigMul(numCos, denCos)),
		denom,
	)
	bCoeff := symbolicTrigDiv(
		symbolicTrigSub(symbolicTrigMul(numCos, denSin), symbolicTrigMul(numSin, denCos)),
		denom,
	)

	parts := make([]string, 0, 2)
	if !symbolicTrigIsZero(aCoeff) {
		parts = append(parts, symbolicTrigMul(aCoeff, trigVar))
	}
	if !symbolicTrigIsZero(bCoeff) {
		parts = append(parts, symbolicTrigMul(bCoeff, "log("+denExpr+")"))
	}
	if len(parts) == 0 {
		return "0", true
	}
	return strings.Join(parts, " + "), true
}

func ExtractSymbolicTrigCoefficients(expr string, trigVar string) (sinCoeff, cosCoeff, constTerm string, ok bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", "", "", false
	}
	return extractSymbolicTrigCoeffsFromAST(parsed, trigVar)
}

func extractSymbolicTrigCoeffsFromAST(node ast.Expr, trigVar string) (sinCoeff, cosCoeff, constTerm string, ok bool) {
	if node == nil {
		return "", "", "", false
	}
	switch n := node.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return "", "", "", false
		}
		return "0", "0", n.Value.RatString(), true
	case *ast.Symbol:
		if n.Name == trigVar {
			return "", "", "", false
		}
		return "0", "0", formatExpr(n), true
	case *ast.UnaryExpr:
		s, c, k, ok := extractSymbolicTrigCoeffsFromAST(n.Expr, trigVar)
		if !ok {
			return "", "", "", false
		}
		switch n.Op {
		case ast.UnaryMinus:
			return symbolicTrigNeg(s), symbolicTrigNeg(c), symbolicTrigNeg(k), true
		case ast.UnaryPlus:
			return s, c, k, true
		}
		return "", "", "", false
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			ls, lc, lk, ok := extractSymbolicTrigCoeffsFromAST(n.Left, trigVar)
			if !ok {
				return "", "", "", false
			}
			rs, rc, rk, ok := extractSymbolicTrigCoeffsFromAST(n.Right, trigVar)
			if !ok {
				return "", "", "", false
			}
			if n.Op == ast.BinarySub {
				return symbolicTrigSub(ls, rs), symbolicTrigSub(lc, rc), symbolicTrigSub(lk, rk), true
			}
			return symbolicTrigAdd(ls, rs), symbolicTrigAdd(lc, rc), symbolicTrigAdd(lk, rk), true
		case ast.BinaryMul:
			if coeff, kind, ok := symbolicTrigLinearTerm(n.Left, trigVar); ok {
				if isConstantWrtVar(n.Right, trigVar) {
					coeff = symbolicTrigMul(coeff, formatExpr(n.Right))
					return symbolicTrigCoeffByKind(coeff, kind)
				}
				return "", "", "", false
			}
			if coeff, kind, ok := symbolicTrigLinearTerm(n.Right, trigVar); ok {
				if isConstantWrtVar(n.Left, trigVar) {
					coeff = symbolicTrigMul(formatExpr(n.Left), coeff)
					return symbolicTrigCoeffByKind(coeff, kind)
				}
				return "", "", "", false
			}
			if isConstantWrtVar(n.Left, trigVar) && isConstantWrtVar(n.Right, trigVar) {
				return "0", "0", symbolicTrigMul(formatExpr(n.Left), formatExpr(n.Right)), true
			}
		}
	case *ast.CallExpr:
		if coeff, kind, ok := symbolicTrigLinearTerm(n, trigVar); ok {
			return symbolicTrigCoeffByKind(coeff, kind)
		}
		if isConstantWrtVar(n, trigVar) {
			return "0", "0", formatExpr(n), true
		}
	}
	return "", "", "", false
}

func symbolicTrigLinearTerm(node ast.Expr, trigVar string) (coeff, kind string, ok bool) {
	call, ok := node.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", "", false
	}
	arg, ok := call.Args[0].(*ast.Symbol)
	if !ok || arg.Name != trigVar {
		return "", "", false
	}
	switch strings.ToLower(strings.TrimSpace(call.Callee.Name)) {
	case "sin":
		return "1", "sin", true
	case "cos":
		return "1", "cos", true
	}
	return "", "", false
}

func symbolicTrigCoeffByKind(coeff, kind string) (sinCoeff, cosCoeff, constTerm string, ok bool) {
	switch kind {
	case "sin":
		return coeff, "0", "0", true
	case "cos":
		return "0", coeff, "0", true
	}
	return "", "", "", false
}

func symbolicTrigIsZero(s string) bool {
	return strings.TrimSpace(s) == "" || strings.TrimSpace(s) == "0"
}

func symbolicTrigParens(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return "0"
	}
	return "(" + s + ")"
}

func symbolicTrigNeg(a string) string {
	if symbolicTrigIsZero(a) {
		return "0"
	}
	return "(-1)*" + symbolicTrigParens(a)
}

func symbolicTrigAdd(a, b string) string {
	if symbolicTrigIsZero(a) {
		return strings.TrimSpace(b)
	}
	if symbolicTrigIsZero(b) {
		return strings.TrimSpace(a)
	}
	return symbolicTrigParens(a) + " + " + symbolicTrigParens(b)
}

func symbolicTrigSub(a, b string) string {
	if symbolicTrigIsZero(b) {
		return strings.TrimSpace(a)
	}
	if symbolicTrigIsZero(a) {
		return symbolicTrigNeg(b)
	}
	return symbolicTrigParens(a) + " - " + symbolicTrigParens(b)
}

func symbolicTrigMul(a, b string) string {
	if symbolicTrigIsZero(a) || symbolicTrigIsZero(b) {
		return "0"
	}
	if strings.TrimSpace(a) == "1" {
		return strings.TrimSpace(b)
	}
	if strings.TrimSpace(b) == "1" {
		return strings.TrimSpace(a)
	}
	return symbolicTrigParens(a) + "*" + symbolicTrigParens(b)
}

func symbolicTrigDiv(a, b string) string {
	if symbolicTrigIsZero(a) {
		return "0"
	}
	if strings.TrimSpace(b) == "1" {
		return strings.TrimSpace(a)
	}
	return symbolicTrigParens(a) + "/" + symbolicTrigParens(b)
}
