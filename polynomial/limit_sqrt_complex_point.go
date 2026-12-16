package polynomial

// sqrt(s^2) at a NON-REAL limit point (Ferratica-w8caq, review of PR #291).
//
// limit_principal_branch.go rewrites sqrt(s^(2k)) to abs(s)^k for a provably real s. That is the
// rule for a real variable, where s^2 >= 0 and the principal root of a non-negative real is its
// non-negative root. A limit at a non-real point (1+i, -2+i, ...) is a limit in the complex plane:
// the variable is complex near the point, s is not real there, and |s| is not sqrt(s^2) (the
// rewrite made sqrt(x^2) at 1+i "unable", where the principal value is 1+i).
//
// The exact rule is Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), sec. 5.2,
// p.32 (Aslaksen test 2): sqrt(z^2) = z exactly when -pi/2 < arg z <= pi/2, and the unwinding
// number of 2 ln z, K(2 ln z) (eq. (5), p.29), is locally constant off the cut. Since z^2 lies on
// the cut (-inf, 0] exactly when Re z = 0, a continuous s with Re s(p) != 0 keeps s(x)^2 off the
// cut on a whole neighbourhood of p, and there
//
//	sqrt(s(x)^2) = sigma * s(x),   sigma = +1 if Re s(p) > 0, -1 if Re s(p) < 0,
//
// with sigma locally constant (s^2 = (-s)^2 and -s has positive real part when s has negative real
// part). sqrt(s^(2k)) = sqrt((s^k)^2) takes sigma_k from Re(s(p)^k). If Re s(p) = 0 the value
// s(p)^2 is on the cut (including s(p) = 0), s(x)^2 reaches both sides of it, the two sides give
// +-i|s|, and NOTHING is rewritten: the radical is left for the other rules, and a limit that would
// read it by substitution declines (limitSqrtOfSquareOnCut). A value read from one side of the cut
// is never returned.
//
// s(p) is computed EXACTLY, as a Gaussian rational. A base that is not one (a free parameter, a
// transcendental function) leaves the sign undecided and the radical alone.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// limitNonRealFinitePoint is point when it is a finite limit point that is not provably real, and
// nil otherwise. nil selects the real-variable rule everywhere: a real finite point (including a
// symbolic one such as k, which is real because parameters are) and the points at infinity.
func limitNonRealFinitePoint(point ast.Expr) ast.Expr {
	if point == nil || isProvablyRealValuedExpr(point) {
		return nil
	}
	return point
}

// limitSqrtSigma is the verdict of the sign rule on one base s at a non-real point p.
type limitSqrtSigma int

const (
	// limitSigmaUnknown: s(p) is not an exact Gaussian rational (free parameter, transcendental
	// function, division by zero), so the sign of Re s(p) is not decided.
	limitSigmaUnknown limitSqrtSigma = iota
	// limitSigmaZero: s(p) = 0.
	limitSigmaZero
	// limitSigmaOnCut: Re s(p) = 0 with s(p) != 0, so s(p)^2 is a negative real on the cut.
	limitSigmaOnCut
	limitSigmaPlus
	limitSigmaMinus
)

// limitSqrtSigmaAt classifies s at the point p, with the limit variable replaced by p.
func limitSqrtSigmaAt(s ast.Expr, variable string, point ast.Expr) limitSqrtSigma {
	value := substituteSymbolAST(cloneExprAST(s), variable, cloneExprAST(point))
	re, im, ok := limitGaussianConst(value)
	if !ok {
		return limitSigmaUnknown
	}
	switch {
	case re.Sign() > 0:
		return limitSigmaPlus
	case re.Sign() < 0:
		return limitSigmaMinus
	case im.Sign() == 0:
		return limitSigmaZero
	}
	return limitSigmaOnCut
}

// limitSqrtOfComplexSquare is sqrt(coeff * |a|^k... * s^2) = sqrt(coeff) * |a|^k... * sigma * s for
// the split of a radicand whose variable-dependent part is s^2 (s the product of split.varPieces),
// at the non-real point. ok is false when the radicand carries any other factor (sqrt(s^2 * B) =
// sqrt(s^2) * sqrt(B) holds only where the arguments add without wrapping) or when sigma is not
// decided.
func limitSqrtOfComplexSquare(split limitSqrtSplit, variable string, point ast.Expr) (ast.Expr, bool) {
	if len(split.restNum) > 0 || len(split.restDen) > 0 {
		return nil, false
	}
	s := limitMulAll(split.varPieces)
	switch limitSqrtSigmaAt(s, variable, point) {
	case limitSigmaPlus:
		return limitAssembleSqrt(split, s), true
	case limitSigmaMinus:
		return limitAssembleSqrt(split, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: s}), true
	}
	return nil, false
}

// limitSqrtOfSquareOnCut reports whether expr holds a radical sqrt(s^2) (any shape
// limitSqrtOfSquaresAt reads) at which the non-real limit point leaves the sign rule undecided
// with s(p) != 0: Re s(p) = 0, where s(p)^2 is on the cut and a substituted value would be read
// from one side of it, or s(p) not exact. A radical with s(p) = 0 is not reported: sqrt(s^2) -> 0
// there. Such an expression must decline; direct substitution would return sqrt(s(p)^2), the value
// from above the cut (sqrt(i^2) = i), which is not a limit.
func limitSqrtOfSquareOnCut(expr ast.Expr, variable string, point ast.Expr) bool {
	if point == nil {
		return false
	}
	check := func(radicand ast.Expr) bool {
		split := limitSplitSqrtRadicand(radicand, variable, true)
		var s ast.Expr
		switch {
		case len(split.varPieces) > 0:
			if len(split.restNum) > 0 || len(split.restDen) > 0 {
				return false
			}
			s = limitMulAll(split.varPieces)
		case len(split.absPieces) == 0:
			root, ok := limitPerfectSquareRoot(radicand, variable, false)
			if !ok {
				return false
			}
			s = root
		default:
			return false
		}
		switch limitSqrtSigmaAt(s, variable, point) {
		case limitSigmaUnknown, limitSigmaOnCut:
			return true
		}
		return false
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && limitSqrtOfSquareOnCut(n.Expr, variable, point)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow && isRationalHalfLiteral(n.Right) && check(n.Left) {
			return true
		}
		return limitSqrtOfSquareOnCut(n.Left, variable, point) || limitSqrtOfSquareOnCut(n.Right, variable, point)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return false
		}
		if len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") && check(n.Args[0]) {
			return true
		}
		for _, arg := range n.Args {
			if limitSqrtOfSquareOnCut(arg, variable, point) {
				return true
			}
		}
	}
	return false
}

// limitGaussianConst is the exact Gaussian-rational value re + im*i of a constant expression built
// from rational literals, i, + - * / and integer powers (cvConstGaussian), or of its principal
// complex value when that collapses to one (sqrt(-1), (1+i)^2). ok is false for anything else.
func limitGaussianConst(expr ast.Expr) (re, im *big.Rat, ok bool) {
	if re, im, ok := cvConstGaussian(limitImaginaryUnitAsLiteral(expr)); ok {
		return re, im, true
	}
	cc, err := evalStandaloneComplexConstExpr(expr)
	if err != nil || cc == nil {
		return nil, nil, false
	}
	reVal, reIm, okRe := cvConstGaussian(limitImaginaryUnitAsLiteral(cc.Re))
	imVal, imIm, okIm := cvConstGaussian(limitImaginaryUnitAsLiteral(cc.Im))
	if !okRe || !okIm || reIm.Sign() != 0 || imIm.Sign() != 0 {
		return nil, nil, false
	}
	return reVal, imVal, true
}

// limitImaginaryUnitAsLiteral replaces the symbol i by the complex literal 0+1i.
func limitImaginaryUnitAsLiteral(expr ast.Expr) ast.Expr {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && isImaginaryUnitSymbolName(n.Name) {
			return ast.NewComplex(big.NewFloat(0), big.NewFloat(1))
		}
	case *ast.UnaryExpr:
		if n != nil {
			return &ast.UnaryExpr{Op: n.Op, Expr: limitImaginaryUnitAsLiteral(n.Expr)}
		}
	case *ast.BinaryExpr:
		if n != nil {
			return &ast.BinaryExpr{Op: n.Op, Left: limitImaginaryUnitAsLiteral(n.Left), Right: limitImaginaryUnitAsLiteral(n.Right)}
		}
	case *ast.CallExpr:
		if n != nil && n.Callee != nil {
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = limitImaginaryUnitAsLiteral(arg)
			}
			return ast.NewCall(n.Callee.Name, args...)
		}
	}
	return expr
}
