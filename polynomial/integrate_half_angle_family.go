package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// The family-generic pieces of the half-angle radical substitution v = C(theta)/sqrt(R), shared by
// the circular route (integrate_trig_half_angle_radical_rational.go, T = sin or cos,
// Ferratica-mdz9k) and the hyperbolic route (integrate_hyperbolic_half_angle_radical_rational.go,
// T = sinh or cosh, Ferratica-60co3): the scan of the integrand's calls, the family constants,
// the image's T, R and Jacobian factor, and the folding of the imaginary unit that the hyperbolic
// family's eps = +-i leaves in images and answers. The theorems are stated in the two route files.

// halfAngleScan is the circular or hyperbolic data of an integrand: the base function T, its
// complement C, the reciprocal call (csc, sec, csch, sech), the family constants and the shared
// argument theta. Circular (T = sin or cos): D(T(theta)) = sigma f C(theta) and C^2 = 1 - T^2.
// Hyperbolic (T = sinh or cosh): D(T) = f C, D(C) = f T and C^2 = T^2 + mu with mu = +1 (sinh) or
// -1 (cosh); see integrate_hyperbolic_half_angle_radical_rational.go.
type halfAngleScan struct {
	base       string
	complement string
	reciprocal string
	sigma      int    // circular only
	hyperbolic bool   // T = sinh or cosh
	mu         int    // hyperbolic only
	method     string // the dispatch name, for evidence reports
	theta      ast.Expr
}

// imaginaryEps reports whether the primary radicand slope is beta = +-i*alpha (T = sinh) rather than
// beta = +-alpha: 1 + i*sinh(u) = (cosh(u/2) + i*sinh(u/2))^2 is a square, 1 + sinh(u) is not. The
// csch scan of integrate_hyperbolic_csch_perfect_square.go (base "csch", never produced by
// scanHalfAngleFamily) has the same imaginary eps: a + i*a*csch(u) = a*(t + i)^2/(t^2 - 1), t = e^u.
func (s halfAngleScan) imaginaryEps() bool {
	return s.hyperbolic && (s.base == "sinh" || s.base == "csch")
}

// halfAngleFamily names the two bases of one family with their complements, reciprocal calls and
// constants (indexed alike).
type halfAngleFamily struct {
	bases      [2]string
	complement [2]string
	reciprocal [2]string
	sigma      [2]int
	mu         [2]int
	hyperbolic bool
	method     string
}

var halfAngleCircularFamily = halfAngleFamily{
	bases:      [2]string{"sin", "cos"},
	complement: [2]string{"cos", "sin"},
	reciprocal: [2]string{"csc", "sec"},
	sigma:      [2]int{1, -1},
	method:     "trig-half-angle-radical-rational",
}

var halfAngleHyperbolicFamily = halfAngleFamily{
	bases:      [2]string{"sinh", "cosh"},
	complement: [2]string{"cosh", "sinh"},
	reciprocal: [2]string{"csch", "sech"},
	mu:         [2]int{1, -1},
	hyperbolic: true,
	method:     "hyperbolic-half-angle-radical-rational",
}

// scanHalfAngleTrig is scanHalfAngleFamily for the circular family.
func scanHalfAngleTrig(root ast.Expr, variable string) (halfAngleScan, bool) {
	return scanHalfAngleFamily(root, variable, halfAngleCircularFamily)
}

// scanHalfAngleFamily finds every call of the family's bases or their reciprocals whose argument
// depends on the variable. They must share one argument (formatExpr string equality) and use only
// one of the two bases; a reciprocal counts as its base. Any other function of the variable is left
// to the later validation, which rejects it.
func scanHalfAngleFamily(root ast.Expr, variable string, fam halfAngleFamily) (halfAngleScan, bool) {
	var scan halfAngleScan
	var have [2]bool
	thetaText := ""
	bad := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if bad || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && exprDependsOnVariable(n.Args[0], variable) {
				name := strings.ToLower(n.Callee.Name)
				for k := 0; k < 2; k++ {
					if name != fam.bases[k] && name != fam.reciprocal[k] {
						continue
					}
					have[k] = true
					text := formatExpr(n.Args[0])
					if thetaText == "" {
						thetaText = text
						scan.theta = cloneExprAST(n.Args[0])
					} else if text != thetaText {
						bad = true
						return
					}
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(root)
	if bad || have[0] == have[1] || scan.theta == nil {
		return halfAngleScan{}, false
	}
	k := 0
	if have[1] {
		k = 1
	}
	scan.base, scan.complement, scan.reciprocal = fam.bases[k], fam.complement[k], fam.reciprocal[k]
	scan.sigma, scan.mu, scan.hyperbolic, scan.method = fam.sigma[k], fam.mu[k], fam.hyperbolic, fam.method
	return scan, true
}

// halfAngleImageParts returns T, R and the Jacobian factor of the image h(X), X = v:
//
//	circular:   T = eps (1 - alpha X^2),       R = alpha (2 - alpha X^2),      factor = -2 alpha sigma eps / f;
//	hyperbolic: T = (1 - mu alpha X^2) / eps,  R = alpha (2 - mu alpha X^2),   factor = 2 alpha eps / f,
//
// with eps = +-i for T = sinh (1/eps = -eps) and eps = +-1 for T = cosh (1/eps = eps); eps is the sign
// halfAngleRadicand decided, imaginary when scan.imaginaryEps(). The hyperbolic derivation is in
// integrate_hyperbolic_half_angle_radical_rational.go.
func halfAngleImageParts(scan halfAngleScan, eps int, alphaAST, slopeAST, uSquared ast.Expr) (tRepl, rImage, factor ast.Expr) {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	alphaX2 := ast.NewMul(cloneExprAST(alphaAST), cloneExprAST(uSquared))
	if !scan.hyperbolic {
		tRepl = ast.NewSub(one, alphaX2)
		if eps < 0 {
			tRepl = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), tRepl)
		}
		rImage = ast.NewMul(cloneExprAST(alphaAST), ast.NewSub(two, cloneExprAST(alphaX2)))
		scale := int64(-2) * int64(scan.sigma) * int64(eps)
		factor = ast.NewDiv(
			ast.NewMul(ast.NewNumberLiteral(big.NewRat(scale, 1)), cloneExprAST(alphaAST)),
			cloneExprAST(slopeAST),
		)
		return tRepl, rImage, factor
	}
	// Hyperbolic: 1 - mu alpha X^2 and 2 - mu alpha X^2 with mu = +1 (sinh) or -1 (cosh).
	var inner, rInner ast.Expr
	if scan.mu > 0 {
		inner, rInner = ast.NewSub(one, alphaX2), ast.NewSub(two, cloneExprAST(alphaX2))
	} else {
		inner, rInner = ast.NewAdd(one, alphaX2), ast.NewAdd(two, cloneExprAST(alphaX2))
	}
	rImage = ast.NewMul(cloneExprAST(alphaAST), rInner)
	twoAlpha := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2*int64(eps), 1)), cloneExprAST(alphaAST))
	if !scan.imaginaryEps() {
		// eps = +-1 is its own inverse.
		tRepl = inner
		if eps < 0 {
			tRepl = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), inner)
		}
		factor = ast.NewDiv(twoAlpha, cloneExprAST(slopeAST))
		return tRepl, rImage, factor
	}
	// eps = sign*i, so 1/eps = -sign*i: T = -sign*i*(1 - alpha X^2), factor = 2*sign*alpha*i/f.
	tRepl = ast.NewMul(halfAngleSignedImaginary(-eps), inner)
	factor = ast.NewDiv(ast.NewMul(twoAlpha, ast.NewVariable("i")), cloneExprAST(slopeAST))
	return tRepl, rImage, factor
}

// halfAngleFoldImaginaryFactors cancels the imaginary unit between the numerator and the denominator
// factors of the image. With eps = +-i the Jacobian factor carries eps and T = (1/eps)*(1 - alpha X^2)
// carries 1/eps, so a monomial cofactor g = t^m leaves i^(1-m) spread over the two sides of the
// fraction: csch(theta)/sqrt(a + i*a*sinh(theta)) gave (2*a*i)/((-i)*(1 - a*u^2)*(a*(2 - a*u^2))),
// which the inner pipeline integrates over Q(i)(a) and printed only as a root sum, while the i-free
// image (-2*a)/((1 - a*u^2)*(a*(2 - a*u^2))) integrates exactly (the circular route's image for
// csc(theta)/sqrt(a + a*sin(theta))). The net power i^k (k mod 4) is written as 1, i, -1 or -i by
// i^2 = -1; factors that are not a bare power of i (a sum A + B*T with the unit inside) are kept as
// they are. An identity of the image, so the theorem is unchanged.
func halfAngleFoldImaginaryFactors(image ast.Expr) ast.Expr {
	nums, dens, sign := collectMulFactors(image)
	unitPower := func(f ast.Expr) (int, bool) {
		switch n := f.(type) {
		case *ast.Symbol:
			if n.Name == "i" {
				return 1, true
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && isPureImaginaryUnitNode(n.Left) {
				if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() && lit.Num().IsInt64() {
					return int(lit.Num().Int64()), true
				}
			}
		}
		return 0, false
	}
	k, found := 0, 0
	var keepN, keepD []ast.Expr
	for _, f := range nums {
		if e, ok := unitPower(f); ok {
			k += e
			found++
			continue
		}
		keepN = append(keepN, f)
	}
	for _, f := range dens {
		if e, ok := unitPower(f); ok {
			k -= e
			found++
			continue
		}
		keepD = append(keepD, f)
	}
	if found == 0 {
		return image
	}
	switch ((k % 4) + 4) % 4 {
	case 1:
		keepN = append(keepN, ast.NewVariable("i"))
	case 2:
		sign = -sign
	case 3:
		sign = -sign
		keepN = append(keepN, ast.NewVariable("i"))
	}
	out := multiplyExprs(keepN)
	if len(keepD) > 0 {
		out = ast.NewDiv(out, multiplyExprs(keepD))
	}
	if sign < 0 {
		out = ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), out)
	}
	return out
}

// halfAngleTidyImaginaryUnit writes the powers i^k of an inner answer as 1, i, -1 or -i and folds
// the rational constants that leaves behind ((-2)*(-1) -> 2, 3*(1/3) -> 1). The inner integrator
// keeps the imaginary unit as a symbol in its constant arithmetic, so a hyperbolic image whose
// Jacobian factor carries eps = i and whose T = -i*(1 - alpha X^2) carries 1/eps came back as
// ((-2)*i^2*cosh(x))/sqrt(a + i*a*sinh(x)). Both rewrites are identities (i^2 = -1 and exact
// rational arithmetic, reduceImaginaryUnitPowers and foldAST), so an exact inner certificate still
// covers the tidied answer, and a numeric-tier answer is checked after the rewrite as before.
func halfAngleTidyImaginaryUnit(e ast.Expr) ast.Expr {
	return halfAngleTidySigns(foldAST(reduceImaginaryUnitPowers(e)))
}

// halfAngleTidySigns writes x - (-c)*y as x + c*y and x + (-c)*y as x - c*y for a negative rational
// literal c, which foldAST leaves behind when it folds i^2 = -1 into a coefficient ((-i)*A - (-1)*B).
func halfAngleTidySigns(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := halfAngleTidySigns(n.Left), halfAngleTidySigns(n.Right)
		if n.Op == ast.BinaryAdd || n.Op == ast.BinarySub {
			if m, ok := r.(*ast.BinaryExpr); ok && m.Op == ast.BinaryMul {
				if lit, isLit := extractSimpleRationalLiteral(m.Left); isLit && lit != nil && lit.Sign() < 0 {
					pos := new(big.Rat).Neg(lit)
					inner := m.Right
					if pos.Cmp(big.NewRat(1, 1)) != 0 {
						inner = ast.NewMul(ast.NewNumberLiteral(pos), m.Right)
					}
					if n.Op == ast.BinaryAdd {
						return ast.NewSub(l, inner)
					}
					return ast.NewAdd(l, inner)
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: halfAngleTidySigns(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = halfAngleTidySigns(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// halfAngleSignedImaginary is i for a positive sign and -i for a negative one.
func halfAngleSignedImaginary(sign int) ast.Expr {
	if sign < 0 {
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVariable("i")}
	}
	return ast.NewVariable("i")
}
