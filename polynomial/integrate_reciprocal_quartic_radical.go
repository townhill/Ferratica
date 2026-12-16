package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateReciprocalQuarticRadical integrates pseudo-elliptic integrals
//
//	∫ R(x) / √g(x) dx
//
// where g is a quartic whose reciprocal symmetry lets the classical Abel/Chebyshev
// substitution t = x + 1/x (palindromic g) or t = x − 1/x (skew-palindromic g)
// collapse the genus-1 radical √g = x·√Q(t) to a quadratic radical and reduce the
// whole integrand to ∫ S(t)/√Q(t) dt — an elementary √-quadratic-rational integral
// dispatched to the existing rational-of-√-quadratic machinery. The canonical member
// is ∫(1−x²)/((1+x²)√(1+x⁴)) dx, which under t=x+1/x becomes ∫−dt/(t√(t²−2)).
//
// This complements tryIntegratePseudoEllipticLog, which handles the polynomial
// p(x)/√g case whose primitive is a single real log κ·log(A+B√g). Here R is a genuine
// rational function (with finite poles, e.g. the 1/(1+x²) above), so the primitive is
// an arctan/atanh from the √-quadratic-rational integral rather than a Pell log.
//
// Scope and correctness. g must satisfy g(x)=x²·Q(x±1/x) for a quadratic Q — i.e. be
// (skew-)palindromic of degree 4 — and the prefactor S(t)=R(x)·x/(x²∓1) must reduce
// to a rational function of t, tested exactly by conjugate symmetry in the order-2
// extension K(t)[x]/(x²−t·x±1), with K=ℚ or ℚ(parameters). The original rational
// route retains its numeric back-substitution check. The coefficient-field route
// proves the reduction and transports the signed radical algebraically; independent
// complex AD regression tests check its printed primitives on both sheets.
func tryIntegrateReciprocalQuarticRadical(expr ast.Expr, variable string) (string, bool) {
	if out, ok := tryIntegrateReciprocalQuarticRadicalRational(expr, variable); ok {
		return out, true
	}
	return tryIntegrateReciprocalQuarticRadicalOverField(expr, variable)
}

func tryIntegrateReciprocalQuarticRadicalRational(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) {
		return "", false
	}

	g, rNum, rDen, ok := extractRationalOverQuarticRadical(expr, variable)
	if !ok {
		return "", false
	}

	// Candidate substitutions, by the minimal polynomial x² − t·x + δ of x over ℚ(t):
	//   δ = +1 ↔ t = x + 1/x (palindromic g),   δ = −1 ↔ t = x − 1/x (skew-palindromic g).
	for _, delta := range []int64{1, -1} {
		Q, okQ := quarticToQuadraticInT(g, delta)
		if !okQ {
			continue
		}
		if out, okR := reciprocalSubstituteAndIntegrate(expr, variable, g, rNum, rDen, Q, delta); okR {
			return out, true
		}
	}
	return "", false
}

// extractRationalOverQuarticRadical builds the differential field for expr and, when it
// is a single degree-2 radical extension y²=g with g a squarefree quartic and the
// integrand is purely R(x)/√g (no separate rational part), returns g and the rational
// prefactor R = rNum/rDen. Mirrors the extraction in tryIntegratePseudoEllipticLog but
// keeps R rational (that routine instead requires R to be a polynomial).
func extractRationalOverQuarticRadical(expr ast.Expr, variable string) (g, rNum, rDen uPoly, ok bool) {
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil {
		return nil, nil, nil, false
	}
	field := builder.Field
	if len(field.Extensions) != 1 {
		return nil, nil, nil, false
	}
	ext := field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil || ext.Var == "" {
		return nil, nil, nil, false
	}
	mpMV, okMV := ext.MinimalPoly.ToPolyMVOK()
	if !okMV {
		return nil, nil, nil, false
	}
	coeffs, deg, okC := polyMVCoeffsByVar(mpMV, ext.Var)
	if !okC || deg != 2 || len(coeffs) != 3 {
		return nil, nil, nil, false
	}
	if coeffs[2] == nil || !coeffs[2].IsOne() {
		return nil, nil, nil, false
	}
	if coeffs[1] != nil && !coeffs[1].IsZero() {
		return nil, nil, nil, false
	}
	gMV := coeffs[0].Neg() // y² − g ⇒ g = −(constant term)
	g, okG := uPolyFromMV(gMV, variable)
	if !okG || uDeg(g) != 4 || !uIsSquarefree(g) {
		return nil, nil, nil, false
	}

	red, err := ReduceRationalFuncModuloField(rf, field)
	if err != nil || red == nil {
		return nil, nil, nil, false
	}
	n0, n1, okN := splitByExtVar(red.Num, ext.Var, variable)
	d0, d1, okD := splitByExtVar(red.Den, ext.Var, variable)
	if !okN || !okD {
		return nil, nil, nil, false
	}
	// Rationalize the denominator with its conjugate (d0 − d1·y): integrand =
	// (h0 + h1·y)/w with h0 = n0d0 − n1d1g, h1 = n1d0 − n0d1, w = d0² − d1²g. The pure
	// rational part h0/w must vanish (this routine integrates the √g part); the √g part
	// (h1/w)·y = (h1·g/w)/√g gives the prefactor R = h1·g/w.
	h0 := uSub(uMul(n0, d0), uMul(uMul(n1, d1), g))
	h1 := uSub(uMul(n1, d0), uMul(n0, d1))
	w := uSub(uMul(d0, d0), uMul(uMul(d1, d1), g))
	if uIsZero(w) || !uIsZero(h0) {
		return nil, nil, nil, false
	}
	rNum = uMul(h1, g)
	rDen = w
	if uIsZero(rNum) {
		return nil, nil, nil, false
	}
	if gc := uGCD(rNum, rDen); uDeg(gc) > 0 {
		rNum, _ = uDivMod(rNum, gc)
		rDen, _ = uDivMod(rDen, gc)
	}
	if uLead(rDen).Sign() < 0 {
		rNum, rDen = uNeg(rNum), uNeg(rDen)
	}
	return g, rNum, rDen, true
}

// quarticToQuadraticInT returns the quadratic Q with g(x) = x²·Q(t), t = x + δ/x
// (δ ∈ {+1,−1}), when g has the required reciprocal symmetry. For δ=+1 (t=x+1/x):
// g = a·x⁴ + β·x³ + (2a+γ)·x² + β·x + a (palindromic). For δ=−1 (t=x−1/x):
// g = a·x⁴ + β·x³ + (γ−2a)·x² − β·x + a (skew-palindromic). Q = a·t² + β·t + γ.
func quarticToQuadraticInT(g uPoly, delta int64) (uPoly, bool) {
	if uDeg(g) != 4 {
		return nil, false
	}
	g0, g1, g2, g3, g4 := uAt(g, 0), uAt(g, 1), uAt(g, 2), uAt(g, 3), uAt(g, 4)
	if g0.Sign() == 0 || g4.Cmp(g0) != 0 {
		return nil, false
	}
	a := new(big.Rat).Set(g0)
	var beta *big.Rat
	if delta == 1 {
		if g3.Cmp(g1) != 0 { // palindromic: g3 == g1
			return nil, false
		}
		beta = new(big.Rat).Set(g1)
	} else {
		if new(big.Rat).Add(g1, g3).Sign() != 0 { // skew: g1 == −g3
			return nil, false
		}
		beta = new(big.Rat).Set(g3)
	}
	// γ = g2 − δ·2a  (δ=+1: g2−2a ; δ=−1: g2+2a).
	gamma := new(big.Rat).Sub(g2, new(big.Rat).Mul(big.NewRat(delta, 1), new(big.Rat).Mul(big.NewRat(2, 1), a)))
	return uTrim(uPoly{gamma, beta, a}), true
}

// reciprocalSubstituteAndIntegrate applies t = x + δ/x to ∫R(x)/√g dx (g = x²·Q(t)),
// producing ∫S(t)/√Q(t) dt with S(t) = R(x)·x/(x²−δ), integrating it via the bounded
// logarithmic-monomial handler, back-substituting t = x + δ/x with the signed radical, and
// numerically self-verifying. dt = (1 − δ/x²) dx gives ∫R/√g dx = ∫[R·x/(x²−δ)]/√Q dt.
func reciprocalSubstituteAndIntegrate(expr ast.Expr, variable string, g, rNum, rDen, Q uPoly, delta int64) (string, bool) {
	dRat := big.NewRat(delta, 1)

	// S(x) = R(x)·x / (x²−δ): numerator rNum·x, denominator rDen·(x²−δ).
	sNumX := uMul(rNum, uPoly{new(big.Rat), big.NewRat(1, 1)})                         // ·x
	sDenX := uMul(rDen, uPoly{new(big.Rat).Neg(dRat), new(big.Rat), big.NewRat(1, 1)}) // ·(x²−δ)

	// Reduce numerator and denominator modulo x² − t·x + δ to the linear-in-x normal
	// form c0(t) + c1(t)·x.
	p0, p1 := reduceXPolyModQuadT(sNumX, dRat)
	q0, q1 := reduceXPolyModQuadT(sDenX, dRat)

	// S is a rational function of t ⇔ conjugate symmetry p1·q0 = p0·q1 (the x-linear
	// parts cancel after multiplying through by the conjugate q0 + q1·x̄, x̄ = δ/x).
	if !uEqual(uMul(p1, q0), uMul(p0, q1)) {
		return "", false
	}
	// S(t) = numT/denT with (p0+p1x)(q0+q1x̄) over (q0+q1x)(q0+q1x̄):
	//   numT = p0q0 + p1q1·δ + (p1q0)·t,   denT = q0² + (q0q1)·t + q1²·δ.
	numT := uAdd(uAdd(uMul(p0, q0), uScale(uMul(p1, q1), dRat)), uMulT(uMul(p1, q0)))
	denT := uAdd(uAdd(uMul(q0, q0), uMulT(uMul(q0, q1))), uScale(uMul(q1, q1), dRat))
	if uIsZero(denT) {
		return "", false
	}
	if gc := uGCD(numT, denT); uDeg(gc) > 0 {
		numT, _ = uDivMod(numT, gc)
		denT, _ = uDivMod(denT, gc)
	}
	if uLead(denT).Sign() < 0 {
		numT, denT = uNeg(numT), uNeg(denT)
	}

	// ∫ S(t)/√Q(t) dt in the auxiliary variable t.
	//
	// This is a rational function of t and the QUADRATIC radical √Q(t), so it is always
	// elementary: Euler's substitutions reduce ∫R(t,√(at²+bt+c))dt to ∫(rational) dt, and one
	// of the three always applies to a radical that is real anywhere — first for a>0, second
	// when b²−4ac>0, which a<0 forces since the parabola must be non-negative somewhere.
	// Source: "Special Techniques for Solving Integrals: Examples and Problems", §1.2
	// (pp. 2–9), pdf/done/ — "All three cases reduce to ∫Q(t)dt with Q rational."
	//
	// Two handlers, in this order:
	//
	//  1. tryIntegrateLogPowerRationalSubstitution. When the reciprocal symmetry leaves S(t)/√Q
	//     in the shape F(t²)/t (g even), this is the logarithmic-monomial substitution u=t²,
	//     ∫F(u)/u du, and it yields the compact arctan/atanh primitive. Kept FIRST because its
	//     output is the cleaner one for the canonical members of this family.
	//
	//  2. tryIntegrateRationalOfSqrtQuadratic — the general Euler machinery this file's header
	//     always intended ("dispatched to the existing rational-of-√-quadratic machinery").
	//     It could not be used when this route was written: the reduced integrand
	//     −t/((t²−4)√(t²−1)) hung the wider √-quadratic-rational pipeline, so the route was
	//     restricted to the bounded handler above [Ferratica-w766]. That hang is gone —
	//     measured, the whole family now returns in ≤0.4s and verifies — so the general handler
	//     is wired in as the fallback and the restriction is lifted.
	//
	// Bounded and non-recursive by construction: this calls the √-quadratic handler directly
	// rather than re-entering the string pipeline, and the reduced radical √Q is QUADRATIC while
	// extractRationalOverQuarticRadical above admits only a squarefree QUARTIC, so this route
	// cannot re-enter itself. Whatever comes back still passes the numeric self-verification
	// below before it can ship.
	integrandT := "(" + uToString(numT, "t") + ")/((" + uToString(denT, "t") + ")*sqrt(" + uToString(Q, "t") + "))"
	tIntegrandAST, errsT := parser.Parse(integrandT)
	if len(errsT) > 0 || tIntegrandAST == nil {
		return "", false
	}
	res, okI := tryIntegrateLogPowerRationalSubstitution(tIntegrandAST, "t")
	if !okI || res == "" || res == "Non-elementary integral" {
		res, okI = tryIntegrateRationalOfSqrtQuadratic(tIntegrandAST, "t")
	}
	if !okI || res == "" || res == "Non-elementary integral" {
		return "", false
	}

	// Back-substitute t = x + δ/x. The radical needs a SIGNED treatment: √Q(t) = √g/x
	// (not √Q(x+δ/x) = √g/|x|), because √g = x·√Q only up to sign(x). Substituting the
	// radicand literally would produce an even/|x| form whose derivative is correct only
	// for x>0; mapping every √(c·Q(t)) → √c·√g/x keeps the result valid on the whole line.
	parsedRes, errs := parser.Parse(res)
	if len(errs) > 0 || parsedRes == nil {
		return "", false
	}
	gStr := uToString(g, variable)
	backSub, okB := backSubstituteReciprocal(parsedRes, variable, delta, gStr, Q)
	if !okB || backSub == nil {
		return "", false
	}
	out := strings.TrimSpace(formatExpr(backSub))
	if out == "" {
		return "", false
	}

	// Self-verify numerically (branch-safe; the back-substituted form mixes sqrt of a
	// rational in x with arctan/atanh and is awkward for the symbolic differentiator).
	if !verifyAntiderivativeNumeric(ast.Format(expr), out, variable, nil) {
		return "", false
	}
	return out, true
}

// uMulT multiplies a polynomial in t by t (shift coefficients up by one degree).
func uMulT(p uPoly) uPoly {
	if uIsZero(p) {
		return uZero()
	}
	d := uDeg(p)
	out := make(uPoly, d+2)
	out[0] = new(big.Rat)
	for i := 0; i <= d; i++ {
		out[i+1] = new(big.Rat).Set(uAt(p, i))
	}
	return uTrim(out)
}

// backSubstituteReciprocal rewrites the t-antiderivative back in x: every symbol t
// becomes x + δ/x, and every radical √(c·Q(t)) becomes √c·√g(x)/x — the SIGNED form of
// √Q = √g/x (literal radicand substitution would give √g/|x| and a half-line-only
// result). gStr renders g(x); Q is the quadratic under the t-radical. Returns ok=false
// if a t-radical is not a constant multiple of Q (out of the recognised structure).
func backSubstituteReciprocal(node ast.Expr, variable string, delta int64, gStr string, Q uPoly) (ast.Expr, bool) {
	switch n := node.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
			if w, ok := uPolyInTFromAST(n.Args[0]); ok && uDeg(w) >= 1 {
				c, okC := polyProportion(w, Q)
				if !okC {
					return nil, false
				}
				// √(c·Q(t)) = √c·√g/x; drop the unit factor when c = 1.
				cFactor := ""
				if c.Cmp(big.NewRat(1, 1)) != 0 {
					cFactor = "sqrt(" + ratLit(c) + ")*"
				}
				s := "(" + cFactor + "sqrt(" + gStr + ")/(" + variable + "))"
				rep, errs := parser.Parse(s)
				if len(errs) > 0 || rep == nil {
					return nil, false
				}
				return rep, true
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			na, ok := backSubstituteReciprocal(a, variable, delta, gStr, Q)
			if !ok {
				return nil, false
			}
			args[i] = na
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, true
	case *ast.BinaryExpr:
		l, ok1 := backSubstituteReciprocal(n.Left, variable, delta, gStr, Q)
		r, ok2 := backSubstituteReciprocal(n.Right, variable, delta, gStr, Q)
		if !ok1 || !ok2 {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.UnaryExpr:
		e, ok := backSubstituteReciprocal(n.Expr, variable, delta, gStr, Q)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: e}, true
	case *ast.Symbol:
		if n.Name == "t" {
			s := "(" + variable + " + (" + ratLit(big.NewRat(delta, 1)) + ")/(" + variable + "))"
			rep, errs := parser.Parse(s)
			if len(errs) > 0 || rep == nil {
				return nil, false
			}
			return rep, true
		}
		return node, true
	default:
		return node, true
	}
}

// uPolyInTFromAST converts an AST expression that is a polynomial in the single symbol
// t (with rational coefficients) into a uPoly. Returns ok=false if the expression
// contains any other symbol, a non-constant divisor, a non-integer/negative power, or a
// transcendental call.
func uPolyInTFromAST(e ast.Expr) (uPoly, bool) {
	return uPolyFromASTWithGenerator(e, func(n ast.Expr) bool {
		sym, ok := n.(*ast.Symbol)
		return ok && sym != nil && sym.Name == "t"
	}, 0)
}

// uPolyFromASTWithGenerator converts an AST expression that is a polynomial with rational
// coefficients in ONE generator into a uPoly in that generator. isGenerator says which
// subtrees are the generator (the symbol t above; log(x) for the log-rational RDE decision).
// Returns ok=false on any other atom, a non-constant divisor, or a non-integer/negative
// power. maxDegree > 0 also declines a power with a larger exponent and any product or power
// whose degree exceeds it (a resource guard, never a verdict); maxDegree <= 0 means unbounded.
func uPolyFromASTWithGenerator(e ast.Expr, isGenerator func(ast.Expr) bool, maxDegree int64) (uPoly, bool) {
	if c, ok := extractNumericConstant(e); ok {
		if c.Sign() == 0 {
			return uZero(), true
		}
		return uPoly{new(big.Rat).Set(c)}, true
	}
	if isGenerator(e) {
		return uPoly{new(big.Rat), big.NewRat(1, 1)}, true
	}
	rec := func(sub ast.Expr) (uPoly, bool) { return uPolyFromASTWithGenerator(sub, isGenerator, maxDegree) }
	switch n := e.(type) {
	case *ast.UnaryExpr:
		v, ok := rec(n.Expr)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return uNeg(v), true
		}
		return v, true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			l, ok1 := rec(n.Left)
			r, ok2 := rec(n.Right)
			if !ok1 || !ok2 {
				return nil, false
			}
			switch n.Op {
			case ast.BinaryAdd:
				return uAdd(l, r), true
			case ast.BinarySub:
				return uSub(l, r), true
			default:
				if maxDegree > 0 && int64(uDeg(l))+int64(uDeg(r)) > maxDegree {
					return nil, false
				}
				return uMul(l, r), true
			}
		case ast.BinaryDiv:
			if c, ok := extractNumericConstant(n.Right); ok && c.Sign() != 0 {
				l, ok1 := rec(n.Left)
				if !ok1 {
					return nil, false
				}
				return uScale(l, new(big.Rat).Inv(c)), true
			}
			return nil, false
		case ast.BinaryPow:
			if c, ok := extractNumericConstant(n.Right); ok && c.IsInt() && c.Sign() >= 0 && c.Num().IsInt64() {
				if maxDegree > 0 && c.Num().Int64() > maxDegree {
					return nil, false
				}
				base, ok1 := rec(n.Left)
				if !ok1 {
					return nil, false
				}
				if maxDegree > 0 && int64(uDeg(base))*c.Num().Int64() > maxDegree {
					return nil, false
				}
				res := uOne()
				for i := int64(0); i < c.Num().Int64(); i++ {
					res = uMul(res, base)
				}
				return res, true
			}
			return nil, false
		}
	}
	return nil, false
}

// polyProportion returns the constant c with w = c·Q (same degree, exact), or ok=false.
func polyProportion(w, Q uPoly) (*big.Rat, bool) {
	if uDeg(Q) < 0 || uDeg(w) != uDeg(Q) {
		return nil, false
	}
	c := new(big.Rat).Quo(uLead(w), uLead(Q))
	if !uEqual(w, uScale(Q, c)) {
		return nil, false
	}
	return c, true
}

// reduceXPolyModQuadT reduces a univariate polynomial in x modulo x² − t·x + δ,
// returning the linear normal form c0(t) + c1(t)·x as two polynomials in t. Uses
// Horner's method with the rule x² = t·x − δ.
func reduceXPolyModQuadT(p uPoly, delta *big.Rat) (c0, c1 uPoly) {
	c0, c1 = uZero(), uZero()
	negDelta := new(big.Rat).Neg(delta)
	for k := uDeg(p); k >= 0; k-- {
		// acc·x = (c0 + c1·x)·x = c0·x + c1·x² = −δ·c1 + (c0 + t·c1)·x, then + p_k.
		nc0 := uAdd(uScale(c1, negDelta), uPoly{new(big.Rat).Set(uAt(p, k))})
		nc1 := uAdd(c0, uMulT(c1))
		c0, c1 = nc0, nc1
	}
	return c0, c1
}
