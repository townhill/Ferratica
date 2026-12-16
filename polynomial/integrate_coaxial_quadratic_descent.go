package polynomial

// Coaxial quadratics: completing the square for all of them at once (Ferratica-ogv1n).
//
// THE GAP. RUBI 1.2.1.5 1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2)) and
// 1/((a*e+b*e*x+b*f*x^2)^2*sqrt(d+e*x+f*x^2)) came back undecided after 40 s and 6 s. In both the
// pole is an affine function of the radicand (R + (d-a), and b*(R-d) + a*e), so the two parabolas
// have the same axis x = mu: with x = u + mu, mu = -p1/(2*p2), every quadratic loses its linear
// term and the integrand is the even binomial product (K1+K2*u^2)^-n * (K3+K4*u^2)^(-1/2), which
// the pipeline answers in milliseconds. As written, the parametric quadratic pole is irreducible
// over Q(params) and its residues need a field the core cannot build cheaply
// (Ferratica-yy9f5 presented a first-power pole through one root; a repeated pole, or one
// sharing parameters with the radicand, was left out there).
//
// THE MATH is the affine descent's, unchanged (integrate_parameter_affine_descent.go, header):
// step 1 (the chain rule for x = lambda*u + mu with constant lambda, mu; Bronstein, Symbolic
// Integration I, Lemma 3.2.2) with lambda = 1, step 2 (the image polynomial equals the original
// identically after substitution, so every principal power agrees pointwise and no unit arises),
// and step 4 (non-rational coefficients of the images become fresh constants K_j, the image is
// integrated over Q(K_j, ...)(u), and the identity D(G) = g for generic K_j holds at the
// specialised values because the K_j are constants of the derivation). Equal coefficient values
// share one symbol, so the image keeps the relation "same leading coefficient" of the first row.
//
// SCOPE. The integrand is one product of rational-literal powers of polynomials in x over
// K = Q(params) such that
//   - every factor is a quadratic with a nonzero linear term, or a linear polynomial;
//   - there are at least two distinct quadratics, one of them under a radical, one parametric,
//     and one a POLE to an integer power (with the second quadratic in the numerator the core
//     answers at once and in a shorter form; the pole is what it grinds on);
//   - all quadratics have the same vertex mu in K, and every linear factor vanishes at mu (it is
//     then a constant times u; b+2*c*x beside a+b*x+c*x^2);
//   - radicals have squarefree quadratic radicands.
// Anything else declines, and a decline is "not handled", never a verdict.

import (
	"math/big"

	"ferratica/ast"
)

// coaxialQuadraticDescent recognises the shape above and returns the quadratics (as the descent's
// radicands, whatever their exponent) with the candidate x = u + mu. ok=false declines.
func coaxialQuadraticDescent(expr ast.Expr, variable, u string) ([]*affineDescentRadicand, *affineDescentCandidate, bool) {
	if expr == nil || variable == "" {
		return nil, nil, false
	}
	var rads []*affineDescentRadicand
	seen := map[string]bool{}
	var linear []*PolyOverField
	radical, parametric, pole, shapeOK := false, false, false, true
	visit := func(base ast.Expr, isRadical, isPole bool) {
		p, err := BuildPolyOverField(cloneExprAST(base), variable)
		if err != nil || p == nil {
			shapeOK = false
			return
		}
		p = normalizePolyOverFieldInput(p)
		switch {
		case p.Degree() == 1 && !isRadical:
			linear = append(linear, p)
		case p.Degree() == 2:
			if isRadical {
				if !affineDescentSquarefree(p) {
					shapeOK = false
					return
				}
				radical = true
			}
			if !affineDescentRationalCoefficients(p) {
				parametric = true
			}
			if isPole {
				pole = true
			}
			if key := p.String(); !seen[key] {
				seen[key] = true
				rads = append(rads, &affineDescentRadicand{key: key, poly: p, base: cloneExprAST(base)})
			}
		default:
			shapeOK = false
		}
	}
	var walk func(e ast.Expr, inDen bool)
	walk = func(e ast.Expr, inDen bool) {
		if e == nil || !shapeOK || !containsVariable(e, variable) {
			return
		}
		if base, _, isRad := splitRadicalFactor(e); isRad {
			visit(base, true, false)
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr, inDen)
			return
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul, ast.BinaryDiv:
				walk(n.Left, inDen)
				walk(n.Right, inDen != (n.Op == ast.BinaryDiv))
				return
			case ast.BinaryPow:
				m, isLit := extractSimpleRationalLiteral(n.Right)
				if !isLit || !m.IsInt() || m.Sign() == 0 {
					shapeOK = false
					return
				}
				visit(n.Left, false, inDen != (m.Sign() < 0))
				return
			}
		}
		visit(e, false, inDen)
	}
	walk(expr, false)
	if !shapeOK || !radical || !parametric || !pole || len(rads) < 2 {
		return nil, nil, false
	}
	// One vertex for all the quadratics, off the origin (at mu = 0 there is nothing to do).
	two := NewRationalConst(big.NewRat(2, 1))
	var mu *RationalFunc
	for _, r := range rads {
		p2, p1 := polyOverFieldCoeffAt(r.poly, 2), polyOverFieldCoeffAt(r.poly, 1)
		if p2 == nil || p2.IsZero() || p1 == nil || p1.Simplify().IsZero() {
			return nil, nil, false
		}
		m := p1.Neg().Div(p2.Mul(two)).Simplify()
		if mu == nil {
			mu = m
		} else if !mu.Sub(m).Simplify().IsZero() {
			return nil, nil, false
		}
	}
	one := NewRationalOne()
	for _, l := range linear {
		at := polyOverFieldCoeffAt(composePolyOverFieldAffine(l, one, mu, u), 0)
		if at != nil && !at.Simplify().IsZero() {
			return nil, nil, false
		}
	}
	cand := &affineDescentCandidate{lambda: one, mu: mu, coaxial: true}
	for _, r := range rads {
		img := composePolyOverFieldAffine(r.poly, one, mu, u)
		if img == nil || img.Degree() != 2 {
			return nil, nil, false
		}
		if c1 := polyOverFieldCoeffAt(img, 1); c1 != nil && !c1.Simplify().IsZero() {
			return nil, nil, false // not even after all: an arithmetic slip, decline
		}
		compressed := !affineDescentRationalCoefficients(img)
		if compressed {
			cand.nCompress++
		}
		cand.kappas = append(cand.kappas, NewRationalOne())
		cand.images = append(cand.images, img)
		cand.compressed = append(cand.compressed, compressed)
	}
	return rads, cand, true
}

// coaxialQuadraticDescentShape reports whether the integrand is the coaxial product above (the
// pre-core test of integrateExprUntransported).
func coaxialQuadraticDescentShape(expr ast.Expr, variable string) bool {
	_, _, ok := coaxialQuadraticDescent(expr, variable, freshPullbackVar(expr, variable))
	return ok
}

// coaxialLinearNumeratorSplit handles the coaxial product above times ONE more linear factor L = l0 + l1*x
// in the numerator that does not vanish on the axis (RUBI 1.2.1.6 row 34,
// (A+B*x)/((a*e+b*e*x+b*f*x^2)^2*sqrt(d+e*x+f*x^2)), Ferratica-pmphr). With q = q0 + q1*x + q2*x^2
// one of the quadratics,
//
//	L = (l1/(2*q2))*(q1 + 2*q2*x) + (l0 - l1*q1/(2*q2)),
//
// an identity of polynomials, so the integrand is a constant combination of two coaxial products: the
// rest times q' (a linear factor vanishing on the axis, in the scope of coaxialQuadraticDescent) and the
// rest alone. Without the split the integrand has the shape of the linear-factor descent
// (affineDescentPreCoreShape), whose Euler image ran for seven minutes before declining. It returns
// the two pieces and their coefficients as text; ok=false is "not this shape".
func coaxialLinearNumeratorSplit(expr ast.Expr, variable string) (pieces, coefficients [2]string, ok bool) {
	if expr == nil || variable == "" {
		return pieces, coefficients, false
	}
	params := collectFreeParams(expr, variable)
	factors := flattenMulFactors(cloneExprAST(expr))
	linear := -1
	var l, q []*RationalFunc
	var qBase ast.Expr
	for i, f := range factors {
		if !containsVariable(f, variable) {
			continue
		}
		base, exp, expSym, okP := peelRadicalFactor(f, variable)
		if !okP || expSym != nil || exp == nil {
			return pieces, coefficients, false
		}
		rf, deg, okB := sqrtQuadraticHermitePoly(base, variable, params)
		if !okB {
			return pieces, coefficients, false
		}
		polys, _, okC := polyMVCoeffsByVar(rf.Num, variable)
		if !okC {
			return pieces, coefficients, false
		}
		coeffs := make([]*RationalFunc, deg+1)
		for k := range coeffs {
			coeffs[k] = NewRationalFunc(polys[k], rf.Den).Simplify()
		}
		switch {
		case deg == 1 && exp.Cmp(big.NewRat(1, 1)) == 0:
			if linear >= 0 {
				return pieces, coefficients, false
			}
			linear, l = i, coeffs
		case deg == 2:
			if q == nil {
				q, qBase = coeffs, base
			}
		default:
			return pieces, coefficients, false
		}
	}
	if linear < 0 || q == nil {
		return pieces, coefficients, false
	}
	var rest ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	for i, f := range factors {
		if i != linear {
			rest = ast.NewMul(rest, cloneExprAST(f))
		}
	}
	two := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), polyOne)
	slope := l[1].Div(two.Mul(q[2])).Simplify()
	offset := l[0].Sub(slope.Mul(q[1])).Simplify()
	if slope.IsZero() || offset.IsZero() {
		return pieces, coefficients, false // L vanishes on the axis: the coaxial descent's own scope
	}
	// q' as written from the quadratic's own coefficients.
	qPrime, err := parseStandaloneExpr("((" + q[1].String() + ") + 2*(" + q[2].String() + ")*" + variable + ")")
	if err != nil || qPrime == nil || qBase == nil {
		return pieces, coefficients, false
	}
	withDerivative := ast.NewMul(qPrime, cloneExprAST(rest))
	if !coaxialQuadraticDescentShape(rest, variable) || !coaxialQuadraticDescentShape(withDerivative, variable) {
		return pieces, coefficients, false
	}
	pieces = [2]string{formatExpr(withDerivative), formatExpr(rest)}
	coefficients = [2]string{slope.String(), offset.String()}
	return pieces, coefficients, true
}

// tryIntegrateCoaxialLinearNumeratorSplit integrates the two pieces of coaxialLinearNumeratorSplit by the
// coaxial descent and adds them. ok=false is "not handled".
func tryIntegrateCoaxialLinearNumeratorSplit(expr ast.Expr, variable string, opts *IntegrateOptions) (string, bool) {
	pieces, coefficients, ok := coaxialLinearNumeratorSplit(expr, variable)
	if !ok {
		return "", false
	}
	total := ""
	for i, piece := range pieces {
		parsed, err := parseStandaloneExpr(piece)
		if err != nil || parsed == nil {
			return "", false
		}
		answer, okA := tryIntegrateParameterAffineDescent(parsed, variable, opts)
		if !okA {
			return "", false
		}
		if i > 0 {
			total += " + "
		}
		total += "(" + coefficients[i] + ")*(" + answer + ")"
	}
	return total, true
}
