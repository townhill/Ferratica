package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// tryIntegrateReciprocalQuarticRadicalOverField performs the same reciprocal
// substitution as the rational-coefficient route, over K=Q(parameters).
// No residue resultant is needed: g=x^2 Q(t), t=x+delta/x, and invariance of
// R(x)*x/(x^2-delta) in K(t)[x]/(x^2-t*x+delta) are checked exactly.
// The signed radical v=sqrt(g)/x is transported explicitly; replacing it by
// the principal sqrt(Q(x+delta/x)) would lose the branch on negative x.
func tryIntegrateReciprocalQuarticRadicalOverField(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" || !exprContainsSqrtCall(expr) || hasNonSqrtCallOfVar(expr, variable) {
		return "", false
	}
	builder := NewFieldBuilder(variable)
	rf, err := builder.BuildNormalized(expr)
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) != 1 {
		return "", false
	}
	ext := builder.Field.Extensions[0]
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return "", false
	}
	mp, ok := ext.MinimalPoly.ToPolyMVOK()
	if !ok {
		return "", false
	}
	coeff, deg, ok := polyMVCoeffsByVar(mp, ext.Var)
	if !ok || deg != 2 || coeff[2] == nil || !coeff[2].IsOne() || (coeff[1] != nil && !coeff[1].IsZero()) {
		return "", false
	}
	g := coeff[0].Neg()
	gc, gdeg, ok := polyMVCoeffsByVar(g, variable)
	if !ok || gdeg != 4 {
		return "", false
	}
	at := func(i int) *RationalFunc {
		if i < len(gc) && gc[i] != nil {
			return NewRationalFunc(gc[i], polyOne)
		}
		return rationalZero
	}
	if !at(0).Sub(at(4)).IsZero() || at(4).IsZero() {
		return "", false
	}
	red, err := ReduceRationalFuncModuloField(rf, builder.Field)
	if err != nil || red == nil {
		return "", false
	}
	split := func(p *PolyMV) (*RationalFunc, *RationalFunc, bool) {
		cs, d, ok := polyMVCoeffsByVar(p, ext.Var)
		if !ok || d > 1 {
			return nil, nil, false
		}
		c := func(i int) *RationalFunc {
			if i < len(cs) && cs[i] != nil {
				return NewRationalFunc(cs[i], polyOne)
			}
			return rationalZero
		}
		return c(0), c(1), true
	}
	n0, n1, okN := split(red.Num)
	d0, d1, okD := split(red.Den)
	if !okN || !okD {
		return "", false
	}
	gr := NewRationalFunc(g, polyOne)
	if !n0.Mul(d0).Sub(n1.Mul(d1).Mul(gr)).IsZero() {
		return "", false
	}
	den := d0.Mul(d0).Sub(d1.Mul(d1).Mul(gr))
	if den.IsZero() {
		return "", false
	}
	R := n1.Mul(d0).Sub(n0.Mul(d1)).Mul(gr).Div(den)
	tVar := freshVariableName("tReciprocal", expr)
	t := NewRationalFunc(NewPolyVar(tVar), polyOne)
	x := NewPolyVar(variable)
	for _, delta := range []int64{1, -1} {
		dr := NewRationalConst(big.NewRat(delta, 1))
		if !at(1).Sub(at(3).Mul(dr)).IsZero() {
			continue
		}
		Q := at(4).Mul(t).Mul(t).Add(at(3).Mul(t)).Add(at(2).Sub(at(4).Mul(NewRationalConst(big.NewRat(2*delta, 1)))))
		p0, p1, okP := reduceReciprocalPolynomialOverField(R.Num.Mul(x), variable, t, dr)
		q0, q1, okQ := reduceReciprocalPolynomialOverField(R.Den.Mul(x.Mul(x).Sub(NewPolyConst(big.NewRat(delta, 1)))), variable, t, dr)
		if !okP || !okQ || !p1.Mul(q0).Sub(p0.Mul(q1)).IsZero() {
			continue
		}
		// Invariance proves the ratio belongs to K(t); take either nonzero
		// coefficient rather than expanding and then cancelling the conjugate norm.
		var S *RationalFunc
		if !q0.IsZero() {
			S = p0.Div(q0)
		} else if !q1.IsZero() {
			S = p1.Div(q1)
		} else {
			continue
		}
		answer, ok := integrateReciprocalQuadraticImage(S, Q, tVar)
		if !ok {
			continue
		}
		out, ok := backSubstituteReciprocalOverField(answer, tVar, variable, delta, gr, Q)
		if !ok {
			continue
		}
		return applyConstantDisplaySubs(out, builderConstantDisplaySubs(builder)), true
	}
	return "", false
}

// Horner reduction using x^2=t*x-delta. Coefficients remain in K(t), never
// projected to rational numbers or inferred from the source spelling.
func reduceReciprocalPolynomialOverField(p *PolyMV, xVar string, t, delta *RationalFunc) (*RationalFunc, *RationalFunc, bool) {
	cs, d, ok := polyMVCoeffsByVar(p, xVar)
	if !ok {
		return nil, nil, false
	}
	a, b := rationalZero, rationalZero
	for i := d; i >= 0; i-- {
		c := rationalZero
		if i < len(cs) && cs[i] != nil {
			c = NewRationalFunc(cs[i], polyOne)
		}
		a, b = c.Sub(delta.Mul(b)), a.Add(t.Mul(b))
	}
	return a, b, true
}

// A constant over an affine pole becomes K/(u*sqrt(quadratic)) after translating
// that pole to zero. This is precisely the existing symbolic reciprocal-root
// primitive; the numerical Euler dispatch's hard-pole gate is not applicable.
func integrateReciprocalQuadraticImage(S, Q *RationalFunc, tVar string) (ast.Expr, bool) {
	dc, deg, ok := polyMVCoeffsByVar(S.Den, tVar)
	if ok && deg == 1 && !polyMVContainsVar(S.Num, tVar) && dc[1] != nil && !dc[1].IsZero() {
		lead := NewRationalFunc(dc[1], polyOne)
		shift := rationalZero
		if dc[0] != nil {
			shift = NewRationalFunc(dc[0], polyOne).Div(lead)
		}
		u := NewRationalFunc(NewPolyVar(tVar), polyOne)
		shifted, err := substituteInRational(Q, map[string]*RationalFunc{tVar: u.Sub(shift)})
		if err == nil && shifted != nil {
			scale := NewRationalFunc(S.Num, polyOne).Div(lead)
			// PolyMV.String groups by its own main variable, which can be a
			// parameter. Render by degree in t for the existing AST recognizer.
			qc, qdeg, qok := polyMVCoeffsByVar(shifted.Num, tVar)
			if !qok || qdeg > 2 || polyMVContainsVar(shifted.Den, tVar) {
				return nil, false
			}
			var terms []string
			for i, c := range qc {
				if c == nil || c.IsZero() {
					continue
				}
				term := "(" + NewRationalFunc(c, shifted.Den).String() + ")"
				for j := 0; j < i; j++ {
					term += "*" + tVar
				}
				terms = append(terms, term)
			}
			e, errs := parser.Parse("(" + scale.String() + ")/(" + tVar + "*sqrt(" + strings.Join(terms, "+") + "))")
			if len(errs) == 0 {
				if res, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(e, tVar); ok {
					a, errs := parser.Parse(res)
					replacement, rerrs := parser.Parse(u.Add(shift).String())
					if len(errs) == 0 && len(rerrs) == 0 {
						return substituteSymbolAST(a, tVar, replacement), true
					}
				}
			}
		}
	}
	// A polynomial image (a constant one included) gets its primitive written in the conic
	// generator itself, before the generic handlers: their arcsin presentation of 1/sqrt(Q) for
	// a negative leading coefficient hides sqrt(Q), so the signed transport cannot apply
	// (Ferratica-sfql).
	if a, ok := integrateReciprocalPolynomialImage(S, Q, tVar); ok {
		return a, true
	}
	e, errs := parser.Parse("(" + S.String() + ")/sqrt(" + Q.String() + ")")
	if len(errs) > 0 {
		return nil, false
	}
	for _, integrate := range []func(ast.Expr, string) (string, bool){tryIntegrateLogPowerRationalSubstitution, tryIntegrateRationalOfSqrtQuadratic, tryIntegrateRationalOfSqrtQuadraticSymbolic} {
		if res, ok := integrate(e, tVar); ok && res != "" && res != "Non-elementary integral" {
			a, errs := parser.Parse(res)
			if len(errs) == 0 {
				return a, true
			}
		}
	}
	return nil, false
}

// Transport each occurrence of the quadratic generator before substituting t.
// Constant radicals (including sqrt(2*b-2)) stay in the coefficient field.
func backSubstituteReciprocalOverField(answer ast.Expr, tVar, xVar string, delta int64, g, Q *RationalFunc) (string, bool) {
	replacement, errs := parser.Parse("(" + xVar + "+(" + big.NewRat(delta, 1).RatString() + ")/" + xVar + ")")
	if len(errs) > 0 {
		return "", false
	}
	var visit func(ast.Expr) (ast.Expr, bool)
	visit = func(e ast.Expr) (ast.Expr, bool) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 && containsVariable(n.Args[0], tVar) {
				b := NewFieldBuilder(tVar)
				r, err := b.BuildNormalized(n.Args[0])
				if err != nil || r == nil || len(b.Field.Extensions) != 0 {
					return nil, false
				}
				ratio := r.Div(Q)
				c, ok := extractConstantRational(ratio), !polyMVContainsVar(ratio.Num, tVar) && !polyMVContainsVar(ratio.Den, tVar)
				// A positive rational factor has the same principal square-root branch.
				// General parameter-dependent rescalings need additional branch transport.
				if !ok || c == nil || c.Sign() <= 0 {
					return nil, false
				}
				factor := ""
				if c.Cmp(big.NewRat(1, 1)) != 0 {
					factor = "sqrt(" + c.RatString() + ")*"
				}
				out, errs := parser.Parse("(" + factor + "sqrt(" + g.String() + ")/" + xVar + ")")
				return out, len(errs) == 0
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				v, ok := visit(a)
				if !ok {
					return nil, false
				}
				args[i] = v
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}, true
		case *ast.BinaryExpr:
			l, ok := visit(n.Left)
			if !ok {
				return nil, false
			}
			r, ok := visit(n.Right)
			if !ok {
				return nil, false
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
		case *ast.UnaryExpr:
			v, ok := visit(n.Expr)
			return &ast.UnaryExpr{Op: n.Op, Expr: v}, ok
		case *ast.Symbol:
			if n.Name == tVar {
				return replacement, true
			}
		}
		return e, true
	}
	result, ok := visit(answer)
	if !ok {
		return "", false
	}
	return formatExpr(result), true
}
