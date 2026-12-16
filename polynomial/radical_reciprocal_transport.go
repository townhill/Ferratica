package polynomial

// Branch transport of the reciprocal-radical presentation (Ferratica-jr29g).
//
// The integration pipeline presents sqrt(1/Z) as 1/sqrt(Z) and sqrt(cot u) as 1/sqrt(tan u)
// (rewriteSqrtReciprocal) so that the algebraic route can reuse the sqrt(Z) path. The two sides
// are different functions where Z is a negative real: Corless-Jeffrey, The Unwinding Number,
// p.32 (Aslaksen test 3), sqrt(1/z) = exp(pi*i*K(-ln z))/sqrt(z), and the unwinding number K(-ln z)
// is 1 exactly on the negative real axis. An answer written in sqrt(Z) therefore differentiates to
// MINUS the integrand there: integrate "sqrt(cot(x))" used to return an antiderivative of
// 1/sqrt(tan(x)), wrong for every x with tan(x) < 0.
//
// The presentation is undone in the finished answer, exactly. Let w = sqrt(W) be a radical of the
// integrand and s = sqrt(Z) a radical of the answer with W*Z = 1 as functions (W = 1/Z, or W = cot u
// and Z = tan u). Then (1/w)^2 = Z = s^2, so s -> 1/w is a map of differential fields commuting
// with D (Bronstein, Symbolic Integration I, Thm 3.2.3 p.82 and Thm 3.2.4(i) p.85: D extends
// uniquely to an algebraic extension and commutes with its automorphisms and embeddings; here
// D(1/w) = -D(w)/w^2 = -D(W)/(2 w^3), and D(s) = D(Z)/(2 s) = -D(W)/(2 w^4 s) is the same
// element once s is replaced by 1/w).
// So if F(x, s) is an antiderivative of g(x)/s, then F(x, 1/w) is an antiderivative of g(x)*w on
// every branch: the relating factor exp(pi*i*K) is locally constant, and the substitution changes
// nothing a derivative can see. This is the argument of radical_branch_transport.go for rational
// radicands, restricted to the one relation the pipeline itself introduced, so that it needs no
// Kummer analysis and works for radicands that are not rational functions of x (tan, cot, ...),
// which that analysis cannot represent.
//
// What the argument does NOT cover: an integrand whose radicals are dependent in the function
// algebra (sqrt(Z) and sqrt(1/Z) together, sqrt(Z) beside sqrt(Z^3)), where the two radicals
// differ by a region-dependent sign and no single substitution is right everywhere. Acceptance is
// therefore never this argument alone: the caller compares the substituted answer with the
// ORIGINAL integrand by principal-branch complex AD at samples on both sides of the real axis and
// both signs of the radicand (radicalTransportVerifies), and ships it only if every sample agrees.

import (
	"ferratica/ast"
	"math/big"
	"strings"
)

// planSqrtReciprocalTransport returns, for each square root sqrt(Z) of the answer that is not an
// integrand radical but whose radicand is the reciprocal of an integrand radicand W, the rewrite
// sqrt(Z) -> 1/sqrt(W). It declines (ok=false) when there is none, when a non-square-root
// algebraic power occurs, or when more than 6 would need a sign (the same 2^6 candidate cap as
// planSqrtTransport; the cap can only cause a decline).
func planSqrtReciprocalTransport(iAST ast.Expr, answerParts []ast.Expr, variable string, params []string) ([]sqrtTransportRewrite, bool) {
	if iAST == nil {
		return nil, false
	}
	for _, e := range append([]ast.Expr{iAST}, answerParts...) {
		if containsNonSquareRootAlgebraicPower(e) {
			return nil, false
		}
	}
	origs := collectSqrtRadicalAtoms(iAST, variable, params, true)
	var rewrites []sqrtTransportRewrite
	for _, part := range answerParts {
		for _, a := range collectSqrtRadicalAtoms(part, variable, params, false) {
			if sqrtAtomIsIntegrandRadical(a, origs) || reciprocalRewriteListed(rewrites, a) {
				continue
			}
			for _, o := range origs {
				if !sqrtRadicandsAreReciprocal(a, o) {
					continue
				}
				one := ast.NewNumberLiteral(big.NewRat(1, 1))
				rewrites = append(rewrites, sqrtTransportRewrite{atom: a, expr: ast.NewDiv(one, ast.NewCall("sqrt", o.radicand))})
				break
			}
		}
	}
	if len(rewrites) == 0 || len(rewrites) > 6 {
		return nil, false
	}
	return rewrites, true
}

func reciprocalRewriteListed(rewrites []sqrtTransportRewrite, a sqrtRadicalAtom) bool {
	for _, r := range rewrites {
		if sqrtAtomsEqual(r.atom, a) {
			return true
		}
	}
	return false
}

// sqrtRadicandsAreReciprocal reports whether a.radicand * b.radicand = 1 as functions: exactly in
// Q(params)(x) when both are rational there, else by shape (1/Y with Y, or tan(u) with cot(u)),
// comparing printed forms.
func sqrtRadicandsAreReciprocal(a, b sqrtRadicalAtom) bool {
	if a.rf != nil && b.rf != nil {
		product := a.rf.Mul(b.rf).Simplify()
		return product != nil && product.IsOne()
	}
	return radicandIsReciprocalOf(a.radicand, b.radicand) || radicandIsReciprocalOf(b.radicand, a.radicand)
}

// radicandIsReciprocalOf reports whether w is syntactically 1/z, or tan(u) against cot(u).
func radicandIsReciprocalOf(z, w ast.Expr) bool {
	if div, ok := w.(*ast.BinaryExpr); ok && div.Op == ast.BinaryDiv {
		if num, isNum := div.Left.(*ast.NumberLiteral); isNum && isNumberLiteralOne(num) {
			return formatExpr(div.Right) == formatExpr(z)
		}
	}
	zc, zok := z.(*ast.CallExpr)
	wc, wok := w.(*ast.CallExpr)
	if !zok || !wok || zc.Callee == nil || wc.Callee == nil || len(zc.Args) != 1 || len(wc.Args) != 1 {
		return false
	}
	zn, wn := strings.ToLower(zc.Callee.Name), strings.ToLower(wc.Callee.Name)
	if (zn == "tan" && wn == "cot") || (zn == "cot" && wn == "tan") {
		return formatExpr(zc.Args[0]) == formatExpr(wc.Args[0])
	}
	return false
}

// demoteReciprocalRadicandCertificate withdraws an exact certificate that rests on the field
// identifying sqrt(Z) with 1/sqrt(1/Z) (Ferratica-jr29g). When the integrand and the
// answer together have square roots whose radicands multiply to 1 and are not rational functions
// of the variable (sqrt(cot(x)) beside sqrt(tan(x))), the builder reads the two radicals as one
// element, so a zero difference in the field proves the identity only on the component where
// sqrt(Z)*sqrt(1/Z) = 1, that is Z > 0 on the real line; where Z is a negative real the product
// is -1 (Corless-Jeffrey p.32). verifyAcrossRadicalComponents splits the same dependency exactly
// for rational radicands, but cannot represent tan(x). Declining is not a proof: the record
// becomes inconclusive, and the answer is verified once it is spelled in a single radical.
func demoteReciprocalRadicandCertificate(v *VerificationResult, parsedIntegrand, parsedIntegral ast.Expr) *VerificationResult {
	if !v.Certifies() || !hasTranscendentalReciprocalRadicands(parsedIntegrand, parsedIntegral) {
		return v
	}
	return newInconclusive(nil, "verification inconclusive: the integrand and the answer have square roots of reciprocal radicands "+
		"(sqrt(Z) and sqrt(1/Z)), which the field reads as one element; its identity holds only where Z > 0, and sqrt(1/Z) = -1/sqrt(Z) "+
		"where Z is a negative real (record withdrawn: "+strings.TrimSpace(v.Details)+")")
}

// hasTranscendentalReciprocalRadicands reports whether the square roots of the two expressions
// include a pair of radicands that multiply to 1 (radicandIsReciprocalOf) and are not both rational
// functions of the variable and parameters.
func hasTranscendentalReciprocalRadicands(exprs ...ast.Expr) bool {
	var radicands []ast.Expr
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.CallExpr:
			if r, ok := sqrtCallRadicand(t); ok {
				if key := formatExpr(r); !seen[key] {
					seen[key] = true
					radicands = append(radicands, r)
				}
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if r, _, ok := halfPowerRadicandOf(t); ok {
				if key := formatExpr(r); !seen[key] {
					seen[key] = true
					radicands = append(radicands, r)
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	for _, e := range exprs {
		walk(e)
	}
	for i := range radicands {
		for j := i + 1; j < len(radicands); j++ {
			if syntacticallyRationalRadicand(radicands[i]) && syntacticallyRationalRadicand(radicands[j]) {
				continue
			}
			if radicandIsReciprocalOf(radicands[i], radicands[j]) || radicandIsReciprocalOf(radicands[j], radicands[i]) {
				return true
			}
		}
	}
	return false
}

// syntacticallyRationalRadicand reports whether e is built from numbers, symbols, + - * / and
// integer powers only, so that it is a rational function of its symbols.
func syntacticallyRationalRadicand(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return syntacticallyRationalRadicand(t.Expr)
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow && !isIntegerLiteralExpr(t.Right) {
			return false
		}
		return syntacticallyRationalRadicand(t.Left) && syntacticallyRationalRadicand(t.Right)
	}
	return false
}
