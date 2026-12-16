package polynomial

// Shared-factor merge of a radical product chain, for the post-failure radicand-square-factor route
// (Ferratica-7wzzl).
//
// The problem. RUBI 1.2.4.2 row 107 is sqrt(a*x+b*x^3+c*x^5)/x^(3/2). The field builder keeps two
// square roots, y1^2 = x*q and y2^2 = x with q = a+b*x^2+c*x^4, a compositum of degree 4, although
// the integrand is the single term y1*y2/x^2. By Trager App. A.1 (printed p.290,
// Trager/images/Appendix/page_287.png) a single term generates a subfield differentially isomorphic
// to a simple radical extension: here F(u), u = y1*y2/x, u^2 = q. The exact core's App. A.1 split
// descends to exactly that field and does not decide it over Q(a,b,c) (the genus-1 curve u^2 = q,
// whose log part needs the torsion of a parametric divisor), while the pipeline answers the spelling
// sqrt(q)/x at once by the substitution u = x^2. The sibling spelling sqrt(x)*sqrt(a*x+b*x^3+c*x^5)/x^2
// is answered the same way, because the normalizer merges two sibling sqrt calls; a half-integer power
// in the denominator is never merged.
//
// The rewrite. A chain h * prod P_i^(h_i/2), h_i odd, is written h * prod P_i^((h_i-1)/2) * sqrt(prod P_i)
// by rebuildMergedChain, the same identities as the genus-0 fast path of radical_product_square_class.go:
// the integer powers are exact on principal branches, and the product merge sqrt(P)*sqrt(Q) -> sqrt(P*Q)
// is off by a locally constant unit (Corless-Jeffrey, The Unwinding Number, SIGSAM Bull. 30(2) 1996,
// Thm 5 p.31). The radicand-square-factor route then takes the square factor out of the merged radicand
// (sqrt(S^2*Q) = S*sqrt(Q) up to such a unit), integrates the image through the full pipeline, writes the
// answer's radicals through the integrand's own (radical_branch_transport.go: for any t with t^2 = Q
// identically, F(x, t) is an antiderivative of g(x)*t, Bronstein, Symbolic Integration I, Thm 3.2.3 p.82
// and Thm 3.2.4(i) p.85), and accepts the result ONLY by branch-aware complex AD against the ORIGINAL
// integrand. Nothing here is a verdict: a chain outside the scope below is returned unchanged.
//
// Scope. A chain is merged only if all of the following hold (all or nothing per chain):
//   - every radical factor is sqrt(P), P^(p/2) or sqrt(P)^p with p odd, and every P is a polynomial in
//     the variable over Q(params) of degree >= 1 (isPolynomialRadicand and BuildPolyOverField);
//   - no ordinary factor hides a radical of the variable (rule R6 of the genus-0 path);
//   - after grouping equal radicands, at least two distinct ones have an odd total exponent;
//   - the product M of those radicands has a repeated factor of positive degree (some radicands share
//     a factor), and its squarefree part (the factors of odd multiplicity) has positive degree.
// The repeated factor is the reason to merge: it is exactly the case where the merged radicand is one the
// radicand-square-factor route rewrites, and where the descended radicand Q has lower degree than M. For a
// squarefree M the merged radical is the generator of the field the exact core's App. A.1 split already
// integrated the term in (integrate_sqrt_compositum_isotypic.go), and the inner request would rerun the
// whole pipeline on the failing integrand for nothing. That restriction is a cost guard of the post-failure
// chain, not mathematics (CLAUDE.md section 7): a squarefree product is declined, "not handled", and the
// correct general version would merge it too. A squarefree part of degree 0 is the constant-field case
// (sqrt(2*x+2)*sqrt(x+1)), which keeps its radicals apart as in the genus-0 path.
//
// Rules of the genus-0 path that do NOT apply here: R2 (rational radicands only), R4 (genus 0) and R5 (no
// monomial radicand). They protect the routes that read the unmerged spelling (the App. A.1 split, the
// Chebyshev and 2F1 binomial routes) and run before the exact core. This rewrite runs only inside the
// post-failure radicand-square-factor route, for the outermost request, after all of them have declined.

import (
	"strings"

	"ferratica/ast"
)

// rewriteRadicalChainSharedFactor merges the radical factors of every maximal multiplicative chain of
// expr whose odd radicands share a factor into one sqrt of their product. See the file comment.
func rewriteRadicalChainSharedFactor(expr ast.Expr, variable string) ast.Expr {
	rw := radicalProductRewriter{variable: variable, sharedFactor: true}
	return rw.rewrite(expr)
}

// mergeChainSharedFactor is mergeChain under the scope of this file.
func (rw radicalProductRewriter) mergeChainSharedFactor(e *ast.BinaryExpr) (ast.Expr, bool) {
	var factors []radicalChainFactor
	neg := false
	rw.flattenChain(e, false, &neg, &factors)

	var groups []radicalGroup
	groupOf := make([]int, len(factors))
	for i, f := range factors {
		if f.radicand == nil {
			groupOf[i] = -1
			if mentionsVariableRadical(f.expr, rw.variable) {
				return nil, false
			}
			continue
		}
		p, ok := rw.radicandPolynomial(f.radicand)
		if !ok {
			return nil, false
		}
		g := -1
		for j := range groups {
			if groups[j].poly.Sub(p).IsZero() {
				g = j
				break
			}
		}
		if g < 0 {
			groups = append(groups, radicalGroup{radicand: f.radicand, poly: p, first: i})
			g = len(groups) - 1
		}
		groups[g].total += f.halves
		groupOf[i] = g
	}

	var odd []int
	for j, g := range groups {
		if g.total%2 != 0 {
			odd = append(odd, j)
		}
	}
	if len(odd) < 2 {
		return nil, false
	}
	product := groups[odd[0]].poly
	acc := cloneExprAST(groups[odd[0]].radicand)
	for _, j := range odd[1:] {
		product = product.Mul(groups[j].poly)
		acc = ast.NewMul(acc, cloneExprAST(groups[j].radicand))
	}
	if !radicandProductSharesFactor(product) {
		return nil, false
	}
	return rw.rebuildMergedChain(factors, groupOf, groups, acc, neg), true
}

// radicandPolynomial reads a radicand as a polynomial of degree >= 1 in the variable over Q(params).
func (rw radicalProductRewriter) radicandPolynomial(radicand ast.Expr) (*PolyOverField, bool) {
	if !isPolynomialRadicand(radicand) {
		return nil, false
	}
	p, err := BuildPolyOverField(cloneExprAST(radicand), rw.variable)
	if err != nil || p == nil {
		return nil, false
	}
	p = normalizePolyOverFieldInput(p)
	if p.Degree() < 1 {
		return nil, false
	}
	return p, true
}

// radicandProductSharesFactor reports that m has a squarefree factor of multiplicity >= 2 and positive
// degree, and that the factors of odd multiplicity have positive total degree (Yun's squarefree
// factorization, polynomial/squarefree.go). false when the factorization fails: a decline.
func radicandProductSharesFactor(m *PolyOverField) bool {
	factors, err := Squarefree(m)
	if err != nil {
		return false
	}
	repeated, oddDegree := false, 0
	for i := 1; i < len(factors); i++ {
		f := factors[i]
		if f == nil || f.Degree() < 1 {
			continue
		}
		if i >= 2 {
			repeated = true
		}
		if i%2 == 1 {
			oddDegree += f.Degree()
		}
	}
	return repeated && oddDegree >= 1
}

// outcomeCarriesNonElementaryCertificate reports the failed outcomes that publicIntegrationText prints as
// "Non-elementary integral": a proof (outcomeProvesNonElementary), or a partial residual whose exact result
// carries a certified NonElementaryReason (the App. A.1 split's descended certificates arrive that way). The
// shared-factor merge does not run over them.
func outcomeCarriesNonElementaryCertificate(o *IntegrationOutcome) bool {
	if outcomeProvesNonElementary(o) {
		return true
	}
	return o != nil && classifyIntegrationOutcomeSemantics(o) == IntegrationSemanticPartialResidual &&
		o.ExactResult != nil && strings.TrimSpace(o.ExactResult.NonElementaryReason) != ""
}
