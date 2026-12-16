package polynomial

// Partial fractions of the rational cofactor of one inverse function (RUBI batch 25, 5.3.2 line 1168 and
// 7.2 line 509):
//
//	(a + b*arctan(c*x))/(x^3*(d + e*x^2)^3),   (a + b*acosh(c*x))/(x^3*(d + e*x^2)^3).
//
// THEOREM (Bronstein, Symbolic Integration I, Ch. 2.7, the full partial fraction decomposition). For R = A/D in
// K(x) with the squarefree factorization D = prod D_i^i and the D_i pairwise coprime, R = P + sum_i sum_j
// A_ij/D_i^j with deg A_ij < deg D_i, an identity of rational functions (FullPartialFraction). So with the
// integrand f = P0 + P1*F(u), F one inverse call and P0, P1 rational,
//
//	int f dx = int P0 dx + sum int (A_ij/D_i^j)*F(u) dx + int P*F(u) dx
//
// by linearity, each piece integrated by the full pipeline at the caller's level. The pieces are the shapes
// the inverse-function routes answer in seconds (x*arctan(c*x)/(d+e*x^2)^3, arctan(c*x)/x^3), where the
// theta image of the whole cofactor is a partial fraction problem of degree 9 in E = exp(2*i*theta) over four
// parameters that runs for minutes (integrate_inverse_trig_substitution.go). The sum is accepted only after
// the branch-aware complex-AD certificate and the real-axis gate against the ORIGINAL integrand. A
// POST-FAILURE route; a decline is "not handled", never a verdict.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseCallPartialFractionPieces returns the pieces of the file comment, or the reason it declines: the integrand
// is not P0 + P1*F(u) with P1 rational and its denominator split by at least two coprime factors.
func inverseCallPartialFractionPieces(parsed ast.Expr, variable string, params []string) ([]ast.Expr, string) {
	calls := icpfCalls(parsed, variable)
	if len(calls) != 1 {
		return nil, fmt.Sprintf("%d inverse calls", len(calls))
	}
	call := calls[0]
	image := sfbpReplaceSubexpr(cloneExprAST(parsed), sfbpKey(call), ast.NewVar(ihepSymbol))
	var p0 ast.Expr
	p1, ok := epRun(func() (ast.Expr, bool) {
		var p1 ast.Expr
		p0, p1 = ihepLinear(image, ihepSymbol)
		return p1, p1 != nil
	})
	if !ok || p1 == nil {
		return nil, "not linear in the call"
	}
	if _, symbols, rational := sfbpSymbolizePowers(p1, variable); !rational || len(symbols) > 0 {
		return nil, "cofactor not rational"
	}
	b := NewFieldBuilderWithParams(variable, params)
	f, err := b.BuildNormalized(p1)
	if err != nil || f == nil || f.IsZero() || len(b.Field.Extensions) > 0 {
		return nil, "cofactor did not build over Q(params)(x)"
	}
	pf, ok := inverseCallPartialFraction(f.Simplify(), variable)
	if !ok {
		return nil, "fewer than two coprime denominator factors"
	}
	var pieces []ast.Expr
	add := func(text string) bool {
		piece, okP := sfbpParse(b.FormatWithSubstitution(text))
		if !okP {
			return false
		}
		pieces = append(pieces, ast.NewMul(piece, cloneExprAST(call)))
		return true
	}
	if pf.PolynomialPart != nil && !normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
		if !add(pf.PolynomialPart.String()) {
			return nil, "a piece did not parse"
		}
	}
	for _, term := range pf.Terms {
		if term.Denominator == nil {
			return nil, "a term has no denominator"
		}
		for j, num := range term.Numerators {
			if num == nil || normalizePolyOverFieldInput(num).IsZero() {
				continue
			}
			if !add(fmt.Sprintf("(%s)/(%s)^(%d)", num.String(), term.Denominator.String(), j+1)) {
				return nil, "a piece did not parse"
			}
		}
	}
	if p0 != nil && !sfbpIsZero(p0) {
		pieces = append(pieces, cloneExprAST(p0))
	}
	if len(pieces) < 2 {
		return nil, "one piece"
	}
	return pieces, ""
}

// icpfNames are the inverse functions the route splits for: each piece goes to the routes of its own call.
var icpfNames = map[string]bool{
	"arctan": true, "atan": true, "arccot": true, "acot": true, "arcsin": true, "asin": true, "arccos": true, "acos": true,
	"arcsec": true, "asec": true, "arccsc": true, "acsc": true,
	"atanh": true, "arctanh": true, "acoth": true, "arccoth": true, "asinh": true, "arcsinh": true, "acosh": true,
	"arccosh": true, "asech": true, "arcsech": true, "acsch": true, "arccsch": true,
}

// icpfCalls lists the distinct inverse calls of e in the variable (outermost only).
func icpfCalls(e ast.Expr, variable string) []*ast.CallExpr {
	seen := map[string]bool{}
	var out []*ast.CallExpr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && icpfNames[strings.ToLower(v.Callee.Name)] && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if key := sfbpKey(v); !seen[key] {
					seen[key] = true
					out = append(out, v)
				}
				return
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// inverseCallPartialFraction is FullPartialFraction with at least two terms. When the factorization over Q
// leaves the squarefree factors whole (FactorUnivariateQ does not split parametric coefficients, and
// x*(d+e*x^2) is the one squarefree factor of x^3*(d+e*x^2)^3), the power of x is split off: x^k and the
// squarefree factors of D/x^k are pairwise coprime, which is all PartialFraction needs.
func inverseCallPartialFraction(f *RationalFunc, variable string) (*PartialFractionResult, bool) {
	if pf, err := FullPartialFraction(f, variable); err == nil && pf != nil && len(pf.Terms) >= 2 {
		return pf, true
	}
	num, errN := PolyMVToPolyOverFieldSafe(f.Num, variable)
	den, errD := PolyMVToPolyOverFieldSafe(f.Den, variable)
	if errN != nil || errD != nil {
		return nil, false
	}
	num, den = normalizePolyOverFieldInput(num), normalizePolyOverFieldInput(den)
	k := 0
	for k <= den.Degree() {
		if c := coeffAtPolyOverField(den, k); c != nil && !c.IsZero() {
			break
		}
		k++
	}
	if k == 0 || k >= den.Degree() {
		return nil, false
	}
	xk := NewPolyOverFieldMonomial(variable, rationalOne, k)
	rest, rem, err := PolyDivide(den, xk)
	if err != nil || !rem.IsZero() {
		return nil, false
	}
	sq, err := Squarefree(rest)
	if err != nil {
		return nil, false
	}
	denominators := []*PolyOverField{NewPolyOverFieldVar(variable)}
	exponents := []int{k}
	product := xk
	for i := 1; i < len(sq); i++ {
		if sq[i] == nil || sq[i].Degree() <= 0 {
			continue
		}
		pow, perr := polyPow(sq[i], i)
		if perr != nil {
			return nil, false
		}
		denominators = append(denominators, sq[i])
		exponents = append(exponents, i)
		product = product.Mul(pow)
	}
	if len(denominators) < 2 {
		return nil, false
	}
	content, rem, err := PolyDivide(den, product)
	if err != nil || !rem.IsZero() || content == nil || content.Degree() > 0 || content.Const == nil || content.Const.IsZero() {
		return nil, false
	}
	q, r, err := PolyDivide(num, den)
	if err != nil {
		return nil, false
	}
	pf, err := PartialFraction(r.Mul(NewPolyOverFieldConst(content.Const.Inv())), denominators, exponents)
	if err != nil || pf == nil {
		return nil, false
	}
	if pf.PolynomialPart == nil {
		pf.PolynomialPart = q
	} else {
		pf.PolynomialPart = pf.PolynomialPart.Add(q)
	}
	return pf, true
}

// inverseCallPartialFractionsFallbackOutcome is the post-failure route of integrateExprPipeline.
func inverseCallPartialFractionsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := ihRouteParams(opts, parsed, variable)
	decline := func(why string) (*IntegrationOutcome, bool) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-call-partial-fractions declined on %q: %s\n", expr, why)
		}
		return nil, false
	}
	pieces, why := inverseCallPartialFractionPieces(parsed, variable, params)
	if why != "" {
		return decline(why)
	}
	answer, _, ok := postFailureIntegrateTerms(pieces, variable, params, shareAlgebraicCoreMemo(opts))
	if !ok || strings.TrimSpace(answer) == "" {
		return decline(fmt.Sprintf("a piece of %d was not integrated", len(pieces)))
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return decline("not certified: " + ver.Details)
	}
	if real, why := ihRealAxisAccept(expr, answer, variable, params); !real {
		return decline("real axis: " + why + " (answer " + answer + ")")
	}
	reason := "Full partial fractions of the rational cofactor of the inverse function over the squarefree factors of its denominator (Bronstein, Symbolic Integration I, Ch. 2.7); each piece integrated by the full pipeline; the sum checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-call-partial-fractions", "Partial Fractions of an Inverse Function's Cofactor", reason), true
}
