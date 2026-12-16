package polynomial

// A rational function of x and ONE logarithm, split by partial fractions in the logarithm (RUBI 3.3 line 292,
// Ferratica-xmt6s):
//
//	(1+x)/(log(x)*(x+log(x))) = (1+x)/(x*log(x)) - (1+x)/(x*(x+log(x))),
//	int = li(x) + log(log(x)) - log(x + log(x)).
//
// THEOREM (Bronstein, Symbolic Integration I, Ch. 2.7, partial fractions over a field, here the field K(x) and
// the indeterminate t). Let f = A/D in K(x)(t) with D = c*prod D_i^(e_i), c in K(x) and the D_i in K(x)[t]
// pairwise coprime. Then f = P + sum_i sum_{j <= e_i} A_ij/D_i^j with P, A_ij in K(x)[t] and deg_t A_ij <
// deg_t D_i, an identity of rational functions in two indeterminates (PartialFraction). Substituting t = log(u)
// keeps it an identity of functions, so by linearity
//
//	int f dx = int P dx + sum_i int (sum_j A_ij/D_i^j) dx,
//
// each piece integrated by the full pipeline as a nested request. In the monomial extension K(x)(t), t = log(u),
// the pieces separate what the Risch algorithm keeps apart (Ch. 5.6, the residue criterion per coprime factor of
// the denominator): a factor whose residues are constants gives logarithms (x+log(x) above, residue -1), a factor
// whose residues are not (log(x) above, residue 1+x) gives the piece that is elementary only up to li.
//
// The D_i are the denominator's factors AS WRITTEN, checked pairwise coprime by a gcd in K(x)[t]: over K(x) the
// factorizer does not split t^2 + x*t. When the written denominator is one factor, the squarefree split of
// inverseCallPartialFraction is tried. One piece per factor D_i, with all its powers: Hermite reduction mixes the
// powers of one factor, so separating them could leave two unanswered pieces whose sum has an answer.
//
// A LAST-RESORT route, outermost request only: it runs when every other route has returned no antiderivative and
// no proof, so it never replaces an elementary answer or a verdict. It is accepted only when EVERY piece is
// answered and the sum certifies against the ORIGINAL integrand (complex AD and the real-axis gate). A decline is
// "not handled", never a verdict: 1/(log(x)*(x+log(x))) has the unanswered piece 1/(x*(x+log(x))) and declines.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	logPoleSplitMethod = "log-pole-split"
	// lpsMaxDenominatorDegree bounds the degree in the logarithm of the denominator that is split. CLAUDE.md section 7
	// override (hang guard, Ferratica-xmt6s): the extended Euclidean steps of PartialFraction over K(x) have no
	// deadline and their coefficients swell with the degree. Three factors over Q(a,b,c,d) took 1.6 s at degree 8 and
	// were not finished after 110 s at degree 9, (1+x)/(log(x)^2*(a+b*x+c*log(x))^4*(d+x*log(x))^3). The complete
	// version splits any degree with a metered Euclidean algorithm; beyond the bound this route declines.
	lpsMaxDenominatorDegree = 8
)

// lpsLogCalls lists the distinct outermost logarithms of e whose argument contains the variable.
func lpsLogCalls(e ast.Expr, variable string) []*ast.CallExpr {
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
			name := ""
			if v.Callee != nil {
				name = strings.ToLower(v.Callee.Name)
			}
			if (name == "log" || name == "ln") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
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

// lpsWrittenFactors returns the denominator factors of image that contain t, as polynomials in t over K(x) with
// their multiplicities, equal factors merged. ok=false when a factor is not a polynomial in t to a positive
// integer power, or two distinct factors have a common divisor.
func lpsWrittenFactors(image ast.Expr, t string, b *FieldBuilder) ([]*PolyOverField, []int, bool) {
	var factors []*PolyOverField
	var exponents []int
	index := map[string]int{}
	for _, f := range speFactors(image, false, nil) {
		if !f.inverse || !containsVariable(f.e, t) {
			continue
		}
		base, k := f.e, 1
		if pow, isPow := f.e.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
			r, numeric := evalNumericRationalConstant(pow.Right)
			if !numeric || r == nil || !r.IsInt() || r.Sign() <= 0 || !r.Num().IsInt64() || r.Num().Int64() > 64 {
				return nil, nil, false
			}
			base, k = pow.Left, int(r.Num().Int64())
		}
		g, err := b.BuildNormalized(base)
		if err != nil || g == nil || g.IsZero() {
			return nil, nil, false
		}
		p, errN := PolyMVToPolyOverFieldSafe(g.Num, t)
		d, errD := PolyMVToPolyOverFieldSafe(g.Den, t)
		if errN != nil || errD != nil || normalizePolyOverFieldInput(d).Degree() > 0 {
			return nil, nil, false
		}
		if p = normalizePolyOverFieldInput(p); p.Degree() < 1 {
			continue
		}
		key := p.String()
		if i, seen := index[key]; seen {
			exponents[i] += k
			continue
		}
		index[key] = len(factors)
		factors, exponents = append(factors, p), append(exponents, k)
	}
	for i := range factors {
		for j := i + 1; j < len(factors); j++ {
			g, err := PolyGCD(factors[i], factors[j])
			if err != nil || g == nil || normalizePolyOverFieldInput(g).Degree() > 0 {
				return nil, nil, false
			}
		}
	}
	return factors, exponents, len(factors) >= 2
}

// lpsPartialFraction decomposes num/den over the pairwise coprime factors: with Pi = prod D_i^(e_i), the
// quotient num*Pi/den must be a polynomial in t (den = c*Pi up to cancelled factors), else ok=false.
func lpsPartialFraction(num, den *PolyOverField, factors []*PolyOverField, exponents []int) (*PartialFractionResult, bool) {
	product := NewPolyOverFieldConst(rationalOne)
	for i, d := range factors {
		pow, err := polyPow(d, exponents[i])
		if err != nil {
			return nil, false
		}
		product = product.Mul(pow)
	}
	a, rem, err := PolyDivide(num.Mul(product), den)
	if err != nil || !normalizePolyOverFieldInput(rem).IsZero() {
		return nil, false
	}
	q, r, err := PolyDivide(a, product)
	if err != nil {
		return nil, false
	}
	pf, err := PartialFraction(r, factors, exponents)
	if err != nil || pf == nil {
		return nil, false
	}
	polynomial := q
	if pf.PolynomialPart != nil {
		polynomial = pf.PolynomialPart.Add(q)
	}
	return &PartialFractionResult{PolynomialPart: polynomial, Terms: pf.Terms}, true
}

// lpsPieceTexts writes the polynomial part and one sum per denominator factor, in the builder's names.
func lpsPieceTexts(pf *PartialFractionResult) []string {
	var texts []string
	if pf.PolynomialPart != nil && !normalizePolyOverFieldInput(pf.PolynomialPart).IsZero() {
		texts = append(texts, pf.PolynomialPart.String())
	}
	for _, term := range pf.Terms {
		if term.Denominator == nil {
			return nil
		}
		var parts []string
		for j, num := range term.Numerators {
			if num == nil || normalizePolyOverFieldInput(num).IsZero() {
				continue
			}
			if j == 0 {
				parts = append(parts, fmt.Sprintf("(%s)/(%s)", num.String(), term.Denominator.String()))
				continue
			}
			parts = append(parts, fmt.Sprintf("(%s)/(%s)^(%d)", num.String(), term.Denominator.String(), j+1))
		}
		if len(parts) > 0 {
			texts = append(texts, strings.Join(parts, " + "))
		}
	}
	return texts
}

// logPoleSplitPieces returns the pieces of the file comment, or the reason it declines.
func logPoleSplitPieces(parsed ast.Expr, variable string, params []string) (pieces []ast.Expr, why string) {
	defer func() {
		if r := recover(); r != nil {
			pieces, why = nil, fmt.Sprintf("panic: %v", r)
		}
	}()
	// The gcds below are taken in K(x)[t] with K = Q(params), where i would be one more indeterminate:
	// log(x)-i*x and i*log(x)+x = i*(log(x)-i*x) would pass as coprime and the split would divide by 1+i^2 = 0.
	if astMentionsImaginaryUnit(parsed) {
		return nil, "the imaginary unit occurs"
	}
	calls := lpsLogCalls(parsed, variable)
	if len(calls) != 1 {
		return nil, fmt.Sprintf("%d logarithms", len(calls))
	}
	call := calls[0]
	t := freshVariableName("lpst", parsed)
	image := sfbpReplaceSubexpr(cloneExprAST(parsed), sfbpKey(call), ast.NewVar(t))
	if _, symbols, rational := sfbpSymbolizePowers(image, variable); !rational || len(symbols) > 0 {
		return nil, "not rational in x and the logarithm"
	}
	b := NewFieldBuilderWithParams(t, append(append([]string{}, params...), variable))
	f, err := b.BuildNormalized(image)
	if err != nil || f == nil || f.IsZero() || len(b.Field.Extensions) > 0 {
		return nil, "the image did not build over K(x)(t)"
	}
	num, errN := PolyMVToPolyOverFieldSafe(f.Num, t)
	den, errD := PolyMVToPolyOverFieldSafe(f.Den, t)
	if errN != nil || errD != nil {
		return nil, "the image is not a quotient of polynomials in t"
	}
	if degree := normalizePolyOverFieldInput(den).Degree(); degree > lpsMaxDenominatorDegree {
		return nil, fmt.Sprintf("denominator of degree %d in the logarithm", degree)
	}
	var pf *PartialFractionResult
	ok := false
	if factors, exponents, coprime := lpsWrittenFactors(image, t, b); coprime {
		pf, ok = lpsPartialFraction(normalizePolyOverFieldInput(num), normalizePolyOverFieldInput(den), factors, exponents)
	}
	if !ok {
		if pf, ok = inverseCallPartialFraction(f.Simplify(), t); !ok {
			return nil, "fewer than two coprime denominator factors"
		}
	}
	for _, text := range lpsPieceTexts(pf) {
		piece, okP := sfbpParse(b.FormatWithSubstitution(text))
		if !okP {
			return nil, "a piece did not parse"
		}
		pieces = append(pieces, substituteSymbolAST(piece, t, cloneExprAST(call)))
	}
	if len(pieces) < 2 {
		return nil, "one piece"
	}
	return pieces, ""
}

// logPoleSplitOutcome is the last-resort route of integrateExprPipeline; request is bppfLastResortRequest of the
// pipeline's frame. The pieces are nested requests that keep this request's deadline.
func logPoleSplitOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "log(") && !strings.Contains(lower, "ln(") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	decline := func(why string) (*IntegrationOutcome, bool) {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s declined on %q: %s\n", logPoleSplitMethod, expr, why)
		}
		return nil, false
	}
	params := ihRouteParams(opts, parsed, variable)
	pieces, why := logPoleSplitPieces(parsed, variable, params)
	if why != "" {
		return decline(why)
	}
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		for _, piece := range pieces {
			fmt.Fprintf(os.Stderr, "%s piece of %q: %s\n", logPoleSplitMethod, expr, sfbpKey(piece))
		}
	}
	answer, _, ok := postFailureIntegrateTerms(pieces, variable, params, shareCoreMemoWithinDeadline(opts))
	if !ok || strings.TrimSpace(answer) == "" {
		return decline(fmt.Sprintf("a piece of %d was not integrated", len(pieces)))
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return decline("not certified: " + ver.Details + " (answer " + answer + ")")
	}
	if bppfRefutedOnRealAxis(logPoleSplitMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := "Partial fractions in the logarithm t over K(x), on the pairwise coprime factors of the denominator (Bronstein, Symbolic " +
		"Integration I, Ch. 2.7): an identity of rational functions of x and t. Each piece was integrated by the full pipeline and " +
		"the sum checked against the original integrand. A special function in the answer is not a proof that no elementary " +
		"antiderivative exists."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, logPoleSplitMethod, "Partial Fractions in a Logarithm", reason), true
}
