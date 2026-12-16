package polynomial

// Merging radicals of one index into a single radical, with the unit carried
// (Ferratica-uzrxh).
//
// RUBI 1.2.1.2 line 2587 is 1/((b*e-c*e*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3)). The two cube roots
// generate a degree-9 compositum over K(x), which the exact core declines; but their radicands
// multiply to the binomial e*(b^3-c^3*x^3), and int (e*(b^3-c^3*x^3))^(-1/3) dx is elementary by
// Chebyshev's theorem ((m+1)/n + p = 1/3 - 1/3 is an integer), which the binomial routes answer
// at once. RUBI's own answer carries the quotient
//
//	(b^3*e-c^3*e*x^3)^(1/3) / ((b*e-c*e*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3))
//
// as a factor: that is the unit this route makes explicit.
//
// THE MATH. For polynomials P_1, ..., P_r in K[x] and integers k_i of one sign s, with M = prod
// P_i^|k_i|, the products prod P_i^(k_i/n) and M^(s/n) are n-th roots of the same value, so
//
//	zeta := prod P_i^(k_i/n) / M^(s/n)
//
// is an n-th root of unity at every x, continuous where the radicals are analytic, hence locally
// constant with D(zeta) = 0 off the branch cuts (Corless-Jeffrey, The Unwinding Number, SIGSAM
// Bull. 30(2) 1996, Thm 5 p.31: the two sides differ by exp(2*pi*i*K/n) for the unwinding number K
// of the sum of the logarithms). So f = R(x) * prod P_i^(k_i/n) = zeta * R(x) * M^(s/n), and for any
// G with D(G) = R*M^(s/n), F = zeta*G satisfies D(F) = zeta*D(G) = f on every region. Elementarity
// is preserved both ways (K(x, M^(1/n)) is a subfield of the compositum, and zeta is a constant of
// the algebra), so a non-elementary merged image would transport; the route declines in that case
// and leaves the verdict to the routes that follow, as the image is integrated under nestedWork.
//
// For n = 2 the pipeline already merges square roots before integrating and transports the answer
// back through the Kummer analysis of radical_branch_transport.go, which is exact and region-aware;
// this route is for n >= 3 only, where that analysis (Kummer theory of exponent 2) does not apply.
// WHAT IS NOT DONE. Mixed exponent signs (a rational merged radicand), radicands that are not
// polynomials in x, and sums (the integrand must be one product) decline. The candidate ships only
// through the last-resort gate (the independent complex-AD refuter at parameter bindings of both
// signs, then the reviewed allowlist entry "same-index-radical-merge").

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// sameIndexRadicalFactor is one radical factor P^(k/n) of the product (k signed: a denominator
// factor contributes -k).
type sameIndexRadicalFactor struct {
	node ast.Expr       // the factor as written
	base ast.Expr       // P as written
	poly *PolyOverField // P
	k    *big.Int       // signed numerator of the exponent
	n    *big.Int       // the index (> 0)
	// inDen records that node was written in the denominator, so the factor is 1/node.
	inDen bool
}

// tryIntegrateSameIndexRadicalMerge is the route. ok=false is "not handled", never a verdict.
func tryIntegrateSameIndexRadicalMerge(expr ast.Expr, variable string, opts *IntegrateOptions) (string, bool) {
	if expr == nil || variable == "" || opts == nil || opts.integrationDeadlineExpired() {
		return "", false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(expr))
	var others []ast.Expr // non-radical factors, as written, with their position
	var otherDen []bool
	byIndex := map[string][]sameIndexRadicalFactor{}
	var indexOrder []string
	collect := func(f ast.Expr, inDen bool) bool {
		base, exp, ok := splitRadicalFactor(f)
		if !ok || !containsVariable(base, variable) {
			others = append(others, f)
			otherDen = append(otherDen, inDen)
			return true
		}
		p, err := BuildPolyOverField(cloneExprAST(base), variable)
		if err != nil || p == nil {
			return false // a non-polynomial radicand: not this route's shape
		}
		p = normalizePolyOverFieldInput(p)
		if p.Degree() < 1 {
			return false
		}
		k := new(big.Int).Set(exp.Num())
		if inDen {
			k.Neg(k)
		}
		key := exp.Denom().String()
		if _, seen := byIndex[key]; !seen {
			indexOrder = append(indexOrder, key)
		}
		byIndex[key] = append(byIndex[key], sameIndexRadicalFactor{node: f, base: cloneExprAST(base), poly: p, k: k, n: new(big.Int).Set(exp.Denom()), inDen: inDen})
		return true
	}
	for _, f := range nums {
		if !collect(f, false) {
			return "", false
		}
	}
	for _, f := range dens {
		if !collect(f, true) {
			return "", false
		}
	}
	// One group with index >= 3, at least two DISTINCT radicands and exponents of one sign.
	var group []sameIndexRadicalFactor
	for _, key := range indexOrder {
		g := byIndex[key]
		if g[0].n.Cmp(big.NewInt(3)) < 0 || len(g) < 2 {
			continue
		}
		distinct := map[string]bool{}
		sgn := g[0].k.Sign()
		ok := sgn != 0
		for _, f := range g {
			distinct[f.poly.String()] = true
			if f.k.Sign() != sgn {
				ok = false
			}
		}
		if ok && len(distinct) >= 2 {
			group = g
			break
		}
	}
	if group == nil {
		return "", false
	}
	n := group[0].n
	sgn := group[0].k.Sign()
	// M = prod P_i^|k_i| as a polynomial, and zeta = prod P_i^(k_i/n) / M^(s/n).
	M := NewPolyOverFieldConst(NewRationalOne())
	// product = prod P_i^(k_i/n) exactly as written: a factor written in the denominator divides
	// (Ferratica-b20d1: it used to multiply, so 1/((a+b*x)^(1/3)*(c+d*x)^(1/3)) carried
	// (a+b*x)^(1/3)*(c+d*x)^(1/3)*M^(1/3), which is not a root of unity).
	var prodNums, prodDens []ast.Expr
	for _, f := range group {
		absK := new(big.Int).Abs(f.k)
		for i := int64(0); i < absK.Int64(); i++ {
			M = M.Mul(f.poly)
		}
		if f.inDen {
			prodDens = append(prodDens, cloneExprAST(f.node))
		} else {
			prodNums = append(prodNums, cloneExprAST(f.node))
		}
	}
	M = normalizePolyOverFieldInput(M)
	mAST, perr := parseStandaloneExpr(M.String())
	if perr != nil || mAST == nil {
		return "", false
	}
	// zeta = product / M^(s/n), written with the positive power M^(1/n) on the side that leaves no
	// reciprocal of a reciprocal.
	positiveRoot := ast.NewPower(cloneExprAST(mAST), ast.NewNumberLiteral(new(big.Rat).SetFrac(big.NewInt(1), n)))
	if sgn > 0 {
		prodDens = append(prodDens, positiveRoot)
	} else {
		prodNums = append(prodNums, positiveRoot)
	}
	zeta := crsrAssembleQuotient(prodNums, prodDens)
	// The merged integrand: the other factors as written, the group replaced by M^(1/n) (numerator
	// for positive exponents, denominator for negative ones), with the ungrouped radicals too.
	var mergedNums, mergedDens []ast.Expr
	for i, f := range others {
		if otherDen[i] {
			mergedDens = append(mergedDens, cloneExprAST(f))
		} else {
			mergedNums = append(mergedNums, cloneExprAST(f))
		}
	}
	for _, key := range indexOrder {
		if key == n.String() {
			continue
		}
		for _, f := range byIndex[key] {
			if f.k.Sign() < 0 {
				mergedDens = append(mergedDens, cloneExprAST(f.node))
			} else {
				mergedNums = append(mergedNums, cloneExprAST(f.node))
			}
		}
	}
	root := ast.NewPower(cloneExprAST(mAST), ast.NewNumberLiteral(new(big.Rat).SetFrac(big.NewInt(1), n)))
	if sgn > 0 {
		mergedNums = append(mergedNums, root)
	} else {
		mergedDens = append(mergedDens, root)
	}
	if sign < 0 {
		mergedNums = append(mergedNums, ast.NewNumberLiteral(big.NewRat(-1, 1)))
	}
	image := crsrAssembleQuotient(mergedNums, mergedDens)
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return "", false
	}
	sub, err := IntegrateExpr(imageText, variable, &IntegrateOptions{
		Params:          append([]string(nil), opts.Params...),
		AllowSplit:      opts.AllowSplit,
		AllowHeuristics: opts.AllowHeuristics,
		Verify:          opts.Verify,
		DisplayMode:     opts.DisplayMode,
		TimeLimit:       opts.TimeLimit,
		nestedWork:      true,
	})
	if err != nil || sub == nil {
		return "", false
	}
	got := strings.TrimSpace(sub.Formatted)
	if got == "" || isNonElementaryOutputString(got) {
		return "", false
	}
	zetaText := strings.TrimSpace(formatExpr(zeta))
	if containsNonParserDisplayNotation(got) {
		// A rendered root sum (the parametric binomial image (e*(b^3-c^3*x^3))^(-1/3) integrates to
		// Sigma_{z: z^3*e*c^3+1=0} ...): the product zeta*(Sigma ...) is itself a rendered root-sum
		// answer, which the rendered evaluator reads and the root-sum refuter and the RUBI
		// comparison decide numerically. The image is accepted only on a rendered Match against the
		// merged integrand (verifyRenderedRootSumNumeric), the one kind of evidence a rendered root
		// sum admits; anything else declines.
		if !answerHasRootSum(got) || verifyRenderedRootSumNumeric(imageText, got, variable) != renderedMatch {
			return "", false
		}
		// The unit is folded into the plain part and into each block's coefficient
		// (distributeFactorOverRootSums), so the answer is a top-level sum of a plain part and
		// blocks, the one rendered root-sum shape every reader understands; the result is then
		// checked against the ORIGINAL integrand, not only the merged image.
		candidate, ok := distributeFactorOverRootSums(zetaText, got)
		if !ok {
			return "", false
		}
		if _, _, err := rsBuildEnvExpr(candidate); err != nil {
			return "", false
		}
		if verifyRenderedRootSumNumeric(strings.TrimSpace(formatExpr(expr)), candidate, variable) != renderedMatch {
			return "", false
		}
		return candidate, true
	}
	gAST, errs := parser.Parse(got)
	if len(errs) > 0 || gAST == nil {
		return "", false
	}
	if sub.Status != IntegrationStatusSuccess {
		// Status is not a reliable proxy (radical_components.go): decide the image by the
		// independent checks against the MERGED integrand.
		if !radicalTransportCertifiesExactly(got, imageText, variable) &&
			!radicalTransportVerifies(got, imageText, variable, radicalTransportBindings(radicalTransportParams(variable, image, gAST))) {
			return "", false
		}
	}
	candidate := strings.TrimSpace(formatExpr(ast.NewMul(zeta, gAST)))
	// The image's answer may call a special function (the quadratic image Q^(-1/3) integrates to a
	// 2F1), which the last-resort gate's refuter cannot evaluate: it then finds "no counterexample"
	// for any unit. The branch-aware complex-AD check reads those functions, so a candidate it
	// REFUTES against the original integrand is declined here (Ferratica-b20d1). An
	// inconclusive check declines nothing: the gate decides as before.
	if ver := verifyHypergeometricAnswerByComplexAD(strings.TrimSpace(formatExpr(expr)), candidate, variable); ver != nil && ver.Refuted() {
		return "", false
	}
	return candidate, true
}
