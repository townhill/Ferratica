package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Linear transport of the decided pre-exact non-elementarity verdicts (Ferratica-qxvo9).
//
// preexact_obstruction_certificates.go (nested logarithms, sqrt(log x), exp(sqrt(log x)),
// log(x)/sqrt(x^2-1), log^k*arctan^j/(1+x^2)) and decideLogRationalRDE (x^m*R(log x)) each
// PROVE ∫G dx non-elementary for an exactly recognised kernel G. They match the bare kernel
// only, so 2*sqrt(log(x)), sqrt(log(x))/a, 5*log(x)/sqrt(x^2-1) or log(log(x))+1/x came back
// Undecided although the verdict carries over:
//
// Claim. Let K = Q(c_1..c_s) (the declared parameters, transcendental constants of D; Q without
// parameters), G one of the decided kernels (free of parameters), c ∈ K* and r ∈ K(x). If
// ∫(c·G + r) dx were elementary, so would be ∫G dx.
//
// Proof. By Bronstein Thm 2.4.1 and eq. (2.8) (p.47), after Hermite reduction (§2.2), every
// r ∈ K(x) has an antiderivative R = R_0 + Σ α log(gcd(D, A - αD')) with R_0 ∈ K(x) and α
// algebraic over K, i.e. R lies in an elementary extension of K(x) (Def 5.1.3/5.1.4, p.133).
// Let F, with DF = c·G + r, lie in an elementary extension E of the integrand's field. Adjoining
// the α and the logarithms of R to E gives an elementary extension E' of E (each generator is
// algebraic or a logarithm over the field before it), hence of the integrand's field, and
// (F - R)/c ∈ E' has derivative G because Dc = 0. That contradicts the decided proof for G.
// Each of those proofs uses only theorems stated for an arbitrary differential field of
// characteristic 0 (Bronstein Ch.4-6), so it holds verbatim over K, and G has no parameter:
// the verdict holds for EVERY parameter value at which c ≠ 0 and the integrand is defined.
//
// The step runs AFTER every route has failed (integrateExprPipeline), never before: a constant
// multiple of a decided kernel can still have a closed special-function antiderivative that a
// later route finds (log(log(x))/a = (x*log(log(x)) - Ei(log(x)))/a through derivative-divides),
// and an answer is worth more than the verdict. It upgrades an Undecided outcome to a proof and
// never removes a formula.
//
// What is NOT transported: two kernel terms (their sum can be elementary, e.g. the parts of a
// derivative), a non-constant coefficient (∫log(log(x))/x dx = log(x)*log(log(x)) - log(x) is
// elementary), and an additive term outside K(x) (its integral is not known to be elementary).

const decidedVerdictLinearTransportMethod = "decided-verdict-linear-transport"

// decideNonElementaryByLinearTransport returns (verdict, true) only when expr = c·G + r with G
// a decided kernel, c ∈ K* and r ∈ K(x) (claim above); ok=false claims nothing.
func decideNonElementaryByLinearTransport(expr ast.Expr, variable string, params []string) (preExactObstructionVerdict, bool) {
	if expr == nil || variable == "" || astNodeCount(expr) > powerTowerRDEMaxNodes {
		return preExactObstructionVerdict{}, false
	}
	constants := decidedVerdictConstantSymbols(params, variable)
	var terms []transportTerm
	collectSignedAdditiveTerms(expr, false, &terms)
	var (
		kernel      ast.Expr
		kernelSign  bool
		kernelFound bool
		rational    int
	)
	for _, term := range terms {
		if _, ok := buildKXRational(term.expr, variable, constants, nil); ok {
			rational++
			continue
		}
		if kernelFound {
			return preExactObstructionVerdict{}, false
		}
		kernel, kernelSign, kernelFound = term.expr, term.negated, true
	}
	if !kernelFound {
		return preExactObstructionVerdict{}, false
	}
	negated := kernelSign
	var constNums, constDens, varNums, varDens []ast.Expr
	splitConstantFactors(kernel, true, &negated, constants, &constNums, &constDens, &varNums, &varDens)
	if len(varNums) == 0 && len(varDens) == 0 {
		return preExactObstructionVerdict{}, false
	}
	c := NewRationalOne()
	for _, f := range constNums {
		v, ok := buildKXRational(f, "", constants, nil)
		if !ok {
			return preExactObstructionVerdict{}, false
		}
		c = c.Mul(v)
	}
	for _, f := range constDens {
		v, ok := buildKXRational(f, "", constants, nil)
		if !ok {
			return preExactObstructionVerdict{}, false
		}
		q, err := c.DivSafe(v)
		if err != nil || q == nil {
			return preExactObstructionVerdict{}, false
		}
		c = q
	}
	if negated {
		c = c.Neg()
	}
	if c.Simplify().IsZero() {
		return preExactObstructionVerdict{}, false
	}
	g := buildRemainingExpr(varNums, varDens)
	if g == nil {
		return preExactObstructionVerdict{}, false
	}
	// The claim needs G free of parameters (so the verdict specializes at every value with c != 0);
	// the decided classes are parameter-free shapes, and this keeps it so by construction.
	gSyms := map[string]bool{}
	collectFreeSymbols(g, gSyms)
	for name := range gSyms {
		if name != variable {
			return preExactObstructionVerdict{}, false
		}
	}
	inner, ok := decideTransportableKernel(g, variable)
	if !ok {
		return preExactObstructionVerdict{}, false
	}
	field := "Q"
	if ps := constantSymbolsOccurring(expr, constants); len(ps) > 0 {
		field = "K=Q(" + strings.Join(ps, ",") + ")"
	}
	reason := "integrand c*G+r with G=" + formatExpr(g) + ", c=" + c.Simplify().String() + " a nonzero constant of " + field + " and "
	if rational > 0 {
		reason += "r, the sum of the other terms, in " + field + "(x)"
	} else {
		reason += "r=0"
	}
	reason += ": ∫r is elementary (Hermite reduction §2.2 and Rothstein-Trager Thm 2.4.1, eq. 2.8, p.47), so an elementary ∫(c*G+r) " +
		"would give the elementary ∫G=(∫(c*G+r)-∫r)/c in an elementary extension (Def 5.1.4 p.133); G has no parameter, so the verdict " +
		"holds at every parameter value with c!=0; G is decided: " + inner.Reason
	return preExactObstructionVerdict{Method: decidedVerdictLinearTransportMethod, Reason: reason}, true
}

// decideTransportableKernel runs the decided pre-exact classes on a kernel G. Each is a proof
// over an arbitrary constant field of characteristic 0 (see the claim above).
//
// The exp towers of depth >= 3 joined in Ferratica-mz37d, after the audit that wrote out
// their proof (tryClassifyNestedExpTowerNonElementary). The depth-2 shapes (exp(exp(a*x+b)),
// exp((a*x+b)*exp(m*x+n))) are not listed: exp_of_exp_rde.go decides a strictly larger class
// directly (c*G + r included) and runs before this step.
func decideTransportableKernel(g ast.Expr, variable string) (preExactObstructionVerdict, bool) {
	if verdict, ok := decidePreExactObstruction(g, variable); ok {
		return verdict, true
	}
	if _, ok := tryClassifyNestedExpTowerNonElementary(g, variable); ok {
		return preExactObstructionVerdict{
			Method: "hyperexp-nested-exp-tower-non-elementary",
			Reason: "G=exp(...exp(a*x+b)...) of depth n>=3: by induction each T_j=exp(T_(j-1)) is a hyperexponential monomial over " +
				"Q(x)(T_1..T_(j-1)) with S^irr={T_j} (Bronstein Thm 5.1.2 p.130), and by Thm 5.9.1 (pp.160-161) ∫T_n is elementary only if " +
				"Dv+D(T_(n-2))*T_(n-1)*v=1 is solvable in Q(x)(T_1..T_(n-1)); decided: no solution, since v has no pole at a normal irreducible " +
				"(Lemma 6.1.1 p.182) and the bottom Laurent coefficient would satisfy Dv_r/v_r=-r*D(T_(n-2)), r!=0, which the induction excludes",
		}, true
	}
	if verdict, ok := decideLogRationalRDE(g, variable); ok && !verdict.Solvable {
		return preExactObstructionVerdict{
			Method: "log-rational-without-log-derivative-obstruction",
			Reason: verdict.Reason(),
		}, true
	}
	return preExactObstructionVerdict{}, false
}

type transportTerm struct {
	expr    ast.Expr
	negated bool
}

// collectSignedAdditiveTerms flattens the top-level sums, differences and signs of e.
func collectSignedAdditiveTerms(e ast.Expr, negated bool, out *[]transportTerm) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n != nil && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
			collectSignedAdditiveTerms(n.Left, negated, out)
			collectSignedAdditiveTerms(n.Right, negated != (n.Op == ast.BinarySub), out)
			return
		}
	case *ast.UnaryExpr:
		if n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) {
			collectSignedAdditiveTerms(n.Expr, negated != (n.Op == ast.UnaryMinus), out)
			return
		}
	}
	*out = append(*out, transportTerm{expr: e, negated: negated})
}

// splitConstantFactors flattens the products, quotients and signs of e into factors, sorting
// each into the x-free factors of K (buildable with no variable) and the rest.
func splitConstantFactors(e ast.Expr, numerator bool, negated *bool, constants map[string]bool,
	constNums, constDens, varNums, varDens *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryMul {
			splitConstantFactors(n.Left, numerator, negated, constants, constNums, constDens, varNums, varDens)
			splitConstantFactors(n.Right, numerator, negated, constants, constNums, constDens, varNums, varDens)
			return
		}
		if n != nil && n.Op == ast.BinaryDiv {
			splitConstantFactors(n.Left, numerator, negated, constants, constNums, constDens, varNums, varDens)
			splitConstantFactors(n.Right, !numerator, negated, constants, constNums, constDens, varNums, varDens)
			return
		}
	case *ast.UnaryExpr:
		if n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) {
			if n.Op == ast.UnaryMinus {
				*negated = !*negated
			}
			splitConstantFactors(n.Expr, numerator, negated, constants, constNums, constDens, varNums, varDens)
			return
		}
	}
	_, isConstant := buildKXRational(e, "", constants, nil)
	switch {
	case isConstant && numerator:
		*constNums = append(*constNums, e)
	case isConstant:
		*constDens = append(*constDens, e)
	case numerator:
		*varNums = append(*varNums, e)
	default:
		*varDens = append(*varDens, e)
	}
}

// decidedVerdictLinearTransportOutcome is the post-failure step of integrateExprPipeline: when
// no route found an antiderivative and the outcome is not already a proof, it returns the
// transported verdict for expr (the integrand as given, or its service normalization, which is
// what the pre-exact deciders see).
func decidedVerdictLinearTransportOutcome(expr, variable string, opts *IntegrateOptions, failed *IntegrationOutcome) (*IntegrationOutcome, bool) {
	if !outcomeHasNoAntiderivative(failed) || outcomeProvesNonElementary(failed) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil {
		params = opts.Params
	}
	verdict, ok := decideNonElementaryByLinearTransport(parsed, variable, params)
	if !ok {
		verdict, ok = decideNonElementaryByLinearTransport(normalizeIntegrationServiceAST(cloneExprAST(parsed), variable), variable, params)
	}
	if !ok {
		return nil, false
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine:   "service-postcore-verdict",
			Method:   verdict.Method,
			Verified: false,
			Reason:   verdict.Reason,
		},
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
	}, true
}
