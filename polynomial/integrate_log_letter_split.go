package polynomial

// A logarithm symbol with several letters split into one-letter logarithms plus a locally constant term
// (RUBI 3.3.2 "log(e*(f*(a+b*x)^p*(c+d*x)^q)^r)^2/(a+b*x)", batch 22 round 4, family K3).
//
// THE CLASS. The class of integrate_log_polylog.go (R(x) times a polynomial in logarithm symbols u_j = log(g_j(x)) as the
// user wrote them) in which some u has a derivative with at least two simple poles,
//
//	D u = sum_i n_i/(x - beta_i)        (a product of two powers under the log, a quadratic argument, ...).
//
// The engine reads a symbol only through D u, and its ladders (rules (c), (d), polarization) need one letter per symbol, so
// u^2/(x - beta_1) had no reading. THE SPLIT: put
//
//	kappa = u - sum_i n_i*log(lin_i),     D lin_i/lin_i = 1/(x - beta_i),
//
// where lin_i is the letter's own log argument. D kappa = D u - sum_i n_i/(x - beta_i) = 0 EXACTLY, so kappa is a
// constant of the differential field (on each real interval it is the locally constant difference the unwinding number
// accounts for: Corless-Jeffrey, The Unwinding Number, eq. (5) and Thm 1; it is never rewritten, it stays as the
// expression u - sum n_i*log(lin_i) in the answer). The integrand with u replaced by kappa + sum n_i*log(lin_i), kappa an
// extra parameter, is an instance of the one-letter class, integrated by lpCore (NIST Handbook 25.12.1-25.12.2:
// d/dz Li_k(z) = Li_(k-1)(z)/z), and kappa is replaced by its definition. Every step is a derivative identity.
//
// The answer is accepted only after the complex-AD certificate and the real-axis acceptance of lpRouteOutcome. A decline is
// "not handled", never a verdict. A POST-FAILURE fallback, outermost request only.

import (
	"fmt"

	"ferratica/ast"
)

const lsMaxSplit = 3

// lsAnswer splits every symbol with two or more letters and integrates the one-letter image.
func lsAnswer(work ast.Expr, variable string, safe []string) (ast.Expr, bool) {
	eng := &lpEngine{variable: variable, params: safe, memo: map[string]ast.Expr{}, failed: map[string]bool{}}
	eng.s = &sfbpEngine{variable: variable, params: safe, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	if !eng.findSymbols(work) || len(eng.syms) == 0 {
		return nil, false
	}
	image := cloneExprAST(work)
	defs := map[string]ast.Expr{}
	names := append([]string{}, safe...)
	for _, s := range eng.syms {
		if len(s.letters) < 2 {
			continue
		}
		if len(defs) >= lsMaxSplit {
			return nil, false
		}
		var sum ast.Expr
		for _, l := range s.letters {
			sum = sfbpAdd2(sum, ast.NewMul(cloneExprAST(l.n), ast.NewLog(cloneExprAST(l.lin))))
		}
		kappa := freshVariableName(fmt.Sprintf("kls%d", len(defs)), image)
		image = sfbpReplaceSubexpr(image, sfbpKey(s.call), ast.NewAdd(ast.NewVar(kappa), cloneExprAST(sum)))
		defs[kappa] = ast.NewSub(cloneExprAST(s.call), sum)
		names = append(names, kappa)
	}
	if len(defs) == 0 {
		return nil, false
	}
	total, ok := lpCore(image, variable, names)
	if !ok {
		lpDebug("letter split: lpCore declined the one-letter image")
		return nil, false
	}
	for kappa, def := range defs {
		total = substituteSymbolAST(total, kappa, def)
	}
	return total, true
}

func lsRun(parsed ast.Expr, variable string, params []string) (string, bool) {
	return lpAnswerVia(parsed, variable, params, lsAnswer)
}

// logLetterSplitFallbackOutcome is the post-failure route of integrateExprPipeline for this class.
func logLetterSplitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	reason := "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): every logarithm with several simple-pole letters was split, " +
		"u = kappa + sum n_i*log(lin_i), with kappa = u - sum n_i*log(lin_i) a constant of the differential field (D kappa = 0 exactly); the one-letter image was " +
		"reduced to logarithms and polylogarithms (NIST Handbook 25.12.1-25.12.2) and kappa was replaced by its definition. " +
		"The answer was checked against the original integrand by complex AD and on the real axis."
	return lpRouteOutcome(expr, variable, failed, opts, user, "log-letter-split", lsRun, "log-letter-split", "Logarithm Letter Split Reduction", reason)
}
