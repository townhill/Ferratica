package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
)

// groupedAdditiveSplitAnswer integrates the summands of the integrand in groups. The plain additive split takes
// D(x*tan(u)) + cos(v)*Dv apart into x*(1+tan(u)^2)*Du, tan(u) and cos(v)*Dv, and neither of the first two has an
// elementary antiderivative, while the whole can be out of reach when v differs from u by a constant:
// cosh(x)^2 = sinh(x)^2 + 1 puts tan(1/2) into the coefficients (Ferratica-ouwe9).
//
// The grouping only chooses the pieces. The integral is linear whatever they are, and the sum of their
// antiderivatives is checked against the original integrand like every answer of this chain.
func groupedAdditiveSplitAnswer(expr, variable string, params []string, share func(*IntegrateOptions)) (postFailureAnswer, bool) {
	parsed := mustParseOrNil(expr)
	// The guard of additiveSplitAnswer: a summand with an inverse function has routes of its own.
	if parsed == nil || !byPartsCofactorIsSimpler(strings.TrimSpace(formatExpr(parsed)), variable) {
		return postFailureAnswer{}, false
	}
	terms := collectAddTerms(parsed)
	groups := groupTermsBySharedNestedCall(terms, variable)
	// One group is the integrand itself, and as many groups as summands is the plain split.
	if len(groups) < 2 || len(groups) == len(terms) {
		return postFailureAnswer{}, false
	}
	answer, pieces, ok := postFailureIntegrateTerms(groups, variable, params, share)
	if !ok {
		return postFailureAnswer{}, false
	}
	return postFailureAnswer{formula: answer, line: fmt.Sprintf("%d summands in %d groups", len(terms), len(groups)), pieces: pieces}, true
}

// groupTermsBySharedNestedCall adds up the terms that share the argument of a function of another function
// (cosh(x)^2 in tan(cosh(x)^2)), directly or through a third term. The terms without such a call form one group.
// Groups keep the order of their first terms.
func groupTermsBySharedNestedCall(terms []ast.Expr, variable string) []ast.Expr {
	type group struct {
		sum       ast.Expr
		arguments map[string]bool
	}
	var groups []group
	for _, term := range terms {
		merged := group{sum: term, arguments: nestedCallArguments(term, variable)}
		kept := make([]group, 0, len(groups)+1)
		at := -1
		for _, g := range groups {
			if !sharesKey(g.arguments, merged.arguments) {
				kept = append(kept, g)
				continue
			}
			joined := group{sum: ast.NewAdd(g.sum, term), arguments: unionKeys(g.arguments, merged.arguments)}
			if at < 0 {
				at = len(kept)
				kept = append(kept, joined)
				continue
			}
			// The term links two groups: the later one joins the earlier.
			kept[at] = group{sum: ast.NewAdd(kept[at].sum, g.sum), arguments: unionKeys(kept[at].arguments, g.arguments)}
		}
		if at < 0 {
			kept = append(kept, merged)
		}
		groups = kept
	}
	sums := make([]ast.Expr, 0, len(groups))
	for _, g := range groups {
		sums = append(sums, g.sum)
	}
	return sums
}

// nestedCallArguments is the set of argument texts of the calls of e whose argument holds another call of the
// variable, or the set of the empty text when e has no such call.
func nestedCallArguments(e ast.Expr, variable string) map[string]bool {
	arguments := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			for _, a := range n.Args {
				if containsVariable(a, variable) && exprHasAnyCall(a) {
					arguments[strings.TrimSpace(formatExpr(a))] = true
				}
				walk(a)
			}
		}
	}
	walk(e)
	if len(arguments) == 0 {
		arguments[""] = true
	}
	return arguments
}

func exprHasAnyCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return exprHasAnyCall(n.Expr)
	case *ast.BinaryExpr:
		return exprHasAnyCall(n.Left) || exprHasAnyCall(n.Right)
	case *ast.CallExpr:
		return true
	}
	return false
}

func sharesKey(a, b map[string]bool) bool {
	for k := range a {
		if b[k] {
			return true
		}
	}
	return false
}

func unionKeys(a, b map[string]bool) map[string]bool {
	out := make(map[string]bool, len(a)+len(b))
	for k := range a {
		out[k] = true
	}
	for k := range b {
		out[k] = true
	}
	return out
}

// checkedSplitBeforeCarrierAnswer is asked when the hyperbolic carrier substitution is about to ship an answer that no
// check certifies, to an integrand with a function of a hyperbolic call. It runs the post-failure rewrites on the
// failed outcome and returns their answer when that one is certified: cos(tanh(x))*(1-tanh(x)^2) + cosh(x/2)/2 splits
// into sin(tanh(x)) + sinh(x/2), and the substitution writes it in tan(tanh(x/2)/(1+tanh(x/2)^2)) and
// sqrt(1-tanh(x/2)^2), unchecked (Ferratica-ouwe9). An integrand the substitution declines costs nothing here:
// the rewrites run in their usual place.
func checkedSplitBeforeCarrierAnswer(expr, variable string, failed *IntegrationOutcome, carrier *VerificationResult, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if carrier.Certifies() || !exprHasFunctionOfHyperbolicCall(mustParseOrNil(expr), variable) {
		return nil, false
	}
	split, ok := postFailureRewriteFallbackOutcome(expr, variable, failed, opts, nil)
	return split, ok && split.Certificate != nil && split.Certificate.Verified
}
