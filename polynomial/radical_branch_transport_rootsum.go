package polynomial

// Branch transport of the square roots of a RENDERED root-sum answer (Ferratica-mx1l).
//
// THE DEFECT. The pipeline merges sqrt(A)*sqrt(B) into sqrt(A*B), splits sqrt(p/q) and extracts
// squares before integrating (radical_branch_transport.go, Corless-Jeffrey Thm 5), and
// transportAnswerRadicalsToIntegrandDetailed writes the answer back in the integrand's own
// radicals. That path parses the answer, and the rendered root-sum form
//
//	Sigma_{z: P(z) = 0} c(z)*log(v(x, z))
//
// is not parseable, so it declined every such answer. IntegrateExpr("1/(x*sqrt(-1+x)*sqrt(1+x))")
// therefore returned
//
//	Sigma_{z: z^2 + 1 = 0} ((1/2)*z)*log(sqrt(x^2 - 1) + z)
//
// which differentiates to MINUS the integrand for Re x < -1 (the unwinding number of
// Corless-Jeffrey 1996 is nonzero there). The same happened for RUBI 1.1.1.3 #838, #843, #847 and
// the whole sqrt(a + b/x^n) family.
//
// THE MATH. A root sum Sigma_{P(z)=0} c(z)*log(v(x, z, s)) with P free of x is a FINITE sum over
// the roots of P, which are constants (Dz = 0). Its derivative
//
//	sum_z ( c'(z) log v + c(z) D(v)/v )
//
// is symmetric in the roots, hence lies in F(s) (F = Q(params)(x), s a square root of an element
// of F); and the answer is correct exactly when that element is the integrand. Now let t be any
// expression with t^2 = M identically, where s^2 = M. By Bronstein, Symbolic Integration I,
// Thm 3.2.3 (p.82) and Thm 3.2.4(i) (p.85), D extends uniquely to an algebraic extension and
// commutes with the embedding s -> t. The embedding acts on each term of the finite sum with z
// held fixed (Dz = 0, so z is a constant of the extension), so replacing every occurrence of s by
// t in the coefficient and the logarithm argument of EVERY block, and in the template around the
// blocks, turns an antiderivative of g(x, s) into an antiderivative of g(x, t). When t is built
// from the integrand's own radicals sqrt(P_1), ..., sqrt(P_k) (t^2 = M exactly, by the Kummer
// theory of Lang, Algebra, Ch. VI §8, decided in radical_square_class.go; the radicals must be
// Kummer-independent, the same hypothesis as the plain transport), Corless-Jeffrey Thm 5 says t is
// the integrand's own branch. The embedding s -> -t is the other one, and it turns the same
// antiderivative into an antiderivative of g(x, -t). Writing g = a(x) + h(x)*s, that differs from
// the integrand g(x, t) by 2*h(x)*t, which vanishes identically only when the integrand does not
// involve s at all (then there is nothing to transport). So the wrong sign disagrees with the
// integrand at every evaluable sample off the zeros of h(x)*t (D = -integrand exactly when a = 0),
// and a sample test of the rendered root sum decides the sign decisively.
//
// WHAT IS NEVER DONE.
//   - A radicand that mentions a bound root variable is not an element of F, and the embedding
//     is not defined on it: decline.
//   - The defining polynomial P is never rewritten. It must not mention the variable (its roots
//     must be constants), and a radical in it that is neither numeric nor one of the integrand's
//     own is declined, so "P exactly as printed" is the same polynomial for every candidate.
//   - A transported root sum is NEVER exact: there is no field certificate for a rendered root
//     sum, so acceptance is the principal-branch complex AD of the rendered answer alone
//     (rootSumTransportVerifies, built on the 256-bit evaluator of bv3j), which is numerical
//     evidence and is never recorded as a proof. transportAnswerRadicalsToIntegrandDetailed
//     returns exact=false and recordTransportedAnswer never upgrades a status for it.
//   - Every candidate must survive a text round trip (renderTransportedRootSum): the string that
//     is returned is re-extracted and must denote exactly the blocks and the template that were
//     verified. Declining is the answer to any difference, never a repair.
//
// Declines (the answer is left untouched): no extractable Sigma_{z: P = 0} c*log(v) form (the
// compact "Sigma_{z:P=0}" spellings, "RootSum(", a two-line "Canonical/Explicit" display), a
// template that does not parse, a radicand mentioning a bound root, P mentioning the variable or
// carrying a foreign radical, a root variable colliding with the variable, a parameter or an
// integrand symbol, non-square-root algebraic powers,
// nested or non-rational radicands, Kummer-dependent integrand radicals (Ferratica-8p61),
// more than 6 rewrites, no sign that verifies, and a failed round trip.

import (
	"fmt"
	"math"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Tolerances of the transport's sign test, those of radicalTransportVerifies: every evaluated
// sample must agree to rsTransportMatchTol, and at least two thirds of the samples must have been
// evaluated.
const rsTransportMatchTol = 1e-7

// Reasons transportRootSumAnswerRadicalsWhy gives for declining. They are for tests and
// diagnostics; the production entry point only reports whether it declined.
const (
	rsWhyNotRootSum     = "not an extractable root-sum answer"
	rsWhyTemplate       = "template is not a plain format string"
	rsWhyBoundVariable  = "bound root variable collides with the variable or an integrand symbol, or P mentions the variable"
	rsWhyParamCase      = "a parameter that collides with a bound root variable"
	rsWhyBoundRadicand  = "a radicand mentions a bound root variable"
	rsWhyForeignRadical = "the defining polynomial contains a radical the integrand does not"
	rsWhyPlan           = "no admissible rewrite plan (non-square-root power, nested or non-rational radicand, Kummer-dependent integrand radicals, nothing to rewrite, or more than 6 rewrites)"
	rsWhyRender         = "no candidate survives the text round trip"
	rsWhyNoSign         = "no sign verifies"
)

// transportRootSumAnswerRadicals rewrites the square roots of the rendered root-sum answer that
// are not radicals of integrand into expressions in the integrand's own radicals (see the file
// header). It returns ok=false, leaving the answer alone, whenever any step cannot be justified.
func transportRootSumAnswerRadicals(answer, integrand, variable string) (out string, ok bool) {
	out, why := transportRootSumAnswerRadicalsWhy(answer, integrand, variable)
	return out, why == ""
}

// transportRootSumAnswerRadicalsWhy is transportRootSumAnswerRadicals with the reason for a
// decline: why is empty exactly when out is the transported answer.
func transportRootSumAnswerRadicalsWhy(answer, integrand, variable string) (out, why string) {
	defer func() {
		// A panic in a parser or an evaluator is a decline: the transport is a repair, and "could
		// not repair" must never become a crash of IntegrateExpr.
		if r := recover(); r != nil {
			out, why = "", fmt.Sprintf("panic: %v", r)
		}
	}()
	answer = strings.TrimSpace(answer)
	if variable == "" || !answerHasRootSum(answer) || strings.ContainsAny(answer, "\r\n") {
		return "", rsWhyNotRootSum
	}
	tmpl, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) == 0 {
		return "", rsWhyNotRootSum
	}
	// The template is later used as a Sprintf format: any '%' that is not one of the placeholders
	// would be reinterpreted.
	if strings.Count(tmpl, "%") != len(blocks) || strings.Count(tmpl, "%s") != len(blocks) {
		return "", rsWhyTemplate
	}
	tAST, _, err := rsBuildEnvExpr(answer)
	if err != nil || tAST == nil {
		return "", rsWhyNotRootSum
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		return "", "integrand does not parse"
	}

	// Bound variables. INVARIANT 1: the roots are constants, so P must not mention the variable.
	zVars := map[string]bool{}
	for _, b := range blocks {
		if b.zVar == "" || strings.EqualFold(b.zVar, variable) || b.rootPoly == nil || b.coeff == nil || b.arg == nil {
			return "", rsWhyBoundVariable
		}
		if exprMentionsSymbol(iAST, b.zVar) || exprMentionsSymbol(tAST, b.zVar) || exprMentionsSymbol(b.rootPoly, variable) {
			return "", rsWhyBoundVariable
		}
		zVars[b.zVar] = true
	}

	// Parameters: every free symbol of the problem except the variable, the constants and the
	// bound roots. Two parameters that differ only by case (RUBI's A, B, a, b) are two parameters:
	// the Kummer analysis builds its fields over Q(params) with case-sensitive polynomial
	// variables, radicalTransportBindings gives each name its own value, rsEnv and rsBigEnv look a
	// symbol up by its exact name first, and rsCheckSymbols refuses any symbol that is not bound
	// exactly -- so nothing conflates them (this gate used to decline them, needlessly leaving the
	// branch-wrong merged Sigma in place for every integrand in RUBI's capital-letter convention).
	// Only a parameter that collides with a BOUND ROOT variable is refused.
	every := []ast.Expr{iAST, tAST}
	rootPolys := make([]ast.Expr, 0, len(blocks))
	parts := []ast.Expr{tAST}
	for _, b := range blocks {
		every = append(every, b.coeff, b.arg, b.rootPoly)
		rootPolys = append(rootPolys, b.rootPoly)
		parts = append(parts, b.coeff, b.arg)
	}
	var params []string
	for _, p := range radicalTransportParams(variable, every...) {
		if zVars[p] {
			continue
		}
		for z := range zVars {
			if strings.EqualFold(p, z) {
				return "", rsWhyParamCase
			}
		}
		params = append(params, p)
	}

	// A radicand in a bound root is not an element of Q(params)(x); the embedding is not defined
	// on it. This also covers P itself: a radical in the root of P is never transported.
	for _, e := range append(append([]ast.Expr{}, parts...), rootPolys...) {
		if rootSumRadicandMentions(e, zVars) {
			return "", rsWhyBoundRadicand
		}
	}
	origs := collectSqrtRadicalAtoms(iAST, variable, params, true)
	for _, p := range rootPolys {
		for _, a := range collectSqrtRadicalAtoms(p, variable, params, false) {
			if !sqrtAtomIsIntegrandRadical(a, origs) {
				return "", rsWhyForeignRadical
			}
		}
	}

	rw, okPlan := planSqrtTransport(iAST, parts, rootPolys, variable, params)
	if !okPlan {
		return "", rsWhyPlan
	}

	rendered := 0
	lastWhy := ""
	total := 1 << uint(len(rw))
	for code := 0; code < total; code++ {
		// A part in which no radical is rewritten keeps its original AST (and, in the renderer, its
		// original text byte for byte): the display cleanup of cancelSameRadicandFactors is applied
		// only where a radical was actually replaced.
		apply := func(e ast.Expr) ast.Expr {
			cancelled, pre := applySqrtTransport(e, rw, code, variable, params)
			if formatExpr(pre) == formatExpr(e) {
				return e
			}
			return cancelled
		}
		tNew := apply(tAST)
		coeffs := make([]ast.Expr, len(blocks))
		args := make([]ast.Expr, len(blocks))
		for i, b := range blocks {
			coeffs[i] = apply(b.coeff)
			args[i] = apply(b.arg)
		}
		cand, okRender := renderTransportedRootSum(tmpl, tAST, tNew, blocks, coeffs, args)
		if !okRender {
			continue
		}
		rendered++
		if cand == answer {
			continue
		}
		okV, whyV := rootSumTransportCheck(cand, integrand, variable, params)
		if okV {
			return cand, ""
		}
		lastWhy = whyV
	}
	if rendered == 0 {
		return "", rsWhyRender
	}
	return "", rsWhyNoSign + ": " + lastWhy
}

// rootSumRadicandMentions reports whether a square root sqrt(R) or R^(k/2) inside e has a radicand
// R that mentions one of the named (bound) symbols.
func rootSumRadicandMentions(e ast.Expr, names map[string]bool) bool {
	bad := false
	check := func(radicand ast.Expr) {
		for n := range names {
			if exprMentionsSymbol(radicand, n) {
				bad = true
			}
		}
	}
	var walk func(n ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || bad {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if radicand, ok := sqrtCallRadicand(t); ok {
				check(radicand)
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if radicand, _, ok := halfPowerRadicandOf(t); ok {
				check(radicand)
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return bad
}

// rsPlaceholderBare maps each root-sum placeholder rsblk(i) of the template tree e to whether it
// may be printed without parentheses: as the whole template or as an operand of + or -. Anywhere
// else (a product, a quotient, a power, a function argument, under a unary minus) the block is
// wrapped, as the pipeline's own formatter does ("(1/2)*(Sigma_{...} ...)"), because the block
// text "Sigma_{...} c*log(v)" is not a delimited term.
func rsPlaceholderBare(e ast.Expr) map[int]bool {
	res := map[int]bool{}
	var walk func(n ast.Expr, bare bool)
	walk = func(n ast.Expr, bare bool) {
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, rsRootSumPlaceholder) && len(t.Args) == 1 {
				if lit, ok := t.Args[0].(*ast.NumberLiteral); ok {
					f, _ := lit.Value.Float64()
					res[int(f)] = bare
					return
				}
			}
			for _, a := range t.Args {
				walk(a, false)
			}
		case *ast.BinaryExpr:
			child := t.Op == ast.BinaryAdd || t.Op == ast.BinarySub
			walk(t.Left, child)
			walk(t.Right, child)
		case *ast.UnaryExpr:
			walk(t.Expr, false)
		}
	}
	walk(e, true)
	return res
}

// renderTransportedRootSum prints the transported answer: the template tNew with each placeholder
// replaced by its block, the block i being
//
//	"Sigma_{" + zVar + ": " + condSrc + "} " + C + "*log(" + A + ")"
//
// where C is the original coefficient text when coeffs[i] prints as the original coefficient and
// otherwise "(" + formatExpr(coeffs[i]) + ")" (the parentheses are mandatory: the extractor splits
// a block at the first depth-0 "*log("), and A is the original argument text when unchanged and
// formatExpr(args[i]) otherwise. A block with neither part changed is emitted verbatim. When
// tNew prints as the original template, tmplSrc is used verbatim; otherwise every placeholder must
// occur exactly once in tNew's text, in index order.
//
// ROUND TRIP. The result is returned only if re-extracting it yields the same number of blocks,
// the same root variables, the same defining polynomials, the same template text, the coefficient
// and argument ASTs that were passed in, and a template tree that prints as tNew. The caller
// verifies the returned string, so this is what makes "the verified candidate" and "the returned
// text" the same thing.
func renderTransportedRootSum(tmplSrc string, tAST, tNew ast.Expr, blocks []numericRootSumBlock, coeffs, args []ast.Expr) (string, bool) {
	n := len(blocks)
	if n == 0 || len(coeffs) != n || len(args) != n || tAST == nil || tNew == nil {
		return "", false
	}
	texts := make([]interface{}, n)
	for i, b := range blocks {
		coeffSame := formatExpr(coeffs[i]) == formatExpr(b.coeff)
		argSame := formatExpr(args[i]) == formatExpr(b.arg)
		if coeffSame && argSame && b.src != "" {
			texts[i] = b.src
			continue
		}
		c, a := b.coeffSrc, b.argSrc
		if !coeffSame {
			c = "(" + formatExpr(coeffs[i]) + ")"
		}
		if !argSame {
			a = formatExpr(args[i])
		}
		if b.zVar == "" || b.condSrc == "" || c == "" || a == "" {
			return "", false
		}
		texts[i] = rootSumMarker + b.zVar + ": " + b.condSrc + "} " + c + "*log(" + a + ")"
	}

	format := tmplSrc
	if formatExpr(tNew) != formatExpr(tAST) {
		printed := formatExpr(tNew)
		bare := rsPlaceholderBare(tNew)
		var sb strings.Builder
		rest := printed
		for i := 0; i < n; i++ {
			tok := fmt.Sprintf("%s(%d)", rsRootSumPlaceholder, i)
			at := strings.Index(rest, rsRootSumPlaceholder+"(")
			if at < 0 || !strings.HasPrefix(rest[at:], tok) {
				return "", false // missing, duplicated or out of index order
			}
			sb.WriteString(rest[:at])
			if bare[i] {
				sb.WriteString("%s")
			} else {
				sb.WriteString("(%s)")
			}
			rest = rest[at+len(tok):]
		}
		if strings.Contains(rest, rsRootSumPlaceholder) {
			return "", false
		}
		sb.WriteString(rest)
		format = sb.String()
	}
	if strings.Count(format, "%") != n || strings.Count(format, "%s") != n {
		return "", false
	}
	out := strings.TrimSpace(fmt.Sprintf(format, texts...))

	// Round trip.
	tmpl2, blocks2, err := extractNumericRootSums(out)
	if err != nil || len(blocks2) != n || tmpl2 != strings.TrimSpace(format) {
		return "", false
	}
	for i, b := range blocks {
		b2 := blocks2[i]
		if b2.zVar != b.zVar || formatExpr(b2.rootPoly) != formatExpr(b.rootPoly) ||
			formatExpr(b2.coeff) != formatExpr(coeffs[i]) || formatExpr(b2.arg) != formatExpr(args[i]) {
			return "", false
		}
	}
	t2, _, err := rsBuildEnvExpr(out)
	if err != nil || t2 == nil || formatExpr(t2) != formatExpr(tNew) {
		return "", false
	}
	return out, true
}

// rootSumTransportCheck is rootSumTransportVerifies with the reason a candidate was refused. For
// every binding:
//
//   - the roots of every block must be recoverable (a binding that cannot be evaluated is a
//     refusal, as an evaluation error is in radicalTransportVerifies);
//   - a sample is USABLE unless an evaluation fails, |integrand| is outside [1e-8, 1e8], a float64
//     agreement is noise-dominated (the cancellation guard), or the sample is within rsCutTol of
//     a principal cut (all decided by rsClassifySample; a parameter-only constant that is exactly
//     real, sqrt(a) at a < 0, is on the closed top of its cut in both evaluators and is NOT a
//     reason to discard the sample -- it used to be, which refused the correct sign for every
//     integrand carrying sqrt(a));
//   - a usable sample AGREES when D(candidate) matches the integrand to rsTransportMatchTol, the
//     decision being taken at 256 bits whenever float64 is not already inside the tolerance;
//   - any confirmed disagreement (Mismatch), and any disagreement that 256 bits cannot settle
//     (Ambiguous), refuses the candidate at once;
//   - at least two thirds of ALL samples must agree.
//
// The wrong sign of a transported radical gives D = integrand - 2*h(x)*t (see the file header;
// -integrand, relative error 2, when the integrand is purely h(x)*t), which disagrees with the
// integrand at every evaluable sample off the zeros of h(x)*t, so it fails at the first of those.
func rootSumTransportCheck(candidate, integrand, variable string, params []string) (ok bool, why string) {
	defer func() {
		if r := recover(); r != nil {
			ok, why = false, fmt.Sprintf("panic: %v", r)
		}
	}()
	aExpr, blocks, err := rsBuildEnvExpr(candidate)
	if err != nil {
		return false, "candidate: " + err.Error()
	}
	iExpr, errs := parser.Parse(integrand)
	if len(errs) > 0 || iExpr == nil {
		return false, "integrand did not parse"
	}
	bindings := radicalTransportBindings(params)
	if err := rsCheckSymbols(iExpr, aExpr, blocks, variable, bindings); err != nil {
		return false, err.Error()
	}
	samples := radicalTransportSamples
	for bi, binding := range bindings {
		roots, okRoots := rsRecoverBindingRoots(blocks, binding, variable)
		if !okRoots {
			return false, fmt.Sprintf("binding %d: block roots not recoverable", bi)
		}
		agree := 0
		for _, x := range samples {
			state, rel := rsClassifySample(aExpr, iExpr, blocks, roots, binding, variable, x)
			switch state {
			case rsSampleMatch:
				if rel > rsTransportMatchTol {
					// float64 agreed only to rsMatchTol: take the decision at 256 bits.
					rb, okBig := rsBigRel(aExpr, iExpr, blocks, roots, binding, variable, x)
					if !okBig || math.IsNaN(rb) || rb > rsTransportMatchTol {
						return false, fmt.Sprintf("binding %d, x=%v: agreement %.3g is looser than %.0e", bi, x, rel, rsTransportMatchTol)
					}
				}
				agree++
			case rsSampleMismatch:
				return false, fmt.Sprintf("binding %d, x=%v: D(candidate) != integrand (relative error %.3g)", bi, x, rel)
			case rsSampleAmbiguous:
				return false, fmt.Sprintf("binding %d, x=%v: disagreement not settled at 256 bits (%.3g)", bi, x, rel)
			}
		}
		if agree*3 < len(samples)*2 {
			return false, fmt.Sprintf("binding %d: only %d of %d samples usable", bi, agree, len(samples))
		}
	}
	return true, ""
}
