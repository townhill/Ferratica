package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// SequenceLimitString computes the limit of a scalar sequence as n -> infinity.
// The result is a finite limit, "Infinity" or "-Infinity", or "Does not exist"
// when a proof shows the sequence has no limit (see sequenceLimitVerdict). A
// sequence the engine cannot decide is reported as an error.
func SequenceLimitString(seqExpr, nVarExpr string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	v, err := sequenceLimitVerdict(seqExpr, nVar)
	if err != nil {
		return "", err
	}
	if v.kind == sequenceUndecided {
		return "", v.undecidedError()
	}
	return v.limit, nil
}

// IsNullSequenceString reports whether a supported sequence converges to 0.
func IsNullSequenceString(seqExpr, nVarExpr string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	v, err := sequenceLimitVerdict(seqExpr, nVar)
	if err != nil {
		return "", err
	}
	switch v.kind {
	case sequenceConverges, sequenceDivergesToInfinity:
		isNull := false
		if v.kind == sequenceConverges {
			// The limit is 0 when the difference is certified zero, not when it prints as "0".
			isNull, err = sequenceLimitEquals(v.limit, "0")
			if err != nil {
				return "", err
			}
		}
		return formatStandaloneObject([]string{
			"limit = " + v.limit,
			"null_sequence = " + boolString(isNull),
		}), nil
	case sequenceNoLimit:
		// A sequence without a limit is not null.
		return formatStandaloneObject([]string{
			"null_sequence = false",
			"reason = " + v.reason,
		}), nil
	}
	return "", v.undecidedError()
}

// SequenceConvergenceDataString reports convergence data for a scalar sequence.
func SequenceConvergenceDataString(seqExpr, nVarExpr string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	parsed, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, nVar)
	if !containsVariable(parsed, nVar) {
		value := simplifyStandaloneFormattedExpr(parsed, nVar)
		return formatStandaloneObject([]string{
			"converges = true",
			"limit = " + value,
			"reason = constant sequences converge to their constant value",
		}), nil
	}
	v, err := sequenceLimitVerdict(seqExpr, nVar)
	if err != nil {
		return "", err
	}
	switch v.kind {
	case sequenceConverges:
		return formatStandaloneObject([]string{
			"limit = " + v.limit,
			"converges = true",
			"reason = " + v.reason,
		}), nil
	case sequenceDivergesToInfinity, sequenceNoLimit:
		return formatStandaloneObject([]string{
			"limit = " + v.limit,
			"converges = false",
			"reason = " + v.reason,
		}), nil
	}
	return "", v.undecidedError()
}

// MetricSequenceConvergesString checks convergence in supported named metrics.
func MetricSequenceConvergesString(seqExpr, metricExpr, limitExpr, nVarExpr string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	metric := strings.ToLower(strings.TrimSpace(metricExpr))
	switch metric {
	case "discrete", "d0":
		data, err := eventuallyConstantData(seqExpr, nVar, limitExpr)
		if err != nil {
			return "", err
		}
		// In the discrete metric a_n -> L exactly when a_n = L for all large n. Being eventually
		// constant is not enough (the constant sequence 5 does not converge to 7), and a sequence
		// that is not eventually L does not converge to L, whether or not it is eventually
		// constant. Neither answer is guessed: an undecided case is an error.
		var converges bool
		switch {
		case data.constant == triNo || data.equals == triNo:
			converges = false
		case data.constant == triYes && data.equals == triYes:
			converges = true
		default:
			return "", data.undecidedError("metric_sequence_converges")
		}
		return formatStandaloneObject([]string{
			"metric = discrete",
			"converges = " + boolString(converges),
			"reason = in the discrete metric, convergence is equivalent to eventual equality with the limit",
			"details = " + data.format(),
		}), nil
	case "e1", "e2", "einf", "e_infinity", "linf", "l1", "l2", "euclidean", "euclidean2", "taxicab", "max":
		if strings.HasPrefix(strings.TrimSpace(seqExpr), "[") || strings.HasPrefix(strings.TrimSpace(limitExpr), "[") {
			return metricVectorSequenceConvergesString(seqExpr, metric, limitExpr, nVar)
		}
		v, err := sequenceLimitVerdict(seqExpr, nVar)
		if err != nil {
			return "", err
		}
		target, ok := canonicalConstantText(limitExpr, nVar)
		if !ok {
			return "", fmt.Errorf("metric_sequence_converges requires a constant target limit")
		}
		if v.kind == sequenceUndecided {
			return "", v.undecidedError()
		}
		// A sequence that diverges or has no limit converges to nothing. A convergent one
		// converges to the target exactly when its limit and the target are the same number,
		// decided by an exact difference test (compareConstantExprs) and not by comparing
		// printed forms. A comparison that cannot be decided is an error, never "false".
		converges := false
		if v.kind == sequenceConverges {
			converges, err = sequenceLimitEquals(v.limit, limitExpr)
			if err != nil {
				return "", err
			}
		}
		return formatStandaloneObject([]string{
			"metric = " + metric,
			"limit = " + v.limit,
			"target = " + target,
			"converges = " + boolString(converges),
			"reason = Euclidean-type metric convergence reduces to ordinary limit convergence in the supported scalar setting",
		}), nil
	default:
		return "", fmt.Errorf("unsupported metric %q", metricExpr)
	}
}

// EventuallyConstantString checks whether a supported sequence is eventually equal to a constant target.
//
// "eventually_constant = false" is certified, never a default: it is reported only when it is proved
// (a nonconstant rational or logarithmico-exponential function of n; a sequence that does not
// converge). A formula that depends on n may still be constant from some index on (floor(1/n) is 0
// for n >= 2), and then the command reports an error, not "false" (Ferratica-gfzjs). See
// sequence_eventual.go for the decision.
func EventuallyConstantString(seqExpr, nVarExpr string, optTarget ...string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	data, err := eventuallyConstantData(seqExpr, nVar, optTarget...)
	if err != nil {
		return "", err
	}
	// Whether the sequence is eventually constant may stay open while its equality with the target
	// is decided (a limit different from the target): the object then has no eventually_constant
	// field. Anything else undecided is an error.
	if data.hasTarget && data.equals != triUnknown {
		return data.format(), nil
	}
	if data.constant == triUnknown || data.hasTarget {
		return "", data.undecidedError("eventually_constant")
	}
	return data.format(), nil
}

type eventuallyConstantResult struct {
	sequence string
	// constant: the sequence is constant from some index on (triUnknown: undecided).
	constant  triState
	hasTarget bool
	target    string
	// equals: the sequence equals the target from some index on (triUnknown: undecided). False for
	// a sequence that is certified not eventually constant.
	equals    triState
	reason    string
	equalsWhy string
}

func (r eventuallyConstantResult) format() string {
	fields := []string{"sequence = " + r.sequence}
	if r.constant != triUnknown {
		fields = append(fields, "eventually_constant = "+boolString(r.constant == triYes))
	}
	if r.hasTarget {
		fields = append(fields, "target = "+r.target)
		if r.equals != triUnknown {
			fields = append(fields, "equals_target = "+boolString(r.equals == triYes))
		}
	}
	reason := r.reason
	if r.constant == triUnknown && r.equals != triUnknown && r.equalsWhy != "" {
		// Only the equality with the target is decided (a limit different from the target).
		reason = r.equalsWhy
	}
	if reason != "" {
		fields = append(fields, "reason = "+reason)
	}
	return formatStandaloneObject(fields)
}

// undecidedError describes what is not decided: whether the sequence is eventually constant, or
// whether its constant value equals the target.
func (r eventuallyConstantResult) undecidedError(command string) error {
	if r.constant == triUnknown {
		return fmt.Errorf("%s: %s", command, r.reason)
	}
	return fmt.Errorf("%s: cannot decide whether the constant value of the sequence equals the target %s: %s", command, r.target, r.equalsWhy)
}

func eventuallyConstantData(seqExpr, nVar string, optTarget ...string) (eventuallyConstantResult, error) {
	if len(optTarget) > 1 {
		return eventuallyConstantResult{}, fmt.Errorf("usage: eventually_constant(a_n, n[, L])")
	}
	parsed, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return eventuallyConstantResult{}, err
	}
	res := eventuallyConstantResult{sequence: sequenceDisplayText(sequenceResolveSigns(parsed, nVar), nVar)}
	var target ast.Expr
	if len(optTarget) == 1 {
		display, ok := canonicalConstantText(optTarget[0], nVar)
		if !ok {
			return eventuallyConstantResult{}, fmt.Errorf("eventually_constant target must be constant")
		}
		res.hasTarget, res.target = true, display
		// The target is compared as written: the normalizer merges radicals without regard to
		// branches, so only a target that is constant after normalization alone (n/n) uses it.
		target, err = parseStandaloneExpr(strings.TrimSpace(optTarget[0]))
		if err != nil {
			return eventuallyConstantResult{}, err
		}
		if containsVariable(target, nVar) {
			if target, err = parseStandaloneConstantAST(optTarget[0], nVar, "sequence target"); err != nil {
				return eventuallyConstantResult{}, err
			}
		}
	}
	out, err := decideEventual(seqExpr, nVar, target)
	if err != nil {
		return eventuallyConstantResult{}, err
	}
	res.constant, res.equals, res.reason, res.equalsWhy = out.constant, out.equals, out.reason, out.equalsWhy
	return res, nil
}

// sequenceDisplayText is the simplified form of the sequence formula shown to the user. For a
// formula without n the simplifier's output is shown only when it is the same number: the
// simplifier merges radicals regardless of branch (sqrt(-1)*sqrt(-1) prints as 1, but is -1).
func sequenceDisplayText(parsed ast.Expr, nVar string) string {
	simplified := simplifyStandaloneFormattedExpr(normalizeStandaloneExpr(cloneExprAST(parsed), nVar), nVar)
	if containsVariable(parsed, nVar) {
		return simplified
	}
	if again, err := parseStandaloneExpr(simplified); err == nil && compareConstantExprs(parsed, again).relation == constantsEqual {
		return simplified
	}
	return formatExpr(parsed)
}

// sequenceIsNonconstantRational reports whether expr is certified to be a nonconstant rational
// function of v with constant coefficients: a rational function of v that is not a constant takes
// every value at most deg times, so it is not constant on any tail of the integers. A parameter
// could specialize the function to a constant (a*n/(n+1) at a = 0), so a formula with free symbols
// other than v is not certified.
func sequenceIsNonconstantRational(expr ast.Expr, v string) bool {
	for name := range collectSymbolNameSet(expr) {
		if name != v {
			return false
		}
	}
	fb := NewFieldBuilder(v)
	rf, err := fb.BuildNormalized(expr)
	if err != nil || rf == nil || fb.Field == nil || len(fb.Field.Extensions) != 0 {
		return false
	}
	return containsVarInRationalFunc(rf.Simplify(), v)
}

// ProductSequenceConvergenceDataString reports componentwise convergence for vector-valued sequences.
func ProductSequenceConvergenceDataString(seqExpr, nVarExpr string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(nVarExpr), "n")
	parts, err := parseBracketCSVList(seqExpr)
	if err != nil {
		return "", fmt.Errorf("product_sequence_convergence_data expects [a_n, b_n, ...]: %w", err)
	}
	if len(parts) == 0 {
		return "", fmt.Errorf("product_sequence_convergence_data requires at least one component")
	}
	limits := make([]string, 0, len(parts))
	for _, part := range parts {
		v, err := sequenceLimitVerdict(part, nVar)
		if err != nil {
			return "", err
		}
		if v.kind == sequenceUndecided {
			return "", v.undecidedError()
		}
		if v.kind != sequenceConverges {
			return formatStandaloneObject([]string{
				"converges = false",
				"reason = at least one component does not converge",
				"component_limit = " + v.limit,
			}), nil
		}
		limits = append(limits, v.limit)
	}
	return formatStandaloneObject([]string{
		"converges = true",
		"limit = [" + strings.Join(limits, ", ") + "]",
		"reason = in the supported product metrics, convergence is equivalent to componentwise convergence",
	}), nil
}

func metricVectorSequenceConvergesString(seqExpr, metric, limitExpr, nVar string) (string, error) {
	seqParts, err := parseBracketCSVList(seqExpr)
	if err != nil {
		return "", fmt.Errorf("vector sequence must use [a_n, b_n, ...]: %w", err)
	}
	limitParts, err := parseBracketCSVList(limitExpr)
	if err != nil {
		return "", fmt.Errorf("vector limit must use [L1, L2, ...]: %w", err)
	}
	if len(seqParts) != len(limitParts) {
		return "", fmt.Errorf("vector sequence and limit must have the same dimension")
	}
	notConverging := func(reason string) string {
		return formatStandaloneObject([]string{
			"metric = " + metric,
			"converges = false",
			"reason = " + reason,
		})
	}
	// Componentwise: a component whose verdict is undecided is an error, one that diverges or has
	// no limit settles the vector as not convergent (the typed verdicts, not their printed form).
	limits := make([]string, len(seqParts))
	for i, part := range seqParts {
		v, err := sequenceLimitVerdict(part, nVar)
		if err != nil {
			return "", err
		}
		if v.kind == sequenceUndecided {
			return "", v.undecidedError()
		}
		if v.kind != sequenceConverges {
			return notConverging("at least one component does not converge"), nil
		}
		limits[i] = v.limit
	}
	// Every component converges. The vector converges to the target exactly when each component
	// limit is the same number as its target component: a pair that is certified different settles
	// it as false, and a pair that cannot be decided leaves the whole answer undecided unless
	// another pair already differs.
	var undecided error
	for i := range seqParts {
		if _, ok := canonicalConstantText(limitParts[i], nVar); !ok {
			return "", fmt.Errorf("metric_sequence_converges requires a constant target limit")
		}
		equal, err := sequenceLimitEquals(limits[i], limitParts[i])
		if err != nil {
			if undecided == nil {
				undecided = err
			}
			continue
		}
		if !equal {
			return notConverging("component limit does not match the target vector"), nil
		}
	}
	if undecided != nil {
		return "", undecided
	}
	return formatStandaloneObject([]string{
		"metric = " + metric,
		"converges = true",
		"reason = product-metric convergence reduces to componentwise convergence in the supported named metrics",
	}), nil
}

// sequenceLimitEquals decides whether a limit value and a target constant, both given as text, are
// the same number: true when the difference is certified zero, false when it is certified nonzero,
// and an error when neither is certified (compareConstantExprs). It replaces the comparison of the
// printed forms, under which a limit printed 1 / sqrt(2) was "not" a target written sqrt(2)/2.
func sequenceLimitEquals(limit, target string) (bool, error) {
	cmp, err := compareConstantTexts(limit, target)
	if err != nil {
		return false, err
	}
	switch cmp.relation {
	case constantsEqual:
		return true, nil
	case constantsDiffer:
		return false, nil
	}
	return false, fmt.Errorf("cannot decide whether the limit %s equals %s: %s", strings.TrimSpace(limit), strings.TrimSpace(target), cmp.reason)
}

// canonicalConstantText is the target as shown to the user, and ok = false when it is not constant
// in variable. The text is the simplifier's only when that is certified the same number as the
// target AS WRITTEN (sequenceDisplayText): the simplifier merges radicals without regard to
// branches, so sqrt(-1)*sqrt(-1) + 1 would print as 2 next to a verdict that (correctly) treats it
// as 0, and tan(pi/2) would print as a 0/0 quotient. The verdicts never use this text.
func canonicalConstantText(raw, variable string) (string, bool) {
	written, err := parseStandaloneExpr(strings.TrimSpace(raw))
	if err != nil {
		return "", false
	}
	if containsVariable(written, variable) {
		// A target such as n/n is constant after normalization alone.
		normalized, err := parseStandaloneConstantAST(raw, variable, "sequence target")
		if err != nil {
			return "", false
		}
		return sequenceDisplayText(normalized, variable), true
	}
	return sequenceDisplayText(written, variable), true
}

// ---------------------------------------------------------------------------
// Sequence limits from real-variable limits (bead packq)
// ---------------------------------------------------------------------------
//
// A sequence a_n is the restriction of the function f(x) = a_x to the integers,
// and LimitString computes the limit of f as a REAL variable. The two directions
// are not symmetric:
//
//   - lim f = L (finite) gives a_n -> L, and lim f = +-infinity gives a_n -> +-infinity.
//     Both are sound.
//   - "Does not exist" for f proves nothing about a_n. sin(pi*n) = 0 for every
//     integer n, and (-1)^(2n) = 1, although both functions oscillate on the reals.
//
// sequenceLimitVerdict therefore keeps the two directions apart. Where the real
// limit does not exist it tries two exact sequence-specific proofs: identities
// that hold for an integer n (sin(pi*g) = 0, cos(pi*g) = (-1)^g, (-1)^g constant
// for an integer g with even slope), and the even/odd subsequences n = 2m and
// n = 2m+1. Two subsequences that cover all indices and have the same limit give
// that limit for the sequence; different limits prove it has none. Anything else
// is undecided, never "not convergent".

type sequenceVerdictKind int

const (
	sequenceConverges          sequenceVerdictKind = iota // limit is the finite value
	sequenceDivergesToInfinity                            // limit is Infinity or -Infinity
	sequenceNoLimit                                       // proven to have no limit
	sequenceUndecided                                     // no verdict
)

type sequenceVerdict struct {
	kind   sequenceVerdictKind
	limit  string
	reason string
	// engineErr is the engine's own error when it could not compute the limit.
	engineErr error
	// realLimit is what the real-variable limit reported, for the undecided message.
	realLimit string
}

func (v sequenceVerdict) undecidedError() error {
	if v.engineErr != nil {
		return v.engineErr
	}
	return fmt.Errorf("sequence limit is undecided: the real-variable limit is %q, which does not decide an integer sequence (sin(pi*n) is 0 for every integer n), and no even/odd subsequence proof applies", v.realLimit)
}

// classifyRealLimitText sorts the text of a real-variable limit into the typed outcomes
// (finite value, +-infinity, undecided). The engine's non-values are matched by their exact text,
// and a finite value must be a well-formed constant: a text that does not parse, mentions a symbol
// that is not a parameter of the input (the sequence variable, or an internal variable the engine
// leaked, such as the tanh(m) of the parity subsequences), or reads as an infinity inside a larger
// expression is no value and decides nothing. allowed names the symbols the input has other than
// the sequence variable; pi and e are always allowed. (It used to be a finite limit unless its text
// contained "does not exist", "unresolved" or "indeterminate".)
func classifyRealLimitText(lim string, allowed map[string]bool) (kind sequenceVerdictKind, ok bool) {
	trimmed := strings.TrimSpace(lim)
	switch trimmed {
	case limitPositiveInfinity, limitNegativeInfinity:
		return sequenceDivergesToInfinity, true
	case "", limitDoesNotExist:
		return sequenceUndecided, false
	}
	parsed, err := parseStandaloneExpr(trimmed)
	if err != nil {
		return sequenceUndecided, false
	}
	for name := range collectSymbolNameSet(parsed) {
		switch strings.ToLower(name) {
		case "infinity", "inf", "nan":
			return sequenceUndecided, false
		case "pi", "e":
			continue
		}
		if !allowed[name] {
			return sequenceUndecided, false
		}
	}
	return sequenceConverges, true
}

// sequenceParameters are the symbols of expr other than the sequence variable.
func sequenceParameters(expr ast.Expr, nVar string) map[string]bool {
	allowed := collectSymbolNameSet(expr)
	delete(allowed, nVar)
	return allowed
}

// sequenceLimitVerdict decides lim a_n as n -> infinity for an integer n.
func sequenceLimitVerdict(seqExpr, nVar string) (sequenceVerdict, error) {
	parsed, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return sequenceVerdict{}, err
	}
	allowed := sequenceParameters(parsed, nVar)
	written := cloneExprAST(parsed)
	parsed = normalizeStandaloneExpr(parsed, nVar)
	rewritten := sequenceIntegerRewrite(parsed, nVar)
	// The normalizer merges radicals regardless of branch (sqrt(-2)*sqrt(-3) becomes sqrt(6), which
	// is minus the principal value), and the limit engine then answers for the MERGED formula. When
	// the principal-branch values of the formula as written and the one handed to the engine are
	// resolved apart at integers, the engine's limit is not the limit of the sequence: undecided.
	// This is a veto on a detectable change, not a proof that every other rewrite is exact.
	if sequenceRewriteChangesValue(written, rewritten, nVar) {
		return sequenceVerdict{
			kind: sequenceUndecided,
			engineErr: fmt.Errorf("sequence limit is undecided: the formula merges radicals or logarithms in a way that changes its principal-branch values (the limit engine would answer for %s, which is not the sequence as written)",
				ast.Format(rewritten)),
		}, nil
	}
	text := seqExpr
	if formatExpr(rewritten) != formatExpr(parsed) {
		text = ast.Format(rewritten)
	}

	lim, limErr := LimitString(text, nVar, "inf")
	if limErr == nil {
		if kind, ok := classifyRealLimitText(lim, allowed); ok {
			reason := "convergence certified by the existing limit engine as " + nVar + " -> inf"
			if kind == sequenceDivergesToInfinity {
				reason = "the real-variable limit as " + nVar + " -> inf is " + strings.TrimSpace(lim) + ", so the sequence tends to " + strings.TrimSpace(lim)
			}
			return sequenceVerdict{kind: kind, limit: strings.TrimSpace(lim), reason: reason}, nil
		}
	}
	if v, ok := sequenceParityVerdict(rewritten, nVar, allowed); ok {
		return v, nil
	}
	return sequenceVerdict{kind: sequenceUndecided, engineErr: limErr, realLimit: lim}, nil
}

// sequenceParityVerdict applies the even/odd subsequence proof to expr.
func sequenceParityVerdict(expr ast.Expr, nVar string, allowed map[string]bool) (sequenceVerdict, bool) {
	mVar := chooseFreshAuxVar(expr, "m")
	var lims [2]string
	for r := 0; r < 2; r++ {
		var index ast.Expr = ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewVariable(mVar))
		if r == 1 {
			index = ast.NewAdd(index, ast.NewNumberLiteral(big.NewRat(1, 1)))
		}
		sub := substituteSymbolAST(cloneExprAST(expr), nVar, index)
		sub = sequenceIntegerRewrite(normalizeStandaloneExpr(sub, mVar), mVar)
		lim, err := LimitString(ast.Format(sub), mVar, "inf")
		if err != nil {
			return sequenceVerdict{}, false
		}
		lims[r] = strings.TrimSpace(lim)
		// A subsequence limit is a value only if it is a typed value of the input's own symbols:
		// the engine can leak its internal variable (tanh(m)), and "Does not exist" proves
		// nothing about the subsequence.
		if _, ok := classifyRealLimitText(lims[r], allowed); !ok {
			return sequenceVerdict{}, false
		}
	}
	// combineOneSidedLimits is the exact comparison of two limit texts: equal
	// texts agree, different exact rationals or an infinity against anything else
	// differ, and anything it cannot compare is not decided.
	both, ok := combineOneSidedLimits(lims[0], lims[1])
	if !ok {
		// That comparison reads texts and exact rationals only, so two finite limits written
		// differently (1 / sqrt(2) and (1/2)*sqrt(2)) settle nothing. The exact constant test
		// decides them (Ferratica-gfzjs); an undecided pair is still undecided.
		both, ok = combineFiniteSubsequenceLimits(lims[0], lims[1])
	}
	if !ok {
		return sequenceVerdict{}, false
	}
	switch both {
	case limitDoesNotExist:
		return sequenceVerdict{
			kind:   sequenceNoLimit,
			limit:  limitDoesNotExist,
			reason: "the even and odd subsequences tend to " + lims[0] + " and " + lims[1] + ", so the sequence has no limit",
		}, true
	case limitPositiveInfinity, limitNegativeInfinity:
		return sequenceVerdict{
			kind:   sequenceDivergesToInfinity,
			limit:  both,
			reason: "the even and odd subsequences both tend to " + both + ", so the sequence tends to " + both,
		}, true
	}
	return sequenceVerdict{
		kind:   sequenceConverges,
		limit:  both,
		reason: "the even and odd subsequences both converge to " + both + ", so the sequence converges to it",
	}, true
}

// combineFiniteSubsequenceLimits is combineOneSidedLimits for two finite limits that are not
// exact rationals: the same number gives that number, certified different numbers give "Does not
// exist", and anything the exact comparison cannot decide is not decided. Both texts are already
// classified as finite values of the input's symbols (sequenceParityVerdict).
func combineFiniteSubsequenceLimits(first, second string) (string, bool) {
	for _, lim := range []string{first, second} {
		if lim == limitPositiveInfinity || lim == limitNegativeInfinity {
			return "", false
		}
	}
	cmp, err := compareConstantTexts(first, second)
	if err != nil {
		return "", false
	}
	switch cmp.relation {
	case constantsEqual:
		return first, true
	case constantsDiffer:
		return limitDoesNotExist, true
	}
	return "", false
}

// sequenceIntegerRewrite rewrites the subterms whose value for an INTEGER v is
// given by an exact identity that does not hold for a real v:
//
//   - sin(pi*g) = 0 and cos(pi*g) = (-1)^g, for g = c*v + d with integers c, d;
//   - (-1)^g = (-1)^d, for g = c*v + d with c even and d an integer.
//
// Bottom-up; every other node is rebuilt unchanged.
func sequenceIntegerRewrite(expr ast.Expr, v string) ast.Expr {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: sequenceIntegerRewrite(n.Expr, v)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		left := sequenceIntegerRewrite(n.Left, v)
		right := sequenceIntegerRewrite(n.Right, v)
		if n.Op == ast.BinaryPow {
			if base, ok := evalNumericRationalConstant(left); ok && base.Cmp(big.NewRat(-1, 1)) == 0 {
				if c, d, ok := sequenceAffine(right, v); ok && c.IsInt() && d.IsInt() {
					return sequenceNegOnePower(c, d, v)
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = sequenceIntegerRewrite(arg, v)
		}
		if len(args) == 1 {
			name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
			if name == "sin" || name == "cos" {
				if c, d, ok := sequencePiAffine(args[0], v); ok && c.IsInt() && d.IsInt() {
					if name == "sin" {
						return ast.NewNumberLiteral(big.NewRat(0, 1))
					}
					return sequenceNegOnePower(c, d, v)
				}
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}

// sequenceNegOnePower builds (-1)^(c*v + d) for integers c, d: the constant
// (-1)^d when c is even, and otherwise the power with the exponent c*v + d.
func sequenceNegOnePower(c, d *big.Rat, v string) ast.Expr {
	if c.Num().Bit(0) == 0 {
		if d.Num().Bit(0) == 0 {
			return ast.NewNumberLiteral(big.NewRat(1, 1))
		}
		return ast.NewNumberLiteral(big.NewRat(-1, 1))
	}
	var exponent ast.Expr = ast.NewVariable(v)
	if c.Cmp(big.NewRat(1, 1)) != 0 {
		exponent = ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(c)), exponent)
	}
	if d.Sign() != 0 {
		exponent = ast.NewAdd(exponent, ast.NewNumberLiteral(new(big.Rat).Set(d)))
	}
	return ast.NewPower(ast.NewNumberLiteral(big.NewRat(-1, 1)), exponent)
}

// sequenceAffine returns (c, d) when expr is exactly c*v + d with rational c, d.
func sequenceAffine(expr ast.Expr, v string) (c, d *big.Rat, ok bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, nil, false
		}
		return new(big.Rat), new(big.Rat).Set(n.Value), true
	case *ast.Symbol:
		if n != nil && n.Name == v {
			return big.NewRat(1, 1), new(big.Rat), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		c, d, ok = sequenceAffine(n.Expr, v)
		if !ok {
			break
		}
		switch n.Op {
		case ast.UnaryPlus:
			return c, d, true
		case ast.UnaryMinus:
			return new(big.Rat).Neg(c), new(big.Rat).Neg(d), true
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		lc, ld, okL := sequenceAffine(n.Left, v)
		rc, rd, okR := sequenceAffine(n.Right, v)
		if !okL || !okR {
			break
		}
		switch n.Op {
		case ast.BinaryAdd:
			return new(big.Rat).Add(lc, rc), new(big.Rat).Add(ld, rd), true
		case ast.BinarySub:
			return new(big.Rat).Sub(lc, rc), new(big.Rat).Sub(ld, rd), true
		case ast.BinaryMul:
			if lc.Sign() == 0 {
				return new(big.Rat).Mul(ld, rc), new(big.Rat).Mul(ld, rd), true
			}
			if rc.Sign() == 0 {
				return new(big.Rat).Mul(rd, lc), new(big.Rat).Mul(rd, ld), true
			}
		case ast.BinaryDiv:
			if rc.Sign() == 0 && rd.Sign() != 0 {
				return new(big.Rat).Quo(lc, rd), new(big.Rat).Quo(ld, rd), true
			}
		}
	}
	return nil, nil, false
}

// sequencePiAffine returns (c, d) when expr is exactly pi*(c*v + d).
func sequencePiAffine(expr ast.Expr, v string) (c, d *big.Rat, ok bool) {
	switch n := expr.(type) {
	case *ast.Symbol:
		if n != nil && strings.EqualFold(n.Name, "pi") {
			return new(big.Rat), big.NewRat(1, 1), true
		}
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		c, d, ok = sequencePiAffine(n.Expr, v)
		if !ok {
			break
		}
		switch n.Op {
		case ast.UnaryPlus:
			return c, d, true
		case ast.UnaryMinus:
			return new(big.Rat).Neg(c), new(big.Rat).Neg(d), true
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			lc, ld, okL := sequencePiAffine(n.Left, v)
			rc, rd, okR := sequencePiAffine(n.Right, v)
			if okL && okR {
				if n.Op == ast.BinaryAdd {
					return new(big.Rat).Add(lc, rc), new(big.Rat).Add(ld, rd), true
				}
				return new(big.Rat).Sub(lc, rc), new(big.Rat).Sub(ld, rd), true
			}
		case ast.BinaryMul:
			// pi*(...) times a plain affine factor: the pi-factor must be a pure
			// multiple of pi, or the plain factor a constant.
			for _, pair := range [2][2]ast.Expr{{n.Left, n.Right}, {n.Right, n.Left}} {
				pc, pd, okP := sequencePiAffine(pair[0], v)
				ac, ad, okA := sequenceAffine(pair[1], v)
				if !okP || !okA {
					continue
				}
				if pc.Sign() == 0 {
					return new(big.Rat).Mul(pd, ac), new(big.Rat).Mul(pd, ad), true
				}
				if ac.Sign() == 0 {
					return new(big.Rat).Mul(ad, pc), new(big.Rat).Mul(ad, pd), true
				}
			}
		case ast.BinaryDiv:
			pc, pd, okP := sequencePiAffine(n.Left, v)
			ac, ad, okA := sequenceAffine(n.Right, v)
			if okP && okA && ac.Sign() == 0 && ad.Sign() != 0 {
				return new(big.Rat).Quo(pc, ad), new(big.Rat).Quo(pd, ad), true
			}
		}
	}
	return nil, nil, false
}

// sequenceRewriteChangesValue reports whether the principal-branch values of the formula as
// written and of its rewrite are RESOLVED apart at some integer index (constantNumericVetoAt): a
// positive finding only. A pair the float evaluation cannot resolve (large values, poles) is not
// reported, so this is a veto on a detectable change of branch and no certificate that the rewrite
// is exact. The other symbols of the formula take the complex parameter samples.
func sequenceRewriteChangesValue(written, rewritten ast.Expr, nVar string) bool {
	names := make(map[string]bool)
	collectSymbolNames(written, names)
	collectSymbolNames(rewritten, names)
	var params []string
	for name := range names {
		if name != nVar && !strings.EqualFold(name, "pi") {
			params = append(params, name)
		}
	}
	sort.Strings(params)
	var samples []map[string]complex128
	for t, n := range []float64{3, 7, 20, 101} {
		bindings := map[string]complex128{nVar: complex(n, 0)}
		for i, name := range params {
			bindings[name] = constantParameterSamples[(t+i)%len(constantParameterSamples)]
		}
		samples = append(samples, bindings)
	}
	return constantNumericVetoAt(written, rewritten, samples) == constantVetoSeparated
}
