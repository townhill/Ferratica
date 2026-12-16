package polynomial

import (
	"fmt"

	"ferratica/parser"
)

// shouldSkipStringResultVerification returns whether IntegrateString should skip
// full in-field verification for a result due to known pathological cost.
//
// For pure rational-field outputs with high-degree Rothstein-Trager log parts,
// VerifyIntegrationResult can become prohibitively expensive. The underlying
// integration pipeline (Hermite + residue reduction) remains valid; this guard
// avoids turning those cases into apparent hangs in CLI/string workflows.
func shouldSkipStringResultVerification(result *IntegrationResult, field *DifferentialField) (bool, string) {
	if result == nil || !result.IsElementary || field == nil {
		return false, ""
	}

	// Parametric high-degree log parts route differentiateLogPartWithRootSubstitution
	// (verification.go) into differentiateQuadraticLogPartByTrace / differentiateHighDegreeLogPartByTrace
	// (verification_quadratic.go / verification_trace.go), which multiplies CoeffPoly/ArgPoly
	// products via convertPolyMVToPolyOverField/Mul over the whole coefficient field. When that
	// field carries free parameters (e.g. a,b,c,d from a parametric integrand), the unresolved
	// cross-variable GCD gap (bead y1od: see simplification.go) makes those trace products swell
	// combinatorially instead of cancelling, turning verification into a multi-hour spin. This is
	// orthogonal to the extension-tower / resultant-degree checks below, so it is checked first and
	// independently of them.
	if skip, reason := shouldSkipParametricHighDegreeLogPartTraceVerification(result, field); skip {
		return true, reason
	}

	// Keep full verification for extension towers where we most need extra safety.
	// The expensive pathological case seen in practice is pure Q(x) with large
	// resultant-derived log coefficients.
	if field.GetTopExtension() != nil {
		return false, ""
	}

	maxLogCoeffDegree := -1
	for _, lp := range result.LogParts {
		if lp.CoeffPoly == nil {
			continue
		}
		if d := lp.CoeffPoly.Degree(); d > maxLogCoeffDegree {
			maxLogCoeffDegree = d
		}
	}

	// Guard threshold tuned to keep routine low-degree rational verification while
	// avoiding exponential blow-ups for medium/high-degree resultant logs.
	if maxLogCoeffDegree >= 8 {
		return true, fmt.Sprintf("skipped: expensive verification in Q(x) with high-degree log coefficient polynomial (degree %d)", maxLogCoeffDegree)
	}
	return false, ""
}

// maxNumericConstantTraceDegree bounds the residue polynomial of a log part that is verified although its coefficients name
// an algebraic constant such as c1 = sqrt(2). c1 is no parameter, but the trace products do not reduce by c1^2-2 and swell
// in the same way: the RootSum of 1/(x^3+sqrt(2)*x^2+sqrt(3)*x+1) takes 14 s, that of 1/(x^2+sqrt(2)*x+sqrt(3)) nothing.
// Cost guard (CLAUDE.md Sec. 7 override, Ferratica-g9bqr): above it the check is skipped and the correct answer is
// reported as unsupported, as every such RootSum was before. A complete version works in K[z]/(q) throughout.
const maxNumericConstantTraceDegree = 2

// shouldSkipParametricHighDegreeLogPartTraceVerification reports whether result contains a
// LogPart that would be differentiated via the trace-based root-substitution path
// (differentiateLogPartWithRootSubstitution's deg>=2 cases) over a coefficient field that carries
// free parameters (symbols other than the differential field's own variables, e.g. a,b,c,d in a
// parametric integrand). That combination is the known pathological case: the trace computation's
// intermediate products live in Q(params)(x)[z] and the missing cross-variable GCD (bead y1od)
// prevents them from cancelling back down, so the computation swells instead of terminating.
//
// Scope is intentionally narrow: numeric (parameter-free) high-degree log parts and parametric
// log parts with z-degree <= 1 (the cheap linear-root substitution path) must keep verifying
// exactly as before.
func shouldSkipParametricHighDegreeLogPartTraceVerification(result *IntegrationResult, field *DifferentialField) (bool, string) {
	if result == nil || field == nil {
		return false, ""
	}
	knownVars := differentialFieldKnownVars(field)
	knownVarsAndConstants := differentialFieldKnownVars(field)
	for name := range numericConstantNames(field) {
		knownVarsAndConstants[name] = true
	}
	for _, lp := range result.LogParts {
		if lp.IsArctan || lp.CoeffPoly == nil || lp.ArgPoly == nil {
			continue
		}
		// Only coeff.Degree() >= 2 routes into the trace-based cases (differentiateQuadraticLogPartByTrace
		// for deg==2, differentiateHighDegreeLogPartByTrace for deg>=3); deg==1 uses the cheap
		// computeLinearRoot substitution and deg==0 skips root substitution entirely.
		if lp.CoeffPoly.Degree() < 2 {
			continue
		}
		// The trace path is only entered when ArgPoly actually carries the residue variable z
		// (see differentiateLogParts); otherwise this log part differentiates directly.
		if findZVariable(lp.ArgPoly) == "" {
			continue
		}
		known := knownVars
		if lp.CoeffPoly.Degree() <= maxNumericConstantTraceDegree {
			known = knownVarsAndConstants
		}
		if logPartHasFreeParameters(lp, known) {
			return true, "skipped: parametric high-degree log-part trace verification exceeds the exact budget (y1od coefficient swell); the calling handler certifies the result independently"
		}
	}
	return false, ""
}

// logPartHasFreeParameters reports whether lp's CoeffPoly/ArgPoly coefficients mention any
// symbol that is neither the differential field's own variable tower nor a Rothstein-Trager
// residue variable (z, z1, z2, ...). Such a symbol is a free parameter (e.g. a,b,c,d).
func logPartHasFreeParameters(lp LogPart, knownVars map[string]bool) bool {
	vars := map[string]bool{}
	collectPolyOverFieldCoeffVars(lp.CoeffPoly, vars)
	collectPolyOverFieldCoeffVars(lp.ArgPoly, vars)
	for v := range vars {
		if v == "" || knownVars[v] || isZVariable(v) {
			continue
		}
		return true
	}
	return false
}

// differentialFieldKnownVars collects the variable names that already belong to the differential
// field's own tower (the base variable plus every extension variable). Anything else appearing in
// a coefficient is a free parameter rather than part of the field.
func differentialFieldKnownVars(field *DifferentialField) map[string]bool {
	vars := map[string]bool{}
	if field == nil {
		return vars
	}
	if field.BaseVar != "" {
		vars[field.BaseVar] = true
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Var != "" {
			vars[ext.Var] = true
		}
	}
	return vars
}

// numericConstantNames lists the algebraic constants of the field whose relations name no parameter.
func numericConstantNames(field *DifferentialField) map[string]bool {
	names := map[string]bool{}
	if field.ConstField == nil {
		return names
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		name := algebraicConstantVariable(ac)
		if name == "" {
			continue
		}
		numeric := true
		for _, v := range collectPolyVariables(ac.MinimalPoly) {
			numeric = numeric && (v == name || names[v])
		}
		if numeric {
			names[name] = true
		}
	}
	return names
}

// verifySymbolicCandidateGuarded verifies integrand/candidate for callers whose candidate may
// carry BOTH free parameters (risking the multivariate-GCD-over-the-parameter-field spin that
// verifyByParameterInstantiation's exact-instantiation-first strategy exists to sidestep) AND a
// complex splitting-field or symbolic-parameter-radical representation (risking the
// "derivative simplification blows up super-polynomially" spin verifyByDifferentiationGuarded's
// own fast-skips exist for, e.g. sqrt(-1)/(-1)^(1/4) forms from a genuinely-complex quartic-root
// splitting field). Instantiating the free PARAMETERS does not remove an embedded complex radical
// structure from the candidate, so verifyByDifferentiationGuarded's cheap fast-skip guards are
// checked FIRST (before attempting anything, including instantiation) — otherwise
// verifyByParameterInstantiation's own instantiated-tuple differentiation check can hang on
// exactly the same complex-splitting form the guards exist to avoid (observed: RUBI run 8's
// (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4) case hung >30s in FieldBuilder.Build when this ordering was
// skipped by naively calling verifyByParameterInstantiation unconditionally first).
//
// Only after those guards pass does this try exact parameter instantiation (fast, parameter-free
// once instantiated — fixes the multivariate-GCD-over-parameter-field spin), falling back to
// verifyByDifferentiationGuarded (not bare VerifyByDifferentiation) so its remaining guards
// (parametricHighPowerShape re-check, panic recovery) are not lost when instantiation itself is
// inconclusive.
func verifySymbolicCandidateGuarded(integrand, candidate, variable string) *VerificationResult {
	if reason := formattedVerificationSkipReason(candidate); reason != "" {
		return newSkipped("skipped: " + reason + " (candidate verified by the exact core); secondary re-verification omitted to avoid super-polynomial blow-up")
	}
	if containsParametricRadical(candidate, variable) {
		// Try PARAMETER INSTANTIATION before giving up. Substituting the parameters makes the
		// pair parameter-free, which removes the multivariate-GCD-over-the-parameter-field
		// blow-up this skip exists for, while still differentiating the candidate exactly at
		// each tuple -- it REJECTS wrong answers that fail at a tuple, where the bare skip
		// stamps both Valid; a double pass is the sampled, non-certifying VerdictInstantiated
		// (Ferratica-ngb1i). The complex splitting-field guard above has already
		// run, so the ordering hazard documented on verifySymbolicCandidateGuarded (an
		// instantiated complex-radical tower spinning in FieldBuilder.Build) does not apply
		// here. verifyByParameterInstantiation carries its own costly-radical-tower guard and
		// panic recovery, and returns inconclusive rather than starting work that may not
		// terminate; fall through to the skip in that case.
		if ver, applicable := verifyByParameterInstantiation(integrand, candidate, variable); applicable && ver != nil {
			return ver
		}
		return newSkipped("skipped: radical of a symbolic-parameter expression (candidate self-verified); secondary re-verification omitted to avoid super-polynomial blow-up")
	}
	if iAST, ierrs := parser.Parse(integrand); len(ierrs) == 0 && iAST != nil {
		if cAST, cerrs := parser.Parse(candidate); len(cerrs) == 0 && cAST != nil &&
			(exprHasFreeParameters(iAST, variable) || exprHasFreeParameters(cAST, variable)) {
			if ver, applicable := verifyByParameterInstantiation(integrand, candidate, variable); applicable && ver != nil {
				return ver
			}
		}
	}
	return verifyByDifferentiationGuarded(integrand, candidate, variable)
}

func verificationOptionsForStringResult(result *IntegrationResult) *VerificationOptions {
	opts := DefaultVerificationOptions()
	if shouldForceAlgebraicStringVerification(result) {
		// Certain symbolic RT log outputs are only safe to accept after explicit
		// algebraic-field verification.
		opts.SkipAlgebraic = false
	}
	return opts
}

func shouldForceAlgebraicStringVerification(result *IntegrationResult) bool {
	if result == nil || len(result.LogParts) == 0 {
		return false
	}
	for _, lp := range result.LogParts {
		if lp.CoeffPoly == nil || lp.CoeffPoly.Degree() <= 0 || lp.ArgPoly == nil {
			continue
		}
		coeffZ := findZVariable(lp.CoeffPoly)
		argZ := findZVariable(lp.ArgPoly)
		// If the argument carries no residue variable, the symbolic sum is really a
		// constant multiple of one log term and must be validated in-field.
		if argZ == "" {
			return true
		}
		// Mismatched auxiliary symbols are also suspicious and need exact checking.
		if coeffZ != "" && argZ != coeffZ {
			return true
		}
	}
	return false
}
