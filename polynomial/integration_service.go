package polynomial

import (
	"ferratica/ast"
	"ferratica/parser"
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"sort"
	"strings"
)

// serviceVerificationComplexityLimit bounds service-level re-verification of the public,
// heuristically-formatted result. Large/root-sum/splitting-field forms are already verified
// by the exact core in its working field; differentiating the display string can force a
// super-polynomial common-denominator simplification. We skip those forms up front rather
// than launching an uncancellable verification goroutine.
const serviceVerificationComplexityLimit = 6000

// containsNegativeConstantRadical reports whether s contains an EVEN-index radical of a NEGATIVE
// NUMERIC CONSTANT: sqrt(-2), (-2)^(3/2), (-1/2304)^(1/4). Such a radical is an algebraic constant
// outside Q (the imaginary unit or a complex constant), whose symbolic re-verification builds a
// complex splitting-field tower. Nothing that mentions a variable counts: sqrt(-1 + x),
// sqrt(-2*x + 1), sqrt(-10*x^2 - x + 3) and (-x)^(1/2) are real radicals of a polynomial.
//
// Ferratica-rgft: this used to test the substring "sqrt(-" followed by a digit, so any
// radicand whose FIRST PRINTED TERM is negative was classed as complex. sqrt(-1 + x) is the
// reproduction: the correct antiderivative log(x + sqrt(-1 + x)*sqrt(1 + x)) of
// 1/(sqrt(-1+x)*sqrt(1+x)) was skipped unverified ("complex splitting-field form"), so the service
// reported it unsupported and RubiResultEquivalent refused it unseen (14 of the 23 DIFFERs left in
// RUBI 1.1.1.3 numeric). The test is now exact: parse s and look at the radicand's value.
//
// The text form is the fallback only when s does not parse (the rendered Σ_{z: P(z)=0} display
// syntax is not parseable): then only a radical whose WHOLE argument is a negative numeric literal
// counts, never the bare "sqrt(-<digit>" prefix.
func containsNegativeConstantRadical(s string) bool {
	ls := strings.ToLower(s)
	if !strings.Contains(ls, "sqrt") && !strings.Contains(ls, "cbrt") && !strings.Contains(ls, "^") {
		return false
	}
	if a, errs := parser.Parse(s); len(errs) == 0 && a != nil {
		return astHasNegativeConstantRadical(a)
	}
	return negativeConstantSqrtTextRE.MatchString(ls)
}

// negativeConstantSqrtTextRE is the unparsable-input fallback of containsNegativeConstantRadical:
// sqrt of a negative numeric literal (integer, decimal or fraction) filling the whole argument.
var negativeConstantSqrtTextRE = regexp.MustCompile(`sqrt\(\s*-[0-9]+(\.[0-9]+)?(/[0-9]+)?\s*\)`)

// astHasNegativeConstantRadical walks e for sqrt/cbrt of a negative numeric constant and for a
// numeric non-integer rational power of a negative numeric constant.
func astHasNegativeConstantRadical(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			// Only EVEN root indices make a negative constant complex: cbrt(-5) and (-8)^(1/3) are
			// real under the real-root convention and were never flagged, so they stay verifiable.
			if strings.ToLower(n.Callee.Name) == "sqrt" {
				if v, ok := evalNumericRationalConstant(n.Args[0]); ok && v != nil && v.Sign() < 0 {
					return true
				}
			}
		}
		for _, arg := range n.Args {
			if astHasNegativeConstantRadical(arg) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if q, ok := evalNumericRationalConstant(n.Right); ok && q != nil && !q.IsInt() && q.Denom().Bit(0) == 0 {
				if b, okB := evalNumericRationalConstant(n.Left); okB && b != nil && b.Sign() < 0 {
					return true
				}
			}
		}
		return astHasNegativeConstantRadical(n.Left) || astHasNegativeConstantRadical(n.Right)
	case *ast.UnaryExpr:
		return astHasNegativeConstantRadical(n.Expr)
	}
	return false
}

// complexSplittingFieldSkipReason is the formattedVerificationSkipReason verdict for a result
// carrying a radical of a negative numeric constant (containsNegativeConstantRadical).
const complexSplittingFieldSkipReason = "complex splitting-field form"

func formattedVerificationSkipReason(integral string) string {
	trimmed := strings.TrimSpace(integral)
	if trimmed == "" {
		return ""
	}
	if containsNegativeConstantRadical(trimmed) {
		return complexSplittingFieldSkipReason
	}
	if len(trimmed) > serviceVerificationComplexityLimit {
		return "formatted result exceeds secondary-verification complexity limit"
	}
	if strings.Contains(trimmed, "Σ_") || strings.Contains(trimmed, "Σ_{") ||
		strings.Contains(trimmed, "omega(") || strings.Contains(trimmed, "RootSum") {
		return rootSumDisplayFormSkipReason
	}
	// Special-function closed forms (Hypergeometric₂F₁ / IncompleteBeta) come from the
	// theorem-backed Chebyshev/binomial candidate (the standard binomial → ₂F₁ identity).
	// Secondary re-verification rebuilds a differential field for the *result*
	// (FieldBuilder.buildIncompleteBeta → AddPrimitiveExtension → CheckPrimitiveDependency →
	// Simplify), which blows up super-polynomially in dense-GCD over a multi-radical integrand
	// tower — e.g. int(x^(1/3)/sqrt(1+x^2)+x/sqrt(1+x^3)) returns a sum of ₂F₁ forms but its
	// re-verification hung >90s (Ferratica-uukm Phase-0 baseline). The candidate already
	// self-certifies, so skip the redundant secondary check.
	if strings.Contains(trimmed, "Hypergeometric") || strings.Contains(trimmed, "IncompleteBeta") {
		return "special-function (hypergeometric/incomplete-beta) closed form"
	}
	// Nested radicals (e.g. sqrt((-1+sqrt(5))/2)) denote algebraic-number constants of
	// degree >2 over Q, produced by the exact core's Rothstein-Trager log part. Their
	// secondary symbolic re-verification forces a super-polynomial dense-GCD blow-up over
	// the algebraic tower — ≈25s and tens of GB for log(x^2+sqrt(1-x^2)) (Ferratica-kd4v) —
	// and then Skips inconclusively. Skip it up front: the candidate is already derived by the
	// exact core, and the cheap syntactic gate (>=1 sqrt) keeps the parse off the common path.
	if strings.Contains(trimmed, "sqrt(") {
		if a, errs := parser.Parse(trimmed); len(errs) == 0 && a != nil && exprContainsNestedRadical(a) {
			return "nested-radical algebraic-constant form"
		}
	}
	return ""
}

// containsParametricRadical reports whether integral contains a radical (sqrt/cbrt or
// a fractional power) whose radicand mentions a symbolic parameter — a symbol other
// than the integration variable (and the constants pi/e). Secondary symbolic
// re-verification of such forms builds a parametric algebraic tower and blows up.
func containsParametricRadical(integral, variable string) bool {
	a, errs := parser.Parse(integral)
	if len(errs) > 0 || a == nil {
		return false
	}
	return astHasParametricRadical(a, variable)
}

func astHasParametricRadical(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") && len(n.Args) == 1 {
			if radicandHasParameter(n.Args[0], variable) {
				return true
			}
		}
		for _, arg := range n.Args {
			if astHasParametricRadical(arg, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := evalNumericRationalConstant(n.Right); ok && r != nil && !r.IsInt() {
				if radicandHasParameter(n.Left, variable) {
					return true
				}
			}
		}
		return astHasParametricRadical(n.Left, variable) || astHasParametricRadical(n.Right, variable)
	case *ast.UnaryExpr:
		return astHasParametricRadical(n.Expr, variable)
	}
	return false
}

func radicandHasParameter(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		if n == nil {
			return false
		}
		name := strings.ToLower(n.Name)
		return name != strings.ToLower(variable) && name != "pi" && name != "e"
	case *ast.BinaryExpr:
		return radicandHasParameter(n.Left, variable) || radicandHasParameter(n.Right, variable)
	case *ast.UnaryExpr:
		return radicandHasParameter(n.Expr, variable)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if radicandHasParameter(a, variable) {
				return true
			}
		}
	}
	return false
}

// verifyByDifferentiationGuarded runs VerifyByDifferentiation only after a cheap syntactic
// preflight. VerifyByDifferentiation is not cancellable, so do not wrap it in a timeout
// goroutine: if it hangs, the goroutine keeps burning CPU after the caller returns.
func verifyByDifferentiationGuarded(expr, integral, variable string) (out *VerificationResult) {
	// Fast skip for complex splitting-field forms: a result carrying the imaginary unit
	// (sqrt of a negative constant, e.g. sqrt(-1) or sqrt(-1/2304)) is the Rothstein-Trager
	// splitting-field representation whose derivative simplification blows up
	// super-polynomially. These come from the exact core, which has already verified the
	// candidate, so we skip the redundant secondary check up front. A negative *numeric*
	// radicand is required so real radicals like sqrt(-x+1) are still verified normally.
	if reason := formattedVerificationSkipReason(integral); reason != "" {
		return newSkipped("skipped: " + reason + " (candidate verified by the exact core); secondary re-verification omitted to avoid super-polynomial blow-up")
	}
	// A radical of a SYMBOLIC-PARAMETER expression (e.g. sqrt(A^2+B^2*sin(x)^2),
	// sqrt(4*B^2*A^2+4*B^4)) makes the secondary symbolic re-verification build a
	// differential field over the parameters with that radical, blowing up
	// super-polynomially in dense-GCD (densePolyMul) — the same failure mode as the
	// splitting-field/nested-radical skips above. Producers of such forms (e.g. the
	// √(P+Q·sin²x)/sin x bridge) self-verify numerically, so skip the redundant check.
	if containsParametricRadical(integral, variable) {
		// Try PARAMETER INSTANTIATION before giving up. Substituting the parameters makes the
		// pair parameter-free, which removes the multivariate-GCD-over-the-parameter-field
		// blow-up this skip exists for, while still differentiating the candidate exactly at
		// each tuple -- it REJECTS wrong answers that fail at a tuple, where the bare skip
		// stamps both Valid. A pass at the two fixed tuples is a SAMPLE, not a proof
		// (VerdictInstantiated, Ferratica-ngb1i): the answer ships labelled pending
		// review, and only an exact field certificate of the shipped string upgrades it. The
		// complex splitting-field guard above has already run, so the ordering hazard
		// documented on verifySymbolicCandidateGuarded (an instantiated complex-radical tower
		// spinning in FieldBuilder.Build) does not apply here. verifyByParameterInstantiation
		// carries its own costly-radical-tower guard and panic recovery, and returns
		// inconclusive rather than starting work that may not terminate; fall through to the
		// skip in that case.
		if ver, applicable := verifyByParameterInstantiation(expr, integral, variable); applicable && ver != nil {
			return ver
		}
		return newSkipped("skipped: radical of a symbolic-parameter expression (candidate self-verified); secondary re-verification omitted to avoid super-polynomial blow-up")
	}
	// Parametric high-power shapes (e.g. 1/(x*(a+b*x)^7)): the full symbolic verification
	// spins in multivariate GCD over the parameter field (~1h observed on RUBI 1.1.1
	// parametric). Check by parameter instantiation instead (a sampled, non-certifying record
	// on a pass); inconclusive checks fall through to the normal path.
	if ea, e1 := parser.Parse(expr); len(e1) == 0 && ea != nil {
		if ia, e2 := parser.Parse(integral); len(e2) == 0 && ia != nil {
			if parametricHighPowerShape([]ast.Expr{ea, ia}, variable) {
				if ver, applicable := verifyByParameterInstantiation(expr, integral, variable); applicable {
					return ver
				}
			}
		}
	}
	defer func() {
		if recover() != nil {
			out = nil
		}
	}()
	return VerifyByDifferentiation(expr, integral, variable)
}

// parametricHighPowerShape reports whether the expression pair contains an integer power >= 4
// whose base depends on a free parameter (a symbol other than the integration variable, pi, e).
// This is the observed multivariate-GCD blow-up trigger for the secondary symbolic verification
// (e.g. 1/(x*(a+b*x)^7): ~1h in dense GCD over Q(a,b,x)).
func parametricHighPowerShape(exprs []ast.Expr, variable string) bool {
	for _, e := range exprs {
		if astHasParametricHighPower(e, variable) {
			return true
		}
	}
	return false
}

func astHasParametricHighPower(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case nil:
		return false
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && r.IsInt() {
				absNum := new(big.Int).Abs(r.Num())
				if absNum.Cmp(big.NewInt(4)) >= 0 {
					syms := map[string]bool{}
					collectFreeSymbols(n.Left, syms)
					for name := range syms {
						lname := strings.ToLower(name)
						if lname != strings.ToLower(variable) && lname != "pi" && lname != "e" {
							return true
						}
					}
				}
			}
		}
		return astHasParametricHighPower(n.Left, variable) || astHasParametricHighPower(n.Right, variable)
	case *ast.UnaryExpr:
		return astHasParametricHighPower(n.Expr, variable)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if astHasParametricHighPower(a, variable) {
				return true
			}
		}
	}
	return false
}

// verifyByParameterInstantiation checks d/dx(integral) == expr by substituting every free
// parameter with distinct primes and running the exact symbolic verification on the resulting
// parameter-free expressions, at two fixed tuples. Returns applicable=false when there are no
// free parameters or the instantiated checks are inconclusive (caller falls through).
//
// WHAT THE RECORD MEANS (Ferratica-ngb1i). A failure at a tuple is Inconclusive (the
// instantiated check may itself be a false negative). A pass at both tuples is VerdictInstantiated,
// which is Valid (the answer ships) but never Certifies(): two evaluation points prove a polynomial
// identity in the parameters only under a degree bound this code does not have, and in two or
// more parameters no two points suffice at all (a nonzero affine form vanishes on the line through
// them). The tuples are deterministic, so the record is not a probabilistic bound either. The
// outcome is labelled pending review unless an exact field certificate of the shipped string is
// obtained (acceptPreExactCandidate step 3a, exactFieldCertificateForShippedString).
//
// The symbol e is ambiguous: RUBI uses it as a parameter ((d+e*x)^4), while the builder reads it
// as Euler's number (log(e) = 1, e^u = exp(u)). An identity that holds for every value of e holds
// at Euler's number in particular, so e is first instantiated along with the other parameters
// as a PASS-ONLY step: two exact passes are accepted (as the sampled record). A failure there is no counterexample —
// the answer may rest on e = exp(1) (e^x, log(e)) — so it is treated as inconclusive and the
// check reruns with e kept symbolic, exactly as before (Ferratica-wdpi: leaving e
// symbolic cost 24 s and 48 GB on (A+B*x)/((a+b*x)*(d+e*x)^4); instantiating it costs 9 ms).
func verifyByParameterInstantiation(expr, integral, variable string) (out *VerificationResult, applicable bool) {
	ea, errs1 := parser.Parse(expr)
	if len(errs1) > 0 || ea == nil {
		return nil, false
	}
	ia, errs2 := parser.Parse(integral)
	if len(errs2) > 0 || ia == nil {
		return nil, false
	}

	syms := map[string]bool{}
	collectFreeSymbols(ea, syms)
	collectFreeSymbols(ia, syms)
	delete(syms, variable)
	delete(syms, "pi")
	hasE := syms["e"]
	delete(syms, "e")
	params := make([]string, 0, len(syms)+1)
	for name := range syms {
		params = append(params, name)
	}
	sort.Strings(params)

	if hasE {
		withE := append(append([]string(nil), params...), "e")
		sort.Strings(withE)
		if ver, ok := instantiateParametersAndVerify(ea, ia, variable, withE); ok && ver.Sampled() {
			// A sample, labelled as one, whichever sampled verdict the pair earned (the exact two-tuple
			// pass of Ferratica-ngb1i, or a pass that rested on a finite difference at one tuple,
			// Ferratica-x3lna), and no symbolic-e rerun.
			ver.Details += ", e included (an identity holding for every value of e holds for Euler's number too)"
			return ver, true
		}
	}
	if len(params) == 0 {
		return nil, false
	}
	return instantiateParametersAndVerify(ea, ia, variable, params)
}

// instantiatedDegreeLimit bounds the expanded degree in the variable of an instantiated pair
// (instantiatedExpandedDegree). The largest prime of the two tuples is 199, so a single parameter
// exponent on a linear base stays below 200 and a product of two such powers below 400; only nested
// parameter exponents (or high-degree bases) exceed the limit.
const instantiatedDegreeLimit = 400

// instantiatedExpandedDegree is an upper estimate of the degree in the variable that the exact
// arithmetic reaches when it expands e: the variable has degree 1, a sum the larger degree, a product or
// quotient the sum of the degrees, an integer power |n| times the degree of its base (so nested powers
// multiply), any other power the degree of its base, and a call the largest degree among its arguments.
// It saturates instead of overflowing.
func instantiatedExpandedDegree(e ast.Expr, variable string) int64 {
	const saturated = int64(1) << 40
	clamp := func(v int64) int64 {
		if v > saturated || v < 0 {
			return saturated
		}
		return v
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return 1
		}
		return 0
	case *ast.UnaryExpr:
		return instantiatedExpandedDegree(n.Expr, variable)
	case *ast.CallExpr:
		var deg int64
		for _, a := range n.Args {
			if d := instantiatedExpandedDegree(a, variable); d > deg {
				deg = d
			}
		}
		return deg
	case *ast.BinaryExpr:
		left := instantiatedExpandedDegree(n.Left, variable)
		if n.Op == ast.BinaryPow {
			if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && r.IsInt() {
				exp := new(big.Int).Abs(r.Num())
				if !exp.IsInt64() || exp.Int64() > saturated {
					if left == 0 {
						return 0
					}
					return saturated
				}
				if left == 0 {
					return 0
				}
				if exp.Int64() > saturated/left {
					return saturated
				}
				return clamp(exp.Int64() * left)
			}
			right := instantiatedExpandedDegree(n.Right, variable)
			if right > left {
				return right
			}
			return left
		}
		right := instantiatedExpandedDegree(n.Right, variable)
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return clamp(left + right)
		}
		if right > left {
			return right
		}
		return left
	}
	return 0
}

// instantiatedPassDetails is the Details text of the sampled pass. It names the two fixed tuples
// and claims nothing beyond them: no "exactly" (an inner check may have passed by the real-axis
// numeric rescue of VerifyByDifferentiation), no "random" (the tuples are constants), and no
// lemma about independent parameter values (false without a degree bound).
const instantiatedPassDetails = "passed the exact differentiation check at 2 fixed parameter instantiations (primes 3, 5, 7, ... and 101, 59, 83, ...); a sampled check, not a proof: the full parametric symbolic verification was skipped to avoid multivariate-GCD blow-up"

// instantiatedFailDetails is the Details text of an instantiated check that did not pass.
const instantiatedFailDetails = "failed exact verification at a fixed parameter instantiation"

// instantiateParametersAndVerify runs the exact verification of verifyByParameterInstantiation
// with the given parameters replaced by primes, at two fixed tuples.
func instantiateParametersAndVerify(ea, ia ast.Expr, variable string, params []string) (*VerificationResult, bool) {
	// Two fixed tuples. Corresponding coordinates share no low-degree relation ((3,5) and (17,19)
	// both satisfy b-a=2), so the common structured errors (vanishing at a=b, a=0, a=1, c=ab) fail
	// a tuple. That is all two points buy: an error vanishing on the line through the two tuples
	// (49b-27a=164 for (a,b)) passes both, so a double pass is VerdictInstantiated, never Verified.
	primesTuple1 := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
	primesTuple2 := []int64{101, 59, 83, 43, 113, 71, 131, 89, 151, 107, 163, 127, 179, 139, 191, 149, 197, 157, 199, 167}

	runTuple := func(primes []int64) (ver *VerificationResult) {
		defer func() {
			if recover() != nil {
				ver = nil
			}
		}()
		if len(primes) < len(params) {
			return nil
		}
		substExpr := ea
		substIntegral := ia
		for i, name := range params {
			lit := ast.NewNumberLiteral(big.NewRat(primes[i], 1))
			substExpr = substituteSymbolAST(substExpr, name, lit)
			substIntegral = substituteSymbolAST(substIntegral, name, lit)
		}
		exprStr := formatExpr(substExpr)
		integralStr := formatExpr(substIntegral)
		// Instantiation makes the pair parameter-free, but a costly radical tower of the
		// VARIABLE (>=2 distinct radical bases, or a rational-function radicand) still blows
		// up the exact symbolic check even with numeric coefficients. Treat those tuples as
		// inconclusive rather than starting a verification that may not terminate.
		if se, e1 := parser.Parse(exprStr); len(e1) == 0 && se != nil {
			if si, e2 := parser.Parse(integralStr); len(e2) == 0 && si != nil {
				if costlyRadicalTowerAcross(variable, se, si) {
					return nil
				}
			}
		}
		// A parameter in an EXPONENT becomes a prime power of its base, and nested exponents multiply:
		// log(c*(d*(e+f*x)^p)^q) is instantiated as log(7*(11*(13+17*x)^29)^31), a polynomial of degree
		// 899 under a logarithm (16157 at the second tuple), and the exact check then expands it in the
		// rational-function arithmetic without bound (Ferratica-lj7jq: RUBI 3 row 521 passed
		// 5 GB within 30 s). CLAUDE.md section 7 override: an instantiated pair whose expanded degree in
		// the variable exceeds instantiatedDegreeLimit is inconclusive (the caller falls through exactly
		// as for a costly radical tower); it is never a verdict. The correct unbounded version would
		// differentiate without expanding the powers.
		if instantiatedExpandedDegree(substExpr, variable) > instantiatedDegreeLimit ||
			instantiatedExpandedDegree(substIntegral, variable) > instantiatedDegreeLimit {
			return nil
		}
		return VerifyByDifferentiation(exprStr, integralStr, variable)
	}

	var tupleResults [2]*VerificationResult
	for i, primes := range [][]int64{primesTuple1, primesTuple2} {
		ver := runTuple(primes)
		tupleResults[i] = ver
		if ver != nil && !ver.AcceptsUncertified() {
			// Inconclusive, not Refuted, even when the instantiated check was: an instantiated
			// symbolic check may itself be a false negative, and the callers' behavior on this
			// record is unchanged (Valid=false declines).
			return newInconclusive(nil, instantiatedFailDetails), true
		}
	}

	successes, sampled := 0, 0
	for _, ver := range tupleResults {
		// Both instantiations must CERTIFY or be a numeric sample: a skip or a route recomputation at an
		// instantiation is not a check of anything. An instantiation that passed only by the real-axis
		// finite difference of VerifyByDifferentiation's rescue (Ferratica-x3lna) is a sample, not
		// an exact check, so the pair cannot be reported as the exact two-tuple pass
		// (VerdictInstantiated); it still counts as a pass, as it did when that rescue was spelled
		// verified, and the pair is reported as the finite-difference sample it is (the weaker evidence
		// names the record; both are Sampled()).
		switch {
		case ver.Certifies():
			successes++
		case ver.NumericallyConsistent():
			successes++
			sampled++
		}
	}
	if successes == 2 && sampled > 0 {
		return newNumericallyConsistent("numerically consistent at 2 fixed parameter instantiations (at least one only by real-axis finite difference, not a certificate); full parametric symbolic verification skipped to avoid multivariate-GCD blow-up"), true
	}
	if successes == 2 {
		return newInstantiated(instantiatedPassDetails), true
	}
	return nil, false
}

type integrationExactCore struct {
	Result         *IntegrationResult
	Field          *DifferentialField
	Builder        *FieldBuilder
	FNum           *PolyOverField
	FDen           *PolyOverField
	Method         string
	Assumptions    []IntegrationAssumption
	Extensions     []FieldExtensionInfo
	Verification   *VerificationResult
	UsedHeuristics bool
	// Derivation is set when the request carries a step recorder (a steps-mode derivation run).
	Derivation *Derivation
}

// newServicePreExactTheoremSuccess builds the Success outcome of a service-level pre-exact theorem
// handler, or returns nil when the acceptance gate declines the candidate (the caller then falls
// through to the next route; a decline is "not handled", never a verdict).
//
// Acceptance gate (Ferratica-23vv). These handlers used to hard-code a Skipped Verification
// with Status Success and Verified=true, so nothing about the shipped string was ever examined.
// They run no symbolic check (it is what they avoid), so the independent refuter examines the string
// and only an allowlisted method ships, as a theorem certificate. details may start with
// "skipped:"; the record built by the gate never contains that spelling.
func newServicePreExactTheoremSuccess(opts *IntegrateOptions, expr, variable, formatted, method, reason, details string) *IntegrationOutcome {
	var work *integrationRouteWork
	if opts != nil {
		work = opts.routeWorkContext()
	}
	dec := acceptPreExactCandidate(preExactAcceptance{
		Work:           work,
		Method:         method,
		TheoremDetails: details,
		Expr:           expr,
		Formatted:      formatted,
		Variable:       variable,
	})
	if !dec.Accepted {
		return nil
	}
	ver := dec.Verification
	// Verified and Semantics follow the record (Ferratica-6mvdk): a reviewed theorem
	// certificate or a genuine check Certifies(); a pending-review record (step 4b) does not, and
	// the outcome is labelled elementary_pending_review although it ships exactly as before.
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: formatted,
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(ver),
		Certificate: &IntegrationCertificate{
			Engine:       "service-preexact-candidate",
			Method:       method,
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		UsedHeuristics: true,
	}
}

// IntegrateExpr integrates expr with respect to variable. Every route answers for the integrand
// as the pipeline rewrote it; the answer's square roots are then transported back to the
// integrand's own radicals (transportOutcomeRadicals, Ferratica-d0i8), so that a merged,
// split or extracted radical does not change the branch the answer denotes. When the
// function-algebra route below declines and the pre-8p61 pipeline instead merges a Kummer-
// dependent radical and integrates just one component, guardBranchBlindAnswer
// (radical_components.go, Ferratica-g1ha) blocks that answer if it is DECISIVELY refuted
// on a component the open CAD proves occurs on C, rather than shipping it silently.
func IntegrateExpr(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
	if opts == nil {
		opts = DefaultIntegrateOptions() // the same default every stage below substitutes for nil
	}
	// Trace result sections are printed once, for the FINAL outcome: a stage that printed its
	// candidate as found before a later verification rejected it mislabelled the trace
	// (Ferratica-0y53q.1). The outermost region is the request itself, opened before the
	// alias below so that the trace is titled and closed with the integrand as written.
	rich := richConsoleTracerFrom(tracers...)
	rich.beginResultDeferral(expr, variable)
	// A symbol of the request named like one of the integrator's own variables (z, z1, y1, t1,
	// c1, ...) is integrated under a fresh alias and renamed back (reserved_symbol_names.go,
	// Ferratica-nrent). The aliased request has no such name, so this recurses once.
	if aliasing, ok := newReservedSymbolAliasing(expr, variable, opts.Params); ok {
		aliasedOpts := *opts
		aliasedOpts.Params = aliasing.params
		aliasedOpts.eulerAlias = aliasing.eulerAlias()
		outcome, err := IntegrateExpr(aliasing.expr, aliasing.variable, &aliasedOpts, tracers...)
		outcome, err = aliasing.restoreOutcome(outcome, expr, variable), aliasing.restoreError(err)
		endIntegrationRequestTrace(rich, outcome, err)
		return outcome, err
	}
	// An integrand with a RootOf generator is integrated in its algebraic function field by the exact
	// core alone, and its answer is certified there (integrate_rootof.go, Ferratica-mjcof).
	if outcome, err, handled := integrateRootOfRequest(expr, variable, opts, tracers...); handled {
		if err == nil {
			outcome = vetoRefutedFinalOutcome(expr, variable, opts, outcome)
		}
		endIntegrationRequestTrace(rich, outcome, err)
		return outcome, err
	}
	// Numeric constants that depend on one another, log(4) beside log(2) or sqrt(8) beside sqrt(2), are related here, once
	// per request (Ferratica-k0sqv, dependent_numeric_constants.go): every route and the exact core read them as
	// independent, so two spellings of one pole became a division by zero.
	integrand := expr
	// Maple's Zeta(0, s, a) is the Hurwitz zeta(s, a) (maple_zeta_spelling.go): a spelling, read before any route.
	if hurwitz, ok := rewriteMapleZetaSpelling(integrand); ok {
		integrand = hurwitz
	}
	// ln(u) is log(u) (ln_spelling.go): the dilogarithm routes read only log.
	if logSpelled, ok := rewriteLnAsLog(integrand); ok {
		integrand = logSpelled
	}
	// sin(pi), cos(pi/4) and constants that are proved rational get their values (exact_integrand_constants.go,
	// Ferratica-55txl): read as free constants, they became divisors that are 0.
	if valued, ok := valuedIntegrandConstants(integrand, variable, opts.Params); ok {
		integrand = valued
	}
	if related, ok := relateIntegrandConstants(integrand, variable, opts.Params); ok {
		integrand = related
	}
	// (g^p)^n with an integer n is g^(p*n), exactly (integer_power_of_power.go). Only the request as the user wrote
	// it is rewritten: the images the routes build for their inner requests keep the spelling the route chose.
	if !opts.nestedWork && routeFramesOnStack(integrateExprPipelineFuncName) == 0 {
		// 0/0 and 0*(1/0) have no value anywhere, so there is nothing to integrate
		// (undefined_input.go, Ferratica-ptw84): the routes below cancel the zero numerator
		// first and would return a verified 0.
		if err := checkIntegrandTextDefined(integrand); err != nil {
			endIntegrationRequestTrace(rich, nil, err)
			return nil, err
		}
		if merged, ok := mergeIntegerPowersOfPowers(integrand); ok {
			integrand = merged
		}
		// N*D^(-k) is N/D^k (reciprocal_power_spelling.go): several routes read a quotient only from its "/". An inner
		// request is not the user's even when its route was entered outside the pipeline (a route called directly),
		// so the inner-request frame is checked as well.
		if routeFramesOnStack(innerOutcomeFuncName) == 0 {
			if quotient, ok := rewriteNegativePowersAsQuotients(integrand, variable); ok {
				integrand = quotient
			}
		}
	}
	outcome, err := integrateExprPipeline(integrand, variable, opts, tracers...)
	if outcome != nil && integrand != expr {
		outcome.Expr = expr
	}
	if err != nil {
		endIntegrationRequestTrace(rich, outcome, err)
		return outcome, err
	}
	// Refutation veto (refutation_veto.go, Ferratica-23vv): whatever route produced the
	// final answer -- exact core, heuristic cascade, fallback, component or binomial outcome -- a
	// confirmed principal-branch counterexample to the string about to be returned withholds it. The routes recorded
	// theirs against the rewritten integrand, which equals expr.
	if outcome != nil && integrand != expr {
		work := opts.routeWorkContext()
		if witness, refuted := work.refutationFor(integrand, strings.TrimSpace(outcome.Formatted)); refuted {
			work.recordRefutation(expr, strings.TrimSpace(outcome.Formatted), witness)
		}
	}
	outcome = vetoRefutedFinalOutcome(expr, variable, opts, outcome)
	// An answer to a hyperbolic integrand that the core's own check left without a certificate is checked
	// as printed (hyperbolic_answer_certificate.go, Ferratica-ouwe9).
	outcome = certifyHyperbolicAnswer(expr, variable, opts, outcome)
	// A pending-review answer written with a special function is checked by branch-aware complex AD, and
	// keeps a pending label that claims no elementary antiderivative when the check is inconclusive
	// (pending_special_function_answer.go, Ferratica-ksb37).
	outcome = certifyPendingSpecialFunctionAnswer(expr, variable, opts, outcome)
	// The exact core's residue-criterion proof for this integrand, when the request ends with no
	// antiderivative and no other verdict (residue_criterion_verdict.go, Ferratica-i4zj5).
	outcome = withRecordedResidueCriterionVerdict(expr, integrand, variable, opts, outcome)
	// A route whose recursive integration stopped at the limit declines like any other, so the request can
	// end without an answer and without the abort error. It did not finish its search (Ferratica-d15f4).
	if opts.integrationDeadlineExpired() && outcomeHasNoAntiderivative(outcome) && outcome.Status != IntegrationStatusNonElementary {
		endIntegrationRequestTrace(rich, nil, errIntegrationTimeLimit)
		return nil, errIntegrationTimeLimit
	}
	if outcome != nil && outcome.Variable == "" {
		// publicIntegrationText folds Ei pairs only when it knows the variable of integration.
		outcome.Variable = variable
	}
	endIntegrationRequestTrace(rich, outcome, nil)
	return outcome, nil
}

// endIntegrationRequestTrace closes the trace region IntegrateExpr opened, with the text the public
// APIs print for outcome. An error closes it with no answer.
func endIntegrationRequestTrace(rich *RichConsoleTracer, outcome *IntegrationOutcome, err error) {
	if err != nil || outcome == nil {
		rich.endResultDeferral("", "")
		return
	}
	if rich == nil {
		// Nothing to close, and every request (inner ones too) ends here, so the public text, whose
		// Shi/Chi fold parses the answer, is built only for a tracer.
		return
	}
	rich.noteRequestOutcome(outcome.Expr, integrationRouteSummary(outcome))
	rich.endResultDeferral(normalizeRedundantSymbolParens(normalizeKeptPatternResult(publicIntegrationText(outcome))), outcome.Semantics)
}

// integrationRouteSummary describes, from its certificate, the route that produced outcome. The
// console trace prints it when the route recorded no step of its own.
func integrationRouteSummary(outcome *IntegrationOutcome) []traceSummaryStep {
	if outcome == nil || outcome.Certificate == nil {
		return nil
	}
	cert := outcome.Certificate
	route := strings.TrimSpace(cert.Method)
	if engine := strings.TrimSpace(cert.Engine); engine != "" {
		if route == "" {
			route = engine
		} else {
			route = engine + " / " + route
		}
	}
	if route == "" {
		return nil
	}
	steps := []traceSummaryStep{{"Route", route + ". This route recorded no intermediate steps."}}
	if reason := strings.TrimSpace(cert.Reason); reason != "" {
		steps = append(steps, traceSummaryStep{"Reason", reason})
	}
	switch v := cert.Verification; {
	case v == nil:
		steps = append(steps, traceSummaryStep{"Verification", "No verification record."})
	case v.Unreviewed():
		steps = append(steps, traceSummaryStep{"Pending review", v.Details})
	case v.Certifies():
		title, line := verificationCertificateStep(v)
		steps = append(steps, traceSummaryStep{title, line})
	case v.IsSkipped():
		steps = append(steps, traceSummaryStep{"Skipped", v.Details})
	default:
		steps = append(steps, traceSummaryStep{"Failed", v.Details})
	}
	return steps
}

// hyperbolicExpFallbackIntegrate is IntegrateExpr as the hyperbolic-to-exponential fallback of
// integrateExprPipeline calls it. It is a variable, assigned in init (IntegrateExpr reaches this
// fallback, so a package-level initializer would be an initialization cycle), so that a test can hand the
// fallback an exponential-tower outcome that is certified, pending review, or merely shipped and watch the
// label of the hyperbolic outcome follow it (Ferratica-b6rkh).
var hyperbolicExpFallbackIntegrate func(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error)

func init() { hyperbolicExpFallbackIntegrate = IntegrateExpr }

func integrateExprPipeline(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
	// Bessel functions have no generator in the towers and no route below reads them (bessel_integrate.go).
	if outcome, err, handled := integrateBessel(expr, variable, opts, tracers...); handled {
		return outcome, err
	}
	// Radicals of bare parameter symbols (Ferratica-nsczg,
	// integrate_parameter_radical_reparam.go): a^(1/3) over Q(a) is the purely transcendental
	// field Q(a^(1/3)), and presenting it as an algebraic constant over Q(a) makes the residue
	// resultant swell without bound. Rewrite a = pi^3 first and integrate the isomorphic
	// presentation through this same pipeline; the rewritten integrand has no such radical, so
	// the recursive call does not come back here.
	if outcome, err, handled := integrateByReparametrizingParameterRadicals(expr, variable, opts, tracers...); handled {
		return outcome, err
	}
	// A parametric quadratic pole beside a radical (Ferratica-yy9f5,
	// integrate_parametric_quadratic_pole_split.go): over Q(params) the factor is irreducible and
	// the residues need a degree-4 extension, where the core declines and the Euler chart's
	// rational image never returned. Presented through one root of the factor the constant field
	// is purely transcendental and the poles are linear. The rewritten integrand has two linear
	// factors in place of the quadratic, so the recursive call does not come back for it; when
	// that presentation is not answered the pipeline continues with the original one.
	if outcome, handled := integrateBySplittingParametricQuadraticPole(expr, variable, opts, tracers...); handled {
		return outcome, nil
	}
	// exp(k*atanh(u)) is algebraic (integrate_exp_inverse_hyperbolic_tangent.go): rewrite the integrand
	// before any route builds a field over it, since the field builder refuses this exponential. The
	// rewritten integrand has no such exponential, so the recursive call does not come back here.
	if outcome, err, handled := integrateByRewritingExpOfInverseHyperbolicTangent(expr, variable, opts, tracers...); handled {
		// The same integrand as a rational function of one radical (integrate_exp_atanh_mobius_image.go), when the
		// two radicals of the rewrite hid it.
		if err != nil || outcomeHasNoAntiderivative(outcome) {
			if image, ok := expAtanhImageOutcome(expr, variable, opts, tracers...); ok {
				return image, nil
			}
			// Binomial power products in 2F1 / Appell F1 (integrate_bppf_power_product.go, RUBI batch 26).
			if product, ok := bppfReciprocalExpOutcome(expr, variable, outcome, opts, tracers...); ok {
				return product, nil
			}
		}
		return outcome, err
	}
	// A symbolic k is no algebraic rewrite, and has its own F1 image.
	if image, ok := expAtanhImageOutcome(expr, variable, opts, tracers...); ok {
		return image, nil
	}
	// exp(k*asech(u)), exp(k*acsch(u)) are algebraic too (integrate_exp_reciprocal_inverse_hyperbolic.go).
	if outcome, err, handled := integrateByRewritingExpOfReciprocalInverseHyperbolic(expr, variable, opts, tracers...); handled {
		return outcome, err
	}
	// R(x)*exp(g) and x^m*(a+b*log(c*W^q))^p with FIVE OR MORE free parameters, in Ei and the incomplete gamma
	// function (integrate_exp_gamma.go): the exact core and the pre-exact Ei route run for minutes on these
	// (the parameters multiply every cost), while the theorem answers in milliseconds and is accepted only by
	// the check against the original integrand. Fewer parameters keep the post-failure order below, so no
	// existing answer changes. This is a choice of which route runs first, not a verdict.
	if opts.AllowHeuristics {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := expGammaManyParametersOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// The same reason for one logarithm of a SYMBOLIC power of a Moebius function (integrate_log_chart.go).
		if outcome, ok := logChartManyParametersOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// Function-algebra components (Ferratica-8p61, radical_components.go): an
	// integrand whose own square roots are Kummer-DEPENDENT (e.g. sqrt(x)*sqrt(x+1) +
	// sqrt(x^2+x)) is not an element of one field, so no single branch choice is correct
	// everywhere -- radical_branch_transport.go's independence check declines it outright.
	// Handle it here, before anything else builds a compositum over the dependent
	// radicals, by splitting into the components of the function algebra and combining
	// their antiderivatives with the components' indicator functions (Schultz §7 Lemma
	// 7.4). When there is nothing dependent to split (the overwhelming majority of calls),
	// this returns handled=false immediately and the existing pipeline runs unchanged.
	if componentOutcome, handled := integrateOverRadicalComponents(expr, variable, opts, tracers...); handled {
		return componentOutcome, nil
	}
	// The same for a square c*Q^2 with numeric radicals in its coefficients, which that route cannot read
	// (Ferratica-g9bqr, radical_components_numeric_constants.go).
	if componentOutcome, handled := integrateOverComponentsWithNumericRadicals(expr, variable, opts, tracers...); handled {
		return componentOutcome, nil
	}
	// Reciprocal radicals that are not rational (Ferratica-k0co7, radical_reciprocal_sign.go):
	// sqrt(cot x) beside sqrt(tan x), or sqrt(1/Z) beside sqrt(Z) for a non-rational Z, are
	// Kummer-dependent in a way the function-algebra route above cannot represent, and the
	// presentation sqrt(1/Z) -> 1/sqrt(Z) would merge them into a function wrong wherever Z < 0.
	// The sign eps = sqrt(W)*sqrt(Z) between them is a locally constant +-1: integrate with eps a
	// constant parameter and put it back.
	if signOutcome, handled := integrateOverReciprocalRadicalSign(expr, variable, opts, tracers...); handled {
		return signOutcome, nil
	}
	// A polynomial in sin and cos of linear arguments with a constant factor, or of multiples of x that are far apart
	// (integrate_trig_polynomial_precore.go).
	if opts.AllowHeuristics {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := trigPolynomialPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	if opts.AllowHeuristics && sfbpRunsBeforeCore(expr, variable) {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		// (A + B*asech(u)) or (A + B*acsch(u)) by parts for a cofactor B that is not rational in x
		// (integrate_bppf_theta_substitution.go, RUBI batch 26 family D). First: the route below reaches the
		// same algebraic remainder through one image after another, each a run of the exact core.
		if byParts, ok := bppfThetaByPartsPreCoreOutcome(expr, variable, opts, user); ok {
			return byParts, nil
		}
		if byParts, ok := specialFunctionByPartsFallbackOutcome(expr, variable, nil, opts, user); ok {
			return byParts, nil
		}
	}
	if opts.AllowHeuristics {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		// Check a visible product derivative in the original functions before the tower
		// separates hyperbolic calls from calls nested inside radicals and primitives.
		if product, ok := hyperbolicProductDerivativeOutcome(expr, variable, opts); ok {
			return product, nil
		}
		// x^M*F(A + B*log(c*x^n)) for F in Ei, Si, Ci, Shi, Chi, Gamma(p, .), S, C with (M+1)/n != 0: the logarithmic
		// chart and by parts, where the core grinds for minutes (integrate_log_argument_special.go, RUBI batch 18).
		if outcome, ok := logArgumentSpecialPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// A product of exponentials (exp(u), F^u, cosh(u)+-sinh(u)) under a power with a parameter in its exponent:
		// f/k with k = D(f)/f constant, in the integrand's own principal powers, before the core reads (e^u)^n as
		// exp(n*u), which is wrong off the strip |Im u| <= pi and is withheld by the final veto
		// (integrate_exponential_power_product.go, Ferratica-69lb9). A leaf, and a parse for the rest.
		if outcome, ok := exponentialPowerProductPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// A power with a parameter in its exponent times exponentials of affine arguments, in incomplete Gamma
		// functions (integrate_symbolic_power_exponential.go, Ferratica-88iku). A leaf, and a parse
		// and a shape test for everything else.
		if outcome, ok := symbolicPowerExponentialPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// A non-integer power of c + d*x times Gamma(k, u) of a positive integer order: t = c + d*x
		// (integrate_gamma_affine_power_base.go, RUBI batch 18). After the pre-core by-parts route and the route
		// above, which keep the rows they answer (order 1).
		if outcome, ok := gammaAffinePowerBasePreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// w = W(c*x^n) when an exponent of x holds a parameter, which the core cannot read
		// (integrate_lambert_w_substitution.go, RUBI batch 18 8.9).
		if outcome, ok := lambertWPowerChartPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// Squares of asinh/acosh (or a non-integer power of an affine form) in hypergeometric series, before the
		// exact core's algebraic tower (integrate_inverse_hyperbolic_series.go, RUBI batch 25 7.1, 7.2).
		if outcome, ok := inverseHyperbolicSeriesPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// (a+b*asinh(c*x))*log(W)/sqrt(1+c^2*x^2) and relatives: by parts, the remainder as its own request
		// (integrate_inverse_hyperbolic_log_by_parts.go, RUBI batch 25 7.1.5, 7.2.5).
		if outcome, ok := inverseHyperbolicLogByPartsPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// An inverse hyperbolic call with a conjugate radical pair over Q(i): the theta-image is a real rational
	// function of sinh and cosh, while the exact core reads the call as a primitive over Q(i)(params) and grinds
	// in its log part for minutes (integrate_inverse_hyperbolic_substitution.go).
	if outcome, ok := inverseHyperbolicImaginaryPreCoreOutcome(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// A half-integer power of a +- i*a*sinh(u): the collapse to a radical-free image before the pre-exact
	// walk grinds on it (integrate_hyperbolic_radical_collapse.go, RUBI batch 25).
	{
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := hyperbolicRadicalCollapsePreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// A bare odd half-integer power of sinh, cosh, sech or csch of an affine argument is an elliptic integral and has
	// no elementary antiderivative, so the rotation may run before the core and the post-failure chain, which spend
	// minutes on sech(a+b*x)^(5/2) before the same rotation answers it in seconds
	// (integrate_hyperbolic_circular_rotation.go, RUBI batch 25 round 2).
	{
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := hyperbolicRotationPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// c*R(tanh,coth,sech)*(alpha+beta*sech u)^(k/2), generic alpha, beta: Legendre by the same rotation
		// (integrate_hyperbolic_mobius_precore.go, RUBI 6.5.2).
		if outcome, ok := hyperbolicMobiusPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// R(x)*prod (a_i+b_i*x)^(k_i/2), three radicals with symbolic coefficients: the genus-1 Legendre reduction before the
		// exact core, only where it cannot preempt an elementary antiderivative (integrate_linrad_elliptic_precore.go).
		if outcome, ok := linearRadicalEllipticPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// Powers of b*coth(u)^m and coth(u) (or tanh) with a non-integer total exponent: t = coth(u) and one 2F1, where the
	// core's resultant over two exponential towers fails with an error (integrate_hyperbolic_symbolic_power_2f1.go,
	// RUBI batch 25 6.4).
	{
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := hyperbolicSymbolicPower2F1PreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// (d+e*w)/(a+b*w+c*w^2) with w = sinh or cosh over symbolic coefficients: the core's log part over the quartic
	// in exp(x) does not return, and partial fractions over the quadratic's roots are immediate
	// (integrate_hyperbolic_quadratic_quotient.go).
	if outcome, ok := hyperbolicQuadraticQuotientPreCoreOutcome(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// A rational cofactor times a power of A + B*log(G) with symbolic exponents inside G: one integration by parts
	// with the logarithm kept intact, where the core builds a tower of exponentials over every parameter for 20 s and
	// prints its branch bookkeeping (integrate_log_power_by_parts.go).
	if outcome, ok := logPowerByPartsPreCoreOutcome(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// A high-degree quotient of hyperbolic calls of one affine argument, whose only parameters are in that argument:
	// the chain rule leaves them out of the field (integrate_hyperbolic_affine_compression.go).
	if outcome, ok := hyperbolicAffineCompressionPreCoreOutcome(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// An inverse hyperbolic call of c*x over an odd power of d + e*x^2, by parts with the remainder in t = x^2 before
	// the core, which reads the call as a primitive and grinds on the same remainder for minutes in x
	// (integrate_inverse_hyperbolic_by_parts.go).
	if opts.AllowHeuristics {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := inverseHyperbolicByPartsPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	var outcome *IntegrationOutcome
	var err error
	var triedLogPolylog bool
	// Only a request whose own routes run: a nested request has no post-failure chain to answer it.
	if opts.AllowHeuristics && !opts.nestedWork && (sfbpSkipsCore(expr, variable) || hcpSkipsCore(expr, variable)) {
		outcome = sfbpCoreSkippedOutcome(expr, variable)
	} else {
		outcome, err = integrateExprBeforeTransport(expr, variable, opts, &triedLogPolylog, tracers...)
		// erfi, Shi, Chi and E_n(z) have no generator in the core's towers: its conversion error is "not
		// handled", not an error of the request (integrate_sfh_route.go, RUBI batch 26).
		if sfhCoreCannotRead(expr, err) {
			outcome, err = sfhCoreUnreadOutcome(expr, variable), nil
		}
		// exp of a rational multiple of 2i times an arctangent or tangent angle is algebraic over the tower and the
		// core declined to adjoin it: "not handled", not an error of the request (exp_imaginary_angle.go,
		// Ferratica-j41ys).
		if err != nil && errors.Is(err, errImaginaryAngleAlgebraicExp) {
			outcome, err = imaginaryAngleCoreDeclinedOutcome(expr, variable), nil
		}
	}
	if err == nil {
		transportOutcomeRadicals(outcome, expr, variable)
	}
	// An inverse sine whose hidden radical the transport could not repair is withheld if the real axis refutes it.
	outcome = guardBranchUnsafeInverseSineAnswer(expr, variable, outcome, err)
	// Never ship a branch-blind answer (Ferratica-g1ha, radical_components.go): the
	// function-algebra route above already declined for this expr, so if the pre-8p61 pipeline's
	// answer came from merging a Kummer-dependent radical and integrating only one component, and
	// the branch-aware verifier DECISIVELY refutes it on a component that occurs on C, replace it
	// with an Unsupported outcome rather than silently shipping a formula wrong on that region.
	outcome = guardBranchBlindAnswer(expr, variable, outcome, err)
	outcome = guardSignBlindAnswer(expr, variable, opts, outcome, err)
	// The same for reciprocal radicals the function-algebra split cannot represent (sqrt(cot x) beside
	// sqrt(tan x)): a merged answer is withheld when it is wrong at real x (radical_reciprocal_sign.go).
	outcome = guardReciprocalRadicalPairAnswer(expr, variable, outcome, err)
	// The exact core answers a Chebyshev binomial whose radicand has an x-denominator, (2+3/x^4)^(1/4), since
	// it changes the generator of such radicands (algebraic/radical_exponent_normalize.go), but its sqrt/log
	// display form is not re-verified and ships unsupported. The Chebyshev substitution used to decide these
	// after the core's decline: it also runs on an answer that is still unverified here, after the root-sum
	// transport, and replaces it only with a verified one (integrate_symbolic_chebyshev_binomial.go,
	// Ferratica-wo3yb). After the transport, so that the transported root sums of sqrt(a+b/x) and its
	// family stay as they were (TestTransportRootSumWithDeclaredParameters).
	if err == nil && outcomeIsUnverifiedAnswer(outcome) {
		if cheb, ok := integrateSymbolicChebyshevBinomialAfterCoreDecline(expr, variable, opts, tracers); ok &&
			cheb.Certificate != nil && cheb.Certificate.Verified {
			outcome = cheb
		}
	}
	// Veto a refuted main-pipeline answer BEFORE the fallbacks below run, so that a withheld
	// answer is "no answer" to them and the binomial-component and AppellF1 fallbacks still get
	// their chance (Ferratica-23vv). IntegrateExpr vetoes again on whatever they return.
	if err == nil {
		outcome = vetoRefutedFinalOutcome(expr, variable, opts, outcome)
		// sinh(x)*erf(cosh(x)): the by-parts answer in the integrand's calls for the core's in exponentials.
		if written, ok := specialAnswerInWrittenCalls(expr, variable, outcome, opts, tracers); ok {
			return written, nil
		}
	}
	// Binomial function-algebra components (Ferratica-gc1u, binomial_components.go): a
	// FALLBACK, tried only once the normal path has already failed or come back short of
	// Success -- an integrand whose defining binomial y^n - R is reducible, or irreducible but
	// not ABSOLUTELY irreducible, over K = Q(params) (Trager thesis Ch.3 Theorem 3.4 / Section
	// 3.3 Theorem 3.6) needs the algebra split into components before Trager's algorithm can run
	// correctly on any of them. Trying this only on failure, after the normal path, leaves every
	// currently successful answer completely untouched.
	if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
		if binomialOutcome, handled := integrateOverBinomialComponents(expr, variable, opts, tracers...); handled {
			return binomialOutcome, nil
		}
	}
	// Appell F1 for C*x^m*(A1+B1*x^n)^p*(A2+B2*x^n)^q (Ferratica-swnq,
	// integrate_binomial_hypergeometric.go): a POST-FAILURE fallback only. Unlike the
	// single-binomial case there is no Chebyshev-type criterion here, and elementary members of the
	// family exist and are found by the earlier routes (e.g. 1/((a+b*x^3)^(1/3)*(c+d*x^3)) and
	// x*(a+b*x^3)^(1/3)/(c+d*x^3): the substitution t = x/(a+b*x^n)^(1/n) rationalizes whenever
	// (m+1)/n+p+q is an integer), so a special-function answer must never preempt them. The
	// result is a certified special-function antiderivative, NOT a non-elementarity proof. A
	// cooperative time-limit abort is not a failure to search, so it is never rescued here.
	//
	// The trigger is "no formula at all", NOT Status != Success: an elementary answer whose
	// algebraic verification was skipped comes back with Status "unsupported" and must be kept
	// (arcsin(x) for 1/(sqrt(1+x)*sqrt(1-x)); the RootSum for 1/((1-x^2)^(1/3)*(3+x^2))).
	//
	// Every route of this chain returns UsedHeuristics = true, so none runs when the caller
	// disallowed heuristics: the exact-only mode keeps the exact core's status, as the pre-exact
	// walk (tryStructuredPreExactOutcome) already does, and its nested callers
	// (integrateStringWithStructuralWorkExact) exclude these fallbacks by design. The f3afbf6bd
	// partial-fractions route had begun answering sin(x)/x here with heuristics off
	// (Ferratica-cc1q7).
	if opts.AllowHeuristics && ((err != nil && !errors.Is(err, errIntegrationTimeLimit)) || (err == nil && outcomeHasNoAntiderivative(outcome))) {
		if !opts.integrationDeadlineExpired() {
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			// By parts over a named special function of the variable (integrate_special_function_by_parts.go,
			// RUBI batch 18). First, because no other route of this chain reads these calls.
			if byParts, ok := specialFunctionByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byParts, nil
			}
			// kappa*Gamma(u)^p*psi(u)*D(u) by the chain rule, Factorial(z) = Gamma(1+z)
			// (integrate_gamma_power_chain_rule.go, RUBI batch 18).
			if gammaPower, ok := gammaPowerChainRuleFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return gammaPower, nil
			}
			// R(x) times a polynomial in logarithm symbols, in logarithms and polylogarithms
			// (integrate_log_polylog.go, RUBI batch 22).
			if !triedLogPolylog {
				if logPoly, ok := logPolylogFallbackOutcome(expr, variable, outcome, opts, user); ok {
					return logPoly, nil
				}
			}
			// An integrand linear in polylog(s, u), along the order ladder (integrate_polylog_ladder.go, RUBI batch 26).
			if ladder, ok := polylogLadderFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return ladder, nil
			}
			// w = W(u) for one call of the Lambert W function (integrate_lambert_w_substitution.go, RUBI batch 18).
			if lambert, ok := lambertWSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return lambert, nil
			}
			// theta = asech(u), acsch(u): a polynomial in theta times a rational function of exp(theta), in
			// polylogarithms (integrate_bppf_theta_substitution.go, RUBI batch 26 family D).
			if theta, ok := bppfThetaSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return theta, nil
			}
			// exp(k*asec(c*x)), exp(k*acsc(c*x)) times a power of x: E = exp(i*theta), 2F1 in E^2
			// (integrate_circular_exp_substitution.go, RUBI batch 25 5.5, 5.6).
			if circExp, ok := bppfCircularExpFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return circExp, nil
			}
			// Two linear radicals in sin u (the quartic y^2 = (1-t^2) x1 x2) to Legendre form
			// (integrate_trig_elliptic_tworad.go, RUBI batch 22 round 3 family H). Outermost request only. Before the one-radical route, whose
			// mode search spends seconds declining two radicals.
			if twoRad, ok := trigEllipticTwoRadicalFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return twoRad, nil
			}
			// One radical of a Mobius function of cos u / sin u (sqrt(a+b*sec u), through the rotation sqrt(a+b*sech u)),
			// shifted and split into the two-radical quartic (integrate_trig_elliptic_mobius.go, RUBI 6.5.2).
			if mobius, ok := trigEllipticMobiusFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return mobius, nil
			}
			// Trigonometric integrands with one square root of a linear form, reduced to elliptic F, E, Pi
			// (integrate_trig_elliptic.go, RUBI batch 22).
			if elliptic, ok := trigEllipticFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return elliptic, nil
			}
			// p*cos(A) + q*sin(A) = R*sin(A + phi0), then the same reduction (integrate_trig_phase_shift.go, round 3 I3).
			if shifted, ok := trigPhaseShiftFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return shifted, nil
			}
			// Half-integer powers of a + R*cosh(w) by Legendre E, F, and x times a hyperbolic radical by parts
			// (integrate_hyperbolic_cosh_power.go, RUBI batch 25 6.7).
			if hcp, ok := hyperbolicCoshPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return hcp, nil
			}
			// x^k times a trigonometric radical by parts down to degree 0, the elliptic parts cancelling within a sum
			// (integrate_trig_radical_by_parts.go, RUBI batch 22 round 4 family M3). Outermost request only.
			if byPartsTrig, ok := trigRadicalByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byPartsTrig, nil
			}
			// A rational function times a square root of a rational quartic in x, to Legendre F, E, Pi with the roots in
			// radicals (integrate_quartic_elliptic_b20.go, RUBI batch 20). Outermost request only.
			if quartic, ok := quarticEllipticFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quartic, nil
			}
			// Unspecified functions f(x), Derivative(n)(f)(x) (integrate_abstract_function.go, RUBI batch 18).
			if abstractAnswer, ok := abstractFunctionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return abstractAnswer, nil
			}
			// A special function's hypergeometric series integrated termwise, Gaussian products and squares
			// (integrate_sfh_termwise.go, RUBI batch 26 family B). After by parts, which keeps its closed forms.
			if termwise, ok := specialFunctionHypergeometricFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return termwise, nil
			}
			// arctan/arccot of rational arguments times a rational function: the log-polylog reduction in x first,
			// whose letters are read in seconds where the theta image's partial fractions over four parameters
			// grind for minutes (inverse_hyperbolic_log_polylog.go, RUBI batch 25). Not repeated below.
			circularRationalFirst := ihlpCircularRationalFirst(expr, variable)
			if circularRationalFirst {
				if invLog, ok := inverseHyperbolicLogPolylogFallbackOutcome(expr, variable, outcome, opts, user); ok {
					return invLog, nil
				}
			}
			// One inverse call times a rational cofactor with two or more coprime denominator factors: its full
			// partial fractions piece by piece, before the theta image of the whole cofactor
			// (integrate_inverse_call_partial_fractions.go, RUBI batch 25 5.3.2, 7.2).
			if invPF, ok := inverseCallPartialFractionsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invPF, nil
			}
			// An inverse function of an algebraic argument that is a simpler function plus a constant, read from
			// its derivative (integrate_inverse_call_derivative_reduction.go, RUBI batch 25 5.3.5).
			if invRed, ok := inverseCallDerivativeReductionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invRed, nil
			}
			// theta = F(u) for one inverse circular call of an affine argument
			// (integrate_inverse_trig_substitution.go, Ferratica-egnyy).
			if invTrig, ok := inverseTrigSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invTrig, nil
			}
			// asec/acsc beside a half-integer power of d+e*x: by parts with the elliptic chart, before the route
			// below, whose exact-core remainder grinds on the parametric genus-1 integral
			// (integrate_bppf_theta_substitution.go, RUBI batch 25 5.5, 5.6).
			if circLin, ok := bppfCircularLinearRadicalFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return circLin, nil
			}
			// arcsec/arccsc of an affine u by parts, the remainder integrated over sqrt(u^2-1) and
			// transported to u*sqrt(1-1/u^2) (integrate_inverse_secant_by_parts.go, Ferratica-egnyy).
			if bySec, ok := inverseSecantByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return bySec, nil
			}
			// arctan/arccot of tan/cot of an affine u: s*u plus a locally constant unit
			// (integrate_inverse_of_trig.go, Ferratica-egnyy).
			if invOfTrig, ok := inverseOfTrigFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invOfTrig, nil
			}
			// A fractional power of x inside an inverse function: x = s^D, the image through the full pipeline
			// (integrate_variable_root_substitution.go).
			if rooted, ok := variableRootSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return rooted, nil
			}
			// The log-polylog reduction with atanh/acoth calls as symbols (inverse_hyperbolic_log_polylog.go,
			// RUBI batch 26 family C). After the inverse-function substitution routes above: they find
			// ELEMENTARY answers (x^2*(a+b*atanh(c*x^(3/2)))^2 through t = sqrt(x)) that this route's
			// polylogarithm form must not preempt.
			if !circularRationalFirst {
				if invLog, ok := inverseHyperbolicLogPolylogFallbackOutcome(expr, variable, outcome, opts, user); ok {
					return invLog, nil
				}
			}
			// arctan/arccot by parts when a non-integer power of x keeps the theta substitution and the
			// log-polylog reduction out (integrate_inverse_circular_by_parts.go, RUBI batch 25).
			if byPartsCirc, ok := inverseTangentByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byPartsCirc, nil
			}
			// x^m-like powers of an affine form times asinh/acosh (squares, radical factors), termwise in
			// hypergeometric series (integrate_inverse_hyperbolic_series.go, RUBI batch 25 7.1, 7.2). After the
			// inverse-function routes above, whose 2F1 / F1 / elementary forms it would otherwise replace.
			if invSeries, ok := inverseHyperbolicSeriesFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invSeries, nil
			}
			// (a+b*x)^(n/2) times exp, sinh or cosh of an affine form, in erf and erfi
			// (integrate_affine_half_power_exp.go).
			if halfPower, ok := affineHalfPowerExpFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return halfPower, nil
			}
			// Hyperbolic/exp calls of multiples of one affine u as a sum of exp carriers
			// (integrate_exp_carrier_split.go, Ferratica-egnyy).
			if split, ok := expCarrierSplitFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return split, nil
			}
			// A rational function of hyperbolic calls of one affine u through E = exp(u)
			// (integrate_hyperbolic_exp_substitution.go, Ferratica-egnyy).
			if hypExp, ok := hyperbolicExpSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return hypExp, nil
			}
			// F^(c*(a+b*x)) times integer powers of one hyperbolic argument, symbolic exponent, in 2F1 through t = exp(u)
			// (integrate_hyperbolic_exp_carrier_binomial.go, RUBI batch 25 round 2). Before the exp-power substitution,
			// whose Appell F1 form would otherwise replace the 2F1 of RUBI's reference answers.
			if carrier, ok := hyperbolicExpCarrierBinomialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return carrier, nil
			}
			// A product of exponentials under numeric non-integer powers, (cosh(2*x)+sinh(2*x))^(1/3): f/k in the
			// integrand's own powers (integrate_exponential_power_product.go, Ferratica-69lb9). After every
			// route above, which keep the numeric powers they answer; before the substitution below, whose
			// s^p -> exp(p*u) back substitution is wrong off the strip |Im u| <= pi for these.
			if epp, ok := exponentialPowerProductFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return epp, nil
			}
			// Other exponentials beside the hyperbolic calls of u: s = exp(u), symbolic powers s^r
			// (integrate_hyperbolic_exp_power_substitution.go, RUBI batch 25 6.7).
			if hepSub, ok := hyperbolicExpPowerSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return hepSub, nil
			}
			// P(x)*(b*tanh(u))^(n/2): w = sqrt(b*tanh(u)) (integrate_hyperbolic_tanh_power_substitution.go, RUBI batch 25 6.3).
			if tanhSub, ok := hyperbolicTanhPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tanhSub, nil
			}
			// cosh(u)*sinh(u) = sinh(2u)/2 (integrate_hyperbolic_double_angle.go, RUBI batch 25 6.7).
			if dbl, ok := hyperbolicDoubleAngleFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return dbl, nil
			}
			// sqrt(a +- i*a*sinh(u)) = kappa*(cosh(u/2) +- i*sinh(u/2)), kappa locally constant
			// (integrate_hyperbolic_radical_collapse.go, Ferratica-egnyy).
			if collapsed, ok := hyperbolicRadicalCollapseFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return collapsed, nil
			}
			// An integrand rational in i: real and imaginary parts by the conjugate, each i-free
			// (integrate_imaginary_unit_conjugate_split.go, Ferratica-egnyy).
			if conj, ok := imaginaryUnitConjugateSplitFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return conj, nil
			}
			// A rational function of sinh(u), cosh(u): A(S) + C*B(S), t = sinh(u) for the odd part and
			// t = tanh(u/2) for the even part (integrate_hyperbolic_parity_substitution.go, Ferratica-egnyy).
			if parity, ok := hyperbolicParityFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return parity, nil
			}
			// x^m times hyperbolic radicals by repeated parts (integrate_monomial_cofactor_ibp.go,
			// Ferratica-egnyy): the pre-exact route covers circular trig only.
			if parts, ok := monomialCofactorHyperbolicFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return parts, nil
			}
			// The linear-radical pullback with the radicand's constant term written as s^n, so the image
			// denominator splits (integrate_linear_radical_offset_root.go, Ferratica-egnyy).
			if offsetRoot, ok := linearRadicalOffsetRootFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return offsetRoot, nil
			}
			// Trig products of linear arguments (integrate_trig_product_linearization.go,
			// Ferratica-3pgle): linearized exactly and integrated term by term.
			if linear, ok := trigProductLinearizationFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return linear, nil
			}
			// Trig of imaginary multiples of log(x) (integrate_trig_imaginary_log.go): Euler's
			// formula with w = exp(i*theta) = K*x^(-q), K locally constant.
			if imagLog, ok := trigImaginaryLogFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return imagLog, nil
			}
			// Trig radicals whose product is a perfect square up to cos^2 (integrate_trig_radical_square_collapse.go).
			if collapsed, ok := trigRadicalSquareCollapseFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return collapsed, nil
			}
			// Trig times a rational cofactor with two simple poles (integrate_trig_rational_partial_fractions.go).
			if split, ok := trigRationalPartialFractionsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return split, nil
			}
			// Trig of a Moebius argument or its square root (integrate_trig_mobius_argument.go).
			if mobius, ok := trigMobiusArgumentFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return mobius, nil
			}
			// Odd-parity kappa charts with merged square roots (integrate_trig_odd_parity_chain.go).
			if mergedChart, ok := trigOddParityMergedFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return mergedChart, nil
			}
			// tan/cot of a + b*log(x) to a non-integer power (integrate_trig_log_power.go).
			if logPower, ok := trigLogPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logPower, nil
			}
			// (k x)^q times powers of trig functions of theta with theta' = beta/x, in U = exp(2*i*theta)
			// (integrate_trig_log_chart.go, RUBI batch 24 4.7.4).
			if logChart, ok := trigLogChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logChart, nil
			}
			// A sum of Gaussian modes t^n*exp(A*t^2 + B*t + C), with sinh, cosh and constant-base powers of a
			// quadratic written in exponentials, in erf/erfi (integrate_gaussian_mode_sum.go, RUBI batch 16,
			// Ferratica-hoebr). A leaf route: it makes no inner request, and it also answers the
			// s-images of the radical substitutions.
			if gaussian, ok := gaussianModeSumFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return gaussian, nil
			}
			// Polynomial in x times a rational function of one exponential, and logarithms of such
			// functions, in polylogarithms (integrate_exp_polylog.go, RUBI batch 22). Before the trig by-parts
			// route: its nested requests run for minutes on x^m/sqrt(a+a*cos(c+d*x)) and x^3/(a+b*cos(x)).
			if expPoly, ok := expPolylogFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return expPoly, nil
			}
			// The imaginary-unit conjugate split again, with the factors cos(u)^2 + sin(u)^2 = 1 of its conjugate
			// denominator divided out (integrate_imaginary_unit_conjugate_split.go, Ferratica-4ghr4). After
			// exp-polylog, which answers several theta-images this route also reaches, in forms a third as long;
			// before trig by-parts, whose nested requests spend 30 s on the theta-image of arctan(x)/(x^3*(1+i*x)).
			if unitMod, ok := imaginaryUnitConjugateSplitUnitModulusFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return unitMod, nil
			}
			// Polynomial in x times atanh/acoth of a rational function of one exponential, by parts into the
			// same polylogarithm ladder (inverse_hyperbolic_exp_polylog.go, RUBI batch 26 family C).
			if invHyp, ok := inverseHyperbolicExpPolylogFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invHyp, nil
			}
			// (e+f*x)^m times a power of an inverse function of its own function, w = atanh(tanh(a+b*x)) with
			// D w constant, in 2F1 (inverse_composition_affine_power.go, RUBI batch 26 family C).
			if invComp, ok := inverseCompositionAffinePowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invComp, nil
			}
			// Integration by parts for polynomial factors and squared denominators (integrate_trig_by_parts.go).
			if parts, ok := trigByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return parts, nil
			}
			// x^M times integer powers of hyperbolic calls of an affine function of log(c*x^n): the chart w = log(c*x^n)
			// into the exponential-carrier image (integrate_hyperbolic_log_power_chart.go). Before derivative divides, whose
			// substituted request answers in Appell F1 where this chart gives the 2F1 of RUBI's reference answers.
			if logPower, ok := hyperbolicLogPowerChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logPower, nil
			}
			// x^M times erf, erfc or erfi of an affine function of log(c*x^n), by the same chart
			// (integrate_error_function_log_power_chart.go, RUBI 8.1).
			if erfLog, ok := errorFunctionLogPowerChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return erfLog, nil
			}
			// u = g(x) when f/g' depends on x only through g (integrate_derivative_divides.go).
			if substituted, ok := derivativeDividesFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return substituted, nil
			}
			// U = x^n for a symbolic n: (k x)^(j n - 1) F(x^n), which derivative-divides cannot simplify
			// (integrate_symbolic_power_substitution.go, RUBI batch 24).
			if powerSub, ok := symbolicPowerSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return powerSub, nil
			}
			// (e*x)^m*(a+b*arctan(c*x^k)) by parts into a Gauss 2F1 (inverse_trig_power_by_parts.go), and
			// arctan(g) = -i*atanh(i*g) through the atanh log-polylog machinery (inverse_trig_atanh_rewrite.go),
			// RUBI batch 24 5.3. Late in the chain: every route above that answers an arctan integrand keeps it.
			if arcParts, ok := inverseTrigPowerByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return arcParts, nil
			}
			// P*w(a + c*x^k) for w = arctan, arccot, arctanh, arccoth and any k free of x, by parts into two 2F1
			// over the roots of 1 + eps*g^2 (inverse_trig_affine_power_by_parts.go); after the route above, whose
			// a = 0, integer-k answers it keeps.
			if affineParts, ok := inverseTrigAffinePowerByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return affineParts, nil
			}
			if atanRewrite, ok := arctanAtanhRewriteFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return atanRewrite, nil
			}
			// G*B^r with y*B^r an antiderivative, y solving a Risch DE (integrate_radical_exact_rde.go).
			if exact, ok := radicalExactRDEFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return exact, nil
			}
			// h*sqrt(A)*sqrt(B)^(+-1) integrated as h*sqrt(A*B^(+-1)) and transported back
			// (integrate_merged_square_root_transport.go).
			if merged, ok := mergedSquareRootTransportFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return merged, nil
			}
			// R(x)*exp(A + k*u^n) and x^m*(a + b*log(c*W^q))^p in Ei and the incomplete gamma function
			// (integrate_exp_gamma.go, integrate_log_gamma.go): theorem-backed, accepted only by the check against
			// the original integrand. LAST of the special-function routes, so no existing answer changes. Never over a PROVED non-elementary verdict (outcomeProvesNonElementary): a
			// special-function answer is not a disproof of that verdict, and its tests keep the verdict text.
			// A proof by the logarithmic mixed case does not block it (outcomeProofBlocksSpecialAnswers).
			if !outcomeProofBlocksSpecialAnswers(outcome) {
				if gamma, ok := expGammaFallbackOutcome(expr, variable, opts, user); ok {
					return gamma, nil
				}
			}
			// A non-integer power of an affine function times exponentials of affine arguments (exp, sinh, cosh,
			// sin, cos and their products), in incomplete Gamma functions (integrate_symbolic_power_exponential.go,
			// Ferratica-88iku). A leaf route, after the Gaussian and exp-Gamma routes, whose erf answers
			// for half-integer powers it must not replace; a parameter in the exponent is answered before the core.
			if power, ok := symbolicPowerExponentialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return power, nil
			}
			// P*W(x^n), P a power-monomial and W a sum of exponentials of one power x^n, in incomplete Gamma
			// (integrate_monomial_power_exponential.go, Ferratica-496b9). A leaf route, after 88iku.
			if monomial, ok := monomialPowerExponentialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return monomial, nil
			}
			// F^g with F free of x as exp(g*log(F)) (integrate_constant_base_rewrite.go).
			if based, ok := constantBaseFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return based, nil
			}
			// F^(A+B*log U) as F^A*U^(B*log F), integrated as a power (integrate_maxima_b21_exp_log_power.go,
			// RUBI batch 21). Outermost request only.
			if logPow, ok := expLogPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logPow, nil
			}
			if special, ok := appellF1FallbackOutcome(expr, variable, outcome, opts, user); ok {
				return special, nil
			}
			// W*(A+B*log(c*base^p)) by parts, W a power of a linear form (integrate_log_power_by_parts.go).
			if logParts, ok := logPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logParts, nil
			}
			// K*x^m*(d+e*x^n)^p*(A+B*W(c*x)) with (m+1)+n*(p+1) = 0: by parts against the exact
			// antiderivative of the binomial product, the remainder in Appell F1
			// (integrate_appell_by_parts.go, Ferratica-b15). After the plain F1 fallback so
			// that it never preempts an answer.
			if byParts, ok := appellByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byParts, nil
			}
			// Affine power times a polynomial in arcsin/arccos: by parts, 2F1/3F2 remainders
			// (integrate_arcsin_power_by_parts.go, RUBI batch 24).
			if asbp, ok := arcsinPowerByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return asbp, nil
			}
			// A square root of a rational function with a square factor, a denominator or x-free content
			// (sqrt(x^2/(x^2-1)), sqrt(a*x^23), the merged (1+x^2)/sqrt((1+x^2)*(1-x^4))): the radicand made
			// squarefree and polynomial, the answer written back through the integrand's radical
			// (integrate_radicand_square_factor.go). Post-failure, so that the routes which read the radical as
			// written keep their rows and their forms, and late in the chain, since its inner request runs the
			// whole pipeline again: first in the chain it doubled the cost of every failing request with such a
			// radical ((a+b/x^2)^p*(c+d/x^2)^q/(e*x)^(3/2) waited on it before the Appell routes).
			if squareFree, ok := radicandSquareFactorFallbackOutcome(expr, variable, outcome, opts, tracers...); ok {
				return squareFree, nil
			}
			// Powers of hyperbolic expressions in one 2F1 through s = exp(u), unless a half-integer power has an elliptic form
			// (integrate_hyperbolic_exp_power_substitution.go).
			if power, ok := hyperbolicPowerSubstitutionFallbackOutcome(expr, variable, outcome, opts, user, false); ok {
				return power, nil
			}
			// Hyperbolic integrands with a fractional or symbolic power through sinh z = -i sin(iz), cosh z = cos(iz): the
			// trigonometric engines answer the rotated integrand (integrate_hyperbolic_circular_rotation.go, RUBI
			// batch 25 round 2). Before the rewrite-and-split route, whose pieces would each run the rotation separately; outermost request only.
			if rotated, ok := hyperbolicCircularRotationFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return rotated, nil
			}
			// The half-integer powers that the rotation left.
			if power, ok := hyperbolicPowerSubstitutionFallbackOutcome(expr, variable, outcome, opts, user, true); ok {
				return power, nil
			}
			// The integrand rewritten by value identities and split into pieces for the full pipeline, or
			// reduced by parts (integrate_post_failure_rewrites.go). Last, so that it never preempts an answer.
			if rewritten, ok := postFailureRewriteFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return rewritten, nil
			}
			// K*exp(M)*(a+b*exp(L))^n, M and L affine: 2F1 in the exponential (integrate_maxima_b21_exp_binomial.go,
			// RUBI batch 21). Outermost request only.
			if expBin, ok := expBinomialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return expBin, nil
			}
			// R(x)*prod (a_i+b_i*x)^(k_i/2), three or four distinct linear radicals: genus 1, Mobius chart to Legendre
			// F, E, Pi (integrate_linrad_elliptic.go, RUBI batch 20 family A). Outermost request only; after every other route.
			if linRad, ok := linearRadicalEllipticFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return linRad, nil
			}
			// R(x)*sqrt(cubic): the quartic route's reduction with the fourth branch point at infinity
			// (integrate_cubic_elliptic_b21.go, RUBI batch 21). Outermost request only. AFTER the rewrite-and-split
			// route: placed before it, its Legendre answer replaced that route's elementary arctan answer to the
			// pseudo-elliptic (2-2*x-x^2)/((2+d+d*x+x^2)*sqrt(1+x^3)) (RUBI 1.3 lines 201-204).
			if cubic, ok := cubicEllipticFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return cubic, nil
			}
			// Trig products of powers of linear forms in sin/cos -> 2F1 / Appell F1
			// (integrate_trig_linear_chart.go, RUBI batch 22 family D). After the rewrite-and-split route
			// above, and only for the outermost request: the route also accepts SUMS, and its F1 answer
			// preempted the elementary one of sqrt(cot(x))+sqrt(tan(x)) (found term by term) and
			// answered single pieces of (cos(2*x)-sqrt(sin(2*x)))/sqrt(cos(x)^3*sin(x)) inside that split.
			if chart, ok := trigLinearChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return chart, nil
			}
			// R(sin, cos)*(A+B*sin(u)^4)^(k/2): the biquadratic quartic in t = tan u or cos u to Legendre form
			// (integrate_trig_elliptic_quartic.go, RUBI batch 22 round 4 family L). Outermost request only.
			if quartic, ok := trigEllipticQuarticFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quartic, nil
			}
			// (g*tan u)^p/(a+b*sin u)^k, (a+b*cos u)^k: rationalised, Appell F1 in the other trig function
			// (integrate_trig_tan_linear.go, RUBI batch 22 round 4 family L). Outermost request only.
			if tanLin, ok := trigTanLinearFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tanLin, nil
			}
			// sin(u)^n cos(u)^odd times a rational function of sin(u): partial fractions to Gauss 2F1
			// (integrate_trig_sinpower_rational.go, RUBI batch 22 round 4 family L). Outermost request only.
			if sinPow, ok := trigSinPowerRationalFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return sinPow, nil
			}
			// R(tan u) times symbolic powers of sec, cos, sin, tan and of linear forms in tan: the tangent chart image,
			// split over Q(i) when it has a base proportional to 1+-i*tan, handed to the 2F1 / Appell F1 candidate
			// builders (integrate_trig_tangent_special_image.go, RUBI batch 23). After the older trig routes,
			// outermost request only.
			if tanImage, ok := trigTangentSpecialImageFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tanImage, nil
			}
			// A rational function of one monomial logarithm times a polylogarithm over x, by the upward order
			// ladder (integrate_log_polylog_tladder.go, RUBI batch 22 family E). Outermost request only.
			if tl, ok := logPolylogTLadderFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tl, nil
			}
			// W*(A+B*log(arg)) by parts with a general argument (roots of quadratics and binomials, nested powers, a
			// symbolic-power binomial) in 2F1 (integrate_log_parts_general.go, RUBI batch 22 round 2 family F). After
			// the rewrite routes, outermost request only.
			if logGeneral, ok := lpgFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logGeneral, nil
			}
			// R(x)*log(c*x^n) by parts with the remainder integrated term by term, the non-elementary terms by
			// polylogarithms (integrate_log_parts_polylog_tail.go, RUBI batch 22 round 3 family J4).
			if tail, ok := logPartsPolylogTailFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tail, nil
			}
			// By parts over one atanh/acoth call of an algebraic argument, the remaining integrals as nested
			// requests (inverse_hyperbolic_algebraic_by_parts.go, RUBI batch 26 family C). A last resort, for
			// the outermost request only.
			if invParts, ok := inverseHyperbolicAlgebraicByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return invParts, nil
			}
			// One even quadratic radical beside a logarithm or an atanh/acoth call: the sinh / sin chart of the
			// radical into the polylogarithm ladders (inverse_hyperbolic_radical_chart.go, RUBI batch 26
			// family C). A last resort, for the outermost request only.
			if chart, ok := inverseHyperbolicRadicalChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return chart, nil
			}
			// (A + B*asech(u)) or (A + B*acsch(u)) by parts for a cofactor that is not rational
			// (integrate_bppf_theta_substitution.go, RUBI batch 26 family D). After every earlier route.
			if byParts, ok := bppfThetaByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byParts, nil
			}
			// (A + B*arcsin(u)) or (A + B*arccos(u)) by parts for a cofactor that is not rational: (f*x)^m*(d+e*x^2)^k
			// (integrate_inverse_circular_by_parts_b24.go, RUBI batch 24). After every earlier route.
			if circParts, ok := inverseCircularByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return circParts, nil
			}
			// R(x) times logarithms over one square root of a quadratic: Euler's chart into the log-polylog engine
			// (integrate_log_radical_chart.go, RUBI batch 22 round 4 family K1). The very last route of the chain, so no earlier answer changes.
			if radChart, ok := logRadicalChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return radChart, nil
			}
			// R(x^r)*(a+b*log(c*x^n))/x, r symbolic: t = x^r, then by parts in t (integrate_maxima_b21_log_binomial_power.go,
			// RUBI batch 21). After every older logarithm route.
			if logBin, ok := logBinomialPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logBin, nil
			}
			// W*(a+b*log(c*x^n)) with W a binomial power in Chebyshev's elementary case: by parts, the tail in 2F1
			// (integrate_maxima_b21_log_chebyshev.go, RUBI batch 21).
			if logCheb, ok := logChebyshevFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logCheb, nil
			}
			// F(W) dW with W = c*x^p the argument of the logarithm (integrate_maxima_b21_log_power_chart.go, RUBI batch 21).
			if logChart, ok := logPowerChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return logChart, nil
			}
			// A logarithm with several letters split into one-letter logarithms plus a constant of the differential
			// field (integrate_log_letter_split.go, RUBI batch 22 round 4 family K3). The very last route of the chain, so no earlier answer changes.
			if split, ok := logLetterSplitFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return split, nil
			}
			// Logarithms over a chain of linear square roots, sqrt(a2+b2*sqrt(a1+b1*x)): the polynomial chart
			// t = outermost radical (integrate_log_radical_tower_chart.go, RUBI batch 20). After every older
			// logarithm route, so no earlier answer changes.
			if tower, ok := logRadicalTowerChartFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tower, nil
			}
			// A binomial radical over a denominator dividing a binomial in the same power of x,
			// (1-x^3)^(2/3)/(1+x+x^2)^2 (integrate_binomial_divisor_cofactor.go, RUBI batch 20).
			if divisor, ok := binomialDivisorCofactorFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return divisor, nil
			}
		}
	}
	// A Mobius radical below a transcendental generator (sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)):
	// pulled back to K(y), y^n = P/Q, only once the core, its fallbacks and every post-failure route
	// above produced no antiderivative, so it never preempts an answer; before the decided-verdict
	// transports below, so that its special-function answer is kept
	// (integrate_mobius_radical_reparametrization.go, Ferratica-unfbp).
	if (err != nil && !errors.Is(err, errIntegrationTimeLimit)) || (err == nil && outcomeHasNoAntiderivative(outcome)) {
		// The tower search over the hyperbolic rewrite, for a function of a hyperbolic call
		// (hyperbolic_tower_search_route.go, Ferratica-ouwe9): after every route above, which
		// answer in a fraction of a second what it can search for minutes; outermost request only. A
		// field with a radical is not searched, so the radical pull-backs below are unaffected.
		if err == nil {
			if tower, ok := hyperbolicTowerSearchFallbackOutcome(expr, variable, outcome, opts); ok {
				return tower, nil
			}
		}
		if mobius, ok := integrateMobiusRadicalAfterCoreDecline(expr, variable, opts, tracers); ok {
			return mobius, nil
		}
		// The two hooks below look for an ELEMENTARY answer to an undecided row; a decided verdict
		// (a proof that no elementary antiderivative exists) is kept as it is.
		// A certified partial outcome (status partial, proved_non_elementary since the label follows
		// the certificate) still reaches them, as it did while it was labelled partial_residual: the
		// routing is unchanged by the relabelling.
		if err != nil || outcome == nil || outcome.Semantics != IntegrationSemanticProvedNonElementary ||
			outcome.Status == IntegrationStatusPartial {
			// The radicals of one affine radicand in a single-level purely algebraic integrand, pulled
			// back by y^n = L with the other radicals carried along
			// (integrate_affine_radical_pullback.go, Ferratica-ayism): last, so that it never
			// preempts an answer.
			if affine, ok := integrateAffineRadicalPullbackAfterCoreDecline(expr, variable, opts, tracers); ok {
				return affine, nil
			}
			// Inner radicals R^(p/q) with R = c*Q^q, replaced by (lambda*Q)^p with lambda = R^(1/q)/Q a
			// locally constant parameter (integrate_constant_ratio_inner_radical.go,
			// Ferratica-kgz98).
			if ratio, ok := integrateConstantRatioInnerRadicalsAfterCoreDecline(expr, variable, opts, tracers); ok {
				return ratio, nil
			}
			// A differential binomial c*x^m*(a+b*x^n)^p with symbolic a, b in Chebyshev's Case 2 or 3,
			// rationalized by the exact principal-value substitution u = (a+b*x^n)^(1/q) or
			// u = (a+b*x^n)^(1/q)*x^(-n/q) (integrate_symbolic_chebyshev_binomial.go,
			// Ferratica-wo3yb).
			if cheb, ok := integrateSymbolicChebyshevBinomialAfterCoreDecline(expr, variable, opts, tracers); ok {
				return cheb, nil
			}
		}
		// Products of powers of a monomial and of binomials in one power of x, exp(k*acoth) included, in
		// 2F1 / Appell F1 (integrate_bppf_power_product.go, RUBI batch 26 family D). Outermost request
		// only, and after the pull-backs above: they find ELEMENTARY answers for members of this class
		// (Chebyshev binomials, affine radicals), which a hypergeometric answer must not preempt.
		// Not after an ERROR of the core (err != nil): the class contains plain monomials, and answering
		// those here would hide an internal failure behind a correct answer.
		if opts.AllowHeuristics && err == nil {
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			if product, ok := bppfPowerProductFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return product, nil
			}
			// R*(P+Q)^p over a power-like coordinate (integrate_sympow_b20_binomial.go, RUBI batch 20 family C).
			// After the power-product route above, which answers the monomial times binomials of one power of x:
			// no integrand an older route answers gets a different answer.
			if sympow, ok := sympowBinomialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return sympow, nil
			}
			// The quadratic-radical elliptic routes sit at the very end of the chain (RUBI batch 20): placed earlier they
			// replaced the Appell F1 answers of 33 rows that already passed ((a+b*x^2)*(c+d*x^2)^(3/2)*sqrt(e+f*x^2), ...).
			// Products of half-integer powers of quadratics in x^2 (cubic/quartic in u = x^2) to Legendre F, E, Pi
			// (integrate_quadrad_elliptic.go, RUBI 1.1.2.3 batch 20 family B). Outermost request only.
			if quadrad, ok := quadradFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quadrad, nil
			}
			// An even radicand splitting into factors linear in x^2 over Q, as quadratic radicals up to a locally constant
			// unit (integrate_quartic_elliptic_b21d_split.go, RUBI batch 21 family D). After the quadrad route.
			if split, ok := quadradSplitFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return split, nil
			}
			// A nested square root whose norm is a constant times a square, split into two single square roots
			// (integrate_nested_radical_biquadratic.go, Ferratica-nc177). Before the binomial images: the image
			// x = w^2 keeps the nested root, and the core does not finish on it beside a symbolic pole
			// (Ferratica-qxosg). No RUBI row of the shape is answered by a route from here on.
			if nested, ok := nestedBiquadraticOutcome(expr, variable, outcome, opts, user, bppfLastResortRequest(outcome)); ok {
				return nested, nil
			}
			// Monomial radicals (c*x^m)^r and shifted binomials (c+d*x)^n through a locally constant unit, to the
			// one-base binomial 2F1 (integrate_quadrad_elliptic_binomial.go, RUBI 1.1.3 batch 20 family B).
			if quadBin, ok := quadradBinomialFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quadBin, nil
			}
		}
		// RUBI batch 21 power-product routes, last so no earlier answer changes. Unlike the block above they also run
		// after a coefficient-work BUDGET error or a reduction STEP-CAP error of the core (ErrReductionStepCap: the
		// Hermite loop's non-termination guard): both are declines ("not decided here", divide.go),
		// and these routes take only symbolic or regrouped powers, never plain monomials, so no internal failure is
		// hidden behind them; every answer is certified against the original integrand.
		if opts.AllowHeuristics && (err == nil || errors.Is(err, errPolynomialCoefficientWorkBudget) || errors.Is(err, ErrReductionStepCap)) {
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			// R(x)*Q^(h/2) with a pole at 0 and/or one quadratic pole of any order: Hermite reduction on y^2 = Q as a
			// linear system over Q(parameters) (integrate_sqrt_quadratic_hermite_fallback.go, Ferratica-pmphr).
			if hermite, ok := sqrtQuadraticHermiteFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return hermite, nil
			}
			// A parametric product of powers of linear and quadratic polynomials whose affine image between two
			// landmarks has no parameters (integrate_parameter_free_affine_image.go, Ferratica-czkc3).
			if affine, ok := parameterFreeAffineImageFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return affine, nil
			}
			// A polynomial base divisible by another, linear, base: Q = L*H regrouped with the locally constant ratio
			// kept as written (integrate_power_product_shared_factor.go, RUBI 1.2.1.3).
			if shared, ok := sharedFactorFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return shared, nil
			}
			// Symbolic powers of quadratics and binomials with rational cofactors: completing the square, the integer
			// power of a quadratic beside a symbolic linear power, Gauss partial fractions over K(sqrt(D)), and linear
			// poles of a binomial carrier (integrate_quadratic_power_b21.go, integrate_binomial_rational_cofactor_b21.go).
			if quadPow, ok := quadraticPowerFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quadPow, nil
			}
			// Two quadratic radicands in the linear-radical elliptic route, after every older route (the Appell ones
			// included) declined (integrate_linrad_two_quadratics_b21.go, RUBI 1.2.1.4).
			if twoQuad, ok := linearRadicalTwoQuadraticsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return twoQuad, nil
			}
			// Integration by parts on the derivative of a radicand, the remainder by the linear-radical elliptic route
			// (integrate_base_derivative_by_parts_b21.go, RUBI 1.2.1.2).
			if byParts, ok := baseDerivativeByPartsFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return byParts, nil
			}
			// The even-quartic reparametrization (integrate_quartic_elliptic_b21d_reparam.go, RUBI batch 21 family D).
			// After the exact core: its Legendre answer must never preempt an elementary antiderivative the core finds.
			if evenBinomial, ok := quarticEvenReparamFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return evenBinomial, nil
			}
			// The quartic elliptic route for a quartic with PARAMETERS in its coefficients (batch 21), after every other
			// route (the Appell, termwise 2F1 and rewrite routes answer some of these rows) so that it never preempts them
			// (its exact arithmetic over Q(params) is slow: it used to burn minutes before the cheap routes ran).
			if quarticParam, ok := quarticEllipticParamFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return quarticParam, nil
			}
			// R(tan A, sqrt(quartic in tan A)), A affine: the image under u = tan A handed to the quartic elliptic routes
			// directly (integrate_tangent_quartic_pullback.go). Last but for the pass below: its Legendre answer never preempts
			// an older route.
			if tanQuartic, ok := tangentQuarticPullbackFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return tanQuartic, nil
			}
		}
		// The last-resort routes (Ferratica-ukqrq), which run only on the outermost request proper or on the
		// image of the parameter-radical reparametrization after a proof (bppfLastResortRequest), so that they answer
		// only a request that no route above answered. Like the first pass of the power product route
		// (bppfPowerProductFallbackOutcome), not after an error of the core.
		// First the binomial power product route once more, with the integer powers of sums in the numerator expanded
		// (integrate_bppf_expanded_powers.go).
		if opts.AllowHeuristics && err == nil {
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			request := bppfLastResortRequest(outcome)
			if product, ok := bppfExpandedPowersFallbackOutcome(expr, variable, outcome, opts, user, request); ok {
				return product, nil
			}
			// A radicand that is a binomial or a trinomial in a shifted variable, written out as a polynomial: the
			// image under the affine shift is handed to the Appell, shifted-binomial and power product routes
			// (integrate_depressed_radicand.go, Ferratica-ukqrq, RUBI 1.3 lines 787, 792, 1001).
			if depressed, ok := depressedRadicandFallbackOutcome(expr, variable, outcome, opts, user, request); ok {
				return depressed, nil
			}
			// Surplus integer-exponent factors reduced to sums of Appell F1 / Gauss 2F1 products
			// (integrate_appell_integer_factor_reduction.go, Ferratica-fywtx). Last: every route above
			// keeps its answer.
			if reduced, ok := appellF1IntegerFactorFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return reduced, nil
			}
			// f = kappa*s^alpha*(1+-s)^beta*D(s) with s the ratio of the two terms of a radicand, both depending on
			// x, and D(kappa) = 0 proved (integrate_radicand_ratio_substitution.go, Ferratica-m47he). The
			// last route that produces an antiderivative, outermost request only: placed at the end of the
			// post-failure chain it replaced the answers of binomial-power-product-f1 to the improper binomials
			// sqrt(a*x+b*x^3)*x^m (RUBI 1.1.4.2), whose term ratio is the Chebyshev substitution.
			if ratio, ok := radicandRatioSubstitutionFallbackOutcome(expr, variable, outcome, opts, user); ok {
				return ratio, nil
			}
			// u^p*Q(x)*exponentials, p not an integer, in incomplete Gamma functions
			// (integrate_symbolic_power_polynomial_exponential.go, Ferratica-1gnw8).
			if power, ok := spePolynomialLastResortOutcome(expr, variable, outcome, opts, user, request); ok {
				return power, nil
			}
			// Two powers beside (a+b*y^d)^(-k), y = x^N, in Appell F1 functions over the roots of the binomial
			// (integrate_appell_binomial_pole_split.go, Ferratica-mpedz).
			if pole, ok := binomialPoleSplitOutcome(expr, variable, outcome, opts, user, request); ok {
				return pole, nil
			}
			// Powers of powers, of exponentials and of factored polynomials merged up to a locally constant unit, the
			// image integrated with the unit an undetermined constant (integrate_power_unit_transport.go,
			// Ferratica-hrw3r). After every route that reads the powers as written.
			if transported, ok := powerUnitTransportOutcome(expr, variable, outcome, opts, user, request); ok {
				return transported, nil
			}
			// Radicals of radicands proportional over the constants, written through one of them up to a locally
			// constant unit (integrate_proportional_radical_unit.go, Ferratica-mrc5h).
			if unit, ok := proportionalRadicalUnitFallbackOutcome(expr, variable, outcome, opts, user, request); ok {
				return unit, nil
			}
			// Functions of one logarithm of an affine or Moebius power, in erf/erfi, Ei and Gamma functions
			// (integrate_log_chart.go, Ferratica-c5vv0). Every route above keeps its answer.
			if chart, ok := logChartLastResortOutcome(expr, variable, outcome, opts, user, request); ok {
				return chart, nil
			}
			// cos(u)^k/(a+a*sin(u)) and (a+a*sin(u))^(j/2) beside a cofactor in x: the Pythagorean cancellation and the
			// half-angle square, the image in Si/Ci or incomplete Gamma functions
			// (integrate_trig_square_special_image.go, Ferratica-v0ocm). After every route above.
			if square, ok := trigSquareSpecialImageOutcome(expr, variable, outcome, opts, user, request); ok {
				return square, nil
			}
			// A rational function of x and one logarithm, by partial fractions in the logarithm over the coprime
			// factors of its denominator, each piece a nested request (integrate_log_pole_split.go,
			// Ferratica-xmt6s).
			if split, ok := logPoleSplitOutcome(expr, variable, outcome, opts, user, request); ok {
				return split, nil
			}
		}
		// A root of a perfect power, ((x+1)^3)^(1/3): the integral for each value of the locally constant ratio
		// (binomial_components.go, Ferratica-06h36). Last, because every route above writes a shorter answer.
		if err != nil || outcome == nil || outcome.Semantics != IntegrationSemanticProvedNonElementary {
			if ratios, ok := integrateOverConstantRatios(expr, variable, opts, tracers...); ok {
				return ratios, nil
			}
		}
	}
	// c*G + r with G a decided pre-exact kernel, c a nonzero constant and r in K(x): the verdict
	// for G carries over by linearity (decided_verdict_linear_transport.go, Ferratica-qxvo9).
	// Last, so that a special-function answer found by any route above is kept.
	if err == nil {
		// p in K(x)(theta)[t, 1/t], t = exp(h*theta^d), theta = exp(u), with a_i in K(x) for i != 0:
		// decided Risch DE (exp_of_exp_rde.go, Ferratica-mz37d). Post-failure for the same
		// reason: exp(exp(x)) + exp(x) has the Ei answer that derivative-divides finds.
		if decided, ok := expOfExpTowerVerdictOutcome(expr, variable, opts, outcome); ok {
			return decided, nil
		}
		if transported, ok := decidedVerdictLinearTransportOutcome(expr, variable, opts, outcome); ok {
			return transported, nil
		}
		// u*y^k with y^n = g(x, exp(eta)) and constants that a rescaling of x, of the exponential
		// and of the radicand removes: the proved verdict of the constant-free image carries over
		// (exp_radical_constant_rescale_verdict.go, Ferratica-k4jxt). A verdict only, so
		// after every route that can answer.
		if rescaled, ok := expRadicalRescaleVerdictOutcome(expr, variable, opts, outcome); ok {
			return rescaled, nil
		}
		// f*exp(w) with w and f Laurent polynomials in one exponential, exp(sin(x)) among them: the Risch
		// equation is decided both ways by its finite recurrence (laurent_exponent_rde.go).
		{
			var user Tracer
			if len(tracers) > 0 {
				user = tracers[0]
			}
			if decided, ok := laurentExponentRDEOutcome(expr, variable, opts, outcome, user); ok {
				return decided, nil
			}
		}
	}
	// polylog of a symbolic or non-integer order that no route reduced: a decline, not an error
	// (integrate_polylog_ladder.go, RUBI batch 26).
	if declined, ok := polylogUnreadOrderOutcome(expr, variable, err); ok {
		return declined, nil
	}
	return outcome, err
}

func integrateExprUntransported(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
	var triedLogPolylog bool
	return integrateExprBeforeTransport(expr, variable, opts, &triedLogPolylog, tracers...)
}

func integrateExprBeforeTransport(expr, variable string, opts *IntegrateOptions, triedLogPolylog *bool, tracers ...Tracer) (*IntegrationOutcome, error) {
	if opts == nil {
		opts = DefaultIntegrateOptions()
	}
	if opts.DisplayMode == "" {
		opts.DisplayMode = AlgebraicLogDisplayExplicit
	}
	// Cooperative time limit (Ferratica-92v2): resolve once so every stage below
	// measures the same absolute window. Zero TimeLimit (every pre-existing caller) keeps
	// the request unbounded and changes nothing.
	opts.resolveIntegrationDeadline()
	if opts.integrationDeadlineExpired() {
		return nil, errIntegrationTimeLimit
	}
	// One term P(x)*(u+v*x)^(-k)*prod P_i^(k_i/2) with prod P_i a parametric cubic and the pole's coefficients
	// foreign to it: no elementary antiderivative exists (integrate_cubic_elliptic_foreign_pole.go,
	// Ferratica-nk4cr), so the cubic elliptic route runs before the affine descent below, whose image
	// core ran past ten minutes on RUBI 1.2.1.4 1/((d+e*x)*(f+g*x)^(5/2)*sqrt(a+c*x^2)).
	{
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if outcome, ok := cubicEllipticForeignPolePreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
		// (e+f*x)/((u+v*x)*sqrt(cubic)) with e, f free symbols that occur nowhere else: no elementary
		// antiderivative exists (integrate_cubic_elliptic_b21_preexact.go, Ferratica-7j1i5), so the cubic elliptic route runs
		// before the exact core, whose log-part completion ran past ten minutes on the parameter-radical rows
		// (e+f*x)/((2^(2/3)*a^(1/3)+b^(1/3)*x)*sqrt(a+b*x^3)) of RUBI 1.3.2.
		if outcome, ok := cubicEllipticFreeNumeratorPreCoreOutcome(expr, variable, opts, user); ok {
			return outcome, nil
		}
	}
	// A coaxial product of quadratics times one linear numerator factor off the axis: split the factor
	// over q' and 1 into two coaxial products BEFORE the linear-factor descent below, whose Euler image
	// takes minutes on it (integrate_coaxial_quadratic_descent.go, RUBI 1.2.1.6 row 34,
	// Ferratica-pmphr). Same route, same acceptance gate; a decline leaves everything below as before.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && !opts.affineDescentImage {
		if res, ok := tryIntegrateCoaxialLinearNumeratorSplit(parsed, variable, opts); ok {
			if verification, accepted := acceptLastResortPreExact(opts, "parameter-affine-descent",
				"verified by the independent complex-AD refuter after the exact split of the linear numerator factor over q' and 1 and the shift x = u + mu to the common axis of the quadratics, their coefficients compressed into fresh parameters and specialised back",
				expr, normalizeRedundantSymbolParens(res), variable); accepted {
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: normalizeRedundantSymbolParens(res),
					Certificate: &IntegrationCertificate{
						Engine:       "pre-core-affine-descent",
						Method:       "parameter-affine-descent",
						Verification: verification,
						Verified:     verification.Certifies(),
						Reason:       "coaxial product of powers of parametric quadratics times one linear numerator factor: the factor split exactly over q' and 1, each piece integrated after the shift that completes every square at once",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(verification),
				}, nil
			}
		}
	}
	// Hermite reduction on y^2 = Q as a linear system, BEFORE the core and the Euler chart for the shapes they
	// grind on (sqrtQuadraticHermitePreCoreShape, Ferratica-pmphr). The coaxial routes above and
	// below keep their own shapes: this one runs only when the split above declined and the integrand is
	// not a coaxial product. Certified by complex AD; a decline leaves everything below as before.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && !opts.affineDescentImage && opts.AllowHeuristics &&
		!coaxialQuadraticDescentShape(parsed, variable) && sqrtQuadraticHermitePreCoreShape(parsed, variable, opts.Params) {
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if hermite, ok := sqrtQuadraticHermiteFallbackOutcome(expr, variable, nil, opts, user); ok {
			return hermite, nil
		}
	}
	// R(x)*sqrt(P), deg(P) <= 2, with three or more poles that have parameters of their own: partial fractions BEFORE the
	// affine descent, the Euler image and the core, none of which finishes on the undivided integrand
	// (integrate_symbolic_pole_partial_fractions.go, Ferratica-qxosg). Fewer such poles, or a decline, leave
	// everything below as before.
	{
		var user Tracer
		if len(tracers) > 0 {
			user = tracers[0]
		}
		if split, ok := symbolicPolePartialFractionOutcome(expr, variable, opts, user); ok {
			return split, nil
		}
	}
	// Affine descent FIRST, for the one shape the exact core is known to grind on (and whose
	// rational members the core answers in megabytes): a
	// parametric linear factor to an integer power times a parametric quadratic radicand
	// (Ferratica-uzrxh, integrate_parameter_affine_descent.go). The core's parametric
	// Hermite reduction and log-part completion take minutes to over half an hour on RUBI 1.2.1.2
	// (a+b*x+c*x^2)^(3/2)/(d+e*x)^7; with x = (u-d)/e the linear factor is the monomial u^7, the
	// quadratic's coefficients are compressed into fresh parameters, and the core answers the image
	// in milliseconds. Every candidate passes the acceptance gate (refuter, then allowlist) before
	// it is returned; a decline leaves the core to run as before.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && affineDescentPreCoreShape(parsed, variable) {
		if res, special, ok := tryIntegrateParameterAffineDescentDetailed(parsed, variable, opts, true); ok {
			if verification, accepted := acceptLastResortPreExact(opts, "parameter-affine-descent",
				"verified by the independent complex-AD refuter after the exact affine change of variable x = lambda*u + mu that makes the linear factor a monomial, the radicand's coefficients compressed into fresh parameters and specialised back (chain rule, Bronstein Lemma 3.2.2)",
				expr, normalizeRedundantSymbolParens(res), variable); accepted {
				reason := "parametric linear factor times a parametric quadratic radicand: integrated after the affine change of variable that makes the linear factor a monomial, with the radicand's coefficients compressed into fresh parameters and specialised back in the answer (Ferratica-uzrxh)"
				semantics := successSemantics(verification)
				if special {
					// The image's elementary routes declined and its special-function fallback
					// answered: a certified special-function antiderivative, which says nothing
					// about elementarity (the same semantics as appellF1FallbackOutcome).
					reason = "Special-function antiderivative (NOT a proof that no elementary antiderivative exists): " + reason +
						"; the image's elementary routes declined and its post-failure special-function fallback (Appell F1 / 2F1, certified by branch-aware complex AD) answered"
					semantics = IntegrationSemanticCertifiedSpecialFunction
				}
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: normalizeRedundantSymbolParens(res),
					Certificate: &IntegrationCertificate{
						Engine:       "pre-core-affine-descent",
						Method:       "parameter-affine-descent",
						Verification: verification,
						Verified:     verification.Certifies(),
						Reason:       reason,
					},
					Status:         IntegrationStatusSuccess,
					Semantics:      semantics,
					UsedHeuristics: special,
				}, nil
			}
		}
	}
	// Coaxial quadratics FIRST as well (integrate_coaxial_quadratic_descent.go): a product of
	// powers of parametric quadratics with one common axis, one under a radical, is an even
	// binomial product after x = u + mu, which the pipeline answers in milliseconds, while the
	// original's parametric quadratic pole sends the core and the Euler image into minutes
	// (RUBI 1.2.1.5 1/((d+b*x+c*x^2)^4*sqrt(a+b*x+c*x^2))). Same route, same acceptance gate; a
	// decline leaves everything below to run as before.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && !opts.affineDescentImage && coaxialQuadraticDescentShape(parsed, variable) {
		if res, ok := tryIntegrateParameterAffineDescent(parsed, variable, opts); ok {
			if verification, accepted := acceptLastResortPreExact(opts, "parameter-affine-descent",
				"verified by the independent complex-AD refuter after the exact shift x = u + mu to the common axis of the quadratics, their coefficients compressed into fresh parameters and specialised back (chain rule, Bronstein Lemma 3.2.2)",
				expr, normalizeRedundantSymbolParens(res), variable); accepted {
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: normalizeRedundantSymbolParens(res),
					Certificate: &IntegrationCertificate{
						Engine:       "pre-core-affine-descent",
						Method:       "parameter-affine-descent",
						Verification: verification,
						Verified:     verification.Certifies(),
						Reason:       "product of powers of parametric quadratics with a common axis: integrated after the shift that completes every square at once, with the even images' coefficients compressed into fresh parameters and specialised back in the answer",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(verification),
				}, nil
			}
		}
	}
	// Fold a rational power of a positive exponential into its exponent — sqrt(b^u) and
	// (b^u)^(p/q) become b^(u*p/q) — but ONLY when the integrand also carries a trig or
	// hyperbolic function. Unfolded, such a power builds an algebraic extension over the
	// exponential generator; that tower is perfectly workable on its own (∫exp(x)/(1+sqrt(exp(x)))
	// integrates fine and its answer is legitimately spelled with sqrt(exp(x))), and it only
	// blows up when it must ALSO coexist with a trig tower — ∫cos(x/3)^3/sqrt(e^x) dx hung for
	// >10 minutes while the identical ∫cos(x/3)^3/e^(x/2) dx took under a second.
	//
	// The fold has to happen at the entry rather than as a post-failure fallback, because the
	// failure it prevents is a HANG: the exact core never returns to fall back from. Gating on
	// a mixed tower keeps that rescue while leaving every pure-exponential integrand's
	// presentation untouched (a previous unconditional version rewrote sqrt(exp(x)) to
	// exp(x/2) everywhere and broke pinned output forms).
	if folded, changed := foldExponentialRationalPowersInMixedTower(expr, variable); changed {
		expr = folded
	}

	// Pull an ALGEBRAIC CONSTANT factor (sqrt(2), sqrt(3), ...) out of an integrand that also
	// carries a SYMBOLIC PARAMETER, before the exact core runs.
	//
	// int c*f dx = c*int f dx is trivially exact, and the string route already does this via
	// extractConstantFactor — but only AFTER the exact core, which is too late here because the
	// core HANGS on this shape rather than returning. Measured:
	//   1/((1+x)^2*sqrt(a+x^2))            -> 0.2s
	//   1/((1+x)^2*sqrt(2)*sqrt(a+x^2))    -> hangs
	//   1/((1+x)^2*sqrt(2)*sqrt(1+x^2))    -> 0.5s
	// The algebraic constant alone is fine and the symbolic radical alone is fine; only their
	// COMPOSITUM (constant field Q(a)(sqrt 2) under a sqrt(a+x^2) tower) blows up. That
	// conjunction is exactly the gate, so integrands with only one of the two are untouched
	// and keep their existing route and presentation.
	if scaled, ok := integrateByStrippingAlgebraicConstantFactor(expr, variable, opts, tracers...); ok {
		return scaled, nil
	}

	// Split a top-level sum whose summands live in DIFFERENT algebraic extensions, before the
	// exact core builds their compositum. Linearity is exact; the placement is what matters,
	// because the core grinds on the compositum rather than returning, so the existing additive
	// fallback in the string route is never reached. Measured on
	// 1/((1+x)^2*sqrt(x^2-i)) + 1/((1+x)^2*sqrt(x^2+i)): each summand integrates in ~0.3s while
	// the sum hangs (Ferratica-1rli).
	if split, ok := integrateBySplittingDistinctRadicalSum(expr, variable, opts, tracers...); ok {
		return split, nil
	}
	var userTracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		userTracer = tracers[0]
	}
	var structuredTracer *StructuredTracer
	if opts.CollectTrace {
		structuredTracer = NewStructuredTracer(variable)
	}
	if parsed, errs := parser.Parse(expr); len(errs) == 0 && parsed != nil {
		normalizedParsed := normalizeIntegrationServiceAST(cloneExprAST(parsed), variable)
		// Report the descended dimension when normalization reduced the number of distinct
		// radicands (Trager App. A.1 printed p.290, Ferratica-v33p).
		traceSquareClassDescent(structuredTracer, userTracer, parsed, normalizedParsed, variable)
		if special, ok := tryIntegrateHalfAngleSinCosHalfIntegerPower(parsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			if themed := newServicePreExactTheoremSuccess(
				opts,
				expr,
				variable,
				special,
				"half-angle-half-integer-trig-power",
				"used exact half-angle identities to reduce (1±sin(u))^(n/2) or (1±cos(u))^(n/2), n positive odd, to an integer trig-power primitive before exact-core construction",
				"skipped: theorem-certified by 1-cos(u)=2*sin(u/2)^2, 1+cos(u)=2*cos(u/2)^2, 1±sin(u)=2*sin(pi/4±u/2)^2, followed by the finite odd-power trig substitution recurrence, with the branch factor eps=sqrt(base)/(sqrt(2)*h)=±1 (eps^2=1, locally constant) carried through the integrand's own radical",
			); themed != nil {
				return themed, nil
			}
		}
		if special, ok := tryIntegrateHalfAngleSinCosHalfIntegerPower(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			if themed := newServicePreExactTheoremSuccess(
				opts,
				expr,
				variable,
				special,
				"half-angle-half-integer-trig-power",
				"used exact half-angle identities to reduce (1±sin(u))^(n/2) or (1±cos(u))^(n/2), n positive odd, to an integer trig-power primitive before exact-core construction",
				"skipped: theorem-certified by 1-cos(u)=2*sin(u/2)^2, 1+cos(u)=2*cos(u/2)^2, 1±sin(u)=2*sin(pi/4±u/2)^2, followed by the finite odd-power trig substitution recurrence, with the branch factor eps=sqrt(base)/(sqrt(2)*h)=±1 (eps^2=1, locally constant) carried through the integrand's own radical",
			); themed != nil {
				return themed, nil
			}
		}
		if special, ok := tryIntegrateSqrtQuadraticInSinCos(parsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			if themed := newServicePreExactTheoremSuccess(
				opts,
				expr,
				variable,
				special,
				"sqrt-quadratic-in-sin-cos-bridge",
				"used t=cos(x) or t=sin(x) to reduce sqrt(P+Q*sin(x)^2)/sin(x) and its cos analogue to the exact rational quadratic-radical decomposition before exact-core construction",
				"skipped: candidate is self-verified by the bridge routine and follows from the exact substitution t=cos(x) or t=sin(x) plus the quadratic-radical decomposition in t",
			); themed != nil {
				return themed, nil
			}
		}
		if special, ok := tryIntegrateSqrtQuadraticInSinCos(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			if themed := newServicePreExactTheoremSuccess(
				opts,
				expr,
				variable,
				special,
				"sqrt-quadratic-in-sin-cos-bridge",
				"used t=cos(x) or t=sin(x) to reduce sqrt(P+Q*sin(x)^2)/sin(x) and its cos analogue to the exact rational quadratic-radical decomposition before exact-core construction",
				"skipped: candidate is self-verified by the bridge routine and follows from the exact substitution t=cos(x) or t=sin(x) plus the quadratic-radical decomposition in t",
			); themed != nil {
				return themed, nil
			}
		}
		// Decided pre-exact obstructions (Ferratica-roy1b): nested log(log(...x)), sqrt(log x),
		// exp(sqrt(log x)), log(x)/sqrt(x^2-1) and c*log(x)^k*arctan(x)^j/(1+x^2), c != 0. Each class
		// is PROVED non-elementary by the Risch decision written out in
		// preexact_obstruction_certificates.go (Bronstein Thm 5.6.1, 5.8.1, 5.9.1, Lemma 6.1.1); the
		// certificate names the decided step. Before roy1b these were literal-shape declines whose
		// reason only named the special function of the answer, and (1-1)*log(x)*arctan(x)/(1+x^2),
		// whose integral is 0, was "proved" non-elementary. Any other input continues below.
		if verdict, decided := decidePreExactObstruction(normalizedParsed, variable); decided {
			return &IntegrationOutcome{
				Expr:      expr,
				Variable:  variable,
				Formatted: "Non-elementary integral",
				Certificate: &IntegrationCertificate{
					Engine:   "service-preexact-candidate",
					Method:   verdict.Method,
					Verified: false,
					Reason:   verdict.Reason,
				},
				Status:    IntegrationStatusNonElementary,
				Semantics: IntegrationSemanticProvedNonElementary,
			}, nil
		}
		if special, ok := tryIntegratePrimitiveLogQuotient(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			if themed := newServicePreExactTheoremSuccess(
				opts,
				expr,
				variable,
				special,
				"primitive-logarithm-rde",
				"solved the exact degree-one primitive-monomial RDE before the broad log-rational obstruction classifier",
				"Bronstein Chapter 7 (pages 238 and 248): D[x/(c+log(x))]=(c+log(x)-1)/(c+log(x))^2; the handler first certifies the complete numerator as a constant-field multiple of c+log(x)-1",
			); themed != nil {
				return themed, nil
			}
		}
		// x^m*R(log x), m != -1: elementary iff the Risch DE S'+(m+1)S=R has a solution in Q(u)
		// (Ferratica-gj4f1). Only a PROVED "no solution" is a verdict; a solvable DE falls
		// through to the routes below and the exact core, which integrate it.
		if verdict, decided := decideLogRationalRDE(normalizedParsed, variable); decided && !verdict.Solvable {
			return &IntegrationOutcome{
				Expr:      expr,
				Variable:  variable,
				Formatted: "Non-elementary integral",
				Certificate: &IntegrationCertificate{
					Engine:   "service-preexact-candidate",
					Method:   "log-rational-without-log-derivative-obstruction",
					Verified: false,
					Reason:   verdict.Reason(),
				},
				Status:    IntegrationStatusNonElementary,
				Semantics: IntegrationSemanticProvedNonElementary,
			}, nil
		}
		if special, ok := tryIntegrateSinCosLog(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			ver := (*VerificationResult)(nil)
			if opts.Verify {
				ver = verifyByDifferentiationGuarded(expr, special, variable)
			}
			// Acceptance gate (Ferratica-23vv): Status Success used to be hard-coded here even
			// when the check was refuted or absent. With opts.Verify off the caller asked for no
			// verification (Verified stays false) but a refutation still declines.
			if gated, accepted := acceptVerifyOptionalPreExact(opts, "sin-cos-log-euler-substitution", "used x=e^u: ∫sin(log x)dx and ∫cos(log x)dx reduce to ∫e^u sin u du / ∫e^u cos u du", expr, special, variable, ver); accepted {
				ver = gated
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: special,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       "sin-cos-log-euler-substitution",
						Verification: ver,
						Verified:     ver.Certifies(),
						Reason:       "used x=e^u: ∫sin(log x)dx and ∫cos(log x)dx reduce to ∫e^u sin u du / ∫e^u cos u du",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
		if special, ok := tryIntegrateMonomialLogDirect(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			ver := (*VerificationResult)(nil)
			if opts.Verify {
				ver = verifyByDifferentiationGuarded(expr, special, variable)
			}
			// Acceptance gate (Ferratica-23vv): Status Success used to be hard-coded here even
			// when the check was refuted or absent. With opts.Verify off the caller asked for no
			// verification (Verified stays false) but a refutation still declines.
			if gated, accepted := acceptVerifyOptionalPreExact(opts, "monomial-log-integration-by-parts", "used integration by parts: ∫c*x^a*log(x)dx = c*x^(a+1)*(log(x)/(a+1)-1/(a+1)^2)", expr, special, variable, ver); accepted {
				ver = gated
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: special,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       "monomial-log-integration-by-parts",
						Verification: ver,
						Verified:     ver.Certifies(),
						Reason:       "used integration by parts: ∫c*x^a*log(x)dx = c*x^(a+1)*(log(x)/(a+1)-1/(a+1)^2)",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
		if special, ok := tryIntegrateAffineRationalPowerDirect(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			ver := (*VerificationResult)(nil)
			if opts.Verify {
				ver = verifyByDifferentiationGuarded(expr, special, variable)
			}
			// Acceptance gate (Ferratica-23vv): Status Success used to be hard-coded here even
			// when the check was refuted or absent. With opts.Verify off the caller asked for no
			// verification (Verified stays false) but a refutation still declines.
			if gated, accepted := acceptVerifyOptionalPreExact(opts, "affine-rational-power-direct", "used u=a*x+b for the exact affine rational-power primitive before dependent radical tower construction", expr, special, variable, ver); accepted {
				ver = gated
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: special,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       "affine-rational-power-direct",
						Verification: ver,
						Verified:     ver.Certifies(),
						Reason:       "used u=a*x+b for the exact affine rational-power primitive before dependent radical tower construction",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
		// b(x)^g(x) with b, g ∈ Q(x) nonconstant: PROVED non-elementary by a decided Risch DE
		// (Bronstein Thm 5.9.1 + Lemma 6.1.1, power_tower_rde.go). Ferratica-fgvm3: this
		// used to be a syntactic decline of EVERY variable-exponent power, mislabelled as a proof
		// (x^(x+1-x), x^(1/log(x)), exp(x)^(1/x) are elementary). Any other tower is not decided
		// here and continues to the routes below and the exact core, whose unresolved outcome is
		// partial/unsupported, never a verdict.
		if verdict, decided := decideRationalPowerTowerNonElementary(normalizedParsed, variable, opts.Params); decided {
			return &IntegrationOutcome{
				Expr:      expr,
				Variable:  variable,
				Formatted: "Non-elementary integral",
				Certificate: &IntegrationCertificate{
					Engine:   "service-preexact-candidate",
					Method:   "rational-power-tower-hyperexponential-rde",
					Verified: false,
					Reason:   verdict.Reason(),
				},
				Status:    IntegrationStatusNonElementary,
				Semantics: IntegrationSemanticProvedNonElementary,
			}, nil
		}
		if special, ok := tryIntegrateVariableExponentPowerDerivative(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			ver := (*VerificationResult)(nil)
			if opts.Verify {
				ver = verifyByDifferentiationGuarded(expr, special, variable)
			}
			// Acceptance gate (Ferratica-23vv): Status Success used to be hard-coded here even
			// when the check was refuted or absent. With opts.Verify off the caller asked for no
			// verification (Verified stays false) but a refutation still declines.
			if gated, accepted := acceptVerifyOptionalPreExact(opts, "variable-exponent-power-log-derivative", "used D(g^h)=g^h*D(h*log(g)) before exact-core construction", expr, special, variable, ver); accepted {
				ver = gated
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: special,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       "variable-exponent-power-log-derivative",
						Verification: ver,
						Verified:     ver.Certifies(),
						Reason:       "used D(g^h)=g^h*D(h*log(g)) before exact-core construction",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
		// D(v*exp(w)) with v and w trigonometric polynomials: the answer from the decided Risch equation, before
		// the product-rule matcher below and the core, both of which can spend minutes on it. An answer only; the
		// non-elementary verdict of the same decision comes after every route that can answer
		// (laurent_exponent_rde.go).
		if outcome, ok := laurentExponentRDEPreCoreOutcome(expr, variable, opts, userTracer); ok {
			return outcome, nil
		}
		if special, ok := tryIntegrateHyperexponentialProductRuleDerivative(normalizedParsed, variable); ok {
			special = normalizeKeptPatternResult(special)
			ver := (*VerificationResult)(nil)
			if opts.Verify {
				ver = verifyByDifferentiationGuarded(expr, special, variable)
			}
			// Acceptance gate (Ferratica-23vv): Status Success used to be hard-coded here even
			// when the check was refuted or absent. With opts.Verify off the caller asked for no
			// verification (Verified stays false) but a refutation still declines.
			if gated, accepted := acceptVerifyOptionalPreExact(opts, "hyperexponential-rde-product-rule", "used the hyperexponential RDE identity D(q*exp(g))=exp(g)*(Dq+q*Dg) before exact-core construction", expr, special, variable, ver); accepted {
				ver = gated
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: special,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       "hyperexponential-rde-product-rule",
						Verification: ver,
						Verified:     ver.Certifies(),
						Reason:       "used the hyperexponential RDE identity D(q*exp(g))=exp(g)*(Dq+q*Dg) before exact-core construction",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
	}
	// The affine-radical rationalization routes are theorem substitutions for
	// genus-zero branch-point families. They must run before the broader structured
	// radical-sum candidates, because those generic candidates may recursively try
	// expensive compositum/Hermite paths before discovering the same rationalizing
	// substitution.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
		for _, h := range []struct {
			method  string
			reason  string
			details string
			fn      func(ast.Expr, string) (string, bool)
		}{
			{
				"symbolic-quadratic-branch-hermite-reduction",
				"reduced polynomial numerators over repeated symmetric quadratic branch factors before exact-core construction",
				"skipped: theorem-certified by the checked congruence Q*U'-(m-1/2)*Q'*U=P modulo Q at each decreasing pole order, followed by quadratic polynomial reduction on the original root sheet",
				tryIntegrateSymbolicQuadraticBranchPole,
			},
			{
				"affine-product-pole-hermite-reduction",
				"reduced P(x)/(L(x)^m*sqrt(l1)*sqrt(l2)) in the quadratic subfield before general rationalization",
				"skipped: theorem-certified by the checked affine-power denominator identity, degree-decreasing polynomial and repeated-pole Hermite identities in y^2=a*x^2+b*x+c, and dx/(L*y)=-2*du/(h*u^2+k) with u=sqrt(l1)/sqrt(l2); original root branches are retained",
				tryIntegrateAffineProductPoleSymbolic,
			},
			{
				"symbolic-quadratic-laurent-hermite-reduction",
				"reduced repeated origin poles of a Laurent polynomial over a symmetric quadratic root",
				"skipped: theorem-certified by reduction modulo the original quadratic minimal polynomial, the checked monomial denominator, and decreasing polynomial and affine-pole Hermite identities; the original root sheet is retained",
				tryIntegrateSymbolicQuadraticLaurent,
			},
			{
				"even-quadratic-differential-descent",
				"descended R(x^2) dx/sqrt(a+b*x^2) to a rational differential before general algebraic integration",
				"skipped: theorem-certified by reduction modulo y^2=a+b*x^2, checked even parity, x^2=a*t^2/(1-b*t^2), dx/y=dt/(1-b*t^2), and the rational image solver's exact Hermite certificate; t=x/y preserves the original root sheet",
				tryIntegrateEvenQuadraticDifferential,
			},
			{
				"quadratic-radical-imaginary-poles",
				"split the parameter-free pole pair u = +-i off A(u)/sqrt(Q(u)) with Q a parametric quadratic and integrated it by the closed form for a linear pole, before exact-core construction",
				"skipped: theorem-certified by the exact partial fraction A = A0 + (gamma*u+delta)/(u^2+1) over Q[params] (reduction modulo the monic u^2+1), the algebraic identity d/du[-(1/s)*log((2Q(r)+Q'(r)(u-r)+2*s*sqrt(Q))/(u-r))] = 1/((u-r)*sqrt(Q)) with s^2 = Q(r), r = +-i, and the branch-aware complex-AD certificate of the assembled answer",
				tryIntegrateQuadraticRadicalImaginaryPoles,
			},
			{
				"sqrt-quadratic-ostrogradsky",
				"reduced N(u)/(u^k*Q^m*sqrt(Q)) with Q a parametric quadratic by the Ostrogradsky ansatz V*sqrt(Q)/(u^a*Q^m) + lambda*int du/(u*sqrt(Q)) + mu*int du/sqrt(Q), a linear system over Q(params), before exact-core construction",
				"skipped: theorem-certified by the polynomial identity N*u^(a+1-k) = V'*u*Q - a*V*Q + (1/2-m)*V*u*Q' + lambda*u^a*Q^m + mu*u^(a+1)*Q^m solved over Q(params) (unique: y = sqrt(Q) is not rational), the closed forms of int du/(u*sqrt(Q)) and int du/sqrt(Q) for any branch of the constant roots, and the branch-aware complex-AD certificate of the assembled answer",
				tryIntegrateSqrtQuadraticOstrogradsky,
			},
			{
				"two-affine-power-mobius-rationalization",
				"used the two-branch-point Mobius substitution for R(x)*(a+b*x)^alpha*(c+d*x)^beta before exact-core construction",
				"skipped: theorem-certified by u=(a+b*x)/(c+d*x), x=(a-c*u)/(d*u-b), and u=v^D clearing rational exponents",
				tryIntegrateTwoAffinePowerMobiusSymbolic,
			},
			{
				"multi-linear-power-partial-fractions",
				"integrated N(x)/∏(αᵢ+βᵢ·x)^nᵢ via truncated power-series partial fractions over the parameter field (every pole is rational over K, so no root-finding is needed; a multiplied-out denominator is first split into linear powers by its parameter contents) before exact-core construction",
				"skipped: theorem-certified by the exact partial-fraction identity P·D + Σ principal parts == N proved in-handler over the parameter field (the power-rule integration of the proved terms is exact by construction); must run before tryStructuredPreExactOutcome's generic rational root-sum theorem, which otherwise emits an unresolved Σ_root form for this already-factored shape, and before the exact core's partial-fraction combine step, which swells super-exponentially on repeated-power parametric denominators (bead Ferratica-lw2k)",
				tryIntegrateMultiLinearPowerPartialFractions,
			},
			{
				"rational-over-even-quadratic-power",
				"integrated N(u)/(u^k·(B2·u²+B0)^n) via exact partial fractions over the parameter field with the ∫1/Q^j recurrence bottoming at arctan (every pole is u=0 or the parameter-rational conjugate pair; no residue reduction)",
				"skipped: theorem-certified by the exact partial-fraction identity plus the closed-form term integrals; must run before the exact core's subresultant residue reduction, which swells super-exponentially on the parametric even-quadratic tower (bead Ferratica-mmbr)",
				tryIntegrateRationalOverEvenQuadraticPower,
			},
		} {
			if special, ok := h.fn(parsed, variable); ok && strings.TrimSpace(special) != "" {
				special = normalizeKeptPatternResult(special)
				if themed := newServicePreExactTheoremSuccess(
					opts,
					expr,
					variable,
					normalizeRedundantSymbolParens(special),
					h.method,
					h.reason,
					h.details,
				); themed != nil {
					return themed, nil
				}
			}
		}
	}
	if opts.integrationDeadlineExpired() {
		return nil, errIntegrationTimeLimit
	}
	// A radical of a tangent with x outside it (integrate_tangent_radical_reparametrization.go): the
	// pre-exact routes below have no algorithm for it, and integration by parts there grows without bound.
	if outcome, ok := integrateByTangentRadicalReparametrization(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	if outcome, ok := tryStructuredPreExactOutcome(expr, variable, opts, structuredTracer, userTracer); ok {
		// A nil outcome with ok=true is the candidate walk's cooperative-deadline
		// sentinel: the pre-exact stage aborted mid-walk without reaching a verdict.
		if outcome == nil {
			return nil, errIntegrationTimeLimit
		}
		suppressDefinitivelyWrongRadicalResult(outcome, expr, variable, opts.Verify)
		return outcome, nil
	}
	// The first Euler substitution for a half-integer power of d + e*x + f*sqrt(Q), e^2 = alpha*f^2
	// (integrate_nested_euler_radical.go, batch 09): after the pre-exact walk, whose nested-radical candidates and
	// rationalizations own the plain cases (x/sqrt(1+sqrt(x^2+1)), 1/(1+sqrt(x+sqrt(1+x^2)))), and before the
	// core, which allocated hundreds of GB in the degree-4 tower of (d+e*x+f*sqrt(a+b*x+e^2*x^2/f^2))^(5/2).
	if outcome, ok := nestedEulerRadicalPreCoreOutcome(expr, variable, opts, userTracer); ok {
		return outcome, nil
	}
	// Pre-core fast paths for patterns the exact core spends a long time on before declining:
	// ∫ w(u)·R(x) (inverse-trig/log × proper-rational, by parts) and F(x,√(c·x+a),√(c·x+b)) with
	// an inverse-trig (reciprocal substitution t=√(c·x+b)−√(c·x+a)). Both self-verify numerically
	// and decline fast on non-matching input, so running them before the core is safe and avoids
	// a multi-second tower build that would only end in non-elementary.
	if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
		for _, h := range []struct {
			method string
			fn     func(ast.Expr, string) (string, bool)
		}{
			{"formal-negative-definite-trig-carrier", tryIntegrateFormalNegativeDefiniteTrigCarrier},
			{"primitive-hyperbolic-carrier-substitution", tryIntegratePrimitiveHyperbolicCarrier},
			{"mixed-hyperbolic-carrier-substitution", tryIntegrateMixedHyperbolicCarrier},
			{"primitive-log-algebraic-pullback", tryIntegrateLogAlgebraicPullback},
			{"polynomial-over-linear-power", tryIntegratePolynomialOverLinearPower},
			{"linear-radical-rationalization", tryIntegrateRationalOfSqrtLinearSymbolic},
			// The same rationalization for one radical of any index of an affine radicand whose
			// coefficients involve i, integrated over Q(i) by the base case (klwpd).
			{"imaginary-linear-radical-rationalization", tryIntegrateLinearRadicalOverImaginaryUnit},
			{"affine-square-root-product-rationalization", tryIntegrateAffineSqrtProductSymbolic},
			{"nested-asinh-radical-rationalization", tryIntegrateNestedAsinhRadicalSymbolic},
			{"symmetric-symbolic-quadratic-inverse-sqrt", tryIntegrateSymmetricSymbolicQuadraticInverseSqrt},
			{"two-linear-radical-reciprocal-substitution", tryIntegrateTwoLinearRadicalReciprocal},
			{"inverse-trig-times-rational-by-parts", tryIntegrateInverseTrigTimesRationalIBP},
			// Preserve dedicated reductions and their canonical output first.
			// Use the source AST: trig normalization can manufacture a different
			// algebraic image whose branches need the carrier's own transport.
			{"radical-rational-subfield-descent", tryIntegrateRadicalRationalPullback},
		} {
			if special, ok := h.fn(parsed, variable); ok && strings.TrimSpace(special) != "" {
				// Acceptance gate (Ferratica-23vv). "Self-verifying" is the route's own claim:
				// these outcomes carried Verified=true and NO Verification record at all. They run no
				// check the gate may trust, so the independent refuter examines the string and only an
				// allowlisted method ships (with a theorem-certificate record in place of the missing
				// one); every other one declines to the exact core.
				formatted := normalizeRedundantSymbolParens(special)
				ver, accepted := acceptLastResortPreExact(opts, h.method,
					"integrated by a self-verifying substitution / by-parts route before exact-core construction",
					expr, formatted, variable)
				if !accepted {
					continue
				}
				return &IntegrationOutcome{
					Expr:      expr,
					Variable:  variable,
					Formatted: formatted,
					Certificate: &IntegrationCertificate{
						Engine:       "service-preexact-candidate",
						Method:       h.method,
						Verified:     ver.Certifies(),
						Verification: ver,
						Reason:       "integrated by a self-verifying substitution / by-parts route before exact-core construction",
					},
					Status:    IntegrationStatusSuccess,
					Semantics: successSemantics(ver),
				}, nil
			}
		}
	}
	// Sign-carrier repair (sign_carrier_repair.go, Ferratica-23vv): a candidate that an
	// acceptance gate REFUTED for this integrand is repaired to (f/D(G))*G when f^2 = D(G)^2 holds
	// exactly, before the exact core runs (the refuted candidate would have shipped in this slot).
	if repaired, ok := trySignCarrierRepairStage(expr, variable, opts); ok {
		return repaired, nil
	}
	var exactTracer Tracer = NoOpTracer{}
	if structuredTracer != nil {
		exactTracer = structuredTracer
	}

	if opts.integrationDeadlineExpired() {
		return nil, errIntegrationTimeLimit
	}
	// A mixed tower whose only algebraic generator is a radical of a LINEAR radicand is pulled
	// back to the rational function field K(y), y^n = alpha*x + beta, before the exact core
	// builds a tower with that radical under the transcendental generators -- a tower the
	// sources do not cover (integrate_linear_radical_reparametrization.go, Ferratica-cgs9b).
	if outcome, ok := integrateByLinearRadicalReparametrization(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// Radicals of different radicands, one of them affine: the same change of variable lowers the degree of the
	// radical field and leaves the other radicals (integrate_unlike_radicals.go).
	if outcome, ok := integrateByUnlikeRadicalBaseChange(expr, variable, opts, tracers...); ok {
		return outcome, nil
	}
	// Symbolic powers of linear forms in tan/cot times a rational function of it: the special-image route before the
	// core, only where no elementary antiderivative exists (Bronstein Thm 5.9.1 + Lemma 6.1.1, proved per integrand);
	// the core grinds on the exp-of-log tower and the route was never reached (integrate_trig_tangent_two_powers_precore.go,
	// Ferratica-at9jm.5). Outermost request only.
	if outcome, ok := trigTangentSpecialImagePreCoreOutcome(expr, variable, opts, userTracer); ok {
		return outcome, nil
	}
	// Three or more symbolic power bases times a polynomial: the Risch DE of Bronstein Thm 5.9.1 over C(x), decided
	// by exact linear algebra at a rational parameter point before the core builds its exp-of-log tower
	// (integrate_power_image_precore.go, Ferratica-fywtx). Only a proof is used; a decline changes nothing.
	if outcome, ok := powerImagePolynomialCofactorPreCoreOutcome(expr, variable, opts); ok {
		return outcome, nil
	}
	// The same equation when it HAS a solution: solved over Q(params) and returned as the elementary answer after
	// verification (power_image_polynomial_cofactor_solve.go, Ferratica-2d86r). A decline changes nothing.
	if outcome, ok := powerImagePolynomialCofactorSolvedOutcome(expr, variable, opts); ok {
		return outcome, nil
	}
	// Products of powers in sin/cos of one affine argument, or in x and sqrt(d/x), whose image under t = sin or
	// u = sqrt(d/x) is PROVED to have no elementary antiderivative: answered in Appell F1 through the image, or
	// returned as that verdict (integrate_power_image_substitution.go, Ferratica-fywtx). A nested request gets
	// the verdict only (Ferratica-2d86r).
	if outcome, ok := powerImageSubstitutionPreCoreOutcome(expr, variable, opts, userTracer); ok {
		return outcome, nil
	}
	core, err := integrateExprExactCore(expr, variable, opts, exactTracer)
	if err != nil {
		// Fallback for parametric quadratic-radical curves the generic algebraic core cannot
		// reduce: when g(x) in y²=g factors over the parameter field (e.g. sqrt(x²-a²)/x⁴,
		// x²-a²=(x-a)(x+a)) the curve is reducible/singular and HermiteReduce fails
		// ("PolyModInverse: elements are not coprime"). Euler's substitution integrates such
		// R(x,sqrt(quadratic)) exactly. Run it ONLY here, on core failure, so the cases the core
		// already handles cleanly (e.g. sqrt(x²-a²)/x², 1/sqrt(x²+a²)) are left untouched.
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateRationalOfSqrtQuadraticSymbolicNormalized(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the synthetic "verified by exact
				// differentiation" record below was written by this caller, not produced by a
				// check. The gate replaces it with what the independent refuter and the allowlist
				// actually establish.
				if verification, accepted := acceptLastResortPreExact(opts, "rational-sqrt-quadratic-euler-symbolic",
					"exact differentiation after symbolic Euler rationalization of a reducible parametric quadratic-radical curve",
					expr, normalizeRedundantSymbolParens(res), variable); accepted {
					return &IntegrationOutcome{
						Expr:      expr,
						Variable:  variable,
						Formatted: normalizeRedundantSymbolParens(res),
						Certificate: &IntegrationCertificate{
							Engine:       "exact-core-fallback",
							Method:       "rational-sqrt-quadratic-euler-symbolic",
							Verification: verification,
							Verified:     verification.Certifies(),
							Reason:       "generic algebraic core failed on a reducible parametric quadratic-radical curve; integrated by the Euler substitution and certified by differentiation",
						},
						Status:    IntegrationStatusSuccess,
						Semantics: successSemantics(verification),
					}, nil
				}
			}
		}
		// Targeted fallback: the exact (Risch) core ERRORED rather than returning a
		// non-elementary verdict — e.g. Hermite reduction on a SPECIAL factor like the
		// Weierstrass denominator (1+u²)^n for P(x)·trig(k·x)^n with a symbolic frequency k
		// ("extended diophantine failed: c not in ideal generated by a and b"). That family
		// is elementary and integrated exactly by the symbolic-frequency trig-polynomial
		// route; run only it here (mirroring the sqrt-quadratic fallback above) so the broad
		// string cascade is not invoked on unrelated core-error inputs.
		// Targeted fallback: the core errored on a HYPERBOLIC tower it declined to rewrite —
		// "hyperbolic trig rewrite via exp is only supported with no existing extensions"
		// (trig_preprocess.go, which would otherwise discard the existing extensions) or
		// "mixed arguments in trig functions not supported". Both are restrictions of that one
		// rewrite, not proofs of non-elementarity: expanding cosh/sinh/tanh to exponentials at
		// the AST level is an exact identity that sidesteps both, since it needs no extension
		// surgery and does not care whether the arguments share a common frequency. It
		// integrates cosh(x)*cosh(x/2)*sinh(x/3) immediately, where the builder refuses exp(x/3)
		// next to exp(x/2). cosh(x)cosh(2x)cosh(3x) came here until the field rewrite covered
		// every argument of a function; the core integrates it now (Ferratica-ouwe9).
		//
		// STRUCTURALLY GATED to hyperbolic POLYNOMIALS (sums/products/integer powers of
		// hyperbolic calls, no division and no fractional power). That is exactly the family
		// the expansion turns into a finite exponential Laurent polynomial, which integrates
		// termwise. Quotient/radical hyperbolic integrands — tanh(x)^5/sech(x)^4,
		// (cosh^3-sinh^3)/(cosh^3+sinh^3), sinh(x)^2*sinh(2x)/(1-sinh(x)^2)^(3/2) — expand into
		// exponential RATIONAL functions whose Risch/Hermite reduction grinds, so admitting
		// them traded a fast clean error for a hang (measured). A cooperative TimeLimit does
		// NOT bound them, so the gate is structural rather than temporal. Recursion is
		// impossible: the expanded expression carries no hyperbolic call.
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && isHyperbolicPolynomial(parsed) {
			if expanded := rewriteHyperbolicCallsToExponential(cloneExprAST(parsed)); expanded != nil {
				expandedStr := strings.TrimSpace(formatExpr(expanded))
				if expandedStr != "" && !containsHyperbolicCall(expanded) {
					subOpts := &IntegrateOptions{
						AllowSplit:      true,
						AllowHeuristics: true,
						Verify:          true,
						DisplayMode:     opts.DisplayMode,
						Params:          opts.Params,
						TimeLimit:       hyperbolicExpFallbackTimeLimit,
					}
					if sub, subErr := hyperbolicExpFallbackIntegrate(expandedStr, variable, subOpts); subErr == nil && sub != nil {
						got := strings.TrimSpace(sub.Formatted)
						if got != "" && !isNonElementaryOutputString(got) && !containsExposedInternalVar(got, variable) &&
							verifyAntiderivativeNumeric(expr, got, variable, opts.Params) {
							// The exponential-tower sub-answer is this answer: the expansion is an exact identity of
							// functions, so the label of the hyperbolic outcome is the label of the sub-outcome. It
							// is Verified only when the sub-outcome is (its own record certifies got against the
							// expanded integrand); a sub-outcome that shipped pending review (Ferratica-6mvdk)
							// or without a certifying record (skipped, a numeric sample) leaves this one pending
							// review too. The numeric derivative gate above is a real-axis SAMPLE and only decides
							// whether the answer ships, never the label (Ferratica-x3lna, Ferratica-b6rkh:
							// the label used to be !subPending, i.e. Verified after nothing but that gate). It carries
							// no Verification record, as before, so outer routes still do not take it as inner evidence.
							subCertified := sub.Certificate != nil && sub.Certificate.Verified && !outcomeIsPendingReview(sub)
							reason := "the hyperbolic-to-exponential field rewrite declined (existing extensions, or mixed arguments); expanded cosh/sinh/tanh to exponentials exactly and integrated in the resulting exponential tower"
							if subCertified {
								reason += ", whose answer carries its own certificate against the expanded integrand"
							} else {
								reason += "; the exponential-tower answer is not certified, and the numeric derivative gate it passed is a real-axis sample, not a certificate"
							}
							return &IntegrationOutcome{
								Expr:      expr,
								Variable:  variable,
								Formatted: normalizeRedundantSymbolParens(got),
								Certificate: &IntegrationCertificate{
									Engine:   "exact-core-fallback",
									Method:   "hyperbolic-to-exponential-expansion",
									Verified: subCertified,
									Reason:   reason,
								},
								Status:    IntegrationStatusSuccess,
								Semantics: pendingSemantics(!subCertified),
							}, nil
						}
					}
				}
			}
		}
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegratePolyTimesTrigSymbolicFreq(parsed, variable); ok && strings.TrimSpace(res) != "" {
				// Acceptance gate (Ferratica-23vv): Verified=true with no Verification record.
				if ver, accepted := acceptLastResortPreExact(opts, "poly-times-trig-symbolic-frequency",
					"the y=k·x reduction to the rational-frequency trig-polynomial route",
					expr, normalizeRedundantSymbolParens(res), variable); accepted {
					return &IntegrationOutcome{
						Expr:      expr,
						Variable:  variable,
						Formatted: normalizeRedundantSymbolParens(res),
						Certificate: &IntegrationCertificate{
							Engine:       "exact-core-fallback",
							Method:       "poly-times-trig-symbolic-frequency",
							Verified:     ver.Certifies(),
							Verification: ver,
							Reason:       "generic algebraic core errored on a Weierstrass special-factor tower; integrated by the y=k·x reduction to the rational-frequency trig-polynomial route",
						},
					}, nil
				}
			}
			// Targeted fallback: log-of-trig carriers (cos(x)·log(sin x)·sinⁿx) crash the
			// exact core's primitive tower in HermiteReduce's extended diophantine
			// (Ferratica-6hw7), yet the u=sin/cos derivative substitution reduces
			// them to elementary uⁿ·log(u) images. The route self-verifies (exact carrier
			// certificate or global numeric derivative gate) before returning.
			if exprContainsLogOfTrigCall(parsed, variable) {
				if res, ok := tryIntegrateTrigOddCofactorSubstitution(parsed, variable); ok && strings.TrimSpace(res) != "" {
					// Acceptance gate (Ferratica-23vv): Verified=true with no Verification record.
					if ver, accepted := acceptLastResortPreExact(opts, "trig-derivative-log-substitution",
						"the exact u=sin/cos derivative substitution on a log-of-trig primitive tower",
						expr, normalizeRedundantSymbolParens(res), variable); accepted {
						return &IntegrationOutcome{
							Expr:      expr,
							Variable:  variable,
							Formatted: normalizeRedundantSymbolParens(res),
							Certificate: &IntegrationCertificate{
								Engine:       "exact-core-fallback",
								Method:       "trig-derivative-log-substitution",
								Verified:     ver.Certifies(),
								Verification: ver,
								Reason:       "generic algebraic core errored on a log-of-trig primitive tower; integrated by the exact u=sin/cos derivative substitution and verified before returning",
							},
						}, nil
					}
				}
			}
		}
		// A typed refusal of the field builder (a dependent tangent that is algebraic but not
		// rational over the generators, Bronstein Cor 9.3.2 / p.292; or an inconclusive log
		// structure check, Cor 9.3.1) is a DECLINE, not a failure of the request: report it as
		// unsupported (printed "Undecided"), never as an error and never as a verdict
		// (Ferratica-0y53q.2).
		if errors.Is(err, ErrTangentNotRepresentable) || errors.Is(err, errLogStructureInconclusive) {
			return &IntegrationOutcome{
				Expr:      expr,
				Variable:  variable,
				Formatted: UndecidedIntegralText,
				Certificate: &IntegrationCertificate{
					Engine: "exact-core",
					Method: "field-construction-declined",
					Reason: "declined: " + err.Error(),
				},
				Status:    IntegrationStatusUnsupported,
				Semantics: IntegrationSemanticUnsupported,
			}, nil
		}
		return nil, err
	}

	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		ExactResult:    core.Result,
		Derivation:     core.Derivation,
		Assumptions:    core.Assumptions,
		Extensions:     core.Extensions,
		UsedHeuristics: core.UsedHeuristics,
		Certificate: &IntegrationCertificate{
			Engine:       "exact-core",
			Method:       core.Method,
			Verification: core.Verification,
			Verified:     core.Verification.Certifies(),
		},
		Trace: structuredTraceEntries(structuredTracer),
	}
	outcome.Certificate.TraceEntries = len(outcome.Trace)
	if core.Verification != nil && core.Verification.IsSkipped() {
		outcome.Certificate.Reason = core.Verification.Details
	}
	// A certified non-elementary verdict from the algebraic core (first/second-kind
	// obstruction, infinity-divisor non-torsion, ...) upgrades the outcome from an
	// unsupported-looking miss to a PROVED non-elementary classification.
	if core.Result != nil && !core.Result.IsElementary &&
		core.Result.NonElementaryReason != "" && outcome.Certificate.Reason == "" {
		outcome.Certificate.Reason = core.Result.NonElementaryReason
	}
	if exactFormatted, ver, method, ok := tryFormatExactPrimitiveSpecialResult(expr, variable, core, opts, structuredTracer); ok {
		outcome.Formatted = exactFormatted
		outcome.Certificate.Engine = "exact-core"
		outcome.Certificate.Method = method
		outcome.Certificate.Verification = ver
		outcome.Certificate.Verified = ver.Certifies()
		if ver != nil && ver.IsSkipped() {
			outcome.Certificate.Reason = ver.Details
		} else {
			outcome.Certificate.Reason = "formatted from exact primitive-generator result without exposing internal tower variables"
		}
	}
	if core.Result != nil && core.Result.NonElementaryPart != nil {
		outcome.Residuals = append(outcome.Residuals, IntegrationResidual{
			Expr:     core.Result.NonElementaryPart.String(),
			Variable: variable,
			Reason:   "non-elementary residual from exact core",
		})
	}

	if opts.AllowHeuristics {
		if structured, ok := tryStructuredSpecialFunctionOutcome(expr, variable, core, opts, structuredTracer); ok {
			suppressDefinitivelyWrongRadicalResult(structured, expr, variable, opts.Verify)
			return structured, nil
		}
		// The leading-coefficient obstruction rules out elementary integration
		// by parts in this tower (Bronstein §5.8). For logarithmic inputs try
		// the constructive pole-by-pole polylogarithm reduction before forming
		// a cofactor primitive in a larger splitting field.
		elementaryObstructed := core.Result.hasPrimitiveLimitedIntegrationObstruction()
		if elementaryObstructed && !opts.integrationDeadlineExpired() {
			*triedLogPolylog = true
			if logPoly, ok := logPolylogFallbackOutcome(expr, variable, nil, opts, userTracer); ok {
				return logPoly, nil
			}
		}
		if shouldBypassHeuristicFormattingAfterExactCore(core) {
			if outcome.Formatted == "" && core.Result != nil {
				outcome.Formatted = formatExactCoreForService(core, variable, opts)
				if outcome.Formatted == "" {
					outcome.Formatted = FormatIntegrationResultWithMode(core.Result, variable, opts.DisplayMode)
				}
			}
			replayStructuredTraceToUserTracer(structuredTracer, userTracer, expr, variable, outcome.Formatted)
		} else {
			exactFormatted := ""
			exactComparison := ""
			if outcome.Formatted != "" {
				exactFormatted = strings.TrimSpace(outcome.Formatted)
			} else if core.Result != nil {
				exactFormatted = strings.TrimSpace(FormatIntegrationResultWithMode(core.Result, variable, opts.DisplayMode))
			}
			if exactFormatted != "" {
				exactComparison = normalizeServiceFormattedForComparison(exactFormatted)
			}
			heuristicTracer := structuredTracer
			if heuristicTracer == nil {
				// Even when public trace collection is disabled, retain the internal
				// theorem certificate emitted by an exact string-level route.
				heuristicTracer = NewStructuredTracer(variable)
			}
			heuristicExecutionTracer := newFanoutTracer(userTracer, heuristicTracer)
			if opts.integrationDeadlineExpired() {
				return nil, errIntegrationTimeLimit
			}
			// A proved Theorem 5.9.1 obstruction also excludes every elementary antiderivative, so
			// the parallel-Risch searches downstream are skipped on it too (Ferratica-resle:
			// one Phase 4 call ran 451 s after the core proved the obstruction in 0.1 s). It does
			// not select the polylogarithm fallback above, which is for logarithmic towers.
			liouvilleObstructed := elementaryObstructed || core.Result.hasProvedHyperexponentialObstruction(core.Field) ||
				core.Result.provesNoElementaryIntegral()
			// So does the proof by constant rescaling (exp_radical_constant_rescale_verdict.go,
			// Ferratica-k4jxt); its verdict is returned at the end of the pipeline. It is
			// asked only when the core has no elementary answer: with one, the image is elementary
			// too and sending it to the core is wasted work (5 s on one request).
			if !liouvilleObstructed && (core.Result == nil || !core.Result.IsElementary) {
				liouvilleObstructed = expRadicalRescaleExcludesElementary(expr, variable, opts)
			}
			finding := coreOpen
			if liouvilleObstructed {
				finding = coreObstructed
			} else if _, answered := certifiedCoreAnswerFor(core, variable, opts, ""); answered {
				finding = coreAnswered
			} else {
				finding = opts.known.about(expr, variable)
			}
			outcome.finding = finding
			formatted, err := secondPassAfterCore(expr, variable, opts.Params, opts.AllowSplit, opts.DisplayMode, opts.integrationDeadline(), opts.routeWorkContext(), finding, heuristicExecutionTracer)
			if err != nil {
				return nil, err
			}
			formatted = normalizeRedundantSymbolParens(formatted)
			// The second pass may improve on the core's verified answer; it may not remove it
			// (exact_core_answer_kept.go, Ferratica-11w7i).
			if kept, ok := certifiedCoreAnswerFor(core, variable, opts, formatted); ok {
				formatted = normalizeRedundantSymbolParens(kept)
				heuristicExecutionTracer.AddStep("Exact core answer kept",
					"The string pipeline ended without an antiderivative, and the exact core holds one it verified. The core's answer stands.", formatted)
			}
			formattedComparison := normalizeServiceFormattedForComparison(formatted)
			outcome.Formatted = formatted
			if exactComparison == "" || formattedComparison != exactComparison {
				outcome.UsedHeuristics = true
			}
			appendServiceHeuristicTrace(structuredTracer, exactFormatted, formatted)
			if strings.TrimSpace(formatted) != "" &&
				formatted != "Non-elementary integral" &&
				opts.Verify &&
				(exactComparison == "" || formattedComparison != exactComparison) {
				var ver *VerificationResult
				if exactCertificate, certified := heuristicTracer.ExactHeuristicCertificate(); certified {
					ver = newVerified(exactCertificate.Reason)
					outcome.Certificate.Engine = "exact-string-route"
					outcome.Certificate.Method = exactCertificate.Method
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = exactCertificate.Reason
				} else {
					ver = verifyHeuristicAfterExactCore(expr, formatted, variable, core)
					// A sampled two-tuple pass (VerdictInstantiated) is not a certificate of the shipped
					// string. Try the exact field certificate of that string first, as acceptPreExactCandidate
					// step (3a) does; when neither certificate applies the sampled record is promoted as it
					// stands and the outcome is labelled pending review (Ferratica-ngb1i).
					//
					// DELIBERATE DIFFERENCE from the other sample (Sampled() covers both elsewhere): a
					// finite-difference sample (VerdictNumericallyConsistent, Ferratica-x3lna) is
					// promoted as it stands, with no certificate attempt. It comes out of
					// VerifyByDifferentiation's own numeric rescue, which runs after the symbolic comparison
					// was inconclusive, and the transcendental tier of exactFieldCertificateForShippedString
					// re-runs exactly that VerifyByDifferentiation call: the repeat is deterministic, so it
					// could only double the cost of the answer (the cost trap of the 23vv sample rule in
					// acceptPreExactCandidate step (3a)). An instantiation pass is checked at parameter-free
					// tuples, and the certificate is the first check of the parametric string itself.
					if ver.Instantiated() {
						if cert, _, ok := exactFieldCertificateForShippedString(expr, formatted, variable); ok {
							ver = cert
						}
					}
					if shouldPromoteHeuristicVerification(outcome.Certificate, ver) {
						outcome.Certificate.Engine = "service-heuristic"
						outcome.Certificate.Verification = ver
						outcome.Certificate.Verified = ver.Certifies()
						if ver != nil && ver.IsSkipped() {
							outcome.Certificate.Reason = ver.Details
						} else {
							outcome.Certificate.Reason = ""
						}
					}
				}
				appendServiceVerificationTrace(structuredTracer, ver)
			}
		}
	} else if core.Result != nil {
		// The service's formatter writes the generators of the tower as the functions they stand for.
		// The bare formatter left t1 for log(x) in the answer, and the refuter, which read it as a
		// parameter, then withheld a correct answer (Ferratica-zm7jq).
		if outcome.Formatted == "" {
			outcome.Formatted = formatExactCoreForService(core, variable, opts)
		}
		if outcome.Formatted == "" {
			outcome.Formatted = FormatIntegrationResultWithMode(core.Result, variable, opts.DisplayMode)
		}
	}

	// The independent branch-safe rejection of a definitively-wrong radical candidate must
	// run BEFORE the last-resort fallback chain below: every fallback gates on the
	// non-elementary verdict, and a wrong heuristic candidate that is only wiped AFTER the
	// chain would mask them all (observed on ∫(1/x+x)/√((x−2)(x+1)³) dx: the heuristic's
	// unverifiable primitive occupied Formatted, the square-factor reduction never ran,
	// and the suppression then reported non-elementary — Ferratica-sfz4). The
	// fallbacks self-verify, and the suppression is idempotent, so re-running it at the
	// end of the chain remains sound for whatever the chain produces.
	suppressDefinitivelyWrongRadicalResult(outcome, expr, variable, opts.Verify)

	// lastResortPendingReview is set when one of the three fallbacks below that keep the CORE's
	// Verification (they never replaced it) shipped on a pending-review record (Ferratica-6mvdk).
	// Their Verified is then false, and the label is applied to Semantics after classification, without
	// swapping in the record: replacing the core's Verification would change the outcome's Status, and so
	// what the consumers that gate on Status accept.
	lastResortPendingReview := false

	// Radicals of variable-free parametric constants (e.g. sqrt(a) in 1/(a+x*sqrt(a))): the
	// generic core treats sqrt(a) as a degenerate "curve" and returns non-elementary, but the
	// integrand is rational over the constant field. Rewrite each such radical as an independent
	// constant parameter s=c^(1/Q), integrate the rewrite, verify the identity exactly in s-space,
	// and back-substitute.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateConstantRadicalRewrite(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "constant-radical-parameter-rewrite", "variable-free parametric radicals rewritten as constant parameters; antiderivative verified exactly in the rewritten parameter space", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "constant-radical-parameter-rewrite"
					outcome.Certificate.Verified = ver.Certifies()
					lastResortPendingReview = lastResortPendingReview || ver.Unreviewed()
					outcome.Certificate.Reason = "variable-free parametric radicals rewritten as constant parameters; antiderivative verified exactly in the rewritten parameter space"
				}
			}
		}
	}

	// Fractional powers of one common LINEAR radicand (e.g. x^3*(a+b*x)^(1/3)): genus 0 —
	// u=w^(1/Q) rationalizes exactly; the generic core's parametric integral-basis descent
	// declines these and the cascade would otherwise ship "Non-elementary integral" for
	// elementary Chebyshev-family integrands.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateLinearRadicandRationalize(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "linear-radicand-rationalization", "fractional powers of a common linear radicand rationalized by u=w^(1/Q); antiderivative verified exactly in u-space", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "linear-radicand-rationalization"
					outcome.Certificate.Verified = ver.Certifies()
					lastResortPendingReview = lastResortPendingReview || ver.Unreviewed()
					outcome.Certificate.Reason = "fractional powers of a common linear radicand rationalized by u=w^(1/Q); antiderivative verified exactly in u-space"
				}
			}
		}
	}

	// Fractional powers of TWO distinct LINEAR radicands whose exponents sum to an integer (e.g.
	// (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4), or (2+x)^(3/2)/(3-x)^(5/2)) — genus 0: t=(w1/w2)^(1/Q)
	// rationalizes exactly. The generic core (and the parametric parallel-Risch heuristic, which
	// this family can send into a dense multivariate-GCD spin) either declines or times out on
	// these; the substitution is always elementary when the u-integral is.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateTwoLinearRadicandQuotient(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "two-linear-radicand-quotient-rationalization", "two linear radicands with integer exponent sum rationalized by t=(w1/w2)^(1/Q); antiderivative verified exactly in t-space", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "two-linear-radicand-quotient-rationalization"
					outcome.Certificate.Verified = ver.Certifies()
					lastResortPendingReview = lastResortPendingReview || ver.Unreviewed()
					outcome.Certificate.Reason = "two linear radicands with integer exponent sum rationalized by t=(w1/w2)^(1/Q); antiderivative verified exactly in t-space"
				}
			}
		}
	}

	// Last-resort fallback for parametric R(x,sqrt(quadratic)) the generic algebraic core neither
	// errors on nor solves — it returns a non-elementary verdict even though such curves are genus 0
	// and always elementary (e.g. sqrt(a^2-x^2)/x^2). Euler's substitution integrates them exactly;
	// the candidate self-verifies by differentiation, and the guard leaves genuine results untouched.
	// It also runs when the core DID answer but could not certify its answer at the string level
	// (a parametric RootSum whose re-verification is skipped, reported as unsupported): the
	// candidate then goes through the same acceptance gate as always, and replaces the core's
	// answer only when that gate accepts it. Without this, the core's tangent-orbit RootSum for
	// ∫dx/((d+e·x)²·sqrt(a+c·x²)) over Q(a,c,d,e) pre-empted the Euler route's accepted answer
	// (Ferratica-47d15).
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" || outcomeIsUncertifiedCoreAnswer(outcome) {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateRationalOfSqrtQuadraticSymbolicNormalized(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "rational-sqrt-quadratic-euler-symbolic", "verified by exact differentiation after symbolic Euler rationalization", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "rational-sqrt-quadratic-euler-symbolic"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic algebraic core returned non-elementary for a parametric quadratic-radical curve; integrated by the Euler substitution and certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback for x·R(x²)/sqrt(Q(x²)) — an odd cofactor over a
	// biquadratic (EVEN quartic) radical. The core integrates these for concrete rational
	// coefficients (genus-zero quartic curve) but returns non-elementary with symbolic
	// coefficients; the exact substitution u=x² reduces them to the parametric
	// sqrt-quadratic case handled above. RUBI/Hearn family, e.g.
	// ∫r/sqrt(−α²+2e·r²−2k·r⁴) dr (Ferratica).
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateOddCofactorEvenSqrtQuadratic(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "odd-cofactor-even-sqrt-quadratic-u-substitution", "verified after the exact u=x^2 reduction to a parametric sqrt-quadratic Euler integral", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "odd-cofactor-even-sqrt-quadratic-u-substitution"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic algebraic core returned non-elementary for x*R(x^2)/sqrt(quadratic in x^2); reduced by u=x^2 and integrated by the (symbolic) Euler substitution, certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback for sqrt radicands with SQUARE polynomial factors:
	// P = S²·Q by Yun's decomposition gives sqrt(P) = |S|·sqrt(Q), reducing e.g. the
	// quartic radical of ∫(1/x+x)/sqrt((x−2)(x+1)³) dx to the plain sqrt-quadratic
	// (x+1)·sqrt(x²−x−2) that the pipeline already integrates. The route emits either
	// the direct or the sign-carrying (sqrt(P)/S) candidate, each gated by the
	// branch-safe numeric derivative check (Ferratica-sfz4).
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateSquareFactorRadicalReduction(parsed, variable, opts); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "square-factor-radical-reduction", "verified by the branch-safe numeric derivative check (real samples, or both-sign complex AD of the sign-carried sqrt(P)/S form when no real sample evaluates) after the exact square-factor extraction sqrt(S²·Q) = |S|·sqrt(Q)", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "square-factor-radical-reduction"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned non-elementary for a radicand with a square polynomial factor; reduced by Yun's squarefree decomposition and certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback: affine descent of parametric radicands (Ferratica-uzrxh,
	// integrate_parameter_affine_descent.go). RUBI's parametric algebraic rows are numeric rows with
	// the variable scaled and shifted, (2+e*x)^(1/2)*(12-3*e^2*x^2)^(1/4) = (2+u)^(1/2)*(12-3*u^2)^(1/4)
	// at u = e*x; the exact core answers the parameter-free image (a rational curve whose residues at
	// infinity it reads off Puiseux expansions over Q) and declines the parametric original. The route
	// finds x = lambda*u + mu making every radicand parameter-free up to a constant, integrates the
	// image, and pushes the answer forward with the chain rule, carrying any extracted constant's
	// root-of-unity unit explicitly (locally constant, Corless-Jeffrey Thm 5).
	// Not where the integrand is proved to have no elementary antiderivative (a polynomial times half-integer
	// powers whose bases multiply to a parametric cubic, every pole at a branch point:
	// integrate_cubic_elliptic_zero_residue.go, Ferratica-asvwl). This call accepts elementary image
	// answers only and the image is the same class in other parameters, so it could only decline, after the
	// image's core ran past ten minutes on RUBI 1.2.1.2 (A+B*x)/((e*x)^(7/2)*(a+c*x^2)^(5/2)).
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil && !cubicEllipticProvesNoElementaryAntiderivative(parsed, variable) {
			if res, ok := tryIntegrateParameterAffineDescent(parsed, variable, opts); ok {
				if ver, accepted := acceptLastResortPreExact(opts, "parameter-affine-descent", "verified by the independent complex-AD refuter after the exact affine change of variable x = lambda*u + mu that removes the parameters from every radicand (chain rule, Bronstein Lemma 3.2.2); extracted constants carried with their locally constant root-of-unity units (Corless-Jeffrey Thm 5)", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "parameter-affine-descent"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned no answer for a parametric radical integrand; integrated after the affine change of variable that makes every radicand parameter-free and pushed forward by the chain rule (Ferratica-uzrxh)"
				}
			}
		}
	}

	// Companion last-resort fallback: radicals of one index n >= 3 merged into one radical of the
	// product of their radicands, the root-of-unity unit carried explicitly (Ferratica-uzrxh,
	// integrate_same_index_radical_merge.go): 1/((b*e-c*e*x)^(1/3)*(b^2+b*c*x+c^2*x^2)^(1/3)) is
	// zeta * (e*(b^3-c^3*x^3))^(-1/3), a Chebyshev binomial integral.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateSameIndexRadicalMerge(parsed, variable, opts); ok {
				if ver, accepted := acceptLastResortPreExact(opts, "same-index-radical-merge", "verified by the independent complex-AD refuter after merging the radicals of one index into the radical of the product of their radicands, with their quotient (an n-th root of unity, locally constant by Corless-Jeffrey Thm 5) carried as a factor", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "same-index-radical-merge"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned no answer for a product of radicals of one index; integrated after merging them into one radical of the product of the radicands, the locally constant quotient carried as a factor (Ferratica-uzrxh)"
				}
			}
		}
	}

	// Companion last-resort fallback: Chebyshev third-case binomial-radical pullback
	// t = x/(a+b·xⁿ)^(1/n) for ∫x^m·(a+bxⁿ)^(r/n)·N(xⁿ)/D(xⁿ) dx with (m+r+n+1)/n ∈ ℤ —
	// e.g. the RUBI pseudo-elliptic ∫(1+x⁴)^(3/4)/(2+x⁴)² dx → ∫dt/(2−t⁴)²
	// (Ferratica). Numeric-verified before adoption.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateChebyshevRadicalPullback(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "chebyshev-radical-pullback", "verified by the branch-safe numeric derivative check after the exact pullback t = x/(a+b*x^n)^(1/n)", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "chebyshev-radical-pullback"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned non-elementary for a Chebyshev third-case binomial radical; rationalized by the t = x/y pullback and certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback: nested quadratic radical base change u = sqrt(a*x^2 + s),
	// s = sqrt(c + d*x^4), applicable exactly when d = a^2 — the condition that makes the tower
	// relation linear in x^2, so x^2 = (u^4-c)/(2a*u^2) and the degree-4 tower K(x)(s)(u) is
	// re-presented as K(u) with a single quadratic extension (Ferratica-l8fi, the Welz
	// family ∫sqrt(x^2±sqrt(1+x^4))/sqrt(1+x^4) dx). Numeric-verified before adoption.
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateNestedQuadraticRadicalPullback(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "nested-quadratic-radical-pullback", "verified by the branch-safe numeric derivative check after the exact base change u = sqrt(a*x^2 + sqrt(c + a^2*x^4))", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "nested-quadratic-radical-pullback"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned non-elementary for a nested quadratic radical tower; re-presented over K(u) by the exact base change and certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback: the classic odd/even reduction x·F(x²) →
	// (1/2)∫F(w)dw for radical-carrying even images (the general form of the tw9y
	// even-sqrt-quadratic case; trig carrier images arrive in exactly this shape —
	// Ferratica). Numeric-verified before adoption. Top-level requests only:
	// nested bounded sub-integrations must not multiply rescue attempts.
	if !opts.isNestedIntegrationRequest() && (outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateOddEvenPowerSubstitution(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "odd-even-power-substitution", "verified by the branch-safe numeric derivative check after the exact w = x^2 reduction", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "odd-even-power-substitution"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "generic pipeline returned non-elementary for x*F(x^2) with a radical even image; reduced by w = x^2 and certified by differentiation"
				}
			}
		}
	}

	// Companion last-resort fallback: the trig odd-cofactor substitution (u = sin/cos/tan)
	// for radical-over-trig towers. The exact core's non-elementary verdict is only
	// complete for PURE rational-trig integrands; with radicals or fractional powers over
	// the tower (e.g. (1−8tan²x)^(2/3), (1+2cos⁹x)^(5/6), or two-radical conjugate
	// denominators) the verdict is not a certificate, and the substitution route — which
	// self-verifies every emission — recovers the elementary primitive
	// (Ferratica). The route's own scope gates (single common affine argument,
	// parameter-free, radical/log content) make this cheap on non-matching inputs.
	// Top-level requests only: nested bounded sub-integrations must not multiply
	// rescue attempts (quartic-root-sine-field doubled 24s→48s otherwise). This CAN
	// re-attempt after the heuristic cascade's own last-resort ran — deliberately: the
	// cascade sees a rewritten spelling that breaks the route's matchers for cases like
	// (1+2cos⁹x)^(5/6)·tanx, while this entry sees the original. For genuinely
	// non-elementary trig radicals the second honest attempt adds bounded cost (the
	// route's own budget), accepted per the 92dp precedent.
	if !opts.isNestedIntegrationRequest() &&
		(outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateTrigOddCofactorSubstitution(parsed, variable); ok && strings.TrimSpace(res) != "" {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "trig-odd-cofactor-substitution", "verified by the exact u = sin/cos/tan carrier substitution's own certificate or the branch-safe numeric derivative check", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "trig-odd-cofactor-substitution"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "core non-elementary verdict is outside the pure-rational-trig completeness scope (radical over the trig tower); integrated by the odd-cofactor carrier substitution"
				}
			}
		}
	}

	// Companion last-resort fallback: the HYPERBOLIC odd-cofactor substitution
	// (u = sinh/cosh/tanh) — the exp-rewrite tower grinds or declines on e.g. csch³,
	// 1/cosh⁵, sech^(3/4)·tanh⁵, sinh/(−9+4cosh²)^(5/2), while the carrier images are
	// small algebraic integrals (RUBI Timofeev c14–c19; Ferratica-0gk6). The
	// route verifies every emission numerically. Top-level requests only.
	//
	// Before it, for a function of a hyperbolic call such as sin(cosh(x)/2): the derivative-divides
	// route, which returns only an answer it has checked (Ferratica-ouwe9). The core used to
	// stop with an error on these, and that route, which runs after a failure, integrated
	// sinh(x)*sin(cosh(x)/2). Now the core declines, and the substitution below would answer first,
	// unchecked and in sqrt(1 + sinh(x)^2).
	if !opts.isNestedIntegrationRequest() &&
		(outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") &&
		exprHasFunctionOfHyperbolicCall(mustParseOrNil(expr), variable) {
		if checked, ok := derivativeDividesFallbackOutcome(expr, variable, outcome, opts, nil); ok {
			outcome.Formatted = checked.Formatted
			outcome.Certificate = checked.Certificate
			outcome.UsedHeuristics = true
		}
	}
	if !opts.isNestedIntegrationRequest() &&
		(outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateHyperbolicOddCofactorSubstitution(parsed, variable); ok && strings.TrimSpace(res) != "" {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "hyperbolic-odd-cofactor-substitution", "verified by the branch-safe numeric derivative check after the exact u = sinh/cosh/tanh carrier substitution", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					failed := *outcome
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					// A new record: failed keeps the core's.
					certificate := IntegrationCertificate{}
					if outcome.Certificate != nil {
						certificate = *outcome.Certificate
					}
					outcome.Certificate = &certificate
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "hyperbolic-odd-cofactor-substitution"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "core verdict rescued by the hyperbolic odd-cofactor carrier substitution (cosh² − sinh² = 1 Jacobians)"
					if split, ok := checkedSplitBeforeCarrierAnswer(expr, variable, &failed, ver, opts); ok {
						outcome.Formatted = split.Formatted
						outcome.Certificate = split.Certificate
						outcome.UsedHeuristics = true
					}
				}
			}
		}
	}

	// Companion last-resort fallback: the bounded/unbounded sqrt-quadratic Bronstein
	// Ch. 5 decomposition (uv3l machinery, Step B rational part included), for
	// R(x,√Q) shapes — e.g. additive-constant denominators like
	// ∫(4x−√(1−x²))/(5+√(1−x²)) dx — that only lived in the (bypassed) heuristic
	// cascade's last-resort chain. The decomposition numeric-verifies internally
	// (Ferratica). Top-level requests only.
	if !opts.isNestedIntegrationRequest() && (outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateSqrtQuadraticLastResort(parsed, variable); ok && strings.TrimSpace(res) != "" {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "sqrt-quadratic-general-decomposition", "verified by the numeric derivative check inside the Bronstein Ch. 5 sqrt-quadratic decomposition", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "sqrt-quadratic-general-decomposition"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "core non-elementary verdict rescued by the general sqrt-quadratic decomposition (rational part + √-part with per-pole primitives)"
				}
			}
		}
	}

	// Companion last-resort fallback: even-quotient radical pullback u^Q = (a+bx²)/x²
	// for ((a+bx²)/x²)^(p/q)·(a+bx²)^s·x^m integrands (RUBI Timofeev
	// ((2+x²)/x²)^(7/9)/(2+x²)^(3/2) → ∫−(9/2)u⁴du; Ferratica). Numeric-verified.
	// Top-level requests only.
	if !opts.isNestedIntegrationRequest() && (outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateEvenQuotientRadicalPullback(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "even-quotient-radical-pullback", "verified by the branch-safe numeric derivative check after the exact u^Q = (a+b*x^2)/x^2 pullback", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "even-quotient-radical-pullback"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "core non-elementary verdict rescued by the even-quotient radical pullback (all exponents integralize at Q = lcm)"
				}
			}
		}
	}

	// Conjugate two-radicand-quotient fallback (Ferratica-gkqi, RUBI Timofeev
	// flagship ∫x²·(1−x²)^(1/4)·√(1+x)/(√(1−x)·(√(1−x)−√(1+x)))): a denominator carrying a
	// conjugate difference/sum √w1 ± √w2 of two DISTINCT linear radicands. Clearing the
	// conjugate (norm w1 − w2 is a polynomial) and distributing splits the integrand into two
	// single monomials F(x)·w1^p·w2^q the verified Möbius two-linear-radicand route integrates
	// to a real form; fed whole, the generic radical routes instead build a complex
	// splitting-field residue over a quartic radical. Numeric-verified. Top-level only.
	if !opts.isNestedIntegrationRequest() && (outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral") {
		if parsed, perr := parser.Parse(expr); perr == nil && parsed != nil {
			if res, ok := tryIntegrateConjugateTwoRadicandQuotient(parsed, variable); ok {
				// Acceptance gate (Ferratica-23vv): the Verification below used to be written by this
				// caller; the independent refuter and the allowlist now decide whether the candidate ships.
				if ver, accepted := acceptLastResortPreExact(opts, "conjugate-two-radicand-quotient", "verified by the branch-safe numeric derivative check after conjugate-clearing √w1 ± √w2 and the Möbius t = (w1/w2)^(1/Q) substitution on each split monomial", expr, normalizeRedundantSymbolParens(res), variable); accepted {
					outcome.Formatted = normalizeRedundantSymbolParens(res)
					if outcome.Certificate == nil {
						outcome.Certificate = &IntegrationCertificate{}
					}
					outcome.Certificate.Engine = "exact-core-fallback"
					outcome.Certificate.Method = "conjugate-two-radicand-quotient"
					outcome.Certificate.Verification = ver
					outcome.Certificate.Verified = ver.Certifies()
					outcome.Certificate.Reason = "core non-elementary verdict rescued by conjugate-clearing a two-linear-radicand denominator into monomial Möbius terms"
				}
			}
		}
	}

	if certifySkippedAnswerExactly(outcome, expr, variable, opts.Verify, structuredTracer, userTracer) {
		lastResortPendingReview = false
	}
	suppressDefinitivelyWrongRadicalResult(outcome, expr, variable, opts.Verify)

	outcome.Trace = structuredTraceEntries(structuredTracer)
	if outcome.Certificate != nil {
		outcome.Certificate.TraceEntries = len(outcome.Trace)
	}
	outcome.Status = classifyIntegrationOutcome(outcome)
	outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
	if lastResortPendingReview && strings.TrimSpace(outcome.Formatted) != "" && !isNonElementaryOutputString(outcome.Formatted) {
		outcome.Semantics = pendingReviewSemanticsFor(outcome.Formatted)
	}
	return outcome, nil
}

// suppressDefinitivelyWrongRadicalResult is the independent branch-safe numeric guard
// (Ferratica-uukm Phase 3, the 2pjs doctrine). The service-layer symbolic verifier SKIPS
// over algebraic towers, so a wrong generic-algebraic closed form (e.g. the bogus all-cbrt(x)
// "answer" for 1/((1+x)^(1/3)+x^(1/3)), which is actually non-elementary) can ship unflagged. When
// the result was NOT independently confirmed valid by symbolic verification and a branch-safe
// complex finite difference shows it provably fails to differentiate back to the integrand at
// every evaluable sample, suppress it and report non-elementary rather than emit a wrong primitive.
// The guard fires only on a strong unanimous numeric signal, so it never rejects a correct
// primitive (see algebraicRadicalResultDefinitivelyWrong). Applied at every IntegrateExpr return.
func suppressDefinitivelyWrongRadicalResult(outcome *IntegrationOutcome, expr, variable string, verify bool) {
	if outcome == nil || !verify {
		return
	}
	if outcome.Formatted == "" || outcome.Formatted == "Non-elementary integral" {
		return
	}
	// NOTE: deliberately does NOT trust outcome.Certificate.Verified. Several candidate paths
	// (e.g. service-preexact-candidate) set Verified=true on a SKIPPED or path-internal check that
	// the 2pjs doctrine showed is untrustworthy over algebraic towers — the wrong all-cbrt(x)
	// answer for 1/((1+x)^(1/3)+x^(1/3)) ships with Verified=true. This independent branch-safe
	// check therefore runs unconditionally; it is safe to run on already-correct results because it
	// rejects only on unanimous large numeric disagreement, which a correct primitive never shows.
	integ, perr := parser.Parse(expr)
	if len(perr) != 0 || integ == nil {
		return
	}
	if algebraicRadicalResultDefinitivelyWrong(outcome.Formatted, integ, variable) {
		outcome.Formatted = "Non-elementary integral"
		if outcome.Certificate != nil {
			outcome.Certificate.Verified = false
			outcome.Certificate.Reason = "rejected: candidate primitive fails an independent branch-safe numeric derivative check at every evaluable sample (likely a wrong generic-algebraic closed form that the symbolic verifier skipped); Ferratica-uukm Phase 3"
		}
	}
}

func shouldBypassHeuristicFormattingAfterExactCore(core *integrationExactCore) bool {
	if core == nil || core.Result == nil || core.Field == nil {
		return false
	}
	if core.Result.IsElementary {
		return false
	}
	if _, _, tooLarge := compositumRadicalModelTooLarge(core.Field); tooLarge && fieldHasExtensionType(core.Field, ExtensionTan) {
		return true
	}
	return fieldHasNestedCircularTrigTower(core.Field)
}

func verifyHeuristicAfterExactCore(expr, formatted, variable string, core *integrationExactCore) *VerificationResult {
	if reason := skipHeuristicVerificationAfterExactAlgebraicCore(core, formatted); reason != "" {
		return newSkipped("skipped: " + reason + " (candidate already derived by the exact algebraic core); secondary string re-verification omitted to avoid super-polynomial blow-up")
	}
	// Sign-carrier spellings sqrt(f²·R)/f (the |f| idiom, RUBI's x/√(x²)) denote a
	// PIECEWISE-field object: |f| is not an element of the rational tower, so an exact
	// in-field differentiation comparison is semantically wrong for them — and
	// building the tower for the attempt grinds unboundedly in dense multivariate
	// arithmetic (Ferratica-cwlz: the parity-split primitive for
	// (−2cot²x+sin x)/(1+5tan²x)^(3/2) hung IntegrateString here). Every route that
	// emits this idiom has already passed the branch-safe numeric derivative gate,
	// which is the correct verifier for piecewise spellings.
	if answerCarriesSquareSignCarrier(formatted, variable) {
		return newSkipped("skipped: sign-carrier sqrt(f^2·R)/f branch spelling (|f| lies outside the rational tower; the emitting route's branch-safe numeric derivative gate is the verifier)")
	}
	return verifyByDifferentiationGuarded(expr, formatted, variable)
}

// answerCarriesSquareSignCarrier reports whether the formatted answer contains a sqrt
// whose radicand carries a repeated multiplicative factor depending on the variable —
// the sqrt(f²·R)/f sign-carrier idiom (f·f or f^2 spellings).
func answerCarriesSquareSignCarrier(formatted, variable string) bool {
	parsed, errs := parser.Parse(formatted)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || found {
			return
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.ToLower(n.Callee.Name) == "sqrt" && len(n.Args) == 1 {
				var factors []ast.Expr
				collectMulFactorsSimple(n.Args[0], &factors)
				for _, f := range factors {
					if pow, isPow := f.(*ast.BinaryExpr); isPow && pow.Op == ast.BinaryPow {
						if q, okQ := extractSimpleRationalLiteral(pow.Right); okQ && q != nil && q.IsInt() &&
							q.Num().Int64()%2 == 0 && containsVariable(pow.Left, variable) {
							found = true
							return
						}
					}
				}
				seen := make(map[string]bool)
				for _, f := range factors {
					if !containsVariable(f, variable) {
						continue
					}
					key := strings.TrimSpace(formatExpr(f))
					if seen[key] {
						found = true
						return
					}
					seen[key] = true
				}
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		}
	}
	walk(parsed)
	return found
}

func skipHeuristicVerificationAfterExactAlgebraicCore(core *integrationExactCore, formatted string) string {
	if core == nil || core.Result == nil || core.Field == nil {
		return ""
	}
	// A failing exact-core check (refuted or inconclusive) never earns the skip; a skip, a pass or no
	// record does, exactly as before the typed verdict.
	if !core.Result.IsElementary || (core.Verification != nil && !core.Verification.AcceptsUncertified()) {
		return ""
	}
	if !fieldHasExtensionType(core.Field, ExtensionAlgebraic) {
		return ""
	}
	trimmed := strings.TrimSpace(formatted)
	if trimmed == "" || trimmed == "Non-elementary integral" {
		return ""
	}
	if strings.Contains(trimmed, "sqrt(") && strings.Contains(trimmed, "log(") {
		// These are algebraic-function-field log parts. Differentiating their public
		// sqrt/log display form rebuilds another algebraic tower and may spend
		// unbounded time in dense GCD/content simplification, even though the exact
		// integration core has already produced the logarithmic differential.
		return "algebraic sqrt/log display form after exact-core integration"
	}
	return ""
}

func shouldPromoteHeuristicVerification(existing *IntegrationCertificate, ver *VerificationResult) bool {
	if ver == nil {
		return false
	}
	// AcceptsUnskipped: a pass, and also a route recomputation or a sample (VerificationResult.Sampled: the
	// two-tuple instantiation pass of Ferratica-ngb1i or the numeric finite-difference pass of
	// Ferratica-x3lna), which ship but do not Certify, so the promoted certificate carries
	// Verified=false: the certificate describes the SHIPPED string, and the exact core's record was about
	// the core's own text. A skip does not promote over a verified one.
	if ver.AcceptsUnskipped() {
		return true
	}
	if existing == nil {
		return true
	}
	if existing.Verification == nil {
		return true
	}
	if existing.Verified {
		return false
	}
	return true
}

func replayStructuredTraceToUserTracer(st *StructuredTracer, tracer Tracer, expr, variable, formatted string) {
	if st == nil || tracer == nil {
		return
	}
	entries := st.Entries()
	if len(entries) == 0 {
		return
	}
	if rich, ok := tracer.(*RichConsoleTracer); ok {
		rich.PrintHeader(expr, variable)
	}
	for _, entry := range entries {
		switch entry.Type {
		case IntegrationTraceSectionStart:
			tracer.PushSection(entry.Title)
		case IntegrationTraceSectionEnd:
			tracer.PopSection()
		case IntegrationTraceStep:
			tracer.AddStep(entry.Title, entry.Description, entry.Formula)
		case IntegrationTraceProgress:
			tracer.Progress(entry.Message)
		}
	}
	if rich, ok := tracer.(*RichConsoleTracer); ok && strings.TrimSpace(formatted) != "" {
		rich.PrintResult(expr, variable, formatted)
	}
}

func integrateExprExactCore(expr, variable string, opts *IntegrateOptions, tracer Tracer) (*integrationExactCore, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	tracer.SetIntegrationVar(variable)
	tracer.PushSection("Parse and Normalize")
	tracer.AddStep("Expression", "", expr)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		tracer.PopSection()
		msgs := make([]string, len(errs))
		for i, e := range errs {
			msgs[i] = fmt.Sprintf("%s at %d:%d", e.Message, e.Span.Start.Line, e.Span.Start.Column)
		}
		return nil, fmt.Errorf("parse error: %s", strings.Join(msgs, "; "))
	}

	parsedBeforeRewrites := strings.TrimSpace(formatExpr(parsed))
	parsed = normalizeIntegrationServiceAST(parsed, variable)
	parsedAfterRewrites := strings.TrimSpace(formatExpr(parsed))
	emittedNormalizationTrace := false
	recordIntegrandNormalization(opts.steps, parsedBeforeRewrites, parsedAfterRewrites)
	if parsedBeforeRewrites != "" && parsedAfterRewrites != "" && parsedBeforeRewrites != parsedAfterRewrites {
		tracer.PushSection("Normalization Rewrites")
		tracer.AddStep("Before", "Parsed form before canonical rewrites", parsedBeforeRewrites)
		tracer.AddStep("After", "Rewritten form used for field construction", parsedAfterRewrites)
		tracer.AddStep("Why", "This reduces avoidable tower complexity while preserving the same derivative class.", "")
		tracer.PopSection()
		emittedNormalizationTrace = true
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	tracer.PopSection()

	assumptions := []IntegrationAssumption{{Kind: "base_field", Text: fmt.Sprintf("K₀ = ℚ(%s) with D(%s) = 1", variable, variable)}}
	if len(params) > 0 {
		assumptions = append(assumptions, IntegrationAssumption{Kind: "parameters", Text: fmt.Sprintf("D(%s) = 0", strings.Join(params, ", "))})
	}
	tracer.PushSection("Choose Differential Field Representation")
	tracer.AddStep("Base field", assumptions[0].Text, "")
	if len(params) > 0 {
		tracer.AddStep("Parameters", assumptions[1].Text, "")
	}

	builder := newIntegrationServiceBuilder(parsed, variable, params)
	builder.Field.steps = opts.steps // the tower certificates of a steps-mode derivation run (steps_tower.go)
	// Represent THIS integrand's own coefficient field exactly, the same way
	// integrateStringInternalWithWork does. Trager (Integration of Algebraic Functions, p.275)
	// defines K as the field generated by the integrand's coefficients, so a numeric radical
	// sitting in a coefficient belongs in K, not in the algebraic-function tower.
	//
	// newIntegrationServiceBuilder deliberately does NOT do this for every caller: it is also used
	// by buildPreExactOutcomeMetadata, and the warning in integrateStringInternalWithWork applies
	// verbatim — promotion on a builder whose input is a candidate ANSWER rather than the integrand
	// is measured as catastrophic (int(sqrt(2-x^2)) 0.13s -> 146s, affine-arctan failing outright),
	// because the sqrt(2) there belongs to the splitting field of R and not to K. This call site is
	// the exact core's own field for the ORIGINAL integrand, which is the case promotion is for.
	//
	// Without it, sqrt(3) in x/((10+x^3+6*sqrt(3))*sqrt(1+x^4)) stayed an algebraic TOWER generator
	// y1 with ConstField nil, so the denominator arrived as x^7 + (6*y1+10)*x^4 + x^3 + 6*y1 + 10.
	// Every K-aware stage then declined on shape rather than on mathematics:
	// residuePolynomialNeedsCoefficientField requires exactly one promoted algebraic constant, and
	// BuildCommonResidueFieldOverK requires the same, so the residue-lattice certification was
	// never attempted and the rational path failed with "coefficients must be rational numbers, not
	// functions" (Ferratica-5qyf).
	if exprHasNumericRadicalCoefficient(parsed, variable) {
		builder.SetPromoteNumericRadicalsToConstantField(true)
	}
	buildMark := opts.steps.rootCount()
	rf, err := builder.BuildNormalized(parsed)
	opts.steps.keepOnlyTowerRootsSince(buildMark) // the build's own searches are not steps of the decision procedure
	if err == nil {
		// A RootOf generator is integrated only in Q(x)(y) (builder_rootof.go, Ferratica-mjcof).
		err = builder.rootOfOnlyGeneratorError()
	}
	if err != nil {
		tracer.PopSection()
		return nil, fmt.Errorf("conversion error: %w", err)
	}
	// The nested-tower stage acts only on a reading that a branch-safe build of the input, as this
	// function received it and BEFORE the rewrites above, reproduces exactly
	// (nested_tower_branch_reading.go, Ferratica-6nbz4). The second build runs on first use,
	// and only a tower with an algebraic generator above a logarithm or an exponential gets a check.
	readingAST, readingParams := parsed, append([]string(nil), params...)
	builder.Field.radicalReading = newRadicalReadingCheck(builder, rf, func() (*FieldBuilder, *RationalFunc, error) {
		typed, parseErrs := parser.Parse(expr)
		if len(parseErrs) > 0 || typed == nil {
			return nil, nil, fmt.Errorf("the input did not parse a second time")
		}
		exact := newIntegrationServiceBuilder(readingAST, variable, readingParams)
		if exprHasNumericRadicalCoefficient(readingAST, variable) {
			exact.SetPromoteNumericRadicalsToConstantField(true)
		}
		exact.SetBranchSafeRadicals(true)
		exactRF, buildErr := exact.BuildNormalized(typed)
		if buildErr == nil {
			buildErr = exact.rootOfOnlyGeneratorError()
		}
		return exact, exactRF, buildErr
	})
	if !emittedNormalizationTrace {
		normalizedRF := strings.TrimSpace(rf.String())
		if parsedAfterRewrites != "" && normalizedRF != "" && normalizedRF != parsedAfterRewrites {
			tracer.PushSection("Normalization Rewrites")
			tracer.AddStep("Before", "Parsed form before field-builder normalization", parsedAfterRewrites)
			tracer.AddStep("After", "Canonical rational-function representation used for field construction", normalizedRF)
			tracer.AddStep("Why", "Field-builder canonicalization removes redundant elementary towers while preserving the represented function.", "")
			tracer.PopSection()
		}
	}
	preSimplifyOpts := DefaultCASSimplifyOptions()
	preSimplifyOpts.NormalizeRepeatedFactors = false
	rf = SimplifyCASRationalWithTracer(rf, &preSimplifyOpts, tracer, "CAS Simplification Pipeline (Pre-Integrate)")
	topVar := builder.Field.GetTopVariable()
	fNum, err := PolyMVToPolyOverFieldSafe(rf.Num, topVar)
	if err != nil {
		tracer.PopSection()
		return nil, fmt.Errorf("conversion error: numerator conversion failed: %w", err)
	}
	fDen, err := PolyMVToPolyOverFieldSafe(rf.Den, topVar)
	if err != nil {
		tracer.PopSection()
		return nil, fmt.Errorf("conversion error: denominator conversion failed: %w", err)
	}
	for _, ext := range builder.Field.Extensions {
		if ext == nil {
			continue
		}
		tracer.AddStep("Extension", describeExtension(ext), "")
	}
	tracer.AddStep("Integrand representation", fmt.Sprintf("f = (%s) / (%s)", fNum, fDen), "")
	tracer.PopSection()

	integrationField := cloneDifferentialField(builder.Field)
	// Attach the request context so the registered algebraic integrator is memoized across the
	// exact core and the heuristic string cascade of THIS request (Ferratica-vas6).
	integrationField.routeWork = opts.routeWorkContext()
	integrationField.steps = opts.steps // nil outside a steps-mode derivation run
	integrationField.faithful = opts.Faithful
	fNum, fDen = reorderFieldAndPolynomials(integrationField, fNum, fDen)
	// This is the request's top-level call: the public cascade runs again on the same integrand
	// after this core, which the algebraic bridge's genus-0 restore relies on. Every descended or
	// transformed field built below this call stays false (Ferratica-v33p).
	integrationField.TopLevelRequest = true

	result, err := Integrate(fNum, fDen, integrationField, tracer)
	if undecided, ok := undecidedTopLevelResult(err); ok {
		tracer.AddStep("Undecided", fmt.Sprintf("The exact core did not decide this integral: %v", err), "")
		result, err = undecided, nil
	} else if undecided, ok := outermostCoreDeclineResult(err, !opts.nestedWork && routeFramesOnStack(integrateExprPipelineFuncName) <= 1); ok {
		tracer.AddStep("Undecided", fmt.Sprintf("The exact core did not decide this integral: %v", err), "")
		result, err = undecided, nil
		integrationField.routeWork.noteOutermostCoreDecline()
	}
	if err != nil {
		return nil, fmt.Errorf("integration error: %w", err)
	}
	if result.claimsNoElementaryIntegral() && !proofReadsIntegrand(expr, rf, builder, variable) {
		tracer.AddStep("Undecided", "The proof is about another branch of the integrand: the roots taken in the field are not the principal ones at any real point tried", "")
		result = undecidedCoreResult()
	}
	var verification *VerificationResult
	if opts.Verify && result != nil && result.IsElementary {
		// Verify against the integrand the integrator actually worked on (Ferratica-4u8xt).
		// When the hyperbolic phase rewrote sinh/cosh to E = exp(u), the pre-rewrite fNum/fDen carry
		// sinh(x) as an independent symbol and do not denote this integrand, so a correct result
		// differentiated in the E-field was reported as unverified. The skip guard is asked about the
		// same field: it inspects the extension tower the result's log parts live in, and that is the
		// working field (E is a top exponential extension there, which forces full verification).
		verifyNum, verifyDen, verifyField := verificationInputsFor(result, fNum, fDen, integrationField)
		// Every check below is an exact differentiation in the field the integrator worked in.
		// Where a hyperbolic call of the variable is left there as a symbol with derivative 0, that
		// field's derivation is not the request's and no such check says anything about this
		// integrand. Integrate declines in such a field (hyperbolicPlaceholderDecline), so the one
		// result that reaches this point from it is the table's answer for a bare sinh(x), coth(x),
		// ... (IntegrateHyperbolic), a formula written in the same symbols. The record says the
		// field did not check it; the answer is checked afterwards from its rendered form
		// (hyperbolic_placeholder_guard.go, Ferratica-ouwe9).
		if placeholder := survivingHyperbolicPlaceholder(verifyNum, verifyDen, verifyField); placeholder != "" {
			verification = newInconclusive(nil, fmt.Sprintf("%s: %s is a symbol with derivative 0 there, and differentiation there is not differentiation of this integrand", placeholderFieldNotCheckedDetail, placeholder))
			appendServiceVerificationTrace(tracer, verification)
		} else if result.CertifiedInFunctionField {
			// The algebraic core differentiated this very result in the function field and
			// compared it with the integrand it was given. That is the request's integrand after
			// the identity rewrites Integrate applies before it calls the core: fNum/fDen here,
			// or, when the hyperbolic phase rewrote sinh and cosh to E = exp(u), the triple
			// WorkingNum/WorkingDen/WorkingField that every other check of this result compares
			// against (verificationInputsFor). The rewrite runs before the core is called, and
			// what Integrate does to the result afterwards is the same with and without the
			// rewrite (its logarithms are reduced modulo the constants and put in real form), so
			// the certificate holds for the rewritten integrand as it does for fNum/fDen. It used
			// to be dropped there, and a correct logarithm came back unverified and unsupported
			// (Ferratica-ouwe9).
			//
			// A nested radical tower over a log or exp monomial (Ferratica-6nbz4) sets the
			// flag in two ways, and the message covers both. (1) The mixed case verified the result
			// on the curve k(theta)[Y]/(F) that re-presents the tower; the certificate is carried to
			// fNum/fDen by the isomorphism identities Y = sum c_i*y_i, y_i = p_i(Y), which were
			// verified exactly in both directions and commute with the derivation
			// (nested_tower_representation.go, nested_tower_transport.go). (2) The core's own result
			// on the top curve was differentiated and compared with fNum/fDen in the tower ring
			// itself (nested_tower_ring_check.go), on every component when the tower is not a field.
			verification = newVerified(CoreCertificateDetail + ": exact differentiation in the algebraic function field (genus-0 completion over parameters or numeric constants, Trager Ch.5 trace descent; y-degree split, Trager App. A.1; nested radical tower over a log or exp monomial as one curve, Bronstein 1990, or in the tower ring itself)")
			appendServiceVerificationTrace(tracer, verification)
		} else if skip, reason := shouldSkipStringResultVerification(result, verifyField); skip {
			verification = newSkipped(reason)
			// The skip is about the cost of the check over the whole coefficient field. A root sum over a
			// quadratic with parameters is compared in the tower ring without that cost
			// (tower_ring_root_sum.go, Ferratica-zm7jq).
			if inRing, _ := verifyInMixedTower(result, verifyNum, verifyDen, verifyField); inRing != nil {
				verification = inRing
			}
			appendServiceVerificationTrace(tracer, verification)
		} else {
			verifyOpts := opts.VerificationOptions
			if verifyOpts == nil {
				verifyOpts = verificationOptionsForStringResult(result)
			}
			verification = VerifyIntegrationResult(result, verifyNum, verifyDen, verifyField, verifyOpts)
			if verification.IsSkipped() {
				// It skips every field with a radical. On a tower that mixes radicals with logarithms,
				// exponentials or tangents the comparison is made modulo the radicals' equations
				// (tower_ring_check.go, Ferratica-zm7jq).
				if inRing, _ := verifyInMixedTower(result, verifyNum, verifyDen, verifyField); inRing != nil {
					verification = inRing
				}
			}
			appendServiceVerificationTrace(tracer, verification)
		}
	}

	core := &integrationExactCore{
		Result:         result,
		Field:          integrationField,
		Builder:        builder,
		FNum:           fNum,
		FDen:           fDen,
		Method:         describeIntegrationServiceMethod(integrationField, fNum, fDen),
		Assumptions:    assumptions,
		Extensions:     extractFieldExtensionInfo(integrationField),
		Verification:   verification,
		UsedHeuristics: false,
		Derivation:     finishDerivation(opts.steps, result, verification, fNum, fDen, integrationField),
	}
	// A failed residue criterion of the primitive case on this whole integrand, checked to hold at the
	// values of its constants, proves the verdict. It is recorded here and shipped by IntegrateExpr only
	// when the request ends with no antiderivative, so that no post-core route sees it
	// (residue_criterion_verdict.go, Ferratica-i4zj5).
	opts.routeWorkContext().recordResidueCriterionProof(residueCriterionProofKey(expr, variable, opts), result, core.Method)
	return core, nil
}

// finishDerivation is the steps-mode record of this core run, or nil outside a derivation run.
//
// A certificate reads the constants the builder introduced as independent indeterminates. When the
// values they stand for may satisfy a relation (log(x^2) - 2*log(x) is 0 for Re x > 0), it proves the
// integral not elementary for generic constants only, and the verdict is undecided
// (Ferratica-8i1jh): x^x*(log(x^2)/2+1) has the primitive x^x there.
func finishDerivation(r *stepRecorder, result *IntegrationResult, verification *VerificationResult, fNum, fDen *PolyOverField, field *DifferentialField) *Derivation {
	if r == nil {
		return nil
	}
	d := derivationFromResult(r, result, verification.Certifies())
	if d.Verdict != DerivationProvedNotElementary || field == nil || field.DerivOp == nil {
		return d
	}
	inIntegrand, inDerivation, known := residueCriterionBuilderConstants(fNum, fDen, field.DerivOp, field)
	names := append(inIntegrand, inDerivation...)
	if known && field.indeterminatesAtTheirValues(names) {
		return d
	}
	d.Verdict, d.Certificate = DerivationUndecided, nil
	d.StoppedAt = "the obstruction found holds for generic values of the tower's constants; their actual values may satisfy a relation, so this is not a proof"
	if len(names) > 0 {
		d.StoppedAt += " (" + strings.Join(names, ", ") + ")"
	}
	return d
}

func structuredTraceEntries(tracer *StructuredTracer) []IntegrationTraceEntry {
	if tracer == nil {
		return nil
	}
	return tracer.Entries()
}

func appendServiceHeuristicTrace(tracer *StructuredTracer, exactFormatted, formatted string) {
	if tracer == nil {
		return
	}
	tracer.PushSection("Heuristic Output")
	if exactFormatted != "" {
		tracer.AddStep("Exact core formatting", "Formatted directly from the exact IntegrationResult", exactFormatted)
	}
	tracer.AddStep("Final formatting", "Public string pipeline output returned by IntegrateExpr", formatted)
	if strings.TrimSpace(exactFormatted) != "" && strings.TrimSpace(exactFormatted) != strings.TrimSpace(formatted) {
		tracer.AddStep("Heuristic contribution", "Final output differs from exact-core formatting, so post-processing or special-function logic contributed.", "")
	}
	tracer.PopSection()
}

func appendServiceVerificationTrace(tracer Tracer, verification *VerificationResult) {
	if verification == nil {
		return
	}
	switch t := tracer.(type) {
	case nil:
		return
	case *StructuredTracer:
		if t == nil {
			return
		}
	case NoOpTracer:
		return
	}
	if tracer == nil {
		return
	}
	tracer.PushSection("Verification")
	switch {
	case verification.Unreviewed():
		// Valid, so the answer ships, but nothing was checked about the candidate (a pending-review
		// acceptance, Ferratica-6mvdk, or a recomputation of the package's own route,
		// Ferratica-m3xp8): never "Passed".
		tracer.AddStep("Pending review", verification.Details, "")
	case verification.Certifies():
		title, line := verificationCertificateStep(verification)
		tracer.AddStep(title, line, "")
	case verification.IsSkipped():
		tracer.AddStep("Skipped", verification.Details, "")
	default:
		tracer.AddStep("Failed", verification.Details, "")
	}
	tracer.PopSection()
}

// theoremCertificatePrefix starts the Details of acceptPreExactCandidate's step (4): a reviewed
// route whose theorem statement carries an answer that no check decided.
const theoremCertificatePrefix = "theorem-certified ("

// verificationCertificateStep names the certificate a certifying record stands for, as the title and
// line of its trace step. The line used to be "Differentiated candidate matches the original
// integrand." for EVERY certifying record, including a theorem certificate for which nothing was
// differentiated (exp(x)/x: the Acceptance line above it said "no verification was produced";
// steps-mode spec F1, Ferratica-ducgu). The record's own Details say what was checked.
func verificationCertificateStep(v *VerificationResult) (title, line string) {
	details := strings.TrimSpace(v.Details)
	if rest, ok := strings.CutPrefix(details, theoremCertificatePrefix); ok {
		method, statement, _ := strings.Cut(rest, "): ")
		return "Theorem certificate", "Not a differentiation: the reviewed route " + method +
			" ships on its source theorem. " + strings.ReplaceAll(statement, ".; ", "; ")
	}
	if details == "" {
		return "Passed", "Certified; the producer recorded no description of its check."
	}
	return "Passed", details
}

func normalizeIntegrationServiceAST(parsed ast.Expr, variable string) ast.Expr {
	return normalizeIntegrationServiceASTWith(parsed, variable, true)
}

// normalizeIntegrationServiceASTWith is normalizeIntegrationServiceAST with the genus-0
// square-class chain merge (rewriteRadicalProductSquareClass, Ferratica-v33p) switched by
// squareClassMerge. The two forms differ in nothing else. The unmerged form exists for the
// theorem routes keyed on the shape of the radicals BEFORE the merge, e.g. the
// affine-radical-quotient-lcm candidate of tryStructuredPreExactOutcome.
func normalizeIntegrationServiceASTWith(parsed ast.Expr, variable string, squareClassMerge bool) ast.Expr {
	// Canonicalize half-angle perfect-square trig radicals (1±cos/sin(u))^(1/2) to their
	// sqrt(...) form so pre-exact candidates take the working half-angle path instead of a
	// Weierstrass substitution that leaks an internal variable (Ferratica-gwqk/-1jmz).
	parsed = rewriteHalfAngleTrigRadicalPower(parsed)
	parsed = rewriteDeepFractionalSqrtPower(parsed)
	parsed = rewriteSqrtReciprocal(parsed)
	parsed = rewriteSqrtReciprocal(parsed)
	parsed = rewriteSqrtRationalArgument(parsed)
	if hasAdditiveNumeratorFactor(parsed, false) {
		parsed = rewriteExactAdditiveQuotientCancellation(parsed)
	}
	parsed = rewriteSqrtProductForVar(parsed, variable)
	parsed = rewriteNestedSqrtChainToPower(parsed, variable)
	parsed = rewriteSqrtQuotientForVar(parsed, variable)
	// Genus-0 fast path of the term-level square class (Trager App. A.1 printed p.290, App. A.2
	// printed p.291; Ferratica-v33p, radical_product_square_class.go): merge the radical
	// factors of a product chain over two distinct linear radicands into one sqrt of their
	// product. It runs AFTER rewriteSqrtQuotientForVar so that a pure sqrt(A)/sqrt(B) keeps its
	// canonical form A/sqrt(A*B) and the recognizers keyed on it keep firing.
	if squareClassMerge {
		parsed = rewriteRadicalProductSquareClass(parsed, variable)
	}
	// (1/2)*log((1+u)/(1-u)) is NOT rewritten to arctanh(u) here (rewriteInverseHyperbolicLogForms):
	// the principal logarithm is the conjugate of 2*arctanh(u) for real u > 1, and the builder now
	// prints the two differently (builder_atanh_display_ry8rt.go, Ferratica-ry8rt).
	parsed = rewriteTrigInverseTrigCompositions(parsed)
	parsed = rewriteInverseTrigCofunctionIdentities(parsed)
	parsed = simplifyPythagoreanIdentityAST(parsed, variable)
	parsed = rewriteExpLogCompositions(parsed)
	parsed = rewriteExpSumToProduct(parsed)
	parsed = rewriteNeutralElements(parsed)
	parsed = rewriteSameBaseRationalPowerProducts(parsed)
	parsed = rewriteHyperbolicLogComposition(parsed)
	parsed = rewriteExactMulDivCancellation(parsed)
	parsed = rewriteAbsCallsAST(parsed)
	parsed = rewriteSignCallsAST(parsed)
	return parsed
}

func newIntegrationServiceBuilder(parsed ast.Expr, variable string, params []string) *FieldBuilder {
	var builder *FieldBuilder
	if len(params) > 0 {
		builder = NewFieldBuilderWithParams(variable, params)
	} else {
		builder = NewFieldBuilder(variable)
	}
	isTanPoly, _ := analyzeTanPolynomial(parsed, variable)
	if isTanPoly {
		builder.UseTanDirectExtension = true
	}
	builder.UseWeierstrassForTan = tanMixedWithOtherTrig(parsed)
	if exprHasParametricRadicalCoefficient(parsed, variable) {
		builder.SetPromoteParametricRadicalsToConstantField(true)
	}
	return builder
}

func integrationExtensionTypeName(typ ExtensionType) string {
	switch typ {
	case ExtensionBase:
		return "base"
	case ExtensionLog:
		return "log"
	case ExtensionExp:
		return "exp"
	case ExtensionTan:
		return "tan"
	case ExtensionAlgebraic:
		return "algebraic"
	case ExtensionPrimitive:
		return "primitive"
	case ExtensionArctan:
		return "arctan"
	case ExtensionArcsin:
		return "arcsin"
	case ExtensionArccos:
		return "arccos"
	case ExtensionArcsec:
		return "arcsec"
	case ExtensionArccsc:
		return "arccsc"
	case ExtensionArccot:
		return "arccot"
	case ExtensionErf:
		return "erf"
	case ExtensionEi:
		return "Ei"
	case ExtensionLi:
		return "li"
	case ExtensionSi:
		return "Si"
	case ExtensionCi:
		return "Ci"
	case ExtensionLi2:
		return "Li_2"
	case ExtensionClausen2:
		return "Cl_2"
	case ExtensionEllipticF:
		return "EllipticF"
	case ExtensionEllipticE:
		return "EllipticE"
	case ExtensionFresnelS:
		return "FresnelS"
	case ExtensionFresnelC:
		return "FresnelC"
	case ExtensionGammaInc:
		return "GammaInc"
	case ExtensionDigamma:
		return "Digamma"
	case ExtensionPolyGamma:
		return "PolyGamma"
	case ExtensionIncompleteBeta:
		return "IncompleteBeta"
	case ExtensionTi2:
		return "Ti_2"
	default:
		return "unknown"
	}
}

func extractFieldExtensionInfo(field *DifferentialField) []FieldExtensionInfo {
	if field == nil || len(field.Extensions) == 0 {
		return nil
	}
	out := make([]FieldExtensionInfo, 0, len(field.Extensions))
	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		info := FieldExtensionInfo{Type: integrationExtensionTypeName(ext.Type), Var: ext.Var}
		if ext.Operand != nil {
			info.Operand = ext.Operand.String()
		}
		if ext.Deriv != nil {
			info.Deriv = ext.Deriv.String()
		}
		out = append(out, info)
	}
	return out
}

func describeIntegrationServiceMethod(field *DifferentialField, fNum, fDen *PolyOverField) string {
	if field == nil || field.GetTopExtension() == nil {
		return "rational-base-case"
	}
	// Name the extension the core actually integrated over. Integrate strips every top extension
	// the integrand does not depend on and recurses into the subfield (integrate.go, "Integrand
	// does not depend on ..."), so the verdict belongs to the highest extension the integrand
	// DOES involve, not to the top of the tower. Labelling it by the tower top let an
	// uncertified algebraic-core miss -- a bare NonElementaryPart with no reason, which
	// isRemainderWithoutProof reports as unsupported -- pass as a "hypertangent-risch"
	// proof: sqrt(x+sqrt(x))*cos(x)^2+sqrt(x+sqrt(x))*sin(x)^2 normalizes to sqrt(x+sqrt(x)) over a
	// tower that still carries tan(x/2), and came back proved_non_elementary although it is
	// elementary (lead review of Ferratica-rhzgu).
	topExt := field.GetTopExtension()
	if fNum != nil && fDen != nil {
		topExt = nil
		for i := len(field.Extensions) - 1; i >= 0; i-- {
			ext := field.Extensions[i]
			if ext == nil {
				continue
			}
			if polyOverFieldDependsOnVar(fNum, ext.Var) || polyOverFieldDependsOnVar(fDen, ext.Var) {
				topExt = ext
				break
			}
		}
		if topExt == nil {
			return "rational-base-case"
		}
	}
	if topExt.Type == ExtensionAlgebraic {
		return "algebraic"
	}
	info, err := AnalyzeMonomial(field.DerivOp, topExt.Var)
	if err != nil {
		return "unknown"
	}
	switch info.Type {
	case MonomialTypePrimitive:
		return "primitive-risch"
	case MonomialTypeHyperexponential:
		return "hyperexponential-risch"
	case MonomialTypeHypertangent:
		return "hypertangent-risch"
	case MonomialTypeNonlinear:
		return "nonlinear-risch"
	default:
		return "unknown"
	}
}

func classifyIntegrationOutcome(outcome *IntegrationOutcome) IntegrationStatus {
	if outcome == nil {
		return IntegrationStatusUnsupported
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted != "" && formatted != "Non-elementary integral" {
		if outcome.Certificate != nil && outcome.Certificate.Verification != nil {
			if outcome.Certificate.Verification.AcceptsUnskipped() {
				return IntegrationStatusSuccess
			}
			return IntegrationStatusUnsupported
		}
		return IntegrationStatusUnsupported
	}
	if outcome.ExactResult == nil {
		return IntegrationStatusUnsupported
	}
	if outcome.ExactResult.NonElementaryPart != nil && !hasIntegratedStructure(outcome.ExactResult) {
		if isRemainderWithoutProof(outcome) {
			return IntegrationStatusUnsupported
		}
		return IntegrationStatusNonElementary
	}
	if !outcome.ExactResult.IsElementary && (hasIntegratedStructure(outcome.ExactResult) || len(outcome.Residuals) > 0) {
		return IntegrationStatusPartial
	}
	if !outcome.ExactResult.IsElementary {
		// A certified core verdict (first/second-kind obstruction, infinity-divisor
		// non-torsion, ...) is a PROVED non-elementary outcome, not an unsupported miss.
		if strings.TrimSpace(outcome.ExactResult.NonElementaryReason) != "" {
			return IntegrationStatusNonElementary
		}
		return IntegrationStatusUnsupported
	}
	// An elementary result that the formatter could not print carries the sentinel text: no success, which would show
	// "Non-elementary integral" for an integral proved elementary (Ferratica-g9bqr).
	if formatted == "" && outcome.Certificate != nil && outcome.Certificate.Verification.AcceptsUnskipped() {
		return IntegrationStatusSuccess
	}
	return IntegrationStatusUnsupported
}

// isRemainderWithoutProof reports an exact-core result that carries a part it did not integrate and no reason why that
// part has no elementary integral. The routes that prove one state it (IntegrationResult.NonElementaryReason); the ones
// that decline, a compositum over the size guard for one, return the integrand alone. The name of the method says nothing
// about that: with sin(1)*sin(2)*sqrt(x^5+x+1) the highest generator of the tower is a constant tangent, so the method was
// "primitive-risch", and the decline of the algebraic core passed as a proof (Ferratica-s180n).
func isRemainderWithoutProof(outcome *IntegrationOutcome) bool {
	if outcome == nil || outcome.Certificate == nil {
		return false
	}
	cert := outcome.Certificate
	return cert.Engine == "exact-core" &&
		!cert.Verified &&
		strings.TrimSpace(cert.Reason) == ""
}

func classifyIntegrationOutcomeSemantics(outcome *IntegrationOutcome) IntegrationSemanticStatus {
	if outcome == nil {
		return IntegrationSemanticUnsupported
	}
	status := outcome.Status
	if status == "" {
		status = classifyIntegrationOutcome(outcome)
	}
	switch status {
	case IntegrationStatusSuccess:
		// A pending-review record (acceptPreExactCandidate step 4b, Ferratica-6mvdk) is
		// Valid so that the answer ships, but nothing verified it: it is neither proved_elementary
		// nor a CERTIFIED special function. Only the record counts here, never a stale Semantics.
		if outcomeHasPendingRecord(outcome) {
			return pendingReviewSemanticsFor(outcome.Formatted)
		}
		if containsNamedSpecialFunction(strings.TrimSpace(outcome.Formatted)) {
			return IntegrationSemanticCertifiedSpecialFunction
		}
		return IntegrationSemanticProvedElementary
	case IntegrationStatusNonElementary:
		if outcome.ExactResult != nil &&
			outcome.ExactResult.NonElementarySemantics == IntegrationSemanticCertifiedAbelianIntegral {
			return IntegrationSemanticCertifiedAbelianIntegral
		}
		return IntegrationSemanticProvedNonElementary
	case IntegrationStatusPartial:
		// An elementary part was found and the remainder carries the core's CERTIFIED reason
		// (certifiedNonElementaryReason threads only proved ones): f = D(g) + w with w proved to have
		// no elementary integral, so neither has f. That is a proof about the whole integrand, and
		// publicIntegrationText has always printed it as one; the label now says the same. Status
		// stays partial: it records that an elementary part exists.
		if partialOutcomeCarriesCertifiedReason(outcome) {
			return IntegrationSemanticProvedNonElementary
		}
		return IntegrationSemanticPartialResidual
	case IntegrationStatusUnsupported:
		if containsNamedSpecialFunction(strings.TrimSpace(outcome.Formatted)) {
			return IntegrationSemanticUnsupportedSpecialFunction
		}
		return IntegrationSemanticUnsupported
	default:
		return IntegrationSemanticUnsupported
	}
}

// partialOutcomeCarriesCertifiedReason reports a partial outcome (an elementary part plus a remainder)
// whose exact result carries a certified non-elementarity reason for the remainder.
func partialOutcomeCarriesCertifiedReason(outcome *IntegrationOutcome) bool {
	if outcome == nil || outcome.ExactResult == nil {
		return false
	}
	status := outcome.Status
	if status == "" {
		status = classifyIntegrationOutcome(outcome)
	}
	return status == IntegrationStatusPartial && strings.TrimSpace(outcome.ExactResult.NonElementaryReason) != ""
}

func hasIntegratedStructure(result *IntegrationResult) bool {
	if result == nil {
		return false
	}
	if result.RationalPartNum != nil && !result.RationalPartNum.IsZero() {
		return true
	}
	return len(result.LogParts) > 0 || len(result.ExpLogParts) > 0 || len(result.RealLogParts) > 0 || len(result.ArctanParts) > 0
}

func normalizeServiceFormattedForComparison(expr string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" || expr == "Non-elementary integral" {
		return expr
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		return expr
	}
	parsed = rewriteNeutralElements(parsed)
	return strings.TrimSpace(formatExpr(parsed))
}

func formatExactCoreForService(core *integrationExactCore, variable string, opts *IntegrateOptions) string {
	if core == nil || core.Result == nil {
		return ""
	}
	// Ferratica-29z57: applyWeierstrassPostProcess moves a tan(arg/2) rational part into
	// the sin/cos string it returns AND zeroes the rational part of the result it is given.
	// It must therefore run BEFORE formatting, or the rational part is printed twice (tan form
	// in `formatted`, trig form as TrigRational: the answer differentiates to twice the
	// integrand). It runs on a shallow copy so the shared core.Result is never consumed.
	result := *core.Result
	trigRational, _ := applyWeierstrassPostProcess(&result, variable, core.Builder)
	formatted := FormatIntegrationResultWithMode(&result, variable, opts.DisplayMode)
	if shouldUseASTResultConversion() {
		if astFormatted, ok := formatIntegrationResultViaAST(&result, variable); ok {
			formatted = astFormatted
		}
	}
	return strings.TrimSpace(FinalizeOutput(formatted, OutputFinalizeOptions{
		Variable:                      variable,
		Builder:                       core.Builder,
		VarSubstitutions:              result.VarSubstitutions,
		TrigArg:                       result.TrigArg,
		TrigRational:                  trigRational,
		ApplyLegacyTrigSimplification: true,
	}))
}

func tryFormatExactPrimitiveSpecialResult(expr, variable string, core *integrationExactCore, opts *IntegrateOptions, tracer *StructuredTracer) (string, *VerificationResult, string, bool) {
	if core == nil || core.Result == nil || core.Field == nil {
		return "", nil, "", false
	}
	exactFormatted := strings.TrimSpace(FormatIntegrationResultWithMode(core.Result, variable, opts.DisplayMode))
	if exactFormatted != "" &&
		exactFormatted != "Non-elementary integral" &&
		!containsInternalServiceVar(exactFormatted, core.Extensions, variable) &&
		!containsExposedInternalVar(exactFormatted, variable) {
		return "", nil, "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", nil, "", false
	}
	parsed = normalizeIntegrationServiceAST(parsed, variable)
	name, method := "Fresnel", "primitive-risch-fresnel-format"
	formatted, ok := tryIntegrateFresnelPrimitive(parsed, variable)
	if !ok || strings.TrimSpace(formatted) == "" {
		// Si(u), Ci(u) with D(u) constant: the core integrates the generator by parts over a tower
		// that also holds tan(u/2), and prints both generators (s2, u1). The same integration by
		// parts in closed form is (u*Si(u) + cos u)/u' and (u*Ci(u) - sin u)/u' (Si' = sin z/z,
		// Ci' = cos z/z, NIST Handbook 6.2.9, 6.2.11; Ferratica-cc1q7). Other tower answers
		// still print raw with heuristics off (Ferratica-cuvd8).
		name, method = "Si/Ci", "primitive-risch-sici-format"
		formatted, ok = tryIntegrateSiCiPrimitive(parsed, variable)
	}
	if !ok || strings.TrimSpace(formatted) == "" {
		return "", nil, "", false
	}
	// Advisory gate: the guarded verifier may legitimately SKIP (parametric radicals, splitting
	// fields), and a skip still accepts the exact-core surface form; the record is carried as is, so
	// Certificate.Verified follows its verdict (Certifies) and a skip is never labelled verified.
	ver := verifyByDifferentiationGuarded(expr, formatted, variable)
	if !ver.AcceptsUncertified() {
		return "", nil, "", false
	}
	if tracer != nil {
		tracer.PushSection("Exact-Core Special Formatting")
		tracer.AddStep("Method", "Reformatted an exact primitive "+name+" result into the canonical user-facing closed form without exposed tower variables.", "")
		tracer.AddStep("Candidate", "Accepted as the exact-core surface form.", formatted)
		appendServiceVerificationTrace(tracer, ver)
		tracer.PopSection()
	}
	return formatted, ver, method, true
}

func containsInternalServiceVar(formatted string, extensions []FieldExtensionInfo, variable string) bool {
	if strings.TrimSpace(formatted) == "" {
		return false
	}
	for _, ext := range extensions {
		name := strings.TrimSpace(ext.Var)
		if name == "" || name == variable {
			continue
		}
		if strings.Contains(formatted, name) {
			return true
		}
	}
	return false
}

// outcomeIsUncertifiedCoreAnswer reports an answer the exact core produced as a Σ ROOT SUM that it
// could not certify at the string level: the certificate does not mark it verified (its
// re-verification is skipped for RootSum forms). The answer may be exact in the function field;
// it is simply uncertified here, so a last-resort route the acceptance gate accepts may replace
// it. Explicit sqrt/log answers are NOT replaced even when their string re-verification was
// skipped: the conic infinity forms (Ferratica-gulq3) are pinned as rendered, and on main
// the Euler route never ran on them because the core had answered.
func outcomeIsUncertifiedCoreAnswer(outcome *IntegrationOutcome) bool {
	if outcome == nil || strings.TrimSpace(outcome.Formatted) == "" || isNonElementaryOutputString(outcome.Formatted) {
		return false
	}
	if !strings.Contains(outcome.Formatted, "Σ") {
		return false
	}
	return outcome.Certificate == nil || !outcome.Certificate.Verified
}
