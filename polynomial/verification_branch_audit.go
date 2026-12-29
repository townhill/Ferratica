package polynomial

import (
	"fmt"
	"strings"

	"ferratica/ast"
)

// Principal-branch audit of an exact verification certificate (Ferratica-zajtn).
//
// verifyByDifferentiationExact decides D(candidate) = integrand in a differential field tower whose
// radicals are ALGEBRAIC: a generator y with y^n = f stands for some root, and normalizeForVerification
// and the default FieldBuilder identify radicals that agree up to a root of unity ((x^3)^(1/3) with x,
// sqrt(sin(x)^2) with sin(x), the sqrt(x-1)*sqrt(x+1) of D acosh(x) with sqrt(x^2-1)). Such a zero
// proves the identity on ONE component of the function algebra (Schultz sec. 7, Lemma 7.4); on principal
// branches the two sides can differ by a locally constant root of unity:
//
//	(z1*z2)^w = z1^w z2^w exp(2 pi i w K(ln z1 + ln z2))      Corless-Jeffrey Theorem 5(b), p.31
//	(z^v)^w   = z^(vw) exp(2 pi i w K(v ln z))                Corless-Jeffrey Theorem 5(c), p.31
//	sqrt(z^2) is not z                                        Aslaksen test 2, p.32
//
// (pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf; PDF page N = journal page 27+N).
// Variables and parameters are real and an answer must hold for every real x, cut intervals included
// (Ferratica-k0co7), so that zero is not a certificate. The review of 2026-11-22 found it
// certifying acosh(x) for 1/sqrt(x^2-1) (wrong for x < -1), x^2/2 for (x^3)^(1/3) and -cos(x) for
// sqrt(1-cos(x)^2) (wrong for x < 0).
//
// Each fallback inside the exact path builds its own sign-blind field, so the audit is applied ONCE, to
// the verdict the path returns, rather than rewrite by rewrite:
//
//  1. A pair with no radical, no inverse function whose derivative adjoins a radical, and no logarithm
//     that a branch-blind rewrite of normalizeForVerification touches (logRewriteNeedsBranchAudit) needs
//     no audit.
//  2. Otherwise the certificate stands only if the RAW pair, with no normalization, passes the
//     branch-safe exact certificate radicalTransportCertifiesExactlyWith: branch-safe builder,
//     Kummer-independent tower, and logarithms that keep their locally constant term
//     (rewriteOrCertifyLog, Ferratica-0y53q.1).
//  3. Failing that, the pair is sampled by principal-branch complex AD, on the real axis and off it. A
//     decisive disagreement is a refutation. Agreement is a sample, not a proof, and is recorded as
//     VerdictNumericallyConsistent: the answer keeps shipping, labelled pending review.
//  4. If the samples cannot be evaluated or disagree only at the level of float64 conditioning, nothing
//     was established on principal branches. The record is VerdictPendingReview: the answer ships as it
//     did (declining it would drop answers the evaluator merely cannot read, such as Cl_2), and it is
//     no longer labelled verified.

// branchAuditAgreementTol is the relative error below which a complex-AD sample counts as agreeing.
const branchAuditAgreementTol = 1e-7

// branchAuditRefutationTol is the relative error from which a sample counts as a decisive witness. A
// wrong root of unity or a dropped 2*pi*i changes the derivative by a factor or term of order one; a
// float64 disagreement between the two tolerances is conditioning, not a witness
// (Ferratica-uzrxh), and leaves the record inconclusive.
const branchAuditRefutationTol = 1e-2

// branchAuditInverseCalls are the inverse functions whose derivative adjoins a square root.
var branchAuditInverseCalls = map[string]bool{
	"asin": true, "arcsin": true, "acos": true, "arccos": true,
	"asec": true, "arcsec": true, "acsc": true, "arccsc": true,
	"asinh": true, "arcsinh": true, "arsinh": true,
	"acosh": true, "arccosh": true, "arcosh": true,
	"asech": true, "arcsech": true, "arsech": true,
	"acsch": true, "arccsch": true, "arcsch": true,
}

// branchAuditRootCalls are the calls that denote a root.
var branchAuditRootCalls = map[string]bool{"sqrt": true, "cbrt": true, "root": true, "surd": true, "nthroot": true}

// logRewriteNeedsBranchAudit reports whether one of normalizeForVerification's branch-blind logarithm
// rewrites changes e: log(x^n) -> n*log(x), log(a/b) -> log(a) - log(b) and log(c*sin(u)) -> log(c) +
// log(sin(u)) (rewritePositiveIntegerLogPowersForVerification, rewriteLi2VerificationLogQuotients,
// rewritePhase13ClausenLogForms). Each is exact only up to a multiple of 2*pi*i (Corless-Jeffrey
// Theorems 3 and 5(a), pp.30-31), and applied to both sides it certified log(x)^2 for log(x^2)/x. A
// logarithm none of them touches is the builder's alone, and the builder keeps the locally constant
// term of a dependent logarithm (rewriteOrCertifyLog, Ferratica-0y53q.1), so it needs no audit.
func logRewriteNeedsBranchAudit(e ast.Expr, variable string) bool {
	if e == nil {
		return false
	}
	before := formatExpr(e)
	rewritten := rewritePositiveIntegerLogPowersForVerification(cloneExprAST(e), variable)
	rewritten = rewriteLi2VerificationLogQuotients(rewritten)
	rewritten = rewritePhase13ClausenLogForms(rewritten, variable)
	return formatExpr(rewritten) != before
}

// astHasNonConstantSymbol reports whether e mentions the variable or a parameter: any symbol other than
// pi, e and i. A radical or logarithm of a number (sqrt(pi), log(2)) has one principal value and takes
// part in no identification that depends on a sign, so it needs no audit.
func astHasNonConstantSymbol(e ast.Expr) bool {
	syms := map[string]bool{}
	collectSymbolNames(e, syms)
	for s := range syms {
		switch strings.ToLower(s) {
		case "pi", "e", "i":
		default:
			return true
		}
	}
	return false
}

// astNeedsBranchAudit reports whether e contains a root call, a power with a non-integer rational
// exponent, or an inverse function whose derivative adjoins a square root, applied to an argument
// that is not a number.
func astNeedsBranchAudit(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		if t.Op == ast.BinaryPow {
			if _, q, ok := extractRationalLiteralExponent(t.Right); ok && q != 1 && astHasNonConstantSymbol(t.Left) {
				return true
			}
		}
		return astNeedsBranchAudit(t.Left) || astNeedsBranchAudit(t.Right)
	case *ast.UnaryExpr:
		return t != nil && astNeedsBranchAudit(t.Expr)
	case *ast.CallExpr:
		if t == nil {
			return false
		}
		if t.Callee != nil && len(t.Args) > 0 && astHasNonConstantSymbol(t.Args[0]) {
			name := strings.ToLower(strings.TrimSpace(t.Callee.Name))
			if branchAuditRootCalls[name] || branchAuditInverseCalls[name] {
				return true
			}
		}
		for _, a := range t.Args {
			if astNeedsBranchAudit(a) {
				return true
			}
		}
	}
	return false
}

// auditPrincipalBranchCertificate applies the audit described in the file comment to the verdict v of
// verifyByDifferentiationExact. Any verdict other than Verified is returned unchanged.
func auditPrincipalBranchCertificate(v *VerificationResult, integrand, integral, variable string, parsedIntegrand, parsedIntegral ast.Expr) *VerificationResult {
	if !v.Certifies() {
		return v
	}
	// A Gauss 2F1 or Kummer 1F1 answer is certified inside the exact path by its own branch-aware check
	// (verifyHypergeometricAnswerByComplexAD, verifyKummerMByDerivativeRule), not by the sign-blind field:
	// the symbolic verifier has no extension for either function. Those certificates are a separate policy
	// (Ferratica-0v2in) and are not this audit's to withdraw.
	if astHasCall(parsedIntegral, "Hypergeometric2F1") || astHasCall(parsedIntegral, "Hypergeometric1F1") {
		return v
	}
	if !astNeedsBranchAudit(parsedIntegrand) && !astNeedsBranchAudit(parsedIntegral) &&
		!logRewriteNeedsBranchAudit(parsedIntegrand, variable) && !logRewriteNeedsBranchAudit(parsedIntegral, variable) {
		return v
	}
	// The certificate builds the raw pair, and the builder has no cbrt call: cbrt(u) is spelled as the
	// principal power u^(1/3) it denotes (cdEval reads it the same way), which is a definition and not an
	// identification.
	rawIntegral := strings.TrimSpace(formatExpr(rewriteCbrtCallsToPowers(cloneExprAST(parsedIntegral))))
	rawIntegrand := strings.TrimSpace(formatExpr(rewriteCbrtCallsToPowers(cloneExprAST(parsedIntegrand))))
	if rawIntegral != "" && rawIntegrand != "" && radicalTransportCertifiesExactlyWith(rawIntegral, rawIntegrand, variable, true) {
		return v
	}
	// A radical of a transcendental function, which the tower certificate above does not admit: the
	// kernel-substitution certificate takes principal roots by definition, so it is branch-safe too
	// (kernel_substitution_certificate.go, Ferratica-l006o).
	if rawIntegral != "" && rawIntegrand != "" {
		if kernel, ok := kernelSubstitutionCertificate(rawIntegrand, rawIntegral, variable); ok {
			return kernel
		}
	}
	withdrawn := "the exact check identifies radicals only up to a root of unity and logarithms only up to a multiple of 2*pi*i (Corless-Jeffrey Thms 3 and 5, pp.30-31), " +
		"and the branch-safe exact certificate did not decide the pair (record withdrawn: " + strings.TrimSpace(v.Details) + ")"

	bindings := radicalTransportBindings(radicalTransportParams(variable, parsedIntegrand, parsedIntegral))
	sampleSets := []struct {
		name     string
		points   []complex128
		realAxis bool
	}{
		{"real-axis", radicalRealAxisSamples, true},
		{"complex", radicalTransportSamples, false},
	}
	allAgree := true
	for bi, binding := range bindings {
		for _, set := range sampleSets {
			var verdict cdVerdict
			var err error
			if set.realAxis {
				verdict, err = verifyByComplexADAtRealAxis(integral, integrand, variable, binding, set.points)
			} else {
				verdict, err = verifyByComplexADAt(integral, integrand, variable, binding, set.points)
			}
			if err != nil || verdict.checked == 0 {
				allAgree = false
				continue
			}
			if verdict.worst >= branchAuditRefutationTol {
				return newRefuted(
					fmt.Errorf("D(integral) ≠ integrand on principal branches"),
					fmt.Sprintf("refuted on principal branches: D(integral) differs from the integrand at a %s sample "+
						"(parameter binding %d of %d, worst relative error %.3g over %d points); %s",
						set.name, bi+1, len(bindings), verdict.worst, verdict.checked, withdrawn))
			}
			if verdict.worst > branchAuditAgreementTol || verdict.checked*3 < len(set.points) {
				allAgree = false
			}
		}
	}
	if allAgree {
		return newNumericallyConsistent("numerically consistent on principal branches (not a certificate): D(integral) matches the " +
			"integrand at the real-axis and complex samples; " + withdrawn)
	}
	return pendingReviewRecord("pending review: equal in the differential field, not established on principal branches (the samples " +
		"could not be evaluated decisively); " + withdrawn)
}
