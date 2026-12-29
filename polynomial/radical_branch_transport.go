package polynomial

// Branch transport of square roots in a finished antiderivative (Ferratica-d0i8, made
// complete and region-independent by Ferratica-34h2).
//
// Source: R. M. Corless, D. J. Jeffrey, "The Unwinding Number", SIGSAM Bulletin 30(2) (1996),
// pp.28-35 (pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf). On principal
// branches, Theorem 5 (p.31) gives
//
//	(z1*z2)^w = z1^w * z2^w * exp(2*pi*i*w*K(ln z1 + ln z2)),   (z^v)^w = z^(v*w) * exp(2*pi*i*w*K(v ln z)),
//
// so the rewrites the pipeline applies to an integrand before integrating it -- merging
// sqrt(A)*sqrt(B) into sqrt(A*B), splitting sqrt(p/q) into sqrt(p)/sqrt(q), pulling a square out
// of sqrt(S^2*Q) -- are exact only on the clearcut region where the unwinding number vanishes,
// and off it change the integrand by the locally constant factor -1. An answer written in the
// rewritten radicals is then wrong there: int 1/(sqrt(x+100)*sqrt(x+99)) came out as
// log(x + sqrt(x^2+199*x+9900) + 199/2), whose sign is wrong for x < -100.
//
// The repair is exact, not a patch. By Bronstein, Symbolic Integration I, Thm 3.2.3 (p.82) and
// Thm 3.2.4(i) (p.85), D extends uniquely to an algebraic extension and commutes with its
// automorphisms and embeddings. So if F(x, s) is an antiderivative of g(x)*s with s^2 = M, then
// for ANY expression t with t^2 = M identically, F(x, t) is an antiderivative of g(x)*t. Every
// square root sqrt(M) of the answer that is not a radical of the integrand is replaced by such a
// t built from the integrand's own radicals: the push-forward through the original generators
// used elsewhere (Trager App. A.1, p.290).
//
// Which M admit such a t is Kummer theory, exponent 2 (Lang, Algebra, GTM 211, Ch. VI §8; not in
// the repo's image sources -- Trager App. A.1 ASSUMES the radicals independent, it never decides
// it). Over F = Q(params)(x), sqrt(M) lies in F(sqrt P_1, ..., sqrt P_k) iff M = c^2 * prod
// P_i^{e_i} with c in F and e in {0,1}^k, and every element of that field whose square is in F
// has that shape. radical_square_class.go decides this exactly and completely, so "no e works"
// proves sqrt(M) is a new independent generator, which is then kept as written.
//
// Why ALWAYS transport, and why samples may pick the sign. When every square root in play (the
// integrand's, the answer's, numeric ones, and sqrt(-1) if i appears) is Kummer-independent, the
// expressions live in a FIELD L, and principal-branch evaluation on any region of C is an
// injective field homomorphism out of L. So D(answer) - integrand, an element of L, vanishes on
// one region iff it is 0 in L iff it vanishes on every region. With a DEPENDENT set (sqrt(AB)
// beside sqrt(A), sqrt(B)) the ring is a product of fields and a sample window sees only one
// factor: that is exactly how the old "already verifies at the samples, keep it" shortcut
// shipped the answer above. Hence: transport whenever a t exists, and use the samples only to
// choose +t or -t per radical (the two differ by sign everywhere, so any evaluable sample
// separates them). Every parameter is bound (two generic bindings), since the evaluator cannot
// sample an unbound symbol.
//
// Acceptance. radicalTransportCertifiesExactly checks D(answer) = integrand exactly in the
// builder's field when that field's square roots are themselves independent, which by the
// argument above holds on every region AND for every parameter value. Without it, the transport
// rests on the sample identity test, which is decisive per region but only checks the two
// parameter bindings; the outcome's certificate says which of the two it was. The exact
// certificate is a certificate of the TRANSPORTED string, so it is also what the outcome's
// Verification, Verified flag and Status then describe, in place of the verdicts on the
// pre-transport string (recordTransportedAnswer, Ferratica-ea3f); the numeric test never
// upgrades a status.
//
// Declined here, tracked separately: integrands whose own square roots are Kummer-dependent (no
// single transport is right on every region; Ferratica-8p61), and non-square-root
// algebraic powers (cube roots, ...), which need Kummer theory of higher exponent.
// VerifyByDifferentiation's normalizeForVerification re-applies the branch-blind merges, so it
// is never used for the certificate here (Ferratica-c3q0).
//
// A RENDERED ROOT SUM  Sigma_{z: P(z) = 0} c(z)*log(v(x,z))  is not parseable, so the path in this
// file cannot read it. It is dispatched, before the unparseable-notation decline, to
// transportRootSumAnswerRadicals (radical_branch_transport_rootsum.go, Ferratica-mx1l),
// which applies the same algebra (planSqrtTransport / applySqrtTransport below) termwise over the
// constant roots, and is always numeric-only (exact=false).

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// radicalTransportSamples straddle the real axis at +-0.1i over both signs of x, so that every
// sign pattern of low-degree radicands on R is visited from both half-planes, plus points far
// from the axis. None sits on a simple rational point where a radicand could vanish.
var radicalTransportSamples = []complex128{
	complex(-6.3, 0.1), complex(-6.3, -0.1), complex(-3.1, 0.1), complex(-3.1, -0.1),
	complex(-1.7, 0.1), complex(-1.7, -0.1), complex(-0.55, 0.1), complex(-0.55, -0.1),
	complex(0.35, 0.1), complex(0.35, -0.1), complex(1.3, 0.1), complex(1.3, -0.1),
	complex(2.3, 0.1), complex(2.3, -0.1), complex(4.7, 0.1), complex(4.7, -0.1),
	complex(7.9, 0.1), complex(7.9, -0.1),
	complex(0.2, 1.5), complex(-0.3, -1.5), complex(1.1, 3.0), complex(-1.2, -3.0),
}

// radicalTransportPositiveParamValues and radicalTransportNegativeParamValues seed the two
// bindings of radicalTransportBindings: EVERY parameter gets a distinct value of each sign. The
// former 3-parameter cap left the rest unbound, so no sample evaluated and the transport silently
// declined (sqrt(a)*sqrt(a*x) + b + c + d). One generic binding already separates +t from -t;
// the second, of the opposite sign, also exercises the sign a parameter-dependent merge breaks.
var radicalTransportPositiveParamValues = []float64{2.3, 3.7, 1.9, 4.3, 2.9, 5.3, 1.7, 3.1}
var radicalTransportNegativeParamValues = []float64{-1.3, -2.7, -0.7, -3.3, -1.9, -4.1, -0.9, -2.3}

func radicalTransportPositiveValueAt(i int) float64 {
	if i < len(radicalTransportPositiveParamValues) {
		return radicalTransportPositiveParamValues[i]
	}
	k := i - len(radicalTransportPositiveParamValues)
	return 1.3 + 0.61*float64(k+1)
}

func radicalTransportNegativeValueAt(i int) float64 {
	if i < len(radicalTransportNegativeParamValues) {
		return radicalTransportNegativeParamValues[i]
	}
	k := i - len(radicalTransportNegativeParamValues)
	return -(0.9 + 0.53*float64(k+1))
}

type sqrtRadicalAtom struct {
	radicand ast.Expr      // as written
	rf       *RationalFunc // the radicand in K(x), K = Q(params); nil if it is not rational
}

// transportOutcomeRadicals applies transportAnswerRadicalsToIntegrandDetailed to a finished
// outcome and makes the outcome's RECORD describe the answer it now returns
// (Ferratica-ea3f, recordTransportedAnswer).
//
// The verification, status and semantics that integrateExprUntransported produced are verdicts on
// the PRE-transport string, which is written in the radicals the pipeline merged, split or
// extracted. That string and the transported one are different expressions: on the component of
// the function algebra where sqrt(15*x^2-x-6) = -sqrt(-2+3*x)*sqrt(3+5*x), the merged answer for
// 1/(x*sqrt(-2+3*x)*sqrt(3+5*x)) differentiates to MINUS the integrand, a correct refutation of
// that string, while the transported answer is correct. Leaving the old record in place shipped a
// verified-exactly answer labelled "unsupported / refuted", with a Reason that contradicted its own
// Verification. So when the transported answer carries an exact field certificate
// (radicalTransportCertifiesExactly) it gets a fresh verification record and the status is
// re-derived from it; when it carries only the principal-branch numeric identity test, no
// certificate is claimed and no status is upgraded, but a stale refutation of the old string is
// retired, because it no longer describes what is returned.
func transportOutcomeRadicals(outcome *IntegrationOutcome, expr, variable string) {
	if outcome == nil {
		return
	}
	prior := outcome.Formatted
	out, exact, ok := transportAnswerRadicalsToIntegrandDetailed(prior, acoshAsPrincipalLogForTransport(expr, variable), variable)
	if !ok {
		return
	}
	recordTransportedAnswer(outcome, prior, out, exact)
}

// acoshAsPrincipalLogForTransport spells each acosh(u) of an integrand through its principal definition
// log(u + sqrt(u-1)*sqrt(u+1)). The builder reads acosh(u) as log(u + sqrt(u^2-1)), the same function
// only for Re u > 0: sqrt(u-1)*sqrt(u+1) and sqrt(u^2-1) differ by the unwinding factor on the left half
// plane (Corless-Jeffrey 1996, Thm 1 p.30), so ((1/2)*x^2*log(x + sqrt(x^2 - 1)) + ...) for x*acosh(x) is
// wrong at x = -6.3 + 0.1*i, which the refuter sees as soon as it can read acosh. Written this way the
// integrand offers the transport the two radicals s -> sqrt(u-1)*sqrt(u+1) needs. Any other integrand
// comes back unchanged.
func acoshAsPrincipalLogForTransport(expr, variable string) string {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return expr
	}
	changed := false
	var rewrite func(ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
				switch strings.ToLower(n.Callee.Name) {
				case "acosh", "arccosh":
					changed = true
					u := rewrite(n.Args[0])
					one := ast.NewInteger(big.NewInt(1))
					root := ast.NewMul(ast.NewCall("sqrt", ast.NewSub(cloneExprAST(u), one)), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(u), one)))
					return ast.NewCall("log", ast.NewAdd(cloneExprAST(u), root))
				}
			}
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return e
	}
	rewritten := rewrite(parsed)
	if !changed {
		return expr
	}
	return strings.TrimSpace(formatExpr(rewritten))
}

// Reason notes recordTransportedAnswer attaches, one per kind of acceptance.
const (
	radicalTransportExactNote = "square roots transported to the integrand's own radicals (Corless-Jeffrey unwinding number, Thm 5; Kummer-independent basis) and certified exactly: D(answer) = integrand in the integrand's radical field"

	radicalTransportNumericNote = "square roots transported to the integrand's own radicals (Corless-Jeffrey unwinding number, Thm 5; Kummer-independent basis); no exact field certificate, accepted by the principal-branch complex-AD identity test at generic points (decisive on every region since the radicals are Kummer-independent; parameters checked at two generic bindings)"

	// radicalTransportRootSumNumericNote is the numeric note for a RENDERED ROOT SUM
	// (radical_branch_transport_rootsum.go, Ferratica-mx1l). It is never exact: a rendered
	// root sum has no field certificate, so the only evidence is the principal-branch complex AD of
	// the rendered answer itself.
	radicalTransportRootSumNumericNote = "square roots of the rendered root sum transported to the integrand's own radicals termwise over its constant roots (Bronstein, Symbolic Integration I, Thm 3.2.3 p.82 / Thm 3.2.4(i) p.85: D extends uniquely and commutes with the embedding s -> t, applied termwise since Dz = 0; Corless-Jeffrey Thm 5; Kummer-independent basis); no exact certificate exists for a rendered root sum, accepted by principal-branch complex AD of the rendered root sum (roots recovered at 256 bits, disagreements re-evaluated at 256 bits; parameters at two generic bindings); numeric only"

	// radicalTransportExactDetails must not start with "refuted:" (the legacy refutation prefix that
	// Kind reads on a record without a verdict; this record carries VerdictVerified).
	radicalTransportExactDetails = "✓ verified exactly: D(answer) = integrand in the field generated by the integrand's own square roots, which are Kummer-independent (Lang, Algebra, Ch. VI §8), so the identity holds on every region of C and for every parameter value (transported answer, Ferratica-ea3f)"

	// radicalTransportNumericOnlyDetails replaces a stale refutation when the transported answer
	// has no exact certificate. It is a skip, not a pass: Valid=true here is only the repo's
	// backward-compatible spelling of a skip (the verdict, VerificationResult.Kind, is authoritative).
	radicalTransportNumericOnlyDetails = "skipped: the transported answer has no exact field certificate; it passes the principal-branch complex-AD identity test at generic points (decisive on every region because the radicals are Kummer-independent; parameters at two bindings)"

	// radicalTransportRootSumNumericOnlyDetails is the same for a transported rendered root sum.
	radicalTransportRootSumNumericOnlyDetails = "skipped: the transported root-sum answer has no exact certificate; it passes the principal-branch complex AD of the rendered root sum at generic points (roots recovered and disagreements re-evaluated at 256 bits; parameters at two bindings)"
)

// recordTransportedAnswer makes outcome describe the transported answer out, which replaced the
// pre-transport answer prior (Ferratica-ea3f). exact says whether out carries an exact
// field certificate (radicalTransportCertifiesExactly) or only the principal-branch numeric
// identity test.
//
// exact: D(out) = integrand holds in the field generated by the integrand's own square roots, which
// transportAnswerRadicalsToIntegrandDetailed has checked are Kummer-independent (Lang VI §8), so it
// holds on every region of C and every parameter value -- the acceptance standard of CLAUDE.md
// ("checked by exact differentiation"), for the string actually returned. The certificate gets a
// fresh Valid, non-skipped Verification and Verified=true, and a Status of Unsupported (or Success)
// is re-derived from it, Semantics after Status (classifyIntegrationOutcomeSemantics reads it).
// Any other Status (Partial, NonElementary, ...) is a statement about the integral, not about this
// string, and is left alone. What the old record said about the old string goes into Reason, never
// into Details.
//
// not exact: the numeric test is not a certificate and never upgrades a status. A prior pass or
// skip is kept as it was. A prior REFUTATION concerned a different string, so it is retired to
// Reason and the record becomes an explicit skip: the status stays what it was, Unsupported.
//
// With no Certificate there is nothing to correct unless exact, in which case one is created.
func recordTransportedAnswer(outcome *IntegrationOutcome, prior, out string, exact bool) {
	if outcome == nil {
		return
	}
	outcome.Formatted = out
	cert := outcome.Certificate
	if cert == nil {
		if !exact {
			return
		}
		cert = &IntegrationCertificate{Engine: "radical-branch-transport", Method: "radical-branch-transport"}
		outcome.Certificate = cert
	}

	priorNote, priorRefuted := describePreTransportVerification(prior, cert.Verification, exact)
	notes := []string{radicalTransportNumericNote}
	skipDetails := radicalTransportNumericOnlyDetails
	if answerHasRootSum(out) {
		// A rendered root sum is transported termwise and never carries an exact certificate
		// (Ferratica-mx1l): its note says so instead of claiming the plain identity test.
		notes = []string{radicalTransportRootSumNumericNote}
		skipDetails = radicalTransportRootSumNumericOnlyDetails
	}
	if exact {
		notes = []string{radicalTransportExactNote}
	}
	if priorNote != "" {
		notes = append(notes, priorNote)
	}
	for _, n := range notes {
		if strings.TrimSpace(cert.Reason) == "" {
			cert.Reason = n
		} else {
			cert.Reason += "; " + n
		}
	}

	if exact {
		cert.Verification = newVerified(radicalTransportExactDetails)
		cert.Verified = cert.Verification.Certifies()
		if outcome.Status == IntegrationStatusUnsupported || outcome.Status == IntegrationStatusSuccess {
			outcome.Status = classifyIntegrationOutcome(outcome)
			outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
		}
		return
	}
	if priorRefuted {
		cert.Verification = newSkipped(skipDetails)
	}
}

// outcomeCarriesRadicalTransportAcceptance reports an answer that recordTransportedAnswer accepted by the
// principal-branch complex-AD identity test without an exact certificate. Its status is not upgraded and its
// record may read skipped (a refuted pre-transport record is retired), but it is not an unchecked answer.
func outcomeCarriesRadicalTransportAcceptance(outcome *IntegrationOutcome) bool {
	if outcome == nil || outcome.Certificate == nil {
		return false
	}
	reason := outcome.Certificate.Reason
	return strings.Contains(reason, radicalTransportNumericNote) || strings.Contains(reason, radicalTransportRootSumNumericNote)
}

// describePreTransportVerification words what the pre-transport Verification said about the
// pre-transport string prior, for Certificate.Reason. refuted reports a decisive failure (Valid
// false and not a skip). The note is empty when there was no record. When exact, a fresh record
// replaces the old one, so a prior skip or pass is worded too and which check had passed is not
// lost. When not exact the old record is kept, so a refutation (which is retired) is worded, and a
// valid, non-skipped record (which is kept) is worded as the record of the PRE-transport string:
// its Details describe a check of that string, and the numeric note around it says the returned
// answer has no exact certificate, so without this sentence the Reason and the Details would
// contradict each other (a rendered root sum, for instance, is returned with Verified=true and the
// classical-substitution Details of the merged string it replaced -- Ferratica-mx1l).
func describePreTransportVerification(prior string, v *VerificationResult, exact bool) (note string, refuted bool) {
	if v == nil {
		return "", false
	}
	details := strings.TrimSpace(v.Details)
	if details == "" && v.Error != nil {
		details = v.Error.Error()
	}
	switch {
	case v.IsSkipped():
		if !exact {
			return "", false
		}
		details = strings.TrimSpace(strings.TrimPrefix(details, "skipped:"))
		return "the pre-transport check was skipped (" + details + ")", false
	case !v.AcceptsUncertified():
		details = strings.TrimSpace(strings.TrimPrefix(details, "refuted:"))
		if exact {
			return "the pre-transport form " + prior + " was refuted (" + details + "): that is the branch defect the transport repairs", true
		}
		return "the pre-transport form " + prior + " was refuted (" + details + "); that record concerns a different string than the one returned and is superseded", true
	case exact:
		return "the pre-transport form was verified (" + details + ")", false
	default:
		// not exact, valid, not a skip: the record is KEPT, and says whose it is.
		if details == "" {
			details = "no details recorded"
		}
		return "the retained verification record (" + details + ") is that of the pre-transport form " + prior + ", which the transport replaced; it is not a certificate of the returned answer", false
	}
}

// transportAnswerRadicalsToIntegrand is the thin, backward-compatible wrapper around
// transportAnswerRadicalsToIntegrandDetailed for callers that do not need the exactness flag.
func transportAnswerRadicalsToIntegrand(answer, integrand, variable string) (string, bool) {
	out, _, ok := transportAnswerRadicalsToIntegrandDetailed(answer, integrand, variable)
	return out, ok
}

// transportAnswerRadicalsToIntegrandDetailed rewrites the square roots of answer that are not
// radicals of integrand into expressions in the integrand's own radicals, as described in the
// file header. exact reports whether the returned answer carries an exact field certificate
// (radicalTransportCertifiesExactly) rather than only the principal-branch numeric identity test;
// it is meaningful only when ok is true. It returns ok=false, leaving the answer alone, when
// nothing needs transporting, when the integrand's own radicals are Kummer-dependent (the
// argument in the file header does not apply there -- Ferratica-8p61), or when no sign
// choice verifies. An answer in the rendered root-sum notation is handed to
// transportRootSumAnswerRadicals and is never exact.
func transportAnswerRadicalsToIntegrandDetailed(answer, integrand, variable string) (out string, exact bool, ok bool) {
	return transportAnswerRadicalsToIntegrandCore(answer, integrand, variable, true)
}

// transportAnswerRadicalsToIntegrandCore is transportAnswerRadicalsToIntegrandDetailed with the
// exact field certificate optional. wantExact=false stops after the principal-branch numeric
// identity test (radicalTransportVerifies) and reports exact=false: the pre-exact acceptance gate
// (preexact_acceptance.go, Ferratica-23vv) only needs to know WHICH string IntegrateExpr will
// ship, and must not pay the certificate's field build for a candidate it may then decline.
func transportAnswerRadicalsToIntegrandCore(answer, integrand, variable string, wantExact bool) (out string, exact bool, ok bool) {
	answer = strings.TrimSpace(answer)
	if answer == "" || variable == "" || isNonElementaryOutputString(answer) {
		return "", false, false
	}
	// A rendered root sum  Sigma_{z: P(z) = 0} c(z)*log(v(x,z))  is not parseable, so the path
	// below cannot read it; it has its own transport, termwise over the constant roots
	// (radical_branch_transport_rootsum.go, Ferratica-mx1l). It is never exact: no field
	// certificate exists for a rendered root sum, so its acceptance is the numeric test alone and
	// recordTransportedAnswer never upgrades a status for it.
	if answerHasRootSum(answer) {
		out, ok := transportRootSumAnswerRadicals(answer, integrand, variable)
		return out, false, ok
	}
	if containsNonParserDisplayNotation(answer) {
		return "", false, false
	}
	aAST, errs := parser.Parse(answer)
	if len(errs) > 0 || aAST == nil {
		return "", false, false
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		return "", false, false
	}

	params := radicalTransportParams(variable, iAST, aAST)
	// An inverse sine hides sqrt(1-w^2); expose it where the principal value is not provably the
	// integrand's radical product (radical_branch_transport_inverse_sine.go, Ferratica-vaztl).
	if exposed, changed := exposeInverseSineRadicals(aAST, iAST, variable, params); changed {
		aAST = exposed
	}
	rewritten, okPlan := planSqrtTransport(iAST, []ast.Expr{aAST}, nil, variable, params)
	reciprocal := false
	if !okPlan {
		// An integrand radical that is not a rational function of x (sqrt(cot(x))) cannot enter the
		// Kummer analysis above, but the reciprocal presentation the pipeline gave it can still be
		// undone exactly (radical_reciprocal_transport.go, Ferratica-jr29g).
		rewritten, okPlan = planSqrtReciprocalTransport(iAST, []ast.Expr{aAST}, variable, params)
		reciprocal = okPlan
	}
	if !okPlan {
		return "", false, false
	}

	// Signs: enumerate the 2^m choices of the m rewritten needs (m <= 6, enforced by
	// planSqrtTransport).
	bindings := radicalTransportBindings(params)
	total := 1 << uint(len(rewritten))
	for code := 0; code < total; code++ {
		var cancelled, sub ast.Expr
		if reciprocal {
			// No display cancellation here: cancelSameRadicandFactors keys every factor through a
			// field build, which for a tan or cot radicand ran 7 s on sqrt(cot(x/2))'s answer for a
			// cosmetic gain (the pipeline's own sqrt(tan(x))^2 is not cancelled either).
			sub = substituteSqrtTransport(aAST, rewritten, code, variable, params)
			cancelled = sub
		} else {
			cancelled, sub = applySqrtTransport(aAST, rewritten, code, variable, params)
		}
		// verificationASTFieldBuildTooLarge (verification.go) estimates the cost of the exact
		// certificate below from a CHEAP syntactic proxy: it keys repeated radicals by their
		// formatExpr STRING, so several differently-spelled copies of the same radicand (which
		// substituteSqrtRadicals' repeated substitution can produce, one per occurrence) count
		// as several distinct high-degree generators and the estimate saturates -- correctly
		// steering the caller away from an expensive field build. cancelSameRadicandFactors is a
		// DISPLAY simplification: it does not change how algebraically complex the answer
		// actually is, only how many redundant copies of each radicand's spelling remain in the
		// text. Measuring cost on the CANCELLED candidate would let that same cheap proxy read
		// artificially low -- exactly the case that hung radicalTransportCertifiesExactly's
		// DerivRationalFunc for x^2*sqrt((-a+x)/(b-x)) with parameters, where the answer carries
		// the same two radicals through arctan and three powers of their ratio
		// (Ferratica-34h2). So the guard is evaluated on the PRE-cancellation form, which
		// is never smaller and is exactly what the guard's authors sized it against.
		tooLargeBeforeCancel, _ := verificationASTFieldBuildTooLarge(sub, variable)
		candidate := strings.TrimSpace(formatExpr(cancelled))
		if candidate == "" || candidate == answer {
			continue
		}
		if radicalTransportVerifies(candidate, integrand, variable, bindings) {
			// The reciprocal presentation is not given the exact field certificate: its builder
			// identifies sqrt(Z) with 1/sqrt(1/Z) on the component Z > 0 only, and the field build
			// for a tan or cot radicand costs seconds. exact=false claims nothing and upgrades no
			// status; the candidate's acceptance is the sample test above.
			exact := wantExact && !reciprocal && !tooLargeBeforeCancel && radicalTransportCertifiesExactly(candidate, integrand, variable)
			return candidate, exact, true
		}
	}
	return "", false, false
}

// sqrtTransportRewrite is one answer square root sqrt(atom) that is to be replaced by expr, an
// expression in the integrand's own radicals with expr^2 = atom identically (positive branch; the
// sign is chosen per candidate, see applySqrtTransport).
type sqrtTransportRewrite struct {
	atom sqrtRadicalAtom
	expr ast.Expr
	// coeff and factors record the Kummer representation atom = coeff^2 * prod(factors): coeff is
	// the rational-function coefficient after the display sign normalization, factors the radicands
	// of the basis radicals with e[i] set, in basis order (empty when atom is itself a square).
	// radical_branch_transport_inverse_sine.go reads them (Ferratica-vaztl).
	coeff   *RationalFunc
	factors []ast.Expr
}

// planSqrtTransport is the algebraic half of the transport: it decides, once and exactly, which
// square roots of the answer must be rewritten and as what, and nothing about signs or samples.
// iAST is the integrand; answerParts are the expressions of the answer whose radicals are to be
// rewritten (a plain answer is one part; a rendered root sum is its template, and every block's
// coefficient and logarithm argument); fixedFrom are further expressions whose NUMERIC radicals
// must join the Kummer basis without ever being rewritten (a root sum's defining polynomials).
// params are the declared parameters.
//
// It declines (ok=false) when a non-square-root algebraic power occurs anywhere, when an integrand
// radicand is not a rational function of x over Q(params) (a nested radical), when the answer has
// no square root at all or one it cannot place in Q(params)(x), when the integrand's own radicals
// are Kummer-dependent (Ferratica-8p61: no single transport is right on every region),
// when nothing needs rewriting, and when more than 6 radicals would need a sign (CLAUDE.md
// Section 7 guardrail: 2^6 candidates; a genuinely dependent set was caught by the independence
// check, so a larger count comes only from a pathologically large answer, and the cap can only
// cause a decline, never a wrong answer).
func planSqrtTransport(iAST ast.Expr, answerParts, fixedFrom []ast.Expr, variable string, params []string) ([]sqrtTransportRewrite, bool) {
	if iAST == nil {
		return nil, false
	}
	// The Kummer analysis below (radical_square_class.go) covers square roots only: a cube
	// root or other non-square algebraic power needs a higher-exponent Kummer theory this
	// file does not implement, so decline rather than reason unsoundly about it.
	for _, e := range append(append([]ast.Expr{iAST}, answerParts...), fixedFrom...) {
		if containsNonSquareRootAlgebraicPower(e) {
			return nil, false
		}
	}

	origs := collectSqrtRadicalAtoms(iAST, variable, params, true)
	var answers []sqrtRadicalAtom
	for _, part := range answerParts {
		for _, a := range collectSqrtRadicalAtoms(part, variable, params, false) {
			dup := false
			for _, have := range answers {
				if sqrtAtomsEqual(have, a) {
					dup = true
					break
				}
			}
			if !dup {
				answers = append(answers, a)
			}
		}
	}
	if len(answers) == 0 {
		return nil, false
	}
	for _, o := range origs {
		if o.rf == nil {
			// A nested radical or otherwise non-rational integrand radicand: the basis
			// below cannot represent it, so no Kummer analysis is possible at all.
			return nil, false
		}
	}
	var needs []sqrtRadicalAtom
	for _, a := range answers {
		if sqrtAtomIsIntegrandRadical(a, origs) {
			continue
		}
		if a.rf == nil {
			return nil, false
		}
		needs = append(needs, a)
	}
	if len(needs) == 0 {
		return nil, false
	}

	// Fixed constant generators: numeric radicals and the imaginary unit are never rewritten
	// (there is nothing to transport them TO -- they denote the same number on every branch),
	// but they still participate in the independence analysis, since e.g. sqrt(a)*sqrt(-a) =
	// sqrt(-1)*a needs -1 available as a generator to be recognised as dependent.
	fixedExprs := append(append([]ast.Expr{iAST}, answerParts...), fixedFrom...)
	fixedGens := radicalTransportFixedConstantGenerators(fixedExprs...)

	basisRFs := make([]*RationalFunc, 0, len(origs)+len(fixedGens)+len(needs))
	basisExprs := make([]ast.Expr, 0, len(origs)+len(fixedGens)+len(needs))
	for _, o := range origs {
		basisRFs = append(basisRFs, o.rf)
		basisExprs = append(basisExprs, ast.NewCall("sqrt", o.radicand))
	}
	for _, g := range fixedGens {
		val, okC := ratValueIfConstant(g)
		if !okC {
			return nil, false
		}
		basisRFs = append(basisRFs, g)
		basisExprs = append(basisExprs, ast.NewCall("sqrt", ast.NewNumberLiteral(val)))
	}

	solver := &squareClassSolver{gens: basisRFs}
	if indep, okI := solver.independent(); !okI || !indep {
		// Kummer-dependent integrand radicals are the residual case Ferratica-8p61:
		// no single transport is correct on every region there, so decline rather than pick
		// one region and silently favor it (that silent favoring is exactly what defect 1
		// did).
		return nil, false
	}

	var rewritten []sqrtTransportRewrite
	for _, need := range needs {
		solver.gens = basisRFs
		e, c, found, okE := solver.express(need.rf)
		if !okE {
			return nil, false
		}
		if !found {
			// Kummer-COMPLETE search found no representation: sqrt(need) is a new,
			// independent generator (not a search failure -- see the file header and
			// radical_square_class.go). It joins the basis for later needs and is left
			// exactly as written; nothing needs to change about it.
			basisRFs = append(basisRFs, need.rf)
			basisExprs = append(basisExprs, ast.NewCall("sqrt", need.radicand))
			continue
		}
		// Both signs of t are tried by the caller, so fix c's sign for display only: a positive
		// leading coefficient makes the first choice the natural one.
		if c.Num != nil && c.Den != nil && c.Num.Sign()*c.Den.Sign() < 0 {
			c = c.Neg()
		}
		var radicals ast.Expr
		var factorRadicands []ast.Expr
		any := false
		for i, bit := range e {
			if !bit {
				continue
			}
			if rad, okRad := basisExprs[i].(*ast.CallExpr); okRad && len(rad.Args) == 1 {
				factorRadicands = append(factorRadicands, rad.Args[0])
			}
			if !any {
				radicals = basisExprs[i]
				any = true
			} else {
				radicals = ast.NewMul(radicals, basisExprs[i])
			}
		}
		var t ast.Expr
		if !any {
			// e is all-zero: need.rf is itself a perfect square in F, c^2 = need.rf, so the
			// "radical" is really just the rational function c -- no sqrt at all.
			cAST, errs := parser.Parse(c.String())
			if len(errs) > 0 || cAST == nil {
				return nil, false
			}
			t = cAST
		} else {
			scaled, okScale := scaleRadicalsByRoot(c, radicals)
			if !okScale {
				return nil, false
			}
			t = scaled
		}
		rewritten = append(rewritten, sqrtTransportRewrite{atom: need, expr: t, coeff: c, factors: factorRadicands})
	}
	if len(rewritten) == 0 {
		return nil, false
	}
	if len(rewritten) > 6 {
		return nil, false
	}
	return rewritten, true
}

// applySqrtTransport substitutes the planned rewrites into e. Bit i of code set means the i-th
// rewrite is used with the opposite sign (-t_i): the two signs of a square root differ by -1 on
// every region, so the caller picks the right code by a sample test. It returns the substituted
// expression after cancelSameRadicandFactors (the form to print) and before it (the form the
// exact-certificate size guard must be measured on, see the comment in
// transportAnswerRadicalsToIntegrandDetailed).
func applySqrtTransport(e ast.Expr, rw []sqrtTransportRewrite, code int, variable string, params []string) (cancelled, preCancel ast.Expr) {
	sub := substituteSqrtTransport(e, rw, code, variable, params)
	return cancelSameRadicandFactors(sub, variable, params), sub
}

// substituteSqrtTransport is applySqrtTransport without the display cancellation.
func substituteSqrtTransport(e ast.Expr, rw []sqrtTransportRewrite, code int, variable string, params []string) ast.Expr {
	signed := make([]ast.Expr, len(rw))
	for i, r := range rw {
		t := r.expr
		if code&(1<<uint(i)) != 0 {
			t = negateTransportExpr(t)
		}
		signed[i] = t
	}
	return substituteSqrtRadicals(e, variable, func(radicand ast.Expr) (ast.Expr, bool) {
		for i, r := range rw {
			if sqrtRadicandMatches(radicand, r.atom, variable, params) {
				return signed[i], true
			}
		}
		return nil, false
	})
}

// negateTransportExpr returns -t, cancelling a leading unary minus instead of printing -(-t).
func negateTransportExpr(t ast.Expr) ast.Expr {
	if u, ok := t.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
		return u.Expr
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t}
}

// radicalTransportFloatTol is the float64 agreement required of every evaluable sample. A sample
// above it is not yet a disagreement: it is re-examined at 256 bits (radicalTransportAgreesAt256Bits).
const radicalTransportFloatTol = 1e-7

// radicalTransportVerifies checks answer against integrand by principal-branch complex AD at
// every sample and binding, requiring most samples to be evaluable and all evaluable ones to agree.
//
// A float64 disagreement above radicalTransportFloatTol is confirmed at 256 bits before it rejects
// the answer (Ferratica-uzrxh). The combined function-algebra answer for RUBI 1.2.1.2
// 1/((d+e*x)*(a^2+2*a*b*x+b^2*x^2)^(5/2)), a 1100-character rational function with fifth powers of
// (a+b*x), agrees with the integrand to 9e-7 in float64 at one binding and to 2e-8 at the other:
// that is cancellation in the evaluation of the answer, not a wrong answer, and the 256-bit
// evaluator of the refuter (preExactBigRel, the bv3j arbiter) settles it the same way the
// final-answer veto settles a float64-flagged sample. Only agreement at 256 bits accepts; a sample
// the arbiter cannot evaluate, or that disagrees there, rejects as before.
func radicalTransportVerifies(answer, integrand, variable string, bindings []map[string]complex128) bool {
	var aAST, iAST ast.Expr
	for _, b := range bindings {
		v, err := verifyByComplexADAt(answer, integrand, variable, b, radicalTransportSamples)
		if err != nil || v.checked*3 < len(radicalTransportSamples)*2 {
			return false
		}
		if v.worst <= radicalTransportFloatTol {
			continue
		}
		if aAST == nil {
			var errs []parser.ParseError
			if aAST, errs = parser.Parse(answer); len(errs) > 0 || aAST == nil {
				return false
			}
			if iAST, errs = parser.Parse(integrand); len(errs) > 0 || iAST == nil {
				return false
			}
		}
		if !radicalTransportAgreesAt256Bits(answer, integrand, aAST, iAST, variable, b) {
			return false
		}
	}
	return true
}

// radicalTransportAgreesAt256Bits re-examines, at 256 bits, every sample of one binding whose float64
// relative disagreement exceeds radicalTransportFloatTol. It reports agreement only when at least one
// such sample was examined and every examined one agrees to preExactRefuterBigTol; a sample the 256-bit
// arbiter cannot evaluate rejects. The cost is bounded by the sample list itself (at most
// len(radicalTransportSamples) 256-bit evaluations per binding; the cubed-linear-factor row
// 1/((d+e*x)^3*(a^2+2*a*b*x+b^2*x^2)^(5/2)) flags ten of them in float64, all agreeing to 1e-65). The
// samples are read with verifyByComplexADAt, the evaluator that flagged them. preExactFloatRel skips an
// integrand below 1e-8 and so saw none of the flagged samples of sqrt((x-2*sqrt(2))^2)*exp(-x^2)
// (Ferratica-g9bqr).
func radicalTransportAgreesAt256Bits(answer, integrand string, aAST, iAST ast.Expr, variable string, binding map[string]complex128) bool {
	confirmed := 0
	for _, x := range radicalTransportSamples {
		v, err := verifyByComplexADAt(answer, integrand, variable, binding, []complex128{x})
		if err != nil || v.checked == 0 || v.worst <= radicalTransportFloatTol {
			continue
		}
		rb, ok := preExactBigRel(aAST, iAST, variable, binding, x)
		if !ok || rb > preExactRefuterBigTol {
			return false
		}
		confirmed++
	}
	return confirmed > 0
}

// radicalTransportCertifiesExactly mirrors the exact core of VerifyByDifferentiation
// (verification.go:1023-1256) -- build both sides in a shared field, differentiate the answer,
// reduce modulo the algebraic tower, and certify the difference zero exactly -- but deliberately
// omits everything around that core:
//
//   - It does NOT call normalizeForVerification. That pass re-applies
//     rewriteSqrtProductForVar/rewriteSqrtQuotientForVar/rewriteSqrtRationalArgument, i.e. the
//     very branch-blind merges this whole file exists to undo; applying it here would make the
//     builder's own radicals dependent again, so "zero" would certify one region only -- the
//     verifier would be silently reintroducing the bug it is being used to rule out
//     (Ferratica-c3q0). The RAW parsed ASTs are built instead.
//   - It skips every theorem-shortcut special case in VerifyByDifferentiation (Chebyshev,
//     hypergeometric, Fresnel, chain-rule, ...): those are heuristic recognizers for OTHER
//     answer shapes, irrelevant to a freshly-substituted radical expression, and each one is
//     itself a possible source of a false "certified" reading here.
//   - It never calls rebuildNormalizedVerificationRF or any numeric rescue: both are known to
//     hang or to fall back to numeric agreement, which is not an exact certificate and would
//     defeat the purpose of having one.
//
// A false result is NOT a veto: a transport that fails this exact test has already been accepted by
// the sample-based radicalTransportVerifies above, and this function's false negatives (the
// builder has known ones, e.g. scaled arcsin towers) do not change that. It only withholds the
// exact label, and with it the status upgrade. A TRUE result is consumed by
// recordTransportedAnswer (Ferratica-ea3f): it becomes the Verification record of the
// RETURNED answer (replacing the stale record of the pre-transport string) and lets an
// Unsupported status be re-derived, so true must only ever mean an exact certificate -- never the
// numeric-only path, and never a builder in which the answer's square roots are Kummer-dependent
// (the builderSquareRootsKummerIndependent check below).
func radicalTransportCertifiesExactly(answer, integrand, variable string) (ok bool) {
	return radicalTransportCertifiesExactlyWith(answer, integrand, variable, false)
}

// radicalTransportCertifiesExactlyWith is radicalTransportCertifiesExactly in GATE MODE
// (allowExpGenerators): (1) the radicands may involve the EXP generators of the tower, the Kummer
// analysis then running over K = Q(params)(x, exp generators), a purely transcendental extension of
// Q(params)(x) (Lang VI Thm 8.1/8.2 hold over any field of characteristic 0, and mu_2 = {+-1} is in
// every one); and (2) radicals proportional by a positive rational square are substituted away
// (eliminatePositivelyProportionalSquareRoots) instead of failing the independence check. Only the
// pre-exact acceptance gate asks for it (preExactExactFieldCertificate); every other caller keeps the
// original, narrower contract.
//
// The builder is BRANCH-SAFE in both modes (SetBranchSafeRadicals, Ferratica-x6img): the
// certificate must hold for every real x on principal branches, so a radical identification valid only
// up to a root of unity is refused (a decline) unless proved exact by Corless-Jeffrey Theorem 5
// (pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf, pp.30-31). Counterexample the
// sign-blind builder certified: arcsin(x) for 1/(sqrt(x-1)*sqrt(-1-x)) (false at x = 0).
//
// Gate mode with no symbolic parameter skips the string-shaped complexity guard except for its
// cubic-root-expansion pattern (CLAUDE.md section 7 work cap; see the comment at the guard).
func radicalTransportCertifiesExactlyWith(answer, integrand, variable string, allowExpGenerators bool) (ok bool) {
	defer func() {
		if recover() != nil {
			ok = false
		}
	}()
	if containsUnsupportedVerificationSyntax(answer) || containsUnsupportedVerificationSyntax(integrand) {
		return false
	}
	aAST, errs := parser.Parse(answer)
	if len(errs) > 0 || aAST == nil {
		return false
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		return false
	}
	// CLAUDE.md section 7 work cap (Ferratica-x6img). The string-shaped hang guard
	// containsUnsupportedVerificationComplexity protected the NORMALIZED verification builds
	// (normalizeForVerification, rebuildNormalizedVerificationRF), which this raw build omits (see the
	// doc comment). In gate mode with no symbolic parameter it is therefore skipped, except for its
	// explicit cubic-root-expansion pattern; preExactExactFieldCertificate's per-side AST node cap
	// (preExactCertMaxNodes) is the work cap there (measured 6 ms for sqrt(x)*sqrt(x+1)). Parametric
	// pairs and every non-gate caller keep the full guard, byte-identically.
	skipStringGuard := allowExpGenerators && len(radicalTransportParams(variable, aAST, iAST)) == 0
	for _, side := range []string{answer, integrand} {
		if skipStringGuard {
			if verificationHasCubicRootExpansion(side) {
				return false
			}
		} else if containsUnsupportedVerificationComplexity(side, variable) {
			return false
		}
	}
	if tooLarge, _ := verificationASTFieldBuildTooLarge(aAST, variable); tooLarge {
		return false
	}
	if tooLarge, _ := verificationASTFieldBuildTooLarge(iAST, variable); tooLarge {
		return false
	}

	paramSet := map[string]bool{}
	for _, p := range extractSymbolicParams(aAST, variable) {
		paramSet[p] = true
	}
	for _, p := range extractSymbolicParams(iAST, variable) {
		paramSet[p] = true
	}
	params := make([]string, 0, len(paramSet))
	for p := range paramSet {
		params = append(params, p)
	}

	builder := NewFieldBuilderWithParams(variable, params)
	builder.NormalizePiToPiHalf = true
	builder.CanonicalizeExpConstants = true
	// BRANCH-SAFE (Ferratica-x6img): without it the builder rewrites the sqrt(1-x^2) born of
	// D(arcsin x) as a product/quotient of the integrand's radicals by sign-blind algebra, which
	// "certified" arcsin(x) for 1/(sqrt(x-1)*sqrt(-1-x)) -- false at x = 0 (the integrand is 1/(i*i) = -1,
	// arcsin'(0) = 1). Variables are real and an answer must hold for every real x, cuts included, so a
	// merge valid only up to a root of unity must be refused unless sqrtMergeIsBranchSafe proves it
	// (Corless-Jeffrey Thm 5, pdf/Corless_Jeffrey_*.pdf pp.30-31). A refusal is a build error, i.e. a decline.
	builder.SetBranchSafeRadicals(true)
	// A zero test only: a primitive dependent on another is adjoined free (see the field flag).
	builder.Field.AdjoinDependentPrimitivesForZeroTest = true

	answerRF, err := builder.Build(aAST)
	if err != nil {
		return false
	}
	answerRF = builder.simplifyDependentRadicals(answerRF)
	builder.Field.SyncDerivationFromExtensions()

	D := builder.Field.DerivOp
	derivRF := D.DerivRationalFunc(answerRF)
	if derivRF == nil {
		return false
	}
	derivRF = derivRF.Simplify()

	integrandRF, err := builder.Build(iAST)
	if err != nil {
		return false
	}
	integrandRF = builder.simplifyDependentRadicals(integrandRF)
	builder.Field.SyncDerivationFromExtensions()

	// Gate mode only: a radical whose radicand is a POSITIVE RATIONAL SQUARE times another's
	// (sqrt(1-u^2/4) born of D arcsin(u/2) next to the integrand's sqrt(4-u^2)) is that radical times
	// the rational r > 0 on principal branches, exactly (arg(r^2*P) = arg(P)); it is substituted
	// away before the independence check instead of being reported as a dependence.
	var eliminated map[string]bool
	if allowExpGenerators {
		derivRF, integrandRF, eliminated = eliminatePositivelyProportionalSquareRoots(builder.Field, derivRF, integrandRF)
	}
	if fieldHasAlgebraicExtension(builder.Field) {
		if r, err := ReduceRationalFuncModuloField(derivRF, builder.Field); err == nil && r != nil {
			derivRF = r
		}
		if r, err := ReduceRationalFuncModuloField(integrandRF, builder.Field); err == nil && r != nil {
			integrandRF = r
		}
	}
	// "Zero in the builder" certifies every region only if the builder's tower is a FIELD, i.e. its
	// square roots are Kummer-independent. Differentiating the answer can adjoin new ones (the
	// sqrt(1-u^2) of D(arcsin u)) that are dependent on the integrand's, so re-check the tower
	// actually built rather than the radicals we put into it.
	if !builderSquareRootsKummerIndependentWith(builder.Field, variable, params, allowExpGenerators, eliminated) {
		return false
	}
	diff := derivRF.Sub(integrandRF)
	return CertifyZeroInField(diff, builder.Field).Status == ZeroInFieldZero
}

// builderSquareRootsKummerIndependentWith: allowExpGenerators additionally admits the variables of the
// tower's exp generators in the radicands (see radicalTransportCertifiesExactlyWith); generators named in
// eliminated were substituted away and are not examined.
func builderSquareRootsKummerIndependentWith(field *DifferentialField, variable string, params []string, allowExpGenerators bool, eliminated map[string]bool) bool {
	if field == nil {
		return false
	}
	if field.HasAlgebraicConstants() {
		return false
	}
	allowed := map[string]bool{variable: true}
	for _, p := range params {
		allowed[p] = true
	}
	if allowExpGenerators {
		for _, ext := range field.Extensions {
			// Gate mode admits every transcendental MONOMIAL of the tower in a radicand: exp generators
			// (Ferratica-x6img) and, since Ferratica-zajtn, log and tan generators. Each is
			// transcendental over the field below it (the builder adjoins one only as a monomial, Bronstein
			// Thm 5.1.1 and Thm 9.3.2), so K is still a purely transcendental extension of Q(params)(x) and
			// Lang VI Thm 8.1/8.2 apply to it unchanged: sqrt(sin(x)) is one generator over Q(x, tan(x/2)).
			if ext != nil && (ext.Type == ExtensionExp || ext.Type == ExtensionLog || ext.Type == ExtensionTan) && ext.Var != "" {
				allowed[ext.Var] = true
			}
		}
	}
	// A radicand that involves an earlier radical (sqrt(1+sqrt(x+exp(x)))): the tower is certified a
	// field one step at a time by a norm criterion (nested_radical_field_certificate.go, Lang VI §9
	// Thm 9.1; Ferratica-6nbz4). A tower without one keeps the test below unchanged.
	if fieldHasNestedRadicand(field, eliminated) {
		return nestedRadicalTowerIsField(field, allowed, eliminated)
	}
	var radicands []*RationalFunc
	higherDegree := 0
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		if eliminated[ext.Var] {
			continue // substituted away by eliminatePositivelyProportionalSquareRoots
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.radicand == nil || rad.radicand.IsZero() {
			return false
		}
		for _, poly := range []*PolyMV{rad.radicand.Num, rad.radicand.Den} {
			for _, v := range collectPolyVariables(poly) {
				if !allowed[v] {
					return false
				}
			}
		}
		if rad.degree != 2 {
			if higherDegree != 0 || !radicalValuationsProveIrreducible(rad) {
				return false
			}
			higherDegree = rad.degree
			continue
		}
		radicands = append(radicands, rad.radicand)
	}
	// An odd degree is coprime to the degree of the multiquadratic
	// extension. In even degree a separate intersection test would
	// be needed, so require a single radical in that case.
	if higherDegree > 0 && higherDegree%2 == 0 && len(radicands) > 0 {
		return false
	}
	indep, ok := (&squareClassSolver{gens: radicands}).independent()
	return ok && indep
}

func radicalTransportParams(variable string, exprs ...ast.Expr) []string {
	syms := map[string]bool{}
	for _, e := range exprs {
		collectSymbolNames(e, syms)
	}
	var params []string
	for s := range syms {
		if strings.EqualFold(s, variable) || isEvaluatorConstantName(s) {
			continue
		}
		params = append(params, s)
	}
	sort.Strings(params)
	return params
}

// isEvaluatorConstantName reports a symbol that cdEval and the 256-bit evaluator read as a number, in any letter case.
// It must not be bound to a sample value: EulerGamma*log(x) in an answer for Ei(b*x)/x is right for Euler's constant
// only (Ferratica-2j83o).
func isEvaluatorConstantName(name string) bool {
	switch strings.ToLower(name) {
	case "pi", "e", "i", "eulergamma", "catalan":
		return true
	}
	return false
}

// radicalTransportBindings returns two bindings covering EVERY parameter: distinct positive
// values, then distinct negative values (see radicalTransportPositiveParamValues).
func radicalTransportBindings(params []string) []map[string]complex128 {
	if len(params) == 0 {
		return []map[string]complex128{nil}
	}
	pos := make(map[string]complex128, len(params))
	neg := make(map[string]complex128, len(params))
	for i, p := range params {
		pos[p] = complex(radicalTransportPositiveValueAt(i), 0)
		neg[p] = complex(radicalTransportNegativeValueAt(i), 0)
	}
	return []map[string]complex128{pos, neg}
}

// containsNonSquareRootAlgebraicPower reports whether e contains a `^` with a non-integer
// rational exponent whose reduced denominator is not 2 (a cube root, fifth root, ...), or a call
// to cbrt/root/surd/nthroot: any algebraic extension of degree other than 2, which the Kummer
// analysis in radical_square_class.go (exponent-2 only) does not cover.
func containsNonSquareRootAlgebraicPower(e ast.Expr) bool {
	if e == nil {
		return false
	}
	switch t := e.(type) {
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if _, q, ok := extractRationalLiteralExponent(t.Right); ok && q != 1 && q != 2 {
				return true
			}
		}
		return containsNonSquareRootAlgebraicPower(t.Left) || containsNonSquareRootAlgebraicPower(t.Right)
	case *ast.UnaryExpr:
		return containsNonSquareRootAlgebraicPower(t.Expr)
	case *ast.CallExpr:
		if t.Callee != nil {
			switch strings.ToLower(t.Callee.Name) {
			case "cbrt", "root", "surd", "nthroot":
				return true
			}
		}
		for _, a := range t.Args {
			if containsNonSquareRootAlgebraicPower(a) {
				return true
			}
		}
	}
	return false
}

// radicalTransportFixedConstantGenerators collects the radicands of every NUMERIC square root
// (sqrt(n) or n^(k/2), n rational and not itself a perfect rational square) appearing in exprs,
// plus -1 if any of them contains the imaginary unit (the parser represents "i" as an
// ast.ComplexLiteral -- see parser.parsePrefix/parseImagLiteral -- never as a Symbol). These are
// never rewritten (a numeric radical denotes the same number on every branch, so there is nothing
// to transport it TO), but they still belong in the independence basis: sqrt(a) and sqrt(-a) are
// Kummer-dependent only because -1 = sqrt(-1)^2 is available to combine with them.
func radicalTransportFixedConstantGenerators(exprs ...ast.Expr) []*RationalFunc {
	var gens []*RationalFunc
	haveValue := func(v *big.Rat) bool {
		for _, g := range gens {
			if val, ok := ratValueIfConstant(g); ok && val.Cmp(v) == 0 {
				return true
			}
		}
		return false
	}
	addNumeric := func(radicand ast.Expr) {
		v, numeric := evalNumericRationalConstant(radicand)
		if !numeric || v == nil {
			return
		}
		if v.Sign() > 0 {
			if n := intSqrtIfPerfectSquare(v.Num()); n != nil {
				if d := intSqrtIfPerfectSquare(v.Denom()); d != nil {
					return // a perfect rational square: sqrt(n) is rational, no new generator
				}
			}
		}
		if haveValue(v) {
			return
		}
		gens = append(gens, NewRationalConst(v))
	}
	hasImaginary := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.ComplexLiteral:
			hasImaginary = true
		case *ast.CallExpr:
			if radicand, ok := sqrtCallRadicand(t); ok {
				addNumeric(radicand)
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if radicand, _, ok := halfPowerRadicandOf(t); ok {
				addNumeric(radicand)
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	for _, e := range exprs {
		walk(e)
	}
	if hasImaginary {
		negOne := big.NewRat(-1, 1)
		if !haveValue(negOne) {
			gens = append(gens, NewRationalConst(negOne))
		}
	}
	return gens
}

// collectSqrtRadicalAtoms returns the distinct square-root radicands (sqrt(R), R^(k/2) with k
// odd), deduplicated by equality in K(x). A radicand must involve variable or a parameter: a
// numeric sqrt(2) denotes one number on every branch. With includeConstants, radicands free of
// variable (sqrt(a)) are kept too -- they are factors a transport may need, as in
// sqrt(a)*sqrt(a*x) = sqrt(a^2*x) off the clearcut region.
func collectSqrtRadicalAtoms(e ast.Expr, variable string, params []string, includeConstants bool) []sqrtRadicalAtom {
	var atoms []sqrtRadicalAtom
	add := func(radicand ast.Expr) {
		if _, numeric := evalNumericRationalConstant(radicand); numeric {
			return
		}
		if !includeConstants && !containsVariable(radicand, variable) && !exprMentionsAny(radicand, params) {
			return
		}
		atom := sqrtRadicalAtom{radicand: radicand, rf: sqrtRadicandRational(radicand, variable, params)}
		for _, have := range atoms {
			if sqrtAtomsEqual(have, atom) {
				return
			}
		}
		atoms = append(atoms, atom)
	}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.CallExpr:
			if radicand, ok := sqrtCallRadicand(t); ok {
				add(radicand)
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if radicand, _, ok := halfPowerRadicandOf(t); ok {
				add(radicand)
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return atoms
}

func sqrtCallRadicand(c *ast.CallExpr) (ast.Expr, bool) {
	if c == nil || c.Callee == nil || !strings.EqualFold(c.Callee.Name, "sqrt") || len(c.Args) != 1 {
		return nil, false
	}
	return c.Args[0], true
}

// halfPowerRadicandOf recognises R^(k/2) with k odd and returns R and k.
func halfPowerRadicandOf(b *ast.BinaryExpr) (ast.Expr, int64, bool) {
	if b == nil || b.Op != ast.BinaryPow {
		return nil, 0, false
	}
	q, ok := evalNumericRationalConstant(b.Right)
	if !ok || q == nil || q.Denom().Cmp(big.NewInt(2)) != 0 || !q.Num().IsInt64() {
		return nil, 0, false
	}
	return b.Left, q.Num().Int64(), true
}

// sqrtRadicandRational returns the element of F = Q(params)(x) that radicand equals as a value, or nil. The builder
// reads (x^3)^(1/3) as x, which is right for some x only, so a radicand with such a root has no element
// (holdsChosenRoot): cancelling (x^3)^(1/3)/x to 1 made x+((x^3)^(1/3)-x)/1000 the derivative of x^2/2.
func sqrtRadicandRational(radicand ast.Expr, variable string, params []string) *RationalFunc {
	if holdsChosenRoot(radicand) {
		return nil
	}
	fb := NewFieldBuilderWithParams(variable, params)
	rf, err := fb.BuildNormalized(radicand)
	if err != nil || rf == nil || rf.IsZero() || fb.Field == nil || len(fb.Field.Extensions) > 0 {
		return nil
	}
	rf = rf.Simplify()
	// The Kummer analysis works over F = Q(params)(x). The builder represents pi, e and other
	// transcendental constants by internal symbols (pi arrives as "c1"), so a radicand such as
	// pi/2 would otherwise pass as "rational" over the WRONG field, and any coefficient built
	// from it would print that internal name into an answer. Accept only radicands whose
	// polynomials use the variable and the declared parameters; the rest decline.
	allowed := map[string]bool{variable: true}
	for _, p := range params {
		allowed[p] = true
	}
	for _, poly := range []*PolyMV{rf.Num, rf.Den} {
		for _, v := range collectPolyVariables(poly) {
			if !allowed[v] {
				return nil
			}
		}
	}
	return rf
}

func sqrtAtomsEqual(a, b sqrtRadicalAtom) bool {
	if a.rf != nil && b.rf != nil {
		d := a.rf.Sub(b.rf)
		return d != nil && d.Simplify().IsZero()
	}
	return formatExpr(a.radicand) == formatExpr(b.radicand)
}

func sqrtAtomIsIntegrandRadical(a sqrtRadicalAtom, origs []sqrtRadicalAtom) bool {
	for _, o := range origs {
		if sqrtAtomsEqual(a, o) {
			return true
		}
	}
	return false
}

func sqrtRadicandMatches(radicand ast.Expr, atom sqrtRadicalAtom, variable string, params []string) bool {
	if _, numeric := evalNumericRationalConstant(radicand); numeric {
		return false
	}
	if atom.rf == nil {
		// sqrtAtomsEqual compares printed forms when either side has no rational value, so the
		// field build for the candidate radicand would decide nothing.
		return formatExpr(radicand) == formatExpr(atom.radicand)
	}
	return sqrtAtomsEqual(sqrtRadicalAtom{radicand: radicand, rf: sqrtRadicandRational(radicand, variable, params)}, atom)
}

// substituteSqrtRadicals replaces sqrt(R) by t and R^(k/2) by t^k wherever replace(R) supplies t.
func substituteSqrtRadicals(e ast.Expr, variable string, replace func(ast.Expr) (ast.Expr, bool)) ast.Expr {
	switch t := e.(type) {
	case *ast.CallExpr:
		if radicand, ok := sqrtCallRadicand(t); ok {
			if r, ok := replace(radicand); ok {
				return r
			}
		}
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = substituteSqrtRadicals(a, variable, replace)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		if radicand, k, ok := halfPowerRadicandOf(t); ok {
			if r, ok := replace(radicand); ok {
				if k == 1 {
					// R^(1/2) is just sqrt(R): printing t^1 instead of t is a display
					// artifact, not a different value (Ferratica-34h2).
					return r
				}
				return ast.NewPower(r, ast.NewInteger(big.NewInt(k)))
			}
		}
		return &ast.BinaryExpr{Op: t.Op, Left: substituteSqrtRadicals(t.Left, variable, replace), Right: substituteSqrtRadicals(t.Right, variable, replace)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: substituteSqrtRadicals(t.Expr, variable, replace)}
	default:
		return e
	}
}

// cancelSameRadicandFactors combines powers of the SAME square-root radicand (and repeated
// integer powers of the same non-radical factor) within every maximal multiplicative subtree of
// e. This is purely a display cleanup of the substituted answer, and it is exact: Corless-Jeffrey
// Thm 5 (file header) only introduces the branch-dependent factor exp(2*pi*i*w*K(...)) when
// merging DIFFERENT radicands z1, z2 into (z1*z2)^w; for the SAME radicand R, R^a*R^b = R^(a+b)
// is just exp(a*ln R)*exp(b*ln R) = exp((a+b)*ln R), true on every branch with no unwinding
// number involved at all. So summing halves of an identical R -- or integer exponents of an
// identical non-radical factor -- never needs a K-vanishing proof. This is what closes
// ((-2)*sqrt(1+u))/((sqrt(u+u^2)*sqrt(1+u))/(u+1))^1 down to -2*(u+1)/sqrt(u+u^2)
// (Ferratica-34h2): the kept generator sqrt(1+u), introduced only because it was
// independent of the integrand's own radicals, cancels algebraically against its own reciprocal
// once the substitution is done, and this pass is what makes that visible in print.
//
// A non-radical factor (a Symbol, an Add/Sub subexpression, a non-sqrt call, or a fractional
// power that is not a half-integer) is keyed the SAME way a radicand is: by equality in
// F = Q(params)(x) via sqrtRadicandRational + sqrtAtomsEqual, falling back to formatExpr string
// equality only when sqrtRadicandRational returns nil (the factor is not a rational function of
// x, e.g. a log or exp call). This is what lets sqrt(a+b*x)^2 -- a radicand with an EVEN half
// count, hence really just the plain value a+b*x -- cancel against a denominator printed
// "a + x*b": both build to the same RationalFunc even though their ASTs differ syntactically. A
// non-radical BinaryPow with an integer exponent is likewise unwound into (base, exponent) rather
// than kept as one opaque atom, so e.g. (-(a^2))/a combines to -a.
//
// Recursion is bottom-up: children are cancelled first (so a nested maximal subtree inside a
// function argument or an Add/Sub term is simplified even when its immediate parent has nothing
// to combine), and only a node whose OWN flatten finds some radicand or factor key with more than
// one contribution is rebuilt into the canonical coefficient*(numerator)/(denominator) form --
// otherwise the node keeps its existing shape (with already-cancelled children), matching CLAUDE.md
// section 4's ban on changing output beyond what the mathematics actually licenses.
func cancelSameRadicandFactors(e ast.Expr, variable string, params []string) ast.Expr {
	if e == nil {
		return e
	}
	childCancelled := cancelRadicandFactorChildren(e, variable, params)
	if !isMultiplicativeShape(childCancelled) {
		return childCancelled
	}
	if out, changed := rebuildCancelledMultiplicativeSubtree(childCancelled, variable, params); changed {
		return out
	}
	return childCancelled
}

// cancelRadicandFactorChildren applies cancelSameRadicandFactors to every child of e, preserving
// e's own node shape (Op / Callee).
func cancelRadicandFactorChildren(e ast.Expr, variable string, params []string) ast.Expr {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		left := cancelSameRadicandFactors(t.Left, variable, params)
		right := cancelSameRadicandFactors(t.Right, variable, params)
		// A rebuilt product may come back as -(...): fold the sign into the sum so the answer
		// prints "a - b" rather than "a + -((b))" (exact: a + (-b) = a - b).
		if u, ok := right.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
			switch t.Op {
			case ast.BinaryAdd:
				return &ast.BinaryExpr{Op: ast.BinarySub, Left: left, Right: u.Expr}
			case ast.BinarySub:
				return &ast.BinaryExpr{Op: ast.BinaryAdd, Left: left, Right: u.Expr}
			}
		}
		return &ast.BinaryExpr{Op: t.Op, Left: left, Right: right}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: cancelSameRadicandFactors(t.Expr, variable, params)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = cancelSameRadicandFactors(a, variable, params)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	default:
		return e
	}
}

// isMultiplicativeShape reports whether e is a BinaryMul, BinaryDiv, a BinaryPow with an integer
// exponent, or a UnaryMinus wrapping one of these -- the node types cancelSameRadicandFactors
// flattens as one combined product/quotient (task spec, Ferratica-34h2).
func isMultiplicativeShape(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryMul || t.Op == ast.BinaryDiv {
			return true
		}
		if t.Op == ast.BinaryPow {
			if _, q, ok := extractRationalLiteralExponent(t.Right); ok && q == 1 {
				return true
			}
		}
		return false
	case *ast.UnaryExpr:
		if t.Op == ast.UnaryMinus {
			return isMultiplicativeShape(t.Expr)
		}
	}
	return false
}

// cancelFactorEntry is one distinct base value found while flattening a maximal multiplicative
// subtree, in HALVES of its exponent: sqrt(R) contributes 1, R^(k/2) contributes k, and a plain
// (non-radical) factor R contributes 2 per unit exponent, so that a sqrt-origin and a plain-origin
// contribution of the SAME base R land in the SAME entry and can cancel against each other (the
// sqrt(a+b*x)^2 / (a+x*b) case in the file header comment).
type cancelFactorEntry struct {
	expr   ast.Expr      // representative AST (first occurrence)
	rf     *RationalFunc // base value in K(x), K = Q(params); nil if not rational
	halves int           // net exponent in halves; may be negative
	hits   int           // number of distinct contributions merged into this entry
}

// cancelMulCollector accumulates a rational coefficient and the cancelFactorEntry list while
// flattening one maximal multiplicative subtree.
type cancelMulCollector struct {
	coeff   *big.Rat
	entries []*cancelFactorEntry
	ok      bool
}

func newCancelMulCollector() *cancelMulCollector {
	return &cancelMulCollector{coeff: big.NewRat(1, 1), ok: true}
}

// addFactor merges a halves-unit contribution of base expr into the matching entry (by
// sqrtRadicandRational + sqrtAtomsEqual, i.e. equality in F = Q(params)(x), falling back to
// formatExpr string equality when the base is not a rational function), or appends a new one.
func (col *cancelMulCollector) addFactor(expr ast.Expr, halves int, variable string, params []string) {
	if !col.ok || halves == 0 {
		return
	}
	rf := sqrtRadicandRational(expr, variable, params)
	atom := sqrtRadicalAtom{radicand: expr, rf: rf}
	for _, entry := range col.entries {
		if sqrtAtomsEqual(sqrtRadicalAtom{radicand: entry.expr, rf: entry.rf}, atom) {
			entry.halves += halves
			entry.hits++
			return
		}
	}
	col.entries = append(col.entries, &cancelFactorEntry{expr: expr, rf: rf, halves: halves, hits: 1})
}

// addPlainFactor records a non-radical atomic factor: it is recursively simplified first (so a
// maximal multiplicative subtree nested inside it, e.g. in a call argument, is cancelled too), then
// contributes 2*exponent halves (an ordinary integer exponent, in the same units as a radicand).
func (col *cancelMulCollector) addPlainFactor(e ast.Expr, exponent int, variable string, params []string) {
	if !col.ok || exponent == 0 {
		return
	}
	simplified := cancelSameRadicandFactors(e, variable, params)
	col.addFactor(simplified, 2*exponent, variable, params)
}

// cancelRatPowInt raises v to the integer power n (n may be negative or zero). ok is false only
// for 0^negative, which is undefined; the caller aborts the whole cancellation in that case rather
// than guess.
func cancelRatPowInt(v *big.Rat, n int) (*big.Rat, bool) {
	if n == 0 {
		return big.NewRat(1, 1), true
	}
	if v == nil {
		v = big.NewRat(0, 1)
	}
	if v.Sign() == 0 {
		if n > 0 {
			return big.NewRat(0, 1), true
		}
		return nil, false
	}
	neg := n < 0
	if neg {
		n = -n
	}
	result := big.NewRat(1, 1)
	base := new(big.Rat).Set(v)
	for n > 0 {
		if n&1 == 1 {
			result = new(big.Rat).Mul(result, base)
		}
		base = new(big.Rat).Mul(base, base)
		n >>= 1
	}
	if neg {
		result = new(big.Rat).Inv(result)
	}
	return result, true
}

// flattenCancelMul descends through e, contributing to col at the given halves-unit scale: scale
// itself for a sqrt(R) leaf, k*scale for an R^(k/2) leaf, and 2*exponent*scale for a plain factor
// raised to an integer exponent (via addPlainFactor, called with exponent=scale). BinaryMul passes
// scale through unchanged to both operands; BinaryDiv negates it for the right operand; a BinaryPow
// with an integer exponent p multiplies it by p before descending into the base; UnaryMinus flips
// the running coefficient's sign when scale is odd (scale even means the sign washes out, as in
// (-x)^2). Any other node is a leaf: NumberLiteral folds into the coefficient (raised to the
// scale-th power), everything else is a plain factor.
func flattenCancelMul(col *cancelMulCollector, e ast.Expr, scale int, variable string, params []string) {
	if !col.ok || e == nil || scale == 0 {
		return
	}
	switch t := e.(type) {
	case *ast.NumberLiteral:
		p, ok := cancelRatPowInt(t.Value, scale)
		if !ok {
			col.ok = false
			return
		}
		col.coeff.Mul(col.coeff, p)
	case *ast.UnaryExpr:
		if t.Op == ast.UnaryMinus {
			flattenCancelMul(col, t.Expr, scale, variable, params)
			if col.ok && scale%2 != 0 {
				col.coeff.Neg(col.coeff)
			}
			return
		}
		flattenCancelMul(col, t.Expr, scale, variable, params)
	case *ast.BinaryExpr:
		switch t.Op {
		case ast.BinaryMul:
			flattenCancelMul(col, t.Left, scale, variable, params)
			flattenCancelMul(col, t.Right, scale, variable, params)
		case ast.BinaryDiv:
			flattenCancelMul(col, t.Left, scale, variable, params)
			flattenCancelMul(col, t.Right, -scale, variable, params)
		case ast.BinaryPow:
			if p, q, ok := extractRationalLiteralExponent(t.Right); ok && q == 1 {
				flattenCancelMul(col, t.Left, scale*p, variable, params)
				return
			}
			if radicand, k, ok := halfPowerRadicandOf(t); ok {
				col.addFactor(radicand, int(k)*scale, variable, params)
				return
			}
			col.addPlainFactor(t, scale, variable, params)
		default: // BinaryAdd, BinarySub: atomic w.r.t. this flatten
			col.addPlainFactor(t, scale, variable, params)
		}
	case *ast.CallExpr:
		if radicand, ok := sqrtCallRadicand(t); ok {
			col.addFactor(radicand, scale, variable, params)
			return
		}
		col.addPlainFactor(t, scale, variable, params)
	default:
		col.addPlainFactor(e, scale, variable, params)
	}
}

// combineCancelFactors multiplies factors left to right into one product expression, or returns
// nil for an empty list.
func combineCancelFactors(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return nil
	}
	result := factors[0]
	for _, f := range factors[1:] {
		result = ast.NewMul(result, f)
	}
	return result
}

// rebuildCancelledMultiplicativeSubtree flattens e (a node for which isMultiplicativeShape(e) is
// true) and, only if some entry collected more than one contribution, rebuilds it as
// coefficient*(numerator product)/(denominator product): an entry with net halves h contributes
// R^(h div 2) (omitted when 0, plain R when 1) times sqrt(R) (when h is odd) to the numerator if
// h > 0 or, using |h|, to the denominator if h < 0; h == 0 drops the entry entirely. Coefficient 1
// is omitted, -1 is a leading unary minus rather than a "1*" factor. changed is false, with e
// itself discarded, whenever nothing actually combined -- the caller then keeps e's own
// (already-cancelled-below) shape instead.
func rebuildCancelledMultiplicativeSubtree(e ast.Expr, variable string, params []string) (result ast.Expr, changed bool) {
	col := newCancelMulCollector()
	flattenCancelMul(col, e, 1, variable, params)
	if !col.ok {
		return e, false
	}
	combines := false
	for _, entry := range col.entries {
		if entry.hits > 1 {
			combines = true
			break
		}
	}
	if !combines {
		return e, false
	}

	var numFactors, denFactors []ast.Expr
	for _, entry := range col.entries {
		h := entry.halves
		if h == 0 {
			continue
		}
		absH := h
		if absH < 0 {
			absH = -absH
		}
		q, r := absH/2, absH%2
		var parts []ast.Expr
		if q > 0 {
			if q == 1 {
				parts = append(parts, entry.expr)
			} else {
				parts = append(parts, ast.NewPower(entry.expr, ast.NewInteger(big.NewInt(int64(q)))))
			}
		}
		if r == 1 {
			parts = append(parts, ast.NewCall("sqrt", entry.expr))
		}
		f := combineCancelFactors(parts)
		if h > 0 {
			numFactors = append(numFactors, f)
		} else {
			denFactors = append(denFactors, f)
		}
	}

	if col.coeff.Sign() == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	// The coefficient's numerator carries its sign (big.Rat always keeps Denom() > 0). A
	// magnitude-1 negative numerator is the "-1 as unary minus" case from the doc comment: there
	// is no other numerator factor to fold the sign into, so it is applied to the whole result
	// below. Any other numerator (including e.g. -2) is emitted as a single signed integer
	// literal -- formatExpr already parenthesizes a negative literal in a product ("(-2)*..."),
	// which is the existing house style, so this never needs an extra unary-minus wrapper.
	one, negOne := big.NewInt(1), big.NewInt(-1)
	coeffNum, coeffDen := col.coeff.Num(), col.coeff.Denom()
	applyUnaryMinus := false
	switch {
	case coeffNum.Cmp(one) == 0:
		// coefficient magnitude-numerator is 1: omit unless a denominator remains (1/den).
	case coeffNum.Cmp(negOne) == 0:
		applyUnaryMinus = true
	default:
		numFactors = append([]ast.Expr{ast.NewInteger(new(big.Int).Set(coeffNum))}, numFactors...)
	}
	if coeffDen.Cmp(one) != 0 {
		denFactors = append([]ast.Expr{ast.NewInteger(new(big.Int).Set(coeffDen))}, denFactors...)
	}

	numProd := combineCancelFactors(numFactors)
	denProd := combineCancelFactors(denFactors)
	switch {
	case numProd == nil && denProd == nil:
		result = ast.NewNumberLiteral(big.NewRat(1, 1))
	case denProd == nil:
		result = numProd
	case numProd == nil:
		result = ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), denProd)
	default:
		result = ast.NewDiv(numProd, denProd)
	}
	if applyUnaryMinus {
		result = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: result}
	}
	return result, true
}

// scaleRadicalsByRoot builds (num*radicals)/den for root = num/den, omitting unit factors.
func scaleRadicalsByRoot(root *RationalFunc, radicals ast.Expr) (ast.Expr, bool) {
	t := radicals
	if root.Num != nil && !root.Num.IsOne() {
		numAST, errs := parser.Parse(root.Num.String())
		if len(errs) > 0 || numAST == nil {
			return nil, false
		}
		if q, ok := evalNumericRationalConstant(numAST); ok && q.Cmp(big.NewRat(-1, 1)) == 0 {
			t = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: t}
		} else {
			t = ast.NewMul(numAST, t)
		}
	}
	if root.Den != nil && !root.Den.IsOne() {
		denAST, errs := parser.Parse(root.Den.String())
		if len(errs) > 0 || denAST == nil {
			return nil, false
		}
		t = ast.NewDiv(t, denAST)
	}
	return t, true
}

func exprMentionsAny(e ast.Expr, names []string) bool {
	syms := map[string]bool{}
	collectSymbolNames(e, syms)
	for _, n := range names {
		if syms[n] {
			return true
		}
	}
	return false
}

// eliminatePositivelyProportionalSquareRoots finds pairs of square-root generators y_i^2 = P_i,
// y_j^2 = P_j (i < j) of field with P_j = r^2 * P_i for a POSITIVE RATIONAL r, substitutes
// y_j -> r*y_i in each of rfs, and returns the substituted functions and the set of eliminated
// generator variables. The identity sqrt(r^2*P) = r*sqrt(P) holds for the principal square root for
// every P (r > 0 does not change the argument), so the substitution is exact and branch-free. A
// proportionality with a negative or non-square constant is left alone (sqrt(-P) = +-i*sqrt(P) depends
// on the sign of Im P), and the independence check then reports the dependence.
func eliminatePositivelyProportionalSquareRoots(field *DifferentialField, rfs ...*RationalFunc) (outA, outB *RationalFunc, eliminated map[string]bool) {
	outA, outB = rfs[0], rfs[1]
	if field == nil {
		return outA, outB, nil
	}
	type gen struct {
		v string
		p *RationalFunc
	}
	var gens []gen
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree != 2 || rad.radicand == nil || rad.radicand.IsZero() {
			continue
		}
		gens = append(gens, gen{ext.Var, rad.radicand})
	}
	eliminated = map[string]bool{}
	for j := 1; j < len(gens); j++ {
		for i := 0; i < j; i++ {
			if eliminated[gens[i].v] {
				continue
			}
			ratio := gens[j].p.Div(gens[i].p).Simplify()
			c, ok := rationalFuncAsRat(ratio)
			if !ok || c == nil || c.Sign() <= 0 {
				continue
			}
			rn, rd := new(big.Int).Sqrt(c.Num()), new(big.Int).Sqrt(c.Denom())
			if new(big.Int).Mul(rn, rn).Cmp(c.Num()) != 0 || new(big.Int).Mul(rd, rd).Cmp(c.Denom()) != 0 {
				continue
			}
			r := new(big.Rat).SetFrac(rn, rd)
			repl := NewRationalConst(r).Mul(NewRationalFunc(NewPolyVar(gens[i].v), polyOne))
			outA = substituteVarInRationalFunc(outA, gens[j].v, repl)
			outB = substituteVarInRationalFunc(outB, gens[j].v, repl)
			eliminated[gens[j].v] = true
			break
		}
	}
	return outA, outB, eliminated
}
