package polynomial

import (
	goast "go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"os"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"ferratica/ast"
	bl "ferratica/parser"
)

// Tests of the typed verification verdict (Ferratica-m3xp8, verification_verdict.go).

// verdictFlags is the compatibility pair every record must agree with its verdict on.
type verdictFlags struct {
	valid, skipped bool
}

// The constructors are the only way a producer sets Valid and Skipped, so a record cannot disagree
// with its verdict. This pins the table, and the five predicates every caller goes through.
func TestVerificationVerdictConstructors(t *testing.T) {
	cases := []struct {
		name  string
		rec   *VerificationResult
		kind  VerificationVerdict
		flags verdictFlags
		// the helpers: certifies, acceptsUnskipped, acceptsUncertified, refuted, unreviewed
		certifies, unskipped, uncertified, refuted, unreviewed bool
	}{
		{"verified", newVerified("ok"), VerdictVerified, verdictFlags{true, false}, true, true, true, false, false},
		{"refuted", newRefuted(nil, "no"), VerdictRefuted, verdictFlags{false, false}, false, false, false, true, false},
		{"inconclusive", newInconclusive(nil, "?"), VerdictInconclusive, verdictFlags{false, false}, false, false, false, false, false},
		{"skipped", newSkipped("skipped: why"), VerdictSkipped, verdictFlags{true, true}, false, false, true, false, false},
		{"route recomputation", newRouteRecomputation("recomputed"), VerdictRouteRecomputation, verdictFlags{true, false}, false, true, true, false, true},
		{"pending review", pendingReviewRecord("pending"), VerdictPendingReview, verdictFlags{true, false}, false, true, true, false, true},
		// Ferratica-ngb1i: a pass at the two fixed parameter tuples ships (Valid, AcceptsUnskipped)
		// but is a sample, never a certificate (Certifies false, Unreviewed true: pending review).
		{"instantiated", newInstantiated("sampled"), VerdictInstantiated, verdictFlags{true, false}, false, true, true, false, true},
		// Ferratica-x3lna: a finite-difference sample that agreed ships (Valid, AcceptsUnskipped)
		// but is evidence, never a certificate (Certifies false, Unreviewed true: pending review). The two
		// samples are separate verdicts with identical flags and helpers; Sampled() is true for both and
		// for nothing else (checked below).
		{"numerically consistent", newNumericallyConsistent("sampled"), VerdictNumericallyConsistent, verdictFlags{true, false}, false, true, true, false, true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.rec.Kind(); got != tc.kind {
				t.Fatalf("Kind = %v, want %v", got, tc.kind)
			}
			if got := (verdictFlags{tc.rec.Valid, tc.rec.Skipped}); got != tc.flags {
				t.Fatalf("(Valid, Skipped) = %v, want %v: the legacy flags must follow the verdict", got, tc.flags)
			}
			if got := tc.rec.IsSkipped(); got != (tc.kind == VerdictSkipped) {
				t.Errorf("IsSkipped = %v for %v", got, tc.kind)
			}
			if tc.rec.Certifies() != tc.certifies || tc.rec.AcceptsUnskipped() != tc.unskipped ||
				tc.rec.AcceptsUncertified() != tc.uncertified || tc.rec.Refuted() != tc.refuted ||
				tc.rec.Unreviewed() != tc.unreviewed {
				t.Errorf("helpers (certifies, unskipped, uncertified, refuted, unreviewed) = (%v, %v, %v, %v, %v), want (%v, %v, %v, %v, %v)",
					tc.rec.Certifies(), tc.rec.AcceptsUnskipped(), tc.rec.AcceptsUncertified(), tc.rec.Refuted(), tc.rec.Unreviewed(),
					tc.certifies, tc.unskipped, tc.uncertified, tc.refuted, tc.unreviewed)
			}
			// Valid is the old acceptance flag: it is exactly "AcceptsUncertified".
			if tc.rec.Valid != tc.rec.AcceptsUncertified() {
				t.Errorf("Valid = %v but AcceptsUncertified = %v: the compatibility flag drifted", tc.rec.Valid, tc.rec.AcceptsUncertified())
			}
			// Sampled is exactly the two sampled verdicts, and each names its own provenance only.
			wantSampled := tc.kind == VerdictInstantiated || tc.kind == VerdictNumericallyConsistent
			if tc.rec.Sampled() != wantSampled {
				t.Errorf("Sampled = %v for %v, want %v", tc.rec.Sampled(), tc.kind, wantSampled)
			}
			if tc.rec.Instantiated() != (tc.kind == VerdictInstantiated) ||
				tc.rec.NumericallyConsistent() != (tc.kind == VerdictNumericallyConsistent) {
				t.Errorf("provenance predicates (Instantiated, NumericallyConsistent) = (%v, %v) for %v",
					tc.rec.Instantiated(), tc.rec.NumericallyConsistent(), tc.kind)
			}
			// A sample ships (Valid) but is never a certificate, and is always labelled pending review.
			if tc.rec.Sampled() && (tc.rec.Certifies() || !tc.rec.AcceptsUnskipped() || !tc.rec.Unreviewed()) {
				t.Errorf("a sample must be Valid, uncertified and unreviewed: %v", tc.kind)
			}
		})
	}
	// A nil record establishes nothing and accepts nothing.
	var none *VerificationResult
	if none.Kind() != VerdictInconclusive || none.Certifies() || none.AcceptsUnskipped() || none.AcceptsUncertified() ||
		none.Refuted() || none.Unreviewed() || none.IsSkipped() || none.Sampled() || none.Instantiated() || none.NumericallyConsistent() {
		t.Errorf("a nil record must be inconclusive and accept nothing, got kind %v", none.Kind())
	}
}

// A record built as a bare literal (no Verdict) is classified from its flags, with the old
// decisive-refutation prefixes as the legacy spelling of Refuted. The Details text "skipped:" is no
// longer read: a skip is the typed verdict or the Skipped flag.
func TestVerificationVerdictLegacyLiterals(t *testing.T) {
	cases := []struct {
		name string
		rec  *VerificationResult
		want VerificationVerdict
	}{
		{"valid", &VerificationResult{Valid: true}, VerdictVerified},
		{"skipped flag", &VerificationResult{Valid: true, Skipped: true}, VerdictSkipped},
		{"pending flag", &VerificationResult{Valid: true, PendingReview: true}, VerdictPendingReview},
		{"skipped text alone is not a skip", &VerificationResult{Valid: true, Details: "skipped: unsupported verification syntax"}, VerdictVerified},
		{"invalid", &VerificationResult{}, VerdictInconclusive},
		{"symbolic non-zero is inconclusive", &VerificationResult{Details: "verification failed: difference is non-zero"}, VerdictInconclusive},
		{"numeric rejection prefix", &VerificationResult{Details: "rejected by real-axis numeric finite difference: x"}, VerdictRefuted},
		{"component witness prefix", &VerificationResult{Details: "refuted: D(integral) != integrand on component (+)"}, VerdictRefuted},
		{"complex-AD prefix", &VerificationResult{Details: "failed complex-AD verification on parameter set 1"}, VerdictRefuted},
		{"explicit verdict beats flags", &VerificationResult{Valid: true, Verdict: VerdictRouteRecomputation}, VerdictRouteRecomputation},
	}
	for _, tc := range cases {
		if got := tc.rec.Kind(); got != tc.want {
			t.Errorf("%s: Kind = %v, want %v", tc.name, got, tc.want)
		}
	}
}

// One row per producer branch of VerifyByDifferentiation: the typed verdict, never the Details text,
// is the contract.
func TestVerifyByDifferentiationTypedVerdictPerProducerBranch(t *testing.T) {
	// Long enough (>= 180 characters) and shaped like the exact-root display forms the complexity
	// guard refuses.
	cbrtDisplay := "cbrt(x+1)*log(x+2) + cbrt(x+3)*log(x+4) + sqrt(-3)*(x+5) + " + strings.Repeat("(x+7)*", 30) + "1"
	cases := []struct {
		name                string
		integrand, integral string
		variable            string
		want                VerificationVerdict
		detailsContain      string
	}{
		{"empty integrand", "", "x", "x", VerdictInconclusive, "empty"},
		{"empty integral", "x", "", "x", VerdictInconclusive, "empty"},
		{"non-elementary sentinel", "x", "Non-elementary integral", "x", VerdictSkipped, "non-elementary"},
		// Only the exact sentinel is a skip (TestVerifyByDifferentiationSkipsOnlyTheExactNonElementarySentinel):
		// padded text and the undecided text go through normal verification, as on the baseline.
		{"padded sentinel is not the sentinel", "x", "  Non-elementary integral ", "x", VerdictRefuted, "rejected by real-axis numeric finite difference"},
		{"undecided text is not the sentinel", "x", UndecidedIntegralText, "x", VerdictInconclusive, "could not be parsed"},
		{"sgn call", "x", "sgn(x)*x^2/2", "x", VerdictSkipped, "unsupported verification syntax"},
		{"sign call", "x", "sign(x)*x^2/2", "x", VerdictSkipped, "unsupported verification syntax"},
		{"delta call", "delta(x)", "x", "x", VerdictSkipped, "unsupported verification syntax"},
		{"omega call", "omega(x)", "x", "x", VerdictSkipped, "unsupported verification syntax"},
		{"unicode omega call", "ω(x)", "x", "x", VerdictSkipped, "unsupported verification syntax"},
		{"absolute-value bars", "abs(x)", "|x|*x/2", "x", VerdictSkipped, "unsupported verification syntax"},
		{"rendered root sum", "1/x", "Σ_{z:z-x=0} log(x-z)", "x", VerdictSkipped, "unsupported verification syntax"},
		{"sum notation", "x", "sum_{k=1}^{3} x^k", "x", VerdictSkipped, "unsupported verification syntax"},
		{"complexity guard", "1", cbrtDisplay, "x", VerdictSkipped, "too costly"},
		{"integral parse failure", "x", "x+", "x", VerdictInconclusive, "could not be parsed"},
		{"integrand parse failure", "x+", "x", "x", VerdictInconclusive, "could not be parsed"},
		{"unsupported expression", "foo(x)", "bar(x)", "x", VerdictInconclusive, "unsupported"},
		{"exact field identity", "2*x", "x^2", "x", VerdictVerified, "verified"},
		{"exact field identity in another variable", "2*t", "t^2", "t", VerdictVerified, "verified"},
		{"numeric finite-difference confirmation", "cos(x)^4", "3*x/8 + sin(2*x)/4 + sin(4*x)/32", "x", VerdictVerified, "verified"},
		{"numeric finite-difference refutation", "x", "x^3", "x", VerdictRefuted, "rejected by real-axis numeric finite difference"},
		{"numeric refutation of a product", "x*exp(x)", "(x-2)*exp(x)", "x", VerdictRefuted, "rejected by real-axis numeric finite difference"},
		// Formerly the dependent-trig branch (tan(x), tan(2x), tan(3x) adjoined as independent
		// monomials, numerics abstaining on the parameter b, so the branch could only skip). Since
		// Ferratica-0y53q.2 the builder rewrites dependent tangents over the smallest angle
		// (Bronstein Thm 9.3.2(ii), p.288), so the field has ONE tangent and the exact field identity
		// verifies the (correct) primitive: sin x sin 2x sin 3x = (sin 2x + sin 4x - sin 6x)/4.
		{"formerly dependent trig tower, now one generator", "b*sin(x)*sin(2*x)*sin(3*x)",
			"b*((-1/8)*cos(2*x) + (-1/16)*cos(4*x) + (1/24)*cos(6*x))", "x", VerdictVerified, "verified"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := VerifyByDifferentiation(tc.integrand, tc.integral, tc.variable)
			if got == nil {
				t.Fatal("nil record")
			}
			if got.Kind() != tc.want {
				t.Fatalf("Kind = %v, want %v; record %+v", got.Kind(), tc.want, got)
			}
			if got.Verdict == VerdictUnset {
				t.Errorf("the producer left the verdict unset: %+v", got)
			}
			if !strings.Contains(got.Details, tc.detailsContain) {
				t.Errorf("Details %q should mention %q", got.Details, tc.detailsContain)
			}
			// The legacy flags follow the verdict.
			if got.Valid != got.AcceptsUncertified() {
				t.Errorf("Valid = %v disagrees with the verdict %v", got.Valid, got.Kind())
			}
			if got.Skipped != (got.Kind() == VerdictSkipped) {
				t.Errorf("Skipped = %v disagrees with the verdict %v", got.Skipped, got.Kind())
			}
			if tc.want == VerdictRefuted && !got.Refuted() {
				t.Errorf("Refuted() = false on a refuted record")
			}
		})
	}
}

// The branch that used to leave Skipped unset: callers that read .Skipped directly
// (special_functions_phase3_ei_direct.go, string_support_derivative.go) missed it.
// The skip contract of Ferratica-m3xp8: a skip sets Skipped, is neither certified nor an
// unskipped pass, and the two callers that read .Skipped directly decline it. The dependent-trig
// input this test used no longer skips (Ferratica-0y53q.2 rewrites dependent tangents, so
// it now verifies, see TestVerifyByDifferentiationTypedVerdictPerProducerBranch); the contract is
// exercised through the unsupported-syntax skip instead (a sgn(x) primitive).
func TestDependentTrigSkipSetsTheSkippedFlag(t *testing.T) {
	const integrand, integral = "x", "sgn(x)*x^2/2"
	got := VerifyByDifferentiation(integrand, integral, "x")
	if !got.Skipped || !got.IsSkipped() {
		t.Fatalf("the skip must set Skipped, got %+v", got)
	}
	if got.AcceptsUnskipped() || got.Certifies() {
		t.Fatalf("a skip is neither certified nor an unskipped pass: %+v", got)
	}
	// The two callers that read .Skipped directly see it and decline.
	if verifyRationalPowerCandidateExactly(integrand, integral, "x") {
		t.Errorf("verifyRationalPowerCandidateExactly must decline a skipped verification")
	}
	if _, ok := verifyEiPhase3RawCandidate(integrand, "x", integral); ok {
		t.Errorf("verifyEiPhase3RawCandidate must decline a skipped verification")
	}
}

// The structural-work-cap branch.
func TestVerificationStructuralUnknownIsASkip(t *testing.T) {
	got := verificationStructuralUnknown(verificationFieldBuildShape{Nodes: 400, AlgebraicDegree: 4, PrimitiveCalls: 7, Work: 12000})
	if got.Kind() != VerdictSkipped || !got.Skipped || !got.Valid {
		t.Fatalf("structural cap must be a skip, got %+v", got)
	}
}

// The function-algebra component branches (verification_components.go): verified, refuted by a
// witness, and inconclusive (the 2^d guardrail).
func TestVerifyAcrossRadicalComponentsTypedVerdicts(t *testing.T) {
	// Verified: the answer in the integrand's own independent radicals.
	if got := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))",
		"log(x + sqrt(x + 100)*sqrt(x + 99) + 199/2)", "x"); got.Kind() != VerdictVerified {
		t.Errorf("independent-radical answer: Kind = %v, want verified; %+v", got.Kind(), got)
	}
	// Refuted: the merged answer is wrong for x < -100 and a witness exists.
	got := VerifyByDifferentiation("1/(sqrt(x+100)*sqrt(x+99))", "log(x + sqrt(x^2 + 199*x + 9900) + 199/2)", "x")
	if got.Kind() != VerdictRefuted || !got.Refuted() || got.Valid || got.Error == nil {
		t.Errorf("measured defect: want a refuted record with an error, got %+v", got)
	}
	// Inconclusive: five Kummer-dependent merges exceed the 2^4 guardrail, which declines to guess.
	var integrand, answer []string
	for k := 0; k < 5; k++ {
		a, b := "x+"+strconv.Itoa(k), "x+"+strconv.Itoa(k+1)
		integrand = append(integrand, "sqrt("+a+")*sqrt("+b+")")
		answer = append(answer, "sqrt(("+a+")*("+b+"))")
	}
	// An unevaluable term on each side keeps the real-axis numeric oracle from rescuing the guardrail
	// record (numericRescueOrKeep abstains, so the inconclusive record stands).
	integrandSrc := strings.Join(integrand, " + ") + " + foo(x)"
	answerSrc := strings.Join(answer, " + ") + " + bar(x)"
	iAST, errs := bl.Parse(integrandSrc)
	if len(errs) > 0 {
		t.Fatalf("parse integrand: %v", errs)
	}
	aAST, errs := bl.Parse(answerSrc)
	if len(errs) > 0 {
		t.Fatalf("parse answer: %v", errs)
	}
	ver, handled := verifyAcrossRadicalComponents(integrandSrc, answerSrc, iAST, aAST, "x")
	if !handled || ver == nil {
		t.Fatalf("the guardrail case must be handled by the component route (handled=%v)", handled)
	}
	if ver.Kind() != VerdictInconclusive || ver.Valid || !strings.Contains(ver.Details, "guardrail") {
		t.Errorf("guardrail: want an inconclusive record mentioning the guardrail, got %+v", ver)
	}
}

// The complex-AD branches (complex_ad_verifier.go).
func TestComplexADVerifierTypedVerdicts(t *testing.T) {
	good := "(-1+x^3)^(1/3)/(1-x^3)^(1/3)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, x^3)"
	if v := verifyHypergeometricAnswerByComplexAD("(-1+x^3)^(1/3)", good, "x"); v.Kind() != VerdictVerified {
		t.Errorf("certified answer: Kind = %v, %+v", v.Kind(), v)
	}
	old := "cbrt(-1)*x*Hypergeometric2F1(-1/3, 1/3, 4/3, x^3)"
	if v := verifyHypergeometricAnswerByComplexAD("(-1+x^3)^(1/3)", old, "x"); v.Kind() != VerdictRefuted || v.Valid {
		t.Errorf("wrong prefactor: want refuted, got %+v", v)
	}
	if v := verifyHypergeometricAnswerByComplexAD("log(0*x)", "x", "x"); v.Kind() != VerdictSkipped || !v.Skipped {
		t.Errorf("nothing checkable: want a skip, got %+v", v)
	}
	// VerifyByDifferentiation routes AppellF1 answers here: an unparseable integrand is a skip.
	if v := VerifyByDifferentiation("x+", "AppellF1(1, 1, 1, 2, x, x)", "x"); v.Kind() == VerdictVerified {
		t.Errorf("an unparseable integrand must never verify, got %+v", v)
	}
}

// The VerifyIntegrationResult producers (the struct-based, in-field check).
func TestVerifyIntegrationResultTypedVerdicts(t *testing.T) {
	if got := VerifyIntegrationResult(nil, nil, nil, nil, nil); got.Kind() != VerdictInconclusive {
		t.Errorf("a nil result is inconclusive, got %+v", got)
	}
	nonElementary := &IntegrationResult{IsElementary: false}
	if got := VerifyIntegrationResult(nonElementary, nil, nil, nil, nil); got.Kind() != VerdictSkipped || !got.Skipped {
		t.Errorf("a non-elementary result is skipped by default options, got %+v", got)
	}

	// A real in-field check: the primitive of 1/(x^2+1) verifies against its own integrand, and the
	// same primitive checked against a different integrand is a mismatch. A mismatch in the field tower
	// is INCONCLUSIVE (Valid=false, declines), not Refuted: the in-field reduction has documented false
	// negatives, so only a numeric or component witness is a decisive refutation.
	build := func(src string) (*PolyOverField, *PolyOverField, *DifferentialField) {
		parsed, errs := bl.Parse(src)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", src, errs)
		}
		builder := NewFieldBuilder("x")
		num, den, err := builder.BuildFraction(parsed)
		if err != nil {
			t.Fatalf("BuildFraction(%q): %v", src, err)
		}
		return num, den, builder.Field
	}
	fNum, fDen, field := build("1/(x^2+1)")
	res, err := Integrate(fNum, fDen, field)
	if err != nil {
		t.Fatalf("Integrate: %v", err)
	}
	if got := VerifyIntegrationResult(res, fNum, fDen, field, nil); got.Kind() != VerdictVerified || !got.Certifies() {
		t.Errorf("a correct in-field primitive must verify, got %+v", got)
	}
	otherNum, otherDen, _ := build("1/(x^2+2)")
	got := VerifyIntegrationResult(res, otherNum, otherDen, field, nil)
	if got.Kind() != VerdictInconclusive || got.Valid || got.Refuted() || got.Error == nil {
		t.Errorf("a mismatch in the field tower is inconclusive with an error, got %+v", got)
	}
}

// Only the exact sentinel the producers emit is a "non-elementary result" skip. The package's
// isNonElementaryOutputString recogniser matches any text CONTAINING the sentinel words and the
// undecided text; VerifyByDifferentiation must not use it, because the baseline sent those texts
// through normal verification (they decline or refute) and a Skipped record is an accepted pass for
// every caller that tests AcceptsUncertified. The expected records below were measured on the
// pre-m3xp8 baseline (valid=false, skipped=false, same Details).
func TestVerifyByDifferentiationSkipsOnlyTheExactNonElementarySentinel(t *testing.T) {
	// The exact sentinel, and only it, is the documented skip.
	if got := VerifyByDifferentiation("x", nonElementaryIntegralSentinel, "x"); got.Kind() != VerdictSkipped || !got.Valid || !got.Skipped || got.Details != "skipped: non-elementary result" {
		t.Fatalf("the exact sentinel must be the skip, got %+v", got)
	}
	if nonElementaryIntegralSentinel != "Non-elementary integral" {
		t.Fatalf("the sentinel constant must be the text the producers emit, got %q", nonElementaryIntegralSentinel)
	}
	if UndecidedIntegralText != "Undecided: no elementary antiderivative found" {
		t.Fatalf("UndecidedIntegralText changed: %q", UndecidedIntegralText)
	}
	notTheSentinel := []struct {
		name, integral string
		want           VerificationVerdict
	}{
		// Text that merely CONTAINS the sentinel words: parses as a product/difference of symbols and
		// is refuted by real-axis finite differences, as it was on the baseline.
		{"sentinel inside a sum", "x + Non-elementary integral", VerdictRefuted},
		{"sentinel as an addend", "Non-elementary integral + x", VerdictRefuted},
		{"lower-case sentinel", "non-elementary integral", VerdictRefuted},
		{"padded sentinel", " Non-elementary integral ", VerdictRefuted},
		{"malformed combined spelling", "Non - sin(x) - elementary*integral", VerdictRefuted},
		// The undecided text is NOT a proved non-elementary verdict and does not parse.
		{"undecided text", UndecidedIntegralText, VerdictInconclusive},
		{"sentinel applied like a call", "Non-elementary integral(x)", VerdictInconclusive},
	}
	for _, tc := range notTheSentinel {
		t.Run(tc.name, func(t *testing.T) {
			got := VerifyByDifferentiation("x", tc.integral, "x")
			if got.IsSkipped() || got.Skipped || got.Certifies() || got.Valid || got.AcceptsUncertified() {
				t.Fatalf("%q must never be accepted, skipped or certified: %+v", tc.integral, got)
			}
			if got.Kind() != tc.want {
				t.Errorf("%q: Kind = %v, want %v (details %q)", tc.integral, got.Kind(), tc.want, got.Details)
			}
		})
	}
	// The recogniser is still wider than the skip: it is for classifying PRINTED outputs, not for
	// deciding that a candidate needs no verification.
	for _, s := range []string{"x + Non-elementary integral", UndecidedIntegralText} {
		if !isNonElementaryOutputString(s) {
			t.Fatalf("test premise: the output recogniser is expected to match %q", s)
		}
	}
}

// Each route-recomputation hook labels a match VerdictRouteRecomputation (Valid, so the answer still
// ships) and never Certifies. VerifyByDifferentiation tries real differentiation FIRST: for most of
// these pairs the real check decides, so the public record is Verified and does not mention the
// recomputation. The pairs are the route families' own outputs, measured on the existing suites.
//
// The rows in numericOnlyRows were "decided" on origin/main only by the real-axis finite-difference
// rescue, which was spelled verified. That sample is VerdictNumericallyConsistent now
// (Ferratica-x3lna; Ferratica-b6rkh asked for exactly this label), so real
// differentiation no longer decides them: the public record is the recomputation (or the sample
// itself), the answer still ships, and nothing certifies it.
//
// The three Slater 1F1 rows left this map with Ferratica-x6img: their answers are all
// M(a,a+1,w) and real differentiation now DECIDES them exactly (verifyKummerMByDerivativeRule, DLMF
// 13.2.2/13.3.17/13.6.1), so they take the Verified branch below while the hook itself still labels a
// match a recomputation.
//
// Three more rows joined it with Ferratica-zajtn. Their exact check is a zero in the sign-blind
// field, which proves the identity only up to a root of unity, and the branch-safe certificate could
// not decide their towers (a radicand holding a lower radical; x^(-1/3) beside the Whittaker rewrite's
// exp generators): the principal-branch audit kept them as a sample.
//
// Two of the three left again with Ferratica-6nbz4: "Chebyshev rational exponent" and "nested
// radical" have a radicand holding a lower radical (2 + 2*x*sqrt(x), 1 + sqrt(x)), and the branch-safe
// certificate now proves such a tower a field by a norm (nested_radical_field_certificate.go, Lang VI
// §9 Thm 9.1), so real differentiation DECIDES them exactly. "Slater WhittakerW" stays a sample until
// Ferratica-si7ut covers its tower.
var numericOnlyRows = map[string]bool{
	"shifted sin ratio": true,
	"Slater Tricomi U":  true,
	"Slater WhittakerM": true,
	"Slater WhittakerW": true,
}

func TestRouteRecomputationHooksNeverCertify(t *testing.T) {
	type hookFn = func(parsedIntegrand, parsedIntegral ast.Expr, variable string) *VerificationResult
	cases := []struct {
		hook                string
		fn                  hookFn
		integrand, integral string
	}{
		{"chain rule", verifyChainRuleByTheorem, "2*x*exp(x^2)", "exp(x^2)"},
		{"log times derivative", verifyLogTimesDerivativeByTheorem, "log(cos(x))*sin(x)", "-cos(x)*log(cos(x)) + cos(x)"},
		{"shifted sin ratio", verifyShiftedSinRatioByTheorem, "sin(7*x+2)/sin(7*x+5)", "cos(3)*x - (sin(3)/(7))*log(sin(7*x + 5))"},
		{"trig even power", verifyTrigEvenPowerReductionByTheorem, "tan(x)^2", "tan(x) - x"},
		{"LCM radical base", verifyLCMRadicalBaseVarByTheorem, "x^(-2/3)", "3*cbrt(x)"},
		{"Chebyshev unit exponent", verifyChebyshevElementaryByTheorem, "x*sqrt(1+x^2)", "(1/3)*(1 + x^2)^(3/2)"},
		{"Chebyshev rational exponent", verifyChebyshevRationalExponentReductionByTheorem, "x^(2)*(2+2*x^(3/2))^(-1/2)", "(1/9)*(2 + 2*x^(3/2))^(3/2) + (-2/3)*sqrt(2 + 2*x^(3/2))"},
		// The sqrt-arctan integration-by-parts route (tryIntegrateSqrtVarTimesArctanVar) printed for
		// sqrt(x)*arctan(x); real differentiation decides this pair too (~0.3 s).
		{"sqrt arctan IBP", verifySqrtArctanIBPByTheorem, "sqrt(x)*arctan(x)", "(2/3)*x*sqrt(x)*arctan(x)-(4/3)*sqrt(x)+(2/(3*sqrt(2)))*arctan((x-1)/(sqrt(2)*sqrt(x)))+(1/(3*sqrt(2)))*log((x+sqrt(2)*sqrt(x)+1)/(x-sqrt(2)*sqrt(x)+1))"},
		{"hyperbolic odd power", verifyHyperbolicElementarySpecialsByTheorem, "sinh(x)*cosh(x)", "(1/2)*cosh(x)^2"},
		// The four hypergeometric hooks that used to short-circuit to "verified" with text such as
		// "matched Chebyshev differential binomial 2F1 theorem" while only comparing the candidate with
		// the text their own routes build. Real differentiation decides every one of these pairs:
		// the 2F1 by branch-aware complex AD (DLMF 15.5.1), 1F1 and U by the numeric derivative, and
		// Whittaker by the definitional rewrite (DLMF 13.14.2, 13.14.3).
		{"Chebyshev 2F1", verifyChebyshevHypergeometricByTheorem, "1/sqrt(x^3+1)", "x*Hypergeometric2F1(1/2, 1/3, 4/3, -(x^3))"},
		{"Chebyshev 2F1 with prefactor", verifyChebyshevHypergeometricByTheorem, "sqrt(1+x^3)", "x*Hypergeometric2F1(-1/2, 1/3, 4/3, -(x^3))"},
		{"Slater 1F1 quadratic", verifySlaterHypergeometric1F1ByTheorem, "exp(x^2)", "(x)*Hypergeometric1F1(1/2,3/2,(x)^2)"},
		{"Slater 1F1 monomial", verifySlaterHypergeometric1F1ByTheorem, "x*exp(x^3)", "(x^2/2)*Hypergeometric1F1(2/3,5/3,x^3)"},
		{"Slater 1F1 fractional exponent", verifySlaterHypergeometric1F1ByTheorem, "exp(x)/sqrt(x)", "(x^(1/2)/(1/2))*Hypergeometric1F1(1/2,3/2,x)"},
		{"Slater Tricomi U", verifySlaterHypergeometricUByTheorem, "exp(-x)*x^(-2/3)", "-exp(-x)*x^(1/3)*HypergeometricU(1,4/3,x)"},
		{"Slater WhittakerM", verifySlaterWhittakerByTheorem, "exp(x^3)", "x*exp((x^3)/2)*(x^3)^(-2/3)*WhittakerM(1/3,1/6,x^3)"},
		{"Slater WhittakerW", verifySlaterWhittakerByTheorem, "exp(-x)*x^(-2/3)", "-exp(-x/2)*x^(-1/3)*WhittakerW(-1/3,1/6,x)"},
		{"nested radical", verifyNestedRadicalK52BByTheorem, "1/sqrt(1+sqrt(x))", "(4/3)*(1 + sqrt(x))^(3/2) - 4*sqrt(1 + sqrt(x))"},
	}
	// Every hook in routeRecomputationVerifiers has a row, so a hook added to the list without a
	// test fails here, and every row names a listed hook.
	rowHooks := map[uintptr]string{}
	for _, tc := range cases {
		rowHooks[reflect.ValueOf(tc.fn).Pointer()] = tc.hook
	}
	listedHooks := map[uintptr]bool{}
	for _, fn := range routeRecomputationVerifiers() {
		ptr := reflect.ValueOf(fn).Pointer()
		listedHooks[ptr] = true
		if _, ok := rowHooks[ptr]; !ok {
			t.Errorf("a hook in routeRecomputationVerifiers has no row in this table")
		}
	}
	for ptr, name := range rowHooks {
		if !listedHooks[ptr] {
			t.Errorf("row %q names a hook that routeRecomputationVerifiers does not list", name)
		}
	}
	if len(listedHooks) != 14 {
		t.Errorf("routeRecomputationVerifiers lists %d distinct hooks, want 14 (ten + Chebyshev 2F1 + Slater 1F1/U/Whittaker)", len(listedHooks))
	}
	for _, tc := range cases {
		t.Run(tc.hook, func(t *testing.T) {
			iAST := mustParseExpr(t, tc.integrand)
			aAST := mustParseExpr(t, tc.integral)
			// The named hook itself matches and labels the match a recomputation.
			direct := tc.fn(iAST, aAST, "x")
			if direct == nil {
				t.Fatalf("the %s hook did not match %s -> %s", tc.hook, tc.integrand, tc.integral)
			}
			if direct.Kind() != VerdictRouteRecomputation || direct.Certifies() || !direct.Valid || direct.Skipped || !direct.Unreviewed() {
				t.Fatalf("a hook match must be a non-certifying route recomputation that still ships, got %+v", direct)
			}
			rec := verifyByRouteRecomputation(iAST, aAST, "x")
			if rec == nil {
				t.Fatalf("no recomputation hook matched %s -> %s", tc.integrand, tc.integral)
			}
			if rec.Kind() != VerdictRouteRecomputation || rec.Certifies() || !rec.Valid || rec.Skipped || !rec.Unreviewed() {
				t.Fatalf("a hook match must be a non-certifying route recomputation that still ships, got %+v", rec)
			}
			if !strings.Contains(rec.Details, "route recomputation") {
				t.Errorf("Details must say what this is: %q", rec.Details)
			}
			// Real differentiation first.
			got := VerifyByDifferentiation(tc.integrand, tc.integral, "x")
			if numericOnlyRows[tc.hook] {
				k := got.Kind()
				if got.Refuted() || got.Certifies() || !got.AcceptsUnskipped() ||
					(k != VerdictRouteRecomputation && k != VerdictNumericallyConsistent) {
					t.Errorf("a pair only sampled by real differentiation must ship uncertified (route recomputation or numerically consistent), got %+v", got)
				}
				return
			}
			if got.Kind() != VerdictVerified {
				t.Errorf("real differentiation decides these pairs, want Verified, got %+v", got)
			}
			if strings.Contains(got.Details, "route recomputation") {
				t.Errorf("a pair that real differentiation verified must not carry the recomputation label: %q", got.Details)
			}
		})
	}
}

// Real differentiation wins whenever it decided; the recomputation stands only when it did not.
func TestCombineRouteRecomputation(t *testing.T) {
	recomputed := routeRecomputationRecord("the chain-rule route", "the chain rule")
	cases := []struct {
		name  string
		exact *VerificationResult
		want  VerificationVerdict
	}{
		{"verified exact wins", newVerified("exact"), VerdictVerified},
		// A route bug reproduces itself in the recomputation. A refutation is never overridden by it.
		{"refuted exact wins", newRefuted(nil, "rejected by real-axis numeric finite difference"), VerdictRefuted},
		{"inconclusive exact falls back", newInconclusive(nil, "zero equivalence unknown"), VerdictRouteRecomputation},
		{"skipped exact falls back", newSkipped("skipped: structural cap"), VerdictRouteRecomputation},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := combineRouteRecomputation(tc.exact, recomputed)
			if got.Kind() != tc.want {
				t.Fatalf("Kind = %v, want %v", got.Kind(), tc.want)
			}
			if tc.want == VerdictRouteRecomputation {
				if got.Certifies() || !got.Valid {
					t.Errorf("a fallback recomputation ships (Valid) but never certifies: %+v", got)
				}
				if !strings.Contains(got.Details, "real differentiation was "+tc.exact.Kind().String()) {
					t.Errorf("Details must record what real differentiation said: %q", got.Details)
				}
			}
		})
	}
	if got := combineRouteRecomputation(newInconclusive(nil, "x"), nil); got.Kind() != VerdictInconclusive {
		t.Errorf("no hook match must pass the exact record through, got %+v", got)
	}
	if recomputed.Details != "route recomputation, not a check of the antiderivative: the candidate is the text of the chain-rule route in this package, which cites the chain rule (Ferratica-m3xp8)" {
		t.Errorf("combine must not mutate the shared recomputation record, got %q", recomputed.Details)
	}
}

// An outcome whose only record is a route recomputation ships (Status Success, coverage unchanged)
// but is labelled pending review with Verified=false, exactly as step (4b) of the acceptance gate.
func TestRouteRecomputationOutcomeIsLabelledPendingReview(t *testing.T) {
	rec := newRouteRecomputation("route recomputation: x")
	outcome := &IntegrationOutcome{
		Formatted: "x^2/2",
		Certificate: &IntegrationCertificate{
			Verification: rec,
			Verified:     rec.Certifies(),
		},
	}
	outcome.Status = classifyIntegrationOutcome(outcome)
	outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
	if outcome.Status != IntegrationStatusSuccess {
		t.Errorf("a route recomputation ships: Status = %v, want success", outcome.Status)
	}
	if outcome.Certificate.Verified {
		t.Errorf("a route recomputation must not be labelled verified")
	}
	if outcome.Semantics != IntegrationSemanticElementaryPendingReview {
		t.Errorf("Semantics = %v, want %v", outcome.Semantics, IntegrationSemanticElementaryPendingReview)
	}
	if !outcomeIsPendingReview(outcome) || outcomeVerifiedOrPendingReview(outcome) == false {
		t.Errorf("the label must propagate to outer routes as pending review")
	}
	if successSemantics(rec) != IntegrationSemanticElementaryPendingReview || successSemantics(newVerified("v")) != IntegrationSemanticProvedElementary {
		t.Errorf("successSemantics must follow the verdict")
	}
	// A skip is not an unskipped pass: the outcome stays unsupported, as it always has.
	skipped := &IntegrationOutcome{Formatted: "x", Certificate: &IntegrationCertificate{Verification: newSkipped("skipped: why")}}
	if classifyIntegrationOutcome(skipped) != IntegrationStatusUnsupported {
		t.Errorf("a skip must not classify as success")
	}
}

// csgn(x) is the complex sign, not sgn(x): the old substring markers "sgn(" and "sign(" matched it, and
// any name ending in those letters. The decision is on the parsed callee name.
func TestUnsupportedVerificationSyntaxIsDecidedOnTheAST(t *testing.T) {
	unsupported := []string{"sgn(x)", "sign(x)", "delta(x)", "omega(x)", "ω(x)", "x*sign(x)", "log(1+sgn(x)^2)", "exp(delta(x-1))"}
	for _, src := range unsupported {
		if !containsUnsupportedVerificationSyntax(src) {
			t.Errorf("%q must be unsupported", src)
		}
	}
	supported := []string{
		"csgn(x)", "x*csgn(x)", "mysign(x)", "signum(x)", "Sign(x)", "sgnx(x)", "mydelta(x)", "deltax(x)", "domega(x)", "omega2(x)",
		"x*omega", "sign*x", "abs(x)", "sin(x)",
	}
	for _, src := range supported {
		if containsUnsupportedVerificationSyntax(src) {
			t.Errorf("%q must NOT be treated as unsupported syntax (a substring of a longer name or a bare symbol)", src)
		}
	}
	// Display notation the parser cannot read is unsupported only because it failed to parse.
	for _, src := range []string{"|x|", "log(|x|)", "Σ_{z:z^2-x=0} z*log(x-z)", "sum_{k=1}^{3} x^k"} {
		if !containsUnsupportedVerificationSyntax(src) {
			t.Errorf("display notation %q must be unsupported", src)
		}
	}
	// End to end: csgn is NOT skipped as unsupported syntax. (The verifier has no csgn extension, so
	// it is inconclusive, which declines the candidate as before; the point is that it is not a skip.)
	got := VerifyByDifferentiation("csgn(x)", "x*csgn(x)", "x")
	if got.Kind() == VerdictSkipped && strings.Contains(got.Details, "unsupported verification syntax") {
		t.Errorf("csgn(x) must not be skipped as sgn(x): %+v", got)
	}
	if got := VerifyByDifferentiation("sgn(x)", "x*sgn(x)", "x"); got.Kind() != VerdictSkipped {
		t.Errorf("sgn(x) is the real sign function and stays a skip: %+v", got)
	}
	// The AST check on a hand-built tree.
	sgn := ast.NewCall("sgn", ast.NewNumberLiteral(big.NewRat(1, 1)))
	if !astHasUnsupportedVerificationCall(sgn) {
		t.Errorf("a sgn call node must be recognised")
	}
}

// The complexity guard counts powers of the integration variable, not the literal "x^".
func TestUnsupportedVerificationComplexityCountsTheIntegrationVariable(t *testing.T) {
	// log and sqrt present, length >= 180, five powers of the variable.
	build := func(v string) string {
		pad := strings.Repeat("+ 1 ", 40)
		return "log(" + v + "^2 + 1) + sqrt(" + v + "^3 + " + v + "^4 + " + v + "^5 + " + v + "^6) " + pad
	}
	if len(build("t")) < 180 {
		t.Fatalf("test premise: the expression must reach the 180-character floor, got %d", len(build("t")))
	}
	for _, tc := range []struct {
		variable, written string
		want              bool
	}{
		{"t", "t", true},   // the integration variable is t and the powers are in t: guard fires
		{"u", "u", true},   // any variable name
		{"x", "x", true},   // x still works when x is the variable
		{"t", "x", false},  // the old guard fired on the literal x even though x is a parameter here
		{"x", "t", false},  // and did not fire when the variable was something else
		{"xy", "x", false}, // a longer variable name is not matched by its prefix
	} {
		got := containsUnsupportedVerificationComplexity(build(tc.written), tc.variable)
		if got != tc.want {
			t.Errorf("variable %q, powers written in %q: guard = %v, want %v", tc.variable, tc.written, got, tc.want)
		}
	}
	// The same through the verifier: the same long display is a skip in its own variable only.
	if got := VerifyByDifferentiation("1", build("t"), "t"); got.Kind() != VerdictSkipped {
		t.Errorf("t-powers with variable t must be skipped by the guard, got %+v", got)
	}
	if got := VerifyByDifferentiation("1", build("t"), "x"); got.Kind() == VerdictSkipped && strings.Contains(got.Details, "too costly") {
		t.Errorf("t-powers with variable x must not trip the x^ guard, got %+v", got)
	}
}

func TestVerificationVariablePowerCount(t *testing.T) {
	cases := []struct {
		expr, variable string
		want           int
	}{
		{"x^2 + x^3", "x", 2},
		{"x ^ 2 + (x)^3", "x", 1},
		{"max^2 + x^2 + exp_x^2 + x2^3 + 2*x^4", "x", 2},
		{"t^2*t^3", "t", 2},
		{"xx^2 + x^2", "x", 1},
		{"θ^2 + αθ^3 + θ^4", "θ", 2},
		{"x^2", "", 0},
		{"y^2", "x", 0},
	}
	for _, tc := range cases {
		if got := verificationVariablePowerCount(tc.expr, tc.variable); got != tc.want {
			t.Errorf("verificationVariablePowerCount(%q, %q) = %d, want %d", tc.expr, tc.variable, got, tc.want)
		}
	}
}

// The two advisory erf gates used to test `VerifyByDifferentiation(...) == nil`, which never fails, so a
// refuted candidate shipped. They now decline a decisive refutation and keep their candidate on an
// inconclusive or skipped record (their exact in-field construction is the certificate).
func TestAdvisoryErfGatesRejectOnlyARefutation(t *testing.T) {
	stub := func(rec *VerificationResult) func() {
		prev := verifyAdvisoryCandidate
		verifyAdvisoryCandidate = func(string, string, string) *VerificationResult { return rec }
		return func() { verifyAdvisoryCandidate = prev }
	}
	cases := []struct {
		name      string
		integrand string
		rec       *VerificationResult
		wantErf   bool
	}{
		// Phase 4 pattern route, then the Theorem 4.2 procedure behind it: both are gated.
		{"gaussian, refuted", "exp(-x^2)", newRefuted(nil, "rejected by real-axis numeric finite difference"), false},
		{"gaussian, inconclusive", "exp(-x^2)", newInconclusive(nil, "?"), true},
		{"gaussian, skipped", "exp(-x^2)", newSkipped("skipped: why"), true},
		{"gaussian with prefactor, refuted", "x^2*exp(-x^2)", newRefuted(nil, "no"), false},
		{"gaussian with prefactor, inconclusive", "x^2*exp(-x^2)", newInconclusive(nil, "?"), true},
		// The Theorem 4.2 route alone (the pattern route declines a non-quadratic exponent).
		{"exponential erf family, refuted", "exp(-exp(2*x)+x)", newRefuted(nil, "no"), false},
		{"exponential erf family, inconclusive", "exp(-exp(2*x)+x)", newInconclusive(nil, "?"), true},
		{"exponential erf family, skipped", "exp(-exp(2*x)+x)", newSkipped("skipped: why"), true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			restore := stub(tc.rec)
			defer restore()
			got, err := IntegrateString(tc.integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.integrand, err)
			}
			hasErf := strings.Contains(got, "erf")
			if hasErf && !tc.wantErf {
				// The gated routes declined. The Gaussian mode-sum route (integrate_gaussian_mode_sum.go) may
				// then answer with its own candidate and its own complex-AD certificate, which the stub does
				// not touch: that is not the refuted candidate shipping.
				if out, errO := IntegrateExpr(tc.integrand, "x", DefaultIntegrateOptions()); errO == nil && out != nil &&
					out.Certificate != nil && out.Certificate.Method == "gaussian-mode-sum" {
					return
				}
			}
			if hasErf != tc.wantErf {
				t.Fatalf("IntegrateString(%q) with a %v verdict from the advisory gate = %q; erf present = %v, want %v",
					tc.integrand, tc.rec.Kind(), got, hasErf, tc.wantErf)
			}
		})
	}
	// The gate itself.
	for _, tc := range []struct {
		rec  *VerificationResult
		want bool
	}{
		{newRefuted(nil, "no"), true},
		{newInconclusive(nil, "?"), false},
		{newSkipped("skipped: why"), false},
		{newVerified("ok"), false},
		{newRouteRecomputation("r"), false},
		{nil, false},
	} {
		restore := stub(tc.rec)
		if got := advisoryCandidateRefuted("x", "x^2/2", "x"); got != tc.want {
			t.Errorf("advisoryCandidateRefuted with %v = %v, want %v", tc.rec.Kind(), got, tc.want)
		}
		restore()
	}
}

// Structural guard (Ferratica-m3xp8): production code builds a VerificationResult only through
// the verdict constructors, and nobody reads the legacy Valid/Skipped/PendingReview flags directly.
// A caller names what it accepts by the method it calls (Certifies, AcceptsUnskipped,
// AcceptsUncertified, Refuted, Unreviewed); a bare `ver.Valid` is exactly the defect this bead removed
// (34 call sites accepted a skip as a pass). The guard scans the package's non-test sources, so a new
// caller that reintroduces either fails here instead of surfacing as a mislabelled answer.
func TestVerificationRecordsAreOnlyBuiltAndReadThroughTheVerdictHelpers(t *testing.T) {
	// The files that DEFINE the verdict and its constructors, and the one other literal-free reader of
	// a field that is not a VerificationResult.
	builders := map[string]bool{"verification_verdict.go": true, "pending_review.go": true}
	readers := map[string]bool{
		"verification_verdict.go": true,
		"numerical_root.go":       true, // realInterval.Valid, an unrelated type
	}
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	checked := 0
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		checked++
		goast.Inspect(file, func(n goast.Node) bool {
			switch x := n.(type) {
			case *goast.CompositeLit:
				if id, ok := x.Type.(*goast.Ident); ok && id.Name == "VerificationResult" && !builders[name] {
					t.Errorf("%s: builds a VerificationResult literal; use newVerified/newRefuted/newInconclusive/newSkipped/newRouteRecomputation/pendingReviewRecord", fset.Position(x.Pos()))
				}
			case *goast.SelectorExpr:
				switch x.Sel.Name {
				case "Valid", "Skipped", "PendingReview":
					if !readers[name] {
						t.Errorf("%s: reads the legacy flag .%s; ask the verdict (Certifies, AcceptsUnskipped, AcceptsUncertified, Refuted, Unreviewed)",
							fset.Position(x.Pos()), x.Sel.Name)
					}
				}
			}
			return true
		})
	}
	if checked < 100 {
		t.Fatalf("the guard scanned only %d files; is the working directory the package directory?", checked)
	}
}

// Structural guard (Ferratica-m3xp8, round 2): production code never writes the constant
// `true` into IntegrationCertificate.Verified. Three outcome constructors did, after a gate
// (AcceptsUnskipped) that also accepts a route recomputation and a pending-review record, so those
// shipped labelled verified. Verified must follow the record: `ver.Certifies()`.
func TestCertificateVerifiedIsNeverTheConstantTrue(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	isTrue := func(e goast.Expr) bool {
		id, ok := e.(*goast.Ident)
		return ok && id.Name == "true"
	}
	checked := 0
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		checked++
		goast.Inspect(file, func(n goast.Node) bool {
			switch x := n.(type) {
			case *goast.CompositeLit:
				id, ok := x.Type.(*goast.Ident)
				if !ok || id.Name != "IntegrationCertificate" {
					return true
				}
				for _, el := range x.Elts {
					kv, ok := el.(*goast.KeyValueExpr)
					if !ok {
						continue
					}
					if key, ok := kv.Key.(*goast.Ident); ok && key.Name == "Verified" && isTrue(kv.Value) {
						t.Errorf("%s: IntegrationCertificate{Verified: true}; use the record's Certifies()", fset.Position(kv.Pos()))
					}
				}
			case *goast.AssignStmt:
				for i, lhs := range x.Lhs {
					sel, ok := lhs.(*goast.SelectorExpr)
					if !ok || sel.Sel.Name != "Verified" || i >= len(x.Rhs) || !isTrue(x.Rhs[i]) {
						continue
					}
					t.Errorf("%s: assigns Verified = true; use the record's Certifies()", fset.Position(x.Pos()))
				}
			}
			return true
		})
	}
	if checked < 100 {
		t.Fatalf("the guard scanned only %d files; is the working directory the package directory?", checked)
	}
}
