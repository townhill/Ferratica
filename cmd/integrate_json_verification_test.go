package cmd

import (
	"encoding/json"
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// `integrate --output json` reports verification explicitly: "verified", "semantics" and
// "verification" (integrate_eval.go, integrateJSON.reportOutcome).

// verificationJSONObject is the part of the JSON object these tests read, with the raw keys to tell an
// absent field from an empty one.
type verificationJSONObject struct {
	Status       string `json:"status"`
	Answer       string `json:"answer"`
	Note         string `json:"note"`
	Verified     bool   `json:"verified"`
	Semantics    string `json:"semantics"`
	Verification *struct {
		Verdict string `json:"verdict"`
	} `json:"verification"`
	Error string `json:"error"`
	keys  map[string]json.RawMessage
}

func decodeVerificationJSON(t *testing.T, out string) verificationJSONObject {
	t.Helper()
	var got verificationJSONObject
	if err := json.Unmarshal([]byte(out), &got); err != nil {
		t.Fatalf("not JSON: %v\n%s", err, out)
	}
	if err := json.Unmarshal([]byte(out), &got.keys); err != nil {
		t.Fatalf("not a JSON object: %v\n%s", err, out)
	}
	for _, key := range []string{"input", "variable", "status", "answer", "note", "verified", "elapsed_seconds", "version"} {
		if _, ok := got.keys[key]; !ok {
			t.Errorf("the object has no %q: %s", key, out)
		}
	}
	return got
}

// semanticsValues are the values "semantics" can take (polynomial.IntegrationSemanticStatus).
var semanticsValues = map[string]bool{
	"proved_elementary": true, "elementary_pending_review": true, "special_function_pending_review": true,
	"certified_special_function": true,
	"certified_abelian_integral": true, "proved_non_elementary": true, "partial_residual": true,
	"unsupported_special_function": true, "unsupported": true,
}

// keepSilenceFlags restores the command's SilenceErrors and SilenceUsage, which the error paths set.
func keepSilenceFlags(t *testing.T) {
	t.Helper()
	errs, usage := integrateCmd.SilenceErrors, integrateCmd.SilenceUsage
	t.Cleanup(func() { integrateCmd.SilenceErrors, integrateCmd.SilenceUsage = errs, usage })
}

func TestIntegrateJSONVerificationFields(t *testing.T) {
	cases := []struct {
		name, expr    string
		wantStatus    string
		wantVerified  bool
		wantNote      bool   // whether an unverified note is printed
		wantSemantics string // "" to accept any documented value
		wantVerdict   string // "" when no verification object is expected; "*" for any
	}{
		{"verified antiderivative", "x*exp(x)", "antiderivative", true, false, "proved_elementary", "verified"},
		{"certified special function", "sin(x^2)", "antiderivative", true, false, "certified_special_function", "verified"},
		// The answer is right (its derivative agrees numerically) but holds a sum over the roots of a
		// parametric quadratic, which no exact certificate covers.
		{"unverified antiderivative", "x*exp(x)-c*(2*exp(2*x)*sin(x)+exp(2*x)*cos(x))/(2+exp(2*x)*sin(x))", "antiderivative", false, true, "unsupported", "skipped"},
		// Certified since the formal-generator certificate (Ferratica-cwp38; it was "unsupported").
		{"arctan of a radical", "arctan(x+sqrt(x^2+1))", "antiderivative", true, false, "proved_elementary", "verified"},
		// Certified since the skipped-answer upgrade admits a log in the integrand (it was "unsupported").
		{"log of a radical", "log(x+sqrt(x^2+1))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"asinh", "asinh(x)", "antiderivative", true, false, "proved_elementary", "verified"},
		// A root sum over a*z^4 = 1, which no exact certificate reads (Ferratica-l006o certified the
		// former example, the Chebyshev answer of 1/(1+4*x^4)^(1/4), below).
		{"pending review", "1/(x*(a+b*x^4)^(1/4))", "antiderivative", false, true, "elementary_pending_review", "*"},
		{"Chebyshev binomial with sqrt(2) in its constants", "1/(1+4*x^4)^(1/4)", "antiderivative", true, false, "proved_elementary", "verified"},
		{"non-elementary", "x^x", "non_elementary", false, false, "proved_non_elementary", ""},
		// The mixed-case log part with algebraic residues (Ferratica-klnpt): ±√(1 ± √2) on
		// y² = x² + log(x), and a genus-1 control whose residue divisor over Q[z]/(quartic) has no
		// principal multiple (algebraic/mixed_log_part_algebraic_test.go has the argument).
		{"algebraic residues, mixed log part", "(1-2*log(x))*(4*x^2+2*log(x))/((log(x)^2-2*x^4)*sqrt(x^2+log(x)))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"algebraic residues, non-torsion", "sqrt(log(x)^3-2*log(x)+x^2*(log(x)+2))/(x^2*(log(x)^2-2))", "non_elementary", false, false, "proved_non_elementary", ""},
		// Algebraic residues at the places over θ = ∞ and at the special places (±√2 over ∞ for
		// the logarithm; ±√2 over θ = 0 and ±√3 over θ = ∞ for the exponential), and a genus-1
		// control whose only residues, ∓1/√2, are over θ = ∞
		// (algebraic/mixed_outer_places_test.go has the argument).
		{"algebraic residues at infinity", "(log(x)-2)/(x*sqrt(2*log(x)^2+x))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"algebraic residues at special places", "2*(x-1)*(2*x-3*exp(x))/(x*sqrt(3*exp(2*x)+2*x^2))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"algebraic residues at infinity, non-torsion", "log(x)/(x*sqrt(2*log(x)^4+log(x)+x))", "non_elementary", false, false, "proved_non_elementary", ""},
		// Nested radicals above a logarithm or an exponential (Ferratica-6nbz4). The tower
		// Q(x)(θ)(y2)(y3), y2² = x + θ, y3² = x + y2, is re-presented as ONE curve of degree 4 over
		// the monomial θ and decided by the mixed case (polynomial/nested_tower_hook.go). The first
		// two integrands are d/dx log((y3 - x)/(y3 + x)) written as one fraction; the next two have
		// a pole at θ = 1 whose residues are not constants (Bronstein 1990, Prop. 2.9); the last has
		// a tower that is not a field, since x² + log(x) + 2x·sqrt(log(x)) = (x + sqrt(log(x)))².
		{"nested radical over a logarithm", "(x*(1+(1+1/x)/(2*sqrt(x+log(x))))-2*(x+sqrt(x+log(x))))/(sqrt(x+sqrt(x+log(x)))*(x+sqrt(x+log(x))-x^2))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"nested radical over an exponential", "(x*(1+(1+exp(x))/(2*sqrt(x+exp(x))))-2*(x+sqrt(x+exp(x))))/(sqrt(x+sqrt(x+exp(x)))*(x+sqrt(x+exp(x))-x^2))", "antiderivative", true, false, "proved_elementary", "verified"},
		{"nested radical over a logarithm, non-elementary", "1/((log(x)-1)*sqrt(x+sqrt(x+log(x))))", "non_elementary", false, false, "proved_non_elementary", ""},
		{"nested radical over an exponential, non-elementary", "1/((exp(x)-1)*sqrt(x+sqrt(x+exp(x))))", "non_elementary", false, false, "proved_non_elementary", ""},
		{"nested radical tower that is not a field", "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x", "antiderivative", true, false, "proved_elementary", "verified"},
		{"exponential of a sine, non-elementary", "exp(sin(x))", "non_elementary", false, false, "proved_non_elementary", ""},
		{"exponential of a sine times exp(2x), non-elementary", "exp(sin(x))*exp(2*x)", "non_elementary", false, false, "proved_non_elementary", ""},
		{"undecided", "x^x*(log(x^2)/2+1)", "undecided", false, false, "unsupported", ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			evalTestFlags(t)
			outputSyntaxFlag = "json"
			var runErr error
			out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{tc.expr, "x"}) })
			if runErr != nil {
				t.Fatalf("%s: %v", tc.expr, runErr)
			}
			got := decodeVerificationJSON(t, out)
			if got.Status != tc.wantStatus || got.Verified != tc.wantVerified {
				t.Errorf("status %q, verified %v; want %q, %v\n%s", got.Status, got.Verified, tc.wantStatus, tc.wantVerified, out)
			}
			if tc.wantNote != (got.Note != "") {
				t.Errorf("note %q, want a note: %v", got.Note, tc.wantNote)
			}
			// The flag and the note come from one predicate: verified exactly when an antiderivative
			// is printed without a note.
			if got.Verified != (got.Status == "antiderivative" && got.Note == "") {
				t.Errorf("verified %v disagrees with status %q and note %q", got.Verified, got.Status, got.Note)
			}
			if !semanticsValues[got.Semantics] || (tc.wantSemantics != "" && got.Semantics != tc.wantSemantics) {
				t.Errorf("semantics %q, want %q", got.Semantics, tc.wantSemantics)
			}
			switch {
			case tc.wantVerdict == "" && got.Verification != nil:
				t.Errorf("unexpected verification %+v", *got.Verification)
			case tc.wantVerdict != "" && got.Verification == nil:
				t.Errorf("no verification object, want verdict %q", tc.wantVerdict)
			case tc.wantVerdict != "" && tc.wantVerdict != "*" && got.Verification.Verdict != tc.wantVerdict:
				t.Errorf("verdict %q, want %q", got.Verification.Verdict, tc.wantVerdict)
			}
		})
	}
}

// TestIntegrateJSONVerificationMatchesTheOutcome: the three fields are read from the outcome that the
// text and the note come from, and an answer with a note is never reported verified.
func TestIntegrateJSONVerificationMatchesTheOutcome(t *testing.T) {
	for _, expr := range []string{"x*exp(x)", "log(x+sqrt(x^2+1))", "arctan(x+sqrt(x^2+1))", "1/(1+4*x^4)^(1/4)", "1/(x*(a+b*x^4)^(1/4))", "exp(x^3)", "x^x"} {
		evalTestFlags(t)
		outputSyntaxFlag = "json"
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{expr, "x"}) })
		if runErr != nil {
			t.Fatalf("%s: %v", expr, runErr)
		}
		got := decodeVerificationJSON(t, out)
		text, note, outcome, err := polynomial.IntegrateStringWithRenderModeOutcome(expr, "x", polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if got.Answer != text || got.Note != strings.TrimSpace(note) || got.Semantics != string(outcome.Semantics) {
			t.Errorf("%s: JSON (%q, %q, %q) differs from the outcome's (%q, %q, %q)", expr, got.Answer, got.Note, got.Semantics, text, note, outcome.Semantics)
		}
		verdict, hasVerdict := polynomial.OutcomeVerificationVerdict(outcome)
		if hasVerdict != (got.Verification != nil) || (hasVerdict && got.Verification.Verdict != verdict) {
			t.Errorf("%s: verification %+v, want %q (present %v)", expr, got.Verification, verdict, hasVerdict)
		}
		if got.Note != "" && got.Verified {
			t.Errorf("%s: verified with the note %q", expr, got.Note)
		}
	}
}

// TestIntegrateJSONStoppedSearchHasNoOutcome: a search stopped at --time-limit has no outcome, so
// "semantics" and "verification" are absent and "verified" is false.
func TestIntegrateJSONStoppedSearchHasNoOutcome(t *testing.T) {
	evalTestFlags(t)
	outputSyntaxFlag, timeLimitFlag = "json", time.Nanosecond
	var runErr error
	out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{"x*exp(x)", "x"}) })
	if runErr != nil {
		t.Fatalf("a stopped search is not a failure of the command: %v", runErr)
	}
	got := decodeVerificationJSON(t, out)
	if got.Status != "undecided" || got.Verified || !strings.Contains(got.Note, "time limit") {
		t.Errorf("unexpected object for a stopped search: %s", out)
	}
	for _, key := range []string{"semantics", "verification"} {
		if _, ok := got.keys[key]; ok {
			t.Errorf("a stopped search has %q: %s", key, out)
		}
	}
}

// TestIntegrateJSONErrors: a failed integration and an invalid variable both print the error object
// (status "error", "error", "verified": false, no "semantics" or "verification") and fail the command.
func TestIntegrateJSONErrors(t *testing.T) {
	cases := []struct {
		name      string
		args      []string
		wantError string
	}{
		{"integration error", []string{"x+", "x"}, "parse error"},
		{"variable that is not an identifier", []string{"x", "1x"}, `invalid variable of integration "1x"`},
		{"variable that is a constant", []string{"pi^2", "pi"}, `invalid variable of integration "pi": pi is the constant pi`},
		{"invalid variable in int(expr, var)", []string{"int(x, 1x)"}, `invalid variable of integration "1x"`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			evalTestFlags(t)
			keepSilenceFlags(t)
			outputSyntaxFlag = "json"
			integrateCmd.SilenceErrors = false
			var runErr error
			out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, tc.args) })
			if runErr == nil {
				t.Fatalf("the command succeeded: %s", out)
			}
			if !integrateCmd.SilenceErrors {
				t.Errorf("the error would be printed again after the JSON object")
			}
			got := decodeVerificationJSON(t, out)
			if got.Status != "error" || got.Verified || !strings.Contains(got.Error, tc.wantError) {
				t.Errorf("unexpected object: %s (want an error containing %q)", out, tc.wantError)
			}
			for _, key := range []string{"semantics", "verification"} {
				if _, ok := got.keys[key]; ok {
					t.Errorf("an error has %q: %s", key, out)
				}
			}
		})
	}
}

// TestIntegrateInvalidVariableText: without --output json an invalid variable is an argument error
// that names the variable, and nothing is printed on standard output.
func TestIntegrateInvalidVariableText(t *testing.T) {
	for _, args := range [][]string{{"e^2", "e"}, {"pi^2", "pi"}, {"i^2", "i"}, {"I^2", "I"}, {"π^2", "π"}, {"x", "1x"}, {"x", ""}, {"x", " x"}, {"x", "x y"}, {"x", "x+1"}} {
		evalTestFlags(t)
		keepSilenceFlags(t)
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, args) })
		if runErr == nil || !strings.Contains(runErr.Error(), "invalid variable of integration "+strconv.Quote(args[1])) {
			t.Errorf("integrate %q %q: error %v, want one naming the variable", args[0], args[1], runErr)
		}
		if out != "" {
			t.Errorf("integrate %q %q printed %q", args[0], args[1], out)
		}
	}
}
