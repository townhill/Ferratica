package cmd

// `integrate --eval-points FILE` and `--output json`: numeric values of the antiderivative at given
// points, computed from the answer by the repo's own 256-bit evaluator (polynomial.AnswerEvaluator).

import (
	"encoding/json"
	"fmt"
	"os"
	"runtime/debug"
	"strconv"
	"strings"

	"ferratica/polynomial"
)

// evalValueDigits is the number of significant decimal digits printed for each part of a value.
const evalValueDigits = 25

// integrateJSON is the object `integrate --output json` prints.
type integrateJSON struct {
	Input    string `json:"input"`
	Variable string `json:"variable"`
	// Assumptions are those of --assume, as the engine read them; absent for none.
	Assumptions []string `json:"assumptions,omitempty"`
	// Status is "antiderivative", "non_elementary", "undecided", or "error". It is "non_elementary"
	// exactly when Semantics is a proof, proved_non_elementary or certified_abelian_integral
	// (outcomeStatus); an integral with no answer and no proof is "undecided". For a function by cases
	// it may be "unsupported", with the reason in Error (polynomial.ErrCasesDeclined).
	Status string `json:"status"`
	Answer string `json:"answer"`
	// AnswerLaTeX is Answer typeset in LaTeX: the antiderivative alone, without `\int ... =` and without
	// `$` delimiters, rendered from the same answer text by polynomial.AnswerLaTeX: the notation of the
	// algebra subcommands' *_latex fields, and the form of the `--output latex` equation where that
	// notation declines. Present exactly when Status is "antiderivative".
	AnswerLaTeX string `json:"answer_latex,omitempty"`
	Note        string `json:"note"`
	// StoppedAtTimeLimit is true exactly when the search was stopped at --time-limit. Status is then
	// "undecided", as for a search that ran to its end without a verdict (false there): the flag is how
	// a reader tells the two apart without matching the note's text.
	StoppedAtTimeLimit bool `json:"stopped_at_time_limit"`
	// Verified is true exactly when Status is "antiderivative" and the text output prints no unverified
	// note for the answer (polynomial.AnswerVerified, the predicate behind the note); false otherwise.
	Verified bool `json:"verified"`
	// Semantics is the outcome's polynomial.IntegrationSemanticStatus, as the integrator set it. It is
	// absent when there is no outcome: a search stopped at --time-limit, or an error.
	Semantics string `json:"semantics,omitempty"`
	// Verification is the verdict of the outcome's verification record; absent when it has none.
	Verification *verificationJSON `json:"verification,omitempty"`
	// Residuals are the outcome's residual integrals, the part of the integrand left unintegrated,
	// reported when Semantics is partial_residual; absent otherwise, and when the outcome records none.
	Residuals []residualJSON `json:"residuals,omitempty"`
	// Values has one entry per point of --eval-points, in order; absent without that flag.
	Values         []evalValueJSON `json:"values,omitempty"`
	Error          string          `json:"error,omitempty"`
	ElapsedSeconds float64         `json:"elapsed_seconds"`
	Version        string          `json:"version"`
}

// verificationJSON is the "verification" object: the verdict of the answer's verification record, in
// the string form of polynomial.VerificationVerdict (verified, refuted, inconclusive, skipped,
// route-recomputation, pending-review, instantiated, numerically-consistent). It says how the answer
// was checked, not which route produced it: the certificate's Method names the route, so it is not
// reported.
type verificationJSON struct {
	Verdict string `json:"verdict"`
}

// residualJSON is one residual integral of a partial result (polynomial.IntegrationResidual): the
// integrand left over, in the engine's own notation, the variable, and why it was left.
type residualJSON struct {
	Integrand string `json:"integrand"`
	Variable  string `json:"variable"`
	Reason    string `json:"reason,omitempty"`
}

// reportOutcome sets the fields of out that describe the outcome its answer was computed from:
// verified, semantics, verification and residuals. Every value is read from the outcome, nothing is computed
// again. Call it after Status is set. A nil outcome (a search stopped at --time-limit) leaves verified
// false and the other two absent.
func (out *integrateJSON) reportOutcome(outcome *polynomial.IntegrationOutcome) {
	out.Verified = out.Status == "antiderivative" && polynomial.AnswerVerified(outcome)
	if outcome == nil {
		return
	}
	out.Semantics = string(outcome.Semantics)
	if outcome.Semantics == polynomial.IntegrationSemanticPartialResidual {
		for _, r := range outcome.Residuals {
			out.Residuals = append(out.Residuals, residualJSON{Integrand: r.Expr, Variable: r.Variable, Reason: r.Reason})
		}
	}
	if verdict, ok := polynomial.OutcomeVerificationVerdict(outcome); ok {
		out.Verification = &verificationJSON{Verdict: verdict}
	}
}

// evalValueJSON is a value {"re", "im"} or an {"error"}.
type evalValueJSON struct {
	Re    string `json:"re,omitempty"`
	Im    string `json:"im,omitempty"`
	Error string `json:"error,omitempty"`
}

// outcomeStatus is the "status" of --output json. "non_elementary" is a verdict, so it is taken from
// what the integrator established and never from the text alone: an integral without an answer is
// "non_elementary" only when the outcome's semantics is a proof (proved_non_elementary, or
// certified_abelian_integral, whose certificate proves the same), and "undecided" otherwise. That
// includes a partial_residual outcome and a search stopped at --time-limit, which has no outcome.
func outcomeStatus(answer string, outcome *polynomial.IntegrationOutcome) string {
	status := integrationStatus(answer)
	if status != "non_elementary" {
		return status
	}
	if outcome != nil {
		switch outcome.Semantics {
		case polynomial.IntegrationSemanticProvedNonElementary, polynomial.IntegrationSemanticCertifiedAbelianIntegral:
			return status
		}
	}
	return "undecided"
}

// integrationStatus classifies the printed text as the RUBI harness does.
func integrationStatus(answer string) string {
	switch {
	case strings.Contains(answer, polynomial.UndecidedIntegralText):
		return "undecided"
	case polynomial.IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "Non-elementary"):
		return "non_elementary"
	}
	return "antiderivative"
}

// readEvalPoints reads a JSON list of points. A point is an object from symbol name to a number: a
// [re, im] pair, a bare real number, or either with its parts written as strings.
func readEvalPoints(path string) ([]map[string]complex128, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("--eval-points: %w", err)
	}
	var raw []map[string]json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil {
		return nil, fmt.Errorf("--eval-points: %s is not a JSON list of points: %w", path, err)
	}
	points := make([]map[string]complex128, len(raw))
	for i, entry := range raw {
		points[i] = make(map[string]complex128, len(entry))
		for name, value := range entry {
			z, err := parseEvalNumber(value)
			if err != nil {
				return nil, fmt.Errorf("--eval-points: point %d, %q: %w", i, name, err)
			}
			points[i][name] = z
		}
	}
	return points, nil
}

func parseEvalNumber(value json.RawMessage) (complex128, error) {
	part := func(raw json.RawMessage) (float64, error) {
		var f float64
		if err := json.Unmarshal(raw, &f); err == nil {
			return f, nil
		}
		var s string
		if err := json.Unmarshal(raw, &s); err != nil {
			return 0, fmt.Errorf("%s is not a number", string(raw))
		}
		return strconv.ParseFloat(strings.TrimSpace(s), 64)
	}
	var pair []json.RawMessage
	if err := json.Unmarshal(value, &pair); err == nil {
		if len(pair) != 2 {
			return 0, fmt.Errorf("a complex number is a [re, im] pair")
		}
		re, err := part(pair[0])
		if err != nil {
			return 0, err
		}
		im, err := part(pair[1])
		if err != nil {
			return 0, err
		}
		return complex(re, im), nil
	}
	re, err := part(value)
	return complex(re, 0), err
}

// evalAnswerAt evaluates the answer at every point. An answer that is not an expression (a verdict, or a
// text the evaluator cannot read) gives that reason at every point.
func evalAnswerAt(answer, variable string, points []map[string]complex128) []evalValueJSON {
	out := make([]evalValueJSON, len(points))
	fail := func(reason string) []evalValueJSON {
		for i := range out {
			out[i] = evalValueJSON{Error: reason}
		}
		return out
	}
	if integrationStatus(answer) != "antiderivative" {
		return fail("no antiderivative")
	}
	evaluator, err := polynomial.NewAnswerEvaluator(answer, variable)
	if err != nil {
		return fail(err.Error())
	}
	evaluator.EvaluateSteps()
	for i, point := range points {
		v := evaluator.Eval(point)
		if v.Err != "" {
			out[i] = evalValueJSON{Error: v.Err}
			continue
		}
		out[i] = evalValueJSON{
			Re: polynomial.FormatAnswerValue(v.Re, evalValueDigits),
			Im: polynomial.FormatAnswerValue(v.Im, evalValueDigits),
		}
	}
	return out
}

// releaseVersion is set at link time by release builds (GoReleaser passes
// -ldflags "-X <module>/cmd.releaseVersion=v1.2.3"). It is empty otherwise.
var releaseVersion string

// buildVersion is the version a release build was stamped with, else the release tag when the binary was
// built from one, else the git revision recorded by the Go toolchain (with "+dirty" for a modified tree),
// else "unknown".
func buildVersion() string {
	if releaseVersion != "" {
		return releaseVersion
	}
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return "unknown"
	}
	if v := info.Main.Version; v != "" && v != "(devel)" && !strings.HasPrefix(v, "v0.0.0-") {
		return v
	}
	revision, dirty := "", false
	for _, s := range info.Settings {
		switch s.Key {
		case "vcs.revision":
			revision = s.Value
		case "vcs.modified":
			dirty = s.Value == "true"
		}
	}
	if revision == "" {
		if v := info.Main.Version; v != "" {
			return v
		}
		return "unknown"
	}
	if dirty {
		revision += "+dirty"
	}
	return revision
}

func newStdoutJSONEncoder() *json.Encoder {
	enc := json.NewEncoder(os.Stdout)
	enc.SetEscapeHTML(false)
	return enc
}

func printIntegrateJSON(out integrateJSON) error {
	return newStdoutJSONEncoder().Encode(out)
}
