package cmd

// `integrate --eval-points FILE` and `--output json`: numeric values of the antiderivative at given
// points, computed from the answer by the repo's own evaluator (polynomial.DigitsEvaluator).

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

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
	// (outcomeStatus); an integral with no answer and no proof is "undecided". For a function by cases,
	// with a step or with a Bessel function it may be "unsupported", with the reason in Error (integrationDeclined).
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
	// Route names what produced the answer: the engine, its method and, where it gives one, its reason. It
	// is the outcome's certificate; absent when there is none.
	Route *polynomial.RouteJSON `json:"route,omitempty"`
	// Steps is the derivation, with --steps only (polynomial.StepsAsJSON).
	Steps *polynomial.StepsJSON `json:"steps,omitempty"`
	// Residuals are the outcome's residual integrals, the part of the integrand left unintegrated,
	// reported when Semantics is partial_residual; absent otherwise, and when the outcome records none.
	Residuals []residualJSON `json:"residuals,omitempty"`
	// Values has one entry per point of --eval-points, in order; absent without that flag.
	Values []evalAnswerJSON `json:"values,omitempty"`
	// Conditions are what the calculation of lists in the integrand needed, "a != 0", and what an answer with
	// Bessel functions needs, "k != 0" for the integral of x*besselj(0,k*x), and ConditionsLaTeX
	// the same typeset; absent for none.
	Conditions      []string `json:"conditions,omitempty"`
	ConditionsLaTeX []string `json:"conditions_latex,omitempty"`
	Error           string   `json:"error,omitempty"`
	ElapsedSeconds  float64  `json:"elapsed_seconds"`
	Version         string   `json:"version"`
}

// verificationJSON is the "verification" object: the verdict of the answer's verification record, in
// the string form of polynomial.VerificationVerdict (verified, refuted, inconclusive, skipped,
// route-recomputation, pending-review, instantiated, numerically-consistent). It says how the answer
// was checked, not which route produced it, which is "route".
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
// verified, semantics, route, verification and residuals. Every value is read from the outcome, nothing is computed
// again. Call it after Status is set. A nil outcome (a search stopped at --time-limit) leaves verified
// false and the others absent.
func (out *integrateJSON) reportOutcome(outcome *polynomial.IntegrationOutcome) {
	out.Verified = out.Status == "antiderivative" && polynomial.AnswerVerified(outcome)
	if outcome == nil {
		return
	}
	out.Semantics = string(outcome.Semantics)
	out.Route = polynomial.OutcomeRoute(outcome)
	if out.Status == "antiderivative" {
		out.addConditions(polynomial.AnswerConditions(outcome)) // the answer divides by these
	}
	if outcome.Semantics == polynomial.IntegrationSemanticPartialResidual {
		for _, r := range outcome.Residuals {
			out.Residuals = append(out.Residuals, residualJSON{Integrand: r.Expr, Variable: r.Variable, Reason: r.Reason})
		}
	}
	if verdict, ok := polynomial.OutcomeVerificationVerdict(outcome); ok {
		out.Verification = &verificationJSON{Verdict: verdict}
	}
}

// addConditions adds conditions that are not there yet.
func (out *integrateJSON) addConditions(more []string) {
	if len(more) == 0 {
		return
	}
	out.Conditions = withConditions(out.Conditions, more)
	out.ConditionsLaTeX, _ = latexStrings(out.Conditions, polynomial.ConditionLaTeX)
}

func withConditions(conditions, more []string) []string {
	conditions = slices.Clone(conditions)
	for _, c := range more {
		if !slices.Contains(conditions, c) {
			conditions = append(conditions, c)
		}
	}
	return conditions
}

// evalValueJSON is a value {"re", "im"} or an {"error"}, for the commands that do not count certain digits.
type evalValueJSON struct {
	Re    string `json:"re,omitempty"`
	Im    string `json:"im,omitempty"`
	Error string `json:"error,omitempty"`
}

// evalAnswerJSON is a value of evalf or integrate: {"re", "im", "digits"}, {"list": [value, ...]} for a list (a matrix
// is a list of lists), or {"error"}.
type evalAnswerJSON struct {
	Re string `json:"re,omitempty"`
	Im string `json:"im,omitempty"`
	// Digits is how many of the printed digits are certain, for both parts; a part "0.0" that is exactly 0 does not
	// count. 0 says that nothing bounds the error.
	Digits *int              `json:"digits,omitempty"`
	List   *[]evalAnswerJSON `json:"list,omitempty"`
	Error  string            `json:"error,omitempty"`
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

// evalPoint is one point of --eval-points: a number for each symbol, or what is wrong with it.
type evalPoint struct {
	at  map[string]polynomial.Coordinate
	err string
}

// readEvalPoints reads a JSON list of points. A point is an object from symbol name to a number: a
// [re, im] pair, a bare real number, or either with its parts written as strings. A bare number is the float64
// nearest to it, a string the exact number that it writes: "0.1", "1/3" or "sqrt(2)*pi".
func readEvalPoints(path string) ([]evalPoint, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("--eval-points: %w", err)
	}
	var raw []map[string]json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil {
		return nil, fmt.Errorf("--eval-points: %s is not a JSON list of points: %w", path, err)
	}
	points := make([]evalPoint, len(raw))
	for i, entry := range raw {
		points[i].at = make(map[string]polynomial.Coordinate, len(entry))
		for name, value := range entry {
			z, err := parseEvalNumber(value)
			if errors.Is(err, polynomial.ErrNotFinite) {
				points[i].err = fmt.Sprintf("the coordinate %s is not finite", name)
				continue
			}
			if err != nil {
				return nil, fmt.Errorf("--eval-points: point %d, %q: %w", i, name, err)
			}
			points[i].at[name] = z
		}
	}
	return points, nil
}

func parseEvalNumber(value json.RawMessage) (polynomial.Coordinate, error) {
	parts := []json.RawMessage{value}
	var pair []json.RawMessage
	if err := json.Unmarshal(value, &pair); err == nil {
		if len(pair) != 2 {
			return polynomial.Coordinate{}, fmt.Errorf("a complex number is a [re, im] pair")
		}
		parts = pair
	}
	var floats [2]float64
	texts := [2]string{"0", "0"}
	written := false
	for i, part := range parts {
		if err := json.Unmarshal(part, &floats[i]); err == nil {
			// the shortest decimal that has this float64 is not the float64 itself
			texts[i] = new(big.Rat).SetFloat64(floats[i]).RatString()
			continue
		}
		written = true
		if err := json.Unmarshal(part, &texts[i]); err != nil {
			return polynomial.Coordinate{}, fmt.Errorf("%s is not a number", string(part))
		}
	}
	if !written {
		return polynomial.FloatCoordinate(complex(floats[0], floats[1]))
	}
	return polynomial.ReadCoordinate(texts[0], texts[1])
}

// evalAnswerAt evaluates the answer at every point, to so many digits. An answer that is not an expression (a verdict,
// or a text the evaluator cannot read) gives that reason at every point.
func evalAnswerAt(answer, variable string, points []evalPoint, digits int) []evalAnswerJSON {
	values, _ := newEvalEntry(answer, variable).evaluateAll(points, digits)
	return values
}

// evalEntry is an expression to evaluate, or a list of them.
type evalEntry struct {
	evaluator *polynomial.DigitsEvaluator
	err       error
	list      []evalEntry
	isList    bool
	lists     *listNeeds // what operations on lists needed (evalf_lists.go)
}

func newEvalEntry(expr, variable string) evalEntry {
	if integrationStatus(expr) != "antiderivative" {
		return evalEntry{err: errors.New("no antiderivative")}
	}
	if strings.HasPrefix(strings.TrimSpace(expr), "[") {
		if entries, isList := polynomial.ListEntriesString(expr); isList {
			out := evalEntry{isList: true, list: make([]evalEntry, len(entries))}
			for i, entry := range entries {
				out.list[i] = newEvalEntry(entry, variable)
			}
			return out
		}
	}
	evaluator, err := polynomial.NewDigitsEvaluator(expr, variable)
	return evalEntry{evaluator: evaluator, err: err}
}

// evalTally counts the values of an evaluation by what became of them, with the first reason of each kind of failure.
type evalTally struct {
	found, undefined, declined, unreadable int
	declinedFor, unreadableFor             string
}

func (e evalEntry) evaluateAll(points []evalPoint, digits int) ([]evalAnswerJSON, evalTally) {
	out := make([]evalAnswerJSON, len(points))
	tallies := make([]evalTally, len(points))
	var next atomic.Int64
	var wg sync.WaitGroup
	for range min(runtime.GOMAXPROCS(0), len(points)) {
		wg.Go(func() {
			for i := int(next.Add(1)) - 1; i < len(points); i = int(next.Add(1)) - 1 {
				out[i] = e.evaluate(points[i], digits, &tallies[i])
			}
		})
	}
	wg.Wait()
	var tally evalTally
	for _, t := range tallies {
		if tally.declined == 0 {
			tally.declinedFor = t.declinedFor
		}
		if tally.unreadable == 0 {
			tally.unreadableFor = t.unreadableFor
		}
		tally.found += t.found
		tally.undefined += t.undefined
		tally.declined += t.declined
		tally.unreadable += t.unreadable
	}
	return out, tally
}

func (e evalEntry) evaluate(point evalPoint, digits int, tally *evalTally) evalAnswerJSON {
	unreadable := func(reason string) evalAnswerJSON {
		if tally.unreadable++; tally.unreadable == 1 {
			tally.unreadableFor = reason
		}
		return evalAnswerJSON{Error: reason}
	}
	declined := func(reason string) evalAnswerJSON {
		if tally.declined++; tally.declined == 1 {
			tally.declinedFor = reason
		}
		return evalAnswerJSON{Error: reason}
	}
	if e.lists != nil && point.err == "" {
		if value, done := e.lists.check(point, digits, tally, unreadable, declined); done {
			return value
		}
	}
	switch {
	case e.isList:
		values := make([]evalAnswerJSON, len(e.list))
		for i, entry := range e.list {
			values[i] = entry.evaluate(point, digits, tally)
		}
		return evalAnswerJSON{List: &values}
	case errors.Is(e.err, polynomial.ErrNotAnExpression):
		return unreadable(e.err.Error())
	case e.err != nil:
		return declined(e.err.Error())
	case point.err != "":
		return unreadable(point.err)
	}
	v := e.evaluator.Eval(point.at, digits)
	switch v.Kind {
	case polynomial.ValueUnbound:
		return unreadable(v.Err)
	case polynomial.ValueUndefined:
		tally.undefined++
		return evalAnswerJSON{Error: v.Err}
	case polynomial.ValueUnsupported:
		return declined(v.Err)
	}
	tally.found++
	return evalAnswerJSON{Re: v.Re, Im: v.Im, Digits: &v.Digits}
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
