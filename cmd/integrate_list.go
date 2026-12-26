package cmd

import (
	"errors"
	"fmt"
	"strings"
	"time"

	"ferratica/polynomial"
)

// integrate on a list: each entry is integrated, and the answer is the list of the antiderivatives.

// errEntryWithoutAnswer ends the integration of a list at an entry without an antiderivative.
var errEntryWithoutAnswer = errors.New("no antiderivative")

// calculateIntegrand calculates the operations on lists in an integrand. conditions are what that needs.
func calculateIntegrand(integrand string) (text string, conditions []string, err error) {
	value, err := polynomial.CalculateListsString(integrand)
	if err != nil {
		return "", nil, errListDeclined{err}
	}
	if value == nil {
		return integrand, nil, nil
	}
	return value.Text, value.Conditions, nil
}

// answerLaTeX is polynomial.AnswerLaTeX, with a matrix as a bmatrix.
func answerLaTeX(text string) string {
	if rows, ok := latexRows(matrixRows(text), polynomial.ResultLaTeX); ok {
		if latex, ok := polynomial.LaTeXMatrix(rows); ok {
			return latex
		}
	}
	return polynomial.AnswerLaTeX(text)
}

func isListText(expr string) bool {
	_, ok := polynomial.ListEntriesString(expr)
	return ok
}

// integrateList integrates every entry of a list within the time limit, which holds for all of them
// together, and fills status, answer, note and the fields of reportOutcome:
//
//	status      "antiderivative" when every entry has one. Otherwise that of the first entry without one,
//	            whose text, semantics and residuals are reported, and the note names it. That is right for
//	            each verdict: a list with an entry that has no elementary antiderivative has none
//	verified    true when every entry is
//	semantics, verification
//	            those of the first entry that is not verified, else of the first that is not
//	            proved_elementary, else of the first
//
// An error names the entry.
func (out *integrateJSON) integrateList(list string, limit time.Duration, integrate func(entry string) timedAnswer) error {
	started := time.Now()
	var entries []integrateJSON
	var notes []string // of the entries that have one
	last := ""         // the note of the last entry
	answer, err := overListEntries(list, func(entry string) (string, error) {
		left := limit
		if limit > 0 {
			left = max(limit-time.Since(started), time.Nanosecond)
		}
		a := outcomeWithinTimeLimit(left, func() timedAnswer { return integrate(entry) })
		if a.err != nil {
			return "", a.err
		}
		if a.stopped {
			a.note = timeLimitNote(limit)
		}
		one := integrateJSON{Status: outcomeStatus(a.text, a.outcome), Answer: a.text, StoppedAtTimeLimit: a.stopped}
		one.reportOutcome(a.outcome)
		entries = append(entries, one)
		if last = strings.TrimPrefix(strings.TrimSpace(a.note), "Note: "); last != "" {
			notes = append(notes, fmt.Sprintf("Note: entry %d: %s", len(entries), last))
		}
		if one.Status != "antiderivative" {
			return "", errEntryWithoutAnswer
		}
		return a.text, nil
	})
	if errors.Is(err, errEntryWithoutAnswer) {
		failed := entries[len(entries)-1]
		out.Status, out.Answer, out.StoppedAtTimeLimit = failed.Status, failed.Answer, failed.StoppedAtTimeLimit
		if out.Status == "undecided" {
			out.Answer = polynomial.UndecidedIntegralText
		}
		out.Semantics, out.Verification, out.Residuals = failed.Semantics, failed.Verification, failed.Residuals
		out.Note = strings.TrimSpace("Note: " + strings.TrimSuffix(err.Error(), ": "+errEntryWithoutAnswer.Error()) + " is the first without an antiderivative. " + last)
		return nil
	}
	if err != nil {
		return err
	}
	out.Status, out.Answer, out.Note, out.Verified = "antiderivative", answer, strings.Join(notes, " "), true
	shown := -1
	for i, one := range entries {
		out.Residuals = append(out.Residuals, one.Residuals...)
		out.addConditions(one.Conditions)
		if !one.Verified && out.Verified {
			out.Verified, shown = false, i
		}
	}
	for i, one := range entries {
		if shown < 0 && one.Semantics != string(polynomial.IntegrationSemanticProvedElementary) {
			shown = i
		}
	}
	if len(entries) > 0 {
		out.Semantics, out.Verification = entries[max(shown, 0)].Semantics, entries[max(shown, 0)].Verification
	}
	return nil
}
