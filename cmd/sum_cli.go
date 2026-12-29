package cmd

import (
	"errors"
	"fmt"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// recurrenceJSON holds the fields of sum and rsolve that no other command has.
type recurrenceJSON struct {
	// Recurrence is a proved recurrence for a definite sum F(n) without a closed form here, whose status is "unsupported", and
	// RecurrenceCondition says for which n it holds. NoClosedForm is true when it is proved that no linear combination of hypergeometric terms is
	// the sum.
	Recurrence          string `json:"recurrence,omitempty"`
	RecurrenceLaTeX     string `json:"recurrence_latex,omitempty"`
	RecurrenceCondition string `json:"recurrence_condition,omitempty"`
	NoClosedForm        bool   `json:"no_closed_form,omitempty"`
	// Exceptions are the values at the smaller indices for which the result does not hold: "n = 0: 1".
	Exceptions []string `json:"exceptions,omitempty"`
}

const sumLongHelp = `The sum of the expression for k from lo to hi, both inclusive. hi may be oo.

The summand is a sum of hypergeometric terms in k: products of rational functions of k, powers
c^k of a constant or a parameter, factorial(a*k + b) and binomial(a*k + b, g*k + d), with integers
a, b, g, d. Each class of similar terms is summed by Gosper's algorithm, which finds the closed
form whenever one of that kind exists. Write factorial(k), not k!.
The value is S(hi + 1) - S(lo) for an antidifference S, so hi = lo - 1 gives the empty sum 0. For
a rational summand an upper limit below that follows the convention
sum(lo..hi) = -sum(hi+1..lo-1): sum "k" k 5 3 is -4.

A sum of products of binomials, factorials and powers whose limits hold one symbol, such as k = 0..n, is also
summed when no antidifference exists: Zeilberger's algorithm finds a recurrence in n, which is proved for the
range, and the recurrence is solved:
  ferratica sum "binomial(n,k)^2" k 0 n           binomial(2*n,n) for n >= 0
  ferratica sum "(-1)^k*binomial(n,k)" k 0 n      0 for n >= 1; "exceptions" lists "n = 0: 1"
Without a closed form the status is "unsupported", and JSON gives the recurrence of the sum F(n) in "recurrence", the n
for which it holds in "recurrence_condition", and "no_closed_form": true when it is proved that no combination of
hypergeometric terms is the sum:
  ferratica sum "binomial(n,k)^3" k 0 n --output json

Rational terms without a rational antidifference give digamma and polygamma functions: sum "1/k" k 1 n is the harmonic
number digamma(n+1) + EulerGamma. harmonic(k) is read in a summand. Sums of sin and cos of a multiple of k, also
times c^k, are summed too:
  ferratica sum "cos(k*x)" k 0 n
  ferratica sum "harmonic(k)" k 1 n

A result that holds only for some values of the parameters is followed by a second line with the
conditions, and JSON lists them in "conditions" ("r != 1", "abs(r) < 1"); the field is absent when
there are none. Symbols in the limits stand for integers.

For hi = oo the result is the limit of the partial sums, and JSON adds "convergence":
  convergent   the result is the value of the series
  divergent    the partial sums tend to infinity; the result is oo or -oo
  oscillating  the partial sums have no limit; the result is undefined
A divergent series is never given a finite value. A series whose convergence cannot be
established, or that converges to a value with no closed form here, is declined ("unsupported").
The zeta values are known: sum "1/k^2" k 1 oo is pi^2/6, and sum "1/k^3" k 1 oo is zeta(3). A rational summand
with rational poles or quadratic factors gives pi, log, coth or tanh where such a value exists, also times (-1)^k:
  ferratica sum "1/(k^2+1)" k 1 oo
  ferratica sum "cos(k*x)/k^2" k 1 oo             for 0 <= x <= 2*pi
  ferratica sum "x^k/k^2" k 1 oo                  polylog(2, x) for abs(x) <= 1
Known, too, are the power series of exp, sinh,
cosh, sin, cos, log(1-x), arctanh and arctan, and those with binomial(2*k,k) or its inverse, times a
polynomial or over linear factors of k; with a symbol, "conditions" gives the radius of convergence:
  ferratica sum "x^k/factorial(k)" k 0 oo         exp(x)
  ferratica sum "x^k/k" k 1 oo                    -log(1-x) for abs(x) < 1
  ferratica sum "1/factorial(k)" k 0 oo           e

With integer limits and no closed form, the terms are added one by one: up to 5000 when they are
rational numbers, and up to 100 of any other kind.
  ferratica sum "sin(n*x)/n" n 1 3
  ferratica sum "k^2" k 1 n
  ferratica sum "a*r^k" k 0 n
  ferratica sum "9*(1/10)^k" k 1 oo
  ferratica sum "k*factorial(k)" k 1 n
  ferratica sum "r^k" k 0 oo --output json` + entryByEntryHelp + `
"convergence" is then that of the first entry that does not converge.
  ferratica sum "[k,k^2]" k 1 3
  [6, 14]`

// runSum is the sum command. The text output is the result, then a note when the result needs
// one: the conditions it holds under, or what a divergent series does.
func runSum(cmd *cobra.Command, args []string, out *algebraJSON) error {
	bounds := make([]string, 0, 2)
	for _, b := range args[2:4] {
		if !sumIsInfinite(b) {
			bounds = append(bounds, b)
		}
	}
	if err := errors.Join(needExpr(args[0]), needExpr(bounds...), needVar(args[1])); err != nil {
		return errAlgebraInput{err}
	}
	rep, err := polynomial.SumClosedFormString(args[0], args[1], args[2], args[3])
	var declined *polynomial.SumDeclinedError
	if errors.As(err, &declined) {
		out.recurrenceJSON = &recurrenceJSON{Recurrence: declined.Recurrence, NoClosedForm: declined.NoClosedForm,
			RecurrenceCondition: fmt.Sprintf("%s >= %d", declined.Variable, declined.From)}
		out.RecurrenceLaTeX, _ = polynomial.ConditionLaTeX(declined.Recurrence)
		return fmt.Errorf("%w: %s for %s", err, declined.Recurrence, out.RecurrenceCondition)
	}
	if err != nil {
		return err
	}
	if rep.Conditions, err = polynomial.OpenConditions(rep.Conditions); err != nil {
		return err
	}
	out.Result, out.Convergence = rep.Result, rep.Convergence
	var note string
	if len(rep.Conditions) > 0 {
		out.Conditions = rep.Conditions
		note = "Note: this holds for " + strings.Join(rep.Conditions, " and ") + "."
	}
	if len(rep.Exceptions) > 0 {
		out.recurrenceJSON = &recurrenceJSON{Exceptions: rep.Exceptions}
		note += "\nNote: other values: " + strings.Join(rep.Exceptions, ", ") + "."
	}
	switch rep.Convergence {
	case polynomial.SumDivergent:
		note = "Note: the series diverges; its partial sums tend to " + rep.Result + "."
	case polynomial.SumOscillating:
		note = "Note: the series diverges; its partial sums have no limit."
	}
	if note != "" {
		out.Text = rep.Result + "\n" + strings.TrimPrefix(note, "\n")
	}
	return nil
}

// sumIsInfinite reports whether a limit of summation is written as an infinity, which is not an
// expression the parser reads.
func sumIsInfinite(bound string) bool {
	switch strings.TrimLeft(strings.ToLower(strings.TrimSpace(bound)), "+-") {
	case "oo", "inf", "infinity", "∞":
		return true
	}
	return false
}
