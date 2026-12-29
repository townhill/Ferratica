package cmd

import (
	"errors"
	"fmt"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The defint subcommand: a definite integral, with the way its value was established.
//
// A value is printed only when the engine has established it (polynomial.DefiniteIntegrateReport),
// and "divergent" only when a one-sided limit of the antiderivative shows it. Everything else is
// status "unsupported" with the reason: declining is not a statement about the integral.

func init() {
	c := newAlgebraCommand("defint [expression] [x] [a] [b]", "Definite integral of an expression between two bounds",
		`The bounds are expressions: numbers, constants such as pi/2, symbols, or oo and -oo. A bound
that starts with a minus sign goes after "--", like every negative argument:
  ferratica defint "x^2" x 0 1 --output json
  ferratica defint "abs(x)" x --output json -- -1 2
  ferratica defint "x*exp(-x^2)" x 0 oo
  ferratica defint "1/(x+y)" y 1 2

The integral is F(b) - F(a) for an antiderivative F, taken over the pieces between the points where
the integrand or F is not continuous. Those are the zeros of a few quantities read off both: what
they divide by, the arguments of log, the radicands, the cosine for tan and sec, the sine for cot
and csc, 1 - u and 1 + u for arcsin, arccos and arctanh of u, the argument of abs, sign, Ei, Ci,
Chi, coth and csch. exp, sin, cos, sinh, cosh, tanh, sech, arctan, arcsinh, erf, erfi, FresnelS,
FresnelC, Si and Shi of a real argument are continuous. At such a point, and at an infinite bound,
F(b) and F(a) are one-sided limits.
Where the zeros cannot be located, or a function is not among these, the integral is declined, with
status "unsupported" and the reason in "error". So it is without an antiderivative. A declined
integral may converge or diverge: nothing is said about it.

An improper integral has a bound at infinity or an integrand that is not bounded. When one of the
limits is infinite or does not exist, the integral is divergent: status is "ok" and the result is
oo, -oo, or undefined when it tends to neither. A singularity inside the interval gives a divergent
integral, never a principal value: defint "1/x" x -- -1 1 is undefined.

A symbol other than the variable stands for a real number. A value that holds only for some values
of the symbols comes with the conditions, on a second line and in "conditions". They are
sufficient: the integral may have the same value or another one outside them. Where the sign of a
symbol matters, one answer is given: a real value before one with i, and usually the one for
positive symbols.

Beside the common fields, --output json has:
  result          the exact value, in the input syntax; oo, -oo or undefined for a divergent
                  integral.
  conditions      relations between the symbols under which the value holds ("x > -1",
                  "y != 0"). Absent when none is needed.
  convergence     "convergent" or "divergent" for an improper integral. Absent for a proper one.
  value           its numeric value {"re": "...", "im": "..."} with 25 significant digits, in the
                  256-bit arithmetic and principal branches of evalf. Absent when the result has a
                  free symbol or a function evalf does not evaluate, and for a divergent integral.
  antiderivative  the antiderivative the value was computed from. Absent for the method
                  curated_family, and when the pieces of the interval have different ones.
  method          how the value was established:
                    curated_family      the integrand and bounds matched a definite-integral
                                        family of the exact library.
                    ftc                 F(b) - F(a), after the structural rules found no possible
                                        singularity of the integrand and no possible discontinuity
                                        of the antiderivative F on the interval. The value was
                                        also compared with a numerical quadrature, which can only
                                        reject it.
                    ftc_jump_corrected  F may jump inside the interval; every jump was located
                                        and subtracted with one-sided limits, and the value agreed
                                        with a numerical quadrature.
                    ftc_entire          F(b) - F(a) with symbolic parameters, for an integrand and
                                        an antiderivative that are entire in the variable
                                        (polynomials, exp, sin, cos, sinh, cosh), where the
                                        formula holds for every value of the bounds.
                    ftc_limits          the pieces and one-sided limits described above, for the
                                        integrals the other methods decline. The derivative of F
                                        and the value are compared with the integrand numerically,
                                        at sample values of the symbols, which can only reject them.
                    residues            a rational function times sines and cosines over the whole line,
                                        or half of it for an even integrand, by the residues at the
                                        poles. The integrand must be bounded on the line.
                    log_sine            logarithms of sines and cosines of a linear argument, by
                                        Clausen's function.
                    reflection          half of the integral of f(x) + f(a+b-x), for an f that is
                                        continuous between the bounds.
                    cases               the sum over the parts of the interval on which one case of
                                        a function by cases holds, each by one of the methods above.
                                        The bounds must be comparable with the points where the
                                        cases change. max, min and heaviside are integrated so when
                                        nothing else applies.
                    terms               the sum of the integrals of the terms of the integrand, each
                                        by one of the methods above.
                    impulses            the integrand is linear in impulses dirac(x - p). Each one
                                        between the bounds adds the value of its factor at p; the
                                        rest is integrated by one of the methods above. An impulse
                                        at a bound is "unsupported".

--time-limit stops a computation that has not finished (20s unless given; 0 means no limit). The
integral is then "unsupported", which is not a verdict.`+entryByEntryHelp+`
The time limit holds for all of them together. "convergence" is then that of the first entry that
does not converge, "method" is present when all entries have the same, and the result is undefined
when an entry is.
  ferratica defint "[x,x^2]" x 0 1
  [1/2, 1/3]`,
		4, 4, entryByEntry(defintOp)) // entry_by_entry.go
	acceptAssumptions(c, `The value holds for the symbols that satisfy them, and "conditions" does not repeat what follows from
them. An integer n is what Fourier coefficients need:
  ferratica defint "sin(n*x)^2" x 0 pi --assume "n integer" --assume "n != 0"
  pi/2
Those about the variable of integration are not used.`,
		commandAssumptions{bound: argumentAt(1), inputs: inputAt(0, 2, 3)})
	c.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the integral (0: no limit)")
}

// defintOp is the operation of the defint subcommand.
func defintOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	if err := errors.Join(needExpr(args[0]), needVar(args[1]), needLimitPoint(args[2]), needLimitPoint(args[3])); err != nil {
		return errAlgebraInput{err}
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	report, err := withinTimeLimit(limit, func() (*polynomial.DefiniteIntegralReport, error) {
		return polynomial.DefiniteIntegrateReport(args[0], args[1], args[2], args[3])
	})
	if err != nil {
		return err
	}
	if report.Conditions, err = polynomial.OpenConditions(report.Conditions); err != nil {
		return err
	}
	reportDefinite(out, report.Value, report.Conditions, report.Convergence)
	out.Antiderivative = report.Antiderivative
	out.Method = string(report.Method)
	if value, ok := defintNumericValue(out.Result); ok {
		out.Value = value
	}
	return nil
}

// reportDefinite fills the fields that the definite integrals share. The text output is the result,
// then a note when the result needs one.
func reportDefinite(out *algebraJSON, value string, conditions []string, convergence string) {
	out.Result, out.Convergence = polynomial.TidyDisplayString(value), convergence
	if len(conditions) > 0 {
		out.Conditions = conditions
	}
	if note := definiteNote(out.Result, conditions, convergence); note != "" {
		out.Text = out.Result + note
	}
}

// definiteNote is what follows the value of a definite integral in text output: the conditions it
// holds under, and that a divergent integral diverges. It is empty when there is nothing to say.
func definiteNote(result string, conditions []string, convergence string) string {
	note := ""
	if convergence == polynomial.DefiniteDivergent {
		note += "\nNote: the integral diverges"
		if result == "undefined" {
			note += ", and not to oo or -oo"
		}
		note += "."
	}
	if len(conditions) > 0 {
		note += "\nNote: this holds for " + strings.Join(conditions, " and ") + "."
	}
	return note
}

// defintNumericValue is the numeric value of an exact result, in the form evalf prints. ok is
// false when the result is not a number the evaluator computes: it has a free symbol, or a
// function outside the evaluator.
func defintNumericValue(result string) (evalValueJSON, bool) {
	evaluator, err := polynomial.NewAnswerEvaluator(result, "")
	if err != nil {
		return evalValueJSON{}, false
	}
	v := evaluator.Eval(map[string]complex128{})
	if v.Err != "" {
		return evalValueJSON{}, false
	}
	return evalValueJSON{
		Re: polynomial.FormatAnswerValue(v.Re, evalValueDigits),
		Im: polynomial.FormatAnswerValue(v.Im, evalValueDigits),
	}, true
}

// withinTimeLimit runs compute and returns what it returns, or an error that declines the
// integral when compute has not returned after limit. limit <= 0 runs compute with no limit.
// After a stop compute keeps running in its goroutine until the process exits, as the search of
// `integrate` does (integrate_time_limit.go).
func withinTimeLimit[T any](limit time.Duration, compute func() (*T, error)) (*T, error) {
	if limit <= 0 {
		return compute()
	}
	type answer struct {
		report *T
		err    error
	}
	done := make(chan answer, 1)
	go func() {
		defer func() {
			// guardedAlgebraOp recovers on the caller's goroutine only.
			if r := recover(); r != nil {
				done <- answer{err: fmt.Errorf("internal error: %v", r)}
			}
		}()
		report, err := compute()
		done <- answer{report: report, err: err}
	}()
	wait := limit
	if !listDeadline.IsZero() {
		wait = min(wait, max(time.Until(listDeadline), time.Nanosecond))
	}
	timer := time.NewTimer(wait)
	defer timer.Stop()
	select {
	case a := <-done:
		return a.report, a.err
	case <-timer.C:
		return nil, fmt.Errorf("the computation was stopped at the time limit of %s (--time-limit; 0 means no limit). This is not a verdict", limit)
	}
}
