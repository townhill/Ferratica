package cmd

import (
	"errors"
	"fmt"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The defint subcommand: a definite integral, with the way its value was established.
//
// A value is printed only when the engine has established it (polynomial.DefiniteIntegrateReport).
// Everything else is status "unsupported" with the reason: declining is not a statement about the
// integral. In particular nothing here reports that an integral diverges.

func init() {
	c := newAlgebraCommand("defint [expression] [x] [a] [b]", "Definite integral of an expression between two bounds",
		`The bounds are expressions: numbers, constants such as pi/2, a symbol, or oo and -oo. A bound
that starts with a minus sign goes after "--", like every negative argument:
  ferratica defint "x^2" x 0 1 --output json
  ferratica defint "abs(x)" x --output json -- -1 2

A value is reported only when it is established. The integral is otherwise declined, with status
"unsupported" and the reason in "error": a possible singularity of the integrand on the interval
(a pole, a logarithm of a possibly non-positive argument, tan, cot, sec or csc of the variable),
an antiderivative whose discontinuities on the interval cannot all be located, bounds the
fallback cannot use (an infinite bound without a matching family), symbolic parameters outside
the entire case below, or no verified antiderivative. A declined integral may converge or
diverge: nothing is said about it.

Beside the common fields, --output json has:
  result          the exact value, in the input syntax.
  value           its numeric value {"re": "...", "im": "..."} with 25 significant digits, in the
                  256-bit arithmetic and principal branches of evalf. Absent when the result has a
                  free symbol or a function evalf does not evaluate.
  antiderivative  the verified antiderivative the value was computed from. Absent for the method
                  curated_family.
  method          how the value was established:
                    curated_family      the integrand and bounds matched a definite-integral
                                        family of the exact library (most integrals over
                                        [0, oo) that are answered).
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

--time-limit stops a computation that has not finished (20s unless given; 0 means no limit). The
integral is then "unsupported", which is not a verdict.`,
		4, 4, defintOp)
	c.Flags().Duration("time-limit", defaultIntegrateTimeLimit, "Stop the computation after this long and decline the integral (0: no limit)")
}

// defintOp is the operation of the defint subcommand.
func defintOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	if err := errors.Join(needExpr(args[0]), needVar(args[1]), needLimitPoint(args[2]), needLimitPoint(args[3])); err != nil {
		return errAlgebraInput{err}
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	report, err := defintWithinTimeLimit(limit, func() (*polynomial.DefiniteIntegralReport, error) {
		return polynomial.DefiniteIntegrateReport(args[0], args[1], args[2], args[3])
	})
	if err != nil {
		return err
	}
	out.Result = polynomial.TidyDisplayString(report.Value)
	out.Antiderivative = report.Antiderivative
	out.Method = string(report.Method)
	if value, ok := defintNumericValue(out.Result); ok {
		out.Value = value
	}
	return nil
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

// defintWithinTimeLimit runs compute and returns what it returns, or an error that declines the
// integral when compute has not returned after limit. limit <= 0 runs compute with no limit.
// After a stop compute keeps running in its goroutine until the process exits, as the search of
// `integrate` does (integrate_time_limit.go).
func defintWithinTimeLimit(limit time.Duration, compute func() (*polynomial.DefiniteIntegralReport, error)) (*polynomial.DefiniteIntegralReport, error) {
	if limit <= 0 {
		return compute()
	}
	type answer struct {
		report *polynomial.DefiniteIntegralReport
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
	timer := time.NewTimer(limit)
	defer timer.Stop()
	select {
	case a := <-done:
		return a.report, a.err
	case <-timer.C:
		return nil, fmt.Errorf("the computation was stopped at the time limit of %s (--time-limit; 0 means no limit). This is not a verdict", limit)
	}
}
