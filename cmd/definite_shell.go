package cmd

import (
	"errors"
	"fmt"
	"io"
	"strings"

	"ferratica/polynomial"
)

// The definite integrals of the REPL and of call: int(f, x, a, b) and defint(f, x, a, b). They are
// computed as by the defint subcommand (defint.go), with no time limit, and what the user has assumed
// about the symbols is taken as given. The iterated integrals (multint_cli.go) print through the same
// functions.

// shellDefinite computes a definite integral. The caller has checked the variable. An error is
// errAlgebraInput for an argument that cannot be read, and a decline otherwise.
func shellDefinite(expr, variable, lower, upper string, tracer polynomial.Tracer) (*polynomial.DefiniteIntegralReport, error) {
	problems := []error{needExpr(expr)}
	for _, bound := range []string{lower, upper} {
		if !polynomial.IsInfiniteBoundString(bound) {
			problems = append(problems, needExpr(bound))
		}
	}
	if err := errors.Join(problems...); err != nil {
		return nil, errAlgebraInput{err}
	}
	return polynomial.DefiniteIntegrateReportWithTrace(expr, variable, lower, upper, tracer)
}

// printDefinite prints the REPL's answer to int(f, x, a, b).
func printDefinite(w io.Writer, req replIntegralRequest, syntax polynomial.OutputSyntax, tracer polynomial.Tracer) (value string) {
	syntax = polynomial.NormalizeOutputSyntax(syntax)
	if syntax == polynomial.OutputSyntaxPNG {
		fmt.Fprintf(w, "Error: png output is not supported for definite integrals\n\n")
		return ""
	}
	report, err := shellDefinite(req.Expr, req.VarName, req.Lower, req.Upper, tracer)
	if err != nil {
		fmt.Fprintf(w, "Error: %v\n\n", err)
		return ""
	}
	result := polynomial.TidyDisplayString(report.Value)
	note := definiteShellNote(result, report.Conditions, report.Convergence, syntax)
	if syntax == polynomial.OutputSyntaxLaTeX {
		inline := polynomial.FormatExpressionInlineLaTeX
		fmt.Fprintf(w, "$\\int_{%s}^{%s} %s\\,d%s = %s$%s\n\n", boundLaTeX(req.Lower), boundLaTeX(req.Upper), inline(req.Expr), inline(req.VarName), definiteValueLaTeX(result, report.Convergence), note)
		return result
	}
	fmt.Fprintf(w, "∫_{%s}^{%s} %s d%s = %s%s\n\n", req.Lower, req.Upper, req.Expr, req.VarName, result, note)
	return result
}

// boundLaTeX typesets a bound; an infinite one is \infty.
func boundLaTeX(bound string) string {
	if polynomial.IsInfiniteBoundString(bound) {
		if strings.HasPrefix(strings.TrimSpace(bound), "-") {
			return `-\infty`
		}
		return `\infty`
	}
	return polynomial.FormatExpressionInlineLaTeX(bound)
}

// definiteValueLaTeX typesets the value of a definite integral for the REPL.
func definiteValueLaTeX(result, convergence string) string {
	if convergence != polynomial.DefiniteDivergent {
		return polynomial.RenderIntegrationOutput(result, polynomial.OutputSyntaxLaTeX)
	}
	if polynomial.IsInfiniteBoundString(result) {
		return boundLaTeX(result)
	}
	return `\text{` + result + `}`
}

// definiteShellNote is definiteNote in the output syntax of the REPL: LaTeX comments for LaTeX.
func definiteShellNote(result string, conditions []string, convergence string, syntax polynomial.OutputSyntax) string {
	note := definiteNote(result, conditions, convergence)
	if syntax == polynomial.OutputSyntaxLaTeX {
		note = strings.ReplaceAll(note, "\n", "\n% ")
	}
	return note
}

// definiteAssignment prints "call = value" for a definite or iterated integral, with its notes.
func definiteAssignment(call, value string, conditions []string, convergence string, syntax polynomial.OutputSyntax) (string, bool, error) {
	syntax = polynomial.NormalizeOutputSyntax(syntax)
	result := polynomial.TidyDisplayString(value)
	note := definiteShellNote(result, conditions, convergence, syntax)
	if syntax == polynomial.OutputSyntaxLaTeX && convergence == polynomial.DefiniteDivergent {
		return call + " = $" + definiteValueLaTeX(result, convergence) + "$" + note, true, nil
	}
	text, handled, err := handledAssignmentRepl(call, result, syntax)
	if err != nil {
		return "", handled, err
	}
	return text + note, handled, nil
}

// defintCall computes defint(expr, var, lower, upper[, trace]). call is the call without trace.
func defintCall(args []string, capture polynomial.Tracer) (report *polynomial.DefiniteIntegralReport, call string, err error) {
	if len(args) != 4 && len(args) != 5 {
		return nil, "", badInput("usage: defint(expr, var, lower, upper[, trace])")
	}
	variable, err := parseStandaloneVariableRepl(args[1], "defint")
	if err != nil {
		return nil, "", errAlgebraInput{err}
	}
	var tracer polynomial.Tracer
	if len(args) == 5 {
		if strings.TrimSpace(strings.ToLower(args[4])) != "trace" {
			return nil, "", badInput("fifth defint argument must be 'trace'")
		}
		tracer = standaloneTracer(capture, true)
	}
	report, err = shellDefinite(args[0], variable, args[2], args[3], tracer)
	return report, fmt.Sprintf("defint(%s, %s, %s, %s)", args[0], variable, args[2], args[3]), err
}

// definiteRepl is the REPL's answer to defint.
func definiteRepl(args []string, syntax polynomial.OutputSyntax, capture polynomial.Tracer) (string, bool, error) {
	report, call, err := defintCall(args, capture)
	if err != nil {
		return "", true, err
	}
	return definiteAssignment(call, report.Value, report.Conditions, report.Convergence, syntax)
}

// catalogueDefint is the answer of call to defint.
func catalogueDefint(args []string, out *algebraJSON, capture polynomial.Tracer) error {
	report, call, err := defintCall(args, capture)
	if err != nil {
		return err
	}
	catalogueDefinite(report, out)
	out.Text = call + " = " + out.Result + definiteNote(out.Result, report.Conditions, report.Convergence)
	return nil
}

// catalogueDefinite fills the fields of a definite integral for call: those of defint, except that
// "value" is the exact result, as for every entry of the catalogue; the number is in
// "numeric_value".
func catalogueDefinite(report *polynomial.DefiniteIntegralReport, out *algebraJSON) {
	reportDefinite(out, report.Value, report.Conditions, report.Convergence)
	catalogueValues(out)
	out.Method, out.Antiderivative = string(report.Method), report.Antiderivative
	out.AntiderivativeLaTeX = latexString(out.Antiderivative)
}

// catalogueValues fills the fields of call that follow from Result and Conditions.
func catalogueValues(out *algebraJSON) {
	out.Value = out.Result
	if value, ok := defintNumericValue(out.Result); ok {
		out.NumericValue = value
	}
	out.ResultLaTeX = latexString(out.Result)
	out.ConditionsLaTeX = latexLike(out.Conditions, conditionOrNone)
}
