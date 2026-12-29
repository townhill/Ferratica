package cmd

import (
	"fmt"
	"strings"

	"ferratica/polynomial"
)

// reportTransform fills out with a transform, its conditions and its note.
func reportTransform(res polynomial.TransformResult, out *algebraJSON) {
	out.Result = res.Result
	if note := transformNote(res); note != "" {
		out.Text = res.Result + note
	}
	if len(res.Conditions) > 0 {
		out.Conditions = res.Conditions
	}
	out.Note = res.Note
}

// transformNote is what the text output adds to a transform.
func transformNote(res polynomial.TransformResult) string {
	note := definiteNote(res.Result, res.Conditions, "")
	if res.Note != "" {
		note += "\nNote: " + res.Note + "."
	}
	return note
}

// transformKinds are the transforms of the shell with the default names of their variables.
var transformKinds = map[string]struct {
	from, to string
	method   bool // a fourth argument names a method
	run      func(expr, from, to, method string) (polynomial.TransformResult, error)
}{
	"laplace": {"t", "s", false, func(e, from, to, _ string) (polynomial.TransformResult, error) {
		return polynomial.LaplaceWithConditions(e, from, to)
	}},
	"inverse_laplace": {"s", "t", true, func(e, from, to, method string) (polynomial.TransformResult, error) {
		res, err := polynomial.InverseLaplaceMethodString(e, from, to, method)
		if err == nil || method != "auto" {
			return polynomial.TransformResult{Result: polynomial.TidyDisplayString(res)}, err
		}
		if more, moreErr := polynomial.InverseLaplaceWithConditions(e, from, to); moreErr == nil {
			return polynomial.TransformResult{Result: more.Result, Conditions: more.Conditions}, nil
		}
		return polynomial.TransformResult{}, err
	}},
	"fourier": {"t", "w", false, func(e, from, to, _ string) (polynomial.TransformResult, error) {
		return polynomial.FourierWithConditions(e, from, to)
	}},
	"inverse_fourier": {"w", "t", true, polynomial.InverseFourierWithConditions},
	"mellin": {"x", "s", false, func(e, from, to, _ string) (polynomial.TransformResult, error) {
		return polynomial.MellinWithConditions(e, from, to)
	}},
	"inverse_mellin": {"s", "x", false, func(e, from, to, _ string) (polynomial.TransformResult, error) {
		return polynomial.InverseMellinWithConditions(e, from, to)
	}},
}

// transformCall computes a transform of the shell, name(expr[, from[, to[, method]]]). call is the call as it is printed.
func transformCall(name string, args []string) (call string, res polynomial.TransformResult, err error) {
	key := name
	if name == "ilaplace" || name == "ifourier" {
		key = "inverse_" + name[1:]
	}
	kind := transformKinds[key]
	most, usage := 3, fmt.Sprintf("usage: %s(expr[, %s[, %s]])", name, kind.from, kind.to)
	if kind.method {
		most, usage = 4, fmt.Sprintf("usage: %s(expr[, %s[, %s[, method]]])", name, kind.from, kind.to)
	}
	if len(args) < 1 || len(args) > most {
		return "", res, badInput("%s", usage)
	}
	names, shown := []string{kind.from, ""}, []string{args[0]}
	for i := 1; i < len(args) && i < 3; i++ {
		if names[i-1], err = parseStandaloneVariableRepl(args[i], name); err != nil {
			return "", res, errAlgebraInput{err}
		}
		shown = append(shown, names[i-1])
	}
	method := "auto"
	if len(args) == 4 {
		method = strings.TrimSpace(args[3])
		shown = append(shown, method)
	}
	res, err = kind.run(args[0], names[0], names[1], method)
	return name + "(" + strings.Join(shown, ", ") + ")", res, err
}

// transformAssignment prints "call = transform" with the notes, as LaTeX comments for LaTeX.
func transformAssignment(call string, res polynomial.TransformResult, syntax polynomial.OutputSyntax) (string, bool, error) {
	text, handled, err := handledAssignmentRepl(call, res.Result, syntax)
	if err != nil {
		return "", handled, err
	}
	note := transformNote(res)
	if polynomial.NormalizeOutputSyntax(syntax) == polynomial.OutputSyntaxLaTeX {
		note = strings.ReplaceAll(note, "\n", "\n% ")
	}
	return text + note, handled, nil
}

// catalogueTransform is the answer of call to a transform.
func catalogueTransform(name string, args []string, out *algebraJSON) error {
	call, res, err := transformCall(name, args)
	if err != nil {
		if polynomial.IsDeclined(err) {
			return err
		}
		return errAlgebraInput{err}
	}
	reportTransform(res, out)
	out.Text = call + " = " + res.Result + transformNote(res)
	out.Value = catalogueValue(res.Result)
	return nil
}
