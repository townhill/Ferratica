package cmd

import (
	"fmt"
	"strings"

	"ferratica/polynomial"
)

// LaTeX in the JSON object of the algebra subcommands: for each field that holds mathematics, a
// field of the same name with _latex appended and the same shape, each string replaced by its
// LaTeX. A consumer renders these (with KaTeX, say) instead of typesetting the text itself.
//
// Every string is typeset by polynomial.ResultLaTeX, which reads it with the engine's parser and
// prints the tree with the one LaTeX printer (ast/latex.go); "conditions" go through
// polynomial.ConditionLaTeX. "result" is typeset whole when it is one expression. When it is a list,
// a matrix or another arrangement of the structured fields, it is put together again from them
// (resultPieces), and used only if that gives back the text of "result" exactly.
//
// A field is all or nothing: if one string of it cannot be typeset faithfully, the _latex field is
// absent, never shorter than its partner and never holding a placeholder. Text output is untouched:
// attachLaTeX runs for --output json only.
//
// A new subcommand gets its LaTeX by adding its name to latexCommands; a new field by adding its
// partner to algebraLaTeX and one line to attachLaTeX.

// algebraLaTeX holds the _latex fields; algebraJSON embeds it, so they are members of the one
// JSON object. Each is absent when its partner is, or when it cannot be typeset.
type algebraLaTeX struct {
	// ResultLaTeX is "result" in LaTeX, without delimiters and without a left-hand side; oo is
	// \infty, and "undefined" has none.
	ResultLaTeX string `json:"result_latex,omitempty"`
	UnitLaTeX   string `json:"unit_latex,omitempty"`
	// SolutionsLaTeX to ParticularLaTeX have the shape of their partners: a list of strings, a
	// list of lists, or objects keyed by unknown.
	SolutionsLaTeX  any `json:"solutions_latex,omitempty"`
	ParametersLaTeX any `json:"parameters_latex,omitempty"`
	// ConditionsLaTeX keeps the "" of a solution without a condition.
	ConditionsLaTeX any        `json:"conditions_latex,omitempty"`
	ExcludedLaTeX   []string   `json:"excluded_latex,omitempty"`
	ConstantsLaTeX  any        `json:"constants_latex,omitempty"`
	BasisLaTeX      any        `json:"basis_latex,omitempty"`
	ParticularLaTeX any        `json:"particular_latex,omitempty"`
	FreeLaTeX       [][]string `json:"free_latex,omitempty"`
	// SolutionConditionsLaTeX has the shape of solution_conditions: a list for each solution.
	SolutionConditionsLaTeX [][]string `json:"solution_conditions_latex,omitempty"`
	SingularSolutionsLaTeX  []string   `json:"singular_solutions_latex,omitempty"`
	ImplicitLaTeX           string     `json:"implicit_latex,omitempty"`
	MatrixLaTeX             [][]string `json:"matrix_latex,omitempty"`
	DeterminantLaTeX        string     `json:"determinant_latex,omitempty"`
	CoefficientsLaTeX       []string   `json:"coefficients_latex,omitempty"`
	LeftLaTeX               string     `json:"left_latex,omitempty"`
	RightLaTeX              string     `json:"right_latex,omitempty"`
	AntiderivativeLaTeX     string     `json:"antiderivative_latex,omitempty"`
	OrthogonalLaTeX         [][]string `json:"orthogonal_latex,omitempty"`
	QLaTeX                  [][]string `json:"q_latex,omitempty"`
	RLaTeX                  [][]string `json:"r_latex,omitempty"`
	SLaTeX                  [][]string `json:"s_latex,omitempty"`
	JLaTeX                  [][]string `json:"j_latex,omitempty"`
}

// latexCommands names the subcommands whose results are exact mathematics in the input syntax.
// fit has LaTeX with --exact only: its other results hold decimal numbers. minimize and maximize have it for an exact answer. The numeric commands
// (nsolve, nintegrate, ndsolve, compile) print decimal numbers, which are their own
// notation, and call prints what the REPL prints, which is not always an expression: none of
// them gets LaTeX.
var latexCommands = func() map[string]bool {
	names := map[string]bool{}
	for _, n := range strings.Fields(`apart charpoly critical defint det diff diophantine discriminant dsolve eigenvalues
		eigenvectors expand factor factorint fit gcd gradient groebner hessian hilbert ilaplace inverse iztrans jacobian
		jordan laplace limit linsolve matrixexp maximize minimize
		multint nullspace orthogonalize qr resultant rref rsolve series simplify solve subs sum trigsimp ztrans`) {
		names[n] = true
	}
	return names
}()

// attachLaTeX fills the _latex fields of a successful result of the subcommand named. A result of the
// REPL command of that name (gradient without --vars), known by its arguments, has none.
func attachLaTeX(command string, out *algebraJSON) {
	attachLimitCasesLaTeX(out) // limit_cli.go
	if out.Status != "ok" || !latexCommands[command] || out.Arguments != nil {
		return
	}
	if o := out.optimizeJSON; o != nil {
		if o.numeric || o.Feasible != nil {
			return
		}
		attachOptimumLaTeX(out) // optimize_cli.go
	}
	l := &out.algebraLaTeX
	l.ResultLaTeX = resultLaTeX(out)
	l.UnitLaTeX = latexString(out.Unit)
	l.SolutionsLaTeX = latexLike(out.Solutions, polynomial.ResultLaTeX)
	if out.intervals {
		attachIntervalLaTeX(out) // solve_inequality_cli.go
	}
	l.ParametersLaTeX = latexLike(out.Parameters, polynomial.ResultLaTeX)
	l.ConditionsLaTeX = latexLike(out.Conditions, conditionOrNone)
	l.ExcludedLaTeX, _ = latexStrings(out.Excluded, polynomial.ConditionLaTeX)
	l.ConstantsLaTeX = latexLike(out.Constants, polynomial.ResultLaTeX)
	l.BasisLaTeX = latexLike(out.Basis, polynomial.ResultLaTeX)
	l.ParticularLaTeX = latexLike(out.Particular, polynomial.ResultLaTeX)
	l.FreeLaTeX, _ = latexRows(out.Free, polynomial.ResultLaTeX)
	l.SolutionConditionsLaTeX, _ = latexRows(out.SolutionConditions, polynomial.ConditionLaTeX)
	l.SingularSolutionsLaTeX, _ = latexStrings(out.SingularSolutions, polynomial.ResultLaTeX)
	if out.Implicit != "" {
		l.ImplicitLaTeX, _ = polynomial.ConditionLaTeX(out.Implicit)
	}
	l.MatrixLaTeX, _ = latexRows(out.Matrix, polynomial.ResultLaTeX)
	l.DeterminantLaTeX = latexString(out.Determinant)
	l.CoefficientsLaTeX, _ = latexStrings(out.Coefficients, polynomial.ResultLaTeX)
	l.LeftLaTeX, l.RightLaTeX = latexString(out.Left), latexString(out.Right)
	l.AntiderivativeLaTeX = latexString(out.Antiderivative)
	l.OrthogonalLaTeX, _ = latexRows(out.Orthogonal, polynomial.ResultLaTeX)
	l.QLaTeX, _ = latexRows(out.Q, polynomial.ResultLaTeX)
	l.RLaTeX, _ = latexRows(out.R, polynomial.ResultLaTeX)
	l.SLaTeX, _ = latexRows(out.S, polynomial.ResultLaTeX)
	l.JLaTeX, _ = latexRows(out.J, polynomial.ResultLaTeX)
	if len(out.Blocks) > 0 {
		values := make([]string, len(out.Blocks))
		for i, b := range out.Blocks {
			values[i] = b.Eigenvalue
		}
		if values, ok := latexStrings(values, polynomial.ResultLaTeX); ok {
			for i := range out.Blocks {
				out.Blocks[i].EigenvalueLaTeX = values[i]
			}
		}
	}

	switch factors := out.Factors.(type) {
	case []factorJSON:
		typeset, ok := make([]string, len(factors)), true
		for i, f := range factors {
			if typeset[i], ok = polynomial.ResultLaTeX(f.Factor); !ok {
				break
			}
		}
		for i := range factors {
			if ok {
				factors[i].FactorLaTeX = typeset[i]
			}
		}
	}
	switch points := out.Points.(type) {
	case []criticalPointJSON:
		attachPointLaTeX(points) // vector_calculus_cli.go
	}
	switch spaces := out.Eigenspaces.(type) {
	case []eigenspaceJSON:
		values, bases, ok := make([]string, len(spaces)), make([][][]string, len(spaces)), true
		for i, s := range spaces {
			if values[i], ok = polynomial.ResultLaTeX(s.Eigenvalue); !ok {
				break
			}
			if bases[i], ok = latexRows(s.Basis, polynomial.ResultLaTeX); !ok {
				break
			}
		}
		for i := range spaces {
			if ok {
				spaces[i].EigenvalueLaTeX, spaces[i].BasisLaTeX = values[i], bases[i]
			}
		}
	}
}

// conditionOrNone typesets one entry of "conditions"; solve writes "" for a solution without one.
func conditionOrNone(text string) (string, bool) {
	if text == "" {
		return "", true
	}
	return polynomial.ConditionLaTeX(text)
}

func latexString(text string) string {
	latex, _ := polynomial.ResultLaTeX(text)
	return latex
}

// latexStrings typesets every string of a list, or none: ok is false if one of them fails.
func latexStrings(texts []string, leaf func(string) (string, bool)) ([]string, bool) {
	if texts == nil {
		return nil, true
	}
	out := make([]string, len(texts))
	for i, t := range texts {
		var ok bool
		if out[i], ok = leaf(t); !ok {
			return nil, false
		}
	}
	return out, true
}

func latexRows(rows [][]string, leaf func(string) (string, bool)) ([][]string, bool) {
	if rows == nil {
		return nil, true
	}
	out := make([][]string, len(rows))
	for i, row := range rows {
		var ok bool
		if out[i], ok = latexStrings(row, leaf); !ok {
			return nil, false
		}
		if out[i] == nil {
			out[i] = []string{}
		}
	}
	return out, true
}

// latexLike returns a value of the shape of v with each string typeset, or nil when v is absent,
// has a shape this function does not know, or holds a string that cannot be typeset.
func latexLike(v any, leaf func(string) (string, bool)) any {
	switch x := v.(type) {
	case []string:
		if out, ok := latexStrings(x, leaf); ok && out != nil {
			return out
		}
	case [][]string:
		if out, ok := latexRows(x, leaf); ok && out != nil {
			return out
		}
	case orderedValues:
		if values, ok := latexStrings(x.values, leaf); ok {
			return orderedValues{keys: x.keys, values: values}
		}
	case []orderedValues:
		out := make([]orderedValues, len(x))
		for i, o := range x {
			values, ok := latexStrings(o.values, leaf)
			if !ok {
				return nil
			}
			out[i] = orderedValues{keys: o.keys, values: values}
		}
		return out
	}
	return nil
}

// shown is a piece of a result in both printings: its text and its LaTeX. ok is false once a
// part could not be typeset.
type shown struct {
	text, latex string
	ok          bool
}

func shownLeaf(text string) shown {
	latex, ok := polynomial.ResultLaTeX(text)
	return shown{text, latex, ok}
}

func shownLeaves(texts []string) []shown {
	out := make([]shown, len(texts))
	for i, t := range texts {
		out[i] = shownLeaf(t)
	}
	return out
}

// shownList is the list [a, b, c] of vectorText.
func shownList(items []shown) shown {
	texts, latex, ok := make([]string, len(items)), make([]string, len(items)), true
	for i, it := range items {
		texts[i], latex[i], ok = it.text, it.latex, ok && it.ok
	}
	return shown{vectorText(texts), polynomial.LaTeXList(latex), ok}
}

func shownRows(rows [][]string) shown {
	items := make([]shown, len(rows))
	for i, row := range rows {
		items[i] = shownList(shownLeaves(row))
	}
	return shownList(items)
}

// shownAffine is particular + c1*v1 + ... + ck*vk of affineText.
func shownAffine(particular []string, basis [][]string, constants []string) shown {
	out := shownList(shownLeaves(particular))
	if len(constants) != len(basis) {
		out.ok = false
		return out
	}
	for k, v := range basis {
		constant, vector := shownLeaf(constants[k]), shownList(shownLeaves(v))
		out.text += " + " + constant.text + "*" + vector.text
		out.latex += " + " + constant.latex + ` \cdot ` + vector.latex
		out.ok = out.ok && constant.ok && vector.ok
	}
	return out
}

// resultPieces rebuilds the arrangements of the structured fields that the subcommands print as
// "result", in both printings at once. The caller keeps the one whose text is "result".
func resultPieces(out *algebraJSON) []shown {
	var pieces []shown
	lists := func(v any) {
		switch x := v.(type) {
		case []string:
			pieces = append(pieces, shownList(shownLeaves(x)))
		case [][]string:
			pieces = append(pieces, shownRows(x))
			if len(x) == 1 {
				pieces = append(pieces, shownList(shownLeaves(x[0]))) // linsolve: the one solution
			}
		case []orderedValues:
			rows := make([][]string, len(x))
			for i, o := range x {
				rows[i] = o.values
			}
			pieces = append(pieces, shownRows(rows))
		}
	}
	lists(out.Solutions)
	lists(out.Basis)

	// solve: a solution with its condition beside it, "2*n*pi (n != 0)".
	if solutions, ok := out.Solutions.([]string); ok {
		if conditions, ok := out.Conditions.([]string); ok && len(conditions) == len(solutions) {
			items := shownLeaves(solutions)
			for i, c := range conditions {
				if c == "" {
					continue
				}
				latex, ok := polynomial.ConditionLaTeX(c)
				items[i].text += " (" + c + ")"
				items[i].latex += ` \quad \left(` + latex + `\right)`
				items[i].ok = items[i].ok && ok
			}
			pieces = append(pieces, shownList(items))
		}
	}

	// dsolve --vars: each function with its solution, "x(t) = ...". The variable is the last argument.
	if systems, ok := out.Solutions.([]orderedValues); ok && len(systems) == 1 {
		if args, ok := out.Input.([]string); ok && len(args) > 0 {
			variable := strings.TrimSpace(args[len(args)-1])
			items := make([]shown, len(systems[0].values))
			for i, value := range systems[0].values {
				function, solution := shownLeaf(systems[0].keys[i]+"("+variable+")"), shownLeaf(value)
				items[i] = shown{function.text + " = " + solution.text, function.latex + " = " + solution.latex, function.ok && solution.ok}
			}
			pieces = append(pieces, shownList(items))
		}
	}

	// inverse, rref, hessian and jacobian: the matrix itself. gradient prints its one row as a list,
	// which is typeset as the row it is.
	if out.Matrix != nil {
		piece := shown{text: matrixText(out.Matrix)}
		if rows, ok := latexRows(out.Matrix, polynomial.ResultLaTeX); ok {
			piece.latex, piece.ok = polynomial.LaTeXMatrix(rows)
		}
		pieces = append(pieces, piece)
		if len(out.Matrix) == 1 {
			pieces = append(pieces, shown{vectorText(out.Matrix[0]), piece.latex, piece.ok})
		}
	}

	// qr and jordan: the list of the two matrices.
	for _, pair := range [][2][][]string{{out.Q, out.R}, {out.S, out.J}} {
		if pair[0] == nil {
			continue
		}
		items := make([]shown, 2)
		for i, m := range pair {
			items[i].text = matrixText(m)
			if rows, ok := latexRows(m, polynomial.ResultLaTeX); ok {
				items[i].latex, items[i].ok = polynomial.LaTeXMatrix(rows)
			}
		}
		pieces = append(pieces, shownList(items))
	}

	// critical: the list of the points.
	if points, ok := out.Points.([]criticalPointJSON); ok {
		rows := make([][]string, len(points))
		for i, p := range points {
			rows[i] = p.Point.values
		}
		pieces = append(pieces, shownRows(rows))
	}

	// linsolve and solve --vars with infinitely many solutions.
	constants, _ := out.Constants.([]string)
	switch particular := out.Particular.(type) {
	case []string:
		if basis, ok := out.Basis.([][]string); ok {
			pieces = append(pieces, shownAffine(particular, basis, constants))
		}
	case orderedValues:
		if basis, ok := out.Basis.([]orderedValues); ok {
			rows := make([][]string, len(basis))
			for i, o := range basis {
				rows[i] = o.values
			}
			pieces = append(pieces, shownAffine(particular.values, rows, constants))
		}
	}

	// eigenvectors: [eigenvalue, multiplicity, basis] for each eigenvalue.
	if spaces, ok := out.Eigenspaces.([]eigenspaceJSON); ok {
		items := make([]shown, len(spaces))
		for i, s := range spaces {
			items[i] = shownList([]shown{shownLeaf(s.Eigenvalue), shownLeaf(fmt.Sprint(s.Multiplicity)), shownRows(s.Basis)})
		}
		pieces = append(pieces, shownList(items))
	}
	return pieces
}

// resultLaTeX typesets "result": as the arrangement of the structured fields whose text it is, so
// that a matrix is set as a matrix and a condition beside its solution, or else as one value. ""
// when it is neither, or when a part cannot be typeset.
func resultLaTeX(out *algebraJSON) string {
	if out.Implicit != "" {
		latex, _ := polynomial.ConditionLaTeX(out.Implicit) // an equation
		return latex
	}
	for _, piece := range resultPieces(out) {
		if piece.text == out.Result {
			if piece.ok {
				return piece.latex
			}
			return ""
		}
	}
	latex, _ := polynomial.ResultLaTeX(out.Result)
	return latex
}
