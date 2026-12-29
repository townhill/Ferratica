package cmd

import (
	"slices"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// Operations on lists in the arguments of a command, 2*[1,2] + [3,4]. runAlgebraCommand calculates them
// before the command runs, so that every command that takes a list takes an expression whose value is one
// (polynomial/list_arithmetic.go). A sum, product or power of lists without a value declines the command
// with the reason.

// listArithmeticHelp is the paragraph on operations with lists in the help of simplify.
const listArithmeticHelp = `Operations on lists are calculated first, here and in every command that takes a list. A list of
expressions is a vector, a list of rows of equal length a matrix, and a symbol a number:
  ferratica simplify "[1,2]+[3,4]"
  [4, 6]
  ferratica simplify "[[1,2],[3,4]]*[5,6]"
  [17, 39]
  ferratica simplify "[[1,2],[3,4]]^(-1)"
  [[-2, 1], [3/2, -1/2]]
A sum takes lists of equal size. A number multiplies or divides each entry. In a product of matrices the
order counts; a vector is a column to the right of a matrix and a row to the left of one. A square matrix
has whole powers. What is not defined is unsupported, and the reason names the sizes: the product of two
vectors with *, [1,2]+1, a power of a vector, sin([0,1]). These functions take lists:
  dot(u,v)      sum of the products of the entries, without conjugates
  cross(u,v)    cross product of vectors with 3 entries
  norm(v)       length: the root of the sum of abs(x)^2; symbols are real
  transpose(A), inverse(A), det(A), trace(A), rank(A)
  ferratica simplify "dot([-1,4],[2,6])/dot([2,6],[2,6])*[2,6]"
  [11/10, 33/10]
Lists are also made and taken apart; positions count from 1:
  table(term,k,a,b[,step])   the values of term for k from a to b, at most 10000; table(term,k,list)
  map(f,list)                f of every entry
  select(isprime,list)       the entries for which the test holds: isprime, iseven, isodd
  length(list), listsum(list), listproduct(list)
  list[n]                    the n-th entry, a row for a matrix
  ferratica simplify "table(k^2,k,1,5)[3]"
  9
"matrix" holds the entries of a matrix that was
calculated, and "conditions" what it needs, such as "a*d - b*c != 0" for an inverse.`

// listArgsLater are the commands that do not have their expressions in the arguments, or put values into
// them first.
var listArgsLater = map[string]bool{"call": true, "subs": true}

// listArgsPlain are the commands that evaluate their expression at many points: the value of dot, norm and
// det is given to them as it is written out, without expanding anything.
//
// So it is for critical, fit, minimize and maximize, which ask where the expression has a value: x*(1/x) of
// dot([x],[1/x]) has none at 0.
var listArgsPlain = map[string]bool{"compile": true, "critical": true, "fit": true, "maximize": true, "minimize": true,
	"ndsolve": true, "nintegrate": true, "nsolve": true}

// calculateListArgs returns the arguments with the operations on lists calculated, and out holds what that
// needed. An argument that is not an expression is left to the command.
func calculateListArgs(cmd *cobra.Command, args []string, out *algebraJSON) ([]string, error) {
	if listArgsLater[cmd.Name()] {
		return args, nil
	}
	if cmd.Name() == "solve" || cmd.Name() == "nsolve" {
		return equationsOfLists(cmd, args, out) // entry_by_entry.go
	}
	calculate := polynomial.CalculateListsString
	if listArgsPlain[cmd.Name()] {
		calculate = polynomial.CalculateListsPlainString
	}
	if cmd.Name() == "dsolve" || cmd.Name() == "ndsolve" || cmd.Name() == "rsolve" {
		// y' = dot([1,t],[t,1]): each side by itself, since an equation is no expression.
		calculated := make([]string, len(args))
		for i, arg := range args {
			sides, err := calculateListsBy(calculate, polynomial.EquationSides(arg), out)
			if err != nil {
				return nil, err
			}
			calculated[i] = strings.Join(sides, "=")
		}
		return calculated, nil
	}
	given := len(out.listsCalculated)
	calculated, err := calculateListsBy(calculate, args, out)
	if err != nil {
		return nil, err
	}
	switch name := cmd.Name(); {
	case name == "critical" || name == "minimize" || name == "maximize":
		vars, _ := cmd.Flags().GetString("vars")
		err = listsNeedNothingOf(vars, out, given)
	case name == "fit":
		vars, _ := cmd.Flags().GetString("vars")
		parameters, _ := cmd.Flags().GetString("parameters")
		err = listsNeedNothingOf(vars+","+parameters, out, given)
	case name == "sum" && len(args) > 1:
		err = listsNeedNothingOf(args[1], out, given)
	}
	if err != nil {
		return nil, errListDeclined{err}
	}
	return calculated, nil
}

// listsNeedNothingOf declines when one of the lists calculated after the first given ones needs something of a
// variable in vars. x*det(inverse([[x]])) is 1 where x != 0 only, and the calculated text no longer says so.
func listsNeedNothingOf(vars string, out *algebraJSON, given int) error {
	for _, value := range out.listsCalculated[given:] {
		if err := conditionsOnUnknowns(value.Conditions, nil, vars); err != nil { // entry_by_entry.go
			return err
		}
	}
	return nil
}

// errListDeclined marks an operation on lists that has no value. It declines a problem, also where the
// other errors of a call are errors of its input.
type errListDeclined struct{ err error }

func (e errListDeclined) Error() string { return e.err.Error() }

// calculateResult calculates what a substitution of the REPL left in its result.
func calculateResult(text string) (string, error) {
	value, err := polynomial.CalculateListsString(text)
	if err != nil {
		return "", errListDeclined{err}
	}
	if value == nil {
		return text, nil
	}
	return overListEntries(value.Text, polynomial.SimplifyListEntryString)
}

func calculateLists(texts []string, out *algebraJSON) ([]string, error) {
	return calculateListsBy(polynomial.CalculateListsString, texts, out)
}

func calculateListsBy(calculate func(string) (*polynomial.ListCalculation, error), texts []string, out *algebraJSON) ([]string, error) {
	var calculated []string
	for i, text := range texts {
		value, err := calculate(text)
		if err != nil {
			return nil, errListDeclined{err}
		}
		if value == nil {
			continue
		}
		if calculated == nil {
			calculated = append([]string(nil), texts...)
		}
		calculated[i] = value.Text
		out.listsCalculated = append(out.listsCalculated, value)
	}
	if calculated == nil {
		return texts, nil
	}
	return calculated, nil
}

// takeListConditions returns what the calculated lists needed, for a command that reports it itself, and
// leaves nothing for reportCalculatedLists.
func takeListConditions(out *algebraJSON) []string {
	var conditions []string
	for _, value := range out.listsCalculated {
		for _, condition := range value.Conditions {
			if !slices.Contains(conditions, condition) {
				conditions = append(conditions, condition)
			}
		}
	}
	out.listsCalculated = nil
	return conditions
}

// matrixRows are the entries of a matrix as its text writes them, or nil for any other text.
func matrixRows(text string) [][]string {
	if !polynomial.IsMatrixString(text) {
		return nil
	}
	entries := func(list string) []string {
		list = strings.TrimSpace(list)
		if !strings.HasPrefix(list, "[") || !strings.HasSuffix(list, "]") {
			return nil
		}
		parts, err := splitTopLevelCSVArgs(list[1 : len(list)-1])
		if err != nil {
			return nil
		}
		return parts
	}
	var rows [][]string
	for _, row := range entries(text) {
		rows = append(rows, entries(row))
	}
	return rows
}

// matrixResultCommands are the commands whose result for a list is the list of the results for its entries.
var matrixResultCommands = map[string]bool{"expand": true, "factor": true, "simplify": true, "subs": true, "trigsimp": true}

// reportCalculatedLists completes the object of a command whose lists were calculated: the entries of a
// matrix are in "matrix", and what the calculation needed is in "conditions".
func reportCalculatedLists(cmd *cobra.Command, out *algebraJSON) {
	if len(out.listsCalculated) == 0 {
		return
	}
	if matrixResultCommands[cmd.Name()] && out.Matrix == nil {
		out.Matrix = matrixRows(out.Result)
	}
	conditions, plain := out.Conditions.([]string)
	if out.Conditions != nil && !plain {
		return
	}
	seen := map[string]bool{}
	own := "\nconditions: " + strings.Join(conditions, ", ")
	for _, condition := range conditions {
		seen[condition] = true
	}
	added := false
	for _, value := range out.listsCalculated {
		for _, condition := range value.Conditions {
			if !seen[condition] {
				seen[condition], added = true, true
				conditions = append(conditions, condition)
			}
		}
	}
	if added {
		out.Text = strings.TrimSuffix(out.Text, own)
		setConditions(out, conditions)
	}
}
