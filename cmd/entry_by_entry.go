package cmd

import (
	"fmt"
	"slices"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The commands of calculus on a list: defint, limit, sum and series take each entry of a list, or of a
// matrix, and the result is the list of the results. integrate has its own (integrate_list.go), and
// solve makes an equation of each entry (equationsOfLists).

// entryByEntryHelp is added to the help of the commands that entryByEntry wraps.
const entryByEntryHelp = `

A list or a matrix is taken entry by entry. The first entry that is declined declines the list, and
the reason names it.`

// listDeadline, when set, is when the time limit of a command on a list ends: --time-limit holds for all
// entries together, and withinTimeLimit keeps to it for each.
var listDeadline time.Time

// entryByEntry applies an operation to each entry of the first argument when that is a list, and puts the
// results together:
//
//	result           the list of the results. It is "undefined" when an entry is: a vector has a limit, a
//	                 sum or an integral only when each entry has one
//	conditions       those of all entries
//	convergence      that of the first entry that does not converge
//	method           when all entries have the same
//	matrix           the entries when the result is a matrix
//	antiderivative, left, right, value
//	                 lists of the shape of the result, when each entry has one
//
// left and right of a limit are present when an entry is undefined; the sides of any other entry are its
// limit.
func entryByEntry(op algebraOp) algebraOp {
	return func(cmd *cobra.Command, args []string, out *algebraJSON) error {
		if entries, isList := polynomial.ListEntriesString(args[0]); !isList || len(entries) == 0 {
			return op(cmd, args, out)
		}
		if limit, err := cmd.Flags().GetDuration("time-limit"); err == nil && limit > 0 {
			listDeadline = time.Now().Add(limit)
			defer func() { listDeadline = time.Time{} }()
		}
		var parts []*algebraJSON
		result, err := overListEntries(args[0], func(entry string) (string, error) {
			part := &algebraJSON{Assumptions: out.Assumptions}
			if err := op(cmd, append([]string{entry}, args[1:]...), part); err != nil {
				return "", err
			}
			parts = append(parts, part)
			return part.Result, nil
		})
		if err != nil {
			return err
		}
		out.Result = result
		if len(parts) > 0 {
			joinEntries(args[0], parts, out)
		}
		return nil
	}
}

func gcdInt(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func joinEntries(list string, parts []*algebraJSON, out *algebraJSON) {
	out.Direction, out.Method = parts[0].Direction, parts[0].Method
	var conditions, notes []string
	undefined := false
	for i, part := range parts {
		if q := max(part.Ramification, 1) * max(out.Ramification, 1); q > 1 {
			out.Ramification = q / gcdInt(max(part.Ramification, 1), max(out.Ramification, 1))
		}
		undefined = undefined || part.Result == "undefined"
		if part.Method != out.Method {
			out.Method = ""
		}
		if (out.Convergence == "" || out.Convergence == polynomial.SumConvergent) && part.Convergence != "" {
			out.Convergence = part.Convergence
		}
		own, _ := part.Conditions.([]string)
		for _, c := range own {
			if !slices.Contains(conditions, c) {
				conditions = append(conditions, c)
			}
		}
		for _, line := range strings.Split(part.Text, "\n")[1:] {
			if !strings.HasPrefix(line, "Note: this holds for ") {
				notes = append(notes, fmt.Sprintf("Note: entry %d: %s", i+1, strings.TrimPrefix(line, "Note: ")))
			}
		}
	}
	// each is the list of one field of the entries, "" when some entry does not have it.
	each := func(field func(*algebraJSON) string) string {
		next, missing := 0, false
		text, _ := overListEntries(list, func(string) (string, error) {
			value := field(parts[next])
			next++
			missing = missing || value == ""
			return value, nil
		})
		if missing {
			return ""
		}
		return text
	}
	out.Antiderivative = each(func(p *algebraJSON) string { return p.Antiderivative })
	if undefined {
		out.Result = "undefined"
		side := func(get func(*algebraJSON) string) string {
			return each(func(p *algebraJSON) string {
				if p.Result == "undefined" {
					return get(p)
				}
				return p.Result
			})
		}
		left, right := side(func(p *algebraJSON) string { return p.Left }), side(func(p *algebraJSON) string { return p.Right })
		if left != "" && right != "" {
			out.Left, out.Right = left, right
		}
	} else if value, _, ok := entryValues(list, parts); ok {
		out.Value = value
	}
	out.Matrix = matrixRows(out.Result)
	if len(conditions) > 0 {
		out.Conditions = conditions
		notes = append(notes, "Note: this holds for "+strings.Join(conditions, " and ")+".")
	}
	if len(notes) > 0 {
		out.Text = out.Result + "\n" + strings.Join(notes, "\n")
	}
}

// entryValues is the numeric value of a list, in the form that evalf gives it: {"list": [value, ...]}. It
// takes the values from parts and returns the parts that are left.
func entryValues(list string, parts []*algebraJSON) (value evalAnswerJSON, rest []*algebraJSON, ok bool) {
	entries, isList := polynomial.ListEntriesString(list)
	if !isList {
		number, ok := parts[0].Value.(evalValueJSON)
		return evalAnswerJSON{Re: number.Re, Im: number.Im}, parts[1:], ok
	}
	values := make([]evalAnswerJSON, len(entries))
	for i, entry := range entries {
		if values[i], parts, ok = entryValues(entry, parts); !ok {
			return evalAnswerJSON{}, nil, false
		}
	}
	return evalAnswerJSON{List: &values}, parts, true
}

// equationsOfLists returns the arguments of solve and nsolve with the operations on lists calculated, and
// an equation between lists replaced by one equation for each entry. A list without "=" is a list of
// expressions that are to be 0, as any expression is there.
func equationsOfLists(cmd *cobra.Command, args []string, out *algebraJSON) ([]string, error) {
	calculate := polynomial.CalculateListsString
	if listArgsPlain[cmd.Name()] {
		calculate = polynomial.CalculateListsPlainString
	}
	vars, _ := cmd.Flags().GetString("vars")
	var equations []string
	for _, arg := range args {
		sides := polynomial.EquationSides(arg)
		if len(sides) > 2 {
			equations = append(equations, arg) // the command says what is wrong with it
			continue
		}
		given := len(out.listsCalculated)
		sides, err := calculateListsBy(calculate, sides, out)
		if err != nil {
			return nil, err
		}
		calculated := out.listsCalculated[given:]
		for _, value := range calculated {
			if err := conditionsOnUnknowns(value.Conditions, args, vars); err != nil {
				return nil, errListDeclined{err}
			}
		}
		leaves, isList := listLeaves(sides[0])
		if len(sides) == 2 {
			right, rightList := listLeaves(sides[1])
			if a, b := listShape(sides[0]), listShape(sides[1]); !sameShape(sides[0], sides[1]) {
				return nil, errListDeclined{fmt.Errorf("the two sides of the equation do not have the same size: %s and %s", a, b)}
			}
			isList = isList || rightList
			for i := range right {
				leaves[i] += " = " + right[i]
			}
		}
		switch {
		case !isList && len(calculated) == 0:
			equations = append(equations, arg) // as it was given
		case isList && strings.TrimSpace(vars) == "" && len(leaves) != 1:
			return nil, errListDeclined{fmt.Errorf("an equation between lists is a system, here of %s: give the unknowns with --vars, as in --vars x,y", countText(len(leaves), "equation"))}
		default:
			equations = append(equations, leaves...)
		}
	}
	return equations, nil
}

func countText(n int, what string) string {
	if n == 1 {
		return "1 " + what
	}
	return fmt.Sprintf("%d %ss", n, what)
}

// conditionsOnUnknowns declines a calculation that needs something of an unknown, as inverse([[x]]) does: the
// solutions would have to be judged by it. The same holds for the points of critical, minimize and maximize, and
// for the terms of sum.
func conditionsOnUnknowns(conditions, args []string, vars string) error {
	unknowns := splitVarsFlag(vars)
	if len(unknowns) == 0 && len(args) == 2 {
		unknowns = []string{strings.TrimSpace(args[1])}
	}
	for _, condition := range conditions {
		symbols, _, err := polynomial.ExprSymbolsString(strings.Split(condition, " != ")[0])
		if err != nil {
			return fmt.Errorf("the lists need %s", condition)
		}
		for _, unknown := range unknowns {
			if slices.Contains(symbols, unknown) {
				return fmt.Errorf("the lists need %s, a condition on %s itself", condition, unknown)
			}
		}
	}
	return nil
}

// listLeaves are the entries of a list, row after row for a matrix, or the expression itself.
func listLeaves(expr string) (leaves []string, isList bool) {
	entries, isList := polynomial.ListEntriesString(expr)
	if !isList {
		return []string{strings.TrimSpace(expr)}, false
	}
	for _, entry := range entries {
		inner, _ := listLeaves(entry)
		leaves = append(leaves, inner...)
	}
	return leaves, true
}

// sameShape reports whether two expressions are lists of the same size, entry by entry, or both no lists.
func sameShape(a, b string) bool {
	left, leftList := polynomial.ListEntriesString(a)
	right, rightList := polynomial.ListEntriesString(b)
	if leftList != rightList || len(left) != len(right) {
		return false
	}
	for i := range left {
		if !sameShape(left[i], right[i]) {
			return false
		}
	}
	return true
}

// listShape names the size of a list for the reason of a declined equation.
func listShape(expr string) string {
	entries, isList := polynomial.ListEntriesString(expr)
	if !isList {
		return "a number"
	}
	if polynomial.IsMatrixString(expr) {
		columns, _ := polynomial.ListEntriesString(entries[0])
		return fmt.Sprintf("a %d by %d matrix", len(entries), len(columns))
	}
	if slices.ContainsFunc(entries, isListText) {
		sizes := make([]string, len(entries))
		for i, entry := range entries {
			sizes[i] = listShape(entry)
		}
		return "a list of " + strings.Join(sizes, ", ")
	}
	return fmt.Sprintf("a list of length %d", len(entries))
}
