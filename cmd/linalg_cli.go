package cmd

import (
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The exact matrix subcommands inverse, rref, nullspace, charpoly, eigenvectors and linsolve, and
// the several-unknowns form of solve (solve ... --vars x,y). They share the conventions of
// algebra_cli.go; the arithmetic is polynomial/exact_linalg.go, exact_eigen.go and
// solve_system.go.

const matrixCommonHelp = `The matrix is given as rows, "[[a,b],[c,d]]", as for det and eigenvalues, or as an expression whose
value is a matrix (see simplify): "2*[[1,2],[3,4]]", "transpose([[1,2],[3,4]])". The arithmetic is
exact: a result is never rounded, and JSON carries every entry as a string in the input syntax.

The entries are numbers, rational functions of symbols, and expressions with functions, roots and the
imaginary unit i: sin(t), exp(2*t), sqrt(a^2+b^2), sqrt(2). For functions, sin(u)^2 + cos(u)^2 = 1,
the addition formulas, the powers of exp and the definition of a root are used to find what is 0. What
is divided by must be shown not to be 0 for all values of the symbols, by its value at a point; where
neither can be shown, as for log(4) - 2*log(2), the matrix is declined with status "unsupported".

Symbols are parameters that may take any complex value. A result that divides by an expression
in them holds only where that expression is nonzero, and says so: "conditions" lists what must
hold, such as "a*d - b*c != 0", and text output prints them on a line after the result. Without
that field the result holds as it stands.`

// orderedValues is a JSON object whose keys keep the order of --vars.
type orderedValues struct{ keys, values []string }

func (o orderedValues) MarshalJSON() ([]byte, error) {
	var b strings.Builder
	b.WriteByte('{')
	for i, k := range o.keys {
		if i > 0 {
			b.WriteByte(',')
		}
		key, err := json.Marshal(k)
		if err != nil {
			return nil, err
		}
		value, err := json.Marshal(o.values[i])
		if err != nil {
			return nil, err
		}
		b.Write(key)
		b.WriteByte(':')
		b.Write(value)
	}
	b.WriteByte('}')
	return []byte(b.String()), nil
}

// eigenspaceJSON is one entry of "eigenspaces".
type eigenspaceJSON struct {
	Eigenvalue            string     `json:"eigenvalue"`
	Multiplicity          int        `json:"multiplicity"`
	GeometricMultiplicity int        `json:"geometric_multiplicity"`
	Basis                 [][]string `json:"basis"`
	// The eigenvalue and the basis once more, in LaTeX (algebra_latex.go).
	EigenvalueLaTeX string     `json:"eigenvalue_latex,omitempty"`
	BasisLaTeX      [][]string `json:"basis_latex,omitempty"`
}

// exactErr turns an input the operation cannot be applied to into status "error"; anything else
// the operation reports is a declined problem.
func exactErr(err error) error {
	var in *polynomial.ExactInputError
	if errors.As(err, &in) {
		return badInput("%s", in.Msg)
	}
	return err
}

func vectorText(v []string) string { return "[" + strings.Join(v, ", ") + "]" }

func matrixText(rows [][]string) string {
	parts := make([]string, len(rows))
	for i, row := range rows {
		parts[i] = vectorText(row)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// setConditions fills "conditions" and appends them to the text output.
func setConditions(out *algebraJSON, conditions []string) {
	if out.Text == "" {
		out.Text = out.Result
	}
	if len(conditions) == 0 {
		return
	}
	out.Conditions = conditions
	out.Text += "\nconditions: " + strings.Join(conditions, ", ")
}

// affineText writes particular + c1*v1 + ... + ck*vk with the given names of the constants.
func affineText(particular []string, basis [][]string, constants []string) string {
	text := vectorText(particular)
	for k, v := range basis {
		text += " + " + constants[k] + "*" + vectorText(v)
	}
	return text
}

// matrixCommand registers a subcommand that takes a matrix in --matrix and nothing else.
func matrixCommand(use, short, long string, op func(matrix string, cmd *cobra.Command, out *algebraJSON) error) *cobra.Command {
	c := newAlgebraCommand(use, short, long+"\n\n"+matrixCommonHelp, 0, 0,
		func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			matrix, err := matrixFlag(cmd, out)
			if err != nil {
				return err
			}
			return exactErr(op(matrix, cmd, out))
		})
	c.Flags().String("matrix", "", `The matrix, as rows: "[[a,b],[c,d]]"`)
	return c
}

func init() {
	matrixCommand("inverse --matrix MATRIX", "Exact inverse of a square matrix",
		`"matrix" holds the inverse and "determinant" the determinant of the given matrix.
  ferratica inverse --matrix "[[1,2],[3,4]]"
  [[-2, 1], [3/2, -1/2]]
A matrix whose determinant is zero is declined with status "unsupported" and the error
"singular". With symbols, the inverse holds where the determinant does not vanish:
  ferratica inverse --matrix "[[a,b],[c,d]]"
  [[d/(a*d - b*c), -b/(a*d - b*c)], [-c/(a*d - b*c), a/(a*d - b*c)]]
  conditions: a*d - b*c != 0
The inverse is computed from the determinant and the adjugate (Faddeev-LeVerrier), so the
determinant is the only expression divided by, and the product matrix * inverse is checked to be
the identity before anything is printed.`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixInverseExact(matrix)
			if errors.Is(err, polynomial.ErrExactSingular) {
				return errors.New("singular")
			}
			if err != nil {
				return err
			}
			out.Matrix, out.Determinant, out.Result = res.Matrix, res.Determinant, matrixText(res.Matrix)
			setConditions(out, res.Conditions)
			return nil
		})

	matrixCommand("rref --matrix MATRIX", "Reduced row echelon form of a matrix",
		`"matrix" holds the reduced row echelon form, "rank" the rank and "pivots" the pivot columns,
counted from 0. The matrix may be rectangular.
  ferratica rref --matrix "[[1,2,5],[3,4,6]]"
  [[1, 0, -4], [0, 1, 9/2]]
With symbols, each pivot divided by is a condition, and the form, the rank and the pivot columns
hold where all of them are nonzero. In each column the pivot is a number when there is one, so
that no condition arises needlessly:
  ferratica rref --matrix "[[a,b],[c,d]]"
  [[1, 0], [0, 1]]
  conditions: a != 0, a*d - b*c != 0`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixRREFExact(matrix)
			if err != nil {
				return err
			}
			out.Matrix, out.Rank, out.Pivots, out.Result = res.Matrix, &res.Rank, res.Pivots, matrixText(res.Matrix)
			setConditions(out, res.Conditions)
			return nil
		})

	matrixCommand("nullspace --matrix MATRIX", "Basis of the null space of a matrix",
		`"basis" lists the vectors of a basis of {v : matrix * v = 0}, and "rank" is the rank of the
matrix; the basis has (number of columns - rank) vectors and is empty when only the zero vector
is in the null space.
  ferratica nullspace --matrix "[[1,2],[2,4]]"
  [[-2, 1]]
The basis is read off the reduced row echelon form: one vector for each column without a pivot,
with 1 in that position, so the vectors are independent and span. Each is multiplied by the
matrix and checked to give zero. With symbols the basis holds under the conditions of rref.`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixNullspaceExact(matrix)
			if err != nil {
				return err
			}
			out.Basis, out.Rank, out.Result = res.Basis, &res.Rank, matrixText(res.Basis)
			setConditions(out, res.Conditions)
			return nil
		})

	charpolyCmd := matrixCommand("charpoly --matrix MATRIX [--var lambda]", "Characteristic polynomial of a square matrix",
		`The polynomial det(lambda*I - A), which is monic: the convention of the REPL's matrix_charpoly.
"variable" names its variable and "coefficients" lists its coefficients from the constant term
up, the last being 1.
  ferratica charpoly --matrix "[[1,2],[3,4]]"
  lambda^2 - 5*lambda - 2
--var names the variable (default lambda). It must not be a symbol of the matrix:
  ferratica charpoly --matrix "[[1,2],[3,4]]" --var t`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			variable, _ := cmd.Flags().GetString("var")
			res, err := polynomial.MatrixCharpolyExact(matrix, variable)
			if err != nil {
				return err
			}
			out.Result, out.Variable, out.Coefficients = res.Polynomial, res.Variable, res.Coefficients
			setConditions(out, res.Conditions)
			return nil
		})
	charpolyCmd.Flags().String("var", "lambda", "The variable of the polynomial")

	matrixExpCmd := matrixCommand("matrixexp --matrix MATRIX [--var t]", "Exponential of a square matrix times a variable", matrixExpHelp, matrixExpOp) // matrix_cli.go
	matrixExpCmd.Flags().String("var", "t", "The variable t of exp(t*M)")

	matrixCommand("eigenvectors --matrix MATRIX", "Eigenvalues and eigenspaces of a square matrix",
		`"eigenspaces" lists every distinct eigenvalue with its "multiplicity" (algebraic: as a root of
the characteristic polynomial), its "geometric_multiplicity" (the dimension of its eigenspace)
and a "basis" of the eigenspace. Eigenvalues in the field of the entries come first, in
increasing order when they are numbers; the others follow, in the order of solve.
  ferratica eigenvectors --matrix "[[-3,2],[2,-3]]"
  eigenvalue -5, multiplicity 1: [[-1, 1]]
  eigenvalue -1, multiplicity 1: [[1, 1]]
A matrix is diagonalizable exactly when every geometric multiplicity equals the multiplicity;
[[1,1],[0,1]] has the eigenvalue 1 of multiplicity 2 with a one-dimensional eigenspace.
Irrational and complex eigenvalues are roots of an irreducible factor of the characteristic
polynomial; the eigenspace is computed once in the field that factor defines, and written out
for each root as solve prints it (the imaginary unit as sqrt(-1)):
  ferratica eigenvectors --matrix "[[0,1],[-1,0]]"
Every vector is checked by (matrix - eigenvalue*I) * v = 0 in exact arithmetic. When some
eigenvalue has no expression in radicals (in general from degree 5 on), the whole problem is
declined with status "unsupported": a partial list is never printed. With symbols, the
conditions also say where the listed eigenvalues stay distinct.`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixEigenvectorsExact(matrix)
			if err != nil {
				return err
			}
			spaces := make([]eigenspaceJSON, len(res.Spaces))
			parts, lines := make([]string, len(res.Spaces)), make([]string, len(res.Spaces))
			for i, s := range res.Spaces {
				spaces[i] = eigenspaceJSON{Eigenvalue: s.Eigenvalue, Multiplicity: s.Multiplicity, GeometricMultiplicity: len(s.Basis), Basis: s.Basis}
				parts[i] = fmt.Sprintf("[%s, %d, %s]", s.Eigenvalue, s.Multiplicity, matrixText(s.Basis))
				lines[i] = fmt.Sprintf("eigenvalue %s, multiplicity %d: %s", s.Eigenvalue, s.Multiplicity, matrixText(s.Basis))
			}
			out.Eigenspaces = spaces
			out.Result = "[" + strings.Join(parts, ", ") + "]"
			out.Text = strings.Join(lines, "\n")
			setConditions(out, res.Conditions)
			return nil
		})

	linsolveCmd := matrixCommand("linsolve --matrix MATRIX --rhs VECTOR", "Solve the linear system matrix * x = rhs exactly",
		`--rhs is the right-hand side, a list with one entry for each row: "[3,1]". The matrix may be
rectangular. "consistent" says whether the system has a solution, and there are three cases:
  one solution         "solutions" holds the one solution vector
  no solution          "consistent" is false and "solutions" is empty; this is a result, not a
                       declined problem
  infinitely many      "particular" is one solution and "basis" a basis of the solutions of
                       matrix * v = 0; every solution is particular + c1*v1 + ... + ck*vk, and
                       there is no "solutions" field. "constants" names c1, ..., ck: the first
                       of c1, c2, c3, ... that the matrix and the right-hand side do not use
  ferratica linsolve --matrix "[[1,1],[1,-1]]" --rhs "[3,1]"
  [2, 1]
  ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[3,6]"
  [3, 0] + c1*[-1, 1]
  ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[c1,2*c1]"
  [c1, 0] + c2*[-1, 1]
"rank" is the rank of the matrix. The particular solution is checked against matrix * x = rhs
and each basis vector against matrix * v = 0. With symbols, the case and the formulas hold under
the conditions listed.`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			rhs, _ := cmd.Flags().GetString("rhs")
			given := matrix
			if len(out.listsCalculated) > 0 {
				given, _ = cmd.Flags().GetString("matrix")
			}
			out.Input = map[string]string{"matrix": given, "rhs": rhs}
			if strings.TrimSpace(rhs) == "" {
				return badInput(`--rhs is required: the right-hand side, such as "[3,1]"`)
			}
			rhs, err := exprArgText(cmd, rhs)
			if err != nil {
				return errAlgebraInput{err}
			}
			calculated, err := calculateLists([]string{rhs}, out)
			if err != nil {
				return err
			}
			rhs = calculated[0]
			res, err := polynomial.LinearSolveExact(matrix, rhs)
			if err != nil {
				return err
			}
			out.Consistent, out.Rank = &res.Consistent, &res.Rank
			switch {
			case !res.Consistent:
				out.Solutions, out.Result, out.Text = [][]string{}, "[]", "no solution"
			case len(res.Basis) == 0:
				out.Solutions, out.Result = [][]string{res.Particular}, vectorText(res.Particular)
			default:
				out.Particular, out.Basis, out.Constants = res.Particular, res.Basis, res.Constants
				out.Result = affineText(res.Particular, res.Basis, res.Constants)
			}
			setConditions(out, res.Conditions)
			return nil
		})
	linsolveCmd.Flags().String("rhs", "", `The right-hand side, as a list: "[3,1]"`)
}

// solveSystemHelp is the part of the long help of solve about --vars.
const solveSystemHelp = `
Systems. With --vars the arguments are all equations, and they are solved together for the
unknowns named:
  ferratica solve "x + y = 3" "x - y = 1" --vars x,y
  x = 2, y = 1
"variables" repeats the unknowns in the order of --vars, and "solutions" lists one object for
each solution, with the value of every unknown: [{"x": "2", "y": "1"}]. This form is used
whenever --vars is given, also with one unknown. The other symbols are parameters. The
solutions are sought over the complex numbers, as for one equation: solve "x^2 + 1" x lists
-sqrt(-1) and sqrt(-1), and so does a system.
  Linear systems are solved by exact row reduction (as linsolve), also with functions such as
exp(-2) and cos(4) among the coefficients. "consistent" is false and
"solutions" empty when there is no solution. When there are infinitely many, "solutions" is
absent, "particular" is one solution and "basis" a basis of the solutions of the homogeneous
system, both as objects by unknown; every solution is particular + c1*v1 + ... + ck*vk.
"constants" lists the names of c1, ..., ck in the order of "basis": the first of c1, c2, c3, ...
that the equations and --vars do not use.
  ferratica solve "x + y = c1" "2*x + 2*y = 2*c1" --vars x,y
  [x, y] = [c1, 0] + c2*[-1, 1]
  Polynomial systems with finitely many solutions are solved from a lexicographic Groebner
basis, last unknown first: each unknown is a root of the gcd of the basis polynomials in it at
the values found so far, and roots that are not rational are written as solve writes them. The
list is complete, and each solution is substituted into the equations and checked exactly.
Solutions that are numbers are listed in increasing order of the first unknown, then of the
second, and so on (by real part, then imaginary part).
  ferratica solve "x^2 + y^2 = 2" "x = y" --vars x,y
  x = -1, y = -1
  x = 1, y = 1
With parameters, "conditions" lists what the solution set assumes, such as "a != 0"; where a
condition fails the set may be different, and even infinite.
  ferratica solve "a*x - b*x*y = 0" "d*x*y - c*y = 0" --vars x,y
  Polynomial systems with infinitely many solutions are given as families. An unknown that a
family leaves free is its own value there, the others are expressions in the free ones, and
"free" lists the free unknowns of each solution: [["y"], []]. Every value of them gives a
solution, except where a condition of that solution fails: "solution_conditions" lists those for
each solution, such as [["y != 0"], []]. Both fields are absent when they would hold nothing.
All families are listed, and none that lies inside another one.
  ferratica solve "x*y = z" --vars x,y,z
  x = z/y, y free, z free (y != 0)
  x free, y = 0, z = 0
  Denominators with an unknown are cleared, and solutions at which one of them is zero are
dropped: solve "1/x + y = 2" "x - y = 0" --vars x,y gives x = 1, y = 1.
  Equations that are polynomial in functions of the unknowns (a root, exp, log, sin, cos, tan,
asin, acos, atan) are solved by substitution, for each function a new unknown, when every step
can be reversed. Roots and logarithms are the principal ones, so sqrt(x) = -2 has no solution.
General solutions have integer parameters, listed in "parameters" and named n, k, m, N, K, M as
far as those names are free; what a solution needs of them is in "solution_conditions".
  ferratica solve "1/(2*sqrt(x)) = l" "1/(2*sqrt(y)) = l" "x + y = 1" --vars x,y,l
  x = 1/2, y = 1/2, l = sqrt(1/2)
  ferratica solve "sin(x)/x = 0" "y = 1" --vars x,y
  x = 2*n*pi, y = 1 (n != 0)
  x = 2*n*pi + pi, y = 1
"method" is "linear"; "groebner", for polynomial systems and denominators; "substitution", for
functions of the unknowns; or "single", one equation in one unknown solved as without --vars.
  Status "unsupported" is given, with the reason, for: equations that tie an unknown to a
function of itself, as exp(x) = y with x + y = 1 does, which has infinitely many complex
solutions besides x = 0, y = 1; a root or logarithm whose principal value depends on a symbol or
a free unknown; roots with no expression in radicals; solutions that need a factorization over
an algebraic extension; an exponent with a symbol, abs and other functions; and systems that
reach a work limit. Nothing is solved numerically (nsolve --vars does that), and a partial list
of solutions is never printed.`

// systemArgs reads the unknowns of --vars and checks that every argument is an equation, for solve
// and nsolve.
func systemArgs(cmd *cobra.Command, args []string) ([]string, error) {
	varsFlag, _ := cmd.Flags().GetString("vars")
	vars := splitVarsFlag(varsFlag)
	if len(vars) == 0 {
		return nil, badInput("--vars names no unknown: give them as --vars x,y")
	}
	if err := needVar(vars...); err != nil {
		return nil, err
	}
	if err := refuseCases(cmd.Name()+" --vars", args); err != nil {
		return nil, err
	}
	for _, eq := range args {
		sides := polynomial.EquationSides(eq)
		if len(sides) > 2 {
			return nil, badInput("more than one = in %s", quoteBrief(eq))
		}
		// "solve EQ x --vars x" mixes the two forms: the bare x would be read as the equation
		// x = 0 and silently change the solution set.
		if len(sides) == 1 && slices.Contains(vars, strings.TrimSpace(eq)) {
			return nil, badInput("with --vars every argument is an equation, and %s is an unknown: leave it out, or write \"%s = 0\"",
				quoteBrief(eq), strings.TrimSpace(eq))
		}
		if err := needExpr(sides...); err != nil {
			return nil, err
		}
	}
	return vars, nil
}

// solveSystemOp is solve with --vars.
// assumeSystem leaves out the solutions that the assumptions about the unknowns exclude, and adds what
// they leave open to the conditions.
func assumeSystem(res *polynomial.SystemSolution, assumptions []string) {
	if res.Solutions == nil && res.Particular != nil {
		// particular + c1*basis1 + ...: the conditions are on the constants.
		values := slices.Clone(res.Particular)
		for i, v := range res.Basis {
			for j := range values {
				values[j] += " + " + res.Constants[i] + "*(" + v[j] + ")"
			}
		}
		open, excluded := polynomial.PointUnderAssumptions(assumptions, res.Variables, values, nil, nil)
		if !excluded {
			res.Conditions = append(res.Conditions, open...)
			return
		}
		res.Solutions, res.Particular, res.Basis, res.Constants = [][]string{}, nil, nil, nil
		return
	}
	solutions, free, conditions := [][]string{}, [][]string{}, make([][]string, 0, len(res.Solutions))
	conditional := false
	for i, s := range res.Solutions {
		var own []string
		if res.SolutionConditions != nil {
			own = res.SolutionConditions[i]
		}
		open, excluded := polynomial.PointUnderAssumptions(assumptions, res.Variables, s, own, res.Parameters)
		if excluded {
			continue
		}
		conditional = conditional || len(open) > 0
		solutions, conditions = append(solutions, s), append(conditions, append([]string{}, open...))
		if res.Free != nil {
			free = append(free, res.Free[i])
		}
	}
	res.Solutions = solutions
	if res.Free != nil {
		res.Free = free
	}
	if res.SolutionConditions = nil; conditional {
		res.SolutionConditions = conditions
	}
}

func solveSystemOp(cmd *cobra.Command, args []string, out *algebraJSON) error {
	vars, err := systemArgs(cmd, args)
	if err != nil {
		return err
	}
	limit, _ := cmd.Flags().GetDuration("time-limit")
	res, err := withinTimeLimit(limit, func() (*polynomial.SystemSolution, error) {
		return polynomial.SolveSystemStrings(args, vars)
	})
	if err != nil {
		return exactErr(err)
	}
	if len(out.Assumptions) > 0 {
		assumeSystem(res, out.Assumptions)
	}
	object := func(values []string) orderedValues { return orderedValues{keys: res.Variables, values: values} }
	// line writes one solution: "x = 1/y, y free (y != 0)".
	line := func(i int) string {
		var free, conditions []string
		if res.Free != nil {
			free = res.Free[i]
		}
		if res.SolutionConditions != nil {
			conditions = res.SolutionConditions[i]
		}
		parts := make([]string, len(res.Variables))
		for j, v := range res.Solutions[i] {
			if parts[j] = res.Variables[j] + " = " + v; slices.Contains(free, res.Variables[j]) {
				parts[j] = res.Variables[j] + " free"
			}
		}
		text := strings.Join(parts, ", ")
		if len(conditions) > 0 {
			text += " (" + strings.Join(conditions, ", ") + ")"
		}
		return text
	}
	out.Variables, out.Consistent, out.Method = res.Variables, &res.Consistent, res.Method
	switch {
	case res.Solutions != nil:
		objects, lines := make([]orderedValues, len(res.Solutions)), make([]string, len(res.Solutions))
		for i, s := range res.Solutions {
			objects[i], lines[i] = object(s), line(i)
		}
		out.Solutions, out.Result, out.Text = objects, matrixText(res.Solutions), strings.Join(lines, "\n")
		out.Free, out.SolutionConditions = res.Free, res.SolutionConditions
		if len(res.Parameters) > 0 {
			out.Parameters = res.Parameters
		}
		if len(res.Solutions) == 0 {
			out.Text = "no solution"
		}
	default:
		basis := make([]orderedValues, len(res.Basis))
		for i, v := range res.Basis {
			basis[i] = object(v)
		}
		out.Particular, out.Basis = object(res.Particular), basis
		out.Constants = res.Constants
		out.Result = affineText(res.Particular, res.Basis, res.Constants)
		out.Text = vectorText(res.Variables) + " = " + out.Result
	}
	if res.Conditions, err = polynomial.OpenConditions(res.Conditions); err != nil {
		return err
	}
	setConditions(out, res.Conditions)
	return nil
}
