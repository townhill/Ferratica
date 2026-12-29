package cmd

import (
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The parts of the commands on matrices that are not in algebra_cli.go.

const numericEigenvaluesHelp = `With --numeric the eigenvalues of a matrix of numbers are given in decimals, also where no closed form
exists. "values" has one entry for each, with "value", its parts "real" and "imag", and:
  rational entries, up to 40 rows   the roots of the exact characteristic polynomial, with their
                                    "multiplicity"; "certain_digits" of them are proved
  other entries                     floating-point numbers from the QR iteration, repeated by their
                                    multiplicity, with "residual" = |A*v - value*v|/|A| for the
                                    eigenvector v that was found
"method" says which of the two it was, and --digits asks for more digits of the first kind.
  ferratica eigenvalues --numeric --digits 30 --matrix "[[1,2,0],[0,3,1],[1,1,1]]"`

// maxEigenDigits bounds --digits of eigenvalues.
const maxEigenDigits = 1000

func numericEigenvalues(cmd *cobra.Command, matrix string, out *algebraJSON) error {
	digits, _ := cmd.Flags().GetInt("digits")
	if digits < 1 || digits > maxEigenDigits {
		return badInput("--digits takes a number from 1 to %d", maxEigenDigits)
	}
	res, err := polynomial.MatrixEigenvaluesNumeric(matrix, digits)
	if err != nil {
		return err
	}
	texts := make([]string, len(res.Values))
	for i, v := range res.Values {
		texts[i] = v.Value
	}
	out.Values, out.Method = res.Values, res.Method
	out.Result = "[" + strings.Join(texts, ", ") + "]"
	return nil
}

const matrixExpHelp = `exp(t*M) for a matrix M without t: the matrix X(t) with X' = M*X and X = 1 at t = 0. The solution of
x' = M*x with x(0) = v is X*v.
  ferratica matrixexp --matrix "[[0,1],[-1,0]]"
  [[cos(t), sin(t)], [-sin(t), cos(t)]]
  ferratica matrixexp --matrix "[[2,1],[0,2]]" --var x
  [[exp(2*x), x*exp(2*x)], [0, exp(2*x)]]
--var names the variable, which must not be a symbol of the matrix. exp(M) itself is the value at 1.
It is found from the characteristic polynomial, whose irreducible factors must have degree 1 or 2;
any other matrix is declined, and the reason names the factor. Both defining equations are checked
exactly before anything is printed. With symbols, "conditions" keeps apart the eigenvalues that are
different in general.
A power of a matrix with a symbol for a whole number is found in the same way, by simplify:
  ferratica simplify "[[1,1],[0,1]]^n"
  [[1, n], [0, 1]]`

func matrixExpOp(matrix string, cmd *cobra.Command, out *algebraJSON) error {
	variable, _ := cmd.Flags().GetString("var")
	res, err := polynomial.MatrixExpString(matrix, variable)
	if err != nil {
		return err
	}
	out.Matrix, out.Variable, out.Result = res.Matrix, variable, matrixText(res.Matrix)
	setConditions(out, res.Conditions)
	return nil
}
