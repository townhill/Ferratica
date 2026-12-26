package cmd

import (
	"fmt"
	"strings"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// The subcommands orthogonalize, qr and jordan. They share the flag --matrix and the conventions of the
// other matrix commands (linalg_cli.go); the arithmetic is polynomial/exact_orthogonal.go and
// exact_jordan.go.

// jordanBlockJSON is one entry of "blocks".
type jordanBlockJSON struct {
	Eigenvalue string `json:"eigenvalue"`
	Size       int    `json:"size"`
	// EigenvalueLaTeX is Eigenvalue in LaTeX (algebra_latex.go).
	EigenvalueLaTeX string `json:"eigenvalue_latex,omitempty"`
}

// givenDecimals reports whether the matrix as it was given has a decimal number.
func givenDecimals(cmd *cobra.Command) bool {
	given, _ := cmd.Flags().GetString("matrix")
	text, err := exprArgText(cmd, given)
	return err == nil && polynomial.HasDecimals(text)
}

// decimals replaces matrices by their values in float64, when all of them are numbers.
func decimals(matrices ...*[][]string) {
	values := make([][][]string, len(matrices))
	for i, m := range matrices {
		var ok bool
		if values[i], ok = polynomial.DecimalEntries(*m); !ok {
			return
		}
	}
	for i, m := range matrices {
		*m = values[i]
	}
}

const decimalsHelp = `
A matrix with a decimal number in it is read exactly, and the results are printed as decimal numbers,
correct to the last digit. With a symbol in it they stay exact.`

func init() {
	matrixCommand("orthogonalize --matrix MATRIX", "Orthonormal basis of the row space, by Gram-Schmidt",
		`Gram-Schmidt orthogonalization of the rows, in their order. "basis" holds the vectors with length 1,
and "orthogonal" a positive multiple of each without the root: for rational numbers the one with
integer entries without a common factor.
  ferratica orthogonalize --matrix "[[1,1,0],[1,0,1]]"
  [[sqrt(2)/2, sqrt(2)/2, 0], [sqrt(6)/6, -sqrt(6)/6, sqrt(6)/3]]
A row that depends on the rows before it is left out, and "dependent_rows" lists these rows, counted
from 0:
  ferratica orthogonalize --matrix "[[3,4],[6,8],[0,1]]"
  [[3/5, 4/5], [-4/5, 3/5]]
  dependent rows: 1
The symbols are real here, and the product of u and v is the sum of u_i * conjugate(v_i). An entry
that is not known to be real, such as sqrt(x), is declined; a complex number such as 1+2*i is not.
`+decimalsHelp,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixOrthogonalizeExact(matrix)
			if err != nil {
				return err
			}
			if givenDecimals(cmd) {
				decimals(&res.Basis, &res.Orthogonal)
			}
			out.Basis, out.Orthogonal, out.DependentRows, out.Result = res.Basis, res.Orthogonal, res.Dependent, matrixText(res.Basis)
			out.Text = out.Result
			if len(res.Dependent) > 0 {
				out.Text += "\ndependent rows: " + strings.Trim(strings.ReplaceAll(fmt.Sprint(res.Dependent), " ", ", "), "[]")
			}
			setConditions(out, res.Conditions)
			return nil
		})

	matrixCommand("qr --matrix MATRIX", "QR decomposition of a matrix",
		`"q" and "r" with matrix = q * r: the columns of q are orthonormal, and r is upper triangular with a
positive diagonal, which makes the two unique. "result" is the list of the two.
  ferratica qr --matrix "[[3,1],[4,2]]"
  q = [[3/5, -4/5], [4/5, 3/5]]
  r = [[5, 11/5], [0, 2/5]]
For complex entries, orthonormal is with conjugates. Mathematica's QRDecomposition gives the conjugate
transpose of this q, with the orthonormal vectors in its rows, and the same r up to signs.
The columns of the matrix must be independent; it may have more rows than columns, and q then has its
size. Otherwise the matrix is declined, and the reason names the first dependent column. The symbols
are real, as for orthogonalize.
`+decimalsHelp,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixQRExact(matrix)
			if err != nil {
				return err
			}
			if givenDecimals(cmd) {
				decimals(&res.Q, &res.R)
			}
			q, r := matrixText(res.Q), matrixText(res.R)
			out.Q, out.R, out.Result = res.Q, res.R, vectorText([]string{q, r})
			out.Text = "q = " + q + "\nr = " + r
			setConditions(out, res.Conditions)
			return nil
		})

	matrixCommand("jordan --matrix MATRIX", "Jordan form of a square matrix",
		`"s" and "j" with matrix = s * j * s^(-1). j has the eigenvalues on its diagonal and a 1 above the
diagonal inside each block, and the columns of s are the eigenvectors and generalized eigenvectors.
"blocks" lists the "eigenvalue" and the "size" of each block, in the order of the diagonal. "result"
is the list of s and j.
  ferratica jordan --matrix "[[3,1],[-1,1]]"
  s = [[1, 1], [-1, 0]]
  j = [[2, 1], [0, 2]]
Eigenvalues come in the order of eigenvectors, and the blocks of one eigenvalue from the largest down.
Before anything is printed, matrix * s = s * j and the independence of the columns of s are checked in
exact arithmetic. When some eigenvalue has no expression in radicals, the matrix is declined with
status "unsupported". With symbols, the conditions also keep the eigenvalues distinct.`,
		func(matrix string, cmd *cobra.Command, out *algebraJSON) error {
			res, err := polynomial.MatrixJordanExact(matrix)
			if err != nil {
				return err
			}
			for _, b := range res.Blocks {
				out.Blocks = append(out.Blocks, jordanBlockJSON{Eigenvalue: b.Eigenvalue, Size: b.Size})
			}
			s, j := matrixText(res.S), matrixText(res.J)
			out.S, out.J, out.Result = res.S, res.J, vectorText([]string{s, j})
			out.Text = "s = " + s + "\nj = " + j
			setConditions(out, res.Conditions)
			return nil
		})
}
