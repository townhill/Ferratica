package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/cmplx"
	"strconv"
	"strings"

	"ferratica/internal/ball"
)

// Eigenvalues: exactly, as roots of the characteristic polynomial (MatrixEigenvaluesExact), and as decimal numbers
// (MatrixEigenvaluesNumeric).

// eigenvaluesPlain is the largest order for which the characteristic polynomial of a matrix with symbols keeps the
// form of MatrixCharpolyString, since the form of the eigenvalues follows it.
const eigenvaluesPlain = 3

// MatrixEigenvaluesExact are the distinct eigenvalues as expressions.
func MatrixEigenvaluesExact(matrixRaw string) ([]string, error) {
	const unknown = "eigenvalueUnknown"
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return nil, err
	}
	if err := requireSquareMatrix(A, "eigenvalues"); err != nil {
		return nil, err
	}
	charpoly := ""
	if _, numbers := ratEntries(A); numbers || len(A) > eigenvaluesPlain {
		if exact, err := MatrixCharpolyExact(matrixRaw, unknown); err == nil {
			charpoly = exact.Polynomial
		}
	}
	if charpoly == "" {
		if charpoly, err = MatrixCharpolyString(matrixRaw, unknown); err != nil {
			return nil, err
		}
	}
	res, err := SolveEquationString(charpoly, unknown)
	if err != nil {
		reason := fmt.Sprintf("the eigenvalues are the roots of the characteristic polynomial, and no closed form was found for all of them: %v", err)
		if exact, err := MatrixCharpolyExact(matrixRaw, "lambda"); err == nil {
			reason = fmt.Sprintf("the eigenvalues are the roots of %s in lambda, and no closed form was found for all of them", exact.Polynomial)
		}
		return nil, errors.New(reason + "; eigenvalues --numeric gives decimal values for a matrix of numbers")
	}
	return res.Solutions, nil
}

// ratEntries are the entries as rational numbers.
func ratEntries(A [][]string) ([][]*big.Rat, bool) {
	Q := make([][]*big.Rat, len(A))
	for i, row := range A {
		Q[i] = make([]*big.Rat, len(row))
		for j, entry := range row {
			var ok bool
			if Q[i][j], ok = evalNumericRatMust(entry); !ok {
				return nil, false
			}
		}
	}
	return Q, true
}

// NumericEigenvalue is an eigenvalue in decimals.
type NumericEigenvalue struct {
	Value string `json:"value"`
	Real  string `json:"real"`
	Imag  string `json:"imag"`
	// Multiplicity is the algebraic multiplicity where it is known, by the exact characteristic polynomial.
	Multiplicity int `json:"multiplicity,omitempty"`
	// Residual is |A*v - value*v|/|A| for the unit vector v that was found with a floating-point eigenvalue.
	Residual *float64 `json:"residual,omitempty"`
	// Certain is the number of digits that are proved, in the real and in the imaginary part.
	Certain int `json:"certain_digits,omitempty"`
}

// NumericEigenvalues are the eigenvalues of a matrix of numbers. Method is "certified roots of the characteristic
// polynomial" or "QR iteration in floating point".
type NumericEigenvalues struct {
	Method string
	Values []NumericEigenvalue
}

const (
	eigenCertifiedMethod = "certified roots of the exact characteristic polynomial"
	eigenQRMethod        = "QR iteration in floating point"
	// eigenCertifiedOrder is the largest order for which the exact way is taken.
	eigenCertifiedOrder = 40
	eigenBallWork       = int64(2e9)
	eigenMaxPrecision   = 1 << 14
	eigenFloatDigits    = 15
)

// MatrixEigenvaluesNumeric finds the eigenvalues in decimals. Those of a matrix of rational numbers are the roots of
// its exact characteristic polynomial, enclosed in ball arithmetic: all digits given are proved. Those of any other
// matrix of numbers, sqrt(2) and i among them, come from the QR iteration in double precision, each with its residual.
func MatrixEigenvaluesNumeric(matrixRaw string, digits int) (*NumericEigenvalues, error) {
	A, err := parseSymbolicMatrix(matrixRaw)
	if err != nil {
		return nil, err
	}
	if err := requireSquareMatrix(A, "eigenvalues"); err != nil {
		return nil, err
	}
	if Q, numbers := ratEntries(A); numbers && len(A) <= eigenCertifiedOrder {
		if values, err := certifiedEigenvalues(Q, digits); err == nil {
			return &NumericEigenvalues{Method: eigenCertifiedMethod, Values: values}, nil
		} else if digits > eigenFloatDigits {
			return nil, err
		}
	} else if digits > eigenFloatDigits {
		return nil, fmt.Errorf("more than %d digits are given for a matrix of rational numbers of up to %d rows", eigenFloatDigits, eigenCertifiedOrder)
	}
	M := make([][]complex128, len(A))
	for i, row := range A {
		M[i] = make([]complex128, len(row))
		for j, entry := range row {
			z, ok := dfEvaluate(entry, map[string]complex128{})
			if !ok || cmplx.IsNaN(z) || cmplx.IsInf(z) {
				return nil, fmt.Errorf("the entry %s of the matrix is not a number, and decimal eigenvalues need numbers", entry)
			}
			M[i][j] = z
		}
	}
	values, _, err := complexEigenvalues(M)
	if err != nil {
		return nil, err
	}
	out := &NumericEigenvalues{Method: eigenQRMethod}
	for _, z := range values {
		residual := eigenResidual(M, z)
		out.Values = append(out.Values, numericEigenvalue(floatDecimal(real(z), digits), floatDecimal(imag(z), digits), NumericEigenvalue{Residual: &residual}))
	}
	return out, nil
}

func floatDecimal(x float64, digits int) string {
	if x == 0 {
		return "0"
	}
	return plainDecimal(strconv.FormatFloat(x, 'e', digits-1, 64))
}

// plainDecimal writes 1.25000e+01 as 12.5000, unless that takes zeros that are no digits of the number.
func plainDecimal(text string) string {
	mantissa, power, found := strings.Cut(text, "e")
	exponent, err := strconv.Atoi(power)
	if !found || err != nil {
		return text
	}
	sign := ""
	if mantissa[0] == '-' {
		sign, mantissa = "-", mantissa[1:]
	}
	digits := strings.Replace(mantissa, ".", "", 1)
	switch {
	case exponent < -5 || exponent >= len(digits):
		return fmt.Sprintf("%s%s*10^(%d)", sign, mantissa, exponent)
	case exponent < 0:
		return sign + "0." + strings.Repeat("0", -exponent-1) + digits
	case exponent == len(digits)-1:
		return sign + digits
	}
	return sign + digits[:exponent+1] + "." + digits[exponent+1:]
}

// numericEigenvalue fills in the texts of a value.
func numericEigenvalue(re, im string, v NumericEigenvalue) NumericEigenvalue {
	v.Real, v.Imag = re, im
	switch {
	case im == "0":
		v.Value = re
	case re == "0" && im[0] == '-':
		v.Value = "-" + im[1:] + "*i"
	case re == "0":
		v.Value = im + "*i"
	case im[0] == '-':
		v.Value = re + " - " + im[1:] + "*i"
	default:
		v.Value = re + " + " + im + "*i"
	}
	return v
}

// certifiedEigenvalues encloses the roots of the squarefree factors of the characteristic polynomial.
func certifiedEigenvalues(Q [][]*big.Rat, digits int) ([]NumericEigenvalue, error) {
	var out []NumericEigenvalue
	for k, factor := range ratSquarefreeParts(ratCharpoly(Q)) {
		if len(factor) < 2 {
			continue
		}
		// The roots z for which -z is one too are those of the gcd of p(z) and p(-z). Only they can be imaginary.
		reflected := make([]*big.Rat, len(factor))
		for i, q := range factor {
			reflected[i] = new(big.Rat).Set(q)
			if i%2 == 1 {
				reflected[i].Neg(q)
			}
		}
		symmetric := dsRPGCD(factor, reflected)
		for i, part := range [][]*big.Rat{dsRPQuotient(factor, symmetric), symmetric} {
			if len(part) < 2 {
				continue
			}
			values, err := certifiedRoots(part, digits, i == 1)
			if err != nil {
				return nil, err
			}
			for _, v := range values {
				v.Multiplicity = k + 1
				out = append(out, v)
			}
		}
	}
	return out, nil
}

// dsRPQuotient is a/b for b that divides a.
func dsRPQuotient(a, b []*big.Rat) []*big.Rat {
	rest := make([]*big.Rat, len(a))
	for i := range a {
		rest[i] = new(big.Rat).Set(a[i])
	}
	if len(a) < len(b) {
		return nil
	}
	quotient := make([]*big.Rat, len(a)-len(b)+1)
	for k := len(quotient) - 1; k >= 0; k-- {
		q := new(big.Rat).Quo(rest[k+len(b)-1], b[len(b)-1])
		quotient[k] = q
		for i := range b {
			rest[k+i].Sub(rest[k+i], new(big.Rat).Mul(q, b[i]))
		}
	}
	return dsRPTrim(quotient)
}

// ratSquarefreeParts are the squarefree factors g_1, g_2, ... with p = g_1*g_2^2*g_3^3*..., up to constants.
func ratSquarefreeParts(p []*big.Rat) [][]*big.Rat {
	var parts [][]*big.Rat
	rest := dsRPGCD(p, dsRPDeriv(p)) // the roots of p with their multiplicities less 1
	radical := dsRPQuotient(p, rest)
	for len(radical) > 1 {
		repeated := dsRPGCD(radical, rest) // the roots with a higher multiplicity still
		parts = append(parts, dsRPQuotient(radical, repeated))
		rest = dsRPQuotient(rest, repeated)
		radical = repeated
	}
	return parts
}

// certifiedRoots are the roots of a squarefree polynomial to the given number of proved digits. For a symmetric one, with
// the root -z beside each root z, the reflection of a root in the imaginary axis is a root as well: when only one root
// can lie near a point of that axis, its real part is 0.
func certifiedRoots(p []*big.Rat, digits int, symmetric bool) ([]NumericEigenvalue, error) {
	reason := "the precision that the eigenvalues need was not reached"
	for prec := uint(64 + 4*digits); prec <= eigenMaxPrecision; prec *= 2 {
		c := ball.NewCtx(prec, eigenBallWork)
		var values []NumericEigenvalue
		enough := true
		stopped := ball.Catch(func() {
			coefficients := make([]ball.Complex, len(p))
			for k, q := range p {
				coefficients[k] = ball.FromReal(c.Rat(q))
			}
			roots := c.Roots(coefficients)
			for i, root := range roots {
				imaginary := symmetric && root.Re.HasZero()
				for j, other := range roots {
					if imaginary && i != j && other.Re.HasZero() && c.Sub(ball.FromReal(root.Im), ball.FromReal(other.Im)).HasZero() {
						ball.Fail(ball.Precision, "two eigenvalues could not be separated")
					}
				}
				v := NumericEigenvalue{Certain: digits}
				part := func(a ball.Real) string {
					if a.IsZero() {
						return "0"
					}
					text, certain := c.Decimal(a, digits)
					v.Certain = min(v.Certain, certain)
					return plainDecimal(text)
				}
				re := "0"
				if !imaginary {
					re = part(root.Re)
				}
				v = numericEigenvalue(re, part(root.Im), v)
				enough = enough && v.Certain >= digits
				values = append(values, v)
			}
		})
		switch {
		case stopped == nil && enough:
			return values, nil
		case stopped != nil && stopped.Kind != ball.Precision:
			return nil, errors.New(stopped.Reason)
		case stopped != nil:
			reason = stopped.Reason
		}
	}
	return nil, errors.New(reason)
}
