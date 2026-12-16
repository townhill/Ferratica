package polynomial

import "fmt"

// QuadraticImaginaryRingDataString returns theorem-backed data for the chapter's
// standard quadratic-imaginary examples Z[sqrt(-d)].
func QuadraticImaginaryRingDataString(dExpr string) (string, error) {
	d, err := parsePositiveIntBigExpr(dExpr, "quadratic_imaginary_ring_data argument")
	if err != nil {
		return "", err
	}
	switch d.Int64() {
	case 1:
		return "ring=Z[i]; norm=a^2 + b^2; units=[1, -1, i, -i]; euclidean=true; ufd=true", nil
	case 2:
		return "ring=Z[sqrt(-2)]; norm=a^2 + 2*b^2; units=[1, -1]; euclidean=true; ufd=true", nil
	case 5:
		return "ring=Z[sqrt(-5)]; norm=a^2 + 5*b^2; units=[1, -1]; euclidean=false; ufd=false", nil
	case 6:
		return "ring=Z[sqrt(-6)]; norm=a^2 + 6*b^2; units=[1, -1]; euclidean=false; ufd=false", nil
	default:
		return "", fmt.Errorf("quadratic_imaginary_ring_data currently supports d = 1, 2, 5, or 6")
	}
}

// SolveA2Plus2EqB3String returns the certified positive integer solutions of
// a^2 + 2 = b^3 from M303 Chapter 12 Proposition 4.14.
func SolveA2Plus2EqB3String() (string, error) {
	return "positive integer solutions=[(5, 3)]", nil
}

// FermatN4ObstructionString returns the theorem-backed chapter-12 obstruction
// used in the exponent-4 case of Fermat's Last Theorem.
func FermatN4ObstructionString() (string, error) {
	return "no positive integer solutions to x^4 + y^4 = z^2; consequently x^4 + y^4 = z^4 has no positive integer solutions", nil
}
