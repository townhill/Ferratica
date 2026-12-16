package polynomial

import (
	"math/big"
	"testing"
)

func TestLLLReduceIntBasis_MCAExample16_3Properties(t *testing.T) {
	// Source: Modern Computer Algebra, Table 16.6 around Algorithm 16.10.
	input := [][]*big.Int{
		{big.NewInt(1), big.NewInt(1), big.NewInt(1)},
		{big.NewInt(-1), big.NewInt(0), big.NewInt(2)},
		{big.NewInt(3), big.NewInt(5), big.NewInt(6)},
	}

	got, err := LLLReduceIntBasis(input)
	if err != nil {
		t.Fatalf("LLLReduceIntBasis returned error: %v", err)
	}

	inNorm0 := intVecNormSq(input[0])
	outNorm0 := intVecNormSq(got[0])
	if outNorm0.Cmp(inNorm0) >= 0 {
		t.Fatalf("expected shorter first vector, got input ||b1||^2=%s output ||g1||^2=%s", inNorm0, outNorm0)
	}

	ok, reason := isLLLReducedInt(got, big.NewRat(3, 4))
	if !ok {
		t.Fatalf("output basis is not LLL-reduced: %s", reason)
	}

	inDet, err := intMatrixDet3x3(input)
	if err != nil {
		t.Fatalf("input determinant failed: %v", err)
	}
	outDet, err := intMatrixDet3x3(got)
	if err != nil {
		t.Fatalf("output determinant failed: %v", err)
	}
	if new(big.Int).Abs(inDet).Cmp(new(big.Int).Abs(outDet)) != 0 {
		t.Fatalf("determinant absolute value changed: |det(in)|=%s |det(out)|=%s", new(big.Int).Abs(inDet), new(big.Int).Abs(outDet))
	}
}

func TestLLLReduceRatBasis_ClearsDenominatorsAndReduces(t *testing.T) {
	input := [][]*big.Rat{
		{big.NewRat(1, 2), big.NewRat(0, 1)},
		{big.NewRat(0, 1), big.NewRat(1, 3)},
	}

	got, err := LLLReduceRatBasis(input)
	if err != nil {
		t.Fatalf("LLLReduceRatBasis returned error: %v", err)
	}

	// Shorter vector (0,1/3) should be first after reduction.
	norm0 := ratVecNormSq(got[0])
	if norm0.Cmp(big.NewRat(1, 9)) != 0 {
		t.Fatalf("unexpected first-vector norm; got %s want 1/9", norm0.RatString())
	}

	// Scale by 6 to recover an integer basis and verify LLL conditions.
	scaled := [][]*big.Int{
		{new(big.Int).Mul(got[0][0].Num(), big.NewInt(6/got[0][0].Denom().Int64())), new(big.Int).Mul(got[0][1].Num(), big.NewInt(6/got[0][1].Denom().Int64()))},
		{new(big.Int).Mul(got[1][0].Num(), big.NewInt(6/got[1][0].Denom().Int64())), new(big.Int).Mul(got[1][1].Num(), big.NewInt(6/got[1][1].Denom().Int64()))},
	}
	ok, reason := isLLLReducedInt(scaled, big.NewRat(3, 4))
	if !ok {
		t.Fatalf("scaled rational output is not LLL-reduced: %s", reason)
	}
}

func intVecNormSq(v []*big.Int) *big.Int {
	sum := big.NewInt(0)
	for _, c := range v {
		sum.Add(sum, new(big.Int).Mul(c, c))
	}
	return sum
}

func ratVecNormSq(v []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for _, c := range v {
		sum.Add(sum, new(big.Rat).Mul(c, c))
	}
	return sum
}

func isLLLReducedInt(basis [][]*big.Int, delta *big.Rat) (bool, string) {
	_, mu, normSq, err := lllGramSchmidt(basis)
	if err != nil {
		return false, err.Error()
	}
	for i := 1; i < len(basis); i++ {
		for j := 0; j < i; j++ {
			if lllAbsRat(mu[i][j]).Cmp(big.NewRat(1, 2)) == 1 {
				return false, "size reduction violated"
			}
		}
		muSq := new(big.Rat).Mul(mu[i][i-1], mu[i][i-1])
		rhs := new(big.Rat).Mul(new(big.Rat).Sub(new(big.Rat).Set(delta), muSq), normSq[i-1])
		if normSq[i].Cmp(rhs) < 0 {
			return false, "Lovasz condition violated"
		}
	}
	return true, ""
}

func intMatrixDet3x3(m [][]*big.Int) (*big.Int, error) {
	if len(m) != 3 || len(m[0]) != 3 || len(m[1]) != 3 || len(m[2]) != 3 {
		return nil, errLLLDetNot3x3
	}
	a, b, c := m[0][0], m[0][1], m[0][2]
	d, e, f := m[1][0], m[1][1], m[1][2]
	g, h, i := m[2][0], m[2][1], m[2][2]

	term1 := new(big.Int).Mul(a, new(big.Int).Sub(new(big.Int).Mul(e, i), new(big.Int).Mul(f, h)))
	term2 := new(big.Int).Mul(b, new(big.Int).Sub(new(big.Int).Mul(d, i), new(big.Int).Mul(f, g)))
	term3 := new(big.Int).Mul(c, new(big.Int).Sub(new(big.Int).Mul(d, h), new(big.Int).Mul(e, g)))
	return new(big.Int).Add(new(big.Int).Sub(term1, term2), term3), nil
}

var errLLLDetNot3x3 = &lllDetError{"matrix must be 3x3"}

type lllDetError struct {
	msg string
}

func (e *lllDetError) Error() string {
	return e.msg
}
