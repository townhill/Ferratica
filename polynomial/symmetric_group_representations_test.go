package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-xca8: finite-group and symmetric-group representation theory,
// Fulton-Harris Lectures 1-6. Characters come from Murnaghan-Nakayama and dimensions from the
// hook length formula; the tests check them against independent structural identities rather
// than against a copied table.

// TestSumOfSquaredDimensionsIsFactorial is the strongest single check on the hook length formula:
// the irreducible dimensions of S_n satisfy sum dim^2 = |S_n| = n!.
func TestSumOfSquaredDimensionsIsFactorial(t *testing.T) {
	for n := 1; n <= 8; n++ {
		total := big.NewInt(0)
		for _, p := range sgPartitionsOf(n) {
			d := p.hookLengthDimension()
			if d.Sign() <= 0 {
				t.Fatalf("n=%d: partition %s produced a non-positive dimension %s", n, p, d)
			}
			total.Add(total, new(big.Int).Mul(d, d))
		}
		if want := sgFactorial(n); total.Cmp(want) != 0 {
			t.Fatalf("n=%d: sum of squared dimensions = %s, want n! = %s", n, total, want)
		}
	}
}

// TestCharacterAtIdentityIsTheDimension ties the two independent computations together: the
// Murnaghan-Nakayama value at the identity class (1^n) must equal the hook length dimension.
func TestCharacterAtIdentityIsTheDimension(t *testing.T) {
	for n := 1; n <= 7; n++ {
		identity := make(sgPartition, n)
		for i := range identity {
			identity[i] = 1
		}
		for _, lambda := range sgPartitionsOf(n) {
			got := sgCharacter(lambda, identity)
			want := lambda.hookLengthDimension()
			if got.Cmp(want) != 0 {
				t.Fatalf("n=%d lambda=%s: chi(1^n) = %s but the hook length dimension is %s",
					n, lambda, got, want)
			}
		}
	}
}

// TestCharacterTableIsOrthonormal checks the row orthogonality relations of Fulton-Harris
// Lecture 2 over every pair of irreducibles, which validates the whole Murnaghan-Nakayama table
// at once.
func TestCharacterTableIsOrthonormal(t *testing.T) {
	for n := 1; n <= 7; n++ {
		parts := sgPartitionsOf(n)
		for _, lambda := range parts {
			for _, mu := range parts {
				got, err := sgCharacterInnerProduct(n, lambda, mu)
				if err != nil {
					t.Fatalf("n=%d <%s,%s>: %v", n, lambda, mu, err)
				}
				want := big.NewInt(0)
				if lambda.String() == mu.String() {
					want = big.NewInt(1)
				}
				if got.Cmp(want) != 0 {
					t.Fatalf("n=%d: <chi^%s, chi^%s> = %s, want %s", n, lambda, mu, got, want)
				}
			}
		}
	}
}

// TestTrivialAndSignCharacters pins the two one-dimensional representations. The trivial
// character is identically 1, and the sign character is (-1)^(n - number of parts), since a cycle
// of length L has sign (-1)^(L-1).
func TestTrivialAndSignCharacters(t *testing.T) {
	for n := 1; n <= 7; n++ {
		trivial := sgPartition{n}
		sign := make(sgPartition, n)
		for i := range sign {
			sign[i] = 1
		}
		for _, mu := range sgPartitionsOf(n) {
			if got := sgCharacter(trivial, mu); got.Cmp(big.NewInt(1)) != 0 {
				t.Fatalf("n=%d: trivial character at %s = %s, want 1", n, mu, got)
			}
			want := big.NewInt(1)
			if (n-len(mu))%2 != 0 {
				want = big.NewInt(-1)
			}
			if got := sgCharacter(sign, mu); got.Cmp(want) != 0 {
				t.Fatalf("n=%d: sign character at %s = %s, want %s", n, mu, got, want)
			}
		}
	}
}

// TestConjugatePartitionTwistsBySign: S^(lambda') = S^lambda tensor sign, so the dimensions agree
// and the characters differ exactly by the sign character.
func TestConjugatePartitionTwistsBySign(t *testing.T) {
	for n := 1; n <= 7; n++ {
		for _, lambda := range sgPartitionsOf(n) {
			conj := lambda.conjugate()
			if lambda.hookLengthDimension().Cmp(conj.hookLengthDimension()) != 0 {
				t.Fatalf("n=%d: dim %s = %s but dim %s = %s; conjugate shapes must have equal dimension",
					n, lambda, lambda.hookLengthDimension(), conj, conj.hookLengthDimension())
			}
			for _, mu := range sgPartitionsOf(n) {
				want := sgCharacter(lambda, mu)
				if (n-len(mu))%2 != 0 {
					want = new(big.Int).Neg(want)
				}
				if got := sgCharacter(conj, mu); got.Cmp(want) != 0 {
					t.Fatalf("n=%d: chi^%s(%s) = %s but chi^%s(%s) times sign = %s",
						n, conj, mu, got, lambda, mu, want)
				}
			}
		}
	}
}

// TestBranchingRuleDimensionsAddUp: restricting to S_{n-1} is multiplicity-free over the removable
// corners, so the dimensions must sum to dim lambda; inducing to S_{n+1} must give (n+1)*dim lambda
// by Frobenius reciprocity.
func TestBranchingRuleDimensionsAddUp(t *testing.T) {
	for n := 2; n <= 7; n++ {
		for _, lambda := range sgPartitionsOf(n) {
			down := big.NewInt(0)
			for _, q := range sgRemovableCorners(lambda) {
				down.Add(down, q.hookLengthDimension())
			}
			if want := lambda.hookLengthDimension(); down.Cmp(want) != 0 {
				t.Fatalf("n=%d lambda=%s: restriction dimensions sum to %s, want dim = %s",
					n, lambda, down, want)
			}
			up := big.NewInt(0)
			for _, q := range sgAddableCorners(lambda) {
				up.Add(up, q.hookLengthDimension())
			}
			want := new(big.Int).Mul(big.NewInt(int64(n+1)), lambda.hookLengthDimension())
			if up.Cmp(want) != 0 {
				t.Fatalf("n=%d lambda=%s: induction dimensions sum to %s, want (n+1)*dim = %s",
					n, lambda, up, want)
			}
		}
	}
}

// TestSchurFunctorDimensions checks the hook content formula against cases with independent
// closed forms: the top exterior power is the determinant (dimension 1), a single row is the
// symmetric power C(k+m-1,m), a single column is C(k,c), and S_[2,1](C^3) is the 8-dimensional
// adjoint of sl(3).
func TestSchurFunctorDimensions(t *testing.T) {
	binom := func(n, k int) *big.Int {
		if k < 0 || k > n {
			return big.NewInt(0)
		}
		return new(big.Int).Binomial(int64(n), int64(k))
	}
	for k := 1; k <= 5; k++ {
		// Single row (m): the m-th symmetric power, dimension C(k+m-1, m).
		for m := 1; m <= 4; m++ {
			got, err := SchurFunctorDimensionString("["+itoaForTest(m)+"]", itoaForTest(k))
			if err != nil {
				t.Fatalf("row m=%d k=%d: %v", m, k, err)
			}
			if !strings.Contains(got, "= "+binom(k+m-1, m).String()+" ") {
				t.Fatalf("S_[%d](C^%d): got %q, want C(%d,%d) = %s",
					m, k, got, k+m-1, m, binom(k+m-1, m))
			}
		}
		// Single column (1^c): the c-th exterior power, dimension C(k, c).
		for c := 1; c <= k; c++ {
			col := make([]string, c)
			for i := range col {
				col[i] = "1"
			}
			got, err := SchurFunctorDimensionString("["+strings.Join(col, ",")+"]", itoaForTest(k))
			if err != nil {
				t.Fatalf("column c=%d k=%d: %v", c, k, err)
			}
			if !strings.Contains(got, "= "+binom(k, c).String()+" ") {
				t.Fatalf("S_[1^%d](C^%d): got %q, want C(%d,%d) = %s", c, k, got, k, c, binom(k, c))
			}
		}
	}
	// S_[2,1](C^3) is the adjoint representation of sl(3), dimension 8.
	got, err := SchurFunctorDimensionString("[2,1]", "3")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "= 8 ") {
		t.Fatalf("S_[2,1](C^3) must be the 8-dimensional adjoint of sl(3); got %q", got)
	}
	// More rows than the dimension makes the functor vanish.
	got, err = SchurFunctorDimensionString("[1,1,1]", "2")
	if err != nil {
		t.Fatalf("%v", err)
	}
	if !strings.Contains(got, "= 0") {
		t.Fatalf("a partition with more rows than dim must vanish; got %q", got)
	}
}

func TestSymmetricGroupCommandsAndErrors(t *testing.T) {
	if s, err := HookLengthDimensionString("[3,1]"); err != nil || !strings.Contains(s, "= 3 ") {
		t.Fatalf("dim S^[3,1] must be 3; got %q err=%v", s, err)
	}
	if s, err := YoungDiagramString("[3,1]"); err != nil || !strings.Contains(s, "conjugate = [2,1,1]") {
		t.Fatalf("conjugate of [3,1] is [2,1,1]; got %q err=%v", s, err)
	}
	if s, err := SymmetricGroupCharacterString("[3,1]", "[2,1,1]"); err != nil || !strings.Contains(s, "= 1") {
		t.Fatalf("chi^[3,1] at a transposition is 1; got %q err=%v", s, err)
	}
	// Non-decreasing parts are not a partition.
	if _, err := HookLengthDimensionString("[1,3]"); err == nil {
		t.Fatalf("parts must be weakly decreasing")
	}
	// Characters need partitions of the same n.
	if _, err := SymmetricGroupCharacterString("[3,1]", "[2,1]"); err == nil {
		t.Fatalf("lambda and mu must partition the same n")
	}
	if _, err := SymmetricGroupCharacterTableString("11"); err == nil {
		t.Fatalf("n beyond the supported bound must be rejected, not attempted")
	}
}
