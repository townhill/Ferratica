package polynomial

import (
	"math/big"
	"os"
	"testing"
	"time"
)

// Ferratica-guoln: factorViaSquarefreeNorm tested the norm for squarefreeness with the
// rational Euclidean PolyGCD(norm, norm'), which took 437 s on the degree-72 norm below
// (HANG_INVESTIGATION_Tuesday.md section 4.3, RUBI 4.3.1.2 line 258 at the specialization
// a = d = 1, i = 2). The modular test isSquarefreeOverQ (Brown 1971, Algorithm M) decides it in
// well under a second, and both of its verdicts are proofs.

// guolnOperands returns q(u) = u^6 - 12u^5 - 15u^4 + 40u^3 + 15u^2 - 12u - 1 and the residue
// orbit P(z) = 52488000000000 z^12 - 161838000000 z^8 + 135064125 z^4 - 16384, both logged at
// the pathological FactorOverNumberField call.
func guolnOperands() (q, P *PolyOverField) {
	rat := func(s string) *RationalFunc {
		r, ok := new(big.Rat).SetString(s)
		if !ok {
			panic("bad rational " + s)
		}
		return NewRationalConst(r)
	}
	q = NewPolyOverFieldMonomial("u1", rat("1"), 6)
	for _, term := range []struct {
		c string
		e int
	}{{"-12", 5}, {"-15", 4}, {"40", 3}, {"15", 2}, {"-12", 1}} {
		q = q.Add(NewPolyOverFieldMonomial("u1", rat(term.c), term.e))
	}
	q = q.Add(NewPolyOverFieldConst(rat("-1")))
	P = NewPolyOverFieldMonomial("z", rat("52488000000000"), 12).
		Add(NewPolyOverFieldMonomial("z", rat("-161838000000"), 8)).
		Add(NewPolyOverFieldMonomial("z", rat("135064125"), 4)).
		Add(NewPolyOverFieldConst(rat("-16384")))
	return q, P
}

// TestSquarefreeNormDegree72IsDecidedModularly pins the step that took 437 s: the norm
// N(q(u - z)) has degree 72 and is squarefree, and isSquarefreeOverQ says so quickly.
func TestSquarefreeNormDegree72IsDecidedModularly(t *testing.T) {
	q, P := guolnOperands()
	shifted, err := shiftMainVarByAlgebraic(q, "z", "u1", -1)
	if err != nil {
		t.Fatalf("shift: %v", err)
	}
	norm, err := ComputeNormPolynomial(shifted, P, "z", "u1")
	if err != nil {
		t.Fatalf("norm: %v", err)
	}
	if norm.Degree() != 72 {
		t.Fatalf("norm degree = %d, want 72", norm.Degree())
	}
	dnorm, err := formalDerivativePolyOverFieldInVar(norm, norm.Var)
	if err != nil {
		t.Fatalf("derivative: %v", err)
	}
	start := time.Now()
	squarefree, decided := squarefreeOverQByModularImages(norm, dnorm)
	if !decided {
		t.Fatalf("modular images left the degree-72 norm undecided; the caller would fall back to the 437 s Euclid")
	}
	if !squarefree {
		t.Fatalf("degree-72 norm reported not squarefree")
	}
	if !isSquarefreeOverQ(norm) {
		t.Fatalf("isSquarefreeOverQ(norm) = false, want true")
	}
	t.Logf("modular squarefree verdict in %v", time.Since(start))
}

// TestFactorOverNumberFieldDegree72Norm runs the whole factorization on the logged operands and
// checks the factors exactly: four distinct monic factors over K = Q[z]/(P), each dividing q in
// K[u1], with degrees summing to deg q = 6. Since the squarefree norm makes q squarefree over K,
// that is the full factorization. The norm factoring and the K-gcds still take about a minute,
// so the end-to-end run is gated by BL_SLOW_TESTS=1.
func TestFactorOverNumberFieldDegree72Norm(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1: the degree-72 norm factorization takes about a minute")
	}
	q, P := guolnOperands()
	factors, err := FactorOverNumberField(q, P, "z", "u1")
	if err != nil {
		t.Fatalf("factor: %v", err)
	}
	if len(factors) != 4 {
		t.Fatalf("got %d factors %v, want 4", len(factors), factors)
	}
	degSum := 0
	for i, g := range factors {
		degSum += g.Degree()
		_, rem, err := PolyDivideInK(q, g, P, "z", "u1")
		if err != nil {
			t.Fatalf("divide q by factor %d: %v", i, err)
		}
		if rem != nil && !rem.IsZero() {
			t.Fatalf("factor %d = %v does not divide q (remainder %v)", i, g, rem)
		}
		for j := 0; j < i; j++ {
			if factors[j].String() == g.String() {
				t.Fatalf("factor %d repeats factor %d: %v", i, j, g)
			}
		}
	}
	if degSum != q.Degree() {
		t.Fatalf("factor degrees sum to %d, want %d", degSum, q.Degree())
	}
}
