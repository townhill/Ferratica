package polynomial

import (
	"math/big"
	"testing"
)

// Bronstein p.212 (Bronstein/Chapter 6/page_228.png) opens PolyRischDECancelPrim with
//
//	if b = Dz/z for z in k* then
//	    if zc = Dp for p in k[t] and deg(p) <= n then return(p/z)
//	    else return "no solution"
//
// The paragraph above the algorithm box says why it must come first: only when b is NOT
// of the form Du/u is D(lc(q)) + b*lc(q) nonzero, which is what forces deg(q) = deg(c)
// and lets Lemma 5.9.1 assert a unique leading coefficient. When b IS a logarithmic
// derivative both of those fail, and deg(q) may exceed deg(c) outright.
//
// The witness below is exactly that situation.
//
//	Tower:  x,  t1 = log(x),  t2 = log(t1)
//	        D(x) = 1,  D(t1) = 1/x,  D(t2) = D(t1)/t1 = 1/(x*t1)
//	k = Q(x)(t1); t2 is primitive over k since D(t2) in k.
//
//	z = t1 in k*, so b = D(z)/z = 1/(x*t1) is a logarithmic derivative.
//	q = t2/t1 has D(q) + b*q = 1/(x*t1^2) =: c.
//
// Note deg_t2(c) = 0 while deg_t2(q) = 1. The greedy loop starts from m = deg(c) = 0 and
// asks for s in k with Ds + bs = c; that is D(t1*s) = t1*c = 1/(x*t1), whose antiderivative
// is t2, which is not in k. So the loop finds no solution and declines, while the
// logarithmic-derivative branch integrates z*c = D(t2) in k[t2] and returns q = t2/z.
func logDerivativeCancelPrimWitness() (b, c *PolyOverField, D *DiffOperator) {
	x := NewPolyVar("x")
	t1 := NewPolyVar("t1")

	oneOverX := NewRationalFunc(polyOne, x)       // D(t1) = 1/x
	bCoeff := NewRationalFunc(polyOne, x.Mul(t1)) // b = D(t1)/t1 = 1/(x*t1)
	cCoeff := NewRationalFunc(polyOne, x.Mul(t1).Mul(t1))

	D = &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			"x":  rationalOne,
			"t1": oneOverX,
			"t2": bCoeff, // D(t2) = D(t1)/t1
		},
	}
	return NewPolyOverFieldConst(bCoeff), NewPolyOverFieldConst(cCoeff), D
}

func TestPolyRischDECancelPrim_LogDerivativeBranch(t *testing.T) {
	b, c, D := logDerivativeCancelPrimWitness()

	result, err := PolyRischDECancelPrim(b, c, D, "t2", 4)
	if err != nil {
		t.Fatalf("PolyRischDECancelPrim: %v", err)
	}
	if !result.HasSolution {
		t.Fatalf("declined a solvable equation: b = D(t1)/t1 is a logarithmic derivative " +
			"and q = t2/t1 satisfies Dq + bq = c (Bronstein p.212 branch missing)")
	}

	// Verify the returned q exactly: D(q) + b*q must equal c.
	assertCancelPrimSolution(t, result.Q, b, c, D)
}

// assertCancelPrimSolution checks D(q) + b*q - c = 0 exactly rather than comparing against
// a hard-coded normal form, so the test pins the mathematics and not a representation.
func assertCancelPrimSolution(t *testing.T, q, b, c *PolyOverField, D *DiffOperator) {
	t.Helper()
	if q == nil {
		t.Fatalf("nil solution")
	}
	Dq, err := D.DerivPolyOverField(q)
	if err != nil {
		t.Fatalf("D(q): %v", err)
	}
	residual := Dq.Add(b.Mul(q)).Sub(c)
	if !residual.IsZero() {
		t.Fatalf("q = %v does not satisfy Dq + bq = c; residual = %v", q, residual)
	}
}

// Bronstein p.213 (Bronstein/Chapter 6/page_229.png) opens PolyRischDECancelExp with
//
//	if b = Dz/z + m*Dt/t for z in k* and m in Z then ...
//
// Unlike the primitive case this does not rescue a broken degree bound -- deg(q) = deg(c)
// always holds for a hyperexponential monomial. It matters at the one degree i where
// b + i*lambda is a logarithmic derivative and the coefficient equation has the nonzero
// kernel {alpha/z}, so the greedy loop may subtract a wrong section.
//
//	k = Q(x), t = exp(x), lambda = Dt/t = 1
//	z = x, m = 1  =>  b = D(x)/x + 1*lambda = 1/x + 1
//	q = t satisfies Dq + bq = (2 + 1/x)*t =: c
//
// and the branch recovers it via w = z*t^m = x*t, p = x*t^2, q = p/w = t.
func TestPolyRischDECancelExp_LogDerivativeBranch(t *testing.T) {
	x := NewPolyVar("x")
	oneOverX := NewRationalFunc(polyOne, x)
	bCoeff := oneOverX.Add(rationalOne) // 1/x + 1

	// c = (2 + 1/x) * t
	cCoeff := NewRationalConst(big.NewRat(2, 1)).Add(oneOverX)
	c := NewPolyOverFieldMonomial("t", cCoeff, 1)

	D := CreateHyperexponentialDiffOperator("t", rationalOne) // Dt = t
	D.VarDeriv["x"] = rationalOne

	lambda, err := LambdaT(D, "t")
	if err != nil {
		t.Fatalf("LambdaT: %v", err)
	}

	// Exercise the branch directly so the test proves it is the code path taken.
	got, decided, err := cancelExpLogDerivativeBranch(bCoeff, c, lambda, D, "t", 4, nil)
	if err != nil {
		t.Fatalf("cancelExpLogDerivativeBranch: %v", err)
	}
	if !decided {
		t.Fatalf("branch declined to decide a witness of the exact form b = Dz/z + m*Dt/t " +
			"(z = x, m = 1); the parametric logarithmic derivative witness was not found")
	}
	if !got.HasSolution {
		t.Fatalf("branch returned no solution, but q = t satisfies Dq + bq = c")
	}
	assertCancelPrimSolution(t, got.Q, NewPolyOverFieldConst(bCoeff), c, D)

	// And end-to-end through the public entry point.
	result, err := PolyRischDECancelExp(NewPolyOverFieldConst(bCoeff), c, D, "t", 4)
	if err != nil {
		t.Fatalf("PolyRischDECancelExp: %v", err)
	}
	if !result.HasSolution {
		t.Fatalf("PolyRischDECancelExp declined a solvable equation")
	}
	assertCancelPrimSolution(t, result.Q, NewPolyOverFieldConst(bCoeff), c, D)
}
