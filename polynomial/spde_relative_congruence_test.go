package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

func relativeSqrtOnePlusASquaredField(t *testing.T) (*DifferentialField, *RationalFunc, *RationalFunc) {
	t.Helper()
	field := NewDifferentialField("x")
	field.DerivOp.VarDeriv["a"] = NewRationalZero()
	a := NewRationalFunc(NewPolyVar("a"), polyOne)
	s := NewRationalFunc(NewPolyVar("s"), polyOne)
	minPoly := NewPolyOverFieldMonomial("s", rationalOne, 2).
		Sub(NewPolyOverFieldConst(a.Mul(a).Add(rationalOne)))
	minPolyMV, err := polyOverFieldToPolyMV(minPoly)
	if err != nil {
		t.Fatalf("convert relative minimal polynomial: %v", err)
	}
	if err := field.AddAlgebraicConstant(minPolyMV, "s", 0); err != nil {
		t.Fatalf("add relative algebraic constant: %v", err)
	}
	field.CanonicalConstantArithmetic = true
	return field, a, s
}

func TestExtendedEuclideanWithField_BoundedRelativeDegreeSixCongruence(t *testing.T) {
	field, param, radical := relativeSqrtOnePlusASquaredField(t)
	tVar := "t"
	one := NewRationalOne()

	modulus := NewPolyOverFieldMonomial(tVar, one, 6).
		Add(NewPolyOverFieldMonomial(tVar, param.Add(radical), 3)).
		Add(NewPolyOverFieldConst(one))
	b := NewPolyOverFieldMonomial(tVar, one, 1)
	wantR := NewPolyOverFieldMonomial(tVar, radical.Add(param), 5).
		Add(NewPolyOverFieldMonomial(tVar, radical.Mul(param).Add(one), 2)).
		Add(NewPolyOverFieldConst(radical.Sub(param)))
	wantZ := NewPolyOverFieldMonomial(tVar, param.Sub(radical), 1)
	c := b.Mul(wantR).Add(modulus.Mul(wantZ))

	start := time.Now()
	r, z, err := ExtendedEuclideanWithField(b, modulus, c, field)
	if err != nil {
		t.Fatalf("relative congruence solve failed: %v", err)
	}
	if elapsed := time.Since(start); elapsed > loadbudget.Scale(5*time.Second) {
		t.Fatalf("degree-six quotient solve took %s; bounded multiplication-matrix path regressed", elapsed)
	}
	if r == nil || z == nil || (!r.IsZero() && r.Degree() >= modulus.Degree()) {
		t.Fatalf("invalid reduced solution r=%v z=%v", r, z)
	}
	residual := b.Mul(r).Add(modulus.Mul(z)).Sub(c)
	residual, reduceErr := reducePolyOverFieldForExactArithmetic(residual, field)
	if reduceErr != nil || residual == nil || !residual.IsZero() {
		t.Fatalf("Bezout certificate failed modulo s^2-a^2-1: residual=%v err=%v", residual, reduceErr)
	}
	if !IsZeroInField(radical.Mul(radical).Sub(param.Mul(param)).Sub(NewRationalConst(big.NewRat(1, 1))), field) {
		t.Fatal("test coefficient field lost s^2-a^2-1")
	}
}

// Independent transcendental parameters have no algebraic-constant relation to normalize, but
// they still require the bounded quotient-algebra congruence backend.  A classical full Bezout
// recurrence over Q(a,s) repeatedly cross-multiplies coefficient denominators and can swell
// without bound even though the modulus degree is only four.
func TestExtendedEuclideanWithField_BoundedTranscendentalParameterCongruence(t *testing.T) {
	tVar := "x"
	a := NewRationalFunc(NewPolyVar("a"), polyOne)
	s := NewRationalFunc(NewPolyVar("s"), polyOne)
	r := func(n int64) *RationalFunc { return NewRationalConst(big.NewRat(n, 1)) }
	a2, a3 := a.Mul(a), a.Mul(a).Mul(a)
	s2, sa := s.Mul(s), s.Mul(a)

	// This is the first SPDE congruence produced by the independent-s GPE6 control.  Its degrees
	// are small (4,3,5); the historical non-termination came solely from coefficient swell in the
	// classical full-Bezout representation over Q(a,s).
	modulus := NewPolyOverFieldMonomial(tVar, r(2), 4).
		Add(NewPolyOverFieldMonomial(tVar, a.Mul(r(-4)).Add(s.Mul(r(2))), 3)).
		Add(NewPolyOverFieldMonomial(tVar, a2.Mul(r(2)).Sub(sa.Mul(r(2))).Add(r(2)), 2)).
		Add(NewPolyOverFieldMonomial(tVar, a.Mul(r(-4)).Add(s.Mul(r(2))), 1)).
		Add(NewPolyOverFieldConst(a2.Mul(r(2)).Sub(sa.Mul(r(2)))))
	b := NewPolyOverFieldMonomial(tVar, r(-5), 3).
		Add(NewPolyOverFieldMonomial(tVar, a.Mul(r(7)).Sub(s.Mul(r(3))), 2)).
		Add(NewPolyOverFieldMonomial(tVar, a2.Mul(r(-2)).Add(sa.Mul(r(2))).Sub(r(3)), 1)).
		Add(NewPolyOverFieldConst(a.Mul(r(3)).Sub(s)))
	c := NewPolyOverFieldMonomial(tVar, r(2), 5).
		Add(NewPolyOverFieldMonomial(tVar, a.Mul(r(-6)), 4)).
		Add(NewPolyOverFieldMonomial(tVar, a2.Mul(r(6)).Sub(s2.Mul(r(2))).Add(r(2)), 3)).
		Add(NewPolyOverFieldMonomial(tVar, a3.Mul(r(-2)).Add(s2.Mul(r(2)).Sub(r(6)).Mul(a)), 2)).
		Add(NewPolyOverFieldMonomial(tVar, a2.Mul(r(6)).Sub(s2.Mul(r(2))), 1)).
		Add(NewPolyOverFieldConst(a3.Mul(r(-2)).Add(s2.Mul(a).Mul(r(2)))))

	type answer struct {
		r, z *PolyOverField
		err  error
	}
	done := make(chan answer, 1)
	go func() {
		r, z, err := ExtendedEuclideanWithField(b, modulus, c, nil)
		done <- answer{r: r, z: z, err: err}
	}()

	select {
	case got := <-done:
		if got.err != nil {
			t.Fatalf("transcendental-parameter congruence failed: %v", got.err)
		}
		if got.r == nil || got.z == nil || (!got.r.IsZero() && got.r.Degree() >= modulus.Degree()) {
			t.Fatalf("invalid reduced solution r=%v z=%v", got.r, got.z)
		}
		if residual := b.Mul(got.r).Add(modulus.Mul(got.z)).Sub(c); !residual.IsZero() {
			t.Fatalf("Bezout certificate failed over Q(a,s): %v", residual)
		}
	// Exact rational-function matrix elimination is allocation-heavy when every
	// polynomial shard runs concurrently. Keep a finite deadlock guard, but let
	// the shared load multiplier cover the observed eight-shard contention.
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatal("bounded transcendental-parameter congruence did not terminate")
	}
}

func TestExtendedEuclideanWithField_RejectsUnsatisfiedRelativeIdeal(t *testing.T) {
	field, _, _ := relativeSqrtOnePlusASquaredField(t)
	tVar := "t"
	one := NewRationalOne()
	modulus := NewPolyOverFieldMonomial(tVar, one, 2)
	b := NewPolyOverFieldMonomial(tVar, one, 1)
	c := NewPolyOverFieldConst(one)

	if _, _, err := ExtendedEuclideanWithField(b, modulus, c, field); err == nil {
		t.Fatal("expected exact rejection because gcd(t,t^2) does not divide 1")
	}
}

func TestSPDEWithField_ReducesRelativeConstantCoefficients(t *testing.T) {
	field, param, radical := relativeSqrtOnePlusASquaredField(t)
	tVar := "t"
	field.DerivOp.VarDeriv[tVar] = NewRationalOne()
	one := NewRationalOne()
	aCoeff := NewPolyOverFieldMonomial(tVar, one, 2).Add(NewPolyOverFieldConst(radical.Add(param)))
	bCoeff := NewPolyOverFieldMonomial(tVar, radical.Sub(param), 1).Add(NewPolyOverFieldConst(one))
	q := NewPolyOverFieldMonomial(tVar, radical.Add(param), 2).Add(NewPolyOverFieldConst(radical.Sub(param)))
	Dq, err := field.DerivOp.DerivPolyOverField(q)
	if err != nil {
		t.Fatalf("differentiate fixture q: %v", err)
	}
	c := aCoeff.Mul(Dq).Add(bCoeff.Mul(q))

	result, err := SPDESolveWithField(aCoeff, bCoeff, c, field.DerivOp, tVar, q.Degree(), field)
	if err != nil {
		t.Fatalf("SPDEWithField failed: %v", err)
	}
	if result == nil {
		t.Fatal("SPDEWithField missed a constructed solution")
	}
	Dresult, err := field.DerivOp.DerivPolyOverField(result)
	if err != nil {
		t.Fatalf("differentiate SPDE result: %v", err)
	}
	residual := aCoeff.Mul(Dresult).Add(bCoeff.Mul(result)).Sub(c)
	residual, err = reducePolyOverFieldForExactArithmetic(residual, field)
	if err != nil || residual == nil || !residual.IsZero() {
		t.Fatalf("SPDE solution certificate failed: residual=%v err=%v", residual, err)
	}
}
