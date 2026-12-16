package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// QuadraticExpr represents an element of a quadratic extension K(√Δ):
//
//	A + B*√Δ
//
// where A,B,Δ are rational functions in the base field. This is intended as a
// lightweight carrier for Kovacic Case-2 witnesses and (eventually) quadratic
// Riccati elimination multipliers.
type QuadraticExpr struct {
	A     *polynomial.RationalFunc
	B     *polynomial.RationalFunc
	Delta *polynomial.RationalFunc
}

func NewQuadraticExpr(a, b, delta *polynomial.RationalFunc) *QuadraticExpr {
	if a == nil {
		a = polynomial.NewRationalZero()
	}
	if b == nil {
		b = polynomial.NewRationalZero()
	}
	if delta == nil {
		delta = polynomial.NewRationalZero()
	}
	return (&QuadraticExpr{A: a, B: b, Delta: delta}).Simplify()
}

func (q *QuadraticExpr) Simplify() *QuadraticExpr {
	if q == nil {
		return &QuadraticExpr{A: polynomial.NewRationalZero(), B: polynomial.NewRationalZero(), Delta: polynomial.NewRationalZero()}
	}
	if q.A == nil {
		q.A = polynomial.NewRationalZero()
	}
	if q.B == nil {
		q.B = polynomial.NewRationalZero()
	}
	if q.Delta == nil {
		q.Delta = polynomial.NewRationalZero()
	}
	q.A = q.A.Simplify()
	q.B = q.B.Simplify()
	q.Delta = q.Delta.Simplify()
	return q
}

func (q *QuadraticExpr) IsZero() bool {
	q = q.Simplify()
	return q.A.IsZero() && q.B.IsZero()
}

func (q *QuadraticExpr) String() string {
	q = q.Simplify()
	if q.B.IsZero() {
		return q.A.String()
	}
	if q.A.IsZero() {
		return fmt.Sprintf("%s*sqrt(%s)", q.B.String(), q.Delta.String())
	}
	return fmt.Sprintf("%s + %s*sqrt(%s)", q.A.String(), q.B.String(), q.Delta.String())
}

func (q *QuadraticExpr) Neg() *QuadraticExpr {
	q = q.Simplify()
	return &QuadraticExpr{A: q.A.Neg(), B: q.B.Neg(), Delta: q.Delta}
}

func (q *QuadraticExpr) Add(r *QuadraticExpr) (*QuadraticExpr, error) {
	q = q.Simplify()
	r = r.Simplify()
	if r.B.IsZero() && r.Delta.IsZero() {
		return (&QuadraticExpr{A: q.A.Add(r.A), B: q.B, Delta: q.Delta}).Simplify(), nil
	}
	if q.B.IsZero() && q.Delta.IsZero() {
		return (&QuadraticExpr{A: q.A.Add(r.A), B: r.B, Delta: r.Delta}).Simplify(), nil
	}
	if q.Delta.String() != r.Delta.String() {
		return nil, fmt.Errorf("QuadraticExpr.Add: incompatible deltas")
	}
	return (&QuadraticExpr{
		A:     q.A.Add(r.A),
		B:     q.B.Add(r.B),
		Delta: q.Delta,
	}).Simplify(), nil
}

func (q *QuadraticExpr) Sub(r *QuadraticExpr) (*QuadraticExpr, error) {
	return q.Add(r.Neg())
}

func (q *QuadraticExpr) Mul(r *QuadraticExpr) (*QuadraticExpr, error) {
	q = q.Simplify()
	r = r.Simplify()
	if r.B.IsZero() && r.Delta.IsZero() {
		return (&QuadraticExpr{
			A:     q.A.Mul(r.A),
			B:     q.B.Mul(r.A),
			Delta: q.Delta,
		}).Simplify(), nil
	}
	if q.B.IsZero() && q.Delta.IsZero() {
		return (&QuadraticExpr{
			A:     r.A.Mul(q.A),
			B:     r.B.Mul(q.A),
			Delta: r.Delta,
		}).Simplify(), nil
	}
	if q.Delta.String() != r.Delta.String() {
		return nil, fmt.Errorf("QuadraticExpr.Mul: incompatible deltas")
	}
	// (A1 + B1*s)(A2 + B2*s) = (A1A2 + B1B2*Δ) + (A1B2 + B1A2)*s
	a := q.A.Mul(r.A).Add(q.B.Mul(r.B).Mul(q.Delta))
	b := q.A.Mul(r.B).Add(q.B.Mul(r.A))
	return (&QuadraticExpr{A: a, B: b, Delta: q.Delta}).Simplify(), nil
}

func (q *QuadraticExpr) Inv() (*QuadraticExpr, error) {
	q = q.Simplify()
	if q.IsZero() {
		return nil, fmt.Errorf("QuadraticExpr.Inv: division by zero")
	}
	if q.B.IsZero() {
		return (&QuadraticExpr{A: q.A.Inv(), B: polynomial.NewRationalZero(), Delta: q.Delta}).Simplify(), nil
	}
	// 1/(A+B*s) = (A - B*s) / (A^2 - B^2*Δ)
	den := q.A.Mul(q.A).Sub(q.B.Mul(q.B).Mul(q.Delta)).Simplify()
	if den.IsZero() {
		return nil, fmt.Errorf("QuadraticExpr.Inv: non-invertible element (zero norm)")
	}
	invDen := den.Inv()
	return (&QuadraticExpr{
		A:     q.A.Mul(invDen),
		B:     q.B.Neg().Mul(invDen),
		Delta: q.Delta,
	}).Simplify(), nil
}

func (q *QuadraticExpr) Div(r *QuadraticExpr) (*QuadraticExpr, error) {
	inv, err := r.Inv()
	if err != nil {
		return nil, err
	}
	return q.Mul(inv)
}

func (q *QuadraticExpr) Deriv(D *polynomial.DiffOperator) (*QuadraticExpr, error) {
	q = q.Simplify()
	if D == nil {
		return nil, fmt.Errorf("QuadraticExpr.Deriv: missing derivation")
	}
	if q.IsZero() {
		return &QuadraticExpr{A: polynomial.NewRationalZero(), B: polynomial.NewRationalZero(), Delta: q.Delta}, nil
	}

	// D(√Δ) = (Δ'/(2Δ)) * √Δ
	lambda := polynomial.NewRationalZero()
	if q.B != nil && !q.B.IsZero() {
		if q.Delta == nil || q.Delta.IsZero() {
			return nil, fmt.Errorf("QuadraticExpr.Deriv: Delta is zero")
		}
		dDelta := D.DerivRationalFunc(q.Delta)
		half := polynomial.NewRationalConst(big.NewRat(1, 2))
		lambda = dDelta.Div(q.Delta).Mul(half).Simplify()
	}

	aPrime := D.DerivRationalFunc(q.A)
	bPrime := D.DerivRationalFunc(q.B)
	bPrime = bPrime.Add(lambda.Mul(q.B)).Simplify()
	return (&QuadraticExpr{A: aPrime, B: bPrime, Delta: q.Delta}).Simplify(), nil
}
