package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// QuadraticExtensionRequiredError indicates that eliminating a pivot requires a quadratic
// algebraic extension (K(√Δ)). It carries a witness multiplier m = A + B*√Δ.
type QuadraticExtensionRequiredError struct {
	Row   int
	Pivot int
	M     *QuadraticExpr
}

func (e *QuadraticExtensionRequiredError) Error() string {
	if e == nil {
		return "quadratic extension required"
	}
	if e.M == nil {
		return fmt.Sprintf("quadratic extension required for entry (%d,%d)", e.Row, e.Pivot)
	}
	return fmt.Sprintf("quadratic extension required for entry (%d,%d): m = %s", e.Row, e.Pivot, e.M.String())
}

func solveRiccatiEliminationCase2Multiplier(aij, aii, ajj, aji *polynomial.RationalFunc, D *polynomial.DiffOperator, varName string) (*QuadraticExpr, bool) {
	if D == nil || varName == "" {
		return nil, false
	}

	aij = valueOrZero(aij).Simplify()
	aii = valueOrZero(aii).Simplify()
	ajj = valueOrZero(ajj).Simplify()
	aji = valueOrZero(aji).Simplify()

	a := aij
	b := aii.Sub(ajj)
	c := aji.Neg()

	// Rebuild r for the reduced equation w'' = r*w as in solveRiccatiEliminationRationalSearch.
	da := D.DerivRationalFunc(a)
	if da == nil {
		return nil, false
	}
	logDerA := da.Div(a).Simplify()
	p := b.Add(logDerA).Neg().Simplify()
	q := a.Mul(c).Simplify()

	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	quarter := polynomial.NewRationalConst(big.NewRat(1, 4))

	dp := D.DerivRationalFunc(p)
	if dp == nil {
		return nil, false
	}
	r := dp.Mul(half).Add(p.Mul(p).Mul(quarter)).Sub(q).Simplify()

	omega, ok := solveRiccatiOmegaCase2Quadratic(r, D, varName, nil)
	if !ok || omega == nil {
		return nil, false
	}

	// u'/u = ω - p/2, and m = -(u'/u)/a
	pHalf := p.Mul(half).Simplify()
	omegaMinus, err := omega.Sub(NewQuadraticExpr(pHalf, polynomial.NewRationalZero(), omega.Delta))
	if err != nil {
		return nil, false
	}
	uOverU := omegaMinus.Neg()

	aQ := NewQuadraticExpr(a, polynomial.NewRationalZero(), omega.Delta)
	m, err := uOverU.Div(aQ)
	if err != nil {
		return nil, false
	}

	// Verify Riccati equation in K(√Δ): D(m) = a*m^2 + b*m + c
	dm, err := m.Deriv(D)
	if err != nil {
		return nil, false
	}
	m2, err := m.Mul(m)
	if err != nil {
		return nil, false
	}
	rhs, err := aQ.Mul(m2)
	if err != nil {
		return nil, false
	}
	bQ := NewQuadraticExpr(b, polynomial.NewRationalZero(), omega.Delta)
	bm, err := bQ.Mul(m)
	if err != nil {
		return nil, false
	}
	rhs, err = rhs.Add(bm)
	if err != nil {
		return nil, false
	}
	cQ := NewQuadraticExpr(c, polynomial.NewRationalZero(), omega.Delta)
	rhs, err = rhs.Add(cQ)
	if err != nil {
		return nil, false
	}
	res, err := dm.Sub(rhs)
	if err != nil {
		return nil, false
	}
	if !res.IsZero() {
		return nil, false
	}

	return m, true
}

func riccatiCase2Error(row, pivot int, m *QuadraticExpr) error {
	return &QuadraticExtensionRequiredError{Row: row, Pivot: pivot, M: m}
}
