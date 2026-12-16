package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// RadicalCoupledSystem represents D(H) = A·H + G for a simple radical y^n = f(x).
// In this setting A is diagonal with entries (j/n) * f'/f for j>=1.
type RadicalCoupledSystem struct {
	N       int                        // Degree n of the radical
	F       *polynomial.RationalFunc   // radicand f(x)
	FPrime  *polynomial.RationalFunc   // derivative f'(x)
	G       []*polynomial.RationalFunc // RHS coefficients g_0..g_{n-1}
	D       *polynomial.DiffOperator   // derivation
	BaseVar string                     // base variable (x)
	Field   *polynomial.DifferentialField
}

// BuildMatrix builds the diagonal matrix A with entries (j/n) * f'/f for j>=1.
func (sys *RadicalCoupledSystem) BuildMatrix() [][]*polynomial.RationalFunc {
	n := sys.N
	A := make([][]*polynomial.RationalFunc, n)
	for i := range A {
		A[i] = make([]*polynomial.RationalFunc, n)
		for j := range A[i] {
			A[i][j] = polynomial.NewRationalZero()
		}
	}

	if sys.F == nil || sys.FPrime == nil {
		return A
	}

	fPrimeOverF := sys.FPrime.Div(sys.F)
	for j := 1; j < n; j++ {
		coeff := polynomial.NewRationalConst(big.NewRat(int64(j), int64(n)))
		A[j][j] = coeff.Mul(fPrimeOverF)
	}
	return A
}

// Solve attempts to find H such that D(H) + A·H = G.
// For the simple radical case, A is diagonal so we solve n scalar RDEs.
func (sys *RadicalCoupledSystem) Solve() ([]*polynomial.RationalFunc, error) {
	if sys.D == nil {
		return nil, fmt.Errorf("RadicalCoupledSystem: derivation is nil")
	}
	if sys.N <= 0 {
		return nil, fmt.Errorf("RadicalCoupledSystem: invalid degree %d", sys.N)
	}

	A := sys.BuildMatrix()
	n := sys.N
	H := make([]*polynomial.RationalFunc, n)

	for i := 0; i < n; i++ {
		var g *polynomial.RationalFunc
		if sys.G != nil && i < len(sys.G) {
			g = sys.G[i]
		}
		if g == nil {
			g = polynomial.NewRationalZero()
		}

		a := A[i][i]

		// Fast path when f'(x) is constant in the field and g is constant:
		// h = g * f / (f' * (1 + i/n))
		isConstG := polynomial.IsConstantInField(g, sys.Field) || polynomial.IsConstantWithDerivation(g, sys.D)
		isConstFPrime := polynomial.IsConstantInField(sys.FPrime, sys.Field) || polynomial.IsConstantWithDerivation(sys.FPrime, sys.D)
		if sys.F != nil && sys.FPrime != nil && isConstG && isConstFPrime && !sys.FPrime.IsZero() {
			denFactor := big.NewRat(int64(n+i), int64(n))
			denom := sys.FPrime.Mul(polynomial.NewRationalConst(denFactor))
			if denom != nil && !denom.IsZero() {
				H[i] = g.Div(denom).Mul(sys.F)
				continue
			}
		}

		// Fast path: a = c/(x+b) with c constant and g constant -> h = (g/(c+1)) * (x+b)
		if coeff, shift, ok := constOverAffineX(a, sys.BaseVar); ok && polynomial.IsConstantInField(g, sys.Field) {
			gConst := extractConstant(g)
			if gConst != nil {
				den := new(big.Rat).Add(coeff, big.NewRat(1, 1))
				if den.Sign() != 0 {
					rat := new(big.Rat).Quo(gConst, den)
					xPoly := polynomial.NewPolyVar(sys.BaseVar)
					if shift.Sign() != 0 {
						xPoly = xPoly.Add(polynomial.NewPolyConst(shift))
					}
					H[i] = polynomial.NewRationalFunc(
						xPoly,
						polynomial.NewPolyConst(big.NewRat(1, 1)),
					).Mul(polynomial.NewRationalConst(rat))
					continue
				}
			}
		}

		result, err := polynomial.RischDEGeneral(a, g, sys.D, sys.Field, sys.BaseVar)
		if err != nil {
			return nil, fmt.Errorf("RadicalCoupledSystem: RDE failed for coeff %d: %w", i, err)
		}
		// No solution in the base field means no polynomial antiderivative exists in this
		// simple radical extension (it may still be non-elementary overall).
		if result == nil || !result.HasSolution {
			return nil, nil
		}
		H[i] = result.Y
	}

	return H, nil
}

// constOverAffineX checks whether r = c / (x + b) with c, b constants and leading coeff 1.
func constOverAffineX(r *polynomial.RationalFunc, baseVar string) (*big.Rat, *big.Rat, bool) {
	if r == nil || r.IsZero() {
		return nil, nil, false
	}
	if r.Num == nil || r.Num.Var != "" || r.Num.Head != nil {
		return nil, nil, false
	}
	numConst := r.Num.Const
	if numConst == nil {
		return nil, nil, false
	}
	if r.Den == nil || r.Den.Var != baseVar || r.Den.Head == nil || r.Den.Head.Next != nil {
		return nil, nil, false
	}
	if r.Den.Head.Exp != 1 || r.Den.Head.Coeff == nil || r.Den.Head.Coeff.Var != "" || r.Den.Head.Coeff.Head != nil || r.Den.Head.Coeff.Const == nil {
		return nil, nil, false
	}
	headCoeff := r.Den.Head.Coeff.Const
	if headCoeff.Sign() == 0 {
		return nil, nil, false
	}
	shift := big.NewRat(0, 1)
	coeff := new(big.Rat).Set(numConst)
	coeff.Quo(coeff, headCoeff)
	if r.Den.Const != nil {
		shift = new(big.Rat).Quo(r.Den.Const, headCoeff)
	}
	return coeff, shift, true
}

// extractConstant returns the rational value of a constant RationalFunc.
func extractConstant(r *polynomial.RationalFunc) *big.Rat {
	if r == nil {
		return nil
	}
	if r.Num == nil || r.Num.Var != "" || r.Num.Head != nil || r.Num.Const == nil {
		return nil
	}
	if r.Den == nil || r.Den.Var != "" || r.Den.Head != nil || r.Den.Const == nil {
		return nil
	}
	val := new(big.Rat).Set(r.Num.Const)
	val.Quo(val, r.Den.Const)
	return val
}
