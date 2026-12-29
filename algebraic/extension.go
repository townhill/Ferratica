package algebraic

import (
	"ferratica/polynomial"
	"fmt"
	"math/big"
)

// AlgebraicExtension represents a finite algebraic extension K(x, y)
// where y is a root of a monic irreducible polynomial f(y) in K(x)[y].
type AlgebraicExtension struct {
	MinimalPoly *polynomial.PolyOverField // The defining polynomial f(y)
	BaseVar     string                    // "x"
	ExtVar      string                    // "y"
}

// NewAlgebraicExtension creates a new algebraic extension defined by minimalPoly.
func NewAlgebraicExtension(minimalPoly *polynomial.PolyOverField, baseVar, extVar string) *AlgebraicExtension {
	return &AlgebraicExtension{
		MinimalPoly: minimalPoly,
		BaseVar:     baseVar,
		ExtVar:      extVar,
	}
}

// AlgebraicFunction represents an element in the algebraic extension K(x, y).
// It is represented as a polynomial in y with coefficients in K(x),
// modulo the MinimalPoly.
type AlgebraicFunction struct {
	Rep       *polynomial.PolyOverField // Polynomial in y (coefficients are RationalFuncs in x)
	Extension *AlgebraicExtension
}

// NewAlgebraicFunction creates a new element in the extension.
// It automatically reduces the representation modulo the minimal polynomial.
func NewAlgebraicFunction(rep *polynomial.PolyOverField, ext *AlgebraicExtension) *AlgebraicFunction {
	if rep == nil {
		return &AlgebraicFunction{Rep: polynomial.NewPolyOverFieldZero(), Extension: ext}
	}

	// Ensure the polynomial is expressed in the extension variable; if it is a
	// polynomial in the base variable only, treat it as a constant in y.
	// Ensure the polynomial is expressed in the extension variable; if it is a
	// polynomial in the base variable only, but contains the extension variable
	// in its structure, we must reformulate it to be a polynomial in the extension variable.
	if rep.Var != "" && rep.Var != ext.ExtVar {
		// Re-express the tower polynomial through an exact multivariate rational
		// embedding so lower-field denominators remain coefficients instead of
		// forcing a lossy flattening via ToPolyMV().
		repRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(rep)
		if err != nil {
			panic(fmt.Sprintf("NewAlgebraicFunction: failed to embed polynomial in extension variable %s: %v", ext.ExtVar, err))
		}
		rep = polynomial.RationalFuncToPolyOverField(repRF, ext.ExtVar)
	}

	// Reduce modulo the minimal polynomial so that deg_y(rep) < deg(minimal)
	minDeg := ext.MinimalPoly.Degree()
	reduced := rep
	if rep.Degree() >= minDeg {
		_, r, err := polynomial.PolyDivide(rep, ext.MinimalPoly)
		if err != nil {
			panic(fmt.Sprintf("failed to reduce element modulo minimal polynomial: %v", err))
		}
		reduced = r
	}

	return &AlgebraicFunction{Rep: reduced, Extension: ext}
}

// String returns the string representation.
func (f *AlgebraicFunction) String() string {
	return fmt.Sprintf("%v mod %v", f.Rep, f.Extension.MinimalPoly)
}

// Add adds two algebraic functions.
func (f *AlgebraicFunction) Add(other *AlgebraicFunction) *AlgebraicFunction {
	if f.Extension != other.Extension {
		panic("cannot add elements from different extensions")
	}
	sum := f.Rep.Add(other.Rep)
	return NewAlgebraicFunction(sum, f.Extension)
}

// Mul multiplies two algebraic functions.
func (f *AlgebraicFunction) Mul(other *AlgebraicFunction) *AlgebraicFunction {
	if f.Extension != other.Extension {
		panic("cannot multiply elements from different extensions")
	}
	prod := f.Rep.Mul(other.Rep)
	// The reduction is handled in NewAlgebraicFunction (once implemented)
	return NewAlgebraicFunction(prod, f.Extension)
}

// Inv computes the multiplicative inverse of the algebraic function.
func (f *AlgebraicFunction) Inv() (*AlgebraicFunction, error) {
	if f.Rep.IsZero() {
		return nil, fmt.Errorf("division by zero")
	}
	// Solve f.Rep * u = 1 (mod MinimalPoly) for the coefficients of u.
	//
	// This replaces an extended Euclidean remainder sequence (PolyXGCD). That sequence is
	// mathematically correct but returns a wildly unreduced Bézout cofactor, because
	// RationalFunc arithmetic cross multiplies instead of reducing at every step. For the
	// cubic-radical family it produced an inverse with a degree-32 denominator in x carrying
	// fifty-digit integer coefficients where the true inverse has a handful of terms, and
	// that size then propagated into z·v'·v⁻¹ and made the residue-field trace verification
	// explode. The multiplication matrix is deg(MinimalPoly) square — 3x3 for a cube root —
	// so the solve is small and its output is in lowest terms.
	invRep, err := polynomial.InvertModMinimalPolynomial(f.Rep, f.Extension.MinimalPoly, f.Extension.ExtVar)
	if err != nil {
		return nil, fmt.Errorf("AlgebraicFunction.Inv: %w", err)
	}

	return NewAlgebraicFunction(invRep, f.Extension), nil
}

// Deriv computes the derivative of the algebraic function using the operator D.
// D(g(x, y)) = g^kappa + g_y * y' where kappa applies D to coefficients, and
// y' = -M^kappa / M_y.
func (f *AlgebraicFunction) Deriv(D *polynomial.DiffOperator) (*AlgebraicFunction, error) {
	ext := f.Extension
	if D == nil {
		D = &polynomial.DiffOperator{
			VarDeriv: map[string]*polynomial.RationalFunc{
				ext.BaseVar: polynomial.NewRationalOne(),
			},
		}
	}

	M := ext.MinimalPoly

	// 1. Compute M_y (partial derivative w.r.t y)
	My, err := M.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("failed to compute M_y: %w", err)
	}

	// 2. Compute M^kappa (apply D to coefficients of M)
	MKappa, err := applyDerivToCoeffs(M, D, ext.ExtVar)
	if err != nil {
		return nil, fmt.Errorf("failed to compute M^kappa: %w", err)
	}

	// 3. Compute y' = -M^kappa / M_y
	funcMKappa := NewAlgebraicFunction(MKappa, ext)
	funcMy := NewAlgebraicFunction(My, ext)

	invMy, err := funcMy.Inv()
	if err != nil {
		return nil, fmt.Errorf("failed to invert M_y: %w", err)
	}

	yPrime := funcMKappa.Mul(invMy)
	yPrime = yPrime.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))

	// 4. Compute f^kappa (apply D to coefficients of f)
	fKappaPoly, err := applyDerivToCoeffs(f.Rep, D, ext.ExtVar)
	if err != nil {
		return nil, fmt.Errorf("failed to compute f^kappa: %w", err)
	}
	funcFKappa := NewAlgebraicFunction(fKappaPoly, ext)

	// 5. Compute f_y (partial wrt y)
	fy, err := f.Rep.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("failed to compute f_y: %w", err)
	}
	funcFy := NewAlgebraicFunction(fy, ext)

	// 6. Result = f^kappa + f_y * y'
	term2 := funcFy.Mul(yPrime)
	return funcFKappa.Add(term2), nil
}

func applyDerivToCoeffs(p *polynomial.PolyOverField, D *polynomial.DiffOperator, varName string) (*polynomial.PolyOverField, error) {
	if D == nil {
		return nil, fmt.Errorf("applyDerivToCoeffs: differential operator is required")
	}

	res := polynomial.NewPolyOverFieldZero()

	if p.Const != nil {
		dConst := D.DerivRationalFunc(p.Const)
		if dConst != nil {
			res = res.Add(polynomial.NewPolyOverFieldConst(dConst))
		}
	}

	for t := p.Head; t != nil; t = t.Next {
		dCoeff := D.DerivRationalFunc(t.Coeff)
		if dCoeff == nil {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(varName, dCoeff, t.Exp)
		res = res.Add(term)
	}

	return res, nil
}

// Norm computes the norm of the algebraic function over the base field k(x).
// Norm(f) = Resultant_y(f(y), M(y))
func (f *AlgebraicFunction) Norm() (*polynomial.RationalFunc, error) {
	if f == nil || f.Extension == nil || f.Extension.MinimalPoly == nil {
		return nil, fmt.Errorf("norm: missing extension")
	}
	// Quadratic shortcut: for l*y^2 + m*y + c the conjugates have sum -m/l and product c/l, so
	// Norm(a + b*y) = a^2 - (m/l)*a*b + (c/l)*b^2.
	if M := f.Extension.MinimalPoly; M.Degree() == 2 && (f.Rep == nil || f.Rep.Degree() < 2) {
		rep, min := coeffsFromPoly(f.Rep, 2), coeffsFromPoly(M, 3)
		a, b := rep[0], rep[1]
		norm := a.Mul(a)
		if b.IsZero() {
			return norm, nil
		}
		lead := min[2]
		if !min[1].IsZero() && !a.IsZero() {
			norm = norm.Sub(min[1].Div(lead).Mul(a).Mul(b))
		}
		return norm.Add(min[0].Div(lead).Mul(b.Mul(b))), nil
	}

	// Field norm Norm(g) = Res_y(M, g)/lc(M)^deg(g) = ∏_j g(α_j) for monic M.
	// The argument order matters: Res(g,M) = (-1)^{deg M·deg g}·Res(M,g), so the
	// previous Res(f.Rep, M) returned the wrong sign for odd-degree extensions
	// with odd-degree elements (e.g. Norm(y) for y^3=x gave -x). The degree-2
	// shortcut above already uses the correct (unsigned) a^2-b^2*g convention;
	// this matches it for n>=3. See Ferratica-qxtl.
	resPoly, err := polynomial.Resultant(f.Extension.MinimalPoly, f.Rep)
	if err != nil {
		return nil, fmt.Errorf("norm: resultant failed: %w", err)
	}

	// The resultant is a polynomial in y of degree 0 (since M is irreducible and f is reduced).
	// Unless f is 0, then Res is 0.
	if resPoly.Degree() > 0 {
		// This should not happen if M is irreducible and f != 0 mod M.
		// If f = 0, Res = 0 (degree -inf or 0).
		return nil, fmt.Errorf("norm: resultant degree > 0 (%d)", resPoly.Degree())
	}

	if resPoly.IsZero() {
		return polynomial.NewRationalZero(), nil
	}

	// Extract constant term (which is a RationalFunc)
	norm := resPoly.Const
	if lead := f.Extension.MinimalPoly.LeadingCoeff(); !lead.IsOne() {
		for range f.Rep.Degree() {
			norm = norm.Div(lead)
		}
	}
	return norm, nil
}
