package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-hryqo: the polynomial part of ∫B·y dx on y² = Z with B, Z ∈ K[x].
//
// D(v·y) = (Z·D(v) + (D(Z)/2)·v)·y/Z, so ∫B·y dx = v·y + ∫r/y dx exactly when
//
//	Z·D(v) + (D(Z)/2)·v + r = Z·B.
//
// This is Schultz (4.7)-(4.9), p.13, with the integral basis {1, y}, η = y, E = b = Z: the f-part
// has deg v ≤ deg B + 1 and the g-part r has deg r + 1 < deg Z, a CONSTANT when deg Z = 2. The
// old solver stopped one reduction short when Z has a linear term, so r kept an x, and it wrote
// r·log(x + y) for every Z, which differentiates to r/y only for Z = x² + K.

func hryqoPolyRat(coeffs ...*big.Rat) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		p = p.Add(polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalConst(c), i))
	}
	return p
}

// hryqoPoly builds Σ coeffs[i]·x^i.
func hryqoPoly(coeffs ...int64) *polynomial.PolyOverField {
	rats := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		rats[i] = big.NewRat(c, 1)
	}
	return hryqoPolyRat(rats...)
}

func hryqoD() *polynomial.DiffOperator {
	return &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": polynomial.NewRationalOne()}}
}

func hryqoRF(t *testing.T, p *polynomial.PolyOverField) *polynomial.RationalFunc {
	t.Helper()
	rf, err := polyOverFieldToRationalFuncExact(p)
	if err != nil {
		t.Fatalf("polyOverFieldToRationalFuncExact(%s): %v", p, err)
	}
	return rf
}

// hryqoExt builds y² = Z.
func hryqoExt(t *testing.T, Z *polynomial.PolyOverField) *AlgebraicExtension {
	t.Helper()
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	return NewAlgebraicExtension(y2.Add(polynomial.NewPolyOverFieldConst(hryqoRF(t, Z).Neg())), "x", "y")
}

// hryqoElement builds A + B·y.
func hryqoElement(ext *AlgebraicExtension, A, B *polynomial.RationalFunc) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	if A != nil {
		rep = rep.Add(polynomial.NewPolyOverFieldConst(A))
	}
	if B != nil {
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial("y", B, 1))
	}
	return NewAlgebraicFunction(rep, ext)
}

func hryqoBasis(t *testing.T, ext *AlgebraicExtension) *IntegralBasis {
	t.Helper()
	basis, err := ComputeIntegralBasis(ext)
	if err != nil || basis == nil {
		t.Fatalf("ComputeIntegralBasis: %v", err)
	}
	return basis
}

var hryqoQuadratics = []struct {
	name     string
	Z        *polynomial.PolyOverField
	sqrtLead bool // the leading coefficient is a square in Q
}{
	{"x^2+1", hryqoPoly(1, 0, 1), true},
	{"x^2+2x+2", hryqoPoly(2, 2, 1), true},
	{"4x^2+1", hryqoPoly(1, 0, 4), true},
	{"9x^2+4", hryqoPoly(4, 0, 9), true},
	{"4x^2+4x+5", hryqoPoly(5, 4, 4), true},
	{"x^2-1", hryqoPoly(-1, 0, 1), true},
	{"x^2+3x", hryqoPoly(0, 3, 1), true},
	{"x^2/4+1", hryqoPolyRat(big.NewRat(1, 1), nil, big.NewRat(1, 4)), true},
	{"2x^2+3", hryqoPoly(3, 0, 2), false},
	{"-x^2+1", hryqoPoly(1, 0, -1), false},
	{"3x^2+x-5", hryqoPoly(-5, 1, 3), false},
}

func TestSolveQuadraticPolynomialRDEReducesToConstant_hryqo(t *testing.T) {
	D := hryqoD()
	half := polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 2)))
	Zs := []struct {
		name string
		Z    *polynomial.PolyOverField
	}{
		{"x+1", hryqoPoly(1, 1)},
		{"x", hryqoPoly(0, 1)},
		{"2x-3", hryqoPoly(-3, 2)},
	}
	for _, q := range hryqoQuadratics {
		Zs = append(Zs, struct {
			name string
			Z    *polynomial.PolyOverField
		}{q.name, q.Z})
	}
	Bs := []struct {
		name string
		B    *polynomial.PolyOverField
	}{
		{"1", hryqoPoly(1)},
		{"x", hryqoPoly(0, 1)},
		{"x^2", hryqoPoly(0, 0, 1)},
		{"3x^3-x+2", hryqoPoly(2, -1, 0, 3)},
		{"x^4", hryqoPoly(0, 0, 0, 0, 1)},
	}
	for _, z := range Zs {
		for _, b := range Bs {
			t.Run(z.name+"/"+b.name, func(t *testing.T) {
				v, r, ok, err := solveQuadraticPolynomialRDE(z.Z, b.B, D, "x")
				if err != nil || !ok {
					t.Fatalf("expected a solution (Schultz (4.9) guarantees one for deg Z <= 2), got ok=%v err=%v", ok, err)
				}
				if r.Degree() > 0 {
					t.Fatalf("remainder r = %s is not a constant", r)
				}
				if z.Z.Degree() < 2 && !r.IsZero() {
					t.Fatalf("deg Z = %d leaves no log part, but r = %s", z.Z.Degree(), r)
				}
				if v.Degree() > b.B.Degree()+1 {
					t.Fatalf("deg v = %d exceeds deg B + 1 = %d", v.Degree(), b.B.Degree()+1)
				}
				Dv, err := D.DerivPolyOverField(v)
				if err != nil {
					t.Fatal(err)
				}
				DZ, err := D.DerivPolyOverField(z.Z)
				if err != nil {
					t.Fatal(err)
				}
				lhs := z.Z.Mul(Dv).Add(DZ.Mul(half).Mul(v)).Add(r)
				if diff := lhs.Sub(z.Z.Mul(b.B)); !diff.IsZero() {
					t.Fatalf("Z·v' + (Z'/2)·v + r - Z·B = %s, want 0 (v = %s, r = %s)", diff, v, r)
				}
			})
		}
	}
}

// For deg Z >= 3, ∫r/y dx with r != 0 is not a logarithm of x + y; the solver must report no
// solution of this shape rather than hand back a remainder as a log coefficient.
func TestSolveQuadraticPolynomialRDEDeclinesBeyondQuadratic_hryqo(t *testing.T) {
	D := hryqoD()
	for _, c := range []struct {
		name string
		Z, B *polynomial.PolyOverField
	}{
		{"x^3+1/1", hryqoPoly(1, 0, 0, 1), hryqoPoly(1)},
		{"x^3+x/x", hryqoPoly(0, 1, 0, 1), hryqoPoly(0, 1)},
	} {
		if _, _, ok, err := solveQuadraticPolynomialRDE(c.Z, c.B, D, "x"); err != nil || ok {
			t.Errorf("%s: want no solution, got ok=%v err=%v", c.name, ok, err)
		}
	}
	// B = (3/2)·Z' has the exact solution v = Z (L(Z) = (3/2)·Z·Z'), and r = 0.
	Z := hryqoPoly(1, 0, 0, 1)
	v, r, ok, err := solveQuadraticPolynomialRDE(Z, hryqoPolyRat(nil, nil, big.NewRat(9, 2)), D, "x")
	if err != nil || !ok || !r.IsZero() || !v.Sub(Z).IsZero() {
		t.Fatalf("x^3+1, B = 9x^2/2: want v = Z, r = 0; got v=%v r=%v ok=%v err=%v", v, r, ok, err)
	}
}

// d/dx[(1/s)·log(y + s·x + b/(2s))] = 1/y on y² = s²x² + bx + c, checked by exact
// differentiation in the function field.
func TestQuadraticReciprocalLogDifferentiatesToOneOverY_hryqo(t *testing.T) {
	D := hryqoD()
	for _, q := range hryqoQuadratics {
		t.Run(q.name, func(t *testing.T) {
			ext := hryqoExt(t, q.Z)
			s, arg, ok := quadraticReciprocalLog(hryqoRF(t, q.Z), "x", "y")
			if !q.sqrtLead {
				if ok {
					t.Fatalf("leading coefficient is not a square in Q, but got s = %v", s)
				}
				return
			}
			if !ok {
				t.Fatal("expected a log argument for a square leading coefficient")
			}
			basis := hryqoBasis(t, ext)
			oneOverY := hryqoElement(ext, nil, polynomial.NewRationalOne().Div(hryqoRF(t, q.Z)))
			term := LogTerm{Coeff: polynomial.NewRationalOne().Div(s), Argument: NewAlgebraicFunction(arg, ext)}
			verified, mismatch, err := verifyLogPartDerivative(oneOverY, []LogTerm{term}, basis, D)
			if err != nil || !verified {
				t.Fatalf("(1/%v)·log(%s) does not differentiate to 1/y: mismatch=%v err=%v", s, arg, mismatch, err)
			}
		})
	}
}

// integrateQuadraticPolynomial on A + B·y must return either a decline or a primitive that
// differentiates back to the integrand exactly.
func TestIntegrateQuadraticPolynomialGeneralQuadratic_hryqo(t *testing.T) {
	D := hryqoD()
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	Bs := []struct {
		name string
		B    *polynomial.RationalFunc
	}{
		{"1", polynomial.NewRationalOne()},
		{"x", x},
		{"x^2-3", x.Mul(x).Sub(polynomial.NewRationalConst(big.NewRat(3, 1)))},
	}
	for _, q := range hryqoQuadratics {
		for _, b := range Bs {
			t.Run(q.name+"/"+b.name, func(t *testing.T) {
				ext := hryqoExt(t, q.Z)
				field := polynomial.NewDifferentialField("x")
				f := hryqoElement(ext, nil, b.B)
				polyRes, err := integrateQuadraticPolynomial(f, ext, D, field)
				if err != nil {
					t.Fatalf("integrateQuadraticPolynomial: %v", err)
				}
				res, err := convertPolynomialIntegrationResult(polyRes, ext)
				if err != nil {
					t.Fatalf("convertPolynomialIntegrationResult: %v", err)
				}
				if res == nil || !res.IsElementary {
					if q.sqrtLead {
						t.Fatalf("expected an elementary primitive for a square leading coefficient, got %+v", res)
					}
					return
				}
				if !verifyIntegrationResultExactly(f, res, hryqoBasis(t, ext), D, field) {
					t.Fatalf("primitive does not differentiate to %s·y: %s + %d log term(s) %v",
						b.name, res.RationalPart, len(res.LogTerms), res.LogTerms)
				}
			})
		}
	}
}

// The core (the trigger in the hryqo report): f = y + c/x^k on y² = Z reached the polynomial route
// as one element and came back IsElementary with a primitive that did not differentiate to f.
func TestCoreQuadraticPolynomialRouteIsExact_hryqo(t *testing.T) {
	D := hryqoD()
	xPoly := polynomial.NewPolyVar("x")
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	invX := polynomial.NewRationalFunc(one, xPoly)
	invX2 := polynomial.NewRationalFunc(one, xPoly.Mul(xPoly))
	for _, c := range []struct {
		name       string
		Z          *polynomial.PolyOverField
		A          *polynomial.RationalFunc
		elementary bool
	}{
		{"4x^2+1/1+1/x", hryqoPoly(1, 0, 4), invX, true},
		{"9x^2+4/1+1/x", hryqoPoly(4, 0, 9), invX, true},
		{"x^2+2x+2/1+1/x", hryqoPoly(2, 2, 1), invX, true},
		{"x^2+1/1+1/x", hryqoPoly(1, 0, 1), invX, true},
		{"4x^2+1/1+1/x^2", hryqoPoly(1, 0, 4), invX2, true},
		{"2x^2+3/1+1/x", hryqoPoly(3, 0, 2), invX, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			ext := hryqoExt(t, c.Z)
			basis := hryqoBasis(t, ext)
			field := polynomial.NewDifferentialField("x")
			f := hryqoElement(ext, c.A, polynomial.NewRationalOne())
			res, err := IntegrateWithField(f, basis, D, field)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			if res == nil || !res.IsElementary {
				if c.elementary {
					t.Fatalf("expected an elementary primitive, got %+v", res)
				}
				return
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, field) {
				t.Fatalf("core primitive does not differentiate to the integrand: %s + log terms %v",
					res.RationalPart, res.LogTerms)
			}
		})
	}
}

// extractExactPartQuadratic must keep the y⁰ part of f in its remainder: f = D(exact) + remainder.
func TestExtractExactPartQuadraticKeepsBaseFieldPart_hryqo(t *testing.T) {
	D := hryqoD()
	Z := hryqoPoly(2, 2, 1)
	ext := hryqoExt(t, Z)
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("x"))
	f := hryqoElement(ext, invX, polynomial.NewRationalOne())
	exact, rem, ok := extractExactPartQuadratic(f, ext, D, nil)
	if !ok {
		t.Fatal("expected an exact part: A = Z has a linear term")
	}
	dExact, err := exact.Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	diff := dExact.Add(rem).Add(f.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if !algebraicFunctionIsZeroInField(diff, polynomial.NewDifferentialField("x")) {
		t.Fatalf("D(exact) + remainder - f = %s, want 0 (exact = %s, remainder = %s)", diff, exact, rem)
	}
}

// Exact verification of arcsin terms: arcsin(u) is certified only when 1 - u² = q²·Z with q a
// nonzero rational number, which fixes sqrt(1 - u²) = |q|·y on principal branches. The polynomial
// route's arcsin answers (arcsin(x) for 1/sqrt(1-x^2)) were trusted unchecked before hryqo, and a
// verifier that refused every arcsin turned them into half-angle arctan forms.
func TestArcsinDerivativeInField_hryqo(t *testing.T) {
	D := hryqoD()
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	rat := func(n, d int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(n, d)) }
	for _, c := range []struct {
		name string
		Z    *polynomial.PolyOverField
		u    *polynomial.RationalFunc
		ok   bool
	}{
		{"arcsin(x) on 1-x^2", hryqoPoly(1, 0, -1), xRF, true},
		{"arcsin(x/2) on 4-x^2", hryqoPoly(4, 0, -1), xRF.Mul(rat(1, 2)), true},
		{"arcsin(1-8x/3) on 3x-4x^2", hryqoPoly(0, 3, -4), rat(1, 1).Sub(xRF.Mul(rat(8, 3))), true},
		{"arcsin(-x) on 1-x^2", hryqoPoly(1, 0, -1), xRF.Neg(), true},
		{"arcsin(x) on 2-2x^2: q^2 = 1/2", hryqoPoly(2, 0, -2), xRF, false},
		{"arcsin(x) on 1+x^2: not a square", hryqoPoly(1, 0, 1), xRF, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			ext := hryqoExt(t, c.Z)
			d, ok := arcsinDerivativeInField(polynomial.NewRationalOne(), c.u, ext, D)
			if ok != c.ok {
				t.Fatalf("ok = %v, want %v", ok, c.ok)
			}
			if !ok {
				return
			}
			// D(arcsin u)² = D(u)²/(1 - u²): checks the field element up to the sign the rule fixes.
			du := D.DerivRationalFunc(c.u)
			want := du.Mul(du).Div(polynomial.NewRationalOne().Sub(c.u.Mul(c.u)))
			sq := d.Mul(d)
			diff := sq.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(want.Neg()), ext))
			if !algebraicFunctionIsZeroInField(diff, polynomial.NewDifferentialField("x")) {
				t.Fatalf("D(arcsin u)^2 = %s, want D(u)^2/(1-u^2) = %s", sq, want)
			}
		})
	}

	// A parameter in q has no sign: arcsin(x/a) on a² - x² stays uncertified.
	a := polynomial.NewPolyVar("a")
	Zpar := polynomial.NewRationalFunc(a.Mul(a).Sub(polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x"))), polynomial.NewPolyConst(big.NewRat(1, 1)))
	y2 := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2)
	extPar := NewAlgebraicExtension(y2.Add(polynomial.NewPolyOverFieldConst(Zpar.Neg())), "x", "y")
	if _, ok := arcsinDerivativeInField(polynomial.NewRationalOne(), xRF.Div(polynomial.NewRationalFunc(a, polynomial.NewPolyConst(big.NewRat(1, 1)))), extPar, D); ok {
		t.Fatal("arcsin(x/a) on a^2 - x^2 must not be certified: sqrt(1/a^2) has no decided sign")
	}
}

// verifyIntegrationResultExactly certifies 1/sqrt(1-x^2) = D(arcsin x) and rejects a wrong multiple.
func TestVerifyIntegrationResultExactlyArcsin_hryqo(t *testing.T) {
	D := hryqoD()
	Z := hryqoPoly(1, 0, -1)
	ext := hryqoExt(t, Z)
	basis := hryqoBasis(t, ext)
	field := polynomial.NewDifferentialField("x")
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	oneOverY := hryqoElement(ext, nil, polynomial.NewRationalOne().Div(hryqoRF(t, Z)))
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for _, c := range []struct {
		coeff int64
		want  bool
	}{{1, true}, {2, false}, {-1, false}} {
		res := &IntegrationResult{
			RationalPart: zero,
			ArctanTerms:  []*polynomial.RealLogTerm{{Coeff: polynomial.NewRationalConst(big.NewRat(c.coeff, 1)), Arg: xRF, IsArcsin: true}},
			IsElementary: true,
		}
		if got := verifyIntegrationResultExactly(oneOverY, res, basis, D, field); got != c.want {
			t.Errorf("%d*arcsin(x) as a primitive of 1/sqrt(1-x^2): verified = %v, want %v", c.coeff, got, c.want)
		}
	}
}
