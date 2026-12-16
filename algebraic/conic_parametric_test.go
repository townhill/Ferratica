package algebraic

import (
	"errors"
	"math/big"
	"math/cmplx"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// Ferratica-xxwqk: the genus-0 completion over a parametric constant field
// K = Q(params). Every integral on a conic y^2 = Q(x) is elementary, so the core must never
// report a non-elementary verdict there; before this change it did (M7 in the bead: "remainder
// after logarithmic derivative subtraction is not exact" on (a+c*x^2)^(3/2)/(d+g*x)^2, y/(d+g*x),
// 1/(y*(d+g*x))), because rationalConicModel admits only rational coefficients.
//
// Each answer below is accepted inside the completion only after the exact in-field verification
// (verifyIntegrationResultExactly); here it is checked once more, independently of the field
// arithmetic, by complex central differences at a numeric specialization of the parameters.

// parametricConicCases covers the twist (Q(0) = a is a non-square of K, no K-point found), the
// K-point constructions (c a square: x0 = 0; a square: a point at infinity; linear Q: a branch
// point), a general quadratic with a linear term, poles of every order, a pole at a branch point
// (B shares a factor with Q), polynomial numerators (poles at infinity only), and parameters named
// t and z (the names of the chart parameter and of the RootSum variable).
var parametricConicCases = []string{
	"(a+c*x^2)^(3/2)/(d+g*x)^2",
	"(a+c*x^2)^(3/2)/(d+g*x)^3",
	"(a+c*x^2)^(3/2)/(d+g*x)^5",
	"sqrt(a+c*x^2)/(d+g*x)",
	"sqrt(a+c*x^2)/(d+g*x)^5",
	"1/(sqrt(a+c*x^2)*(d+g*x))",
	"1/(sqrt(a+c*x^2)*(d+g*x)^3)",
	"x/(sqrt(a+c*x^2)*(d+g*x)^4)",
	"1/((d+g*x)^4*(a+c*x^2)^(3/2))",
	"sqrt(a^2+c*x^2)/(d+g*x)",
	"sqrt(a+c^2*x^2)/(d+g*x)",
	"sqrt(a+b*x)/(d+g*x)",
	"sqrt(a+b*x+c*x^2)/(d+g*x)^2",
	"x^3*sqrt(a+b*x+c*x^2)",
	"sqrt(t+c*x^2)/(z+g*x)",
	// A pole at the chart point x0 = 0 (the twist by d = Q(0) = a).
	"(A+B*x)*(a+b*x+c*x^2)^(3/2)/x^5",
}

var parametricConicEnv = map[string]complex128{
	"a": complex(1.3, 0), "b": complex(-0.4, 0), "c": complex(0.7, 0), "d": complex(0.9, 0),
	"g": complex(1.1, 0), "t": complex(1.7, 0), "z": complex(0.6, 0), "A": complex(0.8, 0),
	"B": complex(-1.2, 0), "f": complex(0.5, 0),
}

func parametricConicFixture(t *testing.T, integrand string) (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator, *polynomial.DifferentialField) {
	t.Helper()
	f, ext, field := linearRadicalFixture(t, integrand)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("%s: basis: %v", integrand, err)
	}
	D := field.DerivOp
	if D == nil {
		D = polynomial.CreateBaseDiffOperator(ext.BaseVar)
	}
	return f, basis, D, field
}

func TestParametricConicCompletionIntegratesFamily(t *testing.T) {
	for _, in := range parametricConicCases {
		t.Run(in, func(t *testing.T) {
			f, basis, D, field := parametricConicFixture(t, in)
			if !isParametricConicIntegrand(f, basis, D, field) {
				t.Fatalf("not recognised as a parametric conic integrand (ext %v)", basis.Extension.MinimalPoly)
			}
			res, ok := tryParametricConicCompletion(f, basis, D, field)
			if !ok || res == nil || !res.IsElementary {
				t.Fatalf("parametric genus-0 completion declined")
			}
			assertParametricConicPrimitiveNumerically(t, f, res)
		})
	}
}

// TestParametricConicNeverClaimsNonElementary pins the soundness half: through the public core
// entry point a parametric conic integrand is integrated, or declined with the typed
// ErrGenusZeroConicUnsupported, never answered with a non-elementary verdict.
func TestParametricConicNeverClaimsNonElementary(t *testing.T) {
	for _, in := range []string{
		"(a+c*x^2)^(3/2)/(d+g*x)^2", // M7 in the bead: was IsElementary=false
		"sqrt(a+c*x^2)/(d+g*x)",
		"1/(sqrt(a+c*x^2)*(d+g*x))",
		// A quadratic pole: residue field of degree 4 over K, declined by the verification-cost
		// guard (parametricRootSumVerifiable), so this must come back as the typed decline.
		"1/((d+g*x+f*x^2)*sqrt(a+c*x^2))",
	} {
		t.Run(in, func(t *testing.T) {
			f, basis, D, field := parametricConicFixture(t, in)
			res, err := IntegrateWithField(f, basis, D, field)
			if err != nil {
				if !errors.Is(err, ErrGenusZeroConicUnsupported) {
					t.Fatalf("untyped failure on a genus-0 integrand: %v", err)
				}
				return
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("non-elementary verdict on a genus-0 integrand: %+v", res)
			}
			assertParametricConicPrimitiveNumerically(t, f, res)
		})
	}
}

// TestParametricConicVerificationRejectsCorruptedResults: the acceptance gate, including the
// closed-form quadratic RootSum derivative it now uses over a parametric K, must reject an answer
// whose log part or rational part is wrong.
func TestParametricConicVerificationRejectsCorruptedResults(t *testing.T) {
	f, basis, D, field := parametricConicFixture(t, "(a+c*x^2)^(3/2)/(d+g*x)^2")
	res, ok := tryParametricConicCompletion(f, basis, D, field)
	if !ok {
		t.Fatalf("completion declined")
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, field) {
		t.Fatalf("the genuine result does not verify")
	}
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	corrupted := 0
	for i, lt := range res.LogTerms {
		if lt.CoeffPoly == nil || lt.CoeffPoly.Degree() != 2 {
			continue
		}
		corrupted++
		// Doubling every root of the RootSum polynomial (z -> z/2) doubles the residues.
		bad := *res
		bad.LogTerms = append([]LogTerm(nil), res.LogTerms...)
		P := lt.CoeffPoly
		scaled := polynomial.NewPolyOverFieldZero()
		if P.Const != nil {
			scaled = scaled.Add(polynomial.NewPolyOverFieldConst(P.Const.Mul(two).Mul(two)))
		}
		for term := P.Head; term != nil; term = term.Next {
			c := term.Coeff
			if term.Exp == 0 {
				scaled = scaled.Add(polynomial.NewPolyOverFieldConst(c.Mul(two).Mul(two)))
				continue
			}
			if term.Exp == 1 {
				c = c.Mul(two)
			}
			scaled = scaled.Add(polynomial.NewPolyOverFieldMonomial(P.Var, c, term.Exp))
		}
		bad.LogTerms[i].CoeffPoly = scaled
		if verifyIntegrationResultExactly(f, &bad, basis, D, field) {
			t.Fatalf("log term %d with doubled residues was accepted", i)
		}
	}
	if corrupted == 0 {
		t.Fatalf("no quadratic RootSum term to corrupt in %d log terms", len(res.LogTerms))
	}
	bad := *res
	bad.RationalPart = res.RationalPart.Scale(two)
	if verifyIntegrationResultExactly(f, &bad, basis, D, field) {
		t.Fatalf("a doubled rational part was accepted")
	}
}

// TestParametricConicGateScope: the parametric route admits symbolic parameters, and only them.
func TestParametricConicGateScope(t *testing.T) {
	// No parameters: the rational completion's business, not this one.
	e, basis, D := conicFixture(t, 3, 0, -1)
	if isParametricConicIntegrand(e.y, basis, D, nil) {
		t.Fatalf("a conic over Q was taken by the parametric route")
	}

	f, basis, D, field := parametricConicFixture(t, "sqrt(a+c*x^2)/(d+g*x)")
	if !isParametricConicIntegrand(f, basis, D, field) {
		t.Fatalf("parameters a, c, d, g were not recognised as constants")
	}
	// Without a field, a symbol counts as a parameter only through D.ConstantVars.
	bare := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{basis.Extension.BaseVar: polynomial.NewRationalOne()}}
	if isParametricConicIntegrand(f, basis, bare, nil) {
		t.Fatalf("unregistered symbols were taken as constants without a field")
	}
	bare.ConstantVars = map[string]bool{"a": true, "c": true, "d": true, "g": true}
	if !isParametricConicIntegrand(f, basis, bare, nil) {
		t.Fatalf("D.ConstantVars parameters were not recognised")
	}
	// A symbol with a nonzero derivation is a generator, not a constant.
	gen := bare.Clone()
	gen.VarDeriv["g"] = polynomial.NewRationalOne()
	if isParametricConicIntegrand(f, basis, gen, nil) {
		t.Fatalf("a non-constant generator was taken as a parameter")
	}
	// An algebraic constant is excluded: the non-square decision for the twist scalar is made
	// in Q(params).
	isConst := parametricConicConstant(basis.Extension, D, &polynomial.DifferentialField{
		BaseVar: basis.Extension.BaseVar,
		DerivOp: D,
		ConstField: &polynomial.ConstantFieldSpec{AlgebraicConstants: []*polynomial.AlgebraicNumber{
			{Rep: polynomial.NewPolyVar("a")},
		}},
	})
	if isConst("a") || !isConst("c") {
		t.Fatalf("algebraic constant a admitted (%v) or parameter c rejected (%v)", isConst("a"), isConst("c"))
	}
}

// TestConicPencilIntegrandIsTheComposition checks the reduced-by-construction t-line integrand
// against the direct composition B(x(t)) * w(t) * x'(t), including the cancellations it
// performs: W against a pole of B at a root of Q (both factors of W^2 go), and t against
// Dn = t^2 for a linear Q.
func TestConicPencilIntegrandIsTheComposition(t *testing.T) {
	rf := func(s string) *polynomial.RationalFunc {
		t.Helper()
		parsed, errs := parser.Parse(s)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", s, errs)
		}
		r, err := polynomial.NewFieldBuilder("x").BuildNormalized(parsed)
		if err != nil || r == nil {
			t.Fatalf("build %q: %v", s, err)
		}
		return r
	}
	toRF := func(p *polynomial.PolyOverField) *polynomial.RationalFunc {
		t.Helper()
		r, err := polynomial.PolyOverFieldToRationalFuncMultivariate(p)
		if err != nil {
			t.Fatalf("convert: %v", err)
		}
		return r
	}
	for _, tc := range []struct {
		name            string
		A, B, C, x0, y0 string
		Bx              string
		wantDenDegree   int
		wantFactors     int
	}{
		// w^2 = a*(a + c*x^2) through (0, a): the twist chart of the OG row.
		{"twist chart, double pole", "a*c", "0", "a^2", "0", "a", "1/(d+g*x)^2", 6, 2},
		// w^2 = s^2 + c*x^2 through (0, s), B = 1/Q: Vhom = W^2 cancels completely.
		{"pole at a branch point", "c", "0", "s^2", "0", "s", "1/(s^2+c*x^2)", 2, 1},
		// w^2 = b*x + a through (-a/b, 0): Dn^3 = t^6 loses the t^2 of W^2.
		{"linear radicand", "0", "b", "a", "-a/b", "0", "x/(d+g*x)", 6, 2},
		// A pole at the chart point x0 = 0: x splits off as the LINEAR factor -2*a*t, (d+g*x)
		// keeps its quadratic image, Dn carries infinity.
		{"pole at the chart point", "a*c", "0", "a^2", "0", "a", "1/(x*(d+g*x))", 1 + 2 + 2, 3},
	} {
		t.Run(tc.name, func(t *testing.T) {
			A, B, C := rf(tc.A), rf(tc.B), rf(tc.C)
			pd := newConicPencilData(A, B, C, rf(tc.x0), rf(tc.y0), "t")
			Bx := rf(tc.Bx)
			num, factors, err := conicPencilIntegrand(Bx, "x", pd)
			if err != nil {
				t.Fatalf("conicPencilIntegrand: %v", err)
			}
			xT := toRF(pd.N).Div(toRF(pd.Dn))
			wT := toRF(pd.W).Div(toRF(pd.Dn))
			if !wT.Mul(wT).Sub(xT.Mul(xT).Mul(A).Add(xT.Mul(B)).Add(C)).Simplify().IsZero() {
				t.Fatalf("(x(t), w(t)) is not on the conic")
			}
			bT, err := substituteRationalWithMap(Bx, map[string]*polynomial.RationalFunc{"x": xT})
			if err != nil {
				t.Fatalf("substitute: %v", err)
			}
			want := bT.Mul(wT).Mul(differentiateRationalInT(xT, "t"))
			den := polynomial.NewRationalOne()
			degree := 0
			for _, f := range factors {
				den = den.Mul(toRF(f))
				degree += f.Degree()
			}
			got := toRF(num).Div(den)
			if !got.Sub(want).Simplify().IsZero() {
				t.Fatalf("reduced integrand %v differs from the composition %v", got, want)
			}
			if degree != tc.wantDenDegree || len(factors) != tc.wantFactors {
				t.Fatalf("denominator factors %v (total degree %d), want %d factors of total degree %d",
					factors, degree, tc.wantFactors, tc.wantDenDegree)
			}
		})
	}
}

// TestQuadraticRootSumLogDerivativeMatchesTrace checks the closed form against the compositum
// trace solve it replaces, on quadratic residue polynomials with and without a linear term and
// with a constant part in the root coefficient.
func TestQuadraticRootSumLogDerivativeMatchesTrace(t *testing.T) {
	e, _, D := conicFixture(t, 3, 1, -2)
	ext := e.ext
	z := func(c *polynomial.RationalFunc, k int) *polynomial.PolyOverField {
		if k == 0 {
			return polynomial.NewPolyOverFieldConst(c)
		}
		return polynomial.NewPolyOverFieldMonomial("z", c, k)
	}
	q := func(n, d int64) *polynomial.RationalFunc { return polynomial.NewRationalConst(big.NewRat(n, d)) }
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	// v = (x + z) + (2 - z*x)*y
	v := polynomial.NewPolyOverFieldConst(xRF.Add(zRF)).
		Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, q(2, 1).Sub(zRF.Mul(xRF)), 1))
	for _, tc := range []struct {
		name string
		P    *polynomial.PolyOverField
		c    *polynomial.PolyOverField
	}{
		{"z^2-5, bare root", z(q(1, 1), 2).Add(z(q(-5, 1), 0)), nil},
		{"3z^2+z-7, c=z/2", z(q(3, 1), 2).Add(z(q(1, 1), 1)).Add(z(q(-7, 1), 0)), z(q(1, 2), 1)},
		{"z^2-2z-1, c=1/3+z", z(q(1, 1), 2).Add(z(q(-2, 1), 1)).Add(z(q(-1, 1), 0)), z(q(1, 1), 1).Add(z(q(1, 3), 0))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := quadraticRootSumLogDerivative(tc.P, v, tc.c, ext, D)
			if !ok {
				t.Fatalf("closed form declined")
			}
			vf := NewAlgebraicFunction(v, ext)
			dv, err := vf.Deriv(D)
			if err != nil {
				t.Fatalf("deriv: %v", err)
			}
			want, ok, err := solveAlgebraicDLogTraceOverField(tc.P, vf, dv, tc.c, nil)
			if err != nil || !ok {
				t.Fatalf("trace solve: ok=%v err=%v", ok, err)
			}
			if !algebraicFunctionIsZero(got.Add(want.Scale(q(-1, 1)))) {
				t.Fatalf("closed form %v != trace %v", got.Rep, want.Rep)
			}
		})
	}
	// A double root is not covered: the sum runs over one root there.
	if _, ok := quadraticRootSumLogDerivative(z(q(1, 1), 2).Add(z(q(-2, 1), 1)).Add(z(q(1, 1), 0)), v, nil, ext, D); ok {
		t.Fatalf("closed form accepted a residue polynomial with a double root")
	}
}

// assertParametricConicPrimitiveNumerically specializes the parameters (parametricConicEnv) and
// compares a complex central difference of the result with the integrand, both evaluated
// directly from their representations with y = principal sqrt of the radicand.
func assertParametricConicPrimitiveNumerically(t *testing.T, f *AlgebraicFunction, res *IntegrationResult) {
	t.Helper()
	ext := f.Extension
	radicand := ext.MinimalPoly.Const.Neg()
	env := func(x complex128) map[string]complex128 {
		m := map[string]complex128{}
		for k, v := range parametricConicEnv {
			m[k] = v
		}
		m[ext.BaseVar] = x
		m[ext.ExtVar] = cmplx.Sqrt(conicEvalRF(radicand, m))
		return m
	}
	roots := func(p *polynomial.PolyOverField, m map[string]complex128) []complex128 {
		var a, b complex128
		c := conicEvalRF(p.Const, m)
		for term := p.Head; term != nil; term = term.Next {
			switch term.Exp {
			case 0:
				c = conicEvalRF(term.Coeff, m)
			case 1:
				b = conicEvalRF(term.Coeff, m)
			case 2:
				a = conicEvalRF(term.Coeff, m)
			default:
				t.Fatalf("RootSum polynomial of degree %d not handled by the test evaluator", term.Exp)
			}
		}
		if a == 0 {
			return []complex128{-c / b}
		}
		d := cmplx.Sqrt(b*b - 4*a*c)
		return []complex128{(-b + d) / (2 * a), (-b - d) / (2 * a)}
	}
	F := func(x complex128) complex128 {
		m := env(x)
		s := conicEvalPOF(res.RationalPart.Rep, m)
		for _, lt := range res.LogTerms {
			if lt.CoeffPoly == nil || lt.CoeffPoly.Degree() < 1 {
				s += conicEvalRF(lt.Coeff, m) * cmplx.Log(conicEvalPOF(lt.Argument.Rep, m))
				continue
			}
			zVar := lt.CoeffPoly.Var
			// A RootSum term carries its argument as Argument (this file's producer) or only as
			// AlgArgument, a polynomial in the generator and z (the RootSum producers on main).
			arg := lt.AlgArgument
			if lt.Argument != nil {
				arg = lt.Argument.Rep
			}
			for _, r := range roots(lt.CoeffPoly, m) {
				mz := env(x)
				mz[zVar] = r
				c := r
				if lt.RootCoeffPoly != nil {
					c = conicEvalPOF(lt.RootCoeffPoly, mz)
				}
				s += c * cmplx.Log(conicEvalPOF(arg, mz))
			}
		}
		for _, at := range res.ArctanTerms {
			s += conicEvalRF(at.Coeff, m) * cmplx.Atan(conicEvalRF(at.Arg, m))
		}
		return s
	}
	for _, x := range []complex128{complex(0.3, 0.2), complex(-0.2, 0.15), complex(0.1, -0.25), complex(1.7, 0.3)} {
		h := complex(1e-6, 0)
		got := (F(x+h) - F(x-h)) / (2 * h)
		want := conicEvalPOF(f.Rep, env(x))
		if rel := cmplx.Abs(got-want) / cmplx.Abs(want); rel > 1e-6 {
			t.Fatalf("x=%v: d/dx(result) = %v, integrand = %v (rel %.2e)", x, got, want, rel)
		}
	}
}
