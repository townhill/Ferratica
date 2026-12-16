package algebraic

import (
	"errors"
	"math/big"
	"math/cmplx"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-34ns and Ferratica-0p7r: on a conic y^2 = Q(x) (genus 0) every
// integral is elementary, yet the generic quadratic core returned IsElementary=false for
// y/(3x+2) and 1/(y+x) on y^2 = 3-x-10x^2 and for y/(x+2)^2 on y^2 = 2-x^2: it assembles only
// the finite residue divisors, so the infinity logarithms (34ns) and the divisors crossing
// finite and infinite places (0p7r) were missing. The genus-0 completion pulls the integrand
// back to the t-line through a rational point, integrates the rational function completely and
// maps back; every result is verified exactly in the function field, and here additionally
// by an independent complex evaluation.

type conicCase struct {
	name       string
	c0, c1, c2 int64 // y^2 = c0 + c1*x + c2*x^2
	build      func(e conicElems) *AlgebraicFunction
	f          func(x, y complex128) complex128
}

type conicElems struct {
	ext  *AlgebraicExtension
	x, y *AlgebraicFunction
}

func (e conicElems) lin(a, b int64) *AlgebraicFunction { // a*x + b
	return e.x.Scale(polynomial.NewRationalConst(big.NewRat(a, 1))).Add(e.cst(b))
}

func (e conicElems) cst(b int64) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(b, 1))), e.ext)
}

func mustInv(t *testing.T, a *AlgebraicFunction) *AlgebraicFunction {
	t.Helper()
	inv, err := a.Inv()
	if err != nil {
		t.Fatalf("inverse: %v", err)
	}
	return inv
}

func conicFixture(t *testing.T, c0, c1, c2 int64) (conicElems, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	Q := x.Mul(x).Mul(polynomial.NewPolyConst(big.NewRat(c2, 1))).
		Add(x.Mul(polynomial.NewPolyConst(big.NewRat(c1, 1)))).
		Add(polynomial.NewPolyConst(big.NewRat(c0, 1)))
	qRF := polynomial.NewRationalFunc(Q, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).Add(polynomial.NewPolyOverFieldConst(qRF.Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	xRF := polynomial.NewRationalFunc(x, polynomial.NewPolyConst(big.NewRat(1, 1)))
	e := conicElems{
		ext: ext,
		x:   NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(xRF), ext),
		y:   NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), ext),
	}
	return e, basis, polynomial.CreateBaseDiffOperator("x")
}

func TestGenusZeroConicCompletionIntegratesFormerNonElementaryVerdicts(t *testing.T) {
	cases := []conicCase{
		// 34ns: the reproducer from the issue.
		{"34ns y/(3x+2)", 3, -1, -10, func(e conicElems) *AlgebraicFunction {
			return e.y.Mul(mustInv(t, e.lin(3, 2)))
		}, func(x, y complex128) complex128 { return y / (3*x + 2) }},
		// 0p7r: reciprocal radical sums.
		{"0p7r 1/(y+x)", 3, -1, -10, func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.x))
		}, func(x, y complex128) complex128 { return 1 / (y + x) }},
		{"0p7r 1/(y+x+1)", 3, -1, -10, func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.lin(1, 1)))
		}, func(x, y complex128) complex128 { return 1 / (y + x + 1) }},
		{"0p7r 1/(y+x), y^2=7-3x^2", 7, 0, -3, func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.x))
		}, func(x, y complex128) complex128 { return 1 / (y + x) }},
		{"0p7r 1/(y+x+2), y^2=5-x^2", 5, 0, -1, func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.lin(1, 2)))
		}, func(x, y complex128) complex128 { return 1 / (y + x + 2) }},
		// 525l family at core level: residues +-i sqrt(2) over x=-2 and +-i at infinity.
		{"525l y/(x+2)^2", 2, 0, -1, func(e conicElems) *AlgebraicFunction {
			d := e.lin(1, 2)
			return e.y.Mul(mustInv(t, d.Mul(d)))
		}, func(x, y complex128) complex128 { return y / ((x + 2) * (x + 2)) }},
		{"525l y/(x+3)^2", 2, 0, -1, func(e conicElems) *AlgebraicFunction {
			d := e.lin(1, 3)
			return e.y.Mul(mustInv(t, d.Mul(d)))
		}, func(x, y complex128) complex128 { return y / ((x + 3) * (x + 3)) }},
		{"x*y/(x-2)^2 on 3-x-x^2", 3, -1, -1, func(e conicElems) *AlgebraicFunction {
			d := e.lin(1, -2)
			return e.x.Mul(e.y).Mul(mustInv(t, d.Mul(d)))
		}, func(x, y complex128) complex128 { return x * y / ((x - 2) * (x - 2)) }},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			e, basis, D := conicFixture(t, tc.c0, tc.c1, tc.c2)
			f := tc.build(e)
			res, err := IntegrateWithField(f, basis, D, nil)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("genus-0 integrand not integrated: res=%v err=%v", res, err)
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
				t.Fatalf("result does not differentiate back to the integrand exactly")
			}
			assertConicPrimitiveNumerically(t, res, tc)
		})
	}
}

// Conics with no rational point are still genus 0, so their integrals are elementary. Legendre's
// theorem proves none of these has a point over Q:
//   - x^2 + y^2 = 3 (3 is not a sum of two rational squares),
//   - 3x^2 + y^2 = 2 (descent mod 3),
//   - y^2 = 5 - x - x^2, i.e. (2x+1)^2 + (2y)^2 = 21 = 3*7.
// Until Ferratica-p04f the core could only decline them with the typed error; it now
// integrates them over the quadratic twist (conic_quadratic_twist.go), so a decline is a
// regression and a "non-elementary" answer would be false.
func TestGenusZeroConicWithoutRationalPointNeverClaimsNonElementary(t *testing.T) {
	for _, q := range [][3]int64{{3, 0, -1}, {2, 0, -3}, {5, -1, -1}} {
		e, basis, D := conicFixture(t, q[0], q[1], q[2])
		if _, _, status := findRationalConicPoint(big.NewRat(q[2], 1), big.NewRat(q[1], 1), big.NewRat(q[0], 1)); status != conicPointNone {
			t.Fatalf("y^2 = %v has no rational point, but findRationalConicPoint returned status %v (want conicPointNone)", q, status)
		}
		for name, f := range map[string]*AlgebraicFunction{
			"y/(x+2)^2": e.y.Mul(mustInv(t, e.lin(1, 2).Mul(e.lin(1, 2)))),
			"1/(y+x)":   mustInv(t, e.y.Add(e.x)),
		} {
			res, err := IntegrateWithField(f, basis, D, nil)
			if errors.Is(err, ErrGenusZeroConicUnsupported) {
				t.Fatalf("%v %s: point-free conic declined instead of integrating over the twist: %v", q, name, err)
			}
			if err != nil || res == nil {
				t.Fatalf("%v %s: unexpected error %v", q, name, err)
			}
			if !res.IsElementary {
				t.Fatalf("%v %s: genus-0 integrand reported non-elementary: %s", q, name, res.Certificate.Reason)
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
				t.Fatalf("%v %s: elementary result does not verify", q, name)
			}
		}
	}
}

// The exact verifier gating every pullback must reject corrupted results.
func TestGenusZeroConicVerificationRejectsCorruptedResults(t *testing.T) {
	e, basis, D := conicFixture(t, 2, 0, -1)
	d := e.lin(1, 2)
	f := e.y.Mul(mustInv(t, d.Mul(d)))
	res, ok := tryRationalConicPullback(f, basis, D, nil)
	if !ok || len(res.LogTerms) == 0 {
		t.Fatalf("pullback failed")
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
		t.Fatalf("correct result rejected")
	}
	dropped := *res
	dropped.LogTerms = res.LogTerms[1:]
	scaled := *res
	scaled.RationalPart = res.RationalPart.Scale(polynomial.NewRationalConst(big.NewRat(11, 10)))
	noArctan := *res
	noArctan.ArctanTerms = nil
	for name, bad := range map[string]*IntegrationResult{"dropped log term": &dropped, "scaled rational part": &scaled, "dropped arctan": &noArctan} {
		if name == "dropped arctan" && len(res.ArctanTerms) == 0 {
			continue
		}
		if verifyIntegrationResultExactly(f, bad, basis, D, nil) {
			t.Fatalf("%s accepted", name)
		}
	}
	if verifyIntegrationResultExactly(f.Scale(polynomial.NewRationalConst(big.NewRat(2, 1))), res, basis, D, nil) {
		t.Fatalf("result accepted against 2f")
	}
}

func TestFindRationalConicPointAndParameterization(t *testing.T) {
	for _, q := range [][3]int64{{3, -1, -10}, {2, 0, -1}, {3, -1, -1}, {7, 0, -3}, {5, 0, -1}, {1, 0, 1}, {2, 3, 0}} {
		c, b, a := big.NewRat(q[0], 1), big.NewRat(q[1], 1), big.NewRat(q[2], 1)
		x0, y0, status := findRationalConicPoint(a, b, c)
		if status != conicPointFound {
			t.Fatalf("no point found on y^2 = %v + %v x + %v x^2 (status %v)", c, b, a, status)
		}
		qx := new(big.Rat).Add(new(big.Rat).Add(new(big.Rat).Mul(a, new(big.Rat).Mul(x0, x0)), new(big.Rat).Mul(b, x0)), c)
		if qx.Cmp(new(big.Rat).Mul(y0, y0)) != 0 {
			t.Fatalf("(%v, %v) is not on the conic", x0, y0)
		}
		e, _, _ := conicFixture(t, q[0], q[1], q[2])
		if p := parameterizeConicThroughPoint(e.ext, a, b, x0, y0); !conicParameterizationIsBirational(p, a, b, c) {
			t.Fatalf("parameterization through (%v, %v) is not birational", x0, y0)
		}
	}
}

// Ferratica-34ns side fix: integrateViaRationalParameterization mapped a log argument
// with two or more powers of t wrongly, because PolyOverField keeps terms in DESCENDING order
// and the running power only advanced upward. On y^2 = x (t = y, x = t^2), the integrand
// (2y+1)/(2y(x+y+1)) pulls back to (2t+1)/(t^2+t+1), whose integral log(t^2+t+1) must map to
// log(x+y+1) -- the old code produced log(2x+1).
func TestRationalParameterizationMapsMultiTermLogArguments(t *testing.T) {
	e, basis, D := conicFixture(t, 0, 1, 0)
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	f := e.y.Scale(two).Add(e.cst(1)).Mul(mustInv(t, e.y.Scale(two).Mul(e.x.Add(e.y).Add(e.cst(1)))))
	params, ok := tryRationalParameterization(e.ext, D)
	if !ok {
		t.Fatalf("no parameterization for y^2 = x")
	}
	res, err := integrateViaRationalParameterization(f, params, D)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("pullback failed: %v", err)
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
		t.Fatalf("mapped result does not differentiate back to the integrand")
	}
}

// assertConicPrimitiveNumerically evaluates the result independently of the core's field
// arithmetic -- rational part, RootSum logs over the numeric roots of each CoeffPoly, arctan
// terms -- and compares a central difference with the integrand at complex points.
func assertConicPrimitiveNumerically(t *testing.T, res *IntegrationResult, tc conicCase) {
	t.Helper()
	yAt := func(x complex128) complex128 {
		return cmplx.Sqrt(complex(float64(tc.c0), 0) + complex(float64(tc.c1), 0)*x + complex(float64(tc.c2), 0)*x*x)
	}
	F := func(x complex128) complex128 {
		env := map[string]complex128{"x": x, "y": yAt(x)}
		s := conicEvalPOF(res.RationalPart.Rep, env)
		for _, lt := range res.LogTerms {
			if lt.CoeffPoly == nil {
				s += conicEvalRF(lt.Coeff, env) * cmplx.Log(conicEvalPOF(lt.Argument.Rep, env))
				continue
			}
			for _, z := range conicQuadraticRoots(t, lt.CoeffPoly) {
				ez := map[string]complex128{"x": x, "y": env["y"], "z": z}
				c := z
				if lt.RootCoeffPoly != nil {
					c = conicEvalPOF(lt.RootCoeffPoly, ez)
				}
				s += c * cmplx.Log(conicEvalPOF(lt.Argument.Rep, ez))
			}
		}
		for _, at := range res.ArctanTerms {
			s += conicEvalRF(at.Coeff, env) * cmplx.Atan(conicEvalRF(at.Arg, env))
		}
		return s
	}
	for _, x := range []complex128{complex(0.3, 0.2), complex(-0.2, 0.15), complex(0.1, -0.25), complex(-0.35, -0.1), complex(1.7, 0.3)} {
		h := complex(1e-6, 0)
		got := (F(x+h) - F(x-h)) / (2 * h)
		want := tc.f(x, yAt(x))
		if rel := cmplx.Abs(got-want) / cmplx.Abs(want); rel > 1e-6 {
			t.Fatalf("x=%v: d/dx(result) = %v, integrand = %v (rel %.2e)", x, got, want, rel)
		}
	}
}

func conicEvalMV(p *polynomial.PolyMV, env map[string]complex128) complex128 {
	if p == nil {
		return 0
	}
	var s complex128
	if p.Const != nil {
		f, _ := p.Const.Float64()
		s = complex(f, 0)
	}
	for term := p.Head; term != nil; term = term.Next {
		s += conicEvalMV(term.Coeff, env) * cmplx.Pow(env[p.Var], complex(float64(term.Exp), 0))
	}
	return s
}

func conicEvalRF(r *polynomial.RationalFunc, env map[string]complex128) complex128 {
	if r == nil {
		return 0
	}
	return conicEvalMV(r.Num, env) / conicEvalMV(r.Den, env)
}

func conicEvalPOF(p *polynomial.PolyOverField, env map[string]complex128) complex128 {
	if p == nil {
		return 0
	}
	s := conicEvalRF(p.Const, env)
	for term := p.Head; term != nil; term = term.Next {
		s += conicEvalRF(term.Coeff, env) * cmplx.Pow(env[p.Var], complex(float64(term.Exp), 0))
	}
	return s
}

// conicQuadraticRoots returns the roots of a degree-1 or degree-2 RootSum polynomial; the
// pullbacks here only produce those.
func conicQuadraticRoots(t *testing.T, p *polynomial.PolyOverField) []complex128 {
	t.Helper()
	var a, b complex128
	c := conicEvalRF(p.Const, nil)
	for term := p.Head; term != nil; term = term.Next {
		switch term.Exp {
		case 2:
			a = conicEvalRF(term.Coeff, nil)
		case 1:
			b = conicEvalRF(term.Coeff, nil)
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
