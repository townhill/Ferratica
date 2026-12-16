package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression tests for Ferratica-rjcsr.3: the Risch differential equation driver follows
// Bronstein, Symbolic Integration I, Chapter 6 (weak normalizer p.183, normal denominator p.185,
// special denominators pp.190/192, degree bounds pp.198-201, SPDE p.203, cancellation pp.211-213).
// Every positive is checked against the ORIGINAL equation; every negative asserted here is a
// decided one (HasSolution = false with no error).

type rjcsr3Equation struct {
	name, tower, f, g, witness string
}

// rjcsr3Field builds Q(x) ("base") or Q(x)(t) with t = exp(x), log(x) or tan(x).
func rjcsr3Field(t *testing.T, tower string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	x := rjcsr3RF(t, fb, "x")
	var err error
	switch tower {
	case "exp":
		err = fb.Field.AddExpExtension(x, "t")
	case "log":
		err = fb.Field.AddLogExtension(x, "t")
	case "tan":
		_, _, err = fb.Field.AddTanExtension(x, "t")
	case "base":
	default:
		t.Fatalf("unknown tower %q", tower)
	}
	if err != nil {
		t.Fatalf("tower %s: %v", tower, err)
	}
	return fb
}

func rjcsr3RF(t *testing.T, fb *FieldBuilder, src string) *RationalFunc {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	r, err := fb.Build(e)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return r
}

func rjcsr3Residual(field *DifferentialField, f, g, y *RationalFunc) *RationalFunc {
	return field.DerivOp.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
}

// rjcsr3Solve runs RischDEGeneral and asserts a verified solution.
func rjcsr3Solve(t *testing.T, eq rjcsr3Equation) {
	t.Helper()
	fb := rjcsr3Field(t, eq.tower)
	field := fb.Field
	f, g := rjcsr3RF(t, fb, eq.f), rjcsr3RF(t, fb, eq.g)
	if eq.witness != "" {
		if r := rjcsr3Residual(field, f, g, rjcsr3RF(t, fb, eq.witness)); !r.IsZero() {
			t.Fatalf("%s: bad test data, witness residual %v", eq.name, r)
		}
	}
	res, err := RischDEGeneral(f, g, field.DerivOp, field, field.GetTopVariable())
	if err != nil {
		t.Fatalf("%s: Dy + (%s)y = %s: %v", eq.name, eq.f, eq.g, err)
	}
	if !res.HasSolution || res.Y == nil {
		t.Fatalf("%s: Dy + (%s)y = %s reported no solution; a solution is %s", eq.name, eq.f, eq.g, eq.witness)
	}
	if r := rjcsr3Residual(field, f, g, res.Y); !r.IsZero() {
		t.Fatalf("%s: returned y = %v, residual %v", eq.name, res.Y, r)
	}
}

// rjcsr3NoSolution runs RischDEGeneral and asserts a DECIDED negative.
func rjcsr3NoSolution(t *testing.T, eq rjcsr3Equation) {
	t.Helper()
	fb := rjcsr3Field(t, eq.tower)
	field := fb.Field
	f, g := rjcsr3RF(t, fb, eq.f), rjcsr3RF(t, fb, eq.g)
	res, err := RischDEGeneral(f, g, field.DerivOp, field, field.GetTopVariable())
	if err != nil {
		t.Fatalf("%s: Dy + (%s)y = %s: expected a decided negative, got error %v", eq.name, eq.f, eq.g, err)
	}
	if res.HasSolution {
		t.Fatalf("%s: Dy + (%s)y = %s: expected no solution, got y = %v", eq.name, eq.f, eq.g, res.Y)
	}
}

// The audit equations of the 2026-10-10 review (findings D1, D2, D3, D7, D8, T6). All of them
// returned HasSolution = false before this change.
func TestRjcsr3ReviewFindingsAreSolved(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		// D1: polynomial f, g but a special pole at t (p.190).
		{"D1a", "exp", "1+x*t", "x", "1/t"},
		{"D1b", "exp", "2+t", "1", "1/t-1/t^2"},
		// D2: cancellation index 5 above the old base-bound-plus-two margin (RdeBoundDegreeExp p.200).
		{"D2a", "exp", "(-5*t-9/2)/(t+1)", "-5*t^2/(32*(t+1))", "t^5+t^4/2-t^3/8+t^2/16"},
		// D2b: a normal pole at t+1 and a special pole at t.
		{"D2b", "exp", "1+x*t", "(x*t+x-1)/(t+1)^2", "1/(t*(t+1))"},
		// D3: residue 2 of f at x needs the weak normalizer (p.183).
		{"D3base", "base", "2/x+x", "1/x", "1/x^2"},
		{"D3exp", "exp", "2/x+x", "1/x", "1/x^2"},
		{"D3log", "log", "2/x+x", "1/x", "1/x^2"},
		// D7: the special pole at t^2+1 is detected over k(sqrt(-1)) with z = x + sqrt(-1).
		{"D7", "tan", "(2+1/(x^2+1))*t-x/(x^2+1)", "(x^2+2)/(x^2+1)", "(x+t)/(t^2+1)"},
		// D8: primitive top, solutions of positive t-degree.
		{"D8a", "log", "-1/x", "1", "x*t"},
		{"D8b", "log", "0", "t/x", "t^2/2"},
		// T6: special pole at t^2+1 with polynomial f, g.
		{"T6", "tan", "2*t", "1", "t/(t^2+1)"},
	} {
		t.Run(eq.name, func(t *testing.T) { rjcsr3Solve(t, eq) })
	}
}

// Variations: special poles of order 2 and 3 at t (hyperexponential) and at t^2+1
// (hypertangent) with polynomial f and g. With y = 1/p^k, D(p)/p = k*... : for t = exp(x),
// f = k + s*t^k gives Dy + fy = s; for t = tan(x), f = 2k*t + s*(t^2+1)^k gives Dy + fy = s.
func TestRjcsr3SpecialPolesOfHigherOrder(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		{"exp-order2", "exp", "2+x*t^2", "x", "1/t^2"},
		{"exp-order3", "exp", "3+t^3", "1", "1/t^3"},
		{"exp-order2-mixed", "exp", "2+x*t", "(1+x)/t+x", "1/t^2+1/t"},
		{"tan-order2", "tan", "4*t+x*(t^2+1)^2", "x", "1/(t^2+1)^2"},
		{"tan-order3", "tan", "6*t+(t^2+1)^3", "1", "1/(t^2+1)^3"},
	} {
		t.Run(eq.name, func(t *testing.T) { rjcsr3Solve(t, eq) })
	}
}

// Variations of the weak normalizer: positive integer residues 1, 2, 3 (alone and together) are
// normalized; negative and non-integer residues are not, and their equations are still solved.
func TestRjcsr3WeakNormalizerResidues(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		{"residue1", "base", "1/x+1", "1/x", "1/x"},
		{"residue2", "base", "2/x+1", "1/x^2", "1/x^2"},
		{"residue3", "base", "3/x+1", "1/x^3", "1/x^3"},
		{"residues1and2", "base", "1/x+2/(x-1)+1", "1/(x*(x-1)^2)", "1/(x*(x-1)^2)"},
		{"exp-normal-residue3", "exp", "3*t/(t-1)+1", "1/(t-1)^3", "1/(t-1)^3"},
		{"residue-minus2", "base", "-2/x", "1", "-x"},
		{"residue-half", "base", "1/(2*x)", "1", "2*x/3"},
	} {
		t.Run(eq.name, func(t *testing.T) { rjcsr3Solve(t, eq) })
	}

	// The normalizer itself: q = x^n for residue n > 0, q = 1 otherwise.
	fb := rjcsr3Field(t, "base")
	D := fb.Field.DerivOp
	for _, tc := range []struct {
		f    string
		want int
	}{
		{"1/x+1", 1}, {"2/x+x", 2}, {"3/x", 3}, {"-2/x", 0}, {"1/(2*x)", 0}, {"x/(x^2+1)", 0},
	} {
		q, err := WeakNormalizer(rjcsr3RF(t, fb, tc.f), D, "x")
		if err != nil {
			t.Fatalf("WeakNormalizer(%s): %v", tc.f, err)
		}
		if q.Degree() != tc.want {
			t.Fatalf("WeakNormalizer(%s) = %v, want degree %d", tc.f, q, tc.want)
		}
	}
	// Residues 1 and 2 at x and x-1 together: q = x*(x-1)^2.
	q, err := WeakNormalizer(rjcsr3RF(t, fb, "1/x+2/(x-1)+1"), D, "x")
	if err != nil || q.Degree() != 3 {
		t.Fatalf("WeakNormalizer(1/x+2/(x-1)+1) = %v, %v; want x*(x-1)^2", q, err)
	}
	// Residues over a parametric constant field: a/x has residue a, never a positive integer.
	pb := NewFieldBuilderWithParams("x", []string{"a"})
	q, err = WeakNormalizer(rjcsr3RF(t, pb, "a/x+1"), pb.Field.DerivOp, "x")
	if err != nil || q.Degree() != 0 {
		t.Fatalf("WeakNormalizer(a/x+1) = %v, %v; want 1", q, err)
	}
}

// Variations of the degree bound: cancellation indices m above the old base-bound-plus-two margin
// (RdeBoundDegreeExp p.200, RdeBoundDegreePrim p.198).
func TestRjcsr3CancellationIndexDegreeBounds(t *testing.T) {
	var eqs []rjcsr3Equation
	for _, m := range []int{6, 8} {
		// Hyperexponential: f = (-m t - 9/2)/(t+1), g = (m - 9/2) t^m/(t+1), unique solution t^m
		// (the homogeneous solution t^(9/2)(t+1)^(m-9/2) is not rational).
		eqs = append(eqs, rjcsr3Equation{
			fmt.Sprintf("exp-m%d", m), "exp",
			fmt.Sprintf("(-%d*t-9/2)/(t+1)", m),
			fmt.Sprintf("(%d-9/2)*t^%d/(t+1)", m, m),
			fmt.Sprintf("t^%d", m),
		})
		// Primitive: f = -(m/x + 1)/t, g = -(1 + x) t^(m-2), unique solution t^m + x t^(m-1): the
		// right-hand side has degree m-1 after clearing t, so the bound m comes from
		// -lc(b)/lc(a) = m/x + 1 = m*Dt + D(x).
		eqs = append(eqs, rjcsr3Equation{
			fmt.Sprintf("log-m%d", m), "log",
			fmt.Sprintf("-(%d/x+1)/t", m),
			fmt.Sprintf("-(1+x)*t^%d", m-2),
			fmt.Sprintf("t^%d+x*t^%d", m, m-1),
		})
	}
	for _, eq := range eqs {
		t.Run(eq.name, func(t *testing.T) { rjcsr3Solve(t, eq) })
	}
}

// Variations of the primitive b = 0 case (an integration problem in k[t], p.211) and of
// b = Dz/z (PolyRischDECancelPrim, p.212).
func TestRjcsr3PrimitiveIntegrationCase(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		{"deg1", "log", "0", "1/x", "t"},
		{"deg2", "log", "0", "t/x", "t^2/2"},
		{"deg2-mixed", "log", "0", "(1+t)/x+2*x", "t+t^2/2+x^2"},
		{"deg2-coeff", "log", "0", "t+1", "x*t"},
		{"b-logderivative-deg1", "log", "-1/x", "1", "x*t"},
		{"b-logderivative-deg2", "log", "-1/x", "2*t+1", "x*t^2+x*t"},
	} {
		t.Run(eq.name, func(t *testing.T) { rjcsr3Solve(t, eq) })
	}
	// Dy = 1/(x*t) needs log(log(x)): no solution in k(t).
	rjcsr3NoSolution(t, rjcsr3Equation{"loglog", "log", "0", "1/(x*t)", ""})
}

// Sound negatives, each decided by a theorem step.
func TestRjcsr3DecidedNegatives(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		// e^x/x: Corollary 6.1.1 (ii), e_n = x does not divide d_n h^2 = 1.
		{"exp-over-x", "base", "1", "1/x", ""},
		// log(x) is not in Q(x).
		{"one-over-x", "base", "0", "1/x", ""},
		// Example 6.3.2, int exp(-x^2): the degree bound is 0 and -2xy != 1.
		{"example-6.3.2", "base", "-2*x", "1", ""},
		// Examples 6.1.2 / 6.4.1, int exp(tan x)/tan(x)^2.
		{"example-6.4.1", "tan", "t^2+1", "1/t^2", ""},
		// Special denominator test decided negative: -1/2 is not m*1 + Dz/z, so the solution would
		// be in k[t], and the degree bound 0 leaves t*y = 1 - Dy - y/2 impossible.
		{"exp-half", "exp", "1/2+t", "1", ""},
		// Hypertangent: -3*sqrt(-1) = 2m*sqrt(-1) + Dz/z has no integer m, the bound is 0.
		{"tan-3t", "tan", "3*t", "1", ""},
		// f, g in k: a hyperexponential top reduces to k (Theorem 6.1.2 gives y in k[t, 1/t] and
		// the t^0 coefficient solves the same equation); primitive and hypertangent tops go
		// through the full driver.
		{"exp-top-unused", "exp", "1", "1/x", ""},
		{"log-top-unused", "log", "1", "1/x", ""},
		{"tan-top-unused", "tan", "1", "1/x", ""},
	} {
		t.Run(eq.name, func(t *testing.T) { rjcsr3NoSolution(t, eq) })
	}
}

// RdeSpecialDenomTan alone (p.192): the denominator of Dy + fy = g's solution for D7 is t^2+1.
func TestRjcsr3RdeSpecialDenomTanOverGaussianField(t *testing.T) {
	fb := rjcsr3Field(t, "tan")
	f := rjcsr3RF(t, fb, "(2+1/(x^2+1))*t-x/(x^2+1)")
	g := rjcsr3RF(t, fb, "(x^2+2)/(x^2+1)")
	res, err := RdeSpecialDenomTan(NewPolyOverFieldConst(rationalOne), f, g, fb.Field.DerivOp, "t")
	if err != nil {
		t.Fatalf("RdeSpecialDenomTan: %v", err)
	}
	tp := NewPolyOverFieldVar("t")
	want := tp.Mul(tp).Add(NewPolyOverFieldConst(rationalOne))
	if !normalizePolyOverFieldInput(res.H.Sub(want)).IsZero() {
		t.Fatalf("H = %v, want t^2+1", res.H)
	}
}

// The Gaussian logarithmic-derivative test (Lemma 6.2.4 over k(sqrt(-1))).
func TestRjcsr3GaussianLogDerivative(t *testing.T) {
	fb := rjcsr3Field(t, "base")
	D := fb.Field.DerivOp
	for _, tc := range []struct {
		beta, gamma string
		want        rdeDecision
	}{
		{"x/(x^2+1)", "-1/(x^2+1)", rdeSolved},            // 1/(x + i)
		{"2*x/(x^2+1)", "0", rdeSolved},                   // D(x^2+1)/(x^2+1)
		{"x/(x^2+1)", "-2/(x^2+1)", rdeDecidedNoSolution}, // residues -1/2 ± ...
		{"1/x", "1/x", rdeDecidedNoSolution},              // residue 1 + i at 0
		{"0", "1", rdeDecidedNoSolution},                  // polynomial part
		{"(2*x-1)/(x^2-x)", "0", rdeSolved},               // D(x^2-x)/(x^2-x)
	} {
		got, err := rdeBaseGaussianLogDerivative(rjcsr3RF(t, fb, tc.beta), rjcsr3RF(t, fb, tc.gamma), "x", D)
		if err != nil || got != tc.want {
			t.Fatalf("beta=%s gamma=%s: got %v (%v), want %v", tc.beta, tc.gamma, got, err, tc.want)
		}
	}
}

// The parametric logarithmic derivative over C(x) (eq. (6.8)), including a parametric eta.
func TestRjcsr3ParametricLogDerivativeBase(t *testing.T) {
	pb := NewFieldBuilderWithParams("x", []string{"p"})
	k, _, err := newRDECoeffField(pb.Field.DerivOp, pb.Field, "t", 0)
	if err != nil {
		t.Fatal(err)
	}
	// k here is the field below "t", i.e. Q(p)(x).
	if !k.base {
		t.Fatalf("expected the base coefficient field, got %+v", k)
	}
	for _, tc := range []struct {
		alpha, eta string
		m          int
		want       rdeDecision
	}{
		{"-1", "1", -1, rdeSolved},
		{"3+1/x", "1", 3, rdeSolved},
		{"9/2", "1", 0, rdeDecidedNoSolution},
		{"1/x^2+2/x", "1/x^2", 1, rdeSolved},
		{"3*p/x", "p/x", 3, rdeSolved},
		{"(3*p+2)/x", "p/x", 3, rdeSolved},
		{"(3*p+1/2)/x", "p/x", 0, rdeDecidedNoSolution},
		{"p", "p/x", 0, rdeDecidedNoSolution},
	} {
		m, got := k.parametricLogDerivative(rjcsr3RF(t, pb, tc.alpha), rjcsr3RF(t, pb, tc.eta))
		if got != tc.want || (got == rdeSolved && m != tc.m) {
			t.Fatalf("alpha=%s eta=%s: got (%d, %v), want (%d, %v)", tc.alpha, tc.eta, m, got, tc.m, tc.want)
		}
	}
}

// An equation whose cancellation test involves an algebraic constant is not decided: the result
// is an error wrapping ErrRischDEUndecided, never HasSolution = false.
func TestRjcsr3UndecidedIsAnError(t *testing.T) {
	field := NewDifferentialField("x")
	c := NewPolyVar("c")
	if err := field.AddAlgebraicConstant(c.Mul(c).Sub(NewPolyConst(big.NewRat(2, 1))), "c", 0); err != nil {
		t.Fatal(err)
	}
	cx := NewRationalFunc(c.Mul(NewPolyVar("x")), polyOne)
	if err := field.AddExpExtension(cx, "t"); err != nil {
		t.Fatal(err)
	}
	// Dy + (1/2 + c*t) y = 1 over Dt = c*t: is -1/2 = m*c + Dz/z? Over Q(c)(x) with c = sqrt(2)
	// that needs arithmetic modulo c^2 - 2, which the decision procedures do not do.
	f := NewRationalConst(big.NewRat(1, 2)).Add(NewRationalFunc(c.Mul(NewPolyVar("t")), polyOne))
	g := rationalOne
	res, err := RischDEGeneral(f, g, field.DerivOp, field, "t")
	if err == nil {
		if res.HasSolution {
			if r := rjcsr3Residual(field, f, g, res.Y); !r.IsZero() {
				t.Fatalf("wrong solution %v", res.Y)
			}
			return
		}
		t.Fatalf("undecided equation reported as no solution")
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("error %v does not wrap ErrRischDEUndecided", err)
	}
	t.Logf("undecided as expected: %v", err)
}

// RischDE with polynomial f and g no longer assumes a polynomial solution (finding D1 at the
// public RischDE entry point): YRational carries 1/t.
func TestRjcsr3RischDEPolynomialCoefficientsRationalSolution(t *testing.T) {
	fb := rjcsr3Field(t, "exp")
	D := fb.Field.DerivOp
	f := rjcsr3RF(t, fb, "1+x*t")
	g := rjcsr3RF(t, fb, "x")
	one := NewPolyOverFieldConst(rationalOne)
	res, err := RischDE(convertPolyMVToPolyOverField(f.Num, "t"), one, convertPolyMVToPolyOverField(g.Num, "t"), one, D, "t")
	if err != nil || !res.HasSolution || res.YRational == nil {
		t.Fatalf("RischDE: %+v, %v", res, err)
	}
	if r := D.DerivRationalFunc(res.YRational).Add(f.Mul(res.YRational)).Sub(g).Simplify(); !r.IsZero() {
		t.Fatalf("y = %v, residual %v", res.YRational, r)
	}
	if res.Y != nil {
		t.Fatalf("y = %v is not a polynomial in t, but Y = %v", res.YRational, res.Y)
	}
}

// Descent of the coefficient-field questions to the smallest subfield (rjcsr.3): over
// Q(x)(t1 = log x)(t2 = log(x+1)), Dy = t2/x + t1/(x+1) needs the limited integral
// 1/x = D(t1) in Q(x)(t1), i.e. the two-primitive problem 1/x = c1/(x+1) + c2/x + Db in Q(x);
// y = t1*t2. Dy - y/x = 1 descends the logarithmic-derivative test -1/x = Dz/z to Q(x).
func TestRjcsr3NestedLogTowerDescent(t *testing.T) {
	fb := NewFieldBuilder("x")
	x := rjcsr3RF(t, fb, "x")
	if err := fb.Field.AddLogExtension(x, "t1"); err != nil {
		t.Fatal(err)
	}
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x+1"), "t2"); err != nil {
		t.Fatal(err)
	}
	field := fb.Field
	for _, tc := range []struct{ f, g string }{
		{"0", "t2/x+t1/(x+1)"},    // y = t1*t2
		{"-1/x", "1"},             // y = x*t1
		{"-1/x", "t2+x*t1/(x+1)"}, // y = x*t1*t2
	} {
		f, g := rjcsr3RF(t, fb, tc.f), rjcsr3RF(t, fb, tc.g)
		start := time.Now()
		res, err := RischDEGeneral(f, g, field.DerivOp, field, "t2")
		t.Logf("Dy + (%s)y = %s: %v", tc.f, tc.g, time.Since(start))
		if err != nil || !res.HasSolution {
			t.Fatalf("Dy + (%s)y = %s: %+v, %v", tc.f, tc.g, res, err)
		}
		if r := rjcsr3Residual(field, f, g, res.Y); !r.IsZero() {
			t.Fatalf("Dy + (%s)y = %s: y = %v, residual %v", tc.f, tc.g, res.Y, r)
		}
	}
}

// Coefficients in Q(i)(x), i an algebraic constant (sin/cos are built through exp(i*x)): the
// zero and integer tests go through the field's reduction, so these are still decided.
func TestRjcsr3ImaginaryUnitConstantField(t *testing.T) {
	field := NewDifferentialField("x")
	i := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(i.Mul(i).Add(polyOne), "i", 0); err != nil {
		t.Fatal(err)
	}
	iRF := NewRationalFunc(i, polyOne)
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	// Dy + i*y = x has y = 1 - i*x.
	res, err := RischDEGeneral(iRF, x, field.DerivOp, field, "x")
	if err != nil || !res.HasSolution {
		t.Fatalf("Dy + i*y = x: %+v, %v", res, err)
	}
	residual := field.DerivOp.DerivRationalFunc(res.Y).Add(iRF.Mul(res.Y)).Sub(x).Simplify()
	if !IsZeroInField(residual, field) {
		t.Fatalf("y = %v, residual %v", res.Y, residual)
	}
	// Dy + i*y = 1/x: e_n = x does not divide d_n h^2 = 1 (Corollary 6.1.1).
	res, err = RischDEGeneral(iRF, x.Inv(), field.DerivOp, field, "x")
	if err != nil || res.HasSolution {
		t.Fatalf("Dy + i*y = 1/x: expected a decided negative, got %+v, %v", res, err)
	}
	// The weak normalizer with i symbolic: f = 2/x + i has residue 2 at x (q = x^2), so
	// Dy + f*y = i/x^2 has y = 1/x^2; f = i/x + 1 has the non-integer residue i (q = 1).
	f := NewRationalFuncFromInt(2).Div(x).Add(iRF)
	g := iRF.Div(x.Mul(x))
	res, err = RischDEGeneral(f, g, field.DerivOp, field, "x")
	if err != nil || !res.HasSolution {
		t.Fatalf("Dy + (2/x + i)y = i/x^2: %+v, %v", res, err)
	}
	if r := field.DerivOp.DerivRationalFunc(res.Y).Add(f.Mul(res.Y)).Sub(g).Simplify(); !IsZeroInField(r, field) {
		t.Fatalf("y = %v, residual %v", res.Y, r)
	}
	q, err := WeakNormalizerWithField(f, field.DerivOp, "x", field)
	if err != nil || q.Degree() != 2 {
		t.Fatalf("WeakNormalizer(2/x + i) = %v, %v; want x^2", q, err)
	}
	q, err = WeakNormalizerWithField(iRF.Div(x).Add(rationalOne), field.DerivOp, "x", field)
	if err != nil || q.Degree() != 0 {
		t.Fatalf("WeakNormalizer(i/x + 1) = %v, %v; want 1", q, err)
	}
}
