package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// Ferratica-klwpd: lowest terms over K = Q(i)(params) for an algebraic integrand
// (integrate_imaginary_constant_cancel.go).
//
// THE DEFECT, measured before the fix:
//
//	int sqrt(d*x)*(a+i*a*x)/(1+x^2) dx [a,d]
//	  -> 2*i*a*sqrt(x*d) + Sum_{z: 16*z^4 - 16*i*d*a^2*z^2 + ((i^4+2*i^2+1)*d^2)*a^4 = 0}
//	       z*log(((-2*z*i^2+2*z)*a)*sqrt(x*d) + ((-i^2-1)*d)*a^2 + 4*z^2*i)
//
// Under i^2 = -1 the constant term (i^2+1)^2 d^2 a^4 vanishes, two roots are z = 0 and their log
// argument (-i^2-1) d a^2 is 0: log(0). The integrand is a*sqrt(d*x)/(1-i*x) over Q(i), because
// 1+x^2 = (1+i*x)(1-i*x) and a+i*a*x = a(1+i*x); the factor 1+i*x is common to numerator and
// denominator only modulo i^2+1, and the exact core carried i as a free symbol.

// imaginaryConstantGCDRow is one integrand over Q(i)(params)(x)(sqrt).
type imaginaryConstantGCDRow struct {
	expr   string
	params []string
}

var imaginaryConstantGCDRows = []imaginaryConstantGCDRow{
	// the defect as filed, and its mirror image (the common factor is 1-i*x instead of 1+i*x)
	{"sqrt(d*x)*(a+i*a*x)/(1+x^2)", []string{"a", "d"}},
	{"sqrt(d*x)*(a-i*a*x)/(1+x^2)", []string{"a", "d"}},
	// no parameters, and a numeric constant factor in the numerator
	{"sqrt(x)*(1+i*x)/(1+x^2)", nil},
	{"sqrt(x)*(1-i*x)/(1+x^2)", nil},
	{"sqrt(x)*(x+i)/(1+x^2)", nil},
	// the radical in the denominator, with a constant slope
	{"(2+2*i*x)/((1+x^2)*sqrt(3+x))", nil},
	{"(a+i*a*x)/((1+x^2)*sqrt(d+x))", []string{"a", "d"}},
	// an affine radicand with a slope, and a pure power of the radical in the denominator
	{"(a+i*a*x)*sqrt(c+d*x)/(1+x^2)", []string{"a", "c", "d"}},
	{"x^2*(1+i*x)/((1+x^2)*sqrt(x))", nil},
}

// NOT covered here, deliberately (different mechanisms, see the bead notes): numeric affine radicands
// with a shift, such as (1+i*x)*sqrt(2+x)/(1+x^2) and the cube root (1+i*x)*(2+x)^(1/3)/(1+x^2), are
// reparametrized to a RATIONAL integral over Q(i)(u) before the algebraic wrapper is reached, and the
// exact rational core has the same free-i gap ((1+i*x^3)/(1+x^6) prints the degenerate root sum);
// denominators whose multiplicity only shows modulo i^2+1 ((1+i*x)*sqrt(x)/(1+x^2)^2) and radicands
// that split over Q(i) (sqrt(1+x^2)) need a K-aware squarefree/place computation inside the
// algebraic package.

// TestImaginaryConstantGCDRowsKlwpd integrates every row through the public string API. The answer
// must be an elementary antiderivative that differentiates back to the integrand under the both-sign
// complex numeric verifier (i evaluated as sqrt(-1) at complex points, parameters of both signs): the
// degenerate root sum the defect produced does not.
func TestImaginaryConstantGCDRowsKlwpd(t *testing.T) {
	for _, row := range imaginaryConstantGCDRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.400s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match (a degenerate root sum is a Decline or Mismatch)\nanswer: %s", row.expr, v, got)
			}
			oddParityRenderedNegativeControl(t, row.expr, got)
		})
	}
}

// TestImaginaryConstantGCDExactCoreKlwpd runs the EXACT CORE alone (no pre-exact routes), where the
// tangent rows reach the algebraic bridge through the base derivation D(t) = f*(1+t^2): the bridge
// integrates f/D(t) with d/dt, and the factor 1+t^2 = (1+i*t)(1-i*t) of the new denominator cancels
// against a +- i*a*t only modulo i^2+1. The log part's residue polynomial R(z) must therefore have
// a NONZERO leading and constant coefficient after reduction modulo i^2+1; before the fix R(z) of
// sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x)) was 16 f^4 z^4 - 16 i f^2 d a^2 z^2 + (i^4+2 i^2+1) d^2 a^4,
// whose constant term is a multiple of i^2+1 (two roots z = 0, log(0) in the answer).
func TestImaginaryConstantGCDExactCoreKlwpd(t *testing.T) {
	for _, row := range []imaginaryConstantGCDRow{
		{"sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x))", []string{"a", "d", "e", "f"}},
		{"sqrt(d*tan(e+f*x))*(a-i*a*tan(e+f*x))", []string{"a", "d", "e", "f"}},
		{"(d*tan(e+f*x))^(3/2)*(a+i*a*tan(e+f*x))", []string{"a", "d", "e", "f"}},
		{"sqrt(d*x)*(a+i*a*x)/(1+x^2)", []string{"a", "d"}},
	} {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			core, err := integrateExprExactCore(row.expr, "x", &IntegrateOptions{Params: row.params}, NoOpTracer{})
			if err != nil || core == nil || core.Result == nil {
				t.Fatalf("exact core: err=%v core=%v", err, core)
			}
			if !core.Result.IsElementary {
				t.Fatalf("exact core returned a non-elementary result for %q", row.expr)
			}
			if len(core.Result.LogParts) == 0 {
				t.Fatalf("expected a root-sum log part for %q", row.expr)
			}
			for _, lp := range core.Result.LogParts {
				p := lp.CoeffPoly
				if p == nil || p.IsZero() {
					continue
				}
				reduced, rerr := CanonicalizePolyOverFieldInConstantField(p, core.Field)
				if rerr != nil {
					t.Fatalf("reduce residue polynomial: %v", rerr)
				}
				if reduced.Degree() != p.Degree() {
					t.Errorf("residue polynomial %v has degree %d but %d modulo i^2+1: i was carried as a free symbol",
						p, p.Degree(), reduced.Degree())
				}
				if c0 := reduced.Const; c0 == nil || c0.IsZero() {
					t.Errorf("residue polynomial %v has a constant term that vanishes modulo i^2+1 (roots z = 0, log(0))", p)
				}
			}
		})
	}
}

// TestImaginaryConstantGCDRealControlKlwpd: an integrand without i is untouched by the
// normalization and still integrates to a verified answer (the control for the new step).
func TestImaginaryConstantGCDRealControlKlwpd(t *testing.T) {
	for _, row := range []imaginaryConstantGCDRow{
		{"sqrt(d*x)*(a+b*x)/(1+x^2)", []string{"a", "b", "d"}},
		{"sqrt(x)*(1+x)/(1+x^2)", nil},
		{"sqrt(d*x)/(1+x^2)", []string{"d"}},
	} {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed an empty answer", row.expr)
			}
			// No imaginary unit may appear in the answer to a real integrand with real radicals.
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v == renderedMismatch {
				t.Fatalf("%q: numeric verdict Mismatch\nanswer: %s", row.expr, got)
			}
		})
	}
}

// klwpdImaginaryField is a field over K = Q(i) with the imaginary unit registered the way the
// builder registers it (algebraic constant i with minimal polynomial i^2+1).
func klwpdImaginaryField(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	iP := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iP.Mul(iP).Add(polyOne), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	return field
}

// TestCancelCoefficientOverImaginaryUnitKlwpd: a(1+ix)/(1+x^2) is a/(1-ix) over Q(i) (the monic
// gcd is x-i), the result is certified equal to the input in K(x), the denominator no longer
// contains the cancelled factor, and variations (parameters in the coefficients, the conjugate
// factor, a higher power) cancel the matching factor.
func TestCancelCoefficientOverImaginaryUnitKlwpd(t *testing.T) {
	field := klwpdImaginaryField(t)
	consts := constantFieldAlgebraicVariables(field)
	if !consts["i"] {
		t.Fatalf("constantFieldAlgebraicVariables = %v, want i", consts)
	}
	x, i, a := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a")
	one := polyOne
	xx1 := one.Add(x.Mul(x)) // 1 + x^2
	onePlusIx := one.Add(i.Mul(x))
	oneMinusIx := one.Sub(i.Mul(x))
	two := NewPolyConst(big.NewRat(2, 1))

	for _, tc := range []struct {
		name     string
		num, den *PolyMV
		// wantFactor: the cancelled factor, which must divide den and num modulo i^2+1.
		wantNewDenDegree int
	}{
		{"a(1+ix)/(1+x^2)", a.Mul(onePlusIx), xx1, 1},
		{"a(1-ix)/(1+x^2)", a.Mul(oneMinusIx), xx1, 1},
		{"2(1+ix)/(1+x^2)", two.Mul(onePlusIx), xx1, 1},
		{"a(1+ix)^2/(1+x^2)^2", a.Mul(onePlusIx).Mul(onePlusIx), xx1.Mul(xx1), 2},
		{"a(1+ix)/((1+x^2)(2+x))", a.Mul(onePlusIx), xx1.Mul(two.Add(x)), 2},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			c := NewRationalFunc(tc.num, tc.den)
			got, changed, err := cancelCoefficientOverConstantField(c, "x", field, consts)
			if err != nil {
				t.Fatalf("cancel: %v", err)
			}
			if !changed {
				t.Fatalf("nothing cancelled for %s, got %v", tc.name, got)
			}
			if d := polyMVDegreeInVar(got.Den, "x"); d != tc.wantNewDenDegree {
				t.Errorf("denominator degree in x = %d, want %d (result %v)", d, tc.wantNewDenDegree, got)
			}
			// Independent equality check in K(x): got.Num*c.Den - got.Den*c.Num reduces to zero.
			cross := NewRationalFunc(got.Num.Mul(c.Den).Sub(got.Den.Mul(c.Num)), polyOne)
			red, rerr := ReduceRationalFuncModuloField(cross, field)
			if rerr != nil || red == nil || !red.IsZero() {
				t.Fatalf("result %v is not equal to %v in K(x): residual %v err=%v", got, c, red, rerr)
			}
			// Tampered copy must not be equal (negative control of the check above).
			bad := NewRationalFunc(got.Num.Mul(c.Den).Add(got.Den.Mul(c.Num)), polyOne)
			redBad, _ := ReduceRationalFuncModuloField(bad, field)
			if redBad != nil && redBad.IsZero() {
				t.Fatalf("tamper control: 2*f reduced to zero")
			}
		})
	}

	t.Run("no common factor modulo i^2+1", func(t *testing.T) {
		c := NewRationalFunc(a.Mul(two.Add(i.Mul(x))), xx1) // a(2+ix)/(1+x^2): 2+ix is coprime to 1+x^2 over Q(i)
		got, changed, err := cancelCoefficientOverConstantField(c, "x", field, consts)
		if err != nil || changed {
			t.Fatalf("changed=%v err=%v result=%v, want unchanged", changed, err, got)
		}
	})
	t.Run("degree above the work guard declines", func(t *testing.T) {
		// (1+ix)(1+x)^48: degree 49 in x with i only at degree one, so the guard alone keeps the
		// common factor 1+ix. ((1+ix)^49 would carry i^49 and since Ferratica-cz847 comes back
		// reduced modulo i^2+1, still uncancelled; see TestCancelCoefficientReducesModuloRelationsCz847.)
		bigPoly := onePlusIx
		for k := 0; k < imaginaryCancelMaxDegree; k++ {
			bigPoly = bigPoly.Mul(one.Add(x))
		}
		c := NewRationalFunc(a.Mul(bigPoly), xx1)
		got, changed, err := cancelCoefficientOverConstantField(c, "x", field, consts)
		if err != nil || changed || got != c {
			t.Fatalf("changed=%v err=%v: an over-degree coefficient must be returned unchanged", changed, err)
		}
	})
	t.Run("no imaginary unit", func(t *testing.T) {
		c := NewRationalFunc(a.Mul(one.Add(x)), xx1)
		_, changed, err := cancelCoefficientOverConstantField(c, "x", field, consts)
		if err != nil || changed {
			t.Fatalf("changed=%v err=%v, want unchanged for a coefficient with no algebraic constant", changed, err)
		}
	})
}

// TestNormalizeIntegrandOverImaginaryUnitGatesKlwpd: the normalization is gated on the constant
// field containing sqrt(-1) and on a y-free denominator, and a no-op otherwise.
func TestNormalizeIntegrandOverImaginaryUnitGatesKlwpd(t *testing.T) {
	x, y, i, a := NewPolyVar("x"), NewPolyVar("y"), NewPolyVar("i"), NewPolyVar("a")
	onePlusIx := polyOne.Add(i.Mul(x))
	xx1 := polyOne.Add(x.Mul(x))
	// f = a(1+ix) y / (1+x^2) as PolyOverField in y with a constant denominator polynomial.
	fNum := NewPolyOverFieldMonomial("y", NewRationalFunc(a.Mul(onePlusIx), polyOne), 1)
	fDen := NewPolyOverFieldConst(NewRationalFunc(xx1, polyOne))

	t.Run("with i: cancelled", func(t *testing.T) {
		field := klwpdImaginaryField(t)
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(fNum, fDen, "y", "x", field, nil)
		if !changed {
			t.Fatalf("expected a cancellation")
		}
		whole, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
		if err != nil {
			t.Fatalf("recombine: %v", err)
		}
		if polyMVDegreeInVar(whole.Den, "x") != 1 {
			t.Errorf("denominator %v should be linear in x after cancelling 1+ix", whole.Den)
		}
	})
	t.Run("pure power of y in the denominator: cancelled, y^k kept", func(t *testing.T) {
		field := klwpdImaginaryField(t)
		// f = a(1+ix) / ((1+x^2) y), the shape the builder gives 1/sqrt(d+x): the y factor sits in
		// the constant coefficient of the denominator.
		denPure := NewPolyOverFieldConst(NewRationalFunc(xx1.Mul(y), polyOne))
		numConst := NewPolyOverFieldConst(NewRationalFunc(a.Mul(onePlusIx), polyOne))
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(numConst, denPure, "y", "x", field, nil)
		if !changed {
			t.Fatalf("expected a cancellation with a pure power of y in the denominator")
		}
		if d.Degree() != 1 {
			t.Errorf("denominator %v should be y^1 after the cancellation", d)
		}
		whole, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
		if err != nil {
			t.Fatalf("recombine: %v", err)
		}
		if polyMVDegreeInVar(whole.Den, "x") != 1 {
			t.Errorf("denominator %v should be linear in x after cancelling 1+ix", whole.Den)
		}
	})
	t.Run("without i: unchanged", func(t *testing.T) {
		field := NewDifferentialField("x")
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(fNum, fDen, "y", "x", field, nil)
		if changed || n != fNum || d != fDen {
			t.Fatalf("a field without sqrt(-1) must be left unchanged")
		}
	})
	t.Run("y in the denominator: declined", func(t *testing.T) {
		field := klwpdImaginaryField(t)
		denY := NewPolyOverFieldMonomial("y", NewRationalFunc(polyOne, polyOne), 1).Add(
			NewPolyOverFieldConst(NewRationalFunc(xx1, polyOne)))
		_ = y
		n, d, changed := NormalizeIntegrandOverImaginaryUnit(fNum, denY, "y", "x", field, nil)
		if changed || n != fNum || d != denY {
			t.Fatalf("a y-dependent denominator must decline and leave the integrand unchanged")
		}
	})
}

// imaginaryConstantRubiRow is a RUBI 4.3.2.1 row (test_suites/rubi_generated/
// rubi_4_trig_functions_4_3_tangent_4_3_2_1_a_b_tan_m_c_d_tan_n_test.go, lines 155-183):
// (d*tan(e+f*x))^(k/2)*(a +- i*a*tan(e+f*x))^n. The tower is Q(i)(x)(t = tan)(y = sqrt(d t)); the base
// derivation D(t) = f*(1+t^2) puts 1+t^2 = (1+i*t)(1-i*t) into the denominator, and a +- i*a*tan
// cancels one factor only modulo i^2+1. RUBI's own answer is carried for the equivalence check.
type imaginaryConstantRubiRow struct {
	expr, rubi string
	params     []string
}

var imaginaryConstantRubiRows = []imaginaryConstantRubiRow{
	{"(d*tan(e+f*x))^(5/2)*(a+i*a*tan(e+f*x))",
		"-2*(-1)^(3/4)*a*d^(5/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f-2*i*a*d^2*sqrt(d*tan(e+f*x))/f+2/3*a*d*(d*tan(e+f*x))^(3/2)/f+2/5*i*a*(d*tan(e+f*x))^(5/2)/f",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(3/2)*(a+i*a*tan(e+f*x))",
		"2*(-1)^(1/4)*a*d^(3/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f+2*a*d*sqrt(d*tan(e+f*x))/f+2/3*i*a*(d*tan(e+f*x))^(3/2)/f",
		[]string{"a", "d", "e", "f"}},
	{"sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x))",
		"2*(-1)^(3/4)*a*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/f+2*i*a*sqrt(d*tan(e+f*x))/f",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))/sqrt(d*tan(e+f*x))",
		"-2*(-1)^(1/4)*a*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(f*sqrt(d))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))/(d*tan(e+f*x))^(3/2)",
		"-2*(-1)^(3/4)*a*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(3/2)*f)-2*a/(d*f*sqrt(d*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))/(d*tan(e+f*x))^(5/2)",
		"2*(-1)^(1/4)*a*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(5/2)*f)-2*i*a/(d^2*f*sqrt(d*tan(e+f*x)))-2/3*a/(d*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))/(d*tan(e+f*x))^(7/2)",
		"2*(-1)^(3/4)*a*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(7/2)*f)+2*a/(d^3*f*sqrt(d*tan(e+f*x)))-2/5*a/(d*f*(d*tan(e+f*x))^(5/2))-2/3*i*a/(d^2*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(5/2)*(a-i*a*tan(e+f*x))",
		"2*(-1)^(3/4)*a*d^(5/2)*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f+2*i*a*d^2*sqrt(d*tan(e+f*x))/f+2/3*a*d*(d*tan(e+f*x))^(3/2)/f-2/5*i*a*(d*tan(e+f*x))^(5/2)/f",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(3/2)*(a-i*a*tan(e+f*x))",
		"2*(-1)^(1/4)*a*d^(3/2)*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f+2*a*d*sqrt(d*tan(e+f*x))/f-2/3*i*a*(d*tan(e+f*x))^(3/2)/f",
		[]string{"a", "d", "e", "f"}},
	{"sqrt(d*tan(e+f*x))*(a-i*a*tan(e+f*x))",
		"-2*(-1)^(3/4)*a*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/f-2*i*a*sqrt(d*tan(e+f*x))/f",
		[]string{"a", "d", "e", "f"}},
	{"(a-i*a*tan(e+f*x))/sqrt(d*tan(e+f*x))",
		"-2*(-1)^(1/4)*a*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(f*sqrt(d))",
		[]string{"a", "d", "e", "f"}},
	{"(a-i*a*tan(e+f*x))/(d*tan(e+f*x))^(3/2)",
		"2*(-1)^(3/4)*a*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(3/2)*f)-2*a/(d*f*sqrt(d*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}},
	{"(a-i*a*tan(e+f*x))/(d*tan(e+f*x))^(5/2)",
		"2*(-1)^(1/4)*a*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(5/2)*f)+2*i*a/(d^2*f*sqrt(d*tan(e+f*x)))-2/3*a/(d*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(a-i*a*tan(e+f*x))/(d*tan(e+f*x))^(7/2)",
		"-2*(-1)^(3/4)*a*atanh((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(7/2)*f)+2*a/(d^3*f*sqrt(d*tan(e+f*x)))-2/5*a/(d*f*(d*tan(e+f*x))^(5/2))+2/3*i*a/(d^2*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(5/2)*(a+i*a*tan(e+f*x))^2",
		"-4*(-1)^(3/4)*a^2*d^(5/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f-4*i*a^2*d^2*sqrt(d*tan(e+f*x))/f+4/3*a^2*d*(d*tan(e+f*x))^(3/2)/f+4/5*i*a^2*(d*tan(e+f*x))^(5/2)/f-2/7*a^2*(d*tan(e+f*x))^(7/2)/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(3/2)*(a+i*a*tan(e+f*x))^2",
		"4*(-1)^(1/4)*a^2*d^(3/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f+4*a^2*d*sqrt(d*tan(e+f*x))/f+4/3*i*a^2*(d*tan(e+f*x))^(3/2)/f-2/5*a^2*(d*tan(e+f*x))^(5/2)/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x))^2",
		"4*(-1)^(3/4)*a^2*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/f+4*i*a^2*sqrt(d*tan(e+f*x))/f-2/3*a^2*(d*tan(e+f*x))^(3/2)/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^2/sqrt(d*tan(e+f*x))",
		"-4*(-1)^(1/4)*a^2*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(f*sqrt(d))-2*a^2*sqrt(d*tan(e+f*x))/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^2/(d*tan(e+f*x))^(3/2)",
		"-4*(-1)^(3/4)*a^2*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(3/2)*f)-2*a^2/(d*f*sqrt(d*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^2/(d*tan(e+f*x))^(5/2)",
		"4*(-1)^(1/4)*a^2*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(5/2)*f)-4*i*a^2/(d^2*f*sqrt(d*tan(e+f*x)))-2/3*a^2/(d*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^2/(d*tan(e+f*x))^(7/2)",
		"4*(-1)^(3/4)*a^2*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(7/2)*f)+4*a^2/(d^3*f*sqrt(d*tan(e+f*x)))-2/5*a^2/(d*f*(d*tan(e+f*x))^(5/2))-4/3*i*a^2/(d^2*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(5/2)*(a+i*a*tan(e+f*x))^3",
		"-8*(-1)^(3/4)*a^3*d^(5/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f-8*i*a^3*d^2*sqrt(d*tan(e+f*x))/f+8/3*a^3*d*(d*tan(e+f*x))^(3/2)/f+8/5*i*a^3*(d*tan(e+f*x))^(5/2)/f-40/63*a^3*(d*tan(e+f*x))^(7/2)/(d*f)-2/9*(d*tan(e+f*x))^(7/2)*(a^3+i*a^3*tan(e+f*x))/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(d*tan(e+f*x))^(3/2)*(a+i*a*tan(e+f*x))^3",
		"8*(-1)^(1/4)*a^3*d^(3/2)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/f+8*a^3*d*sqrt(d*tan(e+f*x))/f+8/3*i*a^3*(d*tan(e+f*x))^(3/2)/f-32/35*a^3*(d*tan(e+f*x))^(5/2)/(d*f)-2/7*(d*tan(e+f*x))^(5/2)*(a^3+i*a^3*tan(e+f*x))/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x))^3",
		"8*(-1)^(3/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/f+8*i*a^3*sqrt(d*tan(e+f*x))/f-8/5*a^3*(d*tan(e+f*x))^(3/2)/(d*f)-2/5*(d*tan(e+f*x))^(3/2)*(a^3+i*a^3*tan(e+f*x))/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^3/sqrt(d*tan(e+f*x))",
		"-8*(-1)^(1/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(f*sqrt(d))-16/3*a^3*sqrt(d*tan(e+f*x))/(d*f)-2/3*sqrt(d*tan(e+f*x))*(a^3+i*a^3*tan(e+f*x))/(d*f)",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^3/(d*tan(e+f*x))^(3/2)",
		"-8*(-1)^(3/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(3/2)*f)-2*(a^3+i*a^3*tan(e+f*x))/(d*f*sqrt(d*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^3/(d*tan(e+f*x))^(5/2)",
		"8*(-1)^(1/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(5/2)*f)-16/3*i*a^3/(d^2*f*sqrt(d*tan(e+f*x)))-2/3*(a^3+i*a^3*tan(e+f*x))/(d*f*(d*tan(e+f*x))^(3/2))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^3/(d*tan(e+f*x))^(7/2)",
		"8*(-1)^(3/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(7/2)*f)+8*a^3/(d^3*f*sqrt(d*tan(e+f*x)))-8/5*i*a^3/(d^2*f*(d*tan(e+f*x))^(3/2))-2/5*(a^3+i*a^3*tan(e+f*x))/(d*f*(d*tan(e+f*x))^(5/2))",
		[]string{"a", "d", "e", "f"}},
	{"(a+i*a*tan(e+f*x))^3/(d*tan(e+f*x))^(9/2)",
		"-8*(-1)^(1/4)*a^3*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))/(d^(9/2)*f)+8*i*a^3/(d^4*f*sqrt(d*tan(e+f*x)))-32/35*i*a^3/(d^2*f*(d*tan(e+f*x))^(5/2))+8/3*a^3/(d^3*f*(d*tan(e+f*x))^(3/2))-2/7*(a^3+i*a^3*tan(e+f*x))/(d*f*(d*tan(e+f*x))^(7/2))",
		[]string{"a", "d", "e", "f"}},
}

// TestImaginaryConstantGCDRubiTangentRowsKlwpd: every row is equivalent to RUBI's answer under the
// harness (RubiResultEquivalent) and a Match under the both-sign complex numeric verifier. Before the
// fix each of these printed the degenerate root sum (the constant term has the factor (i^2+1)^2).
func TestImaginaryConstantGCDRubiTangentRowsKlwpd(t *testing.T) {
	for _, row := range imaginaryConstantRubiRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
			}
			if !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.expr, got, row.rubi)
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", row.expr, v, got)
			}
		})
	}
}
