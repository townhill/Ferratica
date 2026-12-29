package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-vw8l4: 1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^2) was answered by
// R(x)*li((1-c*x)/sqrt((1-c*x)*(1+c*x))) with R zero in the field. Its derivative is 0, not the
// integrand. The chain was:
//   1. the builder stores D(t) for t = log((1-c*x)/y1), y1^2 = 1-c^2*x^2, with y1^2 left in it;
//   2. Hermite reduction then returned h = 0 written as a nonzero fraction, and ResidueReduce,
//      computing over the free field Q(x, y1), reported r_n non-constant (Thm 5.6.1(ii), p.149);
//   3. the li fallback took the residual f - D(G), zero in the field, and accepted its syntactically
//      nonzero quotient as the li scale.

const vw8l4UnreducedEta = "(x^2*c^3 - x*c^2 + y1^2*c)/(y1^2*x*c - y1^2)"

// vw8l4Build builds the integrand over the tower Q(a,b,c)(x)(y1)(t2) the way the pipeline does.
func vw8l4Build(t *testing.T, src string) (*RationalFunc, *DifferentialField, *Extension, *Extension) {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	fb := NewFieldBuilderWithParams("x", []string{"a", "b", "c"})
	rf, err := fb.Build(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	field := cloneDifferentialField(fb.Field)
	var alg, logExt *Extension
	for _, ext := range field.Extensions {
		switch ext.Type {
		case ExtensionAlgebraic:
			alg = ext
		case ExtensionLog:
			logExt = ext
		}
	}
	if alg == nil || logExt == nil {
		t.Fatalf("%q: want one algebraic and one log extension, got %d extensions", src, len(field.Extensions))
	}
	return rf, field, alg, logExt
}

func vw8l4DependsOn(rf *RationalFunc, v string) bool {
	return polyMVDependsOnVar(rf.Num, v) || polyMVDependsOnVar(rf.Den, v)
}

// With D(t) written with y1^2 left in it, as the builder writes Df/f, the primitive case must decide
// the integral in the field k = Q(a,b,c)(x)(y1): the residue criterion is re-run modulo the tower
// (confirmResidueCriterionInField), never read off the free field. The η is injected so the test
// does not depend on the builder's representative.
func TestPrimitiveResidueCriterionIsDecidedInTheFieldVw8l4(t *testing.T) {
	const base = "1/((1 - c^2*x^2)*(a + b*log((1 - c*x)/sqrt((1 - c*x)*(1 + c*x))))"
	cases := []struct {
		power    string
		wantLogs bool
	}{
		{"", true}, // the log part: -1/(b*c)*log(a + b*t)
		{"^2", false},
		{"^3", false},
		{"^4", false},
	}
	for _, tc := range cases {
		src := base + tc.power + ")"
		rf, field, alg, logExt := vw8l4Build(t, src)
		eta := mustParseRational(t, vw8l4UnreducedEta)
		if !IsZeroInField(eta.Sub(logExt.Deriv), field) {
			t.Fatalf("%q: the unreduced η %v is not D(%s) = %v in the field", src, eta, logExt.Var, logExt.Deriv)
		}
		if !vw8l4DependsOn(eta, alg.Var) {
			t.Fatalf("%q: the injected η %v does not mention %s, so this test would not exercise the bug", src, eta, alg.Var)
		}
		logExt.Deriv = eta
		field.DerivOp.VarDeriv[logExt.Var] = eta

		fNum, err := polyMVToPolyOverFieldSafeFn(rf.Num, logExt.Var)
		if err != nil {
			t.Fatalf("%q: numerator: %v", src, err)
		}
		fDen, err := polyMVToPolyOverFieldSafeFn(rf.Den, logExt.Var)
		if err != nil {
			t.Fatalf("%q: denominator: %v", src, err)
		}
		res, err := IntegratePrimitiveWithField(fNum, fDen, field.DerivOp, field)
		if err != nil {
			t.Fatalf("%q: IntegratePrimitiveWithField: %v", src, err)
		}
		if !res.Elementary || res.Certificate != nil {
			t.Fatalf("%q: elementary=%v certificate=%v; the integral is elementary", src, res.Elementary, res.Certificate)
		}
		if got := len(res.LogParts) > 0; got != tc.wantLogs {
			t.Errorf("%q: log parts %v, want present=%v", src, res.LogParts, tc.wantLogs)
		}
		if tc.wantLogs {
			continue
		}
		// No log part: f = D(G) must hold in the field.
		if res.GNum == nil || res.GDen == nil || res.GNum.IsZero() {
			t.Fatalf("%q: G = (%v)/(%v) is missing or zero", src, res.GNum, res.GDen)
		}
		g := rationalFuncFromPolyOverFieldRatio(res.GNum, res.GDen)
		if g == nil || g.IsZero() {
			t.Fatalf("%q: G = (%v)/(%v) did not convert", src, res.GNum, res.GDen)
		}
		dG := field.DerivOp.DerivRationalFunc(g)
		if !IsZeroInField(dG.Sub(rf), field) {
			t.Errorf("%q: D(G) - f is not zero in the field; G = (%v)/(%v)", src, res.GNum, res.GDen)
		}
	}
}

// confirmResidueCriterionInField does nothing over a purely transcendental tower, where the free
// field IS the field and a non-constant r_n is a proof.
func TestConfirmResidueCriterionIsNoOpWithoutAlgebraicGeneratorsVw8l4(t *testing.T) {
	field := tower8rv3v(t, towerStep8rv3v{name: "t1", deriv: "1/x"})
	h := NewPolyOverFieldConst(mustParseRational(t, "1/x"))
	d := NewPolyOverFieldMonomial("t1", rationalOne, 1)
	gotH, parts, elementary, cert, err := confirmResidueCriterionInField(h, d, field.DerivOp, field, nil, nil)
	if err != nil || elementary || parts != nil || cert != nil || gotH != h {
		t.Fatalf("got h=%v parts=%v elementary=%v cert=%v err=%v; want the inputs back unchanged", gotH, parts, elementary, cert, err)
	}
}

// A scale that is zero in the field is no scale: scale*special would differentiate to 0. A nonzero
// constant written with y1^2 in it is still accepted.
func TestSpecialDerivativeScaleRejectsZeroInTheFieldVw8l4(t *testing.T) {
	field := tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "1 - c^2*x^2", degree: 2})
	g := mustParseRational(t, "1/(x*(1 + x))")
	for _, zero := range []string{
		"y1^2 + c^2*x^2 - 1",
		"(y1^2 + c^2*x^2 - 1)/(x*(1 + x))",
		"(y1^4 - (1 - c^2*x^2)^2)/(x*(1 + x))",
	} {
		f := mustParseRational(t, zero)
		if f.IsZero() || !IsZeroInField(f, field) {
			t.Fatalf("%q must be nonzero as written and zero in the field", zero)
		}
		if scale, ok := specialDerivativeScale(f, g, field); ok {
			t.Errorf("specialDerivativeScale(%q) = %v, true; want false (the scale is zero in the field)", zero, scale)
		}
	}
	one := mustParseRational(t, "(3*y1^2 + 3*c^2*x^2 - 2)/(x*(1 + x))")
	if scale, ok := specialDerivativeScale(one, g, field); !ok || IsZeroInField(scale, field) {
		t.Errorf("specialDerivativeScale of a nonzero constant ratio = %v, %v; want a nonzero scale", scale, ok)
	}
}

// The two RUBI rows and their family through the shipped entry point: an elementary answer with no
// li term, certified by exact differentiation, whose derivative also equals the integrand by complex
// AD at parameter values.
func TestLogRatioReciprocalPowersIntegrateElementarilyVw8l4(t *testing.T) {
	params := map[string]complex128{"a": 0.7, "b": 1.3, "c": 0.4}
	for _, integrand := range []string{
		// the RUBI batch 09 rows
		"1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^2)",
		"1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^3)",
		// other powers
		"1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x))))",
		"1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^4)",
		// other spellings of the same logarithm
		"1/((1-c^2*x^2)*(a+b*log(sqrt(1+c*x)/sqrt(1-c*x)))^2)",
		"1/((1-c^2*x^2)*(a+b*log((1-c*x)/sqrt(1-c^2*x^2)))^2)",
		"1/((1-c^2*x^2)*(a+b*log((1-c*x)/(1+c*x)))^2)",
		"1/((1-x^2)*(2+3*log(sqrt(1-x)/sqrt(1+x)))^2)",
		// the atanh siblings
		"1/((1-x^2)*(a+b*atanh(x))^2)",
		"1/((1-x^2)*(a+b*atanh(x))^3)",
		"1/((1-c^2*x^2)*(a+b*atanh(c*x))^2)",
	} {
		answer, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Errorf("%q: %v", integrand, err)
			continue
		}
		if strings.Contains(answer, "li(") || strings.Contains(answer, "Non-elementary") || strings.Contains(answer, "∫") {
			t.Errorf("%q: want an elementary answer, got %q", integrand, answer)
			continue
		}
		if ver := VerifyByDifferentiation(integrand, answer, "x"); !ver.Certifies() {
			t.Errorf("%q: exact differentiation does not certify %q (refuted=%v): %s", integrand, answer, ver.Refuted(), ver.Details)
			continue
		}
		v, err := verifyByComplexADAt(answer, integrand, "x", params,
			[]complex128{complex(0.3, 0.2), complex(0.7, -0.1), complex(-0.5, -0.2), complex(1.1, 0.3)})
		if err != nil {
			t.Errorf("%q: answer %q did not evaluate: %v", integrand, answer, err)
			continue
		}
		if v.checked < 2 || v.worst > 1e-8 {
			t.Errorf("%q: complex AD checked %d points, worst relative error %.3g; answer %q", integrand, v.checked, v.worst, answer)
		}
	}
}

// The rational part comes back in lowest terms over the radical, so the answer stays a single short fraction.
func TestLogRatioReciprocalSquareStaysShort(t *testing.T) {
	answer, err := IntegrateString("1/((1-c^2*x^2)*(a+b*log(sqrt(1-c*x)/sqrt(1+c*x)))^2)", "x")
	if err != nil || len(answer) > 90 {
		t.Errorf("got %q, %v", answer, err)
	}
}
