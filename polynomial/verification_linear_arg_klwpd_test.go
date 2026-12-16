package polynomial

import (
	"testing"

	"ferratica/parser"
)

// Ferratica-klwpd: the characteristic-polynomial derivative of a log part with an argument linear
// in x (verification_linear_arg.go) against the trace method, and inside VerifyIntegrationResult with
// independently derived integrands and tampered terms.

func linearArgTestField(t *testing.T, withI bool) *DifferentialField {
	t.Helper()
	if !withI {
		return NewDifferentialField("x")
	}
	b := NewFieldBuilderWithParams("x", []string{"a"})
	expr, errs := parser.Parse("i*x + a")
	if len(errs) != 0 {
		t.Fatalf("parse: %v", errs)
	}
	if _, err := b.Build(expr); err != nil || !constantFieldContainsImaginaryUnit(b.Field) {
		t.Fatalf("field with i: %v", err)
	}
	return b.Field
}

func TestLinearArgLogPartCharPolyMatchesTraceKlwpd(t *testing.T) {
	// The parser reads i as a complex literal, which BuildPolyOverField rejects: an imaginary part is
	// written as a second polynomial and multiplied by the field's algebraic constant i.
	iConst := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("i"), polyOne))
	for _, tc := range []struct {
		q, qIm, v, vIm string
		withI          bool
	}{
		{"z^2-3*a", "", "z*x+a", "", false},
		{"z^3-2*a*z+1", "", "(z^2+1)*x+z-3*a", "", false},
		{"z^4+a*z+1", "", "2*x+z^2", "", false},
		{"z^3-a*z+1", "", "(z+2)*x-a*z^2", "", false},
		// q = z^3 - (a+i) z + 1, v = x - i z + a.
		{"z^3-a*z+1", "-z", "x+a", "-z", true},
		// q = z^2 + a, v = (1+i) x - z.
		{"z^2+a", "", "x-z", "x", true},
	} {
		field := linearArgTestField(t, tc.withI)
		q := o8gwxConsumerPolynomial(t, tc.q, "z")
		if tc.qIm != "" {
			q = q.Add(o8gwxConsumerPolynomial(t, tc.qIm, "z").Mul(iConst))
		}
		v := o8gwxConsumerPolynomial(t, tc.v, "x")
		if tc.vIm != "" {
			v = v.Add(o8gwxConsumerPolynomial(t, tc.vIm, "x").Mul(iConst))
		}
		lp := LogPart{CoeffPoly: q, ArgPoly: v}
		got, err := differentiateLinearArgLogPartByCharPoly(lp, "z", field)
		if err != nil {
			t.Fatalf("q=%s v=%s: %v", tc.q, tc.v, err)
		}
		want, err := differentiateHighDegreeLogPartByTrace(lp, CreateBaseDiffOperator("x"), "z")
		if err != nil {
			t.Fatalf("q=%s v=%s: trace: %v", tc.q, tc.v, err)
		}
		diff, err := CanonicalizePolyOverFieldInConstantField(got.num.Mul(want.den).Sub(want.num.Mul(got.den)), field)
		if err != nil || !diff.IsZero() {
			t.Fatalf("q=%s v=%s: char-poly (%s)/(%s) differs from trace (%s)/(%s)", tc.q, tc.v, got.num, got.den, want.num, want.den)
		}
	}
}

func TestLinearArgLogPartVerifierKlwpd(t *testing.T) {
	for _, tc := range []struct {
		name, q, v, tampered, num, den string
		withI                          bool
	}{
		// sum_{w^2=2a^2} w*log(2x-w): derivative sum w/(x-w/2) = 4a^2/(2x^2-a^2).
		{"quadratic", "z^2-2*a^2", "2*x-z", "2*x-z+1", "4*a^2", "2*x^2-a^2", false},
		// sum_{w^3=a^2 w} w*log(3x-w): roots 0, a, -a give a/(x-a/3) - a/(x+a/3) = 6a^2/(9x^2-a^2).
		{"cubic", "z^3-a^2*z", "3*x-z", "3*x-2*z", "6*a^2", "9*x^2-a^2", false},
		// The bare pole-root form (argument x - z) takes the pole-root identity with c(z) = z:
		// sum_{a^2=2} a/(x-a) = 4/(x^2-2).
		{"bare-pole-root", "z^2-2", "x-z", "x-z+1", "4", "x^2-2", false},
		// Over Q(i)(a): sum_{w^2=-a^2} w*log(2x-w) = i a/(x-i a/2) - i a/(x+i a/2) = -4a^2/(4x^2+a^2).
		{"imaginary", "z^2+a^2", "2*x-z", "2*x+z", "-4*a^2", "4*x^2+a^2", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field := linearArgTestField(t, tc.withI)
			fNum := o8gwxConsumerPolynomial(t, tc.num, "x")
			fDen := o8gwxConsumerPolynomial(t, tc.den, "x")
			lp := LogPart{CoeffPoly: o8gwxConsumerPolynomial(t, tc.q, "z"), ArgPoly: o8gwxConsumerPolynomial(t, tc.v, "x")}
			if _, err := differentiateLinearArgLogPartByCharPoly(lp, "z", field); err != nil && tc.name != "bare-pole-root" {
				t.Fatalf("char-poly path declined: %v", err)
			}
			result := &IntegrationResult{IsElementary: true, LogParts: []LogPart{lp}}
			if v := VerifyIntegrationResult(result, fNum, fDen, field, nil); v == nil || !v.Valid || v.IsSkipped() {
				t.Fatalf("correct log part was not verified: %+v", v)
			}
			result.LogParts[0].ArgPoly = o8gwxConsumerPolynomial(t, tc.tampered, "x")
			if v := VerifyIntegrationResult(result, fNum, fDen, field, nil); v == nil || v.Valid || v.IsSkipped() {
				t.Fatalf("tampered log part %s accepted: %+v", tc.tampered, v)
			}
		})
	}
}

func TestLinearArgLogPartCharPolyDeclinesKlwpd(t *testing.T) {
	field := NewDifferentialField("x")
	for _, tc := range []struct{ name, q, v string }{
		{"repeated-roots", "(z-a)^2*(z+1)", "2*x-z"},
		{"quadratic-argument", "z^2-2*a", "x^2-z"},
		{"non-unit-leading-coefficient", "z^2-a*z", "z*x+1"},
		{"numeric-left-to-trace", "z^2-2", "2*x-z"},
	} {
		lp := LogPart{CoeffPoly: o8gwxConsumerPolynomial(t, tc.q, "z"), ArgPoly: o8gwxConsumerPolynomial(t, tc.v, "x")}
		if _, err := differentiateLinearArgLogPartByCharPoly(lp, "z", field); err == nil {
			t.Fatalf("%s: expected a decline", tc.name)
		}
	}
}
