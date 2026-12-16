package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// Ferratica-bili2: with √−1 a constant, i*arcsin(u) is the logarithm of i*u + sqrt(1-u^2)
// (and likewise for arccos, arcsec, arccsc; inverseSineStructureTerms), so exp(r*i*arcsin(u)) is
// algebraic over the tower for every rational r. The builder adjoined it as a hyperexponential
// monomial, over which a Theorem 5.9.1 certificate would be false.

// Integer multiples are rewritten in K: no exponential in the tower, no certificate.
func TestExpImaginaryInverseSineIsNeverAMonomialBili2(t *testing.T) {
	for _, tc := range []struct {
		expr       string
		params     []string
		elementary bool
	}{
		{"exp(i*arcsin(x))*x", nil, true}, // the three inputs of the bead
		{"exp(i*arccos(x))", nil, true},
		{"exp(i*arcsec(x))*x", nil, true},
		{"exp(i*arcsin(x))", nil, true},
		{"exp(-i*arcsin(x))*x^2", nil, true},
		{"exp(2*i*arcsin(x))", nil, true},
		{"exp(3*i*arcsin(x))*x", nil, true},
		{"exp(-2*i*arccos(x))", nil, true},
		{"exp(i*arcsin(a*x))*x", []string{"a"}, true},
		{"exp(i*arccos(2*x+1))", nil, true},
		{"e^(i*arcsin(a*x))", []string{"a", "e"}, true},
		{"exp(i*arccsc(x))", nil, false},
		{"exp(-i*arcsec(x))", nil, false},
		{"exp(i*arcsin(x))/x", nil, false},
	} {
		core, err := j41ysCore(t, tc.expr, tc.params)
		if err != nil {
			if tc.elementary {
				t.Errorf("%s: core error %v, want an elementary answer", tc.expr, err)
			}
			continue // a decline, never a verdict
		}
		if core.Result == nil {
			t.Fatalf("%s: no result", tc.expr)
		}
		if core.Result.NonElementaryCertificate != nil || core.Result.residueCriterionProof != "" {
			t.Errorf("%s: the core attached a proof of non-elementarity to an algebraic exponential", tc.expr)
		}
		for _, e := range core.Extensions {
			if e.Type == "exp" {
				t.Errorf("%s: tower %s adjoins an exponential for an algebraic exp(r*i*angle)", tc.expr, j41ysExtensionTypes(core))
			}
		}
		if tc.elementary && !core.Result.IsElementary {
			t.Errorf("%s: method %s, not elementary; want an answer", tc.expr, core.Method)
		}
	}
}

// The shipped answers are right on the real line (principal branches), also where the radicand
// is negative (|x| > 1 for arcsin and arccos, |x| < 1 for arcsec).
func TestExpImaginaryInverseSineAnswersRealAxisBili2(t *testing.T) {
	env := map[string]complex128{"a": 0.7}
	var xs []complex128
	for k := -9; k <= 9; k++ {
		if k != 0 {
			xs = append(xs, complex(float64(k)*0.23+0.011, 0))
		}
	}
	for _, expr := range []string{
		"exp(i*arcsin(x))*x",
		"exp(i*arcsin(x))",
		"exp(i*arccos(x))",
		"exp(-i*arcsin(x))*x^2",
		"exp(3*i*arcsin(x))*x",
		"exp(-2*i*arccos(x))",
		"exp(i*arcsin(a*x))*x",
	} {
		ans, err := IntegrateStringWithParams(expr, "x", []string{"a"})
		if err != nil || ans == "" || isNonElementaryOutputString(ans) || ans == UndecidedIntegralText {
			t.Errorf("%s: no answer (%q, %v)", expr, ans, err)
			continue
		}
		if strings.Contains(ans, "Hypergeometric") {
			t.Errorf("%s: answer %s is a special-function form of an elementary integral", expr, ans)
		}
		v, err := verifyByComplexADAtRealAxis(ans, expr, "x", env, xs)
		if err != nil || v.checked < len(xs)/2 || v.worst > 1e-8 {
			t.Errorf("%s: answer %s: real-axis check err=%v checked=%d worst=%.3g", expr, ans, err, v.checked, v.worst)
		}
	}
}

// A non-integer multiple is algebraic of degree > 1 over K: a typed decline, never a monomial.
func TestExpImaginaryInverseSineNonIntegerDeclinesBili2(t *testing.T) {
	for _, expr := range []string{
		"exp(1/2*i*arcsin(x))",
		"exp(3/2*i*arccos(x))*x",
		"exp(1/3*i*arcsec(x))",
		"exp(-5/2*i*arccsc(x))",
	} {
		core, err := j41ysCore(t, expr, nil)
		if err == nil {
			t.Errorf("%s: core returned method %s, want the typed decline", expr, core.Method)
			continue
		}
		if !errors.Is(err, ErrDependentExtension) || !errors.Is(err, errImaginaryAngleAlgebraicExp) {
			t.Errorf("%s: error %v, want a dependent-extension decline wrapping errImaginaryAngleAlgebraicExp", expr, err)
		}
		outcome, oerr := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit)
		if oerr != nil {
			t.Errorf("%s: request error %v, want an outcome", expr, oerr)
		} else if outcome.Semantics == IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: the decline became a verdict", expr)
		}
	}
}

// Without √−1 in the exponent (or with a symbolic multiple) the exponential is a monomial, as before.
func TestExpRealInverseSineStaysAMonomialBili2(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"exp(arcsin(x))", nil},
		{"exp(arcsin(x))*x", nil},
		{"exp(2*arccos(a*x))", []string{"a"}},
		{"exp(i*n*arcsin(x))", []string{"n"}},
	} {
		core, err := j41ysCore(t, tc.expr, tc.params)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		if got := j41ysExtensionTypes(core); !strings.HasSuffix(got, "exp") {
			t.Errorf("%s: tower %q, want an exponential monomial on top", tc.expr, got)
		}
	}
}

// Each inverse sine enters (9.9) with expValue w and 1/w, checked in the field: D(w) = i*Dt*w and
// w*(1/w) = 1.
func TestInverseSineStructureTermsBili2(t *testing.T) {
	for _, src := range []string{
		"i*arcsin(x)", "i*arccos(x)", "i*arcsec(x)", "i*arccsc(x)",
		"i*arcsin(2*x+1)", "i*arccos(x^2)", "i*arcsin(log(x))", "i*arcsec(exp(x))",
	} {
		fb, _ := j41ysField(t, src)
		iRF := imaginaryUnitRF(fb.Field)
		if iRF == nil {
			t.Fatalf("%s: √−1 is not a constant of the field", src)
		}
		terms := inverseSineStructureTerms(fb.Field, iRF)
		if len(terms) != 1 {
			t.Errorf("%s: %d structure terms, want 1", src, len(terms))
			continue
		}
		term := terms[0]
		D := fb.Field.DerivOp
		if !IsZeroInField(D.DerivRationalFunc(term.expValue).Sub(term.deriv.Mul(term.expValue)).Simplify(), fb.Field) {
			t.Errorf("%s: D(w) != i*Dt*w for w = %s", src, term.expValue)
		}
		if term.expValueInv == nil || !IsZeroInField(term.expValue.Mul(term.expValueInv).Sub(rationalOne).Simplify(), fb.Field) {
			t.Errorf("%s: no exact inverse for w = %s", src, term.expValue)
		}
		if !term.imaginaryAngle || !isImaginaryAngleExtension(term.ext.Type) {
			t.Errorf("%s: term not marked as an imaginary angle", src)
		}
	}
	// No √−1 in the field: no terms.
	fb, _ := j41ysField(t, "arcsin(x)")
	if got := inverseSineStructureTerms(fb.Field, imaginaryUnitRF(fb.Field)); len(got) != 0 {
		t.Errorf("arcsin(x) without i: %d terms, want none", len(got))
	}
}
