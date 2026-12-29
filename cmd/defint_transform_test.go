package cmd

import (
	"math/cmplx"
	"strings"
	"testing"
)

// Tests of defint on the integrals that a theorem answers without an antiderivative
// (polynomial/definite_transform.go): the Beta integrals, Raabe's formula and the transforms of the
// Bessel functions. Each value is compared with a closed form evaluated by the evalf evaluator.

func TestDefintDirectFormulaRows(t *testing.T) {
	for _, tc := range []struct {
		args  []string
		want  string
		at    map[string]complex128
		shown string // a text the result must contain
	}{
		{[]string{"besselj(0,x)", "x", "0", "oo"}, "1", nil, ""},
		{[]string{"besselj(0,x)*exp(-a*x)", "x", "0", "oo", "--assume", "a>0"}, "1/sqrt(1+a^2)", map[string]complex128{"a": 1.3}, "sqrt"},
		{[]string{"x*besselj(0,x)*exp(-x^2)", "x", "0", "oo"}, "exp(-1/4)/2", nil, "exp"},
		{[]string{"x^a*(1-x)^b", "x", "0", "1", "--assume", "a>-1", "--assume", "b>-1"}, "gamma(a+1)*gamma(b+1)/gamma(a+b+2)", map[string]complex128{"a": -0.3, "b": 1.2}, ""},
		{[]string{"x^(a-1)/(1+x)", "x", "0", "oo", "--assume", "a>0", "--assume", "a<1"}, "pi/sin(pi*a)", map[string]complex128{"a": 0.3}, "sin"},
		{[]string{"log(gamma(x))", "x", "0", "1"}, "log(2*pi)/2", nil, "log"},
		{[]string{"log(gamma(x))", "x", "2", "3"}, "log(2*pi)/2 + 2*log(2) - 2", nil, "log"},
		{[]string{"besselk(0,x)", "x", "0", "oo"}, "pi/2", nil, "pi"},
		{[]string{"x*besseli(0,x)*exp(-x^2)", "x", "0", "oo"}, "exp(1/4)/2", nil, "exp"},
	} {
		out := runDefint(t, tc.args...)
		if out.Status != "ok" || len(out.Conditions) != 0 || out.Antiderivative != "" {
			t.Errorf("defint %v: %+v", tc.args, out)
			continue
		}
		if got, want := algebraValue(t, out.Result, tc.at), algebraValue(t, tc.want, tc.at); cmplx.Abs(got-want) > 1e-10 {
			t.Errorf("defint %v = %s = %v, want %s = %v", tc.args, out.Result, got, tc.want, want)
		}
		if !strings.Contains(out.Result, tc.shown) || strings.Contains(out.Result, "ypergeometric") {
			t.Errorf("defint %v = %s, want a closed form with %q", tc.args, out.Result, tc.shown)
		}
	}
	if out := runDefint(t, "besselj(0,x)", "x", "0", "oo"); out.Result != "1" || out.Convergence != "convergent" {
		t.Errorf("besselj(0,x) on [0, oo): %+v, want 1", out)
	}
}

// A hypothesis that no assumption settles is a condition of the answer.
func TestDefintDirectFormulaConditions(t *testing.T) {
	for _, tc := range []struct {
		args       []string
		conditions string
	}{
		{[]string{"x^(a-1)/(1+x)", "x", "0", "oo"}, "a < 1, a > 0"},
		{[]string{"x^(a-1)/(1+x)", "x", "0", "oo", "--assume", "a>0"}, "a < 1"},
		{[]string{"besselj(0,x)*exp(-a*x)", "x", "0", "oo"}, "a > 0"},
		{[]string{"log(gamma(x))", "x", "c", "c+1"}, "c > 0"},
	} {
		out := runDefint(t, tc.args...)
		got := append([]string(nil), out.Conditions...)
		for i := range got {
			for j := i + 1; j < len(got); j++ {
				if got[j] < got[i] {
					got[i], got[j] = got[j], got[i]
				}
			}
		}
		if out.Status != "ok" || strings.Join(got, ", ") != tc.conditions {
			t.Errorf("defint %v: %+v, want the conditions %s", tc.args, out, tc.conditions)
		}
	}
}

// A divergent integral, or one that the assumptions allow to diverge, has no value.
func TestDefintDirectFormulaDivergent(t *testing.T) {
	for _, args := range [][]string{
		{"x*besselj(0,x)", "x", "0", "oo"},
		{"besseli(0,x)", "x", "0", "oo"},
		{"besselj(0,x)*exp(-a*x)", "x", "0", "oo", "--assume", "a<0"},
		{"x^(a-1)/(1+x)", "x", "0", "oo", "--assume", "a>=1"},
		{"x^(a-1)/(1+x)", "x", "0", "oo", "--assume", "a<=0"},
		{"x^a*(1-x)^b", "x", "0", "1", "--assume", "a<-1"},
	} {
		out := runDefint(t, args...)
		if out.Status == "ok" && out.Convergence != "divergent" {
			t.Errorf("defint %v: the value %s (conditions %v) for an integral that does not converge", args, out.Result, out.Conditions)
		}
	}
}
