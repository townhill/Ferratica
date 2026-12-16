package polynomial

import (
	"math"
	"math/cmplx"
	"testing"

	"ferratica/parser"
)

// Tests for Ferratica-hcfu5. The PLAIN 256-bit arbiter of the rendered verifier (rsBigEnv
// with extended = false, the environment rsBigDiff runs) used to decline every sinh, cosh and tanh
// call, so each float64 disagreement on a hyperbolic integrand or answer was "ambiguous" and
// verifyRenderedAnswerNumeric returned Decline, never Mismatch: the 11/10 copy of a correct answer
// to sinh(x)/sqrt(a+i*a*sinh(x)) had 94 of 94 samples ambiguous. evalHyperbolicCall now evaluates
// sinh, cosh, tanh, coth, sech and csch on the exact kernel in both environments; only an argument
// beyond rsBigTransMax is still lifted, and only by the extended environment.

// hcfu5PlainEval is mdz9kEval in the plain environment, with ok reported instead of fatal.
func hcfu5PlainEval(t *testing.T, src string, x complex128) (*rsBigEnv, rsBigDual, bool) {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", src, errs)
	}
	env, _ := newRsBigEnv(nil)
	xb, ok := rsBigFromComplex(x)
	if !ok {
		t.Fatalf("bad x %v", x)
	}
	env.syms["x"] = rsBigDual{xb, rsBigOne()}
	out, ok := env.evalTop(e)
	return env, out, ok
}

var hcfu5Points = []complex128{complex(0.37, 0.21), complex(-1.2, 0.8), complex(2.4, -1.7), complex(-0.6, -0.3),
	complex(5.5, 0), complex(-3, 2.9), complex(0.05, -6.1)}

// All six functions in the plain environment: values against math/cmplx to 2e-15, derivatives
// against the closed forms (NIST Handbook 4.34.1-4.34.6) to 1e-70, and no lifted value.
func TestHcfu5PlainArbiterEvaluatesHyperbolicsExactly(t *testing.T) {
	cases := []struct {
		f, df string
		ref   func(complex128) complex128
	}{
		{"sinh(x)", "cosh(x)", cmplx.Sinh},
		{"cosh(x)", "sinh(x)", cmplx.Cosh},
		{"tanh(x)", "sech(x)^2", cmplx.Tanh},
		{"coth(x)", "-csch(x)^2", func(z complex128) complex128 { return cmplx.Cosh(z) / cmplx.Sinh(z) }},
		{"sech(x)", "-sech(x)*tanh(x)", func(z complex128) complex128 { return 1 / cmplx.Cosh(z) }},
		{"csch(x)", "-csch(x)*coth(x)", func(z complex128) complex128 { return 1 / cmplx.Sinh(z) }},
		{"tanh(3*x-1)", "3*sech(3*x-1)^2", func(z complex128) complex128 { return cmplx.Tanh(3*z - 1) }},
		{"sech(x^2)", "-2*x*sech(x^2)*tanh(x^2)", func(z complex128) complex128 { return 1 / cmplx.Cosh(z*z) }},
	}
	for _, c := range cases {
		for _, x := range hcfu5Points {
			env, got, ok := hcfu5PlainEval(t, c.f, x)
			if !ok {
				t.Fatalf("plain %s at %v declined", c.f, x)
			}
			if env.liftSeq != 0 {
				t.Errorf("plain %s at %v lifted %d value(s): its values must be exact", c.f, x, env.liftSeq)
			}
			_, want, ok := hcfu5PlainEval(t, c.df, x)
			if !ok {
				t.Fatalf("plain %s at %v declined", c.df, x)
			}
			if d, scale := mdz9kDist(got.d, want.v), mdz9kMag(want.v); d > 1e-70*math.Max(1, scale) {
				t.Errorf("d/dx %s at %v: %g away from %s (scale %g)", c.f, x, d, c.df, scale)
			}
			gc, _ := got.v.c128()
			if r := c.ref(x); cmplx.Abs(gc-r) > 2e-15*cmplx.Abs(r)+4e-16 {
				t.Errorf("%s at %v = %v, math/cmplx %v", c.f, x, gc, r)
			}
		}
	}
	// Identities between the values: zero to 1e-60 at 256 bits, where a lifted pair would leave
	// 1e-16 times the coefficient.
	for _, src := range []string{"cosh(x)^2-sinh(x)^2-1", "tanh(x)*cosh(x)-sinh(x)", "sech(x)*cosh(x)-1",
		"csch(x)*sinh(x)-1", "coth(x)*tanh(x)-1", "1-tanh(x)^2-sech(x)^2", "coth(x)^2-1-csch(x)^2",
		"1000000000000*(cosh(x)^2-sinh(x)^2-1)", "sinh(2*x)-2*sinh(x)*cosh(x)", "tanh(x/2)-sinh(x)/(1+cosh(x))"} {
		for _, x := range hcfu5Points {
			_, v, ok := hcfu5PlainEval(t, src, x)
			if !ok {
				t.Fatalf("plain %s at %v declined", src, x)
			}
			if m := mdz9kMag(v.v); m > 1e-60 {
				t.Errorf("%s at %v = %g, want 0 to 1e-60", src, x, m)
			}
		}
	}
}

// Beyond rsBigTransMax the plain environment declines (a decline is never a mismatch), and only
// the extended one falls back to the lift. A pole is a decline in both.
func TestHcfu5PlainArbiterDeclinesOutOfRangeAndPoles(t *testing.T) {
	far := complex(0.3, 2e4)
	for _, src := range []string{"sinh(x)", "cosh(x)", "tanh(x)", "coth(x)", "sech(x)", "csch(x)"} {
		if _, _, ok := hcfu5PlainEval(t, src, far); ok {
			t.Errorf("plain %s at %v must decline (beyond rsBigTransMax)", src, far)
		}
		env, _ := mdz9kEval(t, src, far, true)
		if env.liftSeq != 2 {
			t.Errorf("extended %s at %v: liftSeq = %d, want 2 (sinh and cosh lifted)", src, far, env.liftSeq)
		}
	}
	// csch and coth have a pole at 0 (sinh 0 = 0 exactly); tanh and sech have none on the real axis.
	for _, src := range []string{"csch(x)", "coth(x)"} {
		if _, _, ok := hcfu5PlainEval(t, src, 0); ok {
			t.Errorf("plain %s at its pole 0 must decline", src)
		}
	}
	for _, src := range []string{"tanh(x)", "sech(x)", "cosh(x)", "sinh(x)"} {
		if _, _, ok := hcfu5PlainEval(t, src, 0); !ok {
			t.Errorf("plain %s at 0 declined", src)
		}
	}
}

// The decisive end-to-end checks. A correct hyperbolic answer is still a Match, and a wrong one is
// now refuted: the 11/10 and 2x copies are Mismatch (each was Decline before hcfu5), and the
// 101/100 copy, which sits exactly on rsMismatchTol, is never a Match.
func TestHcfu5RenderedVerifierRefutesWrongHyperbolicAnswers(t *testing.T) {
	rows := []struct{ name, integrand, answer string }{
		// RUBI 6.1.5 (line 63), the bead's row: a parameter radical, both signs of a sampled.
		{"sinh over sqrt(a+i*a*sinh)", "sinh(x)/sqrt(a+i*a*sinh(x))",
			"-atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(x))))*sqrt(2)/sqrt(a)+2*cosh(x)/sqrt(a+i*a*sinh(x))"},
		// RUBI 6.1.5 (line 41): no parameter, a complex constant in the denominator.
		{"sinh^2 over i+sinh", "sinh(x)^2/(i+sinh(x))", "-i*x+cosh(x)+i*cosh(x)/(i+sinh(x))"},
		{"x cosh(a+b x)", "x*cosh(a+b*x)", "x*sinh(a+b*x)/b-cosh(a+b*x)/b^2"},
		// The tanh/sech/coth/csch variants.
		{"tanh sech^2", "tanh(c+d*x)*sech(c+d*x)^2", "tanh(c+d*x)^2/(2*d)"},
		{"sech tanh", "sech(a*x)*tanh(a*x)", "-sech(a*x)/a"},
		{"tanh through log cosh", "tanh(a+b*x)", "log(cosh(a+b*x))/b"},
		{"coth csch^2", "coth(x)*csch(x)^2", "-coth(x)^2/2"},
		{"csch coth", "csch(2*x+1)*coth(2*x+1)", "-csch(2*x+1)/2"},
	}
	for _, r := range rows {
		if got := verifyRenderedAnswerNumeric(r.integrand, r.answer, "x"); got != renderedMatch {
			t.Errorf("%s: the correct answer is %v, want Match", r.name, got)
		}
		for _, k := range []string{"11/10", "2", "-1"} {
			if got := verifyRenderedAnswerNumeric(r.integrand, mdz9kScaled(k, r.answer), "x"); got != renderedMismatch {
				t.Errorf("%s: the (%s) copy is %v, want Mismatch", r.name, k, got)
			}
		}
		if got := verifyRenderedAnswerNumeric(r.integrand, mdz9kScaled("101/100", r.answer), "x"); got == renderedMatch {
			t.Errorf("%s: the 101/100 copy is a Match", r.name)
		}
	}
	// A wrong FUNCTION, not a wrong scale: D(-cosh) = -sinh, D(coth) = -csch^2 (the antiderivative
	// of sech^2 is tanh), and a sign error in the b^-2 term of an integration by parts.
	for _, c := range []struct{ integrand, answer string }{
		{"sinh(x)", "-cosh(x)"},
		{"sech(x)^2", "coth(x)"},
		{"x*cosh(a+b*x)", "x*sinh(a+b*x)/b+cosh(a+b*x)/b^2"},
	} {
		if got := verifyRenderedAnswerNumeric(c.integrand, c.answer, "x"); got != renderedMismatch {
			t.Errorf("%s with wrong answer %s: %v, want Mismatch", c.integrand, c.answer, got)
		}
	}
}

// Every sample of a correct hyperbolic answer is decided: none ambiguous. The float64 pass
// disagrees with itself at some samples of the parametric row, and the plain arbiter now settles
// each of them instead of leaving it ambiguous.
func TestHcfu5HyperbolicAnswerHasNoAmbiguousSample(t *testing.T) {
	integrand, errs := parser.Parse("sinh(x)/sqrt(a+i*a*sinh(x))")
	if len(errs) > 0 {
		t.Fatalf("parse integrand: %v", errs)
	}
	answer, errs := parser.Parse("-atanh(cosh(x)*sqrt(a)/(sqrt(2)*sqrt(a+i*a*sinh(x))))*sqrt(2)/sqrt(a)+2*cosh(x)/sqrt(a+i*a*sinh(x))")
	if len(errs) > 0 {
		t.Fatalf("parse answer: %v", errs)
	}
	res, err := rsAgreementOn(integrand, answer, nil, "x", rsVerifyBindings(rsVerifyParams(integrand, "x")), rsVerifySamples)
	if err != nil {
		t.Fatalf("rsAgreementOn: %v", err)
	}
	agree := 0
	for i, r := range res {
		if r.mismatch || r.ambiguous != 0 {
			t.Errorf("binding %d: mismatch=%v ambiguous=%d", i, r.mismatch, r.ambiguous)
		}
		agree += r.agree
	}
	if agree < rsMinValidSamples {
		t.Errorf("only %d agreeing samples", agree)
	}
}
