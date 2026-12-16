package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Tests for the full Bronstein section 7.1 chain behind ParametricRischDESystemFor (wflm.10 and
// wflm.13), and for the generator re-orientation DecideErfElementary applies first.
//
// Source: Bronstein/Chapter 7/page_N.png, printed page N - 16: p. 219 (normal part), p. 221
// (special part), p. 222 (gcd), p. 223 (LinearConstraints), p. 228 (base-case degree bound),
// pp. 230-231 (Theorem 7.1.2, ParSPDE and the loop around it). Every expected value is by hand.

func sscDx() *DiffOperator {
	return &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne}}
}

// The ParSPDE loop over Q(x), D = d/dx. With f = -1/x^2 (= u' for u = 1/x, so no simple pole):
//
//	normal step: d_n = x^2, h = 1, so a = x^2, b = -1, G = x^2 g
//	base-case bound: d_a = 2, d_b = 0, d_c = 2  =>  n = max(0, 2 - max(0, 1)) = 1
//	ParSPDE: nbar = 1 - 2 = -1 < 0, so p = 0 and q = sum c_i r_i
//
// This is the path the earlier assembly refused outright: ParSPDE returns abar = a (p. 231), so
// one application never reaches deg a = 0.
func TestSSCParametricRDEParSPDELoopOverQx(t *testing.T) {
	D := sscDx()
	cases := []struct {
		name  string
		f, A  string
		C     []string
		wantB string
		wantD []string
	}{
		// y = x: y' - y/x^2 = 1 - 1/x.
		{"y = x", "-1/x^2", "1 - 1/x", nil, "x", nil},
		// y = x^2: 2x - 1.
		{"y = x^2", "-1/x^2", "2*x - 1", nil, "x^2", nil},
		// y = x + 3: 1 - 1/x - 3/x^2.
		{"y = x + 3", "-1/x^2", "1 - 1/x - 3/x^2", nil, "x + 3", nil},
		// j = 2: f = -2/x^2, y = x: 1 - 2/x.
		{"j = 2, y = x", "-2/x^2", "1 - 2/x", nil, "x", nil},
		// A parameter that the equation pins down: B = x forces d = 2 (unique: the difference of
		// two solutions would solve y' - y/x^2 = -delta/x, whose series never terminates unless
		// delta = 0).
		{"y = x, d = 2", "-1/x^2", "1 + 1/x", []string{"1/x"}, "x", []string{"2"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := sscQx(t, tc.f)
			A := sscQx(t, tc.A)
			C := make([]*RationalFunc, len(tc.C))
			for i, c := range tc.C {
				C[i] = sscQx(t, c)
			}
			B, d, ok, err := ParametricRischDEParticular(f, A, C, D, "x", nil)
			if err != nil {
				t.Fatalf("ParametricRischDEParticular: %v", err)
			}
			if !ok {
				t.Fatal("a solution exists but none was reported")
			}
			if !B.Sub(sscQx(t, tc.wantB)).Simplify().IsZero() {
				t.Fatalf("B = %s, want %s", B.String(), tc.wantB)
			}
			for i, w := range tc.wantD {
				if !d[i].Sub(sscQx(t, w)).Simplify().IsZero() {
					t.Fatalf("d_%d = %s, want %s", i+1, d[i].String(), w)
				}
			}
		})
	}
}

// A proven negative through the same loop: y' - y/x^2 = 1 has no rational solution. ParSPDE
// gives -r + x^2 z = x^2 with deg r < 2, so r = 0, z = 1, qbar = 1 and nbar = -1; then p = 0
// forces c_0 * 1 = 0, contradicting c_0 = 1. That must come back as ok = false with NO error --
// the one outcome the erf decision is allowed to read as "no solution".
func TestSSCParametricRDEParSPDELoopProvenNegative(t *testing.T) {
	D := sscDx()
	for _, A := range []string{"1", "x^2 + 1", "5"} {
		t.Run(A, func(t *testing.T) {
			_, _, ok, err := ParametricRischDEParticular(sscQx(t, "-1/x^2"), sscQx(t, A), nil, D, "x", nil)
			if err != nil {
				t.Fatalf("expected a decided negative, got error %v", err)
			}
			if ok {
				t.Fatal("y' - y/x^2 = A has no rational solution for this A, but one was reported")
			}
		})
	}
}

// The special step on the wflm.13 shape and its family, over Q(x)(s) with Ds = s/2.
//
// For B = s^-k: B' = -(k/2) s^-k, so B' + f B = (f - k/2) s^-k. With f = k/2 + (1+x) s^k the
// right-hand side is 1 + x. The only solutions carry NEGATIVE powers of s -- exactly what a k[t]
// search cannot find (the wflm.13 false negative).
func TestSSCParametricRDESpecialDenominatorFamily(t *testing.T) {
	sVar := "s"
	sRF := NewRationalFunc(NewPolyVar(sVar), polyOne).Simplify()
	half := NewRationalConst(big.NewRat(1, 2))
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, sVar: sRF.Mul(half).Simplify()}}
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	onePlusX := x.Add(NewRationalOne()).Simplify()

	for _, k := range []int{1, 2, 3, 4} {
		t.Run(big.NewInt(int64(k)).String(), func(t *testing.T) {
			kHalf := NewRationalConst(big.NewRat(int64(k), 2))
			f := kHalf.Add(onePlusX.Mul(powRationalFuncIntFromInt(sRF, k))).Simplify()
			B, _, ok, err := ParametricRischDEParticular(f, onePlusX, nil, D, sVar, nil)
			if err != nil {
				t.Fatalf("ParametricRischDEParticular: %v", err)
			}
			if !ok {
				t.Fatalf("B = s^-%d solves the equation, but none was reported", k)
			}
			want := powRationalFuncIntFromInt(sRF, -k)
			if !B.Sub(want).Simplify().IsZero() {
				t.Fatalf("B = %s, want s^-%d", B.String(), k)
			}
		})
	}

	// A right-hand side with its own special denominator (n_c < 0): B = x s^-2 gives
	// B' + (1 + (1+x) s^2) B = s^-2 + x + x^2.
	t.Run("special denominator on the right", func(t *testing.T) {
		f := NewRationalOne().Add(onePlusX.Mul(sRF).Mul(sRF)).Simplify()
		A := powRationalFuncIntFromInt(sRF, -2).Add(x).Add(x.Mul(x)).Simplify()
		B, _, ok, err := ParametricRischDEParticular(f, A, nil, D, sVar, nil)
		if err != nil {
			t.Fatalf("ParametricRischDEParticular: %v", err)
		}
		if !ok {
			t.Fatal("B = x/s^2 solves the equation, but none was reported")
		}
		want := x.Mul(powRationalFuncIntFromInt(sRF, -2)).Simplify()
		if !B.Sub(want).Simplify().IsZero() {
			t.Fatalf("B = %s, want x/s^2", B.String())
		}
	})
}

// Weak normalization is not implemented, so a simple NORMAL pole of f must be refused. A special
// pole (t itself, for hyperexponential t) is not normal and must not trigger the refusal.
func TestSSCHasSimpleNormalPole(t *testing.T) {
	D := sscDx()
	for _, tc := range []struct {
		src  string
		want bool
	}{
		{"0", false},
		{"x^2 + 1", false},
		{"1/x", true},
		{"1/x^2", false},
		{"-2/x^3", false},
		{"1/(x^2*(x+1))", true},
		{"2*x/(x^2+1)^2", false},
		{"1/x^2 + 1/(x+1)^3", false},
	} {
		t.Run(tc.src, func(t *testing.T) {
			got, err := sscHasSimpleNormalPole(sscQx(t, tc.src), D, "x")
			if err != nil {
				t.Fatalf("sscHasSimpleNormalPole: %v", err)
			}
			if got != tc.want {
				t.Fatalf("sscHasSimpleNormalPole(%s) = %v, want %v", tc.src, got, tc.want)
			}
		})
	}

	sVar := "s"
	sRF := NewRationalFunc(NewPolyVar(sVar), polyOne).Simplify()
	Ds := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, sVar: sRF}}
	special := NewRationalOne().Div(sRF).Simplify()
	if got, err := sscHasSimpleNormalPole(special, Ds, sVar); err != nil || got {
		t.Fatalf("1/s over s = exp(x) is a special pole, not a normal one: got %v, %v", got, err)
	}
	normal := NewRationalOne().Div(sRF.Add(NewRationalOne())).Simplify()
	if got, err := sscHasSimpleNormalPole(normal, Ds, sVar); err != nil || !got {
		t.Fatalf("1/(s+1) over s = exp(x) is a simple normal pole: got %v, %v", got, err)
	}

	_, err := ParametricRischDESystemFor(sscQx(t, "1/x"), []*RationalFunc{sscQx(t, "1")}, D, "x", nil)
	var unsupported *ErrParametricRischDEUnsupported
	if !errors.As(err, &unsupported) {
		t.Fatalf("f = 1/x must be refused as unsupported, got %v", err)
	}
}

// sscPipelineBuild builds src into a builder that has ALREADY adjoined exp(x), the way the
// integration pipeline does; exp(-x) then becomes 1/exp(x) rather than a generator of its own.
func sscPipelineBuild(t *testing.T, src string) (*FieldBuilder, *RationalFunc) {
	t.Helper()
	builder := NewFieldBuilder("x")
	pre, errs := parser.Parse("exp(x)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	if _, err := builder.Build(pre); err != nil {
		t.Fatalf("build exp(x): %v", err)
	}
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	rf, err := builder.Build(expr)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return builder, rf.Simplify()
}

// Re-orientation must produce the SAME differential field: every old generator's image obeys the
// old defining equation over the new derivation, and transport commutes with D.
func TestOrientExponentialGenerators(t *testing.T) {
	t.Run("pipeline shape flips exp(x)", func(t *testing.T) {
		builder, gamma := sscPipelineBuild(t, "exp(-x)*exp(-exp(-2*x))")
		o, err := OrientExponentialGenerators(builder.Field, gamma)
		if err != nil {
			t.Fatalf("OrientExponentialGenerators: %v", err)
		}
		if len(o.Flipped) != 1 || o.Flipped[0] != builder.Field.Extensions[0].Var {
			t.Fatalf("expected exactly the exp(x) generator to be flipped, got %v", o.Flipped)
		}
		// Transport commutes with the derivation: D_new(T(g)) = T(D_old(g)).
		for _, ext := range builder.Field.Extensions {
			g := NewRationalFunc(NewPolyVar(ext.Var), polyOne).Simplify()
			tg, err := o.Transport(g)
			if err != nil {
				t.Fatalf("Transport(%s): %v", ext.Var, err)
			}
			tDg, err := o.Transport(builder.Field.DerivOp.DerivRationalFunc(g))
			if err != nil {
				t.Fatalf("Transport(D %s): %v", ext.Var, err)
			}
			lhs := o.Field.DerivOp.DerivRationalFunc(tg)
			if !lhs.Sub(tDg).Simplify().IsZero() {
				t.Fatalf("transport does not commute with D on %s: %s vs %s", ext.Var, lhs.String(), tDg.String())
			}
		}
		// And the presentation problem is gone: gamma and every operand are polynomial in the
		// flipped generator.
		tGamma, err := o.Transport(gamma)
		if err != nil {
			t.Fatalf("Transport(gamma): %v", err)
		}
		newVar := o.Field.Extensions[0].Var
		exprs := []*RationalFunc{tGamma}
		for _, ext := range o.Field.Extensions[1:] {
			exprs = append(exprs, ext.Operand)
		}
		for _, r := range exprs {
			if lo, _, ok := sscLaurentExponentRange(r, newVar); !ok || lo < 0 {
				t.Fatalf("%s still has a negative power of %s after re-orientation", r.String(), newVar)
			}
		}
	})

	for _, tc := range []struct {
		name, src string
	}{
		{"already polynomial", "exp(x)*exp(-exp(2*x))"},
		{"top generator is never flipped", "exp(-x)"},
		{"mixed signs are left for Proposition 6.2", "exp(-x)*exp(exp(x)+exp(-x))"},
		{"positive in the operand, negative in the integrand", "exp(-x)*exp(exp(x))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			builder, gamma := sscPipelineBuild(t, tc.src)
			o, err := OrientExponentialGenerators(builder.Field, gamma)
			if err != nil {
				t.Fatalf("OrientExponentialGenerators: %v", err)
			}
			if len(o.Flipped) != 0 {
				t.Fatalf("nothing should be flipped for %s, got %v", tc.src, o.Flipped)
			}
			if o.Field != builder.Field {
				t.Fatal("an unflipped tower must be returned unchanged")
			}
		})
	}
}

// wflm.10 at the procedure level, on the pipeline's own generators (t1 = exp(x), exp(-x) written
// as 1/t1). Before re-orientation every power ended in ErrSquareShiftRationalCase.
func TestDecideErfElementaryPipelineGeneratorOrientation(t *testing.T) {
	for _, tc := range []struct {
		src, wantErf string
	}{
		{"exp(-x)*exp(-exp(-2*x))", "erf(exp(-x))"},
		{"exp(-2*x)*exp(-exp(-4*x))", "erf(exp(-2*x))"},
		{"exp(-3*x)*exp(-exp(-6*x))", "erf(exp(-3*x))"},
		{"exp(-exp(-2*x)-x)", "erf(exp(-x))"},
		// Needs 59pu too at the CLI level (Hermite used to error first); asserted there below.
		{"exp(-x)*exp(-4*exp(-2*x))", "erf(2*exp(-x))"},
		{"exp(-2*x)*exp(-exp(-2*x))", ""},
	} {
		t.Run(tc.src, func(t *testing.T) {
			builder, gamma := sscPipelineBuild(t, tc.src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary: %v", err)
			}
			if !dec.Decided || !dec.HasAntiderivative {
				t.Fatalf("%q must be decided positively; got %+v", tc.src, dec)
			}
			// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
			if VerifyByDifferentiation(tc.src, dec.Answer, "x").Refuted() {
				t.Fatalf("answer %q does not differentiate to %q", dec.Answer, tc.src)
			}
			if tc.wantErf == "" {
				if strings.Contains(dec.Answer, "erf") {
					t.Fatalf("%q is elementary; the answer %q must not carry erf", tc.src, dec.Answer)
				}
				return
			}
			if !strings.Contains(dec.Answer, tc.wantErf) {
				t.Fatalf("answer %q should contain %q", dec.Answer, tc.wantErf)
			}
		})
	}
}

// wflm.13: the false negative. (1+x) exp(x + x e^x) = (exp(x e^x))', but the power equation's only
// solution has a negative power of the generator, which the k[t]-only search reported as absent --
// with an exhaustive candidate search, so as a DECIDED "no". Variations push the negative power
// deeper and change the polynomial part.
func TestDecideErfElementaryWflm13Family(t *testing.T) {
	for _, src := range []string{
		"(1+x)*exp(x+x*exp(x))",
		"2*(1+x)*exp(x+x*exp(x))",
		"(1+2*x)*exp(2*x+x*exp(2*x))",
		"(2*x+x^2)*exp(x+x^2*exp(x))",
	} {
		t.Run(src, func(t *testing.T) {
			builder, gamma := sscBuildGamma(t, src)
			dec, err := DecideErfElementary(gamma, builder.Field)
			if err != nil {
				t.Fatalf("DecideErfElementary: %v", err)
			}
			if dec.Decided && !dec.HasAntiderivative {
				t.Fatalf("FALSE NEGATIVE: %q is elementary but was decided to have no antiderivative", src)
			}
			if !dec.Decided || !dec.HasAntiderivative {
				t.Fatalf("%q must be decided positively; got %+v", src, dec)
			}
			if strings.Contains(dec.Answer, "erf") {
				t.Fatalf("%q is elementary; the answer %q must not carry erf", src, dec.Answer)
			}
			// A decisive refutation fails the test. This used to be `== nil`, which can never fail (Ferratica-m3xp8).
			if VerifyByDifferentiation(src, dec.Answer, "x").Refuted() {
				t.Fatalf("answer %q does not differentiate to %q", dec.Answer, src)
			}
		})
	}
}

// wflm.10 through the CLI's own entry point: u = exp(-k x), which the pipeline presents as a
// negative power of exp(x).
func TestIntegrateStringNegativeOrientationErfFamily(t *testing.T) {
	for _, tc := range []struct {
		integrand, wantErf string
	}{
		{"exp(-x)*exp(-exp(-2*x))", "erf(exp(-x))"},
		{"exp(-2*x)*exp(-exp(-4*x))", "erf(exp(-2*x))"},
		{"exp(-3*x)*exp(-exp(-6*x))", "erf(exp(-3*x))"},
		{"exp(-exp(-2*x)-x)", "erf(exp(-x))"},
		{"3*exp(-x)*exp(-exp(-2*x))", "erf(exp(-x))"},
		// Orientation (wflm.10) AND the special-denominator step (59pu): the builder writes
		// exp(-4*exp(-2*x)) as a negative power of exp(exp(-2*x)), whose Laurent part used to
		// reach Hermite reduction and error.
		{"exp(-x)*exp(-4*exp(-2*x))", "erf(2*exp(-x))"},
		{"exp(-2*x)*exp(-9*exp(-4*x))", "erf(3*exp(-2*x))"},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			got := sscAssertIntegral(t, tc.integrand, tc.wantErf)
			if !strings.Contains(got, "sqrt(pi)") {
				t.Fatalf("answer %q should carry the sqrt(pi) normalisation", got)
			}
		})
	}

	// An elementary member must not acquire an erf term.
	t.Run("exp(-2*x)*exp(-exp(-2*x))", func(t *testing.T) {
		got := sscAssertIntegral(t, "exp(-2*x)*exp(-exp(-2*x))", "")
		if strings.Contains(got, "erf") {
			t.Fatalf("answer %q must not carry erf", got)
		}
	})

	// int exp(-e^{-2x}) dx = -Ei(-e^{-2x})/2 is not erf-elementary, so the procedure must not
	// answer it positively. Checked at the procedure level: the CLI spends ~27 s in earlier
	// stages on this input (pre-existing, same at HEAD), which the gate should not carry.
	t.Run("exp(-exp(-2*x))", func(t *testing.T) {
		builder, gamma := sscPipelineBuild(t, "exp(-exp(-2*x))")
		dec, err := DecideErfElementary(gamma, builder.Field)
		if err != nil {
			t.Fatalf("DecideErfElementary: %v", err)
		}
		if dec.HasAntiderivative {
			t.Fatalf("exp(-exp(-2*x)) has no erf-elementary antiderivative, got %q", dec.Answer)
		}
	})
}
