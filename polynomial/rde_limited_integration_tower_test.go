package polynomial

import (
	"testing"
)

// limitedTower builds Q(x)(s)(t) with s = log(x), and t = log(s) or exp(x) above it, and the coefficient
// field Q(x)(s) below t.
func limitedTower(t *testing.T, above string) (*FieldBuilder, *rdeCoeffField) {
	t.Helper()
	fb := NewFieldBuilder("x")
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "s"); err != nil {
		t.Fatal(err)
	}
	var err error
	if above == "log" {
		err = fb.Field.AddLogExtension(rjcsr3RF(t, fb, "s"), "t")
	} else {
		err = fb.Field.AddExpExtension(rjcsr3RF(t, fb, "x"), "t")
	}
	if err != nil {
		t.Fatal(err)
	}
	k, _, err := newRDECoeffField(fb.Field.DerivOp, fb.Field, "t", 0)
	if err != nil {
		t.Fatal(err)
	}
	return fb, k
}

// Ferratica-zm7jq. Dv + sum c_i*eta_i = f in Q(x)(log x) with eta = D(log(log x)) = 1/(x*log(x)):
// the question the primitive case asks of the field below. It used to be declined.
func TestLimitedIntegrationInATowerSolvesPlantedEquations(t *testing.T) {
	fb, k := limitedTower(t, "log")
	eta := fb.Field.DerivOp.VarDeriv["t"]
	for _, v := range []string{"0", "x", "s", "x*s", "s^2/x", "1/s", "x/(s+x)", "1/(s^2+1)", "(x+1)/(x*s-1)"} {
		for _, c := range []string{"0", "1", "-3/2"} {
			planted, constant := rjcsr3RF(t, fb, v), rjcsr3RF(t, fb, c)
			f := fb.Field.DerivOp.DerivRationalFunc(planted).Add(constant.Mul(eta)).Simplify()
			if f.IsZero() {
				continue
			}
			got, cs, decision, err := k.limitedIntegrateMulti(f, []*RationalFunc{eta})
			if err != nil || decision != rdeSolved || len(cs) != 1 {
				t.Errorf("v = %s, c = %s: decision %v, error %v", v, c, decision, err)
				continue
			}
			if !cs[0].Sub(constant).Simplify().IsZero() {
				t.Errorf("v = %s, c = %s: got the constant %s", v, c, cs[0])
			}
			residual := fb.Field.DerivOp.DerivRationalFunc(got).Add(cs[0].Mul(eta)).Sub(f).Simplify()
			if !residual.IsZero() {
				t.Errorf("v = %s, c = %s: %s does not solve the equation", v, c, got)
			}
		}
	}
}

// The derivatives below have no antiderivative of the form v + c*log(log(x)) with v in Q(x)(log x):
// their integrals need li(x), log(x+1), log(log(x)+1) or erfi.
func TestLimitedIntegrationInATowerProvesNoSolution(t *testing.T) {
	fb, k := limitedTower(t, "log")
	eta := fb.Field.DerivOp.VarDeriv["t"]
	for _, f := range []string{"1/s", "1/s+1/(x*s)", "1/(x+1)", "1/(x*(s+1))", "s/(x+1)", "x/s^2"} {
		got, _, decision, err := k.limitedIntegrateMulti(rjcsr3RF(t, fb, f), []*RationalFunc{eta})
		if err != nil || decision != rdeDecidedNoSolution {
			t.Errorf("%s: decision %v, solution %v, error %v", f, decision, got, err)
		}
	}
}
