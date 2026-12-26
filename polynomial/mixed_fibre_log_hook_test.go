package polynomial

import "testing"

// guardedFibreTower is y^3 = x^3 + exp(s) over s² = x²+1: degree 6, behind the compositum hang guard.
func guardedFibreTower(t *testing.T) (*DifferentialField, *Extension) {
	t.Helper()
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	field := NewDifferentialField("x")
	root := func(name string, n int, radicand *RationalFunc) {
		P := NewPolyOverFieldMonomial(name, NewRationalOne(), n).Sub(NewPolyOverFieldConst(radicand))
		if err := field.AddAlgebraicExtension(P, name); err != nil {
			t.Fatal(err)
		}
	}
	root("s", 2, x.Mul(x).Add(NewRationalOne()))
	if err := field.AddExpExtension(NewRationalFunc(NewPolyVar("s"), polyOne), "t"); err != nil {
		t.Fatal(err)
	}
	root("y", 3, x.Mul(x).Mul(x).Add(NewRationalFunc(NewPolyVar("t"), polyOne)))
	if _, _, tooLarge := compositumRadicalModelTooLarge(field); !tooLarge {
		t.Fatal("the guard no longer stops this field, so the test shows nothing")
	}
	return field, field.GetExtension("y")
}

func TestFibreLogsAheadOfHangGuardAcceptOnlyCertifiedAnswers(t *testing.T) {
	previous := getMixedFibreLogIntegrator()
	t.Cleanup(func() { RegisterMixedFibreLogIntegrator(previous) })
	field, ext := guardedFibreTower(t)
	one := NewPolyOverFieldConst(NewRationalOne())
	for _, tc := range []struct {
		name    string
		result  *IntegrationResult
		handled bool
		want    bool
	}{
		{"certified", &IntegrationResult{IsElementary: true, CertifiedInFunctionField: true}, true, true},
		{"uncertified", &IntegrationResult{IsElementary: true}, true, false},
		{"a negative result", &IntegrationResult{NonElementaryReason: "x"}, true, false},
		{"declined", nil, false, false},
	} {
		calledOver := ""
		RegisterMixedFibreLogIntegrator(func(_, _, _ *PolyOverField, theta, _ string, _ *DiffOperator, _ *DifferentialField, _ Tracer) (*IntegrationResult, bool) {
			calledOver = theta
			return tc.result, tc.handled
		})
		if _, ok := decideFibreLogsAheadOfHangGuard(one, one, ext, field, NoOpTracer{}); ok != tc.want || calledOver != "t" {
			t.Errorf("%s: handled = %v over %q, want %v over t", tc.name, ok, calledOver, tc.want)
		}
	}
	RegisterMixedFibreLogIntegrator(nil)
	if _, ok := decideFibreLogsAheadOfHangGuard(one, one, ext, field, NoOpTracer{}); ok {
		t.Error("handled without an integrator")
	}
}

func TestRadicalTowerIsCertifiedField(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	x2 := x.Mul(x)
	for _, tc := range []struct {
		name      string
		radicands []*RationalFunc
		want      bool
	}{
		{"one square root", []*RationalFunc{x2.Add(rationalOne)}, true},
		{"a square", []*RationalFunc{x2}, false},
		{"independent", []*RationalFunc{x, x.Add(rationalOne)}, true},
		{"dependent", []*RationalFunc{x, x2.Mul(x)}, false},
		{"parameter", []*RationalFunc{x.Add(NewRationalFunc(NewPolyVar("a"), polyOne))}, false},
	} {
		field := NewDifferentialField("x")
		for i, r := range tc.radicands {
			name := string(rune('s' + i))
			P := NewPolyOverFieldMonomial(name, NewRationalOne(), 2).Sub(NewPolyOverFieldConst(r))
			if err := field.AddAlgebraicExtension(P, name); err != nil {
				t.Fatal(err)
			}
		}
		if got := RadicalTowerIsCertifiedField(field); got != tc.want {
			t.Errorf("%s: %v, want %v", tc.name, got, tc.want)
		}
	}
}
