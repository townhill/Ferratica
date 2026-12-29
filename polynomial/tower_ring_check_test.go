package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-zm7jq: the exact check of an answer on a tower with radicals and transcendental
// generators.

func mixedRingFraction(t *testing.T, fb *FieldBuilder, src string) (num, den *PolyOverField) {
	t.Helper()
	r := rjcsr3RF(t, fb, src)
	top := fb.Field.GetTopVariable()
	return convertPolyMVToPolyOverField(r.Num, top), convertPolyMVToPolyOverField(r.Den, top)
}

func mixedRingDerivative(t *testing.T, fb *FieldBuilder, answer mixedRingAnswer) *RationalFunc {
	t.Helper()
	D := fb.Field.DerivOp
	sum := D.DerivRationalFunc(rjcsr3RF(t, fb, answer.rational))
	for _, l := range answer.logs {
		v := rjcsr3RF(t, fb, l[1])
		sum = sum.Add(rjcsr3RF(t, fb, l[0]).Mul(D.DerivRationalFunc(v)).Div(v))
	}
	for _, a := range answer.arctans {
		w := rjcsr3RF(t, fb, a[1])
		sum = sum.Add(rjcsr3RF(t, fb, a[0]).Mul(D.DerivRationalFunc(w)).Div(rationalOne.Add(w.Mul(w))))
	}
	return sum.Simplify()
}

// rational + sum c*log(v) + sum c*arctan(w)
type mixedRingAnswer struct {
	rational      string
	logs, arctans [][2]string
}

func (a mixedRingAnswer) result(t *testing.T, fb *FieldBuilder) *IntegrationResult {
	t.Helper()
	num, den := mixedRingFraction(t, fb, a.rational)
	res := &IntegrationResult{RationalPartNum: num, RationalPartDen: den, IsElementary: true}
	for i, l := range a.logs {
		c, v := rjcsr3RF(t, fb, l[0]), rjcsr3RF(t, fb, l[1])
		if i%2 == 0 {
			res.LogParts = append(res.LogParts, LogPart{CoeffPoly: NewPolyOverFieldConst(c), ArgPoly: NewPolyOverFieldConst(v)})
		} else {
			res.RealLogParts = append(res.RealLogParts, &RealLogTerm{Coeff: c, Arg: v})
		}
	}
	for _, w := range a.arctans {
		res.ArctanParts = append(res.ArctanParts, &RealLogTerm{Coeff: rjcsr3RF(t, fb, w[0]), Arg: rjcsr3RF(t, fb, w[1]), IsArctan: true})
	}
	return res
}

func TestMixedTowerRingCheckCertifiesExactlyTheAntiderivatives(t *testing.T) {
	answers := []mixedRingAnswer{
		{rational: "s*t"},
		{rational: "s*t/(x+s)"},
		{rational: "x*t^2", logs: [][2]string{{"3", "2+s*t"}}},
		{rational: "1/(t+s)", logs: [][2]string{{"1/2", "x+t"}, {"-5", "s+3"}}},
		{rational: "0", arctans: [][2]string{{"2", "s*t"}}},
		{rational: "s", logs: [][2]string{{"1", "t+x"}}, arctans: [][2]string{{"-1", "s+t"}}},
	}
	for _, tower := range functionRelationTowers {
		fb := functionRelationField(t, tower)
		for i, answer := range answers {
			res := answer.result(t, fb)
			f := mixedRingDerivative(t, fb, answer)
			top := fb.Field.GetTopVariable()
			num, den := convertPolyMVToPolyOverField(f.Num, top), convertPolyMVToPolyOverField(f.Den, top)
			ver, why := verifyInMixedTower(res, num, den, fb.Field)
			if ver == nil || !ver.Certifies() {
				t.Errorf("%s, answer %d: not certified: %s", tower.name, i, why)
			}
			// The answer is not an antiderivative of the integrand plus a nonzero element.
			for _, wrong := range []string{"1", "s", "1/x", "t"} {
				g := f.Add(rjcsr3RF(t, fb, wrong)).Simplify()
				num, den := convertPolyMVToPolyOverField(g.Num, top), convertPolyMVToPolyOverField(g.Den, top)
				if ver, _ := verifyInMixedTower(res, num, den, fb.Field); ver != nil {
					t.Errorf("%s, answer %d: certified for the integrand plus %s", tower.name, i, wrong)
				}
			}
		}
	}
}

// The comparison is made modulo the relation of the radical: s^2 and x^2+1 are one element.
func TestMixedTowerRingCheckReducesModuloTheRadical(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0]) // s^2 = x^2+1, t = log(x)
	res := mixedRingAnswer{rational: "x*t"}.result(t, fb)
	num, den := mixedRingFraction(t, fb, "(t+1)*s^2/(x^2+1)")
	if ver, why := verifyInMixedTower(res, num, den, fb.Field); ver == nil {
		t.Errorf("s^2/(x^2+1) = 1 was not used: %s", why)
	}
	num, den = mixedRingFraction(t, fb, "(t+1)*s/(x^2+1)")
	if ver, _ := verifyInMixedTower(res, num, den, fb.Field); ver != nil {
		t.Error("s/(x^2+1) was read as 1")
	}
}

func TestMixedTowerRingCheckDeclines(t *testing.T) {
	exp := functionRelationField(t, functionRelationTowers[1])
	good := mixedRingAnswer{rational: "s*t"}
	f := mixedRingDerivative(t, exp, good)
	num, den := convertPolyMVToPolyOverField(f.Num, "t"), convertPolyMVToPolyOverField(f.Den, "t")

	rootSum := good.result(t, exp)
	rootSum.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldMonomial("z", rationalOne, 3).Sub(NewPolyOverFieldConst(rationalOne)), ArgPoly: NewPolyOverFieldConst(rjcsr3RF(t, exp, "x"))}}
	varying := good.result(t, exp)
	varying.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldConst(rjcsr3RF(t, exp, "x")), ArgPoly: NewPolyOverFieldConst(rjcsr3RF(t, exp, "x"))}}
	open := good.result(t, exp)
	open.IsElementary = false
	for name, res := range map[string]*IntegrationResult{"a root sum over a cubic": rootSum, "a coefficient that varies": varying, "a result that is not elementary": open, "no result": nil} {
		if ver, why := verifyInMixedTower(res, num, den, exp.Field); ver != nil || why == "" {
			t.Errorf("%s: certified=%v, reason %q", name, ver != nil, why)
		}
	}

	algebraicOnly := NewFieldBuilder("x")
	if err := algebraicOnly.Field.AddAlgebraicExtension(NewPolyOverFieldMonomial("s", rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, algebraicOnly, "x"))), "s"); err != nil {
		t.Fatal(err)
	}
	if _, why := newMixedTowerRingCheck(algebraicOnly.Field, true); !strings.Contains(why, "does not mix") {
		t.Errorf("a purely algebraic tower: %q", why)
	}
}

// With y1^2 = x and y2^2 = x the product (y1-y2)*(y1+y2) is zero, so neither factor is a unit and nothing
// divided by one of them is certified.
func TestMixedTowerRingCheckRefusesAZeroDivisorDenominator(t *testing.T) {
	fb := NewFieldBuilder("x")
	for _, g := range []string{"y1", "y2"} {
		m := NewPolyOverFieldMonomial(g, rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, "x")))
		if err := fb.Field.AddAlgebraicExtension(m, g); err != nil {
			t.Fatal(err)
		}
	}
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
		t.Fatal(err)
	}
	check, why := newMixedTowerRingCheck(fb.Field, false)
	if why != "" {
		t.Fatalf("no ring: %s", why)
	}
	for src, unit := range map[string]bool{"y1-y2": false, "y1+y2": false, "y1": true, "y1+t": true, "y1-2*y2": true} {
		if got := check.isUnit(rjcsr3RF(t, fb, src).Num); got != unit {
			t.Errorf("isUnit(%s) = %v", src, got)
		}
	}
	res := mixedRingAnswer{rational: "t/(y1-y2)"}.result(t, fb)
	f := mixedRingDerivative(t, fb, mixedRingAnswer{rational: "t/(y1-y2)"})
	if ver, _ := verifyInMixedTower(res, convertPolyMVToPolyOverField(f.Num, "t"), convertPolyMVToPolyOverField(f.Den, "t"), fb.Field); ver != nil {
		t.Error("an answer divided by a zero divisor was certified")
	}
}

// A constant that may depend on another one, such as log(4) = 2*log(2), is not an indeterminate: a
// denominator that is a nonzero polynomial in it could vanish.
func TestMixedTowerRingCheckAdmitsOnlyFreeConstants(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	field := fb.Field
	field.FreeParameters = NewParameterRegistry("a")
	field.FreeParameters.noteBuilderConstant("c1")
	field.FreeParameters.noteBuilderConstant("c2")
	for src, want := range map[string]bool{"a+x": true, "x+t*s": true, "c1+x": false, "c1+c2*x": false, "w+x": false} {
		if got := fieldAccountsForSymbols(field, parseForRing(t, src)); got != want {
			t.Errorf("fieldAccountsForSymbols(%s) = %v", src, got)
		}
	}
}

// parseForRing reads a polynomial whose symbols are not declared in any field.
func parseForRing(t *testing.T, src string) *PolyMV {
	t.Helper()
	return rjcsr3RF(t, NewFieldBuilder("x"), src).Num
}

// The formatter prints a real term by the list it is in, and a "hyperbolic:" TrigArg in place of the whole
// result. A result that would be printed as another function than the one checked is refused.
func TestMixedTowerRingCheckRefusesAResultPrintedAsAnotherFunction(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	logarithm := mixedRingAnswer{rational: "0", logs: [][2]string{{"1", "x+s*t+2"}}}
	arctangent := mixedRingAnswer{rational: "0", arctans: [][2]string{{"1", "x+s*t+2"}}}
	v := rjcsr3RF(t, fb, "x+s*t+2")
	for name, c := range map[string]struct {
		answer mixedRingAnswer
		change func(res *IntegrationResult)
	}{
		"a logarithm among the arctangents": {logarithm, func(res *IntegrationResult) {
			res.LogParts, res.ArctanParts = nil, []*RealLogTerm{{Coeff: rationalOne, Arg: v}}
		}},
		"an arctangent among the logarithms": {arctangent, func(res *IntegrationResult) {
			res.RealLogParts, res.ArctanParts = res.ArctanParts, nil
		}},
		"a printed text": {logarithm, func(res *IntegrationResult) { res.TrigArg = "hyperbolic:cosh(x)" }},
	} {
		f := mixedRingDerivative(t, fb, c.answer)
		top := fb.Field.GetTopVariable()
		num, den := convertPolyMVToPolyOverField(f.Num, top), convertPolyMVToPolyOverField(f.Den, top)
		res := c.answer.result(t, fb)
		if ver, why := verifyInMixedTower(res, num, den, fb.Field); ver == nil {
			t.Fatalf("%s: the unchanged result is not certified: %s", name, why)
		}
		c.change(res)
		if ver, _ := verifyInMixedTower(res, num, den, fb.Field); ver != nil {
			t.Errorf("%s: certified, printed as %s", name, FormatIntegrationResult(res, "x"))
		}
	}
}
