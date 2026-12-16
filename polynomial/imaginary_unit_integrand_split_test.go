package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-sat8k: Galois descent over the imaginary unit (imaginary_unit_integrand_split.go).

func satPow(p *PolyMV, n int) *PolyMV {
	out := polyOne
	for k := 0; k < n; k++ {
		out = out.Mul(p)
	}
	return out
}

func satInt(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }

// satTargetIntegrand is 2(x+i)^2/((x-i)^6 a^4 d) * y, the core input of the RUBI sec^(7/2) row.
func satTargetIntegrand() (num, den *PolyOverField, whole *RationalFunc) {
	x, i, a, d := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a"), NewPolyVar("d")
	n := satInt(2).Mul(satPow(x.Add(i), 2))
	dn := satPow(x.Sub(i), 6).Mul(satPow(a, 4)).Mul(d)
	num = NewPolyOverFieldMonomial("y", NewRationalFunc(n, polyOne), 1)
	den = NewPolyOverFieldConst(NewRationalFunc(dn, polyOne))
	whole = NewRationalFunc(n.Mul(NewPolyVar("y")), dn)
	return
}

func satEqual(t *testing.T, a, b *RationalFunc, what string) {
	t.Helper()
	if !a.Num.Mul(b.Den).Sub(b.Num.Mul(a.Den)).IsZero() {
		t.Errorf("%s: %v != %v", what, a, b)
	}
}

func TestSplitIntegrandOverImaginaryUnitTarget(t *testing.T) {
	field := klwpdImaginaryField(t)
	num, den, whole := satTargetIntegrand()
	s, ok := SplitIntegrandOverImaginaryUnit(num, den, "y", "x", field)
	if !ok {
		t.Fatal("the target integrand must split")
	}
	re, err := polyOverFieldFracToRationalFuncMultivariate(s.RealNum, s.RealDen)
	if err != nil {
		t.Fatal(err)
	}
	im, err := polyOverFieldFracToRationalFuncMultivariate(s.ImagNum, s.ImagDen)
	if err != nil {
		t.Fatal(err)
	}
	x, a, d, y := NewPolyVar("x"), NewPolyVar("a"), NewPolyVar("d"), NewPolyVar("y")
	// Re = (2x^8 - 56x^6 + 140x^4 - 56x^2 + 2) y / ((x^2+1)^6 d a^4)
	poly := satInt(2).Mul(satPow(x, 8)).Sub(satInt(56).Mul(satPow(x, 6))).Add(satInt(140).Mul(satPow(x, 4))).
		Sub(satInt(56).Mul(satPow(x, 2))).Add(satInt(2))
	want := NewRationalFunc(poly.Mul(y), satPow(satPow(x, 2).Add(polyOne), 6).Mul(d).Mul(satPow(a, 4)))
	satEqual(t, re, want, "real part")
	for _, r := range []*RationalFunc{re, im} {
		if polyHasVariable(r.Num, "i") || polyHasVariable(r.Den, "i") {
			t.Errorf("part %v still mentions i", r)
		}
	}
	unitForm := re.Add(im.Mul(s.Unit))
	if err := certifyEqualOverConstantField(unitForm, whole, field); err != nil {
		t.Errorf("Re + i*Im - f is not 0 modulo i^2+1: %v", err)
	}
	if im.IsZero() {
		t.Errorf("the imaginary part of the target is nonzero")
	}
}

func TestSplitIntegrandOverImaginaryUnitDeclines(t *testing.T) {
	field := klwpdImaginaryField(t)
	num, den, _ := satTargetIntegrand()
	x := NewPolyVar("x")
	t.Run("extra algebraic constant", func(t *testing.T) {
		f2 := klwpdImaginaryField(t)
		s := NewPolyVar("s")
		if err := f2.AddAlgebraicConstant(s.Mul(s).Sub(satInt(2)), "s", 0); err != nil {
			t.Fatal(err)
		}
		if _, ok := SplitIntegrandOverImaginaryUnit(num, den, "y", "x", f2); ok {
			t.Error("a field with a second algebraic constant must decline")
		}
	})
	t.Run("y-dependent denominator", func(t *testing.T) {
		d := NewPolyOverFieldMonomial("y", NewRationalOne(), 1).Add(NewPolyOverFieldConst(NewRationalOne()))
		if _, ok := SplitIntegrandOverImaginaryUnit(num, d, "y", "x", field); ok {
			t.Error("a denominator y+1 must decline")
		}
	})
	t.Run("integrand without i", func(t *testing.T) {
		n := NewPolyOverFieldMonomial("y", NewRationalFunc(x, polyOne), 1)
		dn := NewPolyOverFieldConst(NewRationalFunc(x.Add(polyOne), polyOne))
		if _, ok := SplitIntegrandOverImaginaryUnit(n, dn, "y", "x", field); ok {
			t.Error("an i-free integrand must decline")
		}
	})
	t.Run("no constant field", func(t *testing.T) {
		if _, ok := SplitIntegrandOverImaginaryUnit(num, den, "y", "x", NewDifferentialField("x")); ok {
			t.Error("a field without i must decline")
		}
	})
	t.Run("undefined over K", func(t *testing.T) {
		// 1/(1+i*... ) with denominator 1 - i*i... : (x)/(1+i^2) is 0 in the denominator over K.
		i := NewPolyVar("i")
		n := NewPolyOverFieldMonomial("y", NewRationalFunc(x.Mul(i), polyOne), 1)
		dn := NewPolyOverFieldConst(NewRationalFunc(polyOne.Add(i.Mul(i)), polyOne))
		if _, ok := SplitIntegrandOverImaginaryUnit(n, dn, "y", "x", field); ok {
			t.Error("a denominator that vanishes modulo i^2+1 must decline")
		}
	})
}

func satLogPart(arg string) LogPart {
	z := NewPolyOverFieldVar("z")
	return LogPart{
		CoeffPoly: z.Mul(z).Sub(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1)))),
		ArgPoly:   NewPolyOverFieldVar(arg).Add(NewPolyOverFieldConst(NewRationalOne())),
	}
}

func satElementary(arg string, rational bool) *IntegrationResult {
	r := &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(NewRationalOne()),
		LogParts:        []LogPart{satLogPart(arg)},
		IsElementary:    true,
	}
	if rational {
		r.RationalPartNum = NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne))
	}
	return r
}

func TestCombineImaginaryUnitParts(t *testing.T) {
	unit := NewRationalFunc(NewPolyVar("i"), polyOne)
	t.Run("both elementary", func(t *testing.T) {
		re, im := satElementary("t", false), satElementary("w", true)
		got, ok := CombineImaginaryUnitParts(re, im, unit)
		if !ok || !got.IsElementary || got.NonElementaryReason != "" {
			t.Fatalf("want an elementary result, got ok=%v %+v", ok, got)
		}
		if len(got.LogParts) != 2 {
			t.Fatalf("want 2 log parts, got %d", len(got.LogParts))
		}
		var scaled *LogPart
		for k := range got.LogParts {
			if got.LogParts[k].RootCoeffPoly != nil {
				scaled = &got.LogParts[k]
			}
		}
		if scaled == nil {
			t.Fatal("the imaginary log part must carry RootCoeffPoly = i*z")
		}
		wantRoot := NewPolyOverFieldVar("z").Mul(NewPolyOverFieldConst(unit))
		if !scaled.RootCoeffPoly.Sub(wantRoot).IsZero() {
			t.Errorf("RootCoeffPoly = %v, want i*z", scaled.RootCoeffPoly)
		}
		if im.LogParts[0].RootCoeffPoly != nil || len(im.LogParts) != 1 {
			t.Error("the input result was mutated")
		}
		rn, err := polyOverFieldFracToRationalFuncMultivariate(got.RationalPartNum, got.RationalPartDen)
		if err != nil {
			t.Fatal(err)
		}
		satEqual(t, rn, NewRationalFunc(NewPolyVar("x").Mul(NewPolyVar("i")), polyOne), "rational part")
	})
	t.Run("only imaginary part present", func(t *testing.T) {
		got, ok := CombineImaginaryUnitParts(nil, satElementary("w", false), unit)
		if !ok || !got.IsElementary || len(got.LogParts) != 1 || got.LogParts[0].RootCoeffPoly == nil {
			t.Fatalf("got ok=%v %+v", ok, got)
		}
	})
	t.Run("one proved, one declined", func(t *testing.T) {
		proved := &IntegrationResult{IsElementary: false, NonElementaryReason: "first-kind obstruction",
			NonElementarySemantics: IntegrationSemanticProvedNonElementary,
			NonElementaryPart:      NewRationalFunc(NewPolyVar("x"), polyOne)}
		declined := &IntegrationResult{IsElementary: false}
		got, ok := CombineImaginaryUnitParts(declined, proved, unit)
		if !ok || got.IsElementary || got.NonElementaryReason == "" {
			t.Fatalf("want a proved non-elementary result, got ok=%v %+v", ok, got)
		}
		if got.NonElementarySemantics != IntegrationSemanticProvedNonElementary {
			t.Errorf("semantics = %q", got.NonElementarySemantics)
		}
	})
	t.Run("a proved part without remainder drops the partial remainder", func(t *testing.T) {
		// The core's proofs carry no NonElementaryPart; the declined part carries its whole
		// integrand. Keeping only the latter would misstate f = g' + logs' + remainder.
		proved := &IntegrationResult{IsElementary: false, NonElementaryReason: "second-kind obstruction"}
		declined := &IntegrationResult{IsElementary: false, NonElementaryPart: NewRationalFunc(NewPolyVar("x"), polyOne)}
		got, ok := CombineImaginaryUnitParts(proved, declined, unit)
		if !ok || got.IsElementary || got.NonElementaryReason == "" {
			t.Fatalf("want a proved non-elementary result, got ok=%v %+v", ok, got)
		}
		if got.NonElementaryPart != nil {
			t.Fatalf("partial remainder kept: %v", got.NonElementaryPart)
		}
	})
	t.Run("both declined is not decisive", func(t *testing.T) {
		d := &IntegrationResult{IsElementary: false}
		if got, ok := CombineImaginaryUnitParts(d, d, unit); ok || got != nil {
			t.Error("two declines must not be decisive")
		}
	})
	t.Run("one elementary one declined is not decisive", func(t *testing.T) {
		if _, ok := CombineImaginaryUnitParts(satElementary("t", false), &IntegrationResult{}, unit); ok {
			t.Error("an elementary part with a declined part must not be decisive")
		}
	})
	t.Run("algebraic coefficient declines", func(t *testing.T) {
		im := satElementary("w", false)
		im.LogParts[0].AlgebraicCoeff = &AlgebraicNumber{}
		if _, ok := CombineImaginaryUnitParts(nil, im, unit); ok {
			t.Error("a LogPart with AlgebraicCoeff must decline")
		}
	})
}
