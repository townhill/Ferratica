package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestDetectOnePlusT2Power(t *testing.T) {
	den := onePlusT2Power("t", 3)
	if n, scalar, ok := DetectOnePlusT2Power(den, "t"); !ok || n != 3 || !scalar.IsOne() {
		t.Fatalf("DetectOnePlusT2Power failed on monic: ok=%v n=%d scalar=%v", ok, n, scalar)
	}

	scalar := NewRationalConst(big.NewRat(5, 1))
	scaled := den.Mul(NewPolyOverFieldConst(scalar))
	n, sc, ok := DetectOnePlusT2Power(scaled, "t")
	if !ok || n != 3 {
		t.Fatalf("DetectOnePlusT2Power failed on scaled: ok=%v n=%d", ok, n)
	}
	if sc == nil || !rationalFuncEqual(sc, scalar) {
		t.Fatalf("expected scalar %s, got %v", scalar.String(), sc)
	}
}

func TestMonomialToTrig(t *testing.T) {
	// m=0, N=1: 1/(1+t^2) -> 1/2 + 1/2*cos(x)
	te := MonomialToTrig(0, 1)
	if te == nil {
		t.Fatal("MonomialToTrig returned nil")
	}
	got := te.String("x")
	if got != "1/2 + 1/2*cos(x)" && got != "1/2*cos(x) + 1/2" {
		t.Fatalf("unexpected string for m=0,N=1: %s", got)
	}

	// m=1, N=1: t/(1+t^2) -> 1/2*sin(x)
	te = MonomialToTrig(1, 1)
	if te == nil {
		t.Fatal("MonomialToTrig returned nil")
	}
	if got = te.String("x"); got != "1/2*sin(x)" {
		t.Fatalf("unexpected string for m=1,N=1: %s", got)
	}
}

func TestWeierstrassToTrig(t *testing.T) {
	// (t^5 - t)/(1+t^2)^3 should map to -sin(2x)/4
	tVar := "t"
	num := NewPolyOverFieldMonomial(tVar, rationalOne, 5).
		Sub(NewPolyOverFieldMonomial(tVar, rationalOne, 1))
	den := onePlusT2Power(tVar, 3)

	te, ok := WeierstrassToTrig(num, den, tVar, "x")
	if !ok || te == nil {
		t.Fatalf("WeierstrassToTrig failed: ok=%v expr=%v", ok, te)
	}
	got := te.String("x")
	if got != "(-1/2)*sin(x)*cos(x)" && got != "(-1/2)*cos(x)*sin(x)" {
		t.Fatalf("unexpected trig string: %s", got)
	}
}

func TestWeierstrassToTrigWithXCoeff(t *testing.T) {
	tVar := "t"
	xVar := "x"
	xRF := NewRationalFunc(NewPolyVar(xVar), polyOne)
	num := NewPolyOverFieldMonomial(tVar, xRF.Mul(NewRationalConst(big.NewRat(2, 1))), 1)
	den := onePlusT2Power(tVar, 1)

	te, ok := WeierstrassToTrig(num, den, tVar, xVar)
	if !ok || te == nil {
		t.Fatalf("WeierstrassToTrig with x coeff failed: ok=%v expr=%v", ok, te)
	}
	if got := te.String(xVar); got != "x*sin(x)" && got != "sin(x)*x" {
		t.Fatalf("unexpected trig string: %s", got)
	}
}

func TestSinPowers_Differentiation(t *testing.T) {
	res, err := IntegrateString("sin(x)^2", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	normalized := strings.ReplaceAll(res, " ", "")
	valid := []string{
		"(-1/2)*sin(x)*cos(x)+x/2",
		"x/2+(-1/2)*sin(x)*cos(x)",
		"(-1/4)*sin(2*x)+x/2",
		"x/2+(-1/4)*sin(2*x)",
		"(1/2)*x+(-1/4)*sin(2*x)",
		"(-1/4)*sin(2*x)+(1/2)*x",
		"(-1/2)*(sin(x)*cos(x))+(1/2)*(x)",
		"(1/2)*(x)+(-1/2)*(sin(x)*cos(x))",
		"-(1/2)*(sin(x)*cos(x))+(1/2)*(x)",
		"(1/2)*(x)-(1/2)*(sin(x)*cos(x))",
		// New forms with expanded Weierstrass notation
		"(-1/2)*sin(2*((1/2)*x))*cos(2*((1/2)*x))+x/2",
		"x/2+(-1/2)*sin(2*((1/2)*x))*cos(2*((1/2)*x))",
		// arctan(tan((1/2)*x)) is equivalent to x/2
		"(-1/2)*sin(x)*cos(x)+arctan(tan((1/2)*x))",
		"arctan(tan((1/2)*x))+(-1/2)*sin(x)*cos(x)",
		"(1/2)*x+(-sin(2*(x)))/4",
	}
	for _, v := range valid {
		if normalized == strings.ReplaceAll(v, " ", "") {
			return
		}
	}
	t.Fatalf("unexpected integral of sin^2: %s", res)
}

// Ferratica-zm7jq. A denominator with an odd power of t is not c*(1+t^2)^N. Only the even
// coefficients were compared, so x*t^2 + 2*t + x passed and 1/(sin(x)+x) was printed as 1/x.
func TestDetectOnePlusT2PowerRejectsOddTerms(t *testing.T) {
	fb := NewFieldBuilder("x")
	odd := func(c string, e int) *PolyOverField { return NewPolyOverFieldMonomial("t", rjcsr3RF(t, fb, c), e) }
	for name, den := range map[string]*PolyOverField{
		"t^2+(2/x)*t+1":    onePlusT2Power("t", 1).Add(odd("2/x", 1)),
		"t^2+t+1":          onePlusT2Power("t", 1).Add(odd("1", 1)),
		"(1+t^2)^2+x*t^3":  onePlusT2Power("t", 2).Add(odd("x", 3)),
		"(1+t^2)^3+t^5-3t": onePlusT2Power("t", 3).Add(odd("1", 5)).Add(odd("-3", 1)),
	} {
		if n, _, ok := DetectOnePlusT2Power(den, "t"); ok {
			t.Errorf("%s was taken for a constant multiple of (1+t^2)^%d", name, n)
		}
		scaled := den.Mul(NewPolyOverFieldConst(rjcsr3RF(t, fb, "x")))
		if _, _, ok := DetectOnePlusT2Power(scaled, "t"); ok {
			t.Errorf("x*(%s) was taken for a multiple of a power of 1+t^2", name)
		}
	}
	if n, c, ok := DetectOnePlusT2Power(onePlusT2Power("t", 2).Mul(NewPolyOverFieldConst(rjcsr3RF(t, fb, "x"))), "t"); !ok || n != 2 || c.String() != "x" {
		t.Errorf("x*(1+t^2)^2: ok=%v n=%d scalar=%v", ok, n, c)
	}
}
