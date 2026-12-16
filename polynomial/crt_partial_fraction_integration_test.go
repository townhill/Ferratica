package polynomial

import (
	"strings"
	"testing"
)

type stepCollectTracer struct {
	steps []string
}

func (t *stepCollectTracer) AddStep(title, description, formula string) {
	t.steps = append(t.steps, title+"|"+description+"|"+formula)
}
func (t *stepCollectTracer) PushSection(title string)   {}
func (t *stepCollectTracer) PopSection()                {}
func (t *stepCollectTracer) SetIntegrationVar(v string) {}
func (t *stepCollectTracer) GetIntegrationVar() string  { return "x" }
func (t *stepCollectTracer) Progress(message string)    {}

func verifyBaseCaseResult(t *testing.T, fNum, fDen *PolyOverField, field *DifferentialField, res *IntegrationResult) {
	t.Helper()
	if res == nil {
		t.Fatalf("nil integration result")
	}
	if !res.IsElementary {
		t.Fatalf("expected elementary result, got non-elementary")
	}

	DlogNum, DlogDen, ok := tryComputeDg2ForLogParts(res.LogParts, field.DerivOp)
	if !ok {
		t.Fatalf("log-part derivative reconstruction failed")
	}

	num := normalizePolyOverFieldInput(res.RationalPartNum)
	den := normalizePolyOverFieldInput(res.RationalPartDen)
	if den.IsZero() {
		t.Fatalf("zero rational denominator in result")
	}

	Dnum, err := field.DerivOp.DerivPolyOverField(num)
	if err != nil {
		t.Fatalf("D(num) failed: %v", err)
	}
	Dden, err := field.DerivOp.DerivPolyOverField(den)
	if err != nil {
		t.Fatalf("D(den) failed: %v", err)
	}

	ratDerivNum := Dnum.Mul(den).Sub(num.Mul(Dden))
	ratDerivDen := den.Mul(den)

	totalNum := ratDerivNum.Mul(DlogDen).Add(DlogNum.Mul(ratDerivDen))
	totalDen := ratDerivDen.Mul(DlogDen)

	diff := totalNum.Mul(fDen).Sub(fNum.Mul(totalDen))
	if !diff.IsZero() {
		t.Fatalf("D(result) != integrand\ndiff=%s\nresult rational=%s/%s\nlogParts=%d",
			diff.String(), num.String(), den.String(), len(res.LogParts))
	}
}

func TestIntegrateBaseCase_UsesCRTPartialFractionsOnRepeatedPoles(t *testing.T) {
	field := NewDifferentialField("x")

	xMinus1 := polyFromIntCoeffs("x", -1, 1)
	xPlus2 := polyFromIntCoeffs("x", 2, 1)

	xMinus1Sq, err := polyPow(xMinus1, 2)
	if err != nil {
		t.Fatalf("polyPow(x-1,2) failed: %v", err)
	}
	xPlus2Cube, err := polyPow(xPlus2, 3)
	if err != nil {
		t.Fatalf("polyPow(x+2,3) failed: %v", err)
	}

	den := xMinus1Sq.Mul(xPlus2Cube)
	num := polyFromIntCoeffs("x", 1, 0, 0, 2) // 2x^3 + 1

	tracer := &stepCollectTracer{}
	res, err := integrateBaseCase(num, den, field, tracer)
	if err != nil {
		t.Fatalf("integrateBaseCase failed: %v", err)
	}

	verifyBaseCaseResult(t, num, den, field, res)

	foundCRT := false
	for _, s := range tracer.steps {
		if strings.Contains(s, "CRT Partial Fractions") {
			foundCRT = true
			break
		}
	}
	if !foundCRT {
		t.Fatalf("expected CRT partial-fraction path to be used; tracer steps=%v", tracer.steps)
	}
}

func TestIntegrateBaseCase_CRTPartialFractions_MatchesNoOpTracer(t *testing.T) {
	field := NewDifferentialField("x")

	denLeft, _ := polyPow(polyFromIntCoeffs("x", -3, 1), 2) // (x-3)^2
	denRight, _ := polyPow(polyFromIntCoeffs("x", 1, 2), 2) // (2x+1)^2
	den := denLeft.Mul(denRight)
	num := polyFromIntCoeffs("x", 5, -7, 3)

	res, err := integrateBaseCase(num, den, field, NoOpTracer{})
	if err != nil {
		t.Fatalf("integrateBaseCase failed: %v", err)
	}
	verifyBaseCaseResult(t, num, den, field, res)
}
