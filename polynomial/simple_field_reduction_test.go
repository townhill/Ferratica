package polynomial

import (
	"strings"
	"testing"
	"time"
)

func testPolyT(t *testing.T, raw string) *PolyOverField {
	t.Helper()
	p, err := parseStandalonePoly(raw, "t")
	if err != nil {
		t.Fatalf("parse %q: %v", raw, err)
	}
	return p
}

func TestReduceSimpleFieldPresentation_ShiftedQuadratic(t *testing.T) {
	minPoly := testPolyT(t, "t^2-20*t+98")
	el := testPolyT(t, "t")
	red, ok := reduceSimpleFieldPresentation(minPoly, []*PolyOverField{el})
	if !ok || red == nil {
		t.Fatalf("reduction declined")
	}
	if !red.Improved {
		t.Fatalf("expected shifted quadratic presentation to improve")
	}
	if got := red.MinPoly.String(); !strings.Contains(got, "t^2 - 2") && !strings.Contains(got, "t^2 + -2") {
		t.Fatalf("minpoly = %s, want t^2-2-equivalent", got)
	}
	L := &lField{g: red.MinPoly, tvar: "t"}
	oldCoef, _, okCoef := rationalCoeffsByDegree(minPoly)
	if !okCoef || !L.evalRat(oldCoef, red.OldGenRep).IsZero() {
		t.Fatalf("old generator map does not satisfy old minimal polynomial")
	}
	if len(red.Elements) != 1 {
		t.Fatalf("transported elements = %d, want 1", len(red.Elements))
	}
	if !L.reduce(red.Elements[0].Sub(red.OldGenRep)).IsZero() {
		t.Fatalf("transported old theta differs from old-generator map")
	}
}

func TestReduceSimpleFieldPresentation_ShiftedCubic(t *testing.T) {
	minPoly := testPolyT(t, "t^3-21*t^2+147*t-345")
	red, ok := reduceSimpleFieldPresentation(minPoly, []*PolyOverField{testPolyT(t, "t^2+1")})
	if !ok || red == nil {
		t.Fatalf("reduction declined")
	}
	if !red.Improved {
		t.Fatalf("expected shifted cubic presentation to improve")
	}
	if rationalPolyCoeffSize(red.MinPoly) >= rationalPolyCoeffSize(minPoly) {
		t.Fatalf("minpoly did not get smaller: got %s", red.MinPoly.String())
	}
	L := &lField{g: red.MinPoly, tvar: "t"}
	oldCoef, _, okCoef := rationalCoeffsByDegree(minPoly)
	if !okCoef || !L.evalRat(oldCoef, red.OldGenRep).IsZero() {
		t.Fatalf("old generator map does not satisfy old minimal polynomial")
	}
	reconstructed, okEval := L.evalPoly(testPolyT(t, "t^2+1"), red.OldGenRep)
	if !okEval || !L.reduce(reconstructed.Sub(red.Elements[0])).IsZero() {
		t.Fatalf("transported element is not exact")
	}
}

func TestSplitFieldFromSimplePreservesRootVerification(t *testing.T) {
	f := testPolyT(t, "(t^2-2)*(t^2-3)")
	simple, ok, err := BuildSplittingFieldViaCompositum(f, "t", 100, time.Time{})
	if err != nil || !ok || simple == nil {
		t.Fatalf("compositum split failed ok=%v err=%v", ok, err)
	}
	sf := SplitFieldFromSimple(simple)
	if sf == nil || sf.Dim != simple.Dim {
		t.Fatalf("simple wrapper dim mismatch")
	}
	for i, r := range sf.Roots {
		val, vok := sf.EvalRationalPolyAtRoot(f, r)
		if !vok || !sf.IsZeroVec(val) {
			t.Fatalf("root %d no longer verifies after simple wrapper", i)
		}
	}
}
