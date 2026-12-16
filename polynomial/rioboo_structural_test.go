package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestSplitArgPolyAtImagScale_HigherZPower(t *testing.T) {
	// arg(z) = z^3 + x*z + 2, evaluated at z=i:
	// z^3 = -i, so arg(i) = 2 + i*(x-1).
	coeffX := NewRationalFunc(NewPolyVar("x"), polyOne)
	arg := NewPolyOverFieldMonomial("z", rationalOne, 3).
		Add(NewPolyOverFieldMonomial("z", coeffX, 1)).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(2, 1))))

	A, B, err := splitArgPolyAtImagScale(arg, "z", big.NewRat(1, 1))
	if err != nil {
		t.Fatalf("splitArgPolyAtImagScale failed: %v", err)
	}
	if A == nil || B == nil {
		t.Fatalf("expected non-nil A,B")
	}

	expectedA := NewRationalConst(big.NewRat(2, 1))
	expectedB := NewRationalFunc(NewPolyVar("x").Sub(NewPolyConst(big.NewRat(1, 1))), polyOne)
	if !rationalFuncEqual(A, expectedA) {
		t.Fatalf("expected A=2, got %v", A)
	}
	if !rationalFuncEqual(B, expectedB) {
		t.Fatalf("expected B=x-1, got %v", B)
	}
}

func TestLogToAtan_XGCDNormalizedArgument(t *testing.T) {
	// A=x^2-1, B=x^3-x. Rioboo: deg(A) < deg(B), so recurse on (-B, A) = (-x^3+x, x^2-1),
	// where the new B divides the new A exactly (-x^3+x = -x*(x^2-1)), giving 2*arctan(-x).
	// After odd-normalization that is -2*arctan(x) -- the same single term the naive form
	// produced here, because this input happens to hit the exact-division branch.
	x := NewPolyVar("x")
	A := NewRationalFunc(x.Mul(x).Sub(polyOne), polyOne)
	B := NewRationalFunc(x.Mul(x).Mul(x).Sub(x), polyOne)

	terms, err := LogToAtan(A, B, "x")
	if err != nil {
		t.Fatalf("LogToAtan failed: %v", err)
	}
	if len(terms) != 1 {
		t.Fatalf("expected exactly one arctan term, got %d", len(terms))
	}
	term := terms[0]
	if term == nil || !term.IsArctan || term.Coeff == nil || term.Arg == nil {
		t.Fatalf("invalid arctan term: %+v", term)
	}

	expectedCoeff := NewRationalConst(big.NewRat(-2, 1))
	if !rationalFuncEqual(term.Coeff, expectedCoeff) {
		t.Fatalf("expected coeff -2, got %v", term.Coeff)
	}
	expectedArg := NewRationalFunc(NewPolyVar("x"), polyOne)
	if !rationalFuncEqual(term.Arg, expectedArg) {
		t.Fatalf("expected arg x, got %v", term.Arg)
	}
}

// TestLogToAtanScaled_NonUnitImagScale pins the CORRECTED form.
//
// This test previously asserted -4*arctan(2/x). That argument has a POLE AT x=0, so the term jumps
// by 4*pi there and is not an antiderivative across the origin -- the test was encoding
// Ferratica-o3q8 rather than guarding against it. Rioboo takes the B|A branch (B=2 divides
// A=x in Q[x], quotient x/2) and returns 4*arctan(x/2), which is continuous on all of R. The two
// differ by a step function, exactly as Bronstein notes for (2.18) vs (2.20).
func TestLogToAtanScaled_NonUnitImagScale(t *testing.T) {
	A := NewRationalFunc(NewPolyVar("x"), polyOne)
	B := NewRationalConst(big.NewRat(2, 1))

	terms, err := LogToAtanScaled(A, B, "x", big.NewRat(2, 1))
	if err != nil {
		t.Fatalf("LogToAtanScaled failed: %v", err)
	}
	if len(terms) != 1 {
		t.Fatalf("expected exactly one arctan term, got %d", len(terms))
	}
	term := terms[0]
	if term == nil || !term.IsArctan || term.Coeff == nil || term.Arg == nil {
		t.Fatalf("invalid arctan term: %+v", term)
	}

	expectedCoeff := NewRationalConst(big.NewRat(4, 1))
	if !rationalFuncEqual(term.Coeff, expectedCoeff) {
		t.Fatalf("expected coeff 4, got %v", term.Coeff)
	}
	expectedArg := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(2, 1)))
	if !rationalFuncEqual(term.Arg, expectedArg) {
		t.Fatalf("expected arg x/2 (pole-free), got %v", term.Arg)
	}
}

// TestApplyRiobooSimplification_StructuralQuadraticImaginary pins the CORRECTED form.
//
// CoeffPoly z^2+1 gives r=1, and ArgPoly x+z at z=i gives A=x, B=1. Rioboo takes the B|A branch
// and returns 2*arctan(x).
//
// This test previously expected -2*arctan(1/x). That argument has a POLE AT x=0, so the term jumps
// by 2*pi there; the two forms differ by a constant on each side of the origin and only the new one
// is an antiderivative across it (Ferratica-o3q8).
func TestApplyRiobooSimplification_StructuralQuadraticImaginary(t *testing.T) {
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).
		Add(NewPolyOverFieldConst(rationalOne))
	zRF := NewRationalFunc(NewPolyVar("z"), polyOne)
	argPoly := NewPolyOverFieldMonomial("x", rationalOne, 1).
		Add(NewPolyOverFieldConst(zRF))

	res := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: coeffPoly,
			ArgPoly:   argPoly,
		}},
		IsElementary: true,
	}
	if err := ApplyRiobooSimplification(res, "x"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}
	if len(res.ArctanParts) != 1 {
		t.Fatalf("expected 1 arctan part, got %d", len(res.ArctanParts))
	}
	if len(res.RealLogParts) != 0 {
		t.Fatalf("expected 0 real-log parts, got %d", len(res.RealLogParts))
	}
	term := res.ArctanParts[0]
	if term == nil || !term.IsArctan {
		t.Fatalf("expected arctan term, got %+v", term)
	}
	expectedCoeff := NewRationalConst(big.NewRat(2, 1))
	if !rationalFuncEqual(term.Coeff, expectedCoeff) {
		t.Fatalf("expected coeff 2, got %v", term.Coeff)
	}
	expectedArg := NewRationalFunc(NewPolyVar("x"), polyOne)
	if !rationalFuncEqual(term.Arg, expectedArg) {
		t.Fatalf("expected arg x (pole-free), got %v", term.Arg)
	}
}

// TestApplyRiobooSimplification_StructuralQuadraticImaginaryScaled pins the CORRECTED form.
//
// CoeffPoly z^2+4 gives r=2, and ArgPoly x+z at z=2i gives A=x, B=2. Rioboo takes the B|A branch
// (2 divides x in Q[x]) and returns 4*arctan(x/2), replacing the former -4*arctan(2/x) whose
// argument has a pole at x=0 (Ferratica-o3q8).
func TestApplyRiobooSimplification_StructuralQuadraticImaginaryScaled(t *testing.T) {
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(4, 1))))
	zRF := NewRationalFunc(NewPolyVar("z"), polyOne)
	argPoly := NewPolyOverFieldMonomial("x", rationalOne, 1).
		Add(NewPolyOverFieldConst(zRF))

	res := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: coeffPoly,
			ArgPoly:   argPoly,
		}},
		IsElementary: true,
	}
	if err := ApplyRiobooSimplification(res, "x"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}
	if len(res.ArctanParts) != 1 {
		t.Fatalf("expected 1 arctan part, got %d", len(res.ArctanParts))
	}
	term := res.ArctanParts[0]
	if term == nil || !term.IsArctan {
		t.Fatalf("expected arctan term, got %+v", term)
	}
	expectedCoeff := NewRationalConst(big.NewRat(4, 1))
	if !rationalFuncEqual(term.Coeff, expectedCoeff) {
		t.Fatalf("expected coeff 4, got %v", term.Coeff)
	}
	expectedArg := NewRationalFunc(NewPolyVar("x"), NewPolyConst(big.NewRat(2, 1)))
	if !rationalFuncEqual(term.Arg, expectedArg) {
		t.Fatalf("expected arg x/2 (pole-free), got %v", term.Arg)
	}
}

func TestApplyRiobooSimplification_StructuralQuadraticImaginarySymbolicScale(t *testing.T) {
	// CoeffPoly 4*a^2*z^2+1 and ArgPoly 1-2*z*x should become (1/a)*arctan(x/a).
	aSquared := NewRationalFunc(NewPolyMVTerm("a", 2).Mul(NewPolyConst(big.NewRat(4, 1))), polyOne)
	coeffPoly := NewPolyOverFieldMonomial("z", aSquared, 2).
		Add(NewPolyOverFieldConst(rationalOne))
	twoZX := NewRationalFunc(NewPolyMVTerm("x", 1).Mul(NewPolyMVTerm("z", 1)).Mul(NewPolyConst(big.NewRat(-2, 1))), polyOne)
	argPoly := NewPolyOverFieldConst(rationalOne).Add(NewPolyOverFieldConst(twoZX))

	res := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: coeffPoly,
			ArgPoly:   argPoly,
		}},
		IsElementary: true,
	}
	if err := ApplyRiobooSimplification(res, "x"); err != nil {
		t.Fatalf("ApplyRiobooSimplification failed: %v", err)
	}
	if len(res.ArctanParts) != 1 {
		t.Fatalf("expected 1 arctan part, got %d", len(res.ArctanParts))
	}
	term := res.ArctanParts[0]
	if term == nil || !term.IsArctan {
		t.Fatalf("expected arctan term, got %+v", term)
	}
	expectedCoeff := NewRationalFunc(polyOne, NewPolyMVTerm("a", 1))
	if !rationalFuncEqual(term.Coeff, expectedCoeff) {
		t.Fatalf("expected coeff 1/a, got %v", term.Coeff)
	}
	expectedArg := NewRationalFunc(NewPolyMVTerm("x", 1), NewPolyMVTerm("a", 1))
	if !rationalFuncEqual(term.Arg, expectedArg) {
		t.Fatalf("expected arg x/a, got %v", term.Arg)
	}
}

func TestSimplifyTanHalfAngle_ArctanTanCollapseGuarded(t *testing.T) {
	input := "arctan(tan(x))+arctan(tan(x/2))"
	got := simplifyTanHalfAngle(input, "x")
	if got != input {
		t.Fatalf("expected guarded no-op, got %q", got)
	}
}

func TestSimplifyTanHalfAngle_ArctanTanCollapseOptIn(t *testing.T) {
	t.Setenv("BL_UNSAFE_ARCTAN_TAN_COLLAPSE", "1")
	input := "arctan(tan(x))+arctan(tan(x/2))"
	got := simplifyTanHalfAngle(input, "x")
	if strings.Contains(got, "arctan(tan(") {
		t.Fatalf("expected collapsed arctan(tan), got %q", got)
	}
	if !strings.Contains(got, "x") {
		t.Fatalf("expected x in collapsed output, got %q", got)
	}
}
