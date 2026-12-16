package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Regression: this should be elementary (Maxima: 2*(cos(sqrt(x))*(2-x)+2*sin(sqrt(x))*sqrt(x))).
// It exercises Trager hypertangent reduction over an algebraic base (t = tan(sqrt(x)/2), y = sqrt(x)).
func TestIntegrate_SinSqrtX_TimesSqrtX(t *testing.T) {
	const expr = "sin(sqrt(x))*sqrt(x)"

	result, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(result) {
		t.Fatalf("Expected elementary result, got %q", result)
	}
	if strings.Contains(result, "Σ_") {
		t.Fatalf("Expected closed form (not symbolic sum), got %q", result)
	}

	verification := VerifyByDifferentiation(expr, result, "x")
	if !verification.Valid {
		t.Fatalf("Verification failed for %q: %v\n%s", expr, verification.Error, verification.Details)
	}
}

func TestSolveCoupledSystemQuadraticCoeffFieldByConstPolyAnsatz_FindsParticularSolution(t *testing.T) {
	// This isolates the degree-0 coupled system arising in Trager hypertangent reduction
	// for t = tan(y/2) with y = sqrt(x):
	//   Dc - (1/(2y)) d = 2y
	//   Dd + (1/(2y)) c = 0
	// It has a polynomial solution c=8y, d=8-4x in Q(x)(y), y^2=x.

	// Build the quadratic algebraic field Q(x)(y) with y^2 - x = 0 and D(y)=1/(2y).
	field := NewDifferentialField("x")
	yVar := "y"
	xVar := "x"

	yPoly := NewPolyMVTerm(yVar, 1)
	two := NewPolyConst(big.NewRat(2, 1))
	twoY := yPoly.Mul(two)
	dy := NewRationalFunc(polyOne, twoY) // 1/(2y)

	minPoly := NewPolyOverFieldMonomial(yVar, rationalOne, 2).Add(
		NewPolyOverFieldConst(NewRationalFunc(NewPolyVar(xVar).Neg(), polyOne)),
	) // y^2 - x

	field.Extensions = append(field.Extensions, &Extension{
		Var:         yVar,
		Type:        ExtensionAlgebraic,
		Deriv:       dy,
		MinimalPoly: minPoly,
	})
	field.DerivOp.VarDeriv[yVar] = dy

	b0 := rationalZero
	b2 := dy
	g1 := NewRationalFunc(twoY, polyOne) // 2y
	g2 := rationalZero

	c, d, ok := solveCoupledSystemQuadraticCoeffFieldByConstPolyAnsatz(b0, b2, g1, g2, field, xVar, yVar, minPoly)
	if !ok {
		t.Fatalf("expected to find a solution, got ok=false")
	}
	if c == nil || d == nil || c.Const == nil || d.Const == nil {
		t.Fatalf("expected non-nil constant solutions, got c=%v d=%v", c, d)
	}

	expectedC := NewRationalFunc(NewPolyConst(big.NewRat(8, 1)).Mul(yPoly), polyOne) // 8y
	expectedD := NewRationalFunc(
		NewPolyConst(big.NewRat(8, 1)).Add(NewPolyVar(xVar).Mul(NewPolyConst(big.NewRat(-4, 1)))),
		polyOne,
	) // 8-4x

	if !IsZeroInField(c.Const.Sub(expectedC), field) {
		t.Fatalf("unexpected c: got %v, expected %v", c.Const, expectedC)
	}
	if !IsZeroInField(d.Const.Sub(expectedD), field) {
		t.Fatalf("unexpected d: got %v, expected %v", d.Const, expectedD)
	}
}
