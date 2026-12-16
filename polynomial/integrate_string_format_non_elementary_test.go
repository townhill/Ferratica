package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestFormatLogPartsForResult_PropagatesNonElementaryInExplicitMode(t *testing.T) {
	lp := LogPart{
		// Coefficient depends on integration variable x -> should mark non-elementary.
		CoeffPoly: NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)),
		ArgPoly:   NewPolyOverFieldMonomial("x", rationalOne, 1).Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))),
	}
	result := &IntegrationResult{
		LogParts:     []LogPart{lp},
		IsElementary: true,
	}

	parts, early := formatLogPartsForResult(result, "x", AlgebraicLogDisplayExplicit)
	if early != "Non-elementary integral" {
		t.Fatalf("expected non-elementary early return in explicit mode, got early=%q parts=%v", early, parts)
	}
}

func TestFormatIntegrationResultParts_PropagatesNonElementaryFromExpLogPart(t *testing.T) {
	lp := LogPart{
		CoeffPoly: NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)),
		ArgPoly:   NewPolyOverFieldMonomial("x", rationalOne, 1),
	}
	result := &IntegrationResult{
		ExpLogParts:  []ExpLogPart{{LogPart: lp, ExpPower: 1, ExpVar: "t1"}},
		IsElementary: true,
	}

	got := FormatIntegrationResultWithMode(result, "x", AlgebraicLogDisplayExplicit)
	if got != "Non-elementary integral" {
		t.Fatalf("expected non-elementary propagation from exp-log part, got %q", got)
	}
}

func TestFormatLogPartsForResult_RejectsVariableDependentResiduePolynomial(t *testing.T) {
	xCoeff := NewRationalFunc(NewPolyVar("x"), polyOne)
	coeffPoly := NewPolyOverFieldMonomial("z", rationalOne, 2).
		Add(NewPolyOverFieldMonomial("z", xCoeff, 1)).
		Add(NewPolyOverFieldConst(rationalOne))
	argPoly := NewPolyOverFieldMonomial("z", rationalOne, 1).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1))))

	result := &IntegrationResult{
		LogParts:     []LogPart{{CoeffPoly: coeffPoly, ArgPoly: argPoly}},
		IsElementary: true,
	}

	for _, mode := range []AlgebraicLogDisplayMode{
		AlgebraicLogDisplayExplicit,
		AlgebraicLogDisplayCanonical,
	} {
		parts, early := formatLogPartsForResult(result, "x", mode)
		if early != "Non-elementary integral" {
			t.Fatalf("mode=%s: expected non-elementary early return, got early=%q parts=%v", mode, early, parts)
		}
	}
}

func TestFormatLogPartsForResult_RejectsInternalResidueExtensionVariable(t *testing.T) {
	result := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t1"), polyOne)),
			ArgPoly: NewPolyOverFieldMonomial("x", rationalOne, 1).
				Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))),
		}},
		IsElementary: true,
	}

	for _, mode := range []AlgebraicLogDisplayMode{
		AlgebraicLogDisplayExplicit,
		AlgebraicLogDisplayCanonical,
	} {
		parts, early := formatLogPartsForResult(result, "x", mode)
		if early != "Non-elementary integral" {
			t.Fatalf("mode=%s: expected internal extension variable to force non-elementary, got early=%q parts=%v", mode, early, parts)
		}
	}
}

func TestFormatIntegrationResult_PreservesNegativeLogArgument(t *testing.T) {
	result := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: NewPolyOverFieldMonomial("z", rationalOne, 1).
				Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))),
			ArgPoly: NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x").Neg(), polyOne)),
		}},
		IsElementary: true,
	}

	got := FormatIntegrationResult(result, "x")
	if strings.Contains(got, "log(x)") {
		t.Fatalf("expected formatter to preserve negative log argument, got %q", got)
	}
	if !strings.Contains(got, "log((-1)*x)") && !strings.Contains(got, "log(-x)") {
		t.Fatalf("expected negative log argument in formatted output, got %q", got)
	}
}

func TestFormatIntegrationResult_PreservesSignOfAffineLogArgument(t *testing.T) {
	result := &IntegrationResult{
		LogParts: []LogPart{{
			CoeffPoly: NewPolyOverFieldMonomial("z", rationalOne, 1).
				Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1)))),
			ArgPoly: NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(-1, 1)), 1).
				Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 1)))),
		}},
		IsElementary: true,
	}

	got := FormatIntegrationResult(result, "x")
	if strings.Contains(got, "log(x - 1)") || strings.Contains(got, "log((-1)*(-x + 1))") {
		t.Fatalf("expected formatter to preserve affine sign, got %q", got)
	}
	if !strings.Contains(got, "log(1 - x)") &&
		!strings.Contains(got, "log(1-x)") &&
		!strings.Contains(got, "log(-x + 1)") &&
		!strings.Contains(got, "log(-x+1)") {
		t.Fatalf("expected log(1-x)-style argument in formatted output, got %q", got)
	}
}

func TestIntegrateString_PreservesSignOfAffineLogArgument(t *testing.T) {
	got, err := IntegrateString("1/(1-x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString returned error: %v", err)
	}
	if strings.Contains(got, "log(x - 1)") || strings.Contains(got, "log(x-1)") {
		t.Fatalf("expected public output to preserve affine sign, got %q", got)
	}
	if !strings.Contains(got, "log(1 - x)") &&
		!strings.Contains(got, "log(1-x)") &&
		!strings.Contains(got, "log(-x + 1)") &&
		!strings.Contains(got, "log(-x+1)") {
		t.Fatalf("expected public output to contain log(1-x)-style argument, got %q", got)
	}
}
