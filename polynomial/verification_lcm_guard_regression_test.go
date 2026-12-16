package polynomial

import (
	"ferratica/parser"
	"testing"
)

func TestVerifyLCMRadicalBaseVarByTheorem_SkipsSpecialFunctionOutputs(t *testing.T) {
	parsedIntegrand, errs := parser.Parse("x^(2/3)*(1-x)^(-3/5)")
	if len(errs) > 0 || parsedIntegrand == nil {
		t.Fatalf("parse integrand: %v", errs)
	}
	parsedIntegral, errs := parser.Parse("IncompleteBeta(5/3,2/5,x)")
	if len(errs) > 0 || parsedIntegral == nil {
		t.Fatalf("parse integral: %v", errs)
	}
	if ver := verifyLCMRadicalBaseVarByTheorem(parsedIntegrand, parsedIntegral, "x"); ver != nil {
		t.Fatalf("expected LCM radical theorem verifier to skip special-function output, got %+v", ver)
	}
}
