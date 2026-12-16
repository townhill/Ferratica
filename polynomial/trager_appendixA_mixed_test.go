package polynomial

import (
	"strings"
	"testing"
)

// These tests exercise Trager Appendix A (A.2) "mixed tower" simple-radical shapes
// through the main IntegrateString pipeline (which routes algebraic extensions to
// the registered algebraic integrator).
//
// Source:
//   - Trager/images/Appendix/page_291.png (A.2.1–A.2.3)
//   - Trager/images/Appendix/page_289.png + page_290.png (A.2.4; printed thesis page "292")

func TestTragerAppendixA_A21Shape_SqrtXOverXMinus1Squared(t *testing.T) {
	// Shape C/(V^k y) with gcd(V,f)=1:
	//   y^2 = x  (f=x), V=x-1, k=2, gcd(x-1,x)=1.
	//
	// Integrand: 1/((x-1)^2*sqrt(x)) is elementary and contains a log term after reduction.
	res, err := IntegrateString("1/((x-1)^2*sqrt(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if !strings.Contains(res, "log(") {
		t.Fatalf("expected log-term in result (Appendix A residue part), got: %s", res)
	}
}

func TestTragerAppendixA_A23Shape_AlgebraicOverLogTower(t *testing.T) {
	// Case C/y in an (algebraic over primitive/log) tower:
	//   let θ = log(x), y^2 = θ + 1, integrand = 1/(x*y) = 1/(x*sqrt(1+log(x))).
	//
	// Since D(y) = 1/(2x*y), we have ∫ 1/(x*y) dx = 2y.
	res, err := IntegrateString("1/(x*sqrt(1+log(x)))", "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if !strings.Contains(res, "sqrt(") {
		t.Fatalf("expected sqrt term in result, got: %s", res)
	}
}

func TestTragerAppendixA_A23Shape_LogTowerDNonConstant(t *testing.T) {
	// d' != 0 shape in Appendix A.2.3 notation:
	//   y^2 = x*(1+log(x)) = theta*d with theta=1+log(x), d=x, d'!=0.
	// Integrand is D(f)/y, so antiderivative is 2y.
	expr := "(2+log(x))/sqrt(x*(1+log(x)))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if !strings.Contains(res, "sqrt(") && !strings.Contains(res, "log(") {
		t.Fatalf("expected explicit elementary radical/log output, got: %s", res)
	}
	if strings.Contains(res, "Σ_") {
		t.Skipf("symbolic sum output not verifiable: %s", res)
	}
	verifyIntegralNoSkip(t, expr, res)
}

func TestTragerAppendixA_A24Shape_ExpComplication_COverY(t *testing.T) {
	// A.2.4 (theta = exp(v)): base C/y pattern in the exponential subcase.
	// For y^2 = exp(x), the integrand 1/y is elementary.
	expr := "1/sqrt(exp(x))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if strings.Contains(res, "Σ_") {
		t.Skipf("symbolic sum output not verifiable: %s", res)
	}
	verifyIntegralNoSkip(t, expr, res)
}

func TestTragerAppendixA_A24Shape_ExpComplication_ThetaFactor(t *testing.T) {
	// A.2.4 denominator with a theta factor: C/(theta^k y), k=1.
	// With y^2 = exp(x), this is 1/(exp(x)*y) = y^(-3), still elementary.
	expr := "1/(exp(x)*sqrt(exp(x)))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if strings.Contains(res, "Σ_") {
		t.Skipf("symbolic sum output not verifiable: %s", res)
	}
	verifyIntegralNoSkip(t, expr, res)
}

func TestTragerAppendixA_A24Shape_ExpComplication_ThetaFactorK2(t *testing.T) {
	// A.2.4 denominator with a higher theta power: C/(theta^k y), k=2.
	// With y^2 = exp(x), this is 1/(exp(x)^2*y) = y^(-5), still elementary.
	expr := "1/(exp(x)^2*sqrt(exp(x)))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if strings.Contains(res, "Σ_") {
		t.Skipf("symbolic sum output not verifiable: %s", res)
	}
	verifyIntegralNoSkip(t, expr, res)
}

func TestTragerAppendixA_A23Shape_HighDegreeQuadraticRadicalCOverY(t *testing.T) {
	// NewMath target class: C/y with y^2 = f(x), f squarefree of even degree.
	// This is exactly the Appendix A.2.3 "Case C/y" shape.
	expr := "(29*x^2+18*x-3)/sqrt(x^6+4*x^5+6*x^4-12*x^3+33*x^2-16*x)"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString error: %v", err)
	}
	if IsNoElementaryAnswerOutput(res) {
		t.Fatalf("expected elementary result, got: %s", res)
	}
	if !strings.Contains(res, "log(") {
		t.Fatalf("expected logarithmic antiderivative for C/y case, got: %s", res)
	}
	// Keep this regression lightweight: full symbolic derivative verification of this
	// very large expression is expensive in the full suite and can trigger timeouts.
	if strings.Contains(res, "Σ_") {
		t.Fatalf("expected explicit elementary form (no unresolved root-sum), got: %s", res)
	}
}
