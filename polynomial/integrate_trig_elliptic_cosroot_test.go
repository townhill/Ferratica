package polynomial

import (
	"math"
	"testing"
)

// g1RealAxis checks d/dx answer = integrand on a full period for one parameter set, at points on both
// sides of every singularity (cos u = 0) where the radicand g*cos is positive or the integrand is
// complex-valued (both are evaluated by the complex evaluator).
func g1RealAxis(t *testing.T, expr, answer string, env map[string]complex128) {
	t.Helper()
	var xs []complex128
	for k := -30; k <= 30; k++ {
		x := float64(k)*0.1 + 0.013
		if math.Abs(math.Cos(x)) < 0.05 {
			continue
		}
		xs = append(xs, complex(x, 0))
	}
	bad, good := 0, 0
	for _, x := range xs {
		v, err := verifyByComplexADAtRealAxis(answer, expr, "x", env, []complex128{x})
		if err != nil || v.checked == 0 {
			continue
		}
		if v.worst > 1e-6 {
			bad++
			t.Errorf("real-axis mismatch %s at x=%v params %v: %.3g", expr, x, env, v.worst)
			if bad > 3 {
				return
			}
		} else {
			good++
		}
	}
	if good < 5 {
		t.Errorf("too few real-axis samples evaluated (%d) for %s %v", good, expr, env)
	}
}

func TestG1QuadraticPoleCosRoot(t *testing.T) {
	cases := []string{
		"sin(x)*sqrt(g*cos(x))/(a+b*sin(x))",
		"sin(x)^2*sqrt(g*cos(x))/(a+b*sin(x))",
		"sqrt(g*cos(x))/(a+b*sin(x))",
		"sin(x)/((a+b*sin(x))*sqrt(g*cos(x)))",
		"(g*cos(x))^(3/2)*sin(x)/(a+b*sin(x))",
		"csc(x)*sqrt(g*cos(x))/(a+b*sin(x))",
		"sin(x)^2/((g*cos(x))^(5/2)*(a+b*sin(x)))",
		"(g*cos(x))^(5/2)*csc(x)^2/(a+b*sin(x))",
		"sqrt(g*cos(x))/(a+b*sin(x))^2",
	}
	envs := []map[string]complex128{
		{"a": 2, "b": 1, "g": 1.5}, // a > |b|
		{"a": 1, "b": 3, "g": 2},   // |a| < |b|
		{"a": -2, "b": 1, "g": 1},
		{"a": 2, "b": -3, "g": -1.5}, // negative g and b
	}
	for _, expr := range cases {
		res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "g"})
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if !specialAnswerCertifies(expr, res) {
			t.Errorf("%s not certified: %s", expr, res)
			continue
		}
		for _, env := range envs {
			g1RealAxis(t, expr, res, env)
		}
	}
}

func TestG1TamperedAnswerRefutedAndOutsideClassDeclined(t *testing.T) {
	expr := "sin(x)*sqrt(g*cos(x))/(a+b*sin(x))"
	res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "g"})
	if err != nil || !specialAnswerCertifies(expr, res) {
		t.Fatalf("base answer missing: %v %s", err, res)
	}
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Errorf("tampered answer certified")
	}
	out := "sqrt(g*cos(x))/(a+b*sin(x)+c*sin(x)^2)"
	r2, err := IntegrateStringWithParams(out, "x", []string{"a", "b", "c", "g"})
	if err == nil && containsNamedSpecialFunction(r2) && !verifyHypergeometricAnswerByComplexAD(out, r2, "x").Certifies() {
		t.Errorf("uncertified special-function answer returned: %s", r2)
	}
}
