package polynomial

import (
	"math"
	"testing"

	"ferratica/parser"
)

// i1RealAxis checks d/dx answer = integrand on a period, away from the zeros of sin u and cos u.
func i1RealAxis(t *testing.T, expr, answer, phase string, env map[string]complex128) {
	t.Helper()
	good := 0
	for k := -32; k <= 32; k++ {
		x := float64(k)*0.1 + 0.013
		if math.Abs(math.Cos(x)) < 0.05 || math.Abs(math.Sin(x)) < 0.05 {
			continue
		}
		v, err := verifyByComplexADAtRealAxis(answer, expr, "x", env, []complex128{complex(x, 0)})
		if err != nil || v.checked == 0 {
			continue
		}
		if v.worst > 1e-6 {
			t.Errorf("real-axis mismatch %s at x=%v params %v: %.3g", expr, x, env, v.worst)
			return
		}
		good++
	}
	if good < 5 {
		t.Errorf("too few real-axis samples evaluated (%d) for %s %v", good, expr, env)
	}
}

// TestI1SqrtSinSqrtCosQuadraticPole: R(sin u, cos u) sqrt(d sin u) sqrt(g cos u) with the pole a + b sin u
// (Shift mode, odd components against the unsplit quadratic pole: integrate_trig_elliptic_oddquad.go).
// Each family is run with phase c and with phase e (Euler's number inside the caller's text).
func TestI1SqrtSinSqrtCosQuadraticPole(t *testing.T) {
	bodies := []string{
		"1/((d*sin(PH+f*x))^(1/2)*(a+b*sin(PH+f*x))*sqrt(g*cos(PH+f*x)))",
		"(d*sin(PH+f*x))^(3/2)*sqrt(g*cos(PH+f*x))/(a+b*sin(PH+f*x))",
		"sqrt(g*cos(PH+f*x))/((d*sin(PH+f*x))^(3/2)*(a+b*sin(PH+f*x)))",
		"(g*cos(PH+f*x))^(3/2)/((a+b*sin(PH+f*x))^2*sqrt(d*sin(PH+f*x)))",
	}
	envs := []map[string]complex128{
		{"a": 2, "b": 1, "d": 1.5, "g": 1.2, "f": 1, "c": 0.3},
		{"a": 1, "b": 3, "d": 2, "g": 1, "f": 1.5, "c": 0.3},
	}
	for _, body := range bodies {
		for _, ph := range []string{"c", "e"} {
			expr := replacePhase(body, ph)
			res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "d", "g", "f", ph})
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if !specialAnswerCertifies(expr, res) {
				t.Errorf("%s not certified: %.200s", expr, res)
				continue
			}
			for _, env := range envs {
				e2 := map[string]complex128{}
				for k, v := range env {
					e2[k] = v
				}
				if ph == "e" {
					e2["e"] = complex(math.E, 0)
				}
				i1RealAxis(t, expr, res, ph, e2)
			}
		}
	}
}

func replacePhase(s, ph string) string {
	out := ""
	for i := 0; i < len(s); {
		if i+2 <= len(s) && s[i:i+2] == "PH" {
			out += ph
			i += 2
			continue
		}
		out += string(s[i])
		i++
	}
	return out
}

func TestI1TamperedRefutedAndOutsideClassDeclined(t *testing.T) {
	expr := "1/(sqrt(d*sin(c+f*x))*(a+b*sin(c+f*x))*sqrt(g*cos(c+f*x)))"
	res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "d", "g", "f", "c"})
	if err != nil || !specialAnswerCertifies(expr, res) {
		t.Fatalf("base answer missing: %v %.200s", err, res)
	}
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+res+")", "x").Certifies() {
		t.Errorf("tampered answer certified")
	}
	// A third pole factor (a + b sin u + h sin^2 u) is outside the class: the route declines (checked on the
	// route itself; the full pipeline spends minutes on this integrand before it gives up).
	out := "1/(sqrt(d*sin(c+f*x))*(a+b*sin(c+f*x)+h*sin(c+f*x)^2)*sqrt(g*cos(c+f*x)))"
	parsed, errs := parser.Parse(out)
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	if ans, ok := ellipticRun(parsed, "x", []string{"a", "b", "d", "g", "f", "c", "h"}, nil); ok {
		t.Errorf("route answered outside its class: %.200s", ans)
	}
}
