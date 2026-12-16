package polynomial

import (
	"math"
	"testing"

	"ferratica/parser"
)

// The identity p cos A + q sin A = R sin(A + phi0), phi0 = 2 atan(p/(R + q)), R = sqrt(p^2 + q^2), against
// direct evaluation, for real p, q of both signs (R + q != 0).
func TestPhaseShiftIdentity(t *testing.T) {
	for _, pq := range [][2]float64{{3, 1}, {-2, 1.5}, {0.7, -0.2}, {-1, -4}, {2, 5}} {
		p, q := pq[0], pq[1]
		R := math.Hypot(p, q)
		ph := 2 * math.Atan(p/(R+q))
		for _, a := range []float64{-2.3, -0.4, 0.9, 3.1, 7.7} {
			lhs := p*math.Cos(a) + q*math.Sin(a)
			rhs := R * math.Sin(a+ph)
			if math.Abs(lhs-rhs) > 1e-12 {
				t.Errorf("p=%v q=%v a=%v: %v != %v", p, q, a, lhs, rhs)
			}
		}
	}
}

func TestPhaseShiftEllipticEndToEnd(t *testing.T) {
	for _, ph := range []string{"c", "e"} {
		for _, body := range []string{
			"1/sqrt(a+(k*cos(PH+f*x)+b*sin(PH+f*x))^2)",
			"sqrt(a+(k*cos(PH+f*x)+b*sin(PH+f*x))^2)",
			"1/sqrt(a-(k*cos(PH+f*x)-b*sin(PH+f*x))^2)",
		} {
			expr := replacePhase(body, ph)
			res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "k", "f", ph})
			if err != nil {
				t.Fatalf("%s: %v", expr, err)
			}
			if !specialAnswerCertifies(expr, res) {
				t.Errorf("%s not certified: %.200s", expr, res)
				continue
			}
			if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+res+")", "x").Certifies() {
				t.Errorf("%s: tampered answer certified", expr)
			}
			env := map[string]complex128{"a": 2, "b": 1, "k": 3, "f": 1.3, "c": 0.4}
			if ph == "e" {
				env["e"] = complex(math.E, 0)
			}
			for k := -20; k <= 20; k++ {
				x := float64(k)*0.17 + 0.011
				v, err := verifyByComplexADAtRealAxis(res, expr, "x", env, []complex128{complex(x, 0)})
				if err != nil || v.checked == 0 {
					continue
				}
				if v.worst > 1e-6 {
					t.Errorf("real-axis mismatch %s x=%v: %.3g", expr, x, v.worst)
					break
				}
			}
		}
	}
}

// Outside the class: two different phase-shifted sums are not rewritten, and a nested request declines.
func TestPhaseShiftDeclinesOutsideClass(t *testing.T) {
	parsed, errs := parser.Parse("1/sqrt(a+(k*cos(x)+b*sin(x))^2+(h*cos(x)+b*sin(x))^2)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	var found []phaseShiftMatch
	if _, ok := phaseShiftRewrite(parsed, "x", "R", "ph", &found); ok {
		t.Errorf("two different sums accepted")
	}
	if o, ok := trigPhaseShiftFallbackOutcome("1/sqrt(a+(k*cos(x)+b*sin(x))^2)", "x", nil, &IntegrateOptions{nestedWork: true}, nil); ok {
		t.Errorf("nested request answered %v", o)
	}
}
