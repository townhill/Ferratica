package polynomial

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/parser"
)

// Forward-mode complex AD differentiates the printed primitive independently of
// the integration engine's field reduction, including its signed radical transport.
func TestReciprocalQuartic_CoefficientField(t *testing.T) {
	points := []complex128{0.3 + 0.2i, 1.4 + 0.3i, -0.7 + 0.4i, -1.8 - 0.2i, 0.6 - 0.3i}
	for _, delta := range []int{1, -1} {
		expr := fmt.Sprintf("(%d-x^2)/((x^2+2*a*x+%d)*sqrt(x^4+2*a*x^3+2*b*x^2+%d*a*x+1))", delta, delta, 2*delta)
		t.Run(fmt.Sprint(delta), func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) != 0 {
				t.Fatal(errs)
			}
			answer, ok := tryIntegrateReciprocalQuarticRadical(parsed, "x")
			if !ok {
				t.Fatal("symbolic route declined")
			}
			for _, pair := range [][2]int{{0, 2}, {1, 5}, {2, 7}, {-2, 4}, {1, 0}} {
				params := map[string]complex128{"a": complex(float64(pair[0]), 0), "b": complex(float64(pair[1]), 0)}
				v, err := verifyByComplexADAt(answer, expr, "x", params, points)
				if err != nil || v.checked != len(points) || v.worst > 1e-10 {
					t.Fatalf("%v: printed symbolic answer: %+v, %v; %s", pair, v, err, answer)
				}
				numeric := strings.NewReplacer("a", fmt.Sprint(pair[0]), "b", fmt.Sprint(pair[1])).Replace(expr)
				p, errs := parser.Parse(numeric)
				if len(errs) != 0 {
					t.Fatal(errs)
				}
				n, ok := tryIntegrateReciprocalQuarticRadical(p, "x")
				if !ok {
					t.Fatalf("numeric route declined: %s", numeric)
				}
				v, err = verifyByComplexADAt(n, numeric, "x", nil, points)
				if err != nil || v.checked != len(points) || v.worst > 1e-10 {
					t.Fatalf("%s: printed numeric answer: %+v, %v; %s", numeric, v, err, n)
				}
			}
		})
	}
}

func TestReciprocalQuartic_FieldDeclines(t *testing.T) {
	for _, expr := range []string{
		"(1-x^2)/((x^2-4*x+1)*sqrt(x^4-4*x^3+6*x^2-4*x+1))",           // perfect fourth power; no quartic extension remains
		"1/sqrt(x^4+2*a*x^3+2*b*x^2+2*a*x+1)",                         // prefactor is not invariant
		"(1-x^2)/((x^2+2*a*x+1)*sqrt(x^4+2*a*x^3+2*b*x^2+3*a*x+1))",   // no reciprocal symmetry
		"1+(1-x^2)/((x^2+2*a*x+1)*sqrt(x^4+2*a*x^3+2*b*x^2+2*a*x+1))", // nonzero rational part
	} {
		p, errs := parser.Parse(expr)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		if answer, ok := tryIntegrateReciprocalQuarticRadical(p, "x"); ok {
			t.Fatalf("claimed unsupported reduction: %s -> %s", expr, answer)
		}
	}
}

func TestReciprocalQuartic_ParametricPublicRoute(t *testing.T) {
	const expr = "(1-x^2)/((1+2*a*x+x^2)*sqrt(1+2*a*x+2*b*x^2+2*a*x^3+x^4))"
	answer, err := IntegrateStringWithParams(expr, "x", []string{"a", "b"}, NoOpTracer{})
	if err != nil || answer == "" || IsNoElementaryAnswerOutput(answer) {
		t.Fatalf("%s: %v", answer, err)
	}
	v, err := verifyByComplexADAt(answer, expr, "x", map[string]complex128{"a": 1, "b": 5}, []complex128{0.3 + 0.2i, -0.7 + 0.4i})
	if err != nil || v.checked != 2 || v.worst > 1e-10 {
		t.Fatalf("printed public answer: %+v, %v; %s", v, err, answer)
	}
}

// Independent numerator, pole, and quartic coefficients exercise the coefficient
// field rather than only the parameter relationships in the reported integrand.
func TestReciprocalQuartic_IndependentCoefficients(t *testing.T) {
	for _, delta := range []int{1, -1} {
		expr := fmt.Sprintf("k*(%d-x^2)/((x^2+h*x+%d)*sqrt(c*x^4+d*x^3+j*x^2+%d*d*x+c))", delta, delta, delta)
		p, errs := parser.Parse(expr)
		if len(errs) != 0 {
			t.Fatal(errs)
		}
		answer, ok := tryIntegrateReciprocalQuarticRadical(p, "x")
		if !ok {
			t.Fatalf("route declined: %s", expr)
		}
		v, err := verifyByComplexADAt(answer, expr, "x", map[string]complex128{"k": 2, "h": 3, "c": 2, "d": 5, "j": 11}, []complex128{0.3 + 0.2i, -0.7 + 0.4i, 1.8 - 0.3i, -2.1 - 0.2i})
		if err != nil || v.checked != 4 || v.worst > 1e-10 {
			t.Fatalf("printed answer: %+v, %v; %s", v, err, answer)
		}
	}
}
