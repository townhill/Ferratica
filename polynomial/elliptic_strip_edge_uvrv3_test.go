package polynomial

import (
	"fmt"
	"math"
	"math/cmplx"
	"testing"
)

// Ferratica-uvrv3: elliptic_e(phi, m) with Re phi = pi/2 + k*pi off the real axis is on a cut. cos(pi/2) = 6e-17
// in floating point, and that rounding error chose the side: value and derivative came from different sides, and the
// check on the real line rejected the integral of (a+b*cosh(x))^(1/2), whose angle is on that line for b < 0.

func TestEllipticIntegralsDeclineWhereRoundingChoosesTheSide(t *testing.T) {
	for k := -3; k <= 3; k++ {
		for _, y := range []float64{-1.3, -0.14, 0.14, 1.3} {
			for _, m := range []float64{-2, 0.4, 3.86} {
				edge := complex((float64(k)+0.5)*math.Pi, y)
				if v, ok := cmplxEllipticEComplexM(edge, complex(m, 0)); ok {
					t.Errorf("elliptic_e(%v, %v) = %v on the cut", edge, m, v)
				}
				// Beside the cut the value has the derivative that ellipticRadicand gives.
				beside, h := edge+0.01, complex(0, 1e-5)
				up, ok1 := cmplxEllipticEComplexM(beside+h, complex(m, 0))
				down, ok2 := cmplxEllipticEComplexM(beside-h, complex(m, 0))
				if !ok1 || !ok2 {
					t.Errorf("elliptic_e has no value beside the cut at %v, m = %v", beside, m)
					continue
				}
				got, want := (up-down)/(2*h), cmplx.Sqrt(ellipticRadicand(beside, complex(m, 0)))
				if cmplx.Abs(got-want) > 1e-7*(1+cmplx.Abs(want)) {
					t.Errorf("D elliptic_e(%v, %v) = %v, the difference quotient is %v", beside, m, want, got)
				}
			}
		}
	}
}

// At phi = i*y + k*pi and m < 0 the root is that of a negative real number, +i*sqrt|D|, for every k.
func TestEllipticRadicandAtWholePeriods(t *testing.T) {
	for k := -3; k <= 3; k++ {
		for _, y := range []float64{-2, 2} {
			d := ellipticRadicand(complex(float64(k)*math.Pi, y), -2)
			if real(d) >= 0 || imag(d) != 0 || math.Signbit(imag(d)) {
				t.Errorf("k = %d, y = %v: D = %v, want a negative real number", k, y, d)
			}
		}
	}
}

func TestEllipticAnswersOfCoshAreKept(t *testing.T) {
	const edgeAnswer = "(-2)*i*sqrt(a+b*cosh(x))/sqrt((a+b*cosh(x))/(a+sqrt(b^2)))*elliptic_e(i*(x+log(b/sqrt(b^2)))/2, 2*sqrt(b^2)/(a+sqrt(b^2)))"
	if refuted, why := preExactIndependentRefutationLimits("sqrt(a+b*cosh(x))", edgeAnswer, "x", []string{"a", "b"}, preExactVetoLimits); refuted {
		t.Errorf("a right answer was refuted: %s", why)
	}
	if refuted, _ := preExactIndependentRefutationLimits("sqrt(a+b*cosh(x))", "2*"+edgeAnswer, "x", []string{"a", "b"}, preExactVetoLimits); !refuted {
		t.Error("twice the answer was not refuted")
	}
	for _, integrand := range []string{"(a+b*cosh(c+d*x))^(1/2)", "1/sqrt(a+b*cosh(x))", "sqrt(a+b*sinh(x))"} {
		if outcome := s180nOutcome(t, integrand, "a", "b", "c", "d"); outcome.Status != IntegrationStatusSuccess {
			t.Errorf("%s: %s", integrand, fmt.Sprint(outcome.Status, " ", outcome.Formatted))
		}
	}
}

// The value evaluator takes the limit from inside the strip there, as it does for elliptic_f.
func TestEllipticEOnTheStripEdgeIsTheLimitFromInside(t *testing.T) {
	const inside = 1e-7
	for k := -2; k <= 2; k++ {
		for _, y := range []float64{-1.3, -0.14, 0.14, 1.3} {
			for _, m := range []float64{-2, 0.4, 1, 3.86} {
				edge := complex((float64(k)+0.5)*math.Pi, y)
				got, ok := ellipticEStripEdge(edge, complex(m, 0))
				want, okInside := cmplxEllipticEComplexM(edge-inside, complex(m, 0))
				if !ok || !okInside {
					t.Errorf("elliptic_e(%v, %v): no value on the edge (%v) or beside it (%v)", edge, m, ok, okInside)
					continue
				}
				if cmplx.Abs(got-want) > 1e-6*(1+cmplx.Abs(want)) {
					t.Errorf("elliptic_e(%v, %v) = %v, the limit from inside is %v", edge, m, got, want)
				}
			}
		}
	}
}
