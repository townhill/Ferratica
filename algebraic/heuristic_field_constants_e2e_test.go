package algebraic_test

import "testing"

// Ferratica-11w7i. The exact core integrates these over Q. The string pipeline then ran the
// parallel-Risch heuristic, which split the irreducible quadratic in the integrand's denominator
// (exp(x)^2 + exp(x) + 1, exp(x)^2 + 1, exp(x)^2 + 2) over the algebraic closure, adjoined its
// root to the request's field and declined. The pipeline's own Integrate ran over Q(sqrt(-3)) or
// Q(i): the algebraic-core memo missed, the residues split into other orbits, and the exponential
// mixed case no longer decided. The answer was reported undecided, after 18 s to 25 s.
//
// Every integrand is (x*g'/g - 2)/y with y^2 = x^2 + g, the derivative of log((y - x)/(y + x)).
//
// The second pass must reproduce the answer itself. The service also keeps a verified answer of the
// core when the second pass ends without one (polynomial/exact_core_answer_kept.go), and with the
// constants left on the field that rule acts on every row here, after 10 s to 17 s instead of 6 s:
// its trace step is the sign that the field was not restored.
func TestHeuristicDeclineKeepsTheExactCoreAnswer(t *testing.T) {
	for _, expr := range []string{
		// The reported row: g = 1/exp(x) + exp(x)/(exp(x) + 1).
		"(x*((exp(x)+2*exp(x)^2)/(exp(x)^2+exp(x)+1)-1-exp(x)/(exp(x)+1))-2)/sqrt(x^2+1/exp(x)+exp(x)/(exp(x)+1))",
		// g = (exp(x)^2 + 1)/(exp(x) + 1): the heuristic adjoins sqrt(-4).
		"(x*(2*exp(x)^2/(exp(x)^2+1)-exp(x)/(exp(x)+1))-2)/sqrt(x^2+(exp(x)^2+1)/(exp(x)+1))",
		// g = (exp(x)^2 + 2)/(exp(x) + 1): sqrt(-8).
		"(x*(2*exp(x)^2/(exp(x)^2+2)-exp(x)/(exp(x)+1))-2)/sqrt(x^2+(exp(x)^2+2)/(exp(x)+1))",
		// g = (exp(x)^2 + exp(x) + 1)/(exp(x) + 2): sqrt(-3) again, over another denominator.
		"(x*((2*exp(x)^2+exp(x))/(exp(x)^2+exp(x)+1)-exp(x)/(exp(x)+2))-2)/sqrt(x^2+(exp(x)^2+exp(x)+1)/(exp(x)+2))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			checkRenderedPrimitive(t, expr, certifiedLogarithmOf(t, o))
			for _, e := range o.Trace {
				if e.Title == "Exact core answer kept" {
					t.Fatalf("the second pass lost the answer and the service put the core's back: the heuristic's constants were left on the request's field")
				}
			}
		})
	}
}

// Rows of the same family that were already answered keep their answers: the quadratic is in the
// radicand itself, the curve is integral as built, and the answer needs no constant.
func TestHeuristicDeclineLeavesAnsweredRowsAlone(t *testing.T) {
	for _, expr := range []string{
		"(x*(2*exp(x)^2+exp(x))/(exp(x)^2+exp(x)+1)-2)/sqrt(x^2+exp(x)^2+exp(x)+1)",
		"(2*x*exp(x)^2/(exp(x)^2+1)-2)/sqrt(x^2+exp(x)^2+1)",
		"((2*log(x)+1)/(log(x)^2+log(x)+1)-2)/sqrt(x^2+log(x)^2+log(x)+1)",
	} {
		t.Run(expr, func(t *testing.T) { requireCertifiedLogarithm(t, expr) })
	}
}
