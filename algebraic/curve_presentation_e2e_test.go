package algebraic_test

import (
	"regexp"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-kxyhr. The verdict on an integrand over a radical of exponentials must not
// depend on how the exponent is written. The builder reads exp(x*log(x) - x) as the quotient
// exp(x*log(x))/exp(x) of two generators, and the curve y^2 = x^2 + t2/t3 then sits over the top
// exponential t3 with a pole there and a second exponential below. The integrand lies in
// k(theta)(y) with theta = t2/t3 alone, where y^2 = x^2 + theta is integral over k[theta]
// (Bronstein 1990, p.130), and that is the curve the mixed case decides.

func curvePresentationOutcome(t *testing.T, expr string) *polynomial.IntegrationOutcome {
	t.Helper()
	o, err := polynomial.IntegrateExpr(expr, "x", nil)
	if err != nil || o == nil {
		t.Fatalf("IntegrateExpr(%s): outcome %v, error %v", expr, o, err)
	}
	return o
}

func requireCertifiedLogarithm(t *testing.T, expr string) {
	t.Helper()
	checkRenderedPrimitive(t, expr, certifiedLogarithm(t, expr))
}

func certifiedLogarithm(t *testing.T, expr string) string {
	t.Helper()
	return certifiedLogarithmOf(t, curvePresentationOutcome(t, expr))
}

func certifiedLogarithmOf(t *testing.T, o *polynomial.IntegrationOutcome) string {
	t.Helper()
	if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
		o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || !strings.Contains(o.Formatted, "log(") {
		t.Fatalf("want an exactly certified logarithm, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
	}
	return o.Formatted
}

// decayingRadicandSamples are points where float64 can evaluate log((y - x)/(y + x)) for
// y^2 = x^2 + g with g decaying: y - x is about g/(2x), and at the default samples x = 3.6, 4.8 and
// 6.1 it is a difference of numbers that agree to ten digits or more, so the finite check reports a
// defect of 1e-7 to 1e-4 for a correct answer. The three answers it flagged there, for
// g = 1/exp(x^2), 1/(1+exp(x)) and 1/(1+exp(x))^2, differentiate to their integrands to better than
// 1e-66 at 80 digits (mpmath, 2026-12-24). Every point is above 1, so log(x) > 0 as well.
var decayingRadicandSamples = []float64{1.15, 1.3, 1.5, 1.7, 1.9, 2.1, 2.3, 2.6}

// Every integrand is (x*g'/g - n)/y with y^n = x^n + g, the derivative of a sum of logarithms of
// y - w*x over the n-th roots of unity w. g is one exponential written as a product or quotient.
func TestCurvePresentationExponentialQuotientUnderRadical(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)/sqrt(x^2+exp(x*log(x)-x))", // the reported integral
		"(x*log(x)-2)/sqrt(x^2+exp(x*log(x))/exp(x))",
		"(x*log(x)-2)/sqrt(x^2+exp(-x)*exp(x*log(x)))",
		"(x*log(x)-2)/sqrt(x^2+x^x/exp(x))",
		"(x*log(x)-2)/sqrt(x^2+2*exp(x*log(x)-x))",
		"(x*log(x)-x-2)/sqrt(x^2+exp(x*log(x)-2*x))", // the bead's variation
		"(2*x^2-x-2)/sqrt(x^2+exp(x^2)/exp(x))",
		"(-2*x*log(x)-2)/sqrt(x^2+exp(2*x)/exp(x*log(x))^2)",
		// Three exponentials whose product is one.
		"(3*x^3+2*x^2-x-2)/sqrt(x^2+exp(x^3)*exp(x^2)/exp(x))",
		"(x*log(x)+2*x^2-2)/sqrt(x^2+exp(x*log(x)+x^2-x))",
		// A cube root.
		"(x*log(x)-3)/(x^3+exp(x*log(x)-x))^(1/3)",
		"(2*x^2-x-3)/(x^3+exp(x^2)/exp(x))^(1/3)",
	} {
		t.Run(expr, func(t *testing.T) { requireCertifiedLogarithm(t, expr) })
	}
}

// The radicand is homogeneous in the exponentials: y = exp(x)*Y with Y^2 = x^2 + theta, and the
// integrand is free of exp(x) once it is written with Y.
func TestCurvePresentationHomogeneousRadicand(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)*exp(x)/sqrt(x^2*exp(2*x)+exp(x*log(x)+x))",
		"(x*log(x)-2)*exp(x/2)/sqrt(x^2*exp(x)+exp(x*log(x)))",
	} {
		t.Run(expr, func(t *testing.T) { requireCertifiedLogarithm(t, expr) })
	}
}

// A generator that is not integral over k[theta] (Bronstein 1990, p.130): a pole at theta = 0, which
// the other orientation exp(-eta) removes, and a pole at a normal place, which a common denominator
// removes; over an exponential and over a logarithm, alone and together with a regrouping.
func TestCurvePresentationIntegralModel(t *testing.T) {
	for _, expr := range []string{
		"(-x-2)/sqrt(x^2+1/exp(x))",
		"(-2*x^2-2)/sqrt(x^2+1/exp(x^2))",
		"(-x*log(x)-x-2)/sqrt(x^2+1/exp(x*log(x)))",
		"(-x*log(x)*exp(x*log(x)-x)/(1+exp(x*log(x)-x))-2)/sqrt(x^2+1/(1+exp(x*log(x)-x)))",
		"(-x*log(x)*exp(x*(log(x)-1))/(1+exp(x*(log(x)-1)))-2)/sqrt(x^2+1/(1+exp(x*(log(x)-1))))",
		"(-x*exp(x)*exp(exp(x))/(1+exp(exp(x)))-2)/sqrt(x^2+1/(1+exp(exp(x))))",
		"(-x*exp(x)/(1+exp(x))-2)/sqrt(x^2+1/(1+exp(x)))",
		"(x/(1+exp(x))-2)/sqrt(x^2+exp(x)/(1+exp(x)))",
		"(-2*x*exp(x)/(1+exp(x))-2)/sqrt(x^2+1/(1+exp(x))^2)",
		"(-1/log(x)-2)/sqrt(x^2+1/log(x))",
		"(-1/(1+log(x))-2)/sqrt(x^2+1/(1+log(x)))",
		"(-x*(2*x-1)*(exp(x^2)/exp(x))/(1+exp(x^2)/exp(x))-2)/sqrt(x^2+1/(1+exp(x^2)/exp(x)))",
		"(-1/log(x)-2)*exp(x)/sqrt(x^2*exp(2*x)+exp(2*x)/log(x))",
		"(-1/(1+log(x))-2)*exp(x^2)/sqrt(x^2*exp(2*x^2)+exp(2*x^2)/(1+log(x)))",
	} {
		t.Run(expr, func(t *testing.T) {
			checkRenderedPrimitiveAt(t, expr, certifiedLogarithm(t, expr), decayingRadicandSamples)
		})
	}
}

// A regrouped exponential under a radicand with an irreducible quadratic in it: the integrand's
// denominator theta^2 + theta + 1 splits over Q(sqrt(-3)), which other routes adjoin to the field.
func TestCurvePresentationQuadraticInTheExponential(t *testing.T) {
	requireCertifiedLogarithm(t, "(x*(2*x-1)*(2*(exp(x^2)/exp(x))^2+exp(x^2)/exp(x))/((exp(x^2)/exp(x))^2+exp(x^2)/exp(x)+1)-2)/sqrt(x^2+(exp(x^2)/exp(x))^2+exp(x^2)/exp(x)+1)")
}

// A bare power of the exponential under the radical (Ferratica-kxyhr.1): the radicand has a
// pole at theta = 0, as every radical of cosh(x) = (E + 1/E)/2 has, and the generators of the tower
// are already the right ones. Each integrand is (x*g'/g - 2)/y with y = sqrt(c^2*x^2 + g), the
// derivative of (1/c)*log((y - c*x)/(y + c*x)). The mixed case decides it on the integral model
// Y = theta^c * y (Bronstein 1990, p.130).
func TestCurvePresentationBarePowerOfAnExponential(t *testing.T) {
	for _, expr := range []string{
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))", // the bead's row
		"(x*(exp(x)-exp(-x))/(exp(x)+exp(-x))-2)/sqrt(x^2+exp(x)+exp(-x))",
		"(x*(exp(x)-2/exp(x))/(exp(x)+2/exp(x))-2)/sqrt(x^2+exp(x)+2/exp(x))",
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+3*exp(x)+3/exp(x))",
		"(x*(exp(x)-1/exp(x))/(2+exp(x)+1/exp(x))-2)/sqrt(x^2+2+exp(x)+1/exp(x))",
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(4*x^2+exp(x)+1/exp(x))",
		"(x*(log(x)+1)*(exp(x*log(x))-1/exp(x*log(x)))/(exp(x*log(x))+1/exp(x*log(x)))-2)/sqrt(x^2+exp(x*log(x))+1/exp(x*log(x)))",
		// Another exponent, and a pole of order two and of order three at theta = 0.
		"(x*(2*x*exp(x^2)-2*x/exp(x^2))/(exp(x^2)+1/exp(x^2))-2)/sqrt(x^2+exp(x^2)+1/exp(x^2))",
		"(x*(exp(x)-2/exp(x)^2)/(exp(x)+1/exp(x)^2)-2)/sqrt(x^2+exp(x)+1/exp(x)^2)",
		"(x*(exp(x)-3/exp(x)^3)/(exp(x)+1/exp(x)^3)-2)/sqrt(x^2+exp(x)+1/exp(x)^3)",
	} {
		t.Run(expr, func(t *testing.T) { requireCertifiedLogarithm(t, expr) })
	}
}

// Curves free of x: y^2 = (E + 1/E)/2 and its siblings, the radicals of cosh(x) and sinh(x) with
// constant coefficients. With x in the integrand the bare-power call is the first time the
// exponential mixed case sees such a curve (without x the integrator divides by D(E) and runs
// Trager's algorithm with d/dE, algebraic/base_derivation_rewrite.go). An exact derivative must
// never come back as a proof, the logarithm is new, and the two proofs are of integrands with a
// simple pole in x or a factor x that no elementary term on the curve produces.
func TestCurvePresentationBarePowerOnACurveFreeOfX(t *testing.T) {
	const c, s = "((exp(x)+1/exp(x))/2)", "((exp(x)-1/exp(x))/2)"
	for _, expr := range []string{
		"(4*x*" + c + "+x^2*" + s + ")/(2*sqrt(" + c + "))",     // D(x^2*sqrt(cosh(x)))
		"(4*x*" + s + "+x^2*" + c + ")/(2*sqrt(" + s + "))",     // D(x^2*sqrt(sinh(x)))
		"(x*" + s + "+2*" + c + ")/sqrt(" + c + ")",             // D(2*x*sqrt(cosh(x)))
		c + "^(1/3)+x*" + s + "/(3*" + c + "^(2/3))",            // D(x*cosh(x)^(1/3))
		"(" + s + "/(2*sqrt(" + c + "))+1)/(sqrt(" + c + ")+x)", // D(log(sqrt(cosh(x))+x))
	} {
		t.Run("derivative "+expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary {
				t.Fatalf("want the antiderivative, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			checkRenderedPrimitive(t, expr, o.Formatted)
		})
	}
	// D(log((y - x)/(y + x))) with y^2 = cosh(x): undecided before Ferratica-kxyhr.1.
	logRow := "(x*" + s + "-2*" + c + ")/((" + c + "-x^2)*sqrt(" + c + "))"
	t.Run("logarithm "+logRow, func(t *testing.T) { requireCertifiedLogarithm(t, logRow) })
	for _, expr := range []string{
		"x/sqrt(exp(x)+1/exp(x))",
		"1/((x-1)*sqrt(exp(x)+1/exp(x)))",
	} {
		t.Run("proof "+expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("want a proof that no elementary integral exists, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// The same integrals written with cosh and sinh: the integrator rewrites them to exponentials, and
// the core's exact certificate holds for the rewritten integrand (Ferratica-ouwe9; it used
// to be dropped there, and these logarithms came back unverified and unsupported).
func TestCurvePresentationBarePowerInHyperbolicSpelling(t *testing.T) {
	for _, expr := range []string{
		"(x*sinh(x)/cosh(x)-2)/sqrt(x^2+cosh(x))",
		"(x*cosh(x)/sinh(x)-2)/sqrt(x^2+sinh(x))",
		"(x*sinh(x)/cosh(x)-2)/sqrt(x^2+2*cosh(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.ExactResult == nil || o.ExactResult.WorkingNum == nil {
				t.Fatalf("the hyperbolic rewrite did not run; the test proves nothing about it")
			}
			checkRenderedPrimitiveAt(t, expr, certifiedLogarithmOf(t, o), decayingRadicandSamples)
			requireCoreCertificate(t, o)
		})
	}
}

// Rows the engine does not decide yet. Each integrand is (x*g'/g - n)/y with y^n = c^n*x^n + g, the
// derivative of a sum of logarithms, so whatever comes back must not be a proof that no elementary
// integral exists.
// The remaining cases have a parameter in the radicand or a cube root.
func TestCurvePresentationOpenRowsAreNeverProofs(t *testing.T) {
	for _, expr := range []string{
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(a^2*x^2+exp(x)+1/exp(x))",
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-3)/(x^3+exp(x)+1/exp(x))^(1/3)",
	} {
		t.Run(expr, func(t *testing.T) {
			if o := curvePresentationOutcome(t, expr); o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("an integrand with an elementary integral was proved to have none: %s", o.Formatted)
			}
		})
	}
}

// The proof that no elementary integral exists is a statement about the element, so it must be
// reached in every spelling too. The last two are proved on the integral model alone, by the
// exponential and the logarithmic mixed case (Bronstein 1990, Props 2.22-2.24 and Prop 2.15).
func TestCurvePresentationKeepsNonElementaryProofs(t *testing.T) {
	for _, expr := range []string{
		"1/((exp(x*log(x)-x)-1)*sqrt(x^2+exp(x*log(x)-x)))",
		"1/((exp(x^2)/exp(x)-1)*sqrt(x^2+exp(x^2)/exp(x)))",
		"sqrt(x+1/(1+exp(x)))",
		"sqrt(x+1/log(x))",
		// A bare power: the mixed case reaches its proof on the integral model
		// (Ferratica-kxyhr.1). The second is the logarithm of
		// TestCurvePresentationBarePowerOfAnExponential plus the first.
		"1/sqrt(x^2+exp(x)+1/exp(x))",
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-1)/sqrt(x^2+exp(x)+1/exp(x))",
		"sqrt(x^2+exp(x)+1/exp(x))",
		"1/((exp(x)-1)*sqrt(x^2+exp(x)+1/exp(x)))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("want a proof that no elementary integral exists, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// The two spellings of each pair denote one element, so they get one verdict, whatever it is. The
// pairs cover a decided logarithm, a proved obstruction and integrands the core leaves undecided:
// the second presentation must not turn an undecided integrand into a proof either way.
func TestCurvePresentationVerdictIsIndependentOfSpelling(t *testing.T) {
	for _, pair := range [][2]string{
		{"(x*log(x)-2)/sqrt(x^2+exp(x*(log(x)-1)))", "(x*log(x)-2)/sqrt(x^2+exp(x*log(x)-x))"},
		{"1/((exp(x*(log(x)-1))-1)*sqrt(x^2+exp(x*(log(x)-1))))", "1/((exp(x*log(x)-x)-1)*sqrt(x^2+exp(x*log(x)-x)))"},
		{"1/sqrt(x^2+exp(x*(log(x)-1)))", "1/sqrt(x^2+exp(x*log(x)-x))"},
		{"sqrt(x^2+exp(x*(log(x)-1)))", "sqrt(x^2+exp(x*log(x)-x))"},
		{"(x*log(x)-1)/sqrt(x^2+exp(x*(log(x)-1)))", "(x*log(x)-1)/sqrt(x^2+exp(x*log(x)-x))"},
		{"(x^2-x-2)/sqrt(x^2+exp(x^2-x))", "(x^2-x-2)/sqrt(x^2+exp(x^2)/exp(x))"},
		// A parameter in the radicand: (1/a)*log((y - a*x)/(y + a*x)).
		{"(x*log(x)-2)/sqrt(a^2*x^2+exp(x*(log(x)-1)))", "(x*log(x)-2)/sqrt(a^2*x^2+exp(x*log(x)-x))"},
		// A bare power, and its integral model Y = exp(x)*y typed directly (kxyhr.1): a logarithm,
		// a proof, a parameter, and a logarithm over a lower log generator.
		{"(x*(exp(x)^2-1)/(exp(x)^2+1)-2)*exp(x)/sqrt(exp(x)^3+x^2*exp(x)^2+exp(x))", "(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))"},
		{"exp(x)/sqrt(exp(x)^3+x^2*exp(x)^2+exp(x))", "1/sqrt(x^2+exp(x)+1/exp(x))"},
		{"(x*(exp(x)^2-1)/(exp(x)^2+1)-2)*exp(x)/sqrt(exp(x)^3+a^2*x^2*exp(x)^2+exp(x))", "(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(a^2*x^2+exp(x)+1/exp(x))"},
		{"(x*(log(x)+1)*(exp(x*log(x))^2-1)/(exp(x*log(x))^2+1)-2)*exp(x*log(x))/sqrt(exp(x*log(x))^3+x^2*exp(x*log(x))^2+exp(x*log(x)))",
			"(x*(log(x)+1)*(exp(x*log(x))-1/exp(x*log(x)))/(exp(x*log(x))+1/exp(x*log(x)))-2)/sqrt(x^2+exp(x*log(x))+1/exp(x*log(x)))"},
	} {
		t.Run(pair[1], func(t *testing.T) {
			one, other := curvePresentationOutcome(t, pair[0]), curvePresentationOutcome(t, pair[1])
			if one.Semantics != other.Semantics {
				t.Fatalf("%s is %s/%s and %s is %s/%s", pair[0], one.Status, one.Semantics, pair[1], other.Status, other.Semantics)
			}
		})
	}
}

// A numerator that is not a constant multiple of x*g'/g - 2 has no such logarithm: an answer that
// any spelling returns must still differentiate to the integrand.
func TestCurvePresentationRejectsWrongNumerator(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-1)/sqrt(x^2+exp(x*log(x)-x))",
		"(x*log(x)-2)/sqrt(x^2+exp(x*log(x)-2*x))",
		"(-x-1)/sqrt(x^2+1/exp(x))",
		"(-1/log(x)-1)/sqrt(x^2+1/log(x))",
		"(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-3)/sqrt(x^2+exp(x)+1/exp(x))",
		"(x*(exp(x)+1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := curvePresentationOutcome(t, expr)
			if o.Status == polynomial.IntegrationStatusSuccess {
				checkRenderedPrimitive(t, expr, o.Formatted)
			}
		})
	}
}

// Presentations the stage must leave alone keep their answers.
func TestCurvePresentationLeavesGoodPresentationsAlone(t *testing.T) {
	for _, expr := range []string{
		"(x*log(x)-2)/sqrt(x^2+exp(x*(log(x)-1)))",
		"(2*x^2-x-2)/sqrt(x^2+exp(x^2-x))",
		"(-x-2)/sqrt(x^2+exp(-x))",
		"(x-2)/sqrt(x^2+exp(x))",
		"(2*x-2)/sqrt(x^2+exp(x)^2)",
	} {
		t.Run(expr, func(t *testing.T) { requireCertifiedLogarithm(t, expr) })
	}
}

func curvePresentationStepTexts(s *polynomial.DerivationStep) []string {
	texts := []string{s.Why, s.Failure, s.Deviation}
	for _, group := range [][]polynomial.NamedValue{s.Input, s.Output} {
		for _, v := range group {
			texts = append(texts, v.Name, v.Value.Tower, v.Value.Values)
		}
	}
	for _, w := range s.Work {
		texts = append(texts, w.Equation, w.Value)
	}
	return texts
}

// walkCurvePresentationSteps calls visit on every step, with whether it lies at or below the step
// that introduces the second presentation.
func walkCurvePresentationSteps(steps []*polynomial.DerivationStep, inside bool, visit func(s *polynomial.DerivationStep, inside bool)) {
	for _, s := range steps {
		in := inside || s.ID == "alg.presentation"
		visit(s, in)
		walkCurvePresentationSteps(s.Children, in, visit)
	}
}

// Steps mode. The run in the second presentation records its steps in the subfield's generators, so
// the derivation must introduce them: one step defines them, the steps that use them are nested
// below it, and no step outside it mentions them. An attempt that decides nothing leaves no step.
func TestCurvePresentationStepsDefineTheSubfield(t *testing.T) {
	rep, err := polynomial.IntegrateSteps("(x*log(x)-2)/sqrt(x^2+exp(x*log(x)-x))", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil || rep == nil || rep.Derivation == nil {
		t.Fatalf("no derivation: %v", err)
	}
	if rep.Derivation.Verdict != polynomial.DerivationElementary {
		t.Fatalf("verdict %s (%s)", rep.Derivation.Verdict, rep.Derivation.StoppedAt)
	}
	var defined []string
	nested := 0
	walkCurvePresentationSteps(rep.Derivation.Steps, false, func(s *polynomial.DerivationStep, inside bool) {
		switch {
		case s.ID == "alg.presentation":
			for _, w := range s.Work {
				if w.Equation != "relation" {
					defined = append(defined, w.Equation)
				}
			}
			if len(s.Output) == 0 {
				t.Fatal("the step of the second presentation records no result")
			}
		case inside:
			nested++
		}
	})
	if len(defined) < 2 {
		t.Fatalf("the derivation does not define the exponential and the generator of the subfield: %v", defined)
	}
	if nested == 0 {
		t.Fatal("no step is nested below the second presentation")
	}
	for _, name := range defined {
		mention := regexp.MustCompile(`\b` + regexp.QuoteMeta(name) + `\b`)
		used := false
		walkCurvePresentationSteps(rep.Derivation.Steps, false, func(s *polynomial.DerivationStep, inside bool) {
			for _, text := range curvePresentationStepTexts(s) {
				if !mention.MatchString(text) {
					continue
				}
				if !inside {
					t.Fatalf("step %s uses %s outside the step that defines it: %s", s.ID, name, text)
				}
				used = used || s.ID != "alg.presentation"
			}
		})
		if name != defined[len(defined)-1] && !used {
			t.Fatalf("no nested step uses the exponential %s the derivation defines", name)
		}
	}

	// The parameter in the radicand keeps this row undecided; without it the integral is proved
	// non-elementary (Ferratica-fk3ju).
	rep, err = polynomial.IntegrateSteps("x/sqrt(a^2*x^2+exp(x*log(x)-x))", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil || rep == nil || rep.Derivation == nil {
		t.Fatalf("no derivation: %v", err)
	}
	walkCurvePresentationSteps(rep.Derivation.Steps, false, func(s *polynomial.DerivationStep, inside bool) {
		if inside {
			t.Fatalf("an attempt that decided nothing left the step %s in the derivation", s.ID)
		}
	})
}

// Steps mode on a bare power (Ferratica-kxyhr.1): the derivation ends with the logarithm,
// the step of the second presentation defines the rescaled generator and records the result, and no
// step outside it mentions that generator.
func TestCurvePresentationStepsOfABarePower(t *testing.T) {
	rep, err := polynomial.IntegrateSteps("(x*(exp(x)-1/exp(x))/(exp(x)+1/exp(x))-2)/sqrt(x^2+exp(x)+1/exp(x))", "x", polynomial.AlgebraicLogDisplayExplicit)
	if err != nil || rep == nil || rep.Derivation == nil {
		t.Fatalf("no derivation: %v", err)
	}
	if rep.Derivation.Verdict != polynomial.DerivationElementary {
		t.Fatalf("verdict %s (%s)", rep.Derivation.Verdict, rep.Derivation.StoppedAt)
	}
	var defined []string
	walkCurvePresentationSteps(rep.Derivation.Steps, false, func(s *polynomial.DerivationStep, _ bool) {
		if s.ID != "alg.presentation" {
			return
		}
		for _, w := range s.Work {
			if w.Equation != "relation" {
				defined = append(defined, w.Equation)
			}
		}
		if len(s.Output) == 0 {
			t.Fatal("the step of the second presentation records no result")
		}
	})
	if len(defined) == 0 {
		t.Fatal("the derivation does not define the rescaled generator")
	}
	generator := regexp.MustCompile(`\b` + regexp.QuoteMeta(defined[len(defined)-1]) + `\b`)
	walkCurvePresentationSteps(rep.Derivation.Steps, false, func(s *polynomial.DerivationStep, inside bool) {
		for _, text := range curvePresentationStepTexts(s) {
			if generator.MatchString(text) && !inside {
				t.Fatalf("step %s uses %s outside the step that defines it: %s", s.ID, defined[len(defined)-1], text)
			}
		}
	})
}
