package polynomial

import "testing"

// Hyperbolic functions of a Moebius argument (RUBI 6.1.5 and 6.2.5, batch 16): sinh(a/(c+d*x))^n,
// sinh((a+b*x)/(c+d*x))^n and sinh(e+f*(a+b*x)/(c+d*x))^n returned Undecided because the
// Moebius-argument substitution of integrate_trig_mobius_argument.go accepted circular trig calls
// only. With u = g(x), x = X(u) a rational function of u, the image sinh(u)^n*S(X(u))*X'(u) is one
// exponential monomial over K(u), whose Ei/Shi/Chi primitives the exponential-carrier split finds.
// Each answer is compared with RUBI's reference exactly as the RUBI harness does.
func TestMobiusArgumentHyperbolicRubiRows(t *testing.T) {
	rows := []struct {
		integrand, expected, source string
		params                      []string
	}{
		{"sinh(a/(c+d*x))", "-a*Chi(a/(c+d*x))/d+(c+d*x)*sinh(a/(c+d*x))/d", "HyperbolicFunctions61HyperbolicSine613Parametric:288", []string{"a", "c", "d"}},
		{"sinh(a/(c+d*x))^2", "-a*Shi(2*a/(c+d*x))/d+(c+d*x)*sinh(a/(c+d*x))^2/d", "HyperbolicFunctions61HyperbolicSine613Parametric:289", []string{"a", "c", "d"}},
		{"sinh(a/(c+d*x))^3", "3/4*a*Chi(a/(c+d*x))/d-3/4*a*Chi(3*a/(c+d*x))/d+(c+d*x)*sinh(a/(c+d*x))^3/d", "HyperbolicFunctions61HyperbolicSine613Parametric:290", []string{"a", "c", "d"}},
		{"sinh(b*x/(c+d*x))", "b*c*Chi(b*c/(d*(c+d*x)))*cosh(b/d)/d^2-b*c*Shi(b*c/(d*(c+d*x)))*sinh(b/d)/d^2+(c+d*x)*sinh(b*x/(c+d*x))/d", "HyperbolicFunctions61HyperbolicSine613Parametric:291", []string{"b", "c", "d"}},
		{"sinh(b*x/(c+d*x))^2", "-b*c*cosh(2*b/d)*Shi(2*b*c/(d*(c+d*x)))/d^2+b*c*Chi(2*b*c/(d*(c+d*x)))*sinh(2*b/d)/d^2+(c+d*x)*sinh(b*x/(c+d*x))^2/d", "HyperbolicFunctions61HyperbolicSine613Parametric:292", []string{"b", "c", "d"}},
		{"sinh(b*x/(c+d*x))^3", "-3/4*b*c*Chi(b*c/(d*(c+d*x)))*cosh(b/d)/d^2+3/4*b*c*Chi(3*b*c/(d*(c+d*x)))*cosh(3*b/d)/d^2+3/4*b*c*Shi(b*c/(d*(c+d*x)))*sinh(b/d)/d^2-3/4*b*c*Shi(3*b*c/(d*(c+d*x)))*sinh(3*b/d)/d^2+(c+d*x)*sinh(b*x/(c+d*x))^3/d", "HyperbolicFunctions61HyperbolicSine613Parametric:293", []string{"b", "c", "d"}},
		{"sinh((a+b*x)/(c+d*x))", "(b*c-a*d)*Chi((b*c-a*d)/(d*(c+d*x)))*cosh(b/d)/d^2-(b*c-a*d)*Shi((b*c-a*d)/(d*(c+d*x)))*sinh(b/d)/d^2+(c+d*x)*sinh((a+b*x)/(c+d*x))/d", "HyperbolicFunctions61HyperbolicSine613Parametric:294", []string{"a", "b", "c", "d"}},
		{"sinh((a+b*x)/(c+d*x))^2", "-(b*c-a*d)*cosh(2*b/d)*Shi(2*(b*c-a*d)/(d*(c+d*x)))/d^2+(b*c-a*d)*Chi(2*(b*c-a*d)/(d*(c+d*x)))*sinh(2*b/d)/d^2+(c+d*x)*sinh((a+b*x)/(c+d*x))^2/d", "HyperbolicFunctions61HyperbolicSine613Parametric:295", []string{"a", "b", "c", "d"}},
		{"sinh((a+b*x)/(c+d*x))^3", "-3/4*(b*c-a*d)*Chi((b*c-a*d)/(d*(c+d*x)))*cosh(b/d)/d^2+3/4*(b*c-a*d)*Chi(3*(b*c-a*d)/(d*(c+d*x)))*cosh(3*b/d)/d^2+3/4*(b*c-a*d)*Shi((b*c-a*d)/(d*(c+d*x)))*sinh(b/d)/d^2-3/4*(b*c-a*d)*Shi(3*(b*c-a*d)/(d*(c+d*x)))*sinh(3*b/d)/d^2+(c+d*x)*sinh((a+b*x)/(c+d*x))^3/d", "HyperbolicFunctions61HyperbolicSine613Parametric:296", []string{"a", "b", "c", "d"}},
		{"sinh(e+f*(a+b*x)/(c+d*x))", "(b*c-a*d)*f*Chi((b*c-a*d)*f/(d*(c+d*x)))*cosh(e+b*f/d)/d^2-(b*c-a*d)*f*Shi((b*c-a*d)*f/(d*(c+d*x)))*sinh(e+b*f/d)/d^2+(c+d*x)*sinh((c*e+a*f+d*e*x+b*f*x)/(c+d*x))/d", "HyperbolicFunctions61HyperbolicSine613Parametric:297", []string{"a", "b", "c", "d", "e", "f"}},
		{"sinh(e+f*(a+b*x)/(c+d*x))^2", "-(b*c-a*d)*f*cosh(2*(e+b*f/d))*Shi(2*(b*c-a*d)*f/(d*(c+d*x)))/d^2+(b*c-a*d)*f*Chi(2*(b*c-a*d)*f/(d*(c+d*x)))*sinh(2*(e+b*f/d))/d^2+(c+d*x)*sinh((c*e+a*f+d*e*x+b*f*x)/(c+d*x))^2/d", "HyperbolicFunctions61HyperbolicSine613Parametric:298", []string{"a", "b", "c", "d", "e", "f"}},
		{"sinh(e+f*(a+b*x)/(c+d*x))^3", "-3/4*(b*c-a*d)*f*Chi((b*c-a*d)*f/(d*(c+d*x)))*cosh(e+b*f/d)/d^2+3/4*(b*c-a*d)*f*Chi(3*(b*c-a*d)*f/(d*(c+d*x)))*cosh(3*(e+b*f/d))/d^2+3/4*(b*c-a*d)*f*Shi((b*c-a*d)*f/(d*(c+d*x)))*sinh(e+b*f/d)/d^2-3/4*(b*c-a*d)*f*Shi(3*(b*c-a*d)*f/(d*(c+d*x)))*sinh(3*(e+b*f/d))/d^2+(c+d*x)*sinh((c*e+a*f+d*e*x+b*f*x)/(c+d*x))^3/d", "HyperbolicFunctions61HyperbolicSine613Parametric:299", []string{"a", "b", "c", "d", "e", "f"}},
		{"cosh((a+b*x)/(c+d*x))", "(c+d*x)*cosh((a+b*x)/(c+d*x))/d-(b*c-a*d)*cosh(b/d)*Shi((b*c-a*d)/(d*(c+d*x)))/d^2+(b*c-a*d)*Chi((b*c-a*d)/(d*(c+d*x)))*sinh(b/d)/d^2", "HyperbolicFunctions62HyperbolicCosine624Parametric:261", []string{"a", "b", "c", "d"}},
		{"cosh((a+b*x)/(c+d*x))^2", "(c+d*x)*cosh((a+b*x)/(c+d*x))^2/d-(b*c-a*d)*cosh(2*b/d)*Shi(2*(b*c-a*d)/(d*(c+d*x)))/d^2+(b*c-a*d)*Chi(2*(b*c-a*d)/(d*(c+d*x)))*sinh(2*b/d)/d^2", "HyperbolicFunctions62HyperbolicCosine624Parametric:262", []string{"a", "b", "c", "d"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("%s %q: %v", row.source, row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%s %q: no antiderivative: %s", row.source, row.integrand, result)
			}
			if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
				t.Fatalf("%s %q:\n  got  %s\n  RUBI %s", row.source, row.integrand, result, row.expected)
			}
		})
	}
}

// Variations outside the corpus: exp of a Moebius argument, a shifted reciprocal under sinh and cosh,
// and a numeric Moebius map. The references are the by-hand primitives (Ei' = exp(z)/z,
// Shi' = sinh(z)/z, Chi' = cosh(z)/z, chain rule).
func TestMobiusArgumentHyperbolicExpVariations(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
	}{
		{"exp(a/x)", "x*exp(a/x)-a*Ei(a/x)", []string{"a"}},
		{"exp(x/(1+x))", "(1+x)*exp(x/(1+x))+exp(1)*Ei(-1/(1+x))", nil},
		{"sinh(1/(1+x))", "(1+x)*sinh(1/(1+x))-Chi(1/(1+x))", nil},
		{"cosh(1/(2+3*x))", "(2+3*x)*cosh(1/(2+3*x))/3-Shi(1/(2+3*x))/3", nil},
		{"cosh(a/(c+d*x))^2", "-a*Shi(2*a/(c+d*x))/d+(c+d*x)*cosh(a/(c+d*x))^2/d", []string{"a", "c", "d"}},
	}
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			result, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("%q: %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(result) {
				t.Fatalf("%q: no antiderivative: %s", row.integrand, result)
			}
			if !RubiResultEquivalent(row.integrand, "x", result, row.expected) {
				t.Fatalf("%q:\n  got      %s\n  expected %s", row.integrand, result, row.expected)
			}
		})
	}
}

// Shapes the substitution leaves to other routes: a hyperbolic function of the square root of a
// Moebius map (the Moebius-radical pullback's, Ferratica-unfbp), a linear argument, and two
// different arguments.
func TestMobiusArgumentHyperbolicDeclines(t *testing.T) {
	for _, integrand := range []string{
		"sinh(sqrt(1-a*x)/sqrt(1+a*x))^3/(1-a^2*x^2)",
		"sinh(a+b*x)^2",
		"sinh(1/x)*cosh(x)",
		"exp(a*x)/(c+d*x)",
	} {
		if _, _, ok := trigMobiusArgumentImage(mustParseExpr(t, integrand), "x", "u", []string{"a", "b", "c", "d"}); ok {
			t.Fatalf("%q: Moebius-argument substitution claimed it", integrand)
		}
	}
}
