package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
)

func TestRationalTrigPrincipalPartReconstruction(t *testing.T) {
	den, err := BuildPolyOverField(mustParseExpr(t, "x^2-1"), "x")
	if err != nil {
		t.Fatal(err)
	}
	num, err := BuildPolyOverField(mustParseExpr(t, "a+b*x"), "x")
	if err != nil {
		t.Fatal(err)
	}
	for order := 1; order <= 5; order++ {
		parts, ok := rationalTrigPrincipalParts(num, den, order)
		if !ok {
			t.Fatalf("principal parts declined order %d", order)
		}
		var terms []string
		for _, root := range []int64{-1, 1} {
			for j, part := range parts {
				c, ok := polyOverFieldEvalAST(part, ast.NewNumberLiteral(big.NewRat(root, 1)))
				if !ok {
					t.Fatal("coefficient evaluation declined")
				}
				terms = append(terms, "("+formatExpr(c)+")/(x-("+big.NewInt(root).String()+"))^"+big.NewInt(int64(order-j)).String())
			}
		}
		fb := NewFieldBuilderWithParams("x", []string{"a", "b"})
		difference, err := fb.BuildNormalized(mustParseExpr(t, "("+strings.Join(terms, "+")+")-(a+b*x)/(x^2-1)^"+big.NewInt(int64(order)).String()))
		if err != nil || difference == nil || !difference.IsZero() {
			t.Fatalf("order %d failed exact rational reconstruction: %v, %v", order, difference, err)
		}
	}
}

// These are whole families of rational cofactors, rather than literal RUBI
// reference answers. Every derivative is checked against the input as written.
func TestRationalAffineTrigPrincipalParts(t *testing.T) {
	for _, input := range []string{
		"(a+b*x)*sin(c+d*x)/x",
		"(a+b*x^3)^2*sin(c+d*x)/x^5",
		"x^4*sin(c+d*x)/(a+b*x)^2",
		"cos(c+d*x)/(x^2*(a+b*x)^3)",
		"x^4*sin(c+d*x)/(a+b*x^2)",
		"sin(c+d*x)/(x^2*(a+b*x^2)^2)",
		"x^2*sin(c+d*x)/(a+b*x^3)",
		"cos(c+d*x)/(x*(a+b*x^3)^3)",
		"sin(2+3*x)/(2+x+x^2)^2",
		"(a+b*x^2)*sin(c+d*x)/(a+b*x^2)^2",
		"sin(c+d*x)/(a+b*x^4)^2",
	} {
		t.Run(input, func(t *testing.T) {
			answer, ok := rationalAffineTrigPrimitive(mustParseExpr(t, input), "x")
			if !ok {
				t.Fatal("rational-trig reduction declined")
			}
			ver := verifyHypergeometricAnswerByComplexAD(input, answer, "x")
			if !ver.Certifies() && verifyRenderedAnswerNumeric(input, answer, "x") != renderedMatch {
				t.Fatalf("derivative not certified: %s; verification: %+v", answer, ver)
			}
			wrong := "2*(" + answer + ")"
			if verifyHypergeometricAnswerByComplexAD(input, wrong, "x").Certifies() {
				t.Fatal("incorrect scaled primitive was certified")
			}
		})
	}
}

func TestRationalAffineTrigDeclinesOutsideFamily(t *testing.T) {
	for _, input := range []string{
		"sin(x^2)/x", "sin(x)*cos(x)/(1+x)",
		"sin(x)/sqrt(1+x)", "sin(x)/(1+x+x^3)",
	} {
		if answer, ok := rationalAffineTrigPrimitive(mustParseExpr(t, input), "x"); ok {
			t.Errorf("unsupported input %s produced %s", input, answer)
		}
	}
}

func TestRationalAffineRootTrigSubstitution(t *testing.T) {
	for _, input := range []string{
		"sin(a+b/sqrt(c+d*x))/(e+f*x)",
		"sin(a+b/sqrt(c+d*x))/(e+f*x)^2",
		"cos(a+b*(c+d*x)^(-1/3))/(e+f*x)^2",
		"sin(a+b*(c+d*x)^(-1/3))/(e+f*x)^2",
		"sin(a+b*sqrt(c+d*x))^2/(e+f*x)",
	} {
		answer, ok := rationalAffinePowerTrigPrimitive(mustParseExpr(t, input), "x")
		if !ok {
			t.Errorf("rational root substitution declined %s", input)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(input, answer, "x"); !ver.Certifies() && verifyRenderedAnswerNumeric(input, answer, "x") != renderedMatch {
			t.Errorf("root substitution derivative was not certified for %s: %+v", input, ver)
		}
		if !RubiResultEquivalent(input, "x", answer, "reference answer") {
			t.Errorf("RUBI comparison rejected a verified root-substitution answer for %s", input)
		}
		if RubiResultEquivalent(input, "x", "1.01*("+answer+")", "reference answer") {
			t.Errorf("RUBI comparison accepted an incorrect scale for %s", input)
		}
	}
}

func TestSiCiHighPrecisionDerivativeRefinement(t *testing.T) {
	points := []complex128{0.4 + 0.2i, -0.7 + 0.3i, 1.2 - 0.4i, 2.1 + 0.1i, -1.4 - 0.2i}
	for _, row := range []struct{ answer, integrand string }{
		{"Si(x)", "sin(x)/x"}, {"Ci(x)", "cos(x)/x"},
	} {
		answer, integrand := mustParseExpr(t, row.answer), mustParseExpr(t, row.integrand)
		good := verifyComplexADAtHighPrecision(answer, integrand, "x", nil, points)
		if good.checked != len(points) || good.worst > 1e-30 {
			t.Errorf("256-bit derivative of %s: %+v", row.answer, good)
		}
		bad := verifyComplexADAtHighPrecision(mustParseExpr(t, "1.01*"+row.answer), integrand, "x", nil, points)
		if bad.checked != len(points) || bad.worst < 0.009 {
			t.Errorf("256-bit derivative accepted an incorrect scale: %+v", bad)
		}
	}
}

func TestTrigPerfectPowerCollapse(t *testing.T) {
	for _, input := range []string{
		"x^3*(c*sin(a+b*x)^3)^(1/3)",
		"(c*sin(a+b*x)^3)^(2/3)/x^2",
		"x*(c*cos(a+b*x)^4)^(-3/4)",
		"sqrt(c*sin(a+b*x)^2)*(d*sin(a+b*x)^3)^(1/3)",
	} {
		original := mustParseExpr(t, input)
		image, unit, ok := trigRadicalSquareCollapse(original, "x", extractSymbolicParams(original, "x"))
		if !ok {
			t.Errorf("perfect-power collapse declined %s", input)
			continue
		}
		for _, x := range []complex128{0.4 + 0.2i, -0.8 + 0.3i, 1.1 - 0.4i} {
			bindings := map[string]complex128{"x": x, "a": 0.7, "b": -1.3, "c": -2, "d": 1.5 + 0.2i}
			f, ef := cdEval(original, "x", bindings)
			g, eg := cdEval(image, "x", bindings)
			kappa, ek := cdEval(unit, "x", bindings)
			if ef != nil || eg != nil || ek != nil || cmplx.Abs(kappa.d) > 1e-10 || cmplx.Abs(f.v-kappa.v*g.v) > 1e-10*(1+cmplx.Abs(f.v)) {
				t.Errorf("invalid constant transport for %s at %v", input, x)
			}
		}
	}
	input := mustParseExpr(t, "(c*sin(a+b*x)^2)^(1/3)")
	if _, _, ok := trigRadicalSquareCollapse(input, "x", extractSymbolicParams(input, "x")); ok {
		t.Error("a radicand with nondivisible multiplicity was collapsed")
	}
}

func TestRationalTrigReciprocalProducts(t *testing.T) {
	for _, input := range []string{
		"sec(c+d*x)^3*(a+a*sin(c+d*x))",
		"sec(c+d*x)^5*(a+b*sin(c+d*x))^2",
		"csc(c+d*x)^3*(a+b*cos(c+d*x))",
		"cot(c+d*x)*(a+b*sin(c+d*x))^2",
	} {
		out, ok := trigRationalPartialFractionsFallbackOutcome(input, "x", nil, nil, nil)
		if !ok || out == nil || out.Certificate == nil || !out.Certificate.Verified {
			t.Errorf("reciprocal rational trig reduction declined %s", input)
			continue
		}
		if verifyHypergeometricAnswerByComplexAD(input, "1.01*("+out.Formatted+")", "x").Certifies() {
			t.Errorf("incorrect scaled primitive accepted for %s", input)
		}
	}
}

func TestTrigSymbolicComplementPower(t *testing.T) {
	for _, input := range []string{
		"(e*cos(c+d*x))^p/(a+b*sin(c+d*x))",
		"(e*cos(c+d*x))^p/(a+b*sin(c+d*x))^2",
		"(e*cos(c+d*x))^p/(a+b*sin(c+d*x))^8",
		"(e*cos(c+d*x))^p*(a+b*sin(c+d*x))^(5/2)",
		"(e*sin(c+d*x))^p/(a+b*cos(c+d*x))^3",
		"(e*cos(c+d*x))^p*(a+b*sin(c+d*x))^q",
	} {
		t.Run(input, func(t *testing.T) {
			answer, ok := trigSymbolicPowerPrimitive(mustParseExpr(t, input), "x")
			if !ok {
				t.Fatal("symbolic trig power declined")
			}
			if verification := verifyHypergeometricAnswerByComplexAD(input, answer, "x"); !verification.Certifies() {
				t.Fatalf("symbolic power primitive failed: %+v, %s", verification, answer)
			}
			if verifyHypergeometricAnswerByComplexAD(input, "1.01*("+answer+")", "x").Certifies() {
				t.Fatal("incorrectly scaled symbolic primitive accepted")
			}
		})
	}
}

func TestTrigSymbolicRationalPoles(t *testing.T) {
	for _, input := range []string{
		"(g*cos(e+f*x))^p/((a+b*sin(e+f*x))*(c+d*sin(e+f*x)))",
		"(g*cos(e+f*x))^p/((a+b*sin(e+f*x))*(c+d*sin(e+f*x))^2)",
		"(g*sec(e+f*x))^p/((a+b*sin(e+f*x))*(c+d*sin(e+f*x)))",
		"(g*csc(e+f*x))^p/((a+b*cos(e+f*x))*(c+d*cos(e+f*x))^3)",
		"(g*cos(e+f*x)^2)^p/((a+b*sin(e+f*x))*(c+d*sin(e+f*x)))",
	} {
		t.Run(input, func(t *testing.T) {
			answer, ok := trigSymbolicRationalRDEPrimitive(mustParseExpr(t, input), "x")
			if !ok || !RubiResultEquivalent(input, "x", answer, "reference answer") {
				t.Fatalf("symbolic rational trig primitive failed: %s", answer)
			}
			if RubiResultEquivalent(input, "x", "1.01*("+answer+")", "reference answer") {
				t.Fatal("incorrect coefficient certified")
			}
		})
	}
	for _, input := range []string{
		"cos(x)^2/((a+b*sin(x))*(c+d*sin(x)))",
		"sin(x)*cos(x)^p/((a+b*sin(x))*(c+d*sin(x)))",
		"cos(x)^x/((a+b*sin(x))*(c+d*sin(x)))",
		"cos(x)^e/((a+b*sin(x))*(c+d*sin(x)))",
		"sin(x)*cos(x)^p/(1-sin(x)^2)",
	} {
		if _, ok := trigSymbolicRationalRDEPrimitive(mustParseExpr(t, input), "x"); ok {
			t.Fatalf("RDE theorem accepted an input outside its hypotheses: %s", input)
		}
	}
	input := "(g*cos(e+f*x))^p/((a+b*sin(e+f*x))*(c+d*sin(e+f*x)))"
	out, err := IntegrateExpr(input, "x", nil)
	if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "trig-symbolic-rational-appell-rde" || !out.Certificate.Verified {
		t.Fatalf("symbolic rational theorem not accepted: %+v, %v", out, err)
	}
}

func TestTrigCompanionMonomialOrder(t *testing.T) {
	for _, row := range []struct {
		input string
		order int
	}{{"g*u", 1}, {"g/u", -1}, {"g*u^3", 3}, {"g/u^2", -2}} {
		if order, ok := trigCompanionMonomialOrder(mustParseExpr(t, row.input), "u"); !ok || order != row.order {
			t.Errorf("%s: got order %d, handled=%v", row.input, order, ok)
		}
	}
	for _, input := range []string{"g+u", "u/(1+u)", "1+u^3", "sqrt(u)", "g", "log(exp(u))", "log(u^2)/2"} {
		if order, ok := trigCompanionMonomialOrder(mustParseExpr(t, input), "u"); ok {
			t.Errorf("%s incorrectly matched order %d", input, order)
		}
	}
}

func TestTrigSymbolicPoleTheoremScope(t *testing.T) {
	input := "(e*cos(c+d*x))^p/(a+b*sin(c+d*x))^8"
	out, err := IntegrateExpr(input, "x", nil)
	if err != nil || out == nil || out.Certificate == nil || out.Certificate.Method != "trig-symbolic-appell-rde" || !out.Certificate.Verified {
		t.Fatalf("symbolic pole theorem not accepted: %+v, %v", out, err)
	}
	for _, elementaryOrOutside := range []string{
		"cos(c+d*x)^2/(a+b*sin(c+d*x))^3",
		"(e*cos(c+d*x))^p/(a+a*sin(c+d*x))^8",
		"(e*cos(c+d*x))^p*(a+b*sin(c+d*x))^2",
	} {
		if _, ok := trigSymbolicRDEPrimitive(mustParseExpr(t, elementaryOrOutside), "x"); ok {
			t.Errorf("non-elementarity theorem used outside scope: %s", elementaryOrOutside)
		}
	}
}

func TestTrigShiftedEvenComplement(t *testing.T) {
	for _, input := range []string{
		"cot(e+f*x)^2*(a+a*sin(e+f*x))^(1/3)",
		"cot(e+f*x)^4*(a+a*sin(e+f*x))^(1/3)",
		"cot(e+f*x)^6*(a+a*sin(e+f*x))^(2/3)",
		"cot(e+f*x)^8*(a+a*sin(e+f*x))^(1/3)",
		"cos(e+f*x)^4*(a+a*sin(e+f*x))^(2/3)",
		"sec(e+f*x)^2/(a+a*sin(e+f*x))^(1/3)",
		"tan(e+f*x)^2*(a+a*cos(e+f*x))^(1/3)",
		"cos(c+d*x)^2*csc(c+d*x)/(a+a*sin(c+d*x))^(3/2)",
		"cos(c+d*x)^2*csc(c+d*x)/(a+a*sin(c+d*x))^(5/2)",
		"cos(c+d*x)^4*csc(c+d*x)/(a+a*sin(c+d*x))^(5/2)",
		"sin(c+d*x)^2*sec(c+d*x)/(a+a*cos(c+d*x))^(3/2)",
	} {
		t.Run(input, func(t *testing.T) {
			out, ok := trigOddParityMergedFallbackOutcome(input, "x", nil, nil, nil)
			if !ok || out == nil || !RubiResultEquivalent(input, "x", out.Formatted, "reference answer") {
				t.Fatalf("shifted even-complement reduction failed: %+v", out)
			}
		})
	}
}

func TestTrigShiftedPolynomialCofactors(t *testing.T) {
	for _, input := range []string{
		"cos(e+f*x)^2*(a+b*sin(e+f*x))^2*(c+d*sin(e+f*x))^(4/3)",
		"cos(e+f*x)^4*(a+b*sin(e+f*x))*(c+d*sin(e+f*x))^(2/3)",
		"sec(e+f*x)^2*(a+b*sin(e+f*x))^2*(c+d*sin(e+f*x))^(4/3)",
		"sin(e+f*x)^2*(a+b*cos(e+f*x))^2*(c+d*cos(e+f*x))^(4/3)",
	} {
		t.Run(input, func(t *testing.T) {
			_, u, candidates, ok := oddParityPlanWith(mustParseExpr(t, input), "x", true)
			if !ok {
				t.Fatal("shifted image not built")
			}
			checked := 0
			for _, candidate := range candidates {
				if !candidate.chart.shifted || len(candidate.split) == 0 {
					continue
				}
				for _, point := range []complex128{0.3 + 0.2i, -0.7 + 0.4i, 1.1 - 0.3i} {
					bindings := map[string]complex128{u: point, "a": 1.2, "b": 0.7, "c": 2.3, "d": 0.6, "e": 0.4, "f": 0.8}
					left, le := cdEval(candidate.image, u, bindings)
					right, re := cdEval(joinAdditiveExprs(candidate.split), u, bindings)
					if le != nil || re != nil || cmplx.Abs(left.v-right.v) > 1e-10*(1+cmplx.Abs(left.v)) {
						t.Fatalf("split image identity failed: %v / %v (%v / %v)", left.v, right.v, le, re)
					}
					checked++
				}
			}
			if checked == 0 {
				t.Fatal("no split image checked")
			}
			out, handled := trigOddParityMergedFallbackOutcome(input, "x", nil, nil, nil)
			if !handled || out == nil || !RubiResultEquivalent(input, "x", out.Formatted, "reference answer") {
				t.Fatalf("shifted polynomial cofactor failed: %+v", out)
			}
		})
	}
}

func TestTrigShiftedHigherRootImages(t *testing.T) {
	for _, input := range []string{
		"csc(c+d*x)*(a+a*sin(c+d*x))^(2/3)",
		"csc(c+d*x)^2*(a+a*sin(c+d*x))^(1/3)",
		"sin(c+d*x)^2/(a+a*sin(c+d*x))^(1/3)",
		"csc(c+d*x)*(a-a*sin(c+d*x))^(3/5)",
		"sec(c+d*x)*(a+a*cos(c+d*x))^(2/3)",
	} {
		t.Run(input, func(t *testing.T) {
			proof := false
			answer, ok := tryIntegrateTrigOddParityChain(mustParseExpr(t, input), "x", &proof, nil)
			if !ok || !proof || !RubiResultEquivalent(input, "x", answer, "reference answer") {
				t.Fatalf("shifted higher-root primitive failed: %s (handled=%v, proof=%v)", answer, ok, proof)
			}
			if RubiResultEquivalent(input, "x", "1.01*("+answer+")", "reference answer") {
				t.Fatal("incorrect scaled primitive passed")
			}
		})
	}
}

func TestTrigHalfAnglePolynomialRadicalProducts(t *testing.T) {
	for _, input := range []string{
		"(e*cos(c+d*x))^(3/2)*sqrt(a+a*sin(c+d*x))",
		"(a+a*sin(c+d*x))^(5/2)*sqrt(e*cos(c+d*x))",
		"1/((e*cos(c+d*x))^(3/2)*sqrt(a+a*sin(c+d*x)))",
		"(a+a*sin(c+d*x))^(5/2)/(e*cos(c+d*x))^(3/2)",
		"sqrt(e*sin(c+d*x))*(a+a*cos(c+d*x))^(3/2)",
	} {
		t.Run(input, func(t *testing.T) {
			proof := false
			answer, ok := tryIntegrateTrigHalfAngleChart(mustParseExpr(t, input), "x", &proof, nil)
			if !ok || !proof {
				t.Fatalf("polynomial radical merge declined: %s", answer)
			}
			if !RubiResultEquivalent(input, "x", answer, "reference answer") {
				t.Fatalf("polynomial radical primitive failed verification: %s", answer)
			}
			answer, err := IntegrateStringWithParams(input, "x", []string{"a", "c", "d", "e"})
			if err != nil || isNonElementaryOutputString(answer) || !RubiResultEquivalent(input, "x", answer, "reference answer") {
				t.Fatalf("public pipeline failed: %s, %v", answer, err)
			}
		})
	}
}

func TestTrigLinearizationPolynomialPhases(t *testing.T) {
	for _, input := range []string{
		"cos(x^2)*sin(x^2)^2", "sin(a+b*x^2)^3",
		"cos(x+x^2)*sin(2*x+2*x^2)",
		"sin(x^2)*cos(x^3)",
		"cos(x/(1+x))*sin(2*x/(1+x))",
	} {
		parsed := mustParseExpr(t, input)
		plan, ok := trigLinearizationPlan(parsed, "x", extractSymbolicParams(parsed, "x"))
		if !ok {
			t.Fatalf("linearization declined %s", input)
		}
		var terms []string
		for _, term := range plan.terms {
			value := "1"
			if term.phi != nil {
				name := "cos"
				if term.sine {
					name = "sin"
				}
				value = name + "(" + formatExpr(term.phi) + ")"
			}
			terms = append(terms, "("+term.coef.RatString()+")*"+value)
		}
		// Integrating the identity's residual would involve the same pipeline;
		// compare its values independently at complex x and parameter samples.
		answer := strings.Join(terms, "+")
		for _, x := range []complex128{0.3 + 0.2i, -0.7 + 0.4i, 1.1 - 0.3i} {
			bindings := map[string]complex128{"x": x, "a": 1.2 + 0.1i, "b": 0.7 - 0.2i}
			left, errL := cdEval(parsed, "x", bindings)
			right, errR := cdEval(mustParseExpr(t, answer), "x", bindings)
			if errL != nil || errR != nil || cmplx.Abs(left.v-right.v) > 1e-10*(1+cmplx.Abs(left.v)) {
				t.Fatalf("linearization identity failed for %s at %v: %v %v", input, x, errL, errR)
			}
		}
	}
}

func TestTrigLinearizationDeclinesMultivaluedPhases(t *testing.T) {
	for _, input := range []string{
		"cos(log((1+x)^2)/2)*sin(log(1+x))",
		"sin(log(1+x))*cos(log(1+x))",
		"sin(log(exp(x^2)))*cos(x^2)",
	} {
		parsed := mustParseExpr(t, input)
		if _, ok := trigLinearizationPlan(parsed, "x", nil); ok {
			t.Fatalf("rational-phase proof accepted %s", input)
		}
	}
}

func TestTrigSiCiFresnelPlainSummands(t *testing.T) {
	for _, input := range []string{
		"a+b*sin(c+d*x^2)", "a*x^2-b*cos(c+d*x^2)",
		"sin(c+d*x^2)-a", "a+b*sin(c+d*sqrt(x))",
		"x^4*(a+b*sin(c+d*x^3))", "(a+b*cos(c+d*x^5))/x^2",
		"cos(x)/x+1",
		"cos(a+b*sqrt(c+d*x))",
		"cos(a+b*(c+d*x)^(1/3))", "x*cos(a+b*(c+d*x)^(1/3))",
		"(e+f*x)^3*sin(b/(c+d*x)^2)",
		"(e+f*x)^2*cos(a+b*(c+d*x)^(2/3))",
		"(e+f*x)*sin(a+b/(c+d*x)^(3/2))",
		"(c*e+d*e*x)^(4/3)*sin(a+b*(c+d*x)^(1/3))",
		"(c*e+d*e*x)^(-5/2)*cos(a+b*sqrt(c+d*x))",
		"(c*e+d*e*x)^(2/3)*(h+j*x)*sin(a+b/(c+d*x)^(1/3))",
	} {
		proof := false
		answer, ok := tryIntegrateTrigSiCiFresnel(mustParseExpr(t, input), "x", &proof)
		if !ok || !proof {
			t.Errorf("plain-summand reduction declined %s: %s", input, answer)
		}
	}
}
