package polynomial

// Tests for tryIntegrateTrigSiCiFresnel (Ferratica-mdz9k). Every integrand is run through the
// route directly; the answer must (1) be returned with exactProof, (2) certify under the shipped
// complex-AD certificate, (3) agree with the integrand under an INDEPENDENT second sample set (other
// parameter values and sample points than the certificate uses), and (4) its 1.01-scaled copy must
// not certify. Declines are pinned separately.

import (
	"fmt"
	"math"
	"regexp"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// siciFloatLiteral matches a decimal point between digits or an exponent marker after a digit: no
// floating point may appear in an answer.
var siciFloatLiteral = regexp.MustCompile(`[0-9]\.[0-9]|[0-9][eE][+-]?[0-9]`)

var siciFresnelRows = []string{
	// F-lin: integer powers (Ci, Si)
	"cos(a+b*x)/(c+d*x)",
	"cos(a+b*x)/(c+d*x)^2",
	"cos(a+b*x)/(c+d*x)^3",
	"cos(a+b*x)^2/(c+d*x)",
	"cos(a+b*x)^3/(c+d*x)^2",
	"cos(a+b*x)^4/x",
	"cos(a+b*x)^4/x^3",
	"sin(a+b*x)/(c+d*x)",
	"cos(3*x+1)/(2*x+5)",
	// F-lin: half-integer powers (Fresnel)
	"(c+d*x)^(1/2)*cos(a+b*x)",
	"cos(a+b*x)/(c+d*x)^(1/2)",
	"cos(a+b*x)/(c+d*x)^(5/2)",
	"(c+d*x)^(3/2)*cos(a+b*x)^2",
	"cos(a+b*x)^3/(c+d*x)^(3/2)",
	"cos(x)/x^(1/2)",
	"x^(3/2)*cos(x)",
	// F-pow
	"cos(a+b*x^2)/x",
	"cos(a+b*x^2)/x^3",
	"cos(a+b*x^2)^2/x",
	"x*cos(a+b*x^2)",
	"x^3*cos(a+b*x^2)^2",
	"cos(a+b*x^2)",
	"x^2*cos(a+b*x^2)",
	"cos(a+b*x^2)/x^2",
	"cos(a+b/x)",
	"cos(a+b/x)/x",
	"cos(a+b/x)/x^3",
	"cos(a+b/x^2)/x",
	"cos(a+b/x^2)",
	// F-root
	"cos(a+b*x^(1/3))/x^(1/2)",
	"x^(1/2)*cos(a+b*x^(1/3))",
	"cos(a+b*x^(1/3))^2/x^(3/2)",
	// F-sqrtlin
	"cos(a+b*sqrt(c+d*x))/x",
	"cos(a+b*sqrt(c+d*x))/x^2",
	// F-quad
	"cos(a+b*x+c*x^2)",
	"x*cos(a+b*x+c*x^2)",
	"(d+e*x)^2*cos(a+b*x+c*x^2)",
	"cos(a+b*x-c*x^2)^2",
	"cos(1/4+x+x^2)",
	"x*cos((a+b*x)^2)",
	"x^2*cos((a+b*x)^2)",
}

// Extra coverage of the general family beyond the pinned rows (sin mirrors, higher powers, sign and
// scale variants, the constant-term branch).
var siciFresnelExtraRows = []string{
	"sin(a+b*x)/(c+d*x)^2",
	"sin(a+b*x)/(c+d*x)^3",
	"sin(a+b*x)^2/(c+d*x)^2",
	"sin(a+b*x)^3/(c+d*x)",
	"sin(a+b*x)^4/x^2",
	"cos(a+b*x)^2/(c+d*x)^3",
	"3*cos(2*x)/x",
	"-cos(x)/x^2",
	"cos(x)/(x^4)",
	"sin(a+b*x)*(c+d*x)^(1/2)",
	"sin(a+b*x)/(c+d*x)^(3/2)",
	"sin(a+b*x)^2*(c+d*x)^(1/2)",
	"sin(x)/x^(1/2)",
	"x^(5/2)*sin(x)",
	"sin(a+b*x^2)/x",
	"sin(a+b*x^2)/x^3",
	"sin(a+b*x^2)",
	"x^2*sin(a+b*x^2)",
	"x^4*cos(a+b*x^2)",
	"cos(a+b*x^2)/x^4",
	"sin(a+b/x)/x^2",
	"sin(a+b/x^2)",
	"cos(a+b/x^2)/x^2",
	"cos(a+b/x^2)/x^4",
	"cos(a+b*x^3)*x^2",
	"cos(a+b*x^4)/x",
	"cos(a+b*x^3)/x^4",
	"sin(a+b*sqrt(x))/x",
	"cos(a+b*sqrt(x))*x^(3/2)",
	"sin(a+b*x^(1/3))/x^(2/3)",
	"cos(a+b*sqrt(c+d*x))^2/x",
	"sin(a+b*sqrt(c+d*x))/x",
	"sin(a+b*sqrt(c+d*x))/x^2",
	"cos(a+b*sqrt(2*x))/x",
	"cos(a+b*sqrt(4+x))/x",
	"sin(a+b*x+c*x^2)",
	"x^2*sin(a+b*x+c*x^2)",
	"x^3*cos(a+b*x+c*x^2)",
	"sin(a+b*x+c*x^2)^2",
	"sin((a+b*x)^2)",
	"(d+e*x)*sin((a+b*x)^2)",
	"cos(x+x^2)",
	"cos(x^2)/x^2",
	"cos(x^2)*x^2",
}

var siciFresnelDeclines = []string{
	"cos(a+b*x)/(c+d*x^2)",
	"cos(a+b*x+c*x^2)/x",
	"sec(a+b*x)/(c+d*x)",
	"cos(x)*sin(2*x)/x",
	"cos(a+b*x)*cos(c+d*x)/x",
	"exp(x)*cos(a+b*x)/x",
	"cos(a+b*x+c*x^2)/(1+x^2)",
	"1/(x*cos(x))",
	// F-cbrtlin shapes outside the family: a higher pole or a non-affine radicand.
	"cos(a+b*(c+d*x)^(1/3))/x^3",
	"cos(a+b*(c+d*x^2)^(1/3))/x",
	// beyond the family: power above 12, exponent with a denominator above 12, x-dependent or mixed
	// trig coefficients, trig in a denominator
	"cos(x)^13/x",
	"cos(a+b*x)/x^(1/13)",
	"(1+x*cos(x))/x",
	"(cos(x)+sin(x))/x",
	"1/(1+cos(x))",
	"(cos(x)+cos(2*x))/x",
	"cos(a+b*x+c*x^2)/x^2",
	"cos(a+b*x+c*x^2)/x^3",
	"cos(a+b*x+c*x^2)/x^2+sin(a+b*x+c*x^2)/x",
	"cos(a+b*x+c*x^2)/x^2+b*cos(a+b*x+c*x^2)/x",
	"cos(a+b*x+c*x^2)/x^2+2*b*sin(a+b*x+c*x^2)/x",
	"cos(a+b*x+c*x^2)/x^2+b*sin(a+b*x)/x",
	"(cos(a+b*x+c*x^2)/x^2+b*sin(a+b*x+c*x^2)/x)*7",
}

// independentSiCiTolerance is the relative error independentSiCiCheck's callers accept at every sample.
const independentSiCiTolerance = 1e-6

// independentSiCiCheck re-verifies d/dx answer = integrand with parameter values and sample points
// DIFFERENT from the shipped certificate, and returns the worst relative error and the number of
// points evaluated.
//
// A parameter set whose float64 worst lies between the tolerance and complexADHighPrecisionRecheckBelow
// is rechecked sample by sample: a sample above the tolerance takes its 256-bit residual (with the lift
// sensitivity, verifyComplexADAtHighPrecision) when the 256-bit evaluator has one, and keeps its float64
// residual otherwise. The tolerance is the same at both precisions. Without this the check failed four
// correct answers once the certificate could confirm them (Ferratica-2j83o gave the 256-bit
// evaluator the Fresnel integrals): x^(5/2)*cos(a+b*x^(1/3)) at b = 0.45 has by-parts coefficients up to
// 1964187225/(512*b^10), and its float64 residuals of 2e-7 to 5e-5 are 1e-66 at 256 bits (and 1e-61 in
// mpmath at 60 digits). TestSiCiIndependentCheckStillDiscriminates2j83o holds the tamper controls.
func independentSiCiCheck(t *testing.T, integrand, answer string) (worst float64, checked int) {
	t.Helper()
	ia, errs := parser.Parse(integrand)
	if len(errs) > 0 || ia == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	aa, errs := parser.Parse(answer)
	if len(errs) > 0 || aa == nil {
		t.Fatalf("answer %q does not parse: %v", answer, errs)
	}
	names, _, ok := hypergeometricFreeParams("x", ia, aa)
	if !ok {
		t.Fatalf("too many parameters in %q", integrand)
	}
	// values unrelated to hypergeometricVerifyParamSets
	vals := [][]float64{
		{0.9, 1.4, -0.6, 1.9, 0.35, -1.7, 1.15, 0.55},
		{-0.75, 0.45, 1.6, -1.2, -0.85, 0.65, -1.45, 1.05},
	}
	pts := []complex128{
		complex(0.55, 0.21), complex(-0.35, 0.28), complex(0.15, -0.4), complex(0.8, 0.12),
		complex(-0.7, -0.22), complex(0.33, 0.47),
	}
	for _, row := range vals {
		params := map[string]complex128{}
		for i, n := range names {
			params[n] = complex(row[i], 0)
		}
		v, err := verifyByComplexADAt(answer, integrand, "x", params, pts)
		if err != nil {
			t.Fatalf("independent check of %q: %v", integrand, err)
		}
		setWorst := v.worst
		if setWorst > independentSiCiTolerance && setWorst < complexADHighPrecisionRecheckBelow {
			setWorst = independentSiCiRecheck(t, integrand, answer, ia, aa, params, pts)
		}
		if setWorst > worst {
			worst = setWorst
		}
		if checked == 0 || v.checked < checked {
			checked = v.checked
		}
	}
	return worst, checked
}

// independentSiCiRecheck is the per-sample recheck of independentSiCiCheck for one parameter set: the
// worst over the samples of the float64 residual, or of the 256-bit one where the float64 residual is
// above the tolerance and the 256-bit evaluator has a value.
func independentSiCiRecheck(t *testing.T, integrand, answer string, ia, aa ast.Expr, params map[string]complex128, pts []complex128) float64 {
	t.Helper()
	worst := 0.0
	for _, x := range pts {
		one, err := verifyByComplexADAt(answer, integrand, "x", params, []complex128{x})
		if err != nil {
			t.Fatalf("independent check of %q: %v", integrand, err)
		}
		if one.checked == 0 {
			continue
		}
		residual := one.worst
		if residual > independentSiCiTolerance {
			if hp := verifyComplexADAtHighPrecision(aa, ia, "x", params, []complex128{x}); hp.checked == 1 {
				residual = hp.worst
			}
		}
		if residual > worst {
			worst = residual
		}
	}
	return worst
}

// TestSiCiIndependentCheckStillDiscriminates2j83o: the 256-bit recheck of independentSiCiCheck accepts the
// correct, ill-conditioned answers and still refuses tampered copies of them, including a defect smaller
// than the float64 noise it replaces.
func TestSiCiIndependentCheckStillDiscriminates2j83o(t *testing.T) {
	for _, row := range []string{"x^(5/2)*cos(a+b*x^(1/3))", "x^(5/2)*sin(a+b*x^(1/3))", "x^(5/2)*cos(a+b*x^(1/3))^3", "x^(5/2)*sin(a+b*x^(1/3))^3"} {
		parsed, errs := parser.Parse(row)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", row, errs)
		}
		proof := false
		ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", &proof)
		if !ok || !proof {
			t.Errorf("%s: handled=%v proof=%v, want a proved answer", row, ok, proof)
			continue
		}
		if w, c := independentSiCiCheck(t, row, ans); c < 4 || w > independentSiCiTolerance {
			t.Errorf("%s: the correct answer fails the independent check: worst=%.3g checked=%d", row, w, c)
		}
		tampered := map[string]string{
			"scaled by 11/10":                    "(11/10)*" + ans,
			"scaled by 1 + 1e-5":                 "(100001/100000)*" + ans,
			"first FresnelS read as FresnelC":    strings.Replace(ans, "FresnelS(", "FresnelC(", 1),
			"first sine of the answer as cosine": strings.Replace(ans, "*sin(", "*cos(", 1),
		}
		for what, wrong := range tampered {
			if wrong == ans {
				t.Errorf("%s: the tamper %q changed nothing", row, what)
				continue
			}
			if w, _ := independentSiCiCheck(t, row, wrong); w <= independentSiCiTolerance {
				t.Errorf("%s, %s: a wrong answer passes the independent check (worst=%.3g)", row, what, w)
			}
		}
	}
}

func runSiCiFresnelRow(t *testing.T, integrand string) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	start := time.Now()
	proof := false
	answer, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", &proof)
	elapsed := time.Since(start)
	if !ok {
		t.Fatalf("%s: route declined", integrand)
	}
	t.Logf("%s  [%v]\n    => %s", integrand, elapsed.Round(time.Millisecond), answer)
	if !proof {
		t.Errorf("%s: exactProof not set", integrand)
	}
	if strings.ContainsAny(answer, "[]{}") || siciFloatLiteral.MatchString(answer) {
		t.Errorf("%s: answer has non-rational syntax (a float literal or a bracket): %s", integrand, answer)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Errorf("%s: answer does not certify: %+v", integrand, ver)
	}
	if bad := verifyHypergeometricAnswerByComplexAD(integrand, "1.01*("+answer+")", "x"); bad.Certifies() {
		t.Errorf("%s: 1.01-scaled answer certifies", integrand)
	}
	worst, checked := independentSiCiCheck(t, integrand, answer)
	if checked < 4 || worst > 1e-7 {
		t.Errorf("%s: independent check worst=%.3g checked=%d (answer %s)", integrand, worst, checked, answer)
	}
}

func TestSiCiFresnelRows(t *testing.T) {
	for _, row := range siciFresnelRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
}

func TestSiCiFresnelExtraRows(t *testing.T) {
	for _, row := range siciFresnelExtraRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
}

func TestSiCiFresnelDeclines(t *testing.T) {
	for _, row := range siciFresnelDeclines {
		parsed, errs := parser.Parse(row)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%q does not parse: %v", row, errs)
		}
		proof := true
		if answer, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", &proof); ok {
			t.Errorf("%s: expected a decline, got %s", row, answer)
		}
		if proof {
			t.Errorf("%s: exactProof must be false on a decline", row)
		}
	}
}

// TestSiCiFresnelPinnedForms pins the spelling of the headline closed forms (one fixed Fresnel scale
// s = sqrt(2/pi)*sqrt(B); Ci/Si with the phase in cos(A)/sin(A) coefficients).
func TestSiCiFresnelPinnedForms(t *testing.T) {
	parsed, _ := parser.Parse("cos(x)/x^(1/2)")
	ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
	if !ok {
		t.Fatal("cos(x)/x^(1/2) declined")
	}
	if want := "((2/sqrt(2/pi))*FresnelC(sqrt(2/pi)*sqrt(x)))"; ans != want {
		t.Errorf("cos(x)/x^(1/2) = %s, want %s", ans, want)
	}
	parsed, _ = parser.Parse("cos(3*x)/x")
	ans, ok = tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
	if !ok || ans != "Ci(3*x)" && ans != "(Ci(3*x))" {
		t.Errorf("cos(3*x)/x = %s (ok=%v), want Ci(3*x)", ans, ok)
	}
}

// TestSiCiFresnelNilExactProof: the pointer is optional.
func TestSiCiFresnelNilExactProof(t *testing.T) {
	parsed, _ := parser.Parse("sin(2*x)/x")
	if _, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", nil); !ok {
		t.Error("sin(2*x)/x declined with a nil exactProof")
	}
	if _, ok := tryIntegrateTrigSiCiFresnel(nil, "x", nil); ok {
		t.Error("nil expression must decline")
	}
}

// TestSiCiFresnelFamilySweep runs the whole grid of front ends x trig kinds x powers x cofactors through
// the route. Every handled member must pass the independent second-sample-set check; the declined
// remainder is bounded below by a floor on the handled count.
func TestSiCiFresnelFamilySweep(t *testing.T) {
	var rows []string
	trigs := []string{"cos", "sin"}
	// F-lin
	for _, T := range trigs {
		for n := 1; n <= 4; n++ {
			for _, q := range []string{"-4", "-3", "-2", "-1", "0", "1", "2", "3", "(1/2)", "(-1/2)", "(3/2)", "(-3/2)", "(5/2)", "(-5/2)", "(7/2)"} {
				th := fmt.Sprintf("%s(a+b*x)", T)
				if n > 1 {
					th = fmt.Sprintf("%s^%d", th, n)
				}
				rows = append(rows, fmt.Sprintf("(c+d*x)^%s*%s", q, th))
				rows = append(rows, fmt.Sprintf("x^%s*%s", q, th))
			}
		}
	}
	// F-pow
	for _, T := range trigs {
		for n := 1; n <= 3; n++ {
			for _, ex := range []string{"x^2", "x^3", "x^4", "1/x", "1/x^2", "1/x^3"} {
				for m := -6; m <= 6; m++ {
					th := fmt.Sprintf("%s(a+b*%s)", T, ex)
					if n > 1 {
						th = fmt.Sprintf("%s^%d", th, n)
					}
					rows = append(rows, fmt.Sprintf("x^(%d)*%s", m, th))
				}
			}
		}
	}
	// F-root
	for _, T := range trigs {
		for n := 1; n <= 3; n++ {
			for _, root := range []string{"sqrt(x)", "x^(1/3)"} {
				for _, q := range []string{"-2", "-1", "(-1/2)", "(1/2)", "(3/2)", "(-3/2)", "(-5/2)", "(5/2)", "1", "2", "(1/3)", "(-2/3)", "(2/3)", "(4/3)", "(-4/3)", "(-1/3)", "(5/3)"} {
					th := fmt.Sprintf("%s(a+b*%s)", T, root)
					if n > 1 {
						th = fmt.Sprintf("%s^%d", th, n)
					}
					rows = append(rows, fmt.Sprintf("x^%s*%s", q, th))
				}
			}
		}
	}
	// F-sqrtlin
	for _, T := range trigs {
		for n := 1; n <= 3; n++ {
			for _, rad := range []string{"c+d*x", "4+x", "-4+x", "2-3*x", "2*x", "c-x", "x+x*0+9"} {
				for _, cf := range []string{"1/x", "1/x^2"} {
					th := fmt.Sprintf("%s(a+b*sqrt(%s))", T, rad)
					if n > 1 {
						th = fmt.Sprintf("%s^%d", th, n)
					}
					rows = append(rows, fmt.Sprintf("%s*%s", th, cf))
				}
			}
		}
	}
	// F-quad
	for _, T := range trigs {
		for n := 1; n <= 4; n++ {
			for _, quad := range []string{"a+b*x+c*x^2", "a-b*x-c*x^2", "x+x^2", "(a+b*x)^2", "(1+x)^2", "3*x^2+1", "x^2"} {
				for _, P := range []string{"1", "x", "x^2", "x^3", "(d+e*x)", "(d+e*x)^2", "(d+e*x)*(f+g*x)", "x^4"} {
					th := fmt.Sprintf("%s(%s)", T, quad)
					if n > 1 {
						th = fmt.Sprintf("%s^%d", th, n)
					}
					rows = append(rows, fmt.Sprintf("%s*%s", P, th))
				}
			}
		}
	}
	handled, declined := 0, 0
	for _, row := range rows {
		parsed, errs := parser.Parse(row)
		if len(errs) > 0 || parsed == nil {
			t.Errorf("parse %q: %v", row, errs)
			continue
		}
		proof := false
		ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", &proof)
		if !ok {
			declined++
			continue
		}
		handled++
		if !proof {
			t.Errorf("no proof %s", row)
		}
		w, c := independentSiCiCheck(t, row, ans)
		if c < 4 || w > independentSiCiTolerance {
			t.Errorf("INDEPENDENT FAIL %s worst=%.3g checked=%d ans=%s", row, w, c, ans)
		}
	}
	t.Logf("rows=%d handled=%d declined=%d", len(rows), handled, declined)
	// The declined remainder is the non-Fresnel shapes (cubic/quartic arguments whose exponent is not
	// divisible by the degree, and 1/x^3 arguments whose Ci/Si argument leaves the evaluator's |z| <= 30
	// range at the sample points, so the certificate is inconclusive). A drop below this floor means a
	// front end stopped matching.
	if handled < 1100 {
		t.Errorf("only %d of %d family members handled; expected at least 1100", handled, len(rows))
	}
}

// TestSiCiFresnelOtherVariableName: the plans spell the variable as given, not as "x".
func TestSiCiFresnelOtherVariableName(t *testing.T) {
	for _, row := range []string{"cos(a+b*t)/t^(1/2)", "sin(a+b*t^2)/t^3", "t^2*cos(a+b*t+c*t^2)", "cos(a+b*sqrt(c+d*t))/t"} {
		parsed, errs := parser.Parse(row)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("%q: %v", row, errs)
		}
		answer, ok := tryIntegrateTrigSiCiFresnel(parsed, "t", nil)
		if !ok {
			t.Errorf("%s: declined", row)
			continue
		}
		if !verifyHypergeometricAnswerByComplexAD(row, answer, "t").Certifies() {
			t.Errorf("%s: answer %s does not certify in t", row, answer)
		}
	}
}

// ---- extension 1: polynomial trig factor --------------------------------------------------------

var siciFresnelPolyRows = []string{
	"(a+a*cos(e+f*x))/(c+d*x)",
	"(a+a*cos(e+f*x))^2/(c+d*x)^2",
	"(a+b*sin(e+f*x))^2/x",
	"(a+b*sin(e+f*x))^2*x^3",
	"(a+b*sin(e+f*x))^2*(c+d*x)^2",
	"(1+cos(x))^3/x^2",
	"(a+b*cos(x))*(c+d*cos(x))/x",
	"(a+a*cos(e+f*x))*x^(1/2)",
	"(a+b*sin(e+f*x^2))^2/x",
	"(a+b*sin(e+f*x^2))^2*x",
	"(1-cos(a+b*x))/(c+d*x)",
	"(a+b*cos(x))^3/x^3",
	"(a-b*sin(x))^4/(c+d*x)",
	"x*(1+sin(a+b*x+c*x^2))^2",
	"(a+b*cos(x))^2*cos(x)/x",
}

func TestSiCiFresnelPolynomialTrigFactor(t *testing.T) {
	for _, row := range siciFresnelPolyRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
	// The constant term of (a+a*cos(theta))/(c+d*x) is a/(c+d*x): its integral is the pure log (a/d)*log(c+d*x).
	parsed, _ := parser.Parse("(a+a*cos(e+f*x))/(c+d*x)")
	ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
	if !ok || !strings.Contains(ans, "a/d*log(") {
		t.Errorf("(a+a*cos(e+f*x))/(c+d*x) = %s (ok=%v): expected the log term a/d*log(c+d*x)", ans, ok)
	}
}

// ---- extension 2: powers up to 12 ----------------------------------------------------------------

// TestSiCiFresnelLinearisationFormula checks sicfLinearise (the closed formulas for cos^n and sin^n,
// n = 1..12) against direct evaluation at many angles.
func TestSiCiFresnelLinearisationFormula(t *testing.T) {
	for n := 1; n <= sicfMaxTrigPower; n++ {
		for _, kind := range []int{sicfCos, sicfSin} {
			terms := sicfLinearise(kind, n)
			if terms == nil {
				t.Fatalf("no linearisation for kind %d n %d", kind, n)
			}
			for _, th := range []float64{-2.9, -1.3, -0.4, 0.1, 0.77, 1.9, 3.0, 5.1} {
				want := math.Pow(math.Cos(th), float64(n))
				if kind == sicfSin {
					want = math.Pow(math.Sin(th), float64(n))
				}
				got := 0.0
				for _, tm := range terms {
					w, _ := tm.w.Float64()
					switch tm.kind {
					case sicfConst:
						got += w
					case sicfCos:
						got += w * math.Cos(float64(tm.j)*th)
					case sicfSin:
						got += w * math.Sin(float64(tm.j)*th)
					}
				}
				if math.Abs(got-want) > 1e-13 {
					t.Errorf("kind %d n %d theta %v: linearisation %.16g, direct %.16g", kind, n, th, got, want)
				}
			}
			// every multiple j is in 1..n with the parity of n, and a constant term occurs only for even n
			hasConst := false
			for _, tm := range terms {
				if tm.kind == sicfConst {
					hasConst = true
					continue
				}
				if tm.j < 1 || tm.j > n || (n-tm.j)%2 != 0 {
					t.Errorf("kind %d n %d: bad multiple %d", kind, n, tm.j)
				}
			}
			if hasConst != (n%2 == 0) {
				t.Errorf("kind %d n %d: constant term presence %v", kind, n, hasConst)
			}
		}
	}
	if sicfLinearise(sicfCos, 13) != nil || sicfLinearise(sicfCos, 0) != nil {
		t.Error("powers outside 1..12 must not linearise")
	}
}

var siciFresnelHighPowerRows = []string{
	"x*cos(a+b*x^2)^7",
	"x*sin(a+b*x^2)^8",
	"cos(x)^5/x",
	"cos(x)^12/x",
	"sin(x)^6/x^2",
	"sin(x)^11/(2+x)",
	"cos(a+b*x)^7/x",
	"sin(x)^7/(2+x)^2",
	"sin(a+b*x)^4/(c+d*x)^2",
	"cos(a+b*x)^6*x^(1/2)",
	"cos(a+b*x^2)^9/x",
	"x^3*cos(a+b*x^2)^6",
}

func TestSiCiFresnelPowersUpToTwelve(t *testing.T) {
	for _, row := range siciFresnelHighPowerRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
}

// ---- extension 3: sums with cancelling residual integrals ----------------------------------------

var siciFresnelSumRows = []string{
	// the two RUBI targets: the INT sin(q)/x basis integrals cancel exactly
	"cos(a+b*x+c*x^2)/x^2+b*sin(a+b*x+c*x^2)/x",
	"cos(a+b*x-c*x^2)/x^2+b*sin(a+b*x-c*x^2)/x",
	// variations of the same family
	"sin(a+b*x+c*x^2)/x^2-b*cos(a+b*x+c*x^2)/x",
	"cos(1+2*x+3*x^2)/x^2+2*sin(1+2*x+3*x^2)/x",
	"2*cos(a+b*x+c*x^2)/x^2+2*b*sin(a+b*x+c*x^2)/x",
	"b*sin(a+b*x+c*x^2)/x+cos(a+b*x+c*x^2)/x^2",
	"cos(a+b*x+c*x^2)/x^2+b*sin(a+b*x+c*x^2)/x+x*sin(a+b*x+c*x^2)",
	"cos(x+x^2)/x^2+sin(x+x^2)/x",
	// the third-order reduction leaves -(b^2/2) INT cos(q)/x - c INT sin(q)/x: both must be cancelled
	"cos(a+b*x+c*x^2)/x^3+b^2*cos(a+b*x+c*x^2)/(2*x)+c*sin(a+b*x+c*x^2)/x",
	"cos(a+b*x+c*x^2)/x^3+c*sin(a+b*x+c*x^2)/x+b^2/2*cos(a+b*x+c*x^2)/x",
	// sums that need no cancellation at all, on other front ends
	"cos(a+b*x)/(c+d*x)+sin(a+b*x)/(c+d*x)^2",
	"cos(a+b*x^2)/x+sin(a+b*x^2)/x^3",
	"cos(x)/x^(1/2)+x^(3/2)*sin(x)",
}

func TestSiCiFresnelSumsWithCancellingResiduals(t *testing.T) {
	for _, row := range siciFresnelSumRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
	// the residual integrals are gone from the answer: no unevaluated basis atom, no Ci/Si of the quadratic
	parsed, _ := parser.Parse("cos(a+b*x+c*x^2)/x^2+b*sin(a+b*x+c*x^2)/x")
	ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
	if !ok {
		t.Fatal("the cancelling sum declined")
	}
	if strings.Contains(ans, "@R") || strings.Contains(ans, "Ci(") || strings.Contains(ans, "Si(") {
		t.Errorf("answer still carries a residual integral: %s", ans)
	}
	if !strings.Contains(ans, "FresnelC") || !strings.Contains(ans, "FresnelS") {
		t.Errorf("answer should carry the Fresnel part: %s", ans)
	}
}

// ---- extension 4: incomplete gamma ----------------------------------------------------------------

// rows whose substitution u = x^n needs the locally constant factor kappa = x^(nq) (x^n)^(-q) but whose
// exponent q is a half-integer, so they end in Fresnel integrals
var siciFresnelKappaRows = []string{
	"cos(a+b/x)/x^(1/2)",
	"x^(1/2)*cos(a+b*x^3)",
}

func TestSiCiFresnelKappaFactor(t *testing.T) {
	for _, row := range siciFresnelKappaRows {
		row := row
		t.Run(row, func(t *testing.T) {
			runSiCiFresnelRow(t, row)
			parsed, _ := parser.Parse(row)
			ans, _ := tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
			if !strings.Contains(ans, "Fresnel") {
				t.Errorf("%s: expected a Fresnel answer, got %s", row, ans)
			}
		})
	}
}

var siciFresnelGammaRows = []string{
	"(c+d*x)^(1/3)*cos(a+b*x)",
	"(c+d*x)^(4/3)*cos(a+b*x)",
	"(c+d*x)^(2/3)*cos(a+b*x)",
	"cos(a+b*x^2)/x^(1/2)",
	"x^(1/2)*cos(a+b*x^2)",
	"x^(3/2)*cos(a+b*x^2)^2",
	"cos(a+b*x^2)^2/x^(5/2)",
	"x^(5/2)*cos(a+b*x^2)",
	// variations: sin, other denominators, negative orders, the other front ends
	"(c+d*x)^(1/3)*sin(a+b*x)",
	"cos(a+b*x)/(c+d*x)^(5/3)",
	"cos(a+b*x)^2*(c+d*x)^(1/4)",
	"x^(2/3)*cos(x)",
	"sin(a+b*x^2)/x^(1/2)",
	"x^(-7/2)*sin(a+b*x^3)",
	"cos(a+b*sqrt(x))*x^(1/3)",
	"x^(-3/2)*sin(a+b/x^2)",
	"(1+cos(a+b*x))*(c+d*x)^(1/3)",
}

func TestSiCiFresnelIncompleteGamma(t *testing.T) {
	for _, row := range siciFresnelGammaRows {
		row := row
		t.Run(row, func(t *testing.T) {
			runSiCiFresnelRow(t, row)
			parsed, _ := parser.Parse(row)
			ans, ok := tryIntegrateTrigSiCiFresnel(parsed, "x", nil)
			if ok && !strings.Contains(ans, "GammaInc(") {
				t.Errorf("%s: expected an incomplete-gamma answer, got %s", row, ans)
			}
		})
	}
}

// ---- F-cbrtlin: theta = a + b (c0+d x)^(1/3), cofactor 1/x or 1/x^2 -------------------------------

var siciFresnelCbrtRows = []string{
	"cos(a+b*(c+d*x)^(1/3))/x",
	"cos(a+b*(c+d*x)^(1/3))/x^2",
	"sin(a+b*(c+d*x)^(1/3))/x",
	"sin(a+b*(c+d*x)^(1/3))/x^2",
	"cos(a+b*cbrt(c+d*x))/x",
	"cos(a+b*(8+x)^(1/3))/x",       // c0 a rational cube: exact roots
	"cos(a+b*(1+2*x)^(1/3))/x^2",   // c0 = 1
	"cos(1+(2-x)^(1/3))/x",         // numeric, c0 not a cube
	"sin(1+2*(-8+3*x)^(1/3))/x^2",  // negative cube
	"cos(a+b*(2*x)^(1/3))/x",       // c0 = 0
	"cos(a+b*(d*x)^(1/3))/x^2",     // c0 = 0, symbolic slope
	"cos(a+b*(c+d*x)^(1/3))^2/x",   // linearised: constant term gives the log
	"sin(a+b*(c+d*x)^(1/3))^3/x^2", // multiples j*theta
}

func TestSiCiFresnelCubeRootLinear(t *testing.T) {
	for _, row := range siciFresnelCbrtRows {
		row := row
		t.Run(row, func(t *testing.T) { runSiCiFresnelRow(t, row) })
	}
}
