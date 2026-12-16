package polynomial

import (
	"os"
	"strings"
	"testing"

	"ferratica/ast"
)

// RUBI 4.7.5 rows whose trig argument theta = a + s*log(c*x^n) has a PARAMETER-RADICAL slope:
// theta' = beta/x with beta^2 = -r^2 exactly, r in Q(params) (Ferratica-o8us8.2). iota = r/beta is
// a square root of -1 on the integrand's own branch, and w = exp(iota*theta) = K*x^r with K locally
// constant (integrate_trig_imaginary_log.go, integrate_trig_imaginary_log_iota.go).

type b14ImagLogRadicalRow struct {
	line      int
	integrand string
	expected  string
	params    []string
}

var b14ImagLogRadicalRows = []b14ImagLogRadicalRow{
	{25, "x^m*sin(a+log(c*x^n)*sqrt(-(1+m)^2/n^2))", "-1/4*e^(a*(1+m)/(n*sqrt(-(1+m)^2/n^2)))*x^(1+m)*(c*x^n)^((1+m)/n)/(n*sqrt(-(1+m)^2/n^2))+1/2*e^(a*n*sqrt(-(1+m)^2/n^2)/(1+m))*(1+m)*x^(1+m)*log(x)/(n*(c*x^n)^((1+m)/n)*sqrt(-(1+m)^2/n^2))", []string{"a", "c", "m", "n"}},
	{26, "x^2*sin(a+log(c*x^n)*sqrt((-9)/n^2))", "1/12*n*x^3*(c*x^n)^(3/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/2*e^(a*n*sqrt((-1)/n^2))*n*x^3*log(x)*sqrt((-1)/n^2)/(c*x^n)^(3/n)", []string{"a", "c", "n"}},
	{27, "x*sin(a+log(c*x^n)*sqrt((-4)/n^2))", "1/8*n*x^2*(c*x^n)^(2/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/2*e^(a*n*sqrt((-1)/n^2))*n*x^2*log(x)*sqrt((-1)/n^2)/(c*x^n)^(2/n)", []string{"a", "c", "n"}},
	{28, "sin(a+log(c*x^n)*sqrt((-1)/n^2))", "1/4*n*x*(c*x^n)^(1/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/2*e^(a*n*sqrt((-1)/n^2))*n*x*log(x)*sqrt((-1)/n^2)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
	{30, "sin(a+log(c*x^n)*sqrt((-1)/n^2))/x^2", "1/4*e^(a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x*(c*x^n)^(1/n))+1/2*n*(c*x^n)^(1/n)*log(x)*sqrt((-1)/n^2)/(e^(a*n*sqrt((-1)/n^2))*x)", []string{"a", "c", "n"}},
	{31, "sin(a+log(c*x^n)*sqrt((-4)/n^2))/x^3", "1/8*e^(a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x^2*(c*x^n)^(2/n))+1/2*n*(c*x^n)^(2/n)*log(x)*sqrt((-1)/n^2)/(e^(a*n*sqrt((-1)/n^2))*x^2)", []string{"a", "c", "n"}},
	{32, "x^m*sin(a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2))^2", "1/2*x^(1+m)/(1+m)-1/8*x^(1+m)*(c*x^n)^((1+m)/n)/(e^(2*a*n*sqrt(-(1+m)^2/n^2)/(1+m))*(1+m))-1/4*e^(2*a*n*sqrt(-(1+m)^2/n^2)/(1+m))*x^(1+m)*log(x)/(c*x^n)^((1+m)/n)", []string{"a", "c", "m", "n"}},
	{33, "x^2*sin(a+log(c*x^n)*sqrt((-9/4)/n^2))^2", "1/6*x^3-1/24*x^3*(c*x^n)^(3/n)/e^(2*a*n*sqrt((-1)/n^2))-1/4*e^(2*a*n*sqrt((-1)/n^2))*x^3*log(x)/(c*x^n)^(3/n)", []string{"a", "c", "n"}},
	{34, "x*sin(a+log(c*x^n)*sqrt((-1)/n^2))^2", "1/4*x^2-1/16*x^2*(c*x^n)^(2/n)/e^(2*a*n*sqrt((-1)/n^2))-1/4*e^(2*a*n*sqrt((-1)/n^2))*x^2*log(x)/(c*x^n)^(2/n)", []string{"a", "c", "n"}},
	{35, "sin(a+log(c*x^n)*sqrt((-1/4)/n^2))^2", "1/2*x-1/8*x*(c*x^n)^(1/n)/e^(2*a*n*sqrt((-1)/n^2))-1/4*e^(2*a*n*sqrt((-1)/n^2))*x*log(x)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
	{37, "sin(a+log(c*x^n)*sqrt((-1/4)/n^2))^2/x^2", "(-1/2)/x+1/8*e^(2*a*n*sqrt((-1)/n^2))/(x*(c*x^n)^(1/n))-1/4*(c*x^n)^(1/n)*log(x)/(e^(2*a*n*sqrt((-1)/n^2))*x)", []string{"a", "c", "n"}},
	{38, "sin(a+log(c*x^n)*sqrt((-1)/n^2))^2/x^3", "(-1/4)/x^2+1/16*e^(2*a*n*sqrt((-1)/n^2))/(x^2*(c*x^n)^(2/n))-1/4*(c*x^n)^(2/n)*log(x)/(e^(2*a*n*sqrt((-1)/n^2))*x^2)", []string{"a", "c", "n"}},
	{39, "x^m*sin(a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2))^3", "8/5*x^(1+m)*sin(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))/(1+m)-4/5*x^(1+m)*sin(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))^3/(1+m)-4/5*n*x^(1+m)*cos(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))*sqrt(-(1+m)^2/n^2)/(1+m)^2+6/5*n*x^(1+m)*cos(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))*sin(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))^2*sqrt(-(1+m)^2/n^2)/(1+m)^2", []string{"a", "c", "m", "n"}},
	{40, "x^2*sin(a+log(c*x^n)*sqrt((-1)/n^2))^3", "-3/16*e^(a*n*sqrt((-1)/n^2))*n*x^3*sqrt((-1)/n^2)/(c*x^n)^(1/n)+3/32*n*x^3*(c*x^n)^(1/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/48*n*x^3*(c*x^n)^(3/n)*sqrt((-1)/n^2)/e^(3*a*n*sqrt((-1)/n^2))+1/8*e^(3*a*n*sqrt((-1)/n^2))*n*x^3*log(x)*sqrt((-1)/n^2)/(c*x^n)^(3/n)", []string{"a", "c", "n"}},
	{41, "x*sin(a+log(c*x^n)*sqrt((-4/9)/n^2))^3", "-9/32*e^(a*n*sqrt((-1)/n^2))*n*x^2*sqrt((-1)/n^2)/(c*x^n)^(2/3/n)+9/64*n*x^2*(c*x^n)^(2/3/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/32*n*x^2*(c*x^n)^(2/n)*sqrt((-1)/n^2)/e^(3*a*n*sqrt((-1)/n^2))+1/8*e^(3*a*n*sqrt((-1)/n^2))*n*x^2*log(x)*sqrt((-1)/n^2)/(c*x^n)^(2/n)", []string{"a", "c", "n"}},
	{42, "sin(a+log(c*x^n)*sqrt((-1/9)/n^2))^3", "-9/16*e^(a*n*sqrt((-1)/n^2))*n*x*sqrt((-1)/n^2)/(c*x^n)^(1/3/n)+9/32*n*x*(c*x^n)^(1/3/n)*sqrt((-1)/n^2)/e^(a*n*sqrt((-1)/n^2))-1/16*n*x*(c*x^n)^(1/n)*sqrt((-1)/n^2)/e^(3*a*n*sqrt((-1)/n^2))+1/8*e^(3*a*n*sqrt((-1)/n^2))*n*x*log(x)*sqrt((-1)/n^2)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
	{44, "sin(a+log(c*x^n)*sqrt((-1/9)/n^2))^3/x^2", "-1/16*e^(3*a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x*(c*x^n)^(1/n))+9/32*e^(a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x*(c*x^n)^(1/3/n))-9/16*n*(c*x^n)^(1/3/n)*sqrt((-1)/n^2)/(e^(a*n*sqrt((-1)/n^2))*x)-1/8*n*(c*x^n)^(1/n)*log(x)*sqrt((-1)/n^2)/(e^(3*a*n*sqrt((-1)/n^2))*x)", []string{"a", "c", "n"}},
	{45, "sin(a+log(c*x^n)*sqrt((-4/9)/n^2))^3/x^3", "-1/32*e^(3*a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x^2*(c*x^n)^(2/n))+9/64*e^(a*n*sqrt((-1)/n^2))*n*sqrt((-1)/n^2)/(x^2*(c*x^n)^(2/3/n))-9/32*n*(c*x^n)^(2/3/n)*sqrt((-1)/n^2)/(e^(a*n*sqrt((-1)/n^2))*x^2)-1/8*n*(c*x^n)^(2/n)*log(x)*sqrt((-1)/n^2)/(e^(3*a*n*sqrt((-1)/n^2))*x^2)", []string{"a", "c", "n"}},
	{46, "x^m*sin(a+log(c*x^2)*sqrt(-1/4*(1+m)^2))", "-1/4*e^(a*(1+m)/sqrt(-(1+m)^2))*x^(1+m)*(c*x^2)^(1/2*(1+m))/sqrt(-(1+m)^2)+1/2*e^(a*sqrt(-(1+m)^2)/(1+m))*(1+m)*x^(1+m)*(c*x^2)^(1/2*(-1-m))*log(x)/sqrt(-(1+m)^2)", []string{"a", "c", "m"}},
	{48, "x^m*sin(a+log(c*x^2)*sqrt(-1/16*(1+m)^2))^2", "1/2*x^(1+m)/(1+m)-1/8*e^(2*a*(1+m)/sqrt(-(1+m)^2))*x^(1+m)*(c*x^2)^(1/2*(1+m))/(1+m)-1/4*x^(1+m)*(c*x^2)^(1/2*(-1-m))*log(x)/e^(2*a*(1+m)/sqrt(-(1+m)^2))", []string{"a", "c", "m"}},
	{50, "x^m*sin(a+log(c*x^2)*sqrt(-1/36*(1+m)^2))^3", "9/16*e^(a*sqrt(-(1+m)^2)/(1+m))*x^(1+m)*(c*x^2)^(1/6*(-1-m))/sqrt(-(1+m)^2)-9/32*e^(a*(1+m)/sqrt(-(1+m)^2))*x^(1+m)*(c*x^2)^(1/6*(1+m))/sqrt(-(1+m)^2)+1/16*e^(3*a*(1+m)/sqrt(-(1+m)^2))*x^(1+m)*(c*x^2)^(1/2*(1+m))/sqrt(-(1+m)^2)-1/8*(1+m)*x^(1+m)*(c*x^2)^(1/2*(-1-m))*log(x)/(e^(3*a*(1+m)/sqrt(-(1+m)^2))*sqrt(-(1+m)^2))", []string{"a", "c", "m"}},
	{103, "x^m*cos(a+log(c*x^n)*sqrt(-(1+m)^2/n^2))", "1/4*e^(a*(1+m)/(n*sqrt(-(1+m)^2/n^2)))*x^(1+m)*(c*x^n)^((1+m)/n)/(1+m)+1/2*e^(a*n*sqrt(-(1+m)^2/n^2)/(1+m))*x^(1+m)*log(x)/(c*x^n)^((1+m)/n)", []string{"a", "c", "m", "n"}},
	{104, "cos(a+log(c*x^n)*sqrt((-1)/n^2))", "1/4*x*(c*x^n)^(1/n)/e^(a*n*sqrt((-1)/n^2))+1/2*e^(a*n*sqrt((-1)/n^2))*x*log(x)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
	{105, "x^m*cos(a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2))^2", "1/2*x^(1+m)/(1+m)+1/8*x^(1+m)*(c*x^n)^((1+m)/n)/(e^(2*a*n*sqrt(-(1+m)^2/n^2)/(1+m))*(1+m))+1/4*e^(2*a*n*sqrt(-(1+m)^2/n^2)/(1+m))*x^(1+m)*log(x)/(c*x^n)^((1+m)/n)", []string{"a", "c", "m", "n"}},
	{106, "cos(a+log(c*x^n)*sqrt((-1/4)/n^2))^2", "1/2*x+1/8*x*(c*x^n)^(1/n)/e^(2*a*n*sqrt((-1)/n^2))+1/4*e^(2*a*n*sqrt((-1)/n^2))*x*log(x)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
	{107, "x^m*cos(a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2))^3", "8/5*x^(1+m)*cos(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))/(1+m)-4/5*x^(1+m)*cos(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))^3/(1+m)+4/5*n*x^(1+m)*sin(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))*sqrt(-(1+m)^2/n^2)/(1+m)^2-6/5*n*x^(1+m)*cos(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))^2*sin(a+1/2*log(c*x^n)*sqrt(-(1+m)^2/n^2))*sqrt(-(1+m)^2/n^2)/(1+m)^2", []string{"a", "c", "m", "n"}},
	{108, "cos(a+log(c*x^n)*sqrt((-1/9)/n^2))^3", "9/16*e^(a*n*sqrt((-1)/n^2))*x/(c*x^n)^(1/3/n)+9/32*x*(c*x^n)^(1/3/n)/e^(a*n*sqrt((-1)/n^2))+1/16*x*(c*x^n)^(1/n)/e^(3*a*n*sqrt((-1)/n^2))+1/8*e^(3*a*n*sqrt((-1)/n^2))*x*log(x)/(c*x^n)^(1/n)", []string{"a", "c", "n"}},
}

// b14ImagLogRadicalCertified checks an answer against the integrand by branch-aware complex AD, and that
// the answer scaled by 11/10 is refuted (the certificate is not vacuous).
func b14ImagLogRadicalCertified(t *testing.T, integrand, answer string) {
	t.Helper()
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified (%v): %s", integrand, ver.Error, answer)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, "(11/10)*("+answer+")", "x"); !ver.Refuted() {
		t.Fatalf("%s: tampered answer must be refuted", integrand)
	}
}

// The route itself on every family row: answered, certified, and equivalent to RUBI's answer.
func TestB14ImagLogRadicalRouteFamilyRows(t *testing.T) {
	for _, r := range b14ImagLogRadicalRows {
		out, ok := trigImaginaryLogFallbackOutcome(r.integrand, "x", nil, &IntegrateOptions{Params: r.params, AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("line %d %s: the route declined", r.line, r.integrand)
			continue
		}
		if out.Certificate == nil || out.Certificate.Method != "trig-imaginary-log-euler" {
			t.Errorf("line %d: unexpected certificate %+v", r.line, out.Certificate)
		}
		if !RubiResultEquivalent(r.integrand, "x", out.Formatted, r.expected) {
			t.Errorf("line %d %s: not equivalent to RUBI's answer: %s", r.line, r.integrand, out.Formatted)
		}
	}
}

// The full pipeline (IntegrateStringWithParams, as the RUBI harness calls it) on two fast family rows: the
// post-failure route is reached and its answer is RUBI-equivalent.
func TestB14ImagLogRadicalPipelineReachesRoute(t *testing.T) {
	for _, r := range b14ImagLogRadicalRows {
		if r.line != 28 && r.line != 46 {
			continue
		}
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Fatalf("line %d %s: no answer (%v): %s", r.line, r.integrand, err, got)
		}
		if !RubiResultEquivalent(r.integrand, "x", got, r.expected) {
			t.Fatalf("line %d %s: not equivalent to RUBI's answer: %s", r.line, r.integrand, got)
		}
	}
}

// All 27 family rows through the full pipeline (10-120 s each, most of it in the routes before this one).
func TestB14ImagLogRadicalPipelineFamilyRowsSlow(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1")
	}
	for _, r := range b14ImagLogRadicalRows {
		got, err := IntegrateStringWithParams(r.integrand, "x", r.params)
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Errorf("line %d %s: no answer (%v): %s", r.line, r.integrand, err, got)
			continue
		}
		if !RubiResultEquivalent(r.integrand, "x", got, r.expected) {
			t.Errorf("line %d %s: not equivalent to RUBI's answer: %s", r.line, r.integrand, got)
		}
	}
}

// The exact premise: beta^2 = -r^2 with r in Q(params), decided with the radical as a symbol modulo
// S^2 - R. r is determined up to sign; r^2 is checked against -beta^2 by re-parsing.
func TestB14ImagLogRadicalSlopeExact(t *testing.T) {
	for _, c := range []struct {
		theta  string
		params []string
		r2     string // r^2
	}{
		{"a+log(c*x^n)*sqrt(-(1+m)^2/n^2)", []string{"a", "c", "m", "n"}, "(1+m)^2"},
		{"a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2)", []string{"a", "c", "m", "n"}, "(1+m)^2/4"},
		{"a+log(c*x^2)*sqrt(-1/36*(1+m)^2)", []string{"a", "c", "m"}, "(1+m)^2/9"},
		{"a+log(c*x^n)*sqrt((-4/9)/n^2)", []string{"a", "c", "n"}, "4/9"},
		// the radical in a denominator and as a power: rationalized by the conjugate
		{"a+log(c*x^n)/sqrt(-n^2/(1+m)^2)", []string{"a", "c", "m", "n"}, "(1+m)^2"},
		{"a+log(c*x^n)*(-(2+2*m)^2/n^2)^(1/2)", []string{"a", "c", "m", "n"}, "4*(1+m)^2"},
		// the radical inside an exponent of x (RUBI 4.7.5 lines 259, 301)
		{"a+2*log(c*x^(1/2*sqrt(-(1+m)^2)))", []string{"a", "c", "m"}, "(1+m)^2"},
	} {
		theta := mustParseForTest(t, c.theta)
		slope, ok := trigIotaSlopeOf(theta, "x", c.params, theta)
		if !ok {
			t.Errorf("%s: premise not detected", c.theta)
			continue
		}
		got := strings.TrimSpace(formatExpr(slope.r))
		diff := "(" + got + ")^2-(" + c.r2 + ")"
		if !b14IsZeroOverParams(t, diff, c.params) {
			t.Errorf("%s: r = %s, want r^2 = %s", c.theta, got, c.r2)
		}
	}
}

func b14IsZeroOverParams(t *testing.T, text string, params []string) bool {
	t.Helper()
	rf, ok := trigIotaParamElement(mustParseForTest(t, text), "x", params)
	return ok && rf.IsZero()
}

// Declines of the radical-slope kind: a REAL slope (beta^2 = +r^2, the trig-log chart's case), and
// beta^2 = -R with R not a square in Q(params).
func TestB14ImagLogRadicalSlopeDeclines(t *testing.T) {
	for _, c := range []struct {
		theta  string
		params []string
	}{
		{"a+log(c*x^n)*sqrt((1+m)^2/n^2)", []string{"a", "c", "m", "n"}},
		{"a+log(c*x^n)*sqrt(-(1+m)/n^2)", []string{"a", "c", "m", "n"}},
		{"a+log(c*x^n)*sqrt(-2/n^2)", []string{"a", "c", "n"}},
		{"a+log(c*x^n)*sqrt((-1)/n^2)+log(c*x^n)*sqrt(m)", []string{"a", "c", "m", "n"}},
		// no radical: beta in Q(params) can never square to -r^2 with r != 0
		{"a+b*log(c*x^n)", []string{"a", "b", "c", "n"}},
		// the imaginary unit is the numeric unit-i kind, never this one
		{"a+i*log(x)", []string{"a"}},
	} {
		theta := mustParseForTest(t, c.theta)
		if slope, ok := trigIotaSlopeOf(theta, "x", c.params, theta); ok {
			t.Errorf("%s: must decline, got r = %s", c.theta, formatExpr(slope.r))
		}
	}
	for _, c := range []struct {
		integrand string
		params    []string
	}{
		{"x^m*sin(a+log(c*x^n)*sqrt((1+m)^2/n^2))", []string{"a", "c", "m", "n"}},
		{"x^m*sin(a+log(c*x^n)*sqrt(-(1+m)/n^2))", []string{"a", "c", "m", "n"}},
	} {
		if out, ok := trigImaginaryLogFallbackOutcome(c.integrand, "x", nil, &IntegrateOptions{Params: c.params, AllowHeuristics: true}, nil); ok {
			t.Errorf("%s: the route must decline, got %s", c.integrand, out.Formatted)
		}
	}
}

// Variations the rule must also cover: tan and sec of the same theta, r = 2*(1+m), a non-resonant cubic
// power of x, resonant modes of a square and a cube, and a cosine with a radical written as a power. Each
// answer is certified against the integrand (and refuted when scaled). (x^m*tan of the same theta is not
// here: its inner integral is a RootSum, which this route never prints.)
func TestB14ImagLogRadicalVariations(t *testing.T) {
	const anyLog, noLog, withLog = 0, 1, 2
	for _, c := range []struct {
		integrand string
		params    []string
		log       int // withLog: a resonant mode x^(-1) gives log(x); noLog: no mode is resonant
	}{
		{"tan(a+log(c*x^n)*sqrt((-1)/n^2))/x", []string{"a", "c", "n"}, anyLog},
		{"x*tan(a+log(c*x^n)*sqrt((-4)/n^2))^2", []string{"a", "c", "n"}, anyLog},
		{"x^m*sec(a+log(c*x^n)*sqrt(-(1+m)^2/n^2))", []string{"a", "c", "m", "n"}, anyLog},
		{"x^m*sin(a+log(c*x^n)*sqrt(-4*(1+m)^2/n^2))", []string{"a", "c", "m", "n"}, noLog},
		{"x^m*cos(a+log(c*x^n)*sqrt(-1/4*(1+m)^2/n^2))", []string{"a", "c", "m", "n"}, noLog},
		{"x^m*cos(a+log(c*x^n)*sqrt(-(1+m)^2/n^2))^3", []string{"a", "c", "m", "n"}, withLog},
		{"x^3*sin(a+log(c*x^n)*sqrt((-4)/n^2))", []string{"a", "c", "n"}, noLog},
		{"x^3*cos(a+log(c*x^n)*sqrt((-4)/n^2))^2", []string{"a", "c", "n"}, withLog},
		{"cos(a+log(c*x^n)*((-1)/n^2)^(1/2))/x^2", []string{"a", "c", "n"}, withLog},
		// the radical inside the logarithm's argument: iota*gamma is not in Q(params), so K is printed as
		// exp(iota*theta)*x^(-r) (trigIotaLogForm declines, kExpr's general form)
		{"x^m*sin(a+2*log(c*x^(1/2*sqrt(-(1+m)^2))))", []string{"a", "c", "m"}, withLog},
		{"x^m*sec(a+2*log(c*x^(1/2*sqrt(-(1+m)^2))))^3", []string{"a", "c", "m"}, anyLog},
	} {
		out, ok := trigImaginaryLogFallbackOutcome(c.integrand, "x", nil, &IntegrateOptions{Params: c.params, AllowHeuristics: true}, nil)
		if !ok {
			t.Errorf("%s: the route declined", c.integrand)
			continue
		}
		b14ImagLogRadicalCertified(t, c.integrand, out.Formatted)
		if c.log == anyLog {
			continue
		}
		if hasLog := b14HasLogTerm(t, out.Formatted); hasLog != (c.log == withLog) {
			t.Errorf("%s: log(x) term present = %v, want %v: %s", c.integrand, hasLog, c.log == withLog, out.Formatted)
		}
	}
}

// b14HasLogTerm reports a log(x) of the answer outside any exp(...) (an exp(m*log(x)) is a power of x, not
// the logarithm of a resonant mode).
func b14HasLogTerm(t *testing.T, answer string) bool {
	t.Helper()
	found := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			name := strings.ToLower(n.Callee.Name)
			if name == "exp" {
				return
			}
			if name == "log" && len(n.Args) == 1 && strings.TrimSpace(formatExpr(n.Args[0])) == "x" {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(mustParseForTest(t, answer))
	return found
}
