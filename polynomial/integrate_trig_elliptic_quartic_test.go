package polynomial

import (
	"fmt"
	"os"
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Tests of the round 4 family L routes: the quartic radical (integrate_trig_elliptic_quartic.go), (g tan u)^p over
// a linear form (integrate_trig_tan_linear.go) and sin^n cos^odd times a rational function
// (integrate_trig_sinpower_rational.go).

var l4Params = []string{"a", "b", "c", "d", "e", "f", "g", "n", "p"}

// l4Instantiate replaces the named parameters by numbers (word boundaries only).
func l4Instantiate(s string, vals map[string]float64) string {
	for name, v := range vals {
		re := regexp.MustCompile(`\b` + name + `\b`)
		s = re.ReplaceAllString(s, fmt.Sprintf("(%v)", v))
	}
	return s
}

// l4Answer runs the public entry and returns the text, requiring a special-function answer.
func l4Answer(t *testing.T, expr string, params []string) string {
	t.Helper()
	res, err := IntegrateStringWithParams(expr, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if IsNoElementaryAnswerOutput(res) || !verifyHypergeometricAnswerByComplexAD(expr, res, "x").Certifies() {
		t.Fatalf("%s: not a certified special-function answer: %.200s", expr, res)
	}
	return strings.TrimSpace(strings.TrimPrefix(res, "= "))
}

// l4RealSets checks the derivative on the real line for instantiated parameter sets (both signs).
func l4RealSets(t *testing.T, expr, answer string, sets []map[string]float64) {
	t.Helper()
	for _, s := range sets {
		ie, ae := l4Instantiate(expr, s), l4Instantiate(answer, s)
		if !verifyHypergeometricAnswerByComplexAD(ie, ae, "x").Certifies() {
			t.Errorf("%s with %v: complex certificate refuses the instantiated answer", expr, s)
			continue
		}
		if ok, why := lpRealAxisAccept(ie, ae, "x"); !ok && why != lpNoRealSample {
			t.Errorf("%s with %v: real axis: %s", expr, s, why)
		}
	}
}

func l4Tamper(t *testing.T, expr, answer string) {
	t.Helper()
	if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+answer+")", "x").Certifies() {
		t.Errorf("%s: tampered answer was certified", expr)
	}
}

func TestQuarticRadicalFamily(t *testing.T) {
	sets := []map[string]float64{
		{"a": 2, "b": 3, "d": 1, "c": 0.4},
		{"a": 2, "b": -1, "d": 1.5, "c": 0.4},
		{"a": 3, "b": 0.5, "d": -1, "c": 1.1},
	}
	for _, phase := range []string{"c", "e"} {
		for famIdx, fam := range []string{
			"1/sqrt(a+b*sin(%s+d*x)^4)",
			"tan(%s+d*x)^2/sqrt(a+b*sin(%s+d*x)^4)",
			"csc(%s+d*x)/sqrt(a+b*sin(%s+d*x)^4)",
		} {
			// Each family costs 15-20 s per phase; the first family runs by default and the other two are
			// opt-in (BL_SLOW_TESTS=1), like the other expensive tests.
			if famIdx > 0 && os.Getenv("BL_SLOW_TESTS") == "" {
				continue
			}
			expr := strings.ReplaceAll(fam, "%s", phase)
			params := []string{"a", "b", "d", phase}
			ans := l4Answer(t, expr, params)
			s2 := make([]map[string]float64, len(sets))
			for i, s := range sets {
				m := map[string]float64{}
				for k, v := range s {
					m[k] = v
				}
				if phase == "e" {
					m["e"] = 0.7
				}
				s2[i] = m
			}
			if phase == "c" {
				l4RealSets(t, expr, ans, s2)
			}
			if phase == "e" {
				l4Tamper(t, expr, ans)
			}
		}
	}
}

// Variations that are not RUBI rows: other powers, the c-class with a positive radical power, higher csc.
func TestQuarticRadicalVariations(t *testing.T) {
	for _, expr := range []string{
		"csc(c+d*x)^2*sqrt(a+b*sin(c+d*x)^4)",
		"sin(c+d*x)^3/sqrt(a+b*sin(c+d*x)^4)",
		"cot(c+d*x)^4/sqrt(a+b*sin(c+d*x)^4)",
	} {
		l4Answer(t, expr, []string{"a", "b", "c", "d"})
	}
}

func TestQuarticRadicalDeclines(t *testing.T) {
	for _, expr := range []string{
		"1/sqrt(a+b*sin(x)^3)",                           // not a quartic in sin
		"cos(x)/sqrt(a+b*sin(x)^4)",                      // even in c, odd in s... class s: not in the genus-1 classes
		"1/sqrt(a+b*sin(x)^4)+csc(x)/sqrt(a+b*sin(x)^4)", // two parity classes
		"1/sqrt(a+b*sin(x)^4)+1/sqrt(a+c*sin(x)^4)",      // two radicands
	} {
		parsed, _ := parser.Parse(expr)
		if _, ok := quartRun(parsed, "x", []string{"a", "b", "c"}, nil); ok {
			t.Errorf("%s was not declined", expr)
		}
	}
}

func TestTanLinearFamily(t *testing.T) {
	sets := []map[string]float64{
		{"a": 2, "b": 1, "g": 1.5, "p": 0.3, "f": 1.1},
		{"a": 1, "b": 3, "g": 2, "p": -0.4, "f": 0.8},
		{"a": -2, "b": 1, "g": 1, "p": 0.6, "f": -1},
	}
	for _, expr := range []string{
		"(g*tan(c+f*x))^p/(a+b*sin(c+f*x))",
		"(g*tan(c+f*x))^p/(a+b*cos(c+f*x))^2",
	} {
		ans := l4Answer(t, expr, []string{"a", "b", "c", "f", "g", "p"})
		for i := range sets {
			sets[i]["c"] = 0.3
		}
		l4RealSets(t, expr, ans, sets)
		l4Tamper(t, expr, ans)
	}
}

func TestTanLinearPhaseEAndVariations(t *testing.T) {
	for _, expr := range []string{
		"(g*tan(e+f*x))^p/(a+b*sin(e+f*x))^2",
		"sqrt(g*tan(e+f*x))/(a+b*cos(e+f*x))",
		"tan(c+f*x)^p/(a+b*sin(c+f*x))^3",
	} {
		l4Answer(t, expr, []string{"a", "b", "e", "c", "f", "g", "p"})
	}
}

func TestTanLinearDeclines(t *testing.T) {
	for _, expr := range []string{
		"(g*tan(x))^p/(a+b*sin(x)+c*cos(x))",
		"(g*tan(x))^p/(a+b*sin(x))^4",
		"tan(x)^2/(a+b*sin(x))",
		"(g*tan(x))^p/(a+b*sin(2*x))*sin(x)",
	} {
		parsed, _ := parser.Parse(expr)
		if _, ok := tlRun(parsed, "x", []string{"a", "b", "c", "g", "p"}, nil); ok {
			t.Errorf("%s was not declined", expr)
		}
	}
}

func TestSinPowerRationalFamily(t *testing.T) {
	sets := []map[string]float64{
		{"a": 2, "b": 1, "n": 0.5, "d": 1.2, "c": 0.3},
		{"a": 1, "b": 3, "n": -0.3, "d": 1, "c": 0.5},
		{"a": -2, "b": 1, "n": 1.5, "d": -1, "c": 0.2},
	}
	for _, expr := range []string{
		"sec(c+d*x)^5*sin(c+d*x)^n/(a+b*sin(c+d*x))",
		"sec(c+d*x)^3*sin(c+d*x)^n/(a+b*sin(c+d*x))^2",
		"csc(c+d*x)^3*cos(c+d*x)^n/(a+b*cos(c+d*x))",
	} {
		ans := l4Answer(t, expr, []string{"a", "b", "c", "d", "n"})
		l4RealSets(t, expr, ans, sets)
		l4Tamper(t, expr, ans)
	}
}

func TestSinPowerRationalPhaseEAndDeclines(t *testing.T) {
	l4Answer(t, "sec(e+d*x)^5*sin(e+d*x)^n/(a+b*sin(e+d*x))", []string{"a", "b", "d", "e", "n"})
	for _, expr := range []string{
		"sin(x)^n/(a+b*sin(x))",          // companion exponent 0 (even): not in the class
		"sec(x)^4*sin(x)^n/(a+b*sin(x))", // even companion exponent
		"sec(x)^5*sin(x)^n/(a+b*cos(x))", // linear form in the other function
		"sec(x)^5*sin(x)^n*cos(x)^m",     // two non-integer powers
	} {
		parsed, _ := parser.Parse(expr)
		if _, ok := spRun(parsed, "x", []string{"a", "b", "n", "m"}); ok {
			t.Errorf("%s was not declined", expr)
		}
	}
}
