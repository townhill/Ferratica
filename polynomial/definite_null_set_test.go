package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// An inner value that holds for u != 0 may be integrated over the outer variables only when u is 0
// on a null set of them. The integrands of the first list are undefined on a whole interval or region
// of the outer variables, where the inner value 0 would hide it.
func TestIteratedConditionOnAnInterval(t *testing.T) {
	one := IntegrationRange{"x", "-1", "1"}
	y := func(lo, hi string) IntegrationRange { return IntegrationRange{"y", lo, hi} }
	z := func(lo, hi string) IntegrationRange { return IntegrationRange{"z", lo, hi} }
	for _, c := range []struct {
		expr   string
		ranges []IntegrationRange
	}{
		{"x/(abs(y)-y)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(abs(y)-y)", []IntegrationRange{one, y("1", "-1")}},
		{"x/(abs(y)-y)", []IntegrationRange{one, y("-oo", "oo")}},
		{"sin(x)/(abs(y)-y)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(sqrt(y^2)-y)", []IntegrationRange{one, y("-1", "1")}},
		{"x/floor(y)", []IntegrationRange{one, y("0", "2")}},
		{"x/(floor(y)-1)", []IntegrationRange{one, y("0", "3")}},
		{"x/(floor(y)+1)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(sign(y)-1)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(sign(y)+1)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(arctan(y)+arctan(1/y)-pi/2)", []IntegrationRange{one, y("-1", "1")}},
		{"x/(abs(y-z)-y+z)", []IntegrationRange{one, y("0", "1"), z("0", "1")}},
		{"x/(abs(z)-z)", []IntegrationRange{one, y("0", "1"), z("-1", "1")}},
		{"x/(y*(abs(z)-z))", []IntegrationRange{one, y("0", "1"), z("-1", "1")}},
	} {
		r, err := IteratedIntegrateReport(c.expr, c.ranges)
		if err == nil {
			t.Errorf("%s over %v = %q, but the integrand is undefined on a region", c.expr, c.ranges, r.Value)
		} else if !strings.Contains(err.Error(), "almost every") {
			t.Errorf("%s: declined for another reason: %v", c.expr, err)
		}
	}
	for _, c := range []struct {
		expr   string
		ranges []IntegrationRange
		want   string
		conds  string
	}{
		{"x/(abs(y)-y)", []IntegrationRange{one, y("-2", "-1")}, "0", ""},
		{"x/(abs(y)+1)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(abs(y)-1/2)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(2*abs(y)-y)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/sign(y)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/floor(y)", []IntegrationRange{one, y("1", "3")}, "0", ""},
		{"x/floor(y)", []IntegrationRange{one, y("-2", "0")}, "0", ""},
		{"x/(floor(y)+3)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(2*floor(y)-5)", []IntegrationRange{one, y("0", "2")}, "0", ""},
		{"x/sqrt(y)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(sin(y)+cos(y))", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(arctan(y)-y)", []IntegrationRange{one, y("-1", "1")}, "0", ""},
		{"x/(y-z)", []IntegrationRange{one, y("0", "1"), z("0", "1")}, "0", ""},
		{"x/(y-z)", []IntegrationRange{one, y("0", "z"), z("0", "1")}, "0", ""},
		{"cos(x*y)", []IntegrationRange{{"x", "0", "1"}, y("0", "1")}, "Si(1)", ""},
		// The condition that u is not 0 for every y is one on the other symbols.
		{"x/(a*y)", []IntegrationRange{one, y("1", "2")}, "0", "a != 0"},
		{"x/(a*y+b)", []IntegrationRange{one, y("1", "2")}, "0", "a != 0"},
		{"x/(exp(a*y)-1)", []IntegrationRange{one, y("-1", "1")}, "0", "a != 0"},
		{"x/(a*y+1)", []IntegrationRange{one, y("1", "2")}, "0", ""},
	} {
		r, err := IteratedIntegrateReport(c.expr, c.ranges)
		if err != nil {
			t.Errorf("%s over %v: %v", c.expr, c.ranges, err)
			continue
		}
		if conds := strings.Join(r.Conditions, " and "); r.Value != c.want || conds != c.conds {
			t.Errorf("%s over %v = %q for %q, want %q for %q", c.expr, c.ranges, r.Value, conds, c.want, c.conds)
		}
	}
}

// Every claim of nullZeros is compared with values of u: a function that is 0 at one of many points
// without a pattern is 0 on an interval. The functions are the sums and differences of the terms.
func TestNullZerosAgainstValues(t *testing.T) {
	terms := []string{
		"y", "2*y", "abs(y)", "sqrt(y^2)", "sign(y)", "y*sign(y)", "floor(y)", "sin(y)", "abs(sin(y))",
		"sqrt(y+1)", "sqrt(1-y)*sqrt(1+y)", "sqrt(1-y^2)", "sqrt(y)", "cbrt(y)", "y^(3/2)", "log(y^2)",
		"2*log(abs(y))", "log(y+2)", "exp(y)", "exp(abs(y))", "arctan(y)", "arctan(1/y)", "arcsin(y)",
		"abs(y+z)", "abs(y)+abs(z)", "z", "y*z", "sqrt(z^2)", "sqrt(y^2*z^2)",
		"cos(y)^2", "sin(y)^2", "1", "pi/2", "0",
	}
	outer := []IntegrationRange{{"y", "-1", "1"}, {"z", "-1/2", "2"}}
	facts, _, err := iteratedRangeFacts(append([]IntegrationRange{{"x", "0", "1"}}, outer...))
	if err != nil {
		t.Fatal(err)
	}
	var points []map[string]float64
	for i := 1; i <= 40; i++ {
		_, a := cmplxFraction(float64(i) * 0.6180339887498949)
		_, b := cmplxFraction(float64(i) * 0.7548776662466927)
		points = append(points, map[string]float64{"y": -1 + 2*a, "z": -0.5 + 2.5*b})
	}
	proved, open, vanishing := 0, 0, 0
	for i, a := range terms {
		for _, b := range terms[i+1:] {
			for _, op := range []string{"+", "-"} {
				text := a + op + "(" + b + ")"
				parsed, err := parseStandaloneExpr(text)
				if err != nil {
					t.Fatalf("%s: %v", text, err)
				}
				zeros := 0
				for _, p := range points {
					value, ok := dfNumeric(parsed, p)
					if !ok {
						t.Fatalf("%s has no value at %v", text, p)
					}
					if cmplx.Abs(value) < 1e-12 {
						zeros++
					}
				}
				v := newDfEnv()
				v.facts.set(append([]dfFact(nil), facts[0]...))
				u, ok := v.readForm(text)
				if !ok {
					t.Fatalf("%s could not be read", text)
				}
				needs, null := v.nullZeros(u, outer)
				switch {
				case null && len(needs) > 0:
					t.Errorf("%s: needs %d conditions, and has no other symbol", text, len(needs))
				case null && zeros > 0:
					t.Errorf("%s: claimed to have null zeros, and is 0 at %d of %d points", text, zeros, len(points))
				case null:
					proved++
				case zeros > 0:
					vanishing++
				default:
					open++
				}
			}
		}
	}
	t.Logf("%d proved, %d not proved, %d vanish on a region", proved, open, vanishing)
	if proved < 900 || vanishing < 20 {
		t.Errorf("%d proved and %d that vanish on a region: the test has lost its cases", proved, vanishing)
	}
}

func cmplxFraction(x float64) (whole, fraction float64) {
	whole = float64(int64(x))
	return whole, x - whole
}
