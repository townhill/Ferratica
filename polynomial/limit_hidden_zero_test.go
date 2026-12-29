package polynomial

import "testing"

// A constant that is 0 by an identity, and that the field of the builder takes for nonzero, must not be
// divided by: w/(0+w) at 0 was given as 0. The first case is that of Gruntz, Diss. ETH 11432 (1996),
// p. 110, whose limit is 0.24629...: this engine may decline it, and may not answer 0.
func TestLimitHiddenZeroConstants(t *testing.T) {
	const (
		quartic = "(2^(1/4)*(2^(1/2)+2)-(8+6*2^(1/2))^(1/2))"
		nested  = "(sqrt(5+2*sqrt(6))-sqrt(2)-sqrt(3))"
		arcs    = "(atan(1/2)+atan(1/3)-pi/4)"
		machin  = "(4*atan(1/5)-atan(1/239)-pi/4)"
	)
	for _, c := range []struct {
		expr, point string
		want        string // "" when only a wrong answer is refused
		wrong       string
	}{
		{"w/((1+w)*2^(1/4)*(2^(1/2)+2)-(8+6*2^(1/2))^(1/2))", "0", "", "0"},
		{"w/((1+w)*sqrt(5+2*sqrt(6))-sqrt(2)-sqrt(3))", "0", "", "0"},
		// Proved zero, by logarithms over the primes and by minimal polynomials.
		{"w/((ln(6)-ln(2)-ln(3))+w)", "0", "1", "0"},
		{"w/((ln(12)-2*ln(2)-ln(3))+3*w)", "0", "1/3", "0"},
		{"w/(" + quartic + "+w)", "0", "1", "0"},
		{"w/(" + nested + "+w)", "0", "1", "0"},
		{"w/(cos(pi/5)-(1+sqrt(5))/4+w)", "0", "1", "0"},
		{"(w-1)/(" + nested + "+w-1)", "1", "1", "0"},
		{"sin(w)/(" + quartic + "+w)", "0", "1", "0"},
		// Zero at 200 bits and not proved.
		{"w/(" + arcs + "+w)", "0", "", "0"},
		{"w/(" + machin + "+w)", "0", "", "0"},
		{"a*w/(" + arcs + "+w)", "0", "", "0"},
		{"ln(" + arcs + "+w)", "0", "", ""},
		// At infinity the constant is a leading coefficient.
		{"1/(x*" + quartic + "+1)", "oo", "1", "0"},
		{"x*" + nested + "+1", "oo", "1", "oo"},
		{"1/(x*" + arcs + "+1)", "oo", "", "0"},
		{"(x+1)/(x^2*" + arcs + "+x)", "oo", "", "0"},
		// Constants that are small and not 0.
		{"w/(sqrt(2)+sqrt(3)-3146264369941973/10^15+w)", "0", "0", "1"},
		{"w/(atan(1/2)+atan(1/3)-pi/4+10^(-30)+w)", "0", "0", "1"},
		{"1/(x*(ln(6)-ln(2)-ln(3)+10^(-40))+1)", "oo", "0", "1"},
		{"w/(ln(6)-ln(2)-ln(5)+w)", "0", "0", "1"},
	} {
		variable := "w"
		if c.point == "oo" {
			variable = "x"
		}
		got, err := LimitString(c.expr, variable, c.point)
		switch {
		case c.want != "" && (err != nil || got != c.want):
			t.Errorf("limit of %s at %s: %q, %v, want %q", c.expr, c.point, got, err, c.want)
		case c.want == "" && err == nil && got == c.wrong:
			t.Errorf("limit of %s at %s: the wrong answer %q", c.expr, c.point, got)
		case c.want == "":
			t.Logf("limit of %s at %s: %q, %v", c.expr, c.point, got, err)
		}
	}
}

func TestConstantProvedZeroByIdentity(t *testing.T) {
	for _, c := range []struct {
		expr          string
		seems, proved bool
	}{
		{"ln(6)-ln(2)-ln(3)", true, true},
		{"sqrt(3+2*sqrt(2))-1-sqrt(2)", true, true},
		{"cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)-1/2", true, true},
		{"2^(1/3)*4^(1/3)-2+sqrt(8)-2*sqrt(2)", true, true},
		{"atan(1/2)+atan(1/3)-pi/4", true, false},
		{"ln(6)-ln(2)-ln(5)", false, false},
		{"sqrt(2)+sqrt(3)-3146264369941973/10^15", false, false},
		{"x-1", false, false},
	} {
		parsed, err := parseStandaloneExpr(c.expr)
		if err != nil {
			t.Fatal(err)
		}
		if got := constantSeemsZero(parsed); got != c.seems {
			t.Errorf("constantSeemsZero(%s) = %v", c.expr, got)
		}
		if got := constantProvedZeroByIdentity(parsed); got != c.proved {
			t.Errorf("constantProvedZeroByIdentity(%s) = %v", c.expr, got)
		}
	}
}
