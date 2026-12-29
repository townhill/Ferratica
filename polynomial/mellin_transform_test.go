package polynomial

import (
	"strings"
	"testing"
)

// checkMellin is checkTransform, with x = u^6 for a function that does not decay, where a power of x is all that does.
func checkMellin(t *testing.T, f, value, hi string, points []string, others map[string]string) {
	t.Helper()
	if f != "arctan(x)" && f != "exp(-x)-1" {
		checkTransform(t, "x^(s-1)*("+f+")", value, "x", "0", hi, "s", points, others)
		return
	}
	checkTransform(t, "6*x^(6*s-1)*("+txSub(f, "x", "x^6")+")", value, "x", "0", "oo", "s", points, others)
}

// mellinQuadrature is f and the end of its support in a form that the quadrature can do; f = "" when it oscillates
// without decay, where only the closed form is compared.
func mellinQuadrature(f string) (text, hi string) {
	switch {
	case strings.HasPrefix(f, "sin("), strings.HasPrefix(f, "cos("), strings.HasPrefix(f, "besselj("):
		return "", ""
	case strings.Contains(f, "heaviside(1-x)"):
		return strings.ReplaceAll(f, "heaviside(1-x)", "1"), "1"
	case strings.Contains(f, "heaviside(2-x)"):
		return strings.ReplaceAll(f, "heaviside(2-x)", "1"), "2"
	}
	return f, "oo"
}

func TestMellin(t *testing.T) {
	for _, row := range []struct {
		f, want, strip string
		points         []string
		others         map[string]string
	}{
		{"exp(-x)", "gamma(s)", "s > 0", []string{"1/2", "5/2"}, nil},
		{"1/(1+x)", "pi/sin(pi*s)", "s > 0; s < 1", []string{"1/3", "4/5"}, nil},
		{"exp(-x^2)", "gamma(s/2)/2", "s > 0", []string{"1/2", "5/2"}, nil},
		{"sin(x)", "gamma(s)*sin(pi*s/2)", "s > -1; s < 1", []string{"-1/2", "1/3"}, nil},
		{"cos(2*x)", "gamma(s)*cos(pi*s/2)/2^s", "s > 0; s < 1", []string{"1/4", "3/5"}, nil},
		{"1/(1+x^2)^2", "gamma(s/2)*gamma(2-s/2)/2", "s > 0; s < 4", []string{"1", "5/2"}, nil},
		{"x^3*exp(-2*x)", "gamma(s+3)/2^(s+3)", "s > -3", []string{"-1", "3/2"}, nil},
		{"exp(-x)-1", "gamma(s)", "s > -1; s < 0", []string{"-1/2", "-1/4"}, nil},
		{"log(1+x)", "pi/(s*sin(pi*s))", "s > -1; s < 0", []string{"-1/2", "-1/4"}, nil},
		{"exp(-1/x)", "gamma(-s)", "s < 0", []string{"-1/2", "-2"}, nil},
		{"besselk(1,x)", "2^(s-2)*gamma((s-1)/2)*gamma((s+1)/2)", "s > 1", []string{"3/2", "3"}, nil},
		{"besselj(0,x)", "2^(s-1)*gamma(s/2)/gamma(1-s/2)", "s > 0; s < 3/2", []string{"1/2", "3/4"}, nil},
		{"1/(exp(x)-1)", "gamma(s)*zeta(s)", "s > 1", []string{"3/2", "4"}, nil},
		{"1/(exp(2*x)+1)", "(1-2^(1-s))*gamma(s)*zeta(s)/2^s", "s > 0", []string{"3/2", "4"}, nil},
		{"heaviside(2-x)", "2^s/s", "s > 0", []string{"1/2", "2"}, nil},
		{"erfc(x)", "gamma((s+1)/2)/(sqrt(pi)*s)", "s > 0", []string{"1/2", "2"}, nil},
		{"arctan(x)", "-pi/(2*s*cos(pi*s/2))", "s > -1; s < 0", []string{"-1/2", "-1/4"}, nil},
		{"log(x)*exp(-x)", "gamma(s)*Digamma(s)", "s > 0", []string{"1/2", "2"}, nil},
		{"(1+a*x)^(-r)", "gamma(s)*gamma(r-s)/(gamma(r)*a^s)", "a > 0; r > 0; s < r; s > 0", []string{"1/2", "1"}, map[string]string{"a": "7/10", "r": "5/2"}},
	} {
		t.Run(strings.ReplaceAll(row.f, "/", ":"), func(t *testing.T) {
			res, err := MellinWithConditions(row.f, "x", "s")
			if err != nil {
				t.Fatal(err)
			}
			if got := strings.Join(res.Conditions, "; "); got != row.strip {
				t.Errorf("strip %q, want %q", got, row.strip)
			}
			if f, hi := mellinQuadrature(row.f); f != "" {
				checkMellin(t, f, res.Result, hi, row.points, row.others)
			}
			for _, at := range row.points {
				point := map[string]string{"s": at}
				for k, v := range row.others {
					point[k] = v
				}
				g, ok := txValue(res.Result, point)
				w, wantOK := txValue(row.want, point)
				if d := g - w; !ok || !wantOK || real(d)*real(d)+imag(d)*imag(d) > 1e-16*(1+real(w)*real(w)) {
					t.Errorf("%s is %v at s = %s; %s is %v", res.Result, g, at, row.want, w)
				}
			}
		})
	}
	for _, f := range []string{"1", "exp(x)", "x^2", "tan(x)"} {
		if res, err := MellinWithConditions(f, "x", "s"); !IsDeclined(err) {
			t.Errorf("mellin %s = %s, %v", f, res.Result, err)
		}
	}
}

func TestInverseMellin(t *testing.T) {
	for _, row := range []struct {
		F, f, strip string
		points      []string
	}{
		{"gamma(s)", "exp(-x)", "s > 0", []string{"1/2", "2"}},
		{"pi/sin(pi*s)", "1/(1+x)", "s > 0; s < 1", []string{"1/3", "4/5"}},
		{"gamma(s/2)/2", "exp(-x^2)", "s > 0", []string{"1/2", "2"}},
		{"gamma(s)*sin(pi*s/2)", "sin(x)", "s > -1; s < 1", []string{"-1/2", "1/3"}},
		{"gamma(s)*gamma(3-s)", "2/(1+x)^3", "s > 0; s < 3", []string{"1/2", "2"}},
		{"2^(-s)*gamma(s+1)", "2*x*exp(-2*x)", "s > -1", []string{"1/2", "2"}},
		{"gamma(s)/gamma(s+3)", "(1-x)^2*heaviside(1-x)/2", "s > 0", []string{"1/2", "2"}},
		{"1/(s+2)", "x^2*heaviside(1-x)", "s > -2", []string{"-1/2", "2"}},
		{"gamma(-s)", "exp(-1/x)", "s < 0", []string{"-1/2", "-2"}},
		{"1/s-1/(s+1)", "(1-x)*heaviside(1-x)", "s > 0", []string{"1/2", "2"}},
	} {
		res, err := InverseMellinWithConditions(row.F, "s", "x")
		if err != nil {
			t.Errorf("inverse_mellin %s: %v", row.F, err)
			continue
		}
		if got := strings.Join(res.Conditions, "; "); got != row.strip {
			t.Errorf("inverse_mellin %s: strip %q, want %q", row.F, got, row.strip)
		}
		if f, hi := mellinQuadrature(row.f); f != "" {
			checkMellin(t, f, row.F, hi, row.points, nil)
		}
		for _, at := range []string{"3/10", "17/10"} {
			g, ok := txValue(res.Result, map[string]string{"x": at})
			w, wantOK := txValue(row.f, map[string]string{"x": at})
			if d := g - w; !ok || !wantOK || real(d)*real(d) > 1e-16 {
				t.Errorf("inverse_mellin %s = %s is %v at %s; %s is %v", row.F, res.Result, g, at, row.f, w)
			}
		}
	}
	if res, err := InverseMellinWithConditions("gamma(s)^2", "s", "x"); !IsDeclined(err) {
		t.Errorf("gamma(s)^2: %s, %v", res.Result, err)
	}
}
