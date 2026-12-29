package polynomial

import (
	"math"
	"math/cmplx"
	"slices"
	"strings"
	"testing"
)

// checkTransform compares value with the integral of kernel*f over the interval at each of points, the values of the
// transform variable; others gives the parameters. Texts of numbers.
func checkTransform(t *testing.T, integrand, value, variable, lo, hi, name string, points []string, others map[string]string) {
	t.Helper()
	for _, at := range points {
		point := map[string]string{name: at}
		for k, v := range others {
			point[k] = v
		}
		want, ok := txQuadrature(integrand, variable, lo, hi, point)
		if !ok {
			t.Errorf("%s: no quadrature at %s = %s", integrand, name, at)
			continue
		}
		got, ok := txValue(value, point)
		if !ok {
			t.Errorf("%s has no value at %s = %s", value, name, at)
			continue
		}
		if cmplx.Abs(got-complex(want, 0)) > 1e-5*(1+math.Abs(want)) {
			t.Errorf("%s: %s is %v at %s = %s, and the integral is %v", integrand, value, got, name, at, want)
		}
	}
}

func TestLaplaceRules(t *testing.T) {
	for _, row := range []struct {
		f          string
		conditions string
		others     map[string]string
	}{
		{"t^n*exp(-a*t)", "n > -1; s > -a", map[string]string{"n": "3/10", "a": "7/10"}},
		{"t^n", "n > -1; s > 0", map[string]string{"n": "17/10"}},
		{"sqrt(t)", "s > 0", nil},
		{"t^(1/3)*exp(-2*t)", "s > -2", nil},
		{"besselj(0,t)", "s > 0", nil},
		{"besselj(1,a*t)", "s > 0", map[string]string{"a": "13/10"}},
		{"besseli(2,t/3)", "s > 1/3", nil},
		{"erf(sqrt(t))", "s > 0", nil},
		{"log(t)", "s > 0", nil},
		{"t*log(t)*exp(-3*t)", "s > -3", nil},
		{"sin(t)/t", "s > 0", nil},
		{"(1-cos(t))/t", "s > 0", nil},
		{"(exp(-a*t)-exp(-b*t))/t", "s > -a; s > -b", map[string]string{"a": "1/2", "b": "9/10"}},
		{"sinh(t/2)/t", "s > 1/2", nil},
		{"exp(-t)*sin(2*t)/t", "s > -1", nil},
		{"1/(1+t)", "s > 0", nil},
		{"1/sqrt(1+t)", "s > 0", nil},
		{"sin(2*sqrt(t))", "s > 0", nil},
		{"arctan(t)", "s > 0", nil},
		{"3*sqrt(t)+t*besselj(0,t)-t^2", "s > 0", nil},
		{"t^(-1/2)*(1+2*t)*exp(-t)", "s > -1", nil},
	} {
		t.Run(strings.ReplaceAll(row.f, "/", ":"), func(t *testing.T) {
			res, err := LaplaceWithConditions(row.f, "t", "s")
			if err != nil {
				t.Fatal(err)
			}
			if got := strings.Join(res.Conditions, "; "); got != row.conditions {
				t.Errorf("conditions %q, want %q", got, row.conditions)
			}
			checkTransform(t, "exp(-s*t)*("+row.f+")", res.Result, "t", "0", "oo", "s", []string{"9/10", "8/5", "3"}, row.others)
		})
	}
}

// The integral over t > 0 diverges for every s, or no rule finds it.
func TestLaplaceRulesDecline(t *testing.T) {
	for _, f := range []string{"cos(t)/t", "1/t", "tan(t)", "exp(t^2)", "t^(-3/2)", "exp(-t)/t"} {
		if res, err := LaplaceWithConditions(f, "t", "s"); err == nil {
			t.Errorf("laplace %s = %s", f, res.Result)
		} else if !IsDeclined(err) && !strings.Contains(err.Error(), "supports") {
			t.Errorf("laplace %s: %v", f, err)
		}
	}
}

// LaplaceString has no place for a condition on a parameter.
func TestLaplaceStringKeepsConditions(t *testing.T) {
	if got, err := LaplaceString("t^n", "t", "s"); err == nil {
		t.Errorf("laplace t^n = %s without n > -1", got)
	}
	if got, err := LaplaceString("sqrt(t)", "t", "s"); err != nil || got != "sqrt(pi)/(2*s^(3/2))" {
		t.Errorf("laplace sqrt(t) = %s, %v", got, err)
	}
}

func TestInverseLaplaceRules(t *testing.T) {
	a := map[string]string{"a": "7/10"}
	for _, row := range []struct {
		F, want    string // want is another form of the answer
		conditions string
		others     map[string]string
	}{
		{"exp(-sqrt(s))/s", "erfc(1/(2*sqrt(t)))", "", nil},
		{"exp(-sqrt(s))", "exp(-1/(4*t))/(2*sqrt(pi)*t^(3/2))", "", nil},
		{"exp(-a*sqrt(s))/s", "erfc(a/(2*sqrt(t)))", "a > 0", a},
		{"exp(-a*sqrt(s))", "a*exp(-a^2/(4*t))/(2*sqrt(pi)*t^(3/2))", "a > 0", a},
		{"exp(-sqrt(s))/sqrt(s)", "exp(-1/(4*t))/sqrt(pi*t)", "", nil},
		{"exp(-a*sqrt(s))/(sqrt(s)*(sqrt(s)+h))", "exp(a*h+h^2*t)*erfc(h*sqrt(t)+a/(2*sqrt(t)))", "a > 0; h != 0", map[string]string{"a": "7/10", "h": "3/10"}},
		{"1/sqrt(s^2+1)", "besselj(0,t)", "", nil},
		{"1/sqrt(s^2+a^2)", "besselj(0,a*t)", "", a},
		{"1/(s^2+4)^(3/2)", "t*besselj(1,2*t)/2", "", nil},
		{"s/(s^2+4)^(3/2)", "t*besselj(0,2*t)", "", nil},
		{"1/sqrt(s^2-9)", "besseli(0,3*t)", "", nil},
		{"(sqrt(s^2+9)-s)^2/sqrt(s^2+9)", "9*besselj(2,3*t)", "", nil},
		{"1/sqrt((s+a)*(s+2))", "exp(-(a+2)*t/2)*besseli(0,(a-2)*t/2)", "", a},
		{"1/(sqrt(s)*(s+1))", "exp(-t)*erfi(sqrt(t))", "", nil},
		{"1/(sqrt(s)*(s-1))", "exp(t)*erf(sqrt(t))", "", nil},
		{"1/(sqrt(s)+1)", "1/sqrt(pi*t)-exp(t)*erfc(sqrt(t))", "", nil},
		{"1/(s*sqrt(s+1))", "erf(sqrt(t))", "", nil},
		{"exp(-sqrt(s+2))", "exp(-2*t-1/(4*t))/(2*sqrt(pi)*t^(3/2))", "", nil},
		{"log((s+1)/s)", "(1-exp(-t))/t", "", nil},
		{"log(1+1/s^2)", "2*(1-cos(t))/t", "", nil},
		{"arctan(1/s)", "sin(t)/t", "", nil},
		{"log((s+a)/(s+2))", "(exp(-2*t)-exp(-a*t))/t", "", a},
		{"log(s)/s", "-EulerGamma-log(t)", "", nil},
		{"s^(-p)", "t^(p-1)/gamma(p)", "p > 0", map[string]string{"p": "13/10"}},
		{"exp(-1/s)/s", "besselj(0,2*sqrt(t))", "", nil},
		{"3*exp(-2*s)/sqrt(s)+1/s", "1+3*heaviside(t-2)/sqrt(pi*(t-2))", "", nil},
		{"1/(s^2+1)^3", "3*sin(t)/8-3*t*cos(t)/8-t^2*sin(t)/8", "", nil},
	} {
		t.Run(strings.ReplaceAll(row.F, "/", ":"), func(t *testing.T) {
			res, err := InverseLaplaceWithConditions(row.F, "s", "t")
			if err != nil {
				t.Fatal(err)
			}
			got := slices.Clone(res.Conditions)
			slices.Sort(got)
			if g := strings.Join(got, "; "); g != row.conditions {
				t.Errorf("conditions %q, want %q", g, row.conditions)
			}
			for _, at := range []string{"3/10", "11/10", "27/10"} {
				point := map[string]string{"t": at}
				for k, v := range row.others {
					point[k] = v
				}
				g, ok := txValue(res.Result, point)
				w, wantOK := txValue(row.want, point)
				if !ok || !wantOK || cmplx.Abs(g-w) > 1e-8*(1+cmplx.Abs(w)) {
					t.Errorf("%s is %v at t = %s; %s is %v", res.Result, g, at, row.want, w)
				}
			}
			checkTransform(t, "exp(-s*t)*("+res.Result+")", row.F, "t", "0", "oo", "s", []string{"5", "7"}, row.others)
		})
	}
	for _, F := range []string{"exp(s^2)", "sqrt(s)", "log(s)", "exp(sqrt(s))"} {
		if res, err := InverseLaplaceWithConditions(F, "s", "t"); err == nil {
			t.Errorf("ilaplace %s = %s", F, res.Result)
		}
	}
}
