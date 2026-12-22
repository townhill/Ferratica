package polynomial

import (
	"math"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"
)

// Ferratica-xgoou: the derivative printed for a function with branch cuts, and its value at a
// point, are those of the principal branch.
func TestDerivativeValueOnThePrincipalBranch(t *testing.T) {
	pi := complex(math.Pi, 0)
	for _, c := range []struct {
		expr, point string
		want        complex128
	}{
		{"log(exp(z))^2", "5*i", 10i - 4i*pi},
		{"log(exp(z))^2", "2*i", 4i},
		{"z*log(exp(z))", "5*i", 10i - 2i*pi},
		{"exp(log(exp(z))/2)", "5*i", -cmplx.Exp(2.5i) / 2},
		{"sqrt(1-sin(z)^2)", "3", cmplx.Sin(3)},
		{"sqrt(1-sin(z)^2)", "1", -cmplx.Sin(1)},
		{"sqrt(sin(z)^2)", "-1", -cmplx.Cos(-1)},
		{"(z^3)^(1/3)", "-1+2*i", cmplx.Pow(cmplx.Pow(-1+2i, 3), -2.0/3) * (-1 + 2i) * (-1 + 2i)},
		{"log(z)*z", "-1+i", cmplx.Log(-1+1i) + 1},
	} {
		out, err := DifferentiableAtString(c.expr, "z", c.point)
		match := regexp.MustCompile(`^true \(analytic at .*, f'\(.*?\) = (.*)\)$`).FindStringSubmatch(out)
		if err != nil || match == nil {
			t.Errorf("%s at %s: got %q, %v", c.expr, c.point, out, err)
			continue
		}
		if got, ok := systemValue(match[1], map[string]complex128{"i": 1i}); !ok || cmplx.Abs(got-c.want) > 1e-9 {
			t.Errorf("%s at %s: f' = %s = %v, want %v", c.expr, c.point, match[1], got, c.want)
		}
	}
	for _, c := range [][3]string{
		{"log(exp(z))^2", "2*pi*i", "false"},
		{"log(exp(z))^2", "i", "true"},
		{"sqrt(1-sin(z)^2)+cos(z)", "3", "false"},
		{"sqrt(1-sin(z)^2)-cos(z)", "3", "true"},
		{"sqrt(1-sin(z)^2)-cos(z)", "1", "false"},
	} {
		if out, err := IsConformalString(c[0], "z", c[1]); err != nil || !strings.HasPrefix(out, c[2]+" ") {
			t.Errorf("is_conformal %s at %s: got %q, %v, want %s", c[0], c[1], out, err, c[2])
		}
	}
	if out, err := ComplexDifferentiateString("sqrt(1-sin(z)^2)", "z"); err != nil || !strings.Contains(out, "sqrt(1-sin(z)^2)") {
		t.Errorf("complex_diff replaced the root: %q, %v", out, err)
	}
}
