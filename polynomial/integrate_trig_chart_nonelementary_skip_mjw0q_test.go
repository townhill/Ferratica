package polynomial

import (
	"os"
	"strings"
	"testing"
	"time"
)

// Ferratica-mjw0q: the tangent-chart certificate of non-elementarity and its uses
// (integrate_trig_chart_nonelementary_skip.go): the pre-exact Euler chart skips a certified integrand, and the
// parallel-Risch pipeline treats the certificate as a proved obstruction. The three RUBI 4.3.2.1 rows the
// user reported ran past the 10-minute limit inside those charts' nested requests on main; the parameter e is
// spelled g (the verifier reads e as Euler's number).

var mjw0qFamilyParams = []string{"a", "c", "d", "f", "g", "m", "n"}

// The certificate fires on the symbolic-power family and on nothing with an elementary antiderivative.
func TestMjw0qChartCertificate(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^n", true},
		{"(a+i*a*tan(g+f*x))^m/(c+d*tan(g+f*x))^(3/2)", true},
		{"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^(3/2)", true},
		{"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^(1/2)", true},
		{"(a+i*a*tan(g+f*x))^m/(c+d*tan(g+f*x))^(5/2)", true},
		// (1+i*u)^(m-1)*(1-i*u): a polynomial times a power, elementary.
		{"(a+i*a*tan(g+f*x))^m*(c-i*c*tan(g+f*x))^2", false},
		// no symbolic power
		{"(a+i*a*tan(g+f*x))^2*(c+d*tan(g+f*x))^(3/2)", false},
		// outside the gate's shape (tan/cot calls only): a sqrt call, a sec factor
		{"(a+i*a*tan(g+f*x))^m*sqrt(c+d*tan(g+f*x))", false},
		{"(a+i*a*tan(g+f*x))^m*sec(g+f*x)^2", false},
	} {
		got := ttpCertifiedNonElementary(mustParseExpr(t, tc.integrand), "x", mjw0qFamilyParams)
		if got != tc.want {
			t.Fatalf("certificate for %q = %v, want %v", tc.integrand, got, tc.want)
		}
	}
}

// The Euler chart declines a certified integrand at once instead of integrating its w-image (minutes on main).
func TestMjw0qEulerChartSkipsCertifiedRows(t *testing.T) {
	for _, integrand := range []string{
		"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
		"(a+i*a*tan(g+f*x))^m/(c+d*tan(g+f*x))^(3/2)",
		"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^(3/2)",
	} {
		parent := &IntegrateOptions{Params: mjw0qFamilyParams}
		start := time.Now()
		var proof bool
		if answer, ok := tryIntegrateTrigEulerChart(mustParseExpr(t, integrand), "x", &proof, parent); ok {
			t.Fatalf("Euler chart answered certified %q: %s", integrand, answer)
		}
		// A hang guard, not a benchmark: the decline takes milliseconds.
		if elapsed := time.Since(start); elapsed > 30*time.Second {
			t.Fatalf("%q: the Euler chart took %v to decline", integrand, elapsed)
		}
	}
}

// The user's rows: answered by the post-failure tangent special-image route in Appell F1, certified by
// branch-aware complex AD against the integrand, and the 11/10 tamper refuted. One row by default (about 15 s);
// all three with BL_SLOW_TESTS=1 (about 2 minutes under load).
func TestMjw0qFamilyRowsAnswered(t *testing.T) {
	rows := []string{"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^(3/2)"}
	if os.Getenv("BL_SLOW_TESTS") == "1" {
		rows = append(rows,
			"(a+i*a*tan(g+f*x))^m*(c+d*tan(g+f*x))^n",
			"(a+i*a*tan(g+f*x))^m/(c+d*tan(g+f*x))^(3/2)")
	}
	for _, integrand := range rows {
		params := mjw0qFamilyParams
		if !strings.Contains(integrand, "^n") {
			params = []string{"a", "c", "d", "f", "g", "m"}
		}
		answer := ttsiRouteAnswer(t, integrand, params)
		ttsiCertifyAndTamper(t, integrand, answer)
	}
}

// The parallel-Risch obstruction (tangentCertificateProvesNonElementary): the images derivative-divides sends to
// nested requests are certified directly in u; elementary images and non-images are not.
func TestMjw0qImageCertificateForParallelRisch(t *testing.T) {
	params := []string{"a", "c", "d", "f", "m", "n"}
	for _, tc := range []struct {
		integrand string
		want      bool
	}{
		{"1*(a+i*a*u)^m*(c+d*u)^(-5/2)*f^(-1)*(1+u^2)^(-1)", true}, // RUBI 4.3.2.1 row 1189's image
		{"(a+i*a*u)^m*(c+d*u)^n/(f*(1+u^2))", true},
		{"(a+i*a*u)^m*(c+d*u)^(3/2)/(1+u^2)", true},
		{"(a+i*a*u)^m*(1-i*u)^2/(1+u^2)", false}, // (1+i*u)^(m-1)*(1-i*u) up to a constant: elementary
		{"(a+i*a*u)^2*(c+d*u)^(3/2)/(1+u^2)", false},
		{"(a+i*a*u)^m*exp(u)/(1+u^2)", false},             // a call: not an image
		{"(a+i*a*tan(g+f*u))^m*(c+d*tan(g+f*u))^n", true}, // a trig integrand: the chart certificate
	} {
		got := tangentCertificateProvesNonElementary(mustParseExpr(t, tc.integrand), "u", NewFieldBuilderWithParams("u", append(params, "g")))
		if got != tc.want {
			t.Fatalf("certificate for %q = %v, want %v", tc.integrand, got, tc.want)
		}
	}
}
