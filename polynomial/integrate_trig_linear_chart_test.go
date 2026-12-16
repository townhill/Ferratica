package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

// Bernstein rewriting: sum_i c_i (1+U)^i (1-U)^(d-i) must equal P(U) (numerically, random rational polys).
func TestTrigChartBernsteinIdentity(t *testing.T) {
	polys := [][]int64{{3}, {1, 2}, {-2, 0, 5}, {1, -1, 2, 3}, {0, 0, 0, 0, 7}, {2, 3, -1, 4, -5}}
	for _, coeffs := range polys {
		p := make([]sicfCoef, len(coeffs))
		for i, c := range coeffs {
			p[i] = sicfInt(c)
		}
		cs := trigChartBernstein(p)
		d := len(p) - 1
		for _, u := range []float64{-0.7, 0.2, 1.3} {
			var want, got float64
			for k, c := range coeffs {
				w := float64(c)
				for j := 0; j < k; j++ {
					w *= u
				}
				want += w
			}
			for i, c := range cs {
				r, _ := c.r.Float64()
				term := r
				for j := 0; j < i; j++ {
					term *= 1 + u
				}
				for j := 0; j < d-i; j++ {
					term *= 1 - u
				}
				got += term
			}
			if diff := want - got; diff > 1e-9 || diff < -1e-9 {
				t.Errorf("P=%v at %v: bernstein %v want %v", coeffs, u, got, want)
			}
		}
	}
	_ = big.NewRat
}

func chartCertified(t *testing.T, integrand string, params []string) string {
	t.Helper()
	got, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if strings.Contains(strings.ToLower(got), "non-elementary") || strings.Contains(strings.ToLower(got), "undecided") {
		t.Fatalf("%s: not answered: %s", integrand, got)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, got, "x"); !ver.Certifies() {
		t.Fatalf("%s: answer not certified: %s (%s)", integrand, got, ver.Details)
	}
	return got
}

func TestTrigLinearChartEndToEnd(t *testing.T) {
	rows := []struct {
		in     string
		params []string
	}{
		{"sin(a+b*x)^n", []string{"a", "b", "n"}},
		{"cos(a+b*x)^n", []string{"a", "b", "n"}},
		{"(c*sin(a+b*x))^n", []string{"a", "b", "c", "n"}},
		{"(a+a*sin(e+f*x))^m*(c-c*sin(e+f*x))^n", []string{"a", "c", "e", "f", "m", "n"}},
		{"(1-sin(c+d*x))^n", []string{"c", "d", "n"}},
		{"cos(e+f*x)^2*(a+a*sin(e+f*x))^m", []string{"a", "e", "f", "m"}},
		{"(a+a*sin(e+f*x))^m*(A+B*sin(e+f*x))", []string{"a", "e", "f", "m", "A", "B"}},
		{"(d*sin(e+f*x))^n*(a+a*sin(e+f*x))^(1/2)", []string{"a", "d", "e", "f", "n"}},
		{"(g*tan(e+f*x))^p*(a+a*sin(e+f*x))", []string{"a", "e", "f", "g", "p"}},
		{"sec(c+d*x)^3*(a+a*sin(c+d*x))^m", []string{"a", "c", "d", "m"}},
		// not in the RUBI corpus: other exponents, other arguments
		{"sin(3*x+1)^(2/5)*(2+2*sin(3*x+1))^m", []string{"m"}},
		{"cos(2*x)^n*sin(2*x)^m", []string{"m", "n"}},
		{"(b*cos(c+d*x))^(1/3)*sec(c+d*x)^2", []string{"b", "c", "d"}},
	}
	for _, r := range rows {
		got := chartCertified(t, r.in, r.params)
		tampered := "(11/10)*(" + got + ")"
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, tampered, "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer was certified", r.in)
		}
	}
}

// Four linear forms (sin^m cos^p (a+b sin)^q) are beyond F1: the route declines.
func TestTrigLinearChartDeclinesFourForms(t *testing.T) {
	in := "sin(e+f*x)^m*cos(e+f*x)^p*(a+b*sin(e+f*x))^q"
	parsed := mustParseExpr(t, in)
	if _, ok := trigLinearChartRun(parsed, "x", []string{"a", "b", "e", "f", "m", "p", "q"}); ok {
		t.Error("four linear forms must be declined")
	}
	if cmplx.Abs(0) != 0 {
		t.Fail()
	}
}

// The two antiderivative identities of the file header, against adaptive quadrature at numeric exponents:
// int_0^w v^(s-1) (1-v/A1)^e1 (1-v/A2)^e2 dv = w^s/s F1(s; -e1, -e2; s+1; w/A1, w/A2) and the Gauss case.
func TestTrigChartAntiderivativeIdentitiesAgainstQuadrature(t *testing.T) {
	rows := []struct {
		s, e1, e2, a1, a2, w float64
	}{
		{0.7, -0.4, 1.3, 2, -1.5, 0.9},
		{1.6, 0.35, -0.8, 3, 1.4, 1.1},
		{0.3, -2.5, 2.5, -2, 4, 1.7},
	}
	for _, r := range rows {
		f := func(v float64) complex128 {
			return complex(fpow(v, r.s-1)*fpow(1-v/r.a1, r.e1)*fpow(1-v/r.a2, r.e2), 0)
		}
		want, ok := appellQuadGK(f, 0, r.w, 1e-13, 4000)
		if !ok {
			t.Fatal("quadrature failed")
		}
		got, ok := cmplxAppellF1Gamma1(r.s, -r.e1, -r.e2, complex(r.w/r.a1, 0), complex(r.w/r.a2, 0))
		if !ok {
			t.Fatalf("F1 evaluator declined for %+v", r)
		}
		got *= complex(fpow(r.w, r.s)/r.s, 0)
		if d := cabsDiff(got, want); d > 1e-9*(1+cabsDiff(want, 0)) {
			t.Errorf("F1 identity %+v: %v vs quadrature %v", r, got, want)
		}
		// Gauss case: drop the second form.
		g := func(v float64) complex128 { return complex(fpow(v, r.s-1)*fpow(1-v/r.a1, r.e1), 0) }
		wantG, ok := appellQuadGK(g, 0, r.w, 1e-13, 4000)
		if !ok {
			t.Fatal("quadrature failed")
		}
		h, _, ok := cmplxHyp2F1(r.s, -r.e1, r.s+1, complex(r.w/r.a1, 0))
		if !ok {
			t.Fatalf("2F1 evaluator declined for %+v", r)
		}
		h *= complex(fpow(r.w, r.s)/r.s, 0)
		if d := cabsDiff(h, wantG); d > 1e-9*(1+cabsDiff(wantG, 0)) {
			t.Errorf("2F1 identity %+v: %v vs quadrature %v", r, h, wantG)
		}
	}
}

func fpow(a, b float64) float64 { return math.Pow(a, b) }

func cabsDiff(a, b complex128) float64 { return cmplx.Abs(a - b) }

// Integrands just outside the class are declined: a degree-2 form with a non-integer exponent, an
// x-dependent coefficient, and a second trig argument.
func TestTrigLinearChartDeclinesOutsideClass(t *testing.T) {
	for _, in := range []string{
		"(a+sin(e+f*x)^3)^p*sin(e+f*x)^m",
		"x*sin(e+f*x)^n",
		"sin(e+f*x)^n*cos(2*e+3*f*x)^m",
		"sin(e+f*x)^m*(a+b*sin(e+f*x))^p*(c+d*sin(e+f*x))^q",
	} {
		if _, ok := trigLinearChartRun(mustParseExpr(t, in), "x", []string{"a", "b", "c", "d", "e", "f", "m", "n", "p", "q"}); ok {
			t.Errorf("%s was not declined", in)
		}
	}
}

// Changes of variable feeding the chart and the logarithm-by-parts route.
func TestTrigChartChangesOfVariableEndToEnd(t *testing.T) {
	rows := []struct {
		in     string
		params []string
	}{
		{"(a+b*sin(c+d*x)^n)^3*tan(c+d*x)^m", []string{"a", "b", "c", "d", "m", "n"}},
		{"(a+b*sin(c+d*x)^n)*tan(c+d*x)^m", []string{"a", "b", "c", "d", "m", "n"}},
		{"(a+b*sin(c+d*x)^n)^2*tan(c+d*x)^3", []string{"a", "b", "c", "d", "n"}},
		{"(e*x)^(-1+n)*(b*sin(c+d*x^n))^p", []string{"b", "c", "d", "e", "n", "p"}},
		{"(2*x)^(n-1)*(sin(1+3*x^n))^(1/3)", []string{"n"}},
		{"(f*x)^m*log(c*(d+e*x^3)^p)", []string{"c", "d", "e", "f", "m", "p"}},
		{"(f+g*x)^m*(a+b*log(c*(d+e*x)^n))", []string{"a", "b", "c", "d", "e", "f", "g", "m", "n"}},
		{"x^m*log(c*(d+e*x^2)^p)", []string{"c", "d", "e", "m", "p"}},
		{"(1+2*x)^(1/3)*log(3*(2+x)^p)", []string{"p"}},
	}
	for _, r := range rows {
		got := chartCertified(t, r.in, r.params)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, "(11/10)*("+got+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer was certified", r.in)
		}
	}
}

func TestTrigChartChangesOfVariableDeclineOutside(t *testing.T) {
	// m = -1 (the by-parts antiderivative of lin^m is a logarithm), a log of a sum, two logs, and an
	// x^n argument that also depends on x elsewhere.
	for _, in := range []string{
		"x^(-1)*log(c*(d+e*x)^p)",
		"x^m*log(c*(d+e*x)^p)*log(x)",
		"x^m*log(d+e*x)^2",
		"x*(sin(c+d*x^n))^p",
	} {
		parsed := mustParseExpr(t, in)
		if _, ok := logPartsRun(parsed, "x"); ok {
			t.Errorf("log route did not decline %s", in)
		}
		if _, ok := trigChartPowerSubstitutionAnswer(parsed, "x", []string{"c", "d", "e", "m", "n", "p"}); ok {
			t.Errorf("power substitution did not decline %s", in)
		}
	}
}

// A declared parameter e is integrated under the alias ee and renamed back. The answer the caller receives
// must certify against the integrand as the caller wrote it (where e is Euler's number to every evaluator),
// or the outcome must be undecided: never a returned answer the certificate does not confirm.
func TestReturnedTextCertifiesWithDeclaredEulerParameter(t *testing.T) {
	rows := []struct {
		in     string
		params []string
	}{
		{"cot(e+f*x)^3*(a+a*sin(e+f*x))^m", []string{"a", "e", "f", "m"}},
		{"(d*sin(e+f*x))^m*(a+b*sin(e+f*x))^3", []string{"a", "b", "d", "e", "f", "m"}},
		{"(d*csc(e+f*x))^n*(a+b*sin(e+f*x))^3", []string{"a", "b", "d", "e", "f", "n"}},
		{"(a+a*sin(e+f*x))^m*(A+B*sin(e+f*x))/(c+d*sin(e+f*x))^3", []string{"A", "B", "a", "c", "d", "e", "f", "m"}},
		{"(a+a*sin(e+f*x))^m*(c-c*sin(e+f*x))^n", []string{"a", "c", "e", "f", "m", "n"}},
	}
	for _, r := range rows {
		got, err := IntegrateStringWithParams(r.in, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.in, err)
		}
		if strings.Contains(got, "Undecided") || strings.Contains(strings.ToLower(got), "non-elementary") {
			continue // declined: honest
		}
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, got, "x"); !ver.Certifies() {
			t.Errorf("%s: returned text is not certified against the original integrand: %s (%s)", r.in, got, ver.Details)
		}
	}
}
