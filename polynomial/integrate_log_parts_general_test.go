package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// lpgRows: integrands of the class (RUBI chapter 3 shapes, and shapes outside the corpus).
var lpgRows = []struct {
	in     string
	params []string
}{
	{"(f*x)^m*log(c*(d+e*sqrt(x))^p)", []string{"c", "d", "e", "f", "m", "p"}},
	{"(f*x)^m*log(c*(d+e*x^n)^p)", []string{"c", "d", "e", "f", "m", "n", "p"}},
	{"x^2*log(c*(d+e*x^n)^p)", []string{"c", "d", "e", "n", "p"}},
	{"log(c*(d+e*x^n)^p)/x^2", []string{"c", "d", "e", "n", "p"}},
	{"(d+e*x)^m*log(c*(a+b*x^2)^p)", []string{"a", "b", "c", "d", "e", "m", "p"}},
	{"(d+e*x)^m*log(c*(a+b*x^3)^p)", []string{"a", "b", "c", "d", "e", "m", "p"}},
	{"(d+e*x)^m*log(c*(a+b/x)^p)", []string{"a", "b", "c", "d", "e", "m", "p"}},
	{"(d+e*x)^m*log(c*(a+b/x^2)^p)", []string{"a", "b", "c", "d", "e", "m", "p"}},
	{"(f+g*x)^2*log(c*(d+e*x^n)^p)", []string{"c", "d", "e", "f", "g", "n", "p"}},
	{"log(c*(d+e*(f+g*x)^p)^q)", []string{"c", "d", "e", "f", "g", "p", "q"}},
	{"x^m*log(d*(a+b*x+c*x^2)^n)", []string{"a", "b", "c", "d", "m", "n"}},
	{"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))", []string{"a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q"}},
	// outside the corpus: four-term cuts, a second base, other weights
	{"(d+e*x)^m*log(c*(a+b*x^4)^p)", []string{"a", "b", "c", "d", "e", "m", "p"}},
	{"x^m*log(c*(a+b*x)^p*(d+e*x)^q)", []string{"a", "b", "c", "d", "e", "m", "p", "q"}},
	{"(g+h*x)^3*log(c*(a+b*x^n)^p)", []string{"a", "b", "c", "g", "h", "n", "p"}},
	{"log(c*(a+b*x^(5/2))^p)/x^(7/3)", []string{"a", "b", "c", "p"}},
}

// lpgDirect runs the route's own construction (without the rest of the pipeline) on r.in.
func lpgDirect(t *testing.T, in string) string {
	t.Helper()
	parsed, errs := parser.Parse(in)
	if len(errs) > 0 {
		t.Fatalf("%s: parse: %v", in, errs)
	}
	got, ok := lpgRun(parsed, "x")
	if !ok {
		t.Fatalf("%s: the route declined", in)
	}
	return got
}

// Every row's construction is certified against the original integrand.
func TestLogPartsGeneralConstructionCertified(t *testing.T) {
	for _, r := range lpgRows {
		got := lpgDirect(t, r.in)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, got, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", r.in, got, ver.Details)
		}
	}
}

// Through the whole pipeline: the route is reached as a post-failure fallback and its answer ships.
func TestLogPartsGeneralEndToEnd(t *testing.T) {
	for _, r := range lpgRows[1:3] {
		got, err := IntegrateStringWithParams(r.in, "x", r.params)
		if err != nil {
			t.Fatalf("%s: %v", r.in, err)
		}
		if !specialAnswerCertifies(r.in, got) {
			t.Errorf("%s: no certified special-function answer: %s", r.in, got)
		}
	}
}

// The answer's derivative equals the integrand on the real line, for parameter sets of both signs and
// samples on both sides of every singularity (the roots and the weight's zero).
func TestLogPartsGeneralRealAxis(t *testing.T) {
	sets := []map[string]complex128{
		{"a": 1.3, "b": 0.7, "c": 1.9, "d": 0.6, "e": 1.1, "f": 0.8, "g": 1.4, "h": 0.9, "m": 1.7, "n": 2.5, "p": 1.2, "q": 0.8},
		{"a": -1.3, "b": 0.7, "c": 1.9, "d": -0.6, "e": 1.1, "f": -0.8, "g": 1.4, "h": -0.9, "m": -1.7, "n": 1.5, "p": -1.2, "q": 0.8},
		{"a": 1.3, "b": -0.7, "c": 2.2, "d": 0.6, "e": -1.1, "f": 0.8, "g": -1.4, "h": 0.9, "m": 0.4, "n": 3.0, "p": 2.0, "q": -1.5},
	}
	// Only x > 0 for the shapes with a symbolic power of x itself (x^n is not real for x < 0).
	for _, r := range lpgRows {
		got := lpgDirect(t, r.in)
		xs := []float64{0.35, 0.8, 1.6, 3.1}
		if !strings.Contains(r.in, "x^n") && !strings.Contains(r.in, "sqrt(x)") && !strings.Contains(r.in, "x^m") &&
			!strings.Contains(r.in, "x^(5/2)") && !strings.Contains(r.in, "(f*x)^m") {
			xs = append(xs, -0.35, -0.8, -1.6, -3.1)
		}
		agreed := 0
		for _, set := range sets {
			for _, x := range xs {
				v, verr := verifyByComplexADAtRealAxis(got, r.in, "x", set, []complex128{complex(x, 0)})
				if verr != nil || v.checked == 0 {
					continue
				}
				if v.worst > 1e-6 {
					t.Errorf("%s at x=%v, set %v: derivative of the answer differs from the integrand (worst %.3g)\n  %s", r.in, x, set, v.worst, got)
				}
				agreed++
			}
		}
		if agreed < 4 {
			t.Errorf("%s: only %d real-axis samples were evaluable", r.in, agreed)
		}
	}
}

// A tampered answer (one term times 11/10) is refuted by the certificate.
func TestLogPartsGeneralTamperRefuted(t *testing.T) {
	for _, r := range lpgRows {
		got := lpgDirect(t, r.in)
		if ver := verifyHypergeometricAnswerByComplexAD(r.in, "(11/10)*("+got+")", "x"); ver.Certifies() {
			t.Errorf("%s: tampered answer certified", r.in)
		}
	}
}

// Integrands just outside the class are declined by the route (it never claims them).
func TestLogPartsGeneralDeclinesOutsideClass(t *testing.T) {
	for _, in := range []string{
		"log(c*(d+e*x^n)^p)/x",               // s = 0: a polylogarithm, not a 2F1
		"sin(x)*log(c*(d+e*x^n)^p)",          // not a power weight
		"log(c*(d+e*x^n)^p)^2",               // a power of the logarithm
		"x^m*log(c*(d+e*x^n)^p)*log(x)",      // two logarithms
		"(x^2+1)^m*log(c*(d+e*x^n)^p)",       // weight base is not linear
		"x^m*log(c*(a+b*x+d*x^2+e*x^3)^p)",   // cubic base
		"x^m*log(c*(a+b*x^n)^p*(d+e*x^k)^q)", // two symbolic binomials
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatalf("%s: parse: %v", in, errs)
		}
		if ans, ok := lpgRun(parsed, "x"); ok {
			t.Errorf("%s: route claimed it: %s", in, ans)
		}
	}
}

// Identity: int U^s/(U-w) dU = -U^(s+1)/(w (s+1)) 2F1(s+1, 1; s+2; U/w), checked by quadrature of the
// integrand along a ray (NIST 15.2.1 / 15.4.6).
func TestLogPartsGeneralRootIntegralIdentity(t *testing.T) {
	s, w := 0.7, complex(-1.3, 0.4)
	a, b := complex(0.5, 0.2), complex(1.4, 0.3)
	F := func(u complex128) complex128 {
		v, _, ok := cmplxHyp2F1(s+1, 1, s+2, u/w)
		if !ok {
			t.Fatal("2F1 declined")
		}
		return -cmplx.Pow(u, complex(s+1, 0)) / (w * complex(s+1, 0)) * v
	}
	const n = 4000
	var sum complex128
	for i := 0; i < n; i++ { // composite Simpson on the segment a -> b
		t0, t1 := float64(i)/n, float64(i+1)/n
		f := func(tt float64) complex128 {
			u := a + (b-a)*complex(tt, 0)
			return cmplx.Pow(u, complex(s, 0)) / (u - w) * (b - a)
		}
		tm := (t0 + t1) / 2
		sum += complex((t1-t0)/6, 0) * (f(t0) + 4*f(tm) + f(t1))
	}
	if d := cmplx.Abs(F(b) - F(a) - sum); d > 1e-9 {
		t.Errorf("root integral identity off by %g", d)
	}
}

// Identity: int W^(t+k-1)/(d + e W^k) dW = W^(t+k)/(d (t+k)) 2F1(sigma,1;sigma+1;-(e/d) W^k).
func TestLogPartsGeneralBinomialIntegralIdentity(t *testing.T) {
	d, e, k, tt := 1.6, 0.9, 1.7, 2.0
	F := func(W float64) float64 {
		sigma := (tt + k) / k
		v, _, ok := cmplxHyp2F1(sigma, 1, sigma+1, complex(-(e/d)*math.Pow(W, k), 0))
		if !ok {
			t.Fatal("2F1 declined")
		}
		return math.Pow(W, tt+k) / (d * (tt + k)) * real(v)
	}
	a, b := 0.3, 1.1
	const n = 4000
	sum := 0.0
	f := func(W float64) float64 { return math.Pow(W, tt+k-1) / (d + e*math.Pow(W, k)) }
	for i := 0; i < n; i++ {
		x0, x1 := a+(b-a)*float64(i)/n, a+(b-a)*float64(i+1)/n
		sum += (x1 - x0) / 6 * (f(x0) + 4*f((x0+x1)/2) + f(x1))
	}
	if diff := math.Abs(F(b) - F(a) - sum); diff > 1e-10 {
		t.Errorf("binomial integral identity off by %g", diff)
	}
	_ = big.NewRat
}
