package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-klwpd: reciprocal powers of A + B*tan(theta) with B = +-i*A
// (integrate_imaginary_tangent_reciprocal.go).
//
// The RUBI 4.3.10 rows 1/((c+d*x)^m*(a+i*a*tan(e+f*x))^n) have an answer in terms of Si and Ci. The exact
// core reaches them through exp(2*i*theta) and cannot express the exponential-integral term it meets, an
// UNDECIDED outcome that printed "Non-elementary integral". The route linearizes the reciprocal,
//
//	(A + B tan theta)^(-n) = (2A)^(-n) * Sum_{k=0..n} C(n,k) (cos(2k theta) - sigma i sin(2k theta)),
//
// and closes the pieces through the Si/Ci route. The checks here are:
//   - the identity itself, at complex points, independent of any integrator (with a wrong-sigma control);
//   - the public API on every RUBI row: not "Non-elementary", equivalent to RUBI's answer
//     (RubiResultEquivalent), certified against the integrand by branch-aware complex AD, and a tampered
//     copy that is not;
//   - variations in A and B (any A, B with B = +-i*A, decided exactly over Q(i)(params), including ones
//     whose shape does not show it);
//   - the route's declines (it never answers a non-matching integrand and never returns a verdict).

type imaginaryTangentRow struct {
	expr string
	rubi string
}

// imaginaryTangentRubiRows are the seven RUBI 4.3.10 rows (params a, c, d, e, f) copied from
// test_suites/rubi_generated/rubi_4_trig_functions_4_3_tangent_4_3_10_c_d_x_m_a_b_tan_n_test.go.
var imaginaryTangentRubiRows = []imaginaryTangentRow{
	{"1/((c+d*x)*(a+i*a*tan(e+f*x)))", "1/2*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a*d)+1/2*log(c+d*x)/(a*d)-1/2*i*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a*d)-1/2*i*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d)-1/2*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d)"},
	{"1/((c+d*x)^2*(a+i*a*tan(e+f*x)))", "-i*f*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a*d^2)-f*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a*d^2)-f*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d^2)+i*f*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d^2)+(-1)/(d*(c+d*x)*(a+i*a*tan(e+f*x)))"},
	{"1/((c+d*x)^3*(a+i*a*tan(e+f*x)))", "-1/2*i*f/(a*d^2*(c+d*x))-f^2*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a*d^3)+i*f^2*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a*d^3)+i*f^2*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d^3)+f^2*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a*d^3)+(-1/2)/(d*(c+d*x)^2*(a+i*a*tan(e+f*x)))+i*f/(d^2*(c+d*x)*(a+i*a*tan(e+f*x)))"},
	{"1/((c+d*x)*(a+i*a*tan(e+f*x))^2)", "1/4*Ci(4*c*f/d+4*f*x)*cos(4*e-4*c*f/d)/(a^2*d)+1/2*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a^2*d)+1/4*log(c+d*x)/(a^2*d)-1/2*i*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a^2*d)-1/4*i*cos(4*e-4*c*f/d)*Si(4*c*f/d+4*f*x)/(a^2*d)-1/4*i*Ci(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^2*d)-1/4*Si(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^2*d)-1/2*i*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^2*d)-1/2*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^2*d)"},
	{"1/((c+d*x)^2*(a+i*a*tan(e+f*x))^2)", "(-1/4)/(a^2*d*(c+d*x))-i*f*Ci(4*c*f/d+4*f*x)*cos(4*e-4*c*f/d)/(a^2*d^2)-i*f*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a^2*d^2)-1/2*cos(2*e+2*f*x)/(a^2*d*(c+d*x))-1/4*cos(2*e+2*f*x)^2/(a^2*d*(c+d*x))-f*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a^2*d^2)-f*cos(4*e-4*c*f/d)*Si(4*c*f/d+4*f*x)/(a^2*d^2)-f*Ci(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^2*d^2)+i*f*Si(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^2*d^2)-f*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^2*d^2)+i*f*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^2*d^2)+1/2*i*sin(2*e+2*f*x)/(a^2*d*(c+d*x))+1/4*sin(2*e+2*f*x)^2/(a^2*d*(c+d*x))+1/4*i*sin(4*e+4*f*x)/(a^2*d*(c+d*x))"},
	{"1/((c+d*x)*(a+i*a*tan(e+f*x))^3)", "1/8*Ci(6*c*f/d+6*f*x)*cos(6*e-6*c*f/d)/(a^3*d)+3/8*Ci(4*c*f/d+4*f*x)*cos(4*e-4*c*f/d)/(a^3*d)+3/8*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a^3*d)+1/8*log(c+d*x)/(a^3*d)-3/8*i*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a^3*d)-3/8*i*cos(4*e-4*c*f/d)*Si(4*c*f/d+4*f*x)/(a^3*d)-1/8*i*cos(6*e-6*c*f/d)*Si(6*c*f/d+6*f*x)/(a^3*d)-1/8*i*Ci(6*c*f/d+6*f*x)*sin(6*e-6*c*f/d)/(a^3*d)-1/8*Si(6*c*f/d+6*f*x)*sin(6*e-6*c*f/d)/(a^3*d)-3/8*i*Ci(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^3*d)-3/8*Si(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^3*d)-3/8*i*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^3*d)-3/8*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^3*d)"},
	{"1/((c+d*x)^2*(a+i*a*tan(e+f*x))^3)", "(-1/8)/(a^3*d*(c+d*x))-3/4*i*f*Ci(6*c*f/d+6*f*x)*cos(6*e-6*c*f/d)/(a^3*d^2)-3/2*i*f*Ci(4*c*f/d+4*f*x)*cos(4*e-4*c*f/d)/(a^3*d^2)-3/4*i*f*Ci(2*c*f/d+2*f*x)*cos(2*e-2*c*f/d)/(a^3*d^2)-9/32*cos(2*e+2*f*x)/(a^3*d*(c+d*x))-3/8*cos(2*e+2*f*x)^2/(a^3*d*(c+d*x))-1/8*cos(2*e+2*f*x)^3/(a^3*d*(c+d*x))-3/32*cos(6*e+6*f*x)/(a^3*d*(c+d*x))-3/4*f*cos(2*e-2*c*f/d)*Si(2*c*f/d+2*f*x)/(a^3*d^2)-3/2*f*cos(4*e-4*c*f/d)*Si(4*c*f/d+4*f*x)/(a^3*d^2)-3/4*f*cos(6*e-6*c*f/d)*Si(6*c*f/d+6*f*x)/(a^3*d^2)-3/4*f*Ci(6*c*f/d+6*f*x)*sin(6*e-6*c*f/d)/(a^3*d^2)+3/4*i*f*Si(6*c*f/d+6*f*x)*sin(6*e-6*c*f/d)/(a^3*d^2)-3/2*f*Ci(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^3*d^2)+3/2*i*f*Si(4*c*f/d+4*f*x)*sin(4*e-4*c*f/d)/(a^3*d^2)-3/4*f*Ci(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^3*d^2)+3/4*i*f*Si(2*c*f/d+2*f*x)*sin(2*e-2*c*f/d)/(a^3*d^2)+15/32*i*sin(2*e+2*f*x)/(a^3*d*(c+d*x))+3/8*sin(2*e+2*f*x)^2/(a^3*d*(c+d*x))-1/8*i*sin(2*e+2*f*x)^3/(a^3*d*(c+d*x))+3/8*i*sin(4*e+4*f*x)/(a^3*d*(c+d*x))+3/32*i*sin(6*e+6*f*x)/(a^3*d*(c+d*x))"},
}

var imaginaryTangentRubiParams = []string{"a", "c", "d", "e", "f"}

type imaginaryTangentVariation struct {
	expr   string
	params []string
}

// imaginaryTangentVariations: other A, B with B = +-i*A and other cofactors (no RUBI answer recorded; the
// answer is certified by complex AD against the integrand).
var imaginaryTangentVariations = []imaginaryTangentVariation{
	{expr: "1/(x*(1+i*tan(x)))"},
	{expr: "1/(x*(2+2*i*tan(x)))"},
	{expr: "1/((x+2)^3*(1-i*tan(2*x/3+1)))"},
	// the largest exponent the guard allows
	{expr: "1/(x*(1+i*tan(x))^5)"},
	{expr: "1/((1+x)^2*(2-2*i*tan(3*x)))"},
	{expr: "x^(-1)/(a-i*a*tan(b*x))", params: []string{"a", "b"}},
	// A = i, B = 1 (sigma = -1): the slope is -i*A, not i*A
	{expr: "1/(x*(i+tan(x)))"},
	// B = i*A only modulo i^2 + 1: B = i-1 = i*(1+i)
	{expr: "1/(x*((1+i)+(i-1)*tan(x)))"},
	// B = -i*A modulo i^2 + 1 with parameters: A = a*a-1, B = -i*(a-1)*(a+1)
	{expr: "1/(x*(a*a-1-i*(a-1)*(a+1)*tan(x)))", params: []string{"a"}},
	// reversed summands, a square, a numerator constant and a negative sign
	{expr: "-3/(x*(i*a*tan(x)+a)^2)", params: []string{"a"}},
	{expr: "1/(c+d*x)/(a+i*a*tan(e+f*x))", params: imaginaryTangentRubiParams},
	// a radical cofactor: the Fresnel integrals
	{expr: "1/(sqrt(x)*(1+i*tan(x)))"},
}

// TestImaginaryTangentReciprocalIdentityKlwpd checks the identity the route rests on at complex points,
// with no integrator involved, for both signs and n = 1..5, and that the WRONG sign fails (so the check
// can fail).
func TestImaginaryTangentReciprocalIdentityKlwpd(t *testing.T) {
	as := []complex128{1.3, -0.8 + 0.4i, 2.1 - 0.7i, 0.55i}
	thetas := []complex128{0.37 + 0.21i, -0.8 + 0.33i, 1.9 - 0.27i, 0.15 + 0.6i, -1.3 - 0.45i, 2.4 + 0.1i}
	for _, sigma := range []float64{1, -1} {
		for _, A := range as {
			B := complex(0, sigma) * A
			for n := 1; n <= 5; n++ {
				for _, th := range thetas {
					lhs := cmplx.Pow(A+B*cmplx.Tan(th), complex(float64(-n), 0))
					rhs := ittIdentityRHS(A, sigma, n, th)
					if r := cmplx.Abs(lhs-rhs) / (1 + cmplx.Abs(lhs)); r > 1e-9 {
						t.Fatalf("identity fails: sigma=%v A=%v n=%d theta=%v: lhs=%v rhs=%v", sigma, A, n, th, lhs, rhs)
					}
					wrong := ittIdentityRHS(A, -sigma, n, th)
					if r := cmplx.Abs(lhs-wrong) / (1 + cmplx.Abs(lhs)); r < 1e-6 {
						t.Fatalf("the wrong sign passes the identity (check is vacuous): sigma=%v A=%v n=%d theta=%v", sigma, A, n, th)
					}
				}
			}
		}
	}
}

// ittIdentityRHS is (2A)^(-n) * Sum_k C(n,k) (cos(2k theta) - sigma i sin(2k theta)).
func ittIdentityRHS(A complex128, sigma float64, n int, theta complex128) complex128 {
	var sum complex128
	for k := 0; k <= n; k++ {
		c, _ := new(big.Float).SetInt(ittBinomial(n, k)).Float64()
		sum += complex(c, 0) * (cmplx.Cos(2*complex(float64(k), 0)*theta) - complex(0, sigma)*cmplx.Sin(2*complex(float64(k), 0)*theta))
	}
	return sum / cmplx.Pow(2*A, complex(float64(n), 0))
}

// imaginaryTangentCheckAnswer is the common acceptance of an answer for an integrand: a Si/Ci/Fresnel
// term, a complex-AD certificate against the integrand, and a tampered copy that is NOT certified.
func imaginaryTangentCheckAnswer(t *testing.T, expr, got string) {
	t.Helper()
	if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
		t.Fatalf("%q printed %q, want an antiderivative", expr, got)
	}
	if !ittSpecialFunctionCall.MatchString(got) {
		t.Fatalf("%q: the answer has no Si/Ci/Fresnel term: %s", expr, got)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(expr, got, "x"); !ver.Certifies() {
		t.Fatalf("%q: the answer is not certified by complex AD (%s): %s", expr, describeVerificationState(ver), got)
	}
	for _, tampered := range []string{"1.01*(" + got + ")", "(" + got + ")+x"} {
		if ver := verifyHypergeometricAnswerByComplexAD(expr, tampered, "x"); ver.Certifies() {
			t.Fatalf("%q: a tampered answer is certified (the check is vacuous): %s", expr, tampered)
		}
	}
}

// TestImaginaryTangentReciprocalRubiRowsKlwpd integrates every RUBI row through the public string API.
func TestImaginaryTangentReciprocalRubiRowsKlwpd(t *testing.T) {
	for _, row := range imaginaryTangentRubiRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", imaginaryTangentRubiParams)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.500s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an antiderivative", row.expr, got)
			}
			if !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.expr, got, row.rubi)
			}
			imaginaryTangentCheckAnswer(t, row.expr, got)
		})
	}
}

// TestImaginaryTangentReciprocalVariationsKlwpd integrates the variations through the public API.
func TestImaginaryTangentReciprocalVariationsKlwpd(t *testing.T) {
	for _, v := range imaginaryTangentVariations {
		v := v
		t.Run(v.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(v.expr, "x", v.params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.500s", elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", v.expr, err)
			}
			imaginaryTangentCheckAnswer(t, v.expr, got)
		})
	}
}

// TestImaginaryTangentReciprocalRouteDirectKlwpd calls the route itself on every row and variation: it
// must accept (the pipeline result above could come from another route) and certify.
func TestImaginaryTangentReciprocalRouteDirectKlwpd(t *testing.T) {
	var exprs []string
	for _, row := range imaginaryTangentRubiRows {
		exprs = append(exprs, row.expr)
	}
	for _, v := range imaginaryTangentVariations {
		exprs = append(exprs, v.expr)
	}
	for _, expr := range exprs {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", expr, errs)
			}
			proof := false
			start := time.Now()
			answer, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", &proof)
			elapsed := time.Since(start)
			if !ok {
				t.Fatalf("route declined %q after %v", expr, elapsed)
			}
			t.Logf("%v exactProof=%v", elapsed.Round(time.Millisecond), proof)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			imaginaryTangentCheckAnswer(t, expr, answer)
		})
	}
}

// TestImaginaryTangentReciprocalDeclinesKlwpd: integrands the route must NOT answer, with the reason. A
// decline is "not handled", never a verdict.
func TestImaginaryTangentReciprocalDeclinesKlwpd(t *testing.T) {
	cases := []struct{ expr, why string }{
		{"1/(x*(1+2*i*tan(x)))", "B/A = 2i is not +-i"},
		{"i/(x*(1+2*tan(x)))", "B/A = 2 is not +-i (i only in the numerator)"},
		{"1/(x*(1+tan(x)))", "no imaginary unit"},
		{"1/(x*(a+b*tan(x)))", "no imaginary unit; symbolic b"},
		{"i/(x*(a+b*tan(x)))", "B/A = b/a is not provably +-i"},
		{"1/(x*(a+i*b*tan(x)))", "B/A = i*b/a is not provably +-i"},
		{"1/(x*(a+1+i*a*tan(x)))", "B/A = i*a/(a+1) is not +-i"},
		{"1/(x*(1+i*tan(x)+i*tan(2*x)))", "two different tangent arguments"},
		{"1/(x*(1+i*tan(x^2)))", "the argument is not affine in x"},
		{"1/(x*(1+i*tan(x))^9)", "exponent above the guard"},
		{"(1+i*tan(x))/x", "positive power of the tangent factor"},
		{"1/(x*(1+i*tan(x))*sin(x))", "a second trig factor in the cofactor"},
		{"1/(1+i*tan(x))", "constant cofactor: a polynomial cofactor is the exact core's elementary family"},
		{"x^2/(1+i*tan(x))", "polynomial cofactor"},
		{"(c+d*x)^2/(a+i*a*tan(e+f*x))", "polynomial cofactor (RUBI 4.3.10 row, elementary)"},
		{"(c+d*x)/(a+i*a*tan(e+f*x))^3", "polynomial cofactor (RUBI 4.3.10 row, elementary)"},
		{"1/(x*(i*tan(x)))", "no constant term A"},
		{"1/(x*(0+0*i*tan(x)+tan(x)*0))", "A = 0 and B = 0"},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			parsed, errs := parser.Parse(c.expr)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", c.expr, errs)
			}
			proof := true
			if answer, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", &proof); ok {
				t.Fatalf("route answered %q (%s): %s", c.expr, c.why, answer)
			}
			if proof {
				t.Fatalf("a declined route left exactProof = true for %q", c.expr)
			}
		})
	}
}

// TestImaginaryTangentReciprocalPolynomialRowsStayElementaryKlwpd: the polynomial-cofactor RUBI rows keep
// their elementary answers from the exact core.
func TestImaginaryTangentReciprocalPolynomialRowsStayElementaryKlwpd(t *testing.T) {
	for _, expr := range []string{
		"(c+d*x)^2/(a+i*a*tan(e+f*x))",
		"(c+d*x)/(a+i*a*tan(e+f*x))",
	} {
		got, err := IntegrateStringWithParams(expr, "x", imaginaryTangentRubiParams)
		if err != nil {
			t.Fatalf("%q: %v", expr, err)
		}
		if isNonElementaryOutputString(got) || ittSpecialFunctionCall.MatchString(got) {
			t.Fatalf("%q changed to %q", expr, got)
		}
	}
}

// TestImaginaryTangentReciprocalSlopeDecisionKlwpd: B = sigma*i*A is decided exactly modulo i^2+1 over
// Q(params), whatever the shape of A and B.
func TestImaginaryTangentReciprocalSlopeDecisionKlwpd(t *testing.T) {
	cases := []struct {
		A, B   string
		params []string
		sigma  int
		ok     bool
	}{
		{"a", "i*a", []string{"a"}, 1, true},
		{"a", "-i*a", []string{"a"}, -1, true},
		{"2", "2*i", nil, 1, true},
		{"i", "1", nil, -1, true},
		{"1+i", "i-1", nil, 1, true},
		{"1+i", "1-i", nil, -1, true},
		{"a*a-1", "i*(a-1)*(a+1)", []string{"a"}, 1, true},
		{"1/(1+i)", "i/(1+i)", nil, 1, true},
		{"a+b", "i*a+i*b", []string{"a", "b"}, 1, true},
		{"a", "b", []string{"a", "b"}, 0, false},
		{"1", "2*i", nil, 0, false},
		{"a", "i*b", []string{"a", "b"}, 0, false},
		{"a", "i*a+1", []string{"a"}, 0, false},
		{"1", "1", nil, 0, false},
		{"0", "0", nil, 0, false},
	}
	for _, c := range cases {
		A, errA := parseStandaloneExpr(c.A)
		B, errB := parseStandaloneExpr(c.B)
		if errA != nil || errB != nil {
			t.Fatalf("parse %q / %q: %v %v", c.A, c.B, errA, errB)
		}
		sigma, ok := ittImaginarySlope(A, B, c.params, "x")
		if ok != c.ok || (ok && sigma != c.sigma) {
			t.Fatalf("A=%q B=%q: got (sigma=%d, ok=%v), want (sigma=%d, ok=%v)", c.A, c.B, sigma, ok, c.sigma, c.ok)
		}
	}
}

// TestImaginaryTangentReciprocalDeclinesOnInnerFailureKlwpd: when the inner integration does not produce
// an answer the route declines (it does not invent one), and an inner answer that the final check refutes
// is not shipped.
func TestImaginaryTangentReciprocalDeclinesOnInnerFailureKlwpd(t *testing.T) {
	saved := innerIntegrateExprFn
	defer func() { innerIntegrateExprFn = saved }()

	expr := "1/((c+d*x)*(a+i*a*tan(e+f*x)))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand did not parse: %v", errs)
	}

	innerIntegrateExprFn = func(e, v string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		return &IntegrationOutcome{Expr: e, Variable: v, Status: IntegrationStatusUnsupported, Formatted: "Non-elementary integral"}, nil
	}
	if answer, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", nil); ok {
		t.Fatalf("route answered although the inner integration failed: %s", answer)
	}

	// An inner answer that is a successful-looking formula but WRONG: the final check must refuse it.
	innerIntegrateExprFn = func(e, v string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, error) {
		return &IntegrationOutcome{Expr: e, Variable: v, Status: IntegrationStatusSuccess, Formatted: "Ci(2*x)"}, nil
	}
	if answer, ok := tryIntegrateImaginaryTangentReciprocal(parsed, "x", nil); ok {
		t.Fatalf("route shipped a wrong inner answer: %s", answer)
	}
}

// TestImaginaryTangentReciprocalRewriteSkeletonKlwpd checks the structural reading of the integrand: the
// tangent factor is found through products, quotients and powers, with its sign and exponent.
func TestImaginaryTangentReciprocalRewriteSkeletonKlwpd(t *testing.T) {
	cases := []struct {
		expr   string
		n      int
		negate bool
	}{
		{"1/((c+d*x)*(a+i*a*tan(e+f*x)))", 1, false},
		{"1/((c+d*x)^2*(a+i*a*tan(e+f*x))^3)", 3, false},
		{"-1/((c+d*x)*(a+i*a*tan(e+f*x))^2)", 2, true},
		{"(c+d*x)^(-1)*(a+i*a*tan(e+f*x))^(-2)", 2, false},
	}
	for _, c := range cases {
		parsed, errs := parser.Parse(c.expr)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", c.expr, errs)
		}
		var factors []ittFactor
		negate := false
		ittFlatten(parsed, 1, &negate, &factors)
		found := false
		for _, f := range factors {
			if containsTrigCall(f.base) {
				found = true
				if -f.mult != c.n {
					t.Fatalf("%q: tangent exponent %d, want %d", c.expr, f.mult, -c.n)
				}
				if _, ok := f.base.(*ast.BinaryExpr); !ok {
					t.Fatalf("%q: tangent base is not a sum: %T", c.expr, f.base)
				}
			}
		}
		if !found {
			t.Fatalf("%q: no tangent factor found", c.expr)
		}
		if negate != c.negate {
			t.Fatalf("%q: negate = %v, want %v", c.expr, negate, c.negate)
		}
	}
}
