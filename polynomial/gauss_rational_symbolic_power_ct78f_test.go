package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-ct78f: C * X^m * R(x^n), m symbolic, R a quotient of products of binomials
// A + B*x^n with integer exponents. The route is gauss2F1RationalSymbolicPowerCandidate.

// gaussRationalFamily are members the candidate must answer and certify: the four RUBI 1.1.3.4
// rows (lines 126-129) and variations over the multiplicities, the number of bases, n, the shape
// of the symbolic exponent, rational coefficients and the scaled power (c*x)^m.
var gaussRationalFamily = []string{
	// RUBI 1.1.3.4 lines 126-129.
	"x^m*(A+B*x^3)/(a+b*x^3)",
	"x^m*(A+B*x^3)/(a+b*x^3)^2",
	"x^m*(A+B*x^3)/(a+b*x^3)^3",
	"(e*x)^m/((a+b*x^3)*(c+d*x^3))",
	// One base, every multiplicity up to 4, n from 1 to 5.
	"x^m/(a+b*x)",
	"x^m/(a+b*x^2)^2",
	"x^m/(a+b*x^4)^3",
	"x^m/(a+b*x^5)^4",
	// Numerator powers and a numerator degree above the denominator's.
	"x^m*(A+B*x^2)^2/(a+b*x^2)",
	"x^m*(A+B*x^3)^3/(a+b*x^3)^2",
	"x^m*(A+B*x^2)*(c+d*x^2)/(a+b*x^2)",
	// Two and three denominator bases with multiplicities.
	"x^m/((a+b*x^3)^2*(c+d*x^3))",
	"x^m/((a+b*x^2)^2*(c+d*x^2)^2)",
	"x^m/((a+b*x^2)*(c+d*x^2)*(f+g*x^2))",
	"x^m*(A+B*x^2)/((a+b*x^2)*(c+d*x^2))",
	// Other spellings of the exponent of x, and extra integer powers of x.
	"x^(2*m+1)/(a+b*x^3)",
	"x^(m-2)*x^5/(a+b*x^3)^2",
	"x^2*x^m/(a+b*x^4)",
	"1/(x^m*(a+b*x^3))",
	// Rational coefficients, alone and mixed with parameters.
	"x^m/(1+2*x^3)",
	"x^m/((1+2*x^3)*(3-x^3))",
	"x^m*(2+x^2)/((a+b*x^2)*(1-3*x^2))",
	"3*c*x^m/(2*a+b*x^3)",
	// The scaled power (c*x)^m, with and without further powers of x.
	"(e*x)^m/(a+b*x^3)",
	"(e*x)^m*x^2/(a+b*x^4)^2",
	"(e*x)^m*(A+B*x^3)/(a+b*x^3)",
	"(2*x)^m/(a+b*x^2)",
	// A + B/x^k (negative n).
	"x^m/(a+b/x^2)",
}

func TestGaussRationalSymbolicPower_CandidateCertifiesFamily(t *testing.T) {
	for _, integrand := range gaussRationalFamily {
		t.Run(integrand, func(t *testing.T) {
			// Arrange
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}

			// Act
			answer, ok := gauss2F1RationalSymbolicPowerCandidate(parsed, "x")

			// Assert
			if !ok {
				t.Fatalf("candidate declined")
			}
			if !strings.Contains(answer, "Hypergeometric2F1(") {
				t.Fatalf("answer has no Hypergeometric2F1: %s", answer)
			}
			if strings.Contains(answer, "AppellF1(") {
				t.Fatalf("answer should be Gauss 2F1 only: %s", answer)
			}
			ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x")
			if !ver.Certifies() {
				t.Fatalf("answer not certified (%s): %s", ver.Details, answer)
			}
			t.Logf("%s", answer)
		})
	}
}

// The candidate is "not handled", never an error or a verdict, outside its family.
func TestGaussRationalSymbolicPower_CandidateDeclines(t *testing.T) {
	for _, tc := range []struct{ name, integrand string }{
		{"rational exponent of x belongs to the elementary routes", "x^2/(a+b*x^3)"},
		{"fractional rational exponent of x", "x^(1/2)/(a+b*x^3)"},
		{"no denominator binomial", "x^m*(A+B*x^3)"},
		{"non-integer binomial exponent belongs to the F1 and 2F1 routes", "x^m*sqrt(a+b*x^3)"},
		{"non-integer binomial exponent beside an integer one", "x^m/((a+b*x^3)*sqrt(c+d*x^3))"},
		{"symbolic binomial exponent", "x^m*(a+b*x^3)^p"},
		{"proportional bases, rational", "x^m/((1+2*x^3)*(2+4*x^3))"},
		{"proportional bases, symbolic", "x^m/((a+b*x^3)*(2*a+2*b*x^3))"},
		{"binomials of different degree", "x^m/((a+b*x^3)*(c+d*x^2))"},
		{"two symbolic powers of x", "x^m*(e*x)^p/(a+b*x^3)"},
		{"trinomial denominator", "x^m/(a+b*x^3+c*x^6)"},
		{"exponent weight above the cost guard", "x^m/((a+b*x^3)^9*(c+d*x^3)^9)"},
		{"not a product of powers", "x^m*sin(x)/(a+b*x^3)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse: %v", errs)
			}
			if answer, ok := gauss2F1RationalSymbolicPowerCandidate(parsed, "x"); ok {
				t.Fatalf("expected a decline, got %s", answer)
			}
		})
	}
}

// The pieces of the partial fractions, checked as rational functions of u at numeric points:
// sum_l c_l u^l + sum_(j,k) c_(j,k)/(a_j+b_j u)^k must equal prod (a_i+b_i u)^(e_i).
func TestGaussRationalSymbolicPower_PartialFractionsReproduceTheProduct(t *testing.T) {
	type base struct{ a, b float64 }
	for _, tc := range []struct {
		name  string
		bases []base
		exps  []int
	}{
		{"numerator over a simple pole", []base{{2, -3}, {1.5, 0.7}}, []int{1, -1}},
		{"numerator over a triple pole", []base{{2, -3}, {1.5, 0.7}}, []int{1, -3}},
		{"two simple poles", []base{{1.5, 0.7}, {1.3, -0.4}}, []int{-1, -1}},
		{"double and triple pole", []base{{1.5, 0.7}, {1.3, -0.4}}, []int{-2, -3}},
		{"three poles", []base{{1.5, 0.7}, {1.3, -0.4}, {0.9, -1.1}}, []int{-1, -2, -1}},
		{"numerator degree above the denominator", []base{{2, -3}, {1.5, 0.7}}, []int{4, -2}},
		{"two numerators, two poles", []base{{2, -3}, {0.6, 1.7}, {1.5, 0.7}, {1.3, -0.4}}, []int{2, 1, -2, -1}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			// Arrange: one atom per coefficient, valued by the table.
			pf := newGaussPartialFractions()
			values := map[string]float64{}
			var scalars []gaussBaseScalars
			for i, b := range tc.bases {
				an, bn := "a"+string(rune('0'+i)), "b"+string(rune('0'+i))
				values[an], values[bn] = b.a, b.b
				scalars = append(scalars, gaussBaseScalars{a: pf.atomScalar(mustParseOrNil(an), nil), b: pf.atomScalar(mustParseOrNil(bn), nil)})
			}

			// Act
			polyPart, fracPart, ok := pf.decompose(scalars, tc.exps)
			if !ok {
				t.Fatalf("decompose declined")
			}

			// Assert at several u, away from the poles.
			evalPoly := func(p gaussPoly) float64 {
				sum := 0.0
				for _, term := range p {
					v, _ := term.coef.Float64()
					for id, e := range term.exps {
						if e == 0 {
							continue
						}
						atom := formatExpr(pf.atoms[id])
						av, known := values[atom]
						if !known {
							// A cross determinant b_i*a_j - a_i*b_j.
							w, err := cdEval(pf.atoms[id], "x", complexEnv(values))
							if err != nil {
								t.Fatalf("atom %s: %v", atom, err)
							}
							av = real(w.v)
						}
						v *= math.Pow(av, float64(e))
					}
					sum += v
				}
				return sum
			}
			for _, u := range []float64{0.3, -0.45, 1.9, -2.6} {
				want := 1.0
				for i, b := range tc.bases {
					want *= math.Pow(b.a+b.b*u, float64(tc.exps[i]))
				}
				got := 0.0
				for l, p := range polyPart {
					got += evalPoly(p) * math.Pow(u, float64(l))
				}
				for key, p := range fracPart {
					b := tc.bases[key.base]
					got += evalPoly(p) / math.Pow(b.a+b.b*u, float64(key.order))
				}
				if math.Abs(got-want) > 1e-9*math.Max(1, math.Abs(want)) {
					t.Fatalf("u=%v: pieces sum to %v, product is %v", u, got, want)
				}
			}
		})
	}
}

func complexEnv(values map[string]float64) map[string]complex128 {
	env := map[string]complex128{}
	for k, v := range values {
		env[k] = complex(v, 0)
	}
	return env
}

// End to end: the four RUBI rows were "Undecided" and now return a certified 2F1 answer; members
// the elementary routes own are untouched.
func TestGaussRationalSymbolicPower_IntegrateString(t *testing.T) {
	for _, integrand := range gaussRationalFamily[:4] {
		t.Run(integrand, func(t *testing.T) {
			got, err := IntegrateString(integrand, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if isNonElementaryOutputString(got) || !strings.Contains(got, "Hypergeometric2F1(") {
				t.Fatalf("expected a Hypergeometric2F1 answer, got %q", got)
			}
			if !RubiResultEquivalent(integrand, "x", got, "") {
				t.Fatalf("answer does not verify against the integrand: %s", got)
			}
		})
	}
	t.Run("the outcome is labelled a special-function answer, not a proof", func(t *testing.T) {
		outcome, err := IntegrateExpr("x^m*(A+B*x^3)/(a+b*x^3)^2", "x", DefaultIntegrateOptions())
		if err != nil || outcome == nil || outcome.Certificate == nil {
			t.Fatalf("IntegrateExpr: outcome=%v err=%v", outcome, err)
		}
		if outcome.Certificate.Method != "gauss-2f1-symbolic-power-rational" {
			t.Fatalf("method = %q", outcome.Certificate.Method)
		}
		if outcome.Semantics != IntegrationSemanticCertifiedSpecialFunction || !outcome.Certificate.Verified {
			t.Fatalf("semantics=%v verified=%v", outcome.Semantics, outcome.Certificate.Verified)
		}
		if !strings.Contains(outcome.Certificate.Reason, "NOT a proof") {
			t.Fatalf("reason must disclaim non-elementarity: %s", outcome.Certificate.Reason)
		}
	})
	t.Run("an integer exponent of x keeps its elementary answer", func(t *testing.T) {
		got, err := IntegrateString("x^2/(1+x^3)", "x")
		if err != nil {
			t.Fatalf("IntegrateString: %v", err)
		}
		if strings.Contains(got, "Hypergeometric2F1(") {
			t.Fatalf("elementary integrand answered with 2F1: %s", got)
		}
	})
}

// The RUBI reference answers of lines 126-129, with hypergeometric([a,b],[c],z) written in the
// engine's spelling Hypergeometric2F1(a,b,c,z), are antiderivatives of their integrands: the
// evaluator and the sampled parameter values support the family independently of the route.
func TestGaussRationalSymbolicPower_RubiReferenceAnswersCertify(t *testing.T) {
	for _, tc := range [][2]string{
		{"x^m*(A+B*x^3)/(a+b*x^3)", "B*x^(1+m)/(b*(1+m))+(A*b-a*B)*x^(1+m)*Hypergeometric2F1(1,1/3*(1+m),1/3*(4+m),-b*x^3/a)/(a*b*(1+m))"},
		{"x^m*(A+B*x^3)/(a+b*x^3)^2", "1/3*(A*b-a*B)*x^(1+m)/(a*b*(a+b*x^3))+1/3*(A*b*(2-m)+a*B*(1+m))*x^(1+m)*Hypergeometric2F1(1,1/3*(1+m),1/3*(4+m),-b*x^3/a)/(a^2*b*(1+m))"},
		{"x^m*(A+B*x^3)/(a+b*x^3)^3", "1/6*(A*b-a*B)*x^(1+m)/(a*b*(a+b*x^3)^2)+1/6*(A*b*(5-m)+a*B*(1+m))*x^(1+m)*Hypergeometric2F1(2,1/3*(1+m),1/3*(4+m),-b*x^3/a)/(a^3*b*(1+m))"},
		{"(e*x)^m/((a+b*x^3)*(c+d*x^3))", "b*(e*x)^(1+m)*Hypergeometric2F1(1,1/3*(1+m),1/3*(4+m),-b*x^3/a)/(a*(b*c-a*d)*e*(1+m))-d*(e*x)^(1+m)*Hypergeometric2F1(1,1/3*(1+m),1/3*(4+m),-d*x^3/c)/(c*(b*c-a*d)*e*(1+m))"},
	} {
		t.Run(tc[0], func(t *testing.T) {
			ver := verifyHypergeometricAnswerByComplexAD(tc[0], tc[1], "x")
			if !ver.Certifies() {
				t.Fatalf("reference answer not certified: %s", ver.Details)
			}
		})
	}
}

// Known values of 2F1 at the parameter combinations this family produces: a a positive integer,
// c = b+1, so c-a-b is an integer <= 0 (the degenerate case of the 1-z connection formula) and b-a
// may be an integer (the degenerate case of the 1/z one). cmplxHyp2F1 continues the series along the
// ray from 0 by the ODE DLMF 15.10.1 and uses no connection formula, so neither case is special;
// these pin that, inside and outside the unit disk.
func TestHyp2F1_KnownValuesAtDegenerateParameters(t *testing.T) {
	points := []complex128{
		-1, -3, -50, complex(2, 1), complex(1.5, -0.01), complex(0.5, 0.9), complex(-0.5, 0.866),
		0.999, complex(-7, 4), complex(0, 12),
	}
	for _, tc := range []struct {
		name    string
		a, b, c float64
		closed  func(z complex128) complex128
	}{
		{"2F1(1,1;2;z) = -log(1-z)/z", 1, 1, 2, func(z complex128) complex128 { return -cmplx.Log(1-z) / z }},
		{"2F1(a,b;b;z) = (1-z)^(-a)", 0.7, 1.3, 1.3, func(z complex128) complex128 { return cmplx.Pow(1-z, -0.7) }},
		{"2F1(1,1/2;3/2;-u^2) = atan(u)/u", 1, 0.5, 1.5, func(z complex128) complex128 {
			u := cmplx.Sqrt(-z)
			return cmplx.Atan(u) / u
		}},
		{"2F1(1/2,1/2;3/2;s^2) = asin(s)/s", 0.5, 0.5, 1.5, func(z complex128) complex128 {
			s := cmplx.Sqrt(z)
			return cmplx.Asin(s) / s
		}},
		{"2F1(1,2;3;z), c-a-b = 0 and b-a = 1", 1, 2, 3, func(z complex128) complex128 { return 2 * (-z - cmplx.Log(1-z)) / (z * z) }},
		{"2F1(2,1;2;z) = 1/(1-z), c-a-b = -1", 2, 1, 2, func(z complex128) complex128 { return 1 / (1 - z) }},
		{"2F1(2,2;3;z), c-a-b = -1 and b-a = 0", 2, 2, 3, func(z complex128) complex128 {
			return 2 * (z/(1-z) + cmplx.Log(1-z)) / (z * z)
		}},
		{"2F1(3,1;2;z), c-a-b = -2", 3, 1, 2, func(z complex128) complex128 { return (2 - z) / (2 * (1 - z) * (1 - z)) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for _, z := range points {
				w, _, ok := cmplxHyp2F1(tc.a, tc.b, tc.c, z)
				if !ok {
					t.Fatalf("z=%v: evaluator declined", z)
				}
				want := tc.closed(z)
				// 1e-9: the ray to 1.5-0.01i passes the pole z = 1 at distance 0.007, where a
				// pole of order a = 3 amplifies the rounding of the ODE steps to 1e-10.
				if e := cmplx.Abs(w-want) / math.Max(1, cmplx.Abs(want)); e > 1e-9 {
					t.Fatalf("z=%v: got %v, want %v (relative error %.2e)", z, w, want, e)
				}
			}
		})
	}
	t.Run("2F1(a,b;c;0) = 1", func(t *testing.T) {
		if w, _, ok := cmplxHyp2F1(0.3, 1.7, 2.2, 0); !ok || w != 1 {
			t.Fatalf("got %v ok=%v", w, ok)
		}
	})
	t.Run("2F1(1,1;2;-1) = log 2", func(t *testing.T) {
		w, _, ok := cmplxHyp2F1(1, 1, 2, -1)
		if !ok || cmplx.Abs(w-complex(math.Ln2, 0)) > 1e-14 {
			t.Fatalf("got %v ok=%v", w, ok)
		}
	})
	t.Run("the Gauss sum is the limit z -> 1 when c > a+b", func(t *testing.T) {
		// DLMF 15.4.20. The evaluator declines z = 1 itself (the branch point), so the limit is
		// approached from inside; the error is O((1-z)^(c-a-b)) = O(1e-7.2) here.
		lg := func(x float64) float64 { v, _ := math.Lgamma(x); return v }
		a, b, c := 0.3, 0.4, 1.9
		want := math.Exp(lg(c) + lg(c-a-b) - lg(c-a) - lg(c-b))
		w, _, ok := cmplxHyp2F1(a, b, c, complex(1-1e-6, 0))
		if !ok || math.Abs(real(w)-want) > 1e-5 || imag(w) != 0 {
			t.Fatalf("got %v ok=%v, want %v", w, ok, want)
		}
	})
}
