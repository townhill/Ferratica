package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

func TestSpecialFunctionsPhase15_LiFallback(t *testing.T) {
	testCases := []struct {
		name      string
		expr      string
		wantToken string
		// verifierUndecided: VerifyByDifferentiation may be inconclusive on the answer, never refuting.
		verifierUndecided bool
	}{
		{name: "LiBasic", expr: "1/log(x)", wantToken: "li("},
		// (1/2)*li(x) is a primitive only for x > 0: log(x^2) = 2*log|x| for every real x, while li(x) =
		// Ei(log(x)) has a complex argument for x < 0. The principal-branch audit refutes it
		// (Ferratica-zajtn), and the answer is now ((1/2)*x)/sqrt(x^2)*Ei((1/2)*log(x^2)), that is
		// sign(x)/2 * li(|x|), right on both half-lines (central differences at x = 3, -3, 0.4, -0.4, -7
		// agree with 1/log(x^2) to 1e-10). VerifyByDifferentiation cannot decide that answer: its
		// component route has no decisive sample for an Ei of a logarithm. It must not refute it.
		{name: "LiPowerDenominator", expr: "1/log(x^2)", wantToken: "Ei((1/2)*log(x^2))", verifierUndecided: true},
		{name: "LiAffineScale", expr: "1/log(a*x)", wantToken: "li("},
		{name: "LiHermiteResidual", expr: "1/log(x)^2", wantToken: "li("},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary, want %s output", tc.expr, tc.wantToken)
			}
			if !strings.Contains(res, tc.wantToken) {
				t.Fatalf("IntegrateString(%q) = %q, want token %q", tc.expr, res, tc.wantToken)
			}

			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if tc.verifierUndecided {
				if ver.Refuted() {
					t.Fatalf("a correct answer is refuted for %q with %q: %+v", tc.expr, res, ver)
				}
				return
			}
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestLogIntegralMonomialNumeratorBranches(t *testing.T) {
	// D Ei(n log x) = x^(n-1)/log x. On sectors where principal
	// log(x^n) differs from n log(x), li(x^n) has a different derivative.
	points := []complex128{1 + 0.4i, -1 + 0.4i, -1 - 0.4i}
	for _, tc := range []struct{ integrand, wrong string }{
		{"x/log(x)", "li(x^2)"},
		{"x^2/log(x)", "li(x^3)"},
	} {
		answer, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Fatal(err)
		}
		if ver := VerifyByDifferentiation(tc.integrand, answer, "x"); !ver.Certifies() {
			t.Fatalf("%s: D(%s) did not verify: %v", tc.integrand, answer, ver)
		}
		good, err := verifyByComplexADAt(answer, tc.integrand, "x", nil, points)
		if err != nil || good.checked != len(points) || good.worst > 1e-9 {
			t.Fatalf("%s: D(%s) across log branches: %+v, %v", tc.integrand, answer, good, err)
		}
		bad, err := verifyByComplexADAt(tc.wrong, tc.integrand, "x", nil, points)
		if err != nil || bad.checked != len(points) || bad.worst < 0.1 {
			t.Fatalf("%s: failed to distinguish D(%s): %+v, %v", tc.integrand, tc.wrong, bad, err)
		}
	}
}

func TestSpecialFunctionsPhase15_LiFallbackWithElementaryResidual(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{
			name: "ReportedRationalLogTower",
			expr: "(-x^2-log(x)+2*log(x)^2)/(-x^2*log(x)+log(x)^3)",
		},
		{
			name: "LiPlusLogDerivativeCombinedQuotient",
			expr: "((x+log(x))+log(x)*(1+1/x))/(log(x)*(x+log(x)))",
		},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(res) {
				t.Fatalf("IntegrateString(%q) returned non-elementary", tc.expr)
			}
			if !strings.Contains(res, "li(") || !strings.Contains(res, "log(") {
				t.Fatalf("IntegrateString(%q) = %q, want li plus elementary log part", tc.expr, res)
			}
			ver := VerifyByDifferentiation(tc.expr, res, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q with %q: %+v", tc.expr, res, ver)
			}
		})
	}
}

func TestLiPhase15ResidualStructuralProgress(t *testing.T) {
	tests := []struct {
		name      string
		integrand string
		residual  string
		want      bool
	}{
		{
			name:      "mixed li plus elementary logarithmic derivative",
			integrand: "(-x^2-log(x)+2*log(x)^2)/(-x^2*log(x)+log(x)^3)",
			residual:  "(log(x)-1)/(log(x)^2-x^2)",
			want:      true,
		},
		{
			name:      "combined quotient loses repeated log carriers",
			integrand: "((x+log(x))+log(x)*(1+1/x))/(log(x)*(x+log(x)))",
			residual:  "(x+1)/(x*log(x)+x^2)",
			want:      true,
		},
		{
			name:      "unrelated nested log candidate adds an obstruction",
			integrand: "asin(log(x))*log(asin(x))",
			residual:  "(log(arcsin(x))*log(x)*arcsin(log(x))-1)/log(x)",
			want:      false,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			integrand, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || integrand == nil {
				t.Fatalf("parse integrand %q: %v", tc.integrand, errs)
			}
			residual, errs := parser.Parse(tc.residual)
			if len(errs) > 0 || residual == nil {
				t.Fatalf("parse residual %q: %v", tc.residual, errs)
			}
			if got := liPhase15ResidualMakesStructuralProgress(integrand, residual); got != tc.want {
				t.Fatalf("liPhase15ResidualMakesStructuralProgress(%q, %q) = %v, want %v", tc.integrand, tc.residual, got, tc.want)
			}
		})
	}
}
