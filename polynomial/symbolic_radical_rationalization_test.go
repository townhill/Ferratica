package polynomial

import (
	"strings"
	"testing"
)

func TestSymbolicRadicalRationalizationRegressions(t *testing.T) {
	tests := []struct {
		name     string
		expr     string
		variable string
		want     []string
	}{
		{
			name:     "affine sqrt product",
			expr:     "sqrt(a+b*x)*sqrt(c+d*x)",
			variable: "x",
			want:     []string{"atanh", "sqrt(a+b*x)", "sqrt(c+d*x)"},
		},
		{
			name:     "affine sqrt product reversed",
			expr:     "sqrt(c+d*x)*sqrt(a+b*x)",
			variable: "x",
			want:     []string{"atanh", "sqrt(c+d*x)", "sqrt(a+b*x)"},
		},
		{
			// Ferratica-34h2: the old pin wanted sqrt(a+b*x) and sqrt(c+d*x) as two
			// SEPARATE factors, the branch-WRONG split of this integrand's single collapsed
			// radical (Corless-Jeffrey Thm 5: sqrt(A)*sqrt(B) = sqrt(A*B) only where the
			// unwinding number vanishes). The transport now writes the answer back in the
			// integrand's own merged radical sqrt((a+b*x)*(c+d*x)) instead, and
			// cancelSameRadicandFactors folds away the leftover same-radicand generators that
			// substitution leaves behind. Correctness is checked separately below by complex AD,
			// since this is the one case in this table that integrates the COLLAPSED product
			// rather than the split one.
			name:     "collapsed affine sqrt product",
			expr:     "sqrt((a+b*x)*(c+d*x))",
			variable: "x",
			want:     []string{"atanh", "sqrt((a+b*x)*(c+d*x))"},
		},
		{
			name:     "two affine sqrt product with polynomial prefactor",
			expr:     "x*sqrt(a+b*x)*sqrt(c+d*x)",
			variable: "x",
			want:     []string{"sqrt(a+b*x)/sqrt(c+d*x)", "arctan"},
		},
		// The following five single-/double-linear-radical cases now route through the
		// even-quadratic partial-fraction handler (tryIntegrateRationalOverEvenQuadraticPower):
		// after u=sqrt(radicand) they become N(u)/(u^k·(B2·u²+B0)^n), which that handler integrates
		// to a CLOSED real form ending in arctan — the mmbr improvement over the previous root-sum
		// (Σ) fallback. The closed forms are verified correct by branch-safe numeric differentiation;
		// arctan here is the formal antiderivative (real for the parameter signs where B2·B0>0, the
		// atanh/log branch otherwise), consistent with the atanh closed forms the sibling cases
		// above already assert.
		{
			name:     "two affine sqrt quotient",
			expr:     "sqrt(a+b*x)/sqrt(c+d*x)",
			variable: "x",
			want:     []string{"arctan", "sqrt(a+b*x)/sqrt(c+d*x)"},
		},
		{
			name:     "two affine reciprocal sqrt product",
			expr:     "1/(sqrt(a+b*x)*sqrt(c+d*x))",
			variable: "x",
			want:     []string{"arctan", "sqrt(a+b*x)/sqrt(c+d*x)"},
		},
		{
			name:     "linear radical over x squared",
			expr:     "sqrt(a+b*x)/x^2",
			variable: "x",
			want:     []string{"arctan", "sqrt(a+b*x)"},
		},
		{
			name:     "linear radical over x",
			expr:     "sqrt(a+b*x)/x",
			variable: "x",
			want:     []string{"arctan", "sqrt(a+b*x)"},
		},
		{
			name:     "reciprocal linear radical",
			expr:     "1/(x*sqrt(a+b*x))",
			variable: "x",
			want:     []string{"arctan"},
		},
		{
			name:     "nested asinh radical over x",
			expr:     "sqrt(x+sqrt(a^2+x^2))/x",
			variable: "x",
			want:     []string{"sqrt(x+sqrt((a^2)+x^2))", "Σ"},
		},
		{
			name:     "nested asinh radical derivative pair",
			expr:     "sqrt(x+sqrt(a^2+x^2))/sqrt(a^2+x^2)",
			variable: "x",
			want:     []string{"2*sqrt(x+sqrt(a^2+x^2))"},
		},
		{
			name:     "nested asinh reciprocal tower",
			expr:     "1/(x*sqrt(a^2+x^2)*sqrt(x+sqrt(a^2+x^2)))",
			variable: "x",
			want:     []string{"sqrt(x+sqrt((a^2)+x^2))", "Σ"},
		},
		{
			name:     "symbolic symmetric quadratic inverse sqrt",
			expr:     "1/sqrt(-alpha^2+2*h*r^2)",
			variable: "r",
			want:     []string{"atanh", "sqrt(2*h)", "sqrt(-(alpha^2)+2*h*r^2)"},
		},
		{
			name:     "generic symbolic symmetric quadratic inverse sqrt",
			expr:     "1/sqrt(c+a*x^2)",
			variable: "x",
			want:     []string{"atanh", "sqrt(a)", "sqrt(c+a*x^2)"},
		},
		{
			name:     "generic symbolic quadratic inverse sqrt with linear term",
			expr:     "1/sqrt(a*x^2+b*x+c)",
			variable: "x",
			want:     []string{"sqrt(a)", "sqrt(a*x^2+b*x+c)", "log("},
		},
		{
			name:     "generic symbolic quadratic x over sqrt with linear term",
			expr:     "x/sqrt(a*x^2+b*x+c)",
			variable: "x",
			want:     []string{"sqrt(a)", "sqrt(a*x^2+b*x+c)", "log("},
		},
		{
			name:     "generic symbolic quadratic inverse x pole",
			expr:     "1/(x*sqrt(a*x^2+b*x+c))",
			variable: "x",
			want:     []string{"sqrt(c)", "sqrt(a*x^2+b*x+c)", "log("},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, tc.variable)
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary primitive", tc.expr, got)
			}
			compact := strings.ReplaceAll(got, " ", "")
			for _, want := range tc.want {
				if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
					t.Fatalf("IntegrateString(%q) = %q, want substring %q", tc.expr, got, want)
				}
			}
			// Ferratica-34h2: the collapsed-radical case's answer is checked by complex AD
			// too, since its want strings alone do not pin down the (now branch-correct) exact
			// coefficients the way the split-radical cases' do.
			if tc.name == "collapsed affine sqrt product" {
				params := []map[string]complex128{
					{"a": 2.3, "b": 1.7, "c": -0.9, "d": 0.6},
					{"a": -1.1, "b": 0.8, "c": 2.9, "d": -1.4},
				}
				xs := []complex128{
					complex(0.3, 0.1), complex(0.3, -0.1),
					complex(-2.5, 0.1), complex(-2.5, -0.1),
					complex(4.1, 0.1), complex(4.1, -0.1),
				}
				requireCorrectAt(t, tc.expr, got, params, xs)
			}
		})
	}
}
