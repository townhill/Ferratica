package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-q041h: dependent powers B^(e_i) with constant non-rational exponents are
// rewritten over a Z-basis of their exponent lattice before the tower is built
// (power_exponent_lattice.go). Before, x^(-1-2*n)*(a+b*x^n) failed with "exp(t1*n) is
// algebraically dependent on existing extension: t1" (87 rows of a RUBI server run).

func q041hParams(in string) []string {
	var out []string
	for _, p := range []string{"a", "b", "c", "j", "m", "n", "p", "q"} {
		if strings.Contains(in, p) {
			out = append(out, p)
		}
	}
	return out
}

// Every integrand here used to be a conversion error; the count is the number of exponential
// monomials the tower needs (the rank of the exponent lattice modulo Q).
func TestQ041hDependentPowersBuild(t *testing.T) {
	for _, tc := range []struct {
		in   string
		exps int
	}{
		{"x^(-1-2*n)*(a+b*x^n)", 1},                  // -1-2n = -1 - 2*n
		{"x^(-1-15*n)*(a+b*x^n)^8", 1},               // a large integer multiple
		{"x^(-3-2*(-1+n))/(a+b*x^n)", 1},             // the exponent written unexpanded
		{"x^(-1-3/2*n)*(b*x^n)^(3/2)", 1},            // generator x^(n/2)
		{"(c*x)^(-1-2/3*n)/(a+b*x^n)", 1},            // two bases differing by a constant: x^(n/3)
		{"x^m*(a+b/x^(3/2*(1+m)))^(2/3)", 1},         // m and 3/2+3m/2: generator x^(m/2), radical x^(3/2)
		{"x^(-1+4*n)/(a+b*x^n+c*x^(2*n))", 1},        // three members
		{"1/(b*x^(1-2*m)+a*x^m)^3", 1},               // 1-2m and m
		{"x^(m+n)*(1+x^m)*(1+x^n)", 2},               // rank two: m+n = m + n
		{"x^(-1+q/2)*(x^n+x^(2*n-q)+x^q)", 2},        // rank two with a half
		{"(a^2+b^2/x^(2/(1+2*p))+x^(1/(1+2*p)))", 1}, // rational-function exponents
	} {
		t.Run(tc.in, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.in)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			fb := NewFieldBuilderWithParams("x", q041hParams(tc.in))
			if _, err := fb.BuildNormalized(parsed); err != nil {
				t.Fatalf("build: %v", err)
			}
			got := 0
			for _, ext := range fb.Field.Extensions {
				if ext.Type == ExtensionExp {
					got++
				}
			}
			if got != tc.exps {
				t.Errorf("%d exponential monomials, want %d", got, tc.exps)
			}
		})
	}
}

// A class whose exponents are already a basis, a single symbolic power, and powers the pass does not
// read are left exactly as written.
func TestQ041hLatticeLeavesIndependentPowersAlone(t *testing.T) {
	for _, in := range []string{
		"x^n",
		"x^(-1-n)",
		"x^(2*n)*(a+b*x)",
		"x^m*x^n",
		"x^m*(a+b*x)^n",
		"x^(1/2)*x^(1/3)",
		"x^n*exp(x)^n",
		"x^pi*x^(2*pi)",
		"2^(n*x)*x^n",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatalf("%s: parse: %v", in, errs)
		}
		fb := NewFieldBuilderWithParams("x", q041hParams(in))
		if got := formatExprKey(fb.rewriteSymbolicPowersOverLattice(parsed)); got != formatExprKey(parsed) {
			t.Errorf("%s: rewritten to %s", in, got)
		}
	}
}

// The decomposition itself: rational part, basis and integer coordinates.
func TestQ041hLatticeRewriteShape(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"x^(-1-2*n)*x^n", "x^(-1)*(x^n)^(-2)*x^n"},
		{"x^(3/2*n)+x^n", "(x^(1/2*n))^3+(x^(1/2*n))^2"},
		{"x^(m+n)+x^m+x^n", "x^m*x^n+x^m+x^n"},
		{"x^((2+n)/n)+x^(4/n)", "x^1*x^(2/n)+(x^(2/n))^2"},
	} {
		parsed, errs := parser.Parse(tc.in)
		if len(errs) > 0 {
			t.Fatalf("%s: parse: %v", tc.in, errs)
		}
		want, errs := parser.Parse(tc.want)
		if len(errs) > 0 {
			t.Fatalf("%s: parse: %v", tc.want, errs)
		}
		fb := NewFieldBuilderWithParams("x", q041hParams(tc.in))
		got := fb.rewriteSymbolicPowersOverLattice(parsed)
		if formatExprKey(got) == formatExprKey(parsed) {
			t.Errorf("%s: not rewritten", tc.in)
			continue
		}
		// Compare as elements of one field: the rewrite and the expected form must build to the
		// same element.
		b := NewFieldBuilderWithParams("x", q041hParams(tc.in))
		g, err := b.Build(got)
		if err != nil {
			t.Errorf("%s: rewritten form %s does not build: %v", tc.in, formatExpr(got), err)
			continue
		}
		w, err := b.Build(want)
		if err != nil {
			t.Errorf("%s: expected form does not build on the same field: %v", tc.in, err)
			continue
		}
		if !g.Sub(w).Simplify().IsZero() {
			t.Errorf("%s: rewritten to %s, want %s", tc.in, formatExpr(got), tc.want)
		}
	}
}

// End to end: answers are produced and certified against the integrand as written.
func TestQ041hDependentPowersIntegrate(t *testing.T) {
	for _, in := range []string{
		"x^(-1-2*n)*(a+b*x^n)",
		"x^(-1-3*n)*(a+b*x^n)^2",
		"x^(-1-2*n)/(a+b*x^n)^2",
		"x^(-1-3/2*n)*(b*x^n)^(3/2)",
		"x^(-1+3/2*n)/(b*x^n)^(3/2)",
		"(c*x)^(-1+5/2*n)/sqrt(a+b*x^n)",
		"x^(-1-7*n)*(b+2*c*x^n)/(b+c*x^n)^8",
		// variations off the RUBI rows
		"x^(-2-2*n)*(a+b*x^n)",
		"x^(-1-2*n)*(a+b*x^n+c*x^(3*n))",
		"x^(-1-n/2)*(a+b*x^n)",
	} {
		t.Run(in, func(t *testing.T) {
			out, err := IntegrateStringWithParams(in, "x", q041hParams(in))
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(out) {
				t.Fatalf("no answer: %s", out)
			}
			b24MustCertify(t, in, out)
		})
	}
}

// Ferratica-p68ec: the substitution U = x^n reaches an image with several powers x^(k*n),
// and a radicand whose common power of x cancels the prefactor leaves a plain integral.
func TestP68ecSymbolicPowerSubstitutionTrinomial(t *testing.T) {
	for _, in := range []string{
		"sqrt(a+b*x^n+c*x^(2*n))/x",
		"1/(x*sqrt(a+b*x^n+c*x^(2*n)))",
		"1/(x*(a+b*x^n+c*x^(2*n))^(3/2))",
		"x^(3/2*(-1+n))/(a*x^(-1+n)+b*x^n+c*x^(1+n))^(3/2)",
		// variations
		"x^(n-1)*sqrt(a+b*x^n+c*x^(2*n))",
		"x^(1/2*(-1+n))/sqrt(a*x^(-1+n)+b*x^n+c*x^(1+n))",
	} {
		t.Run(in, func(t *testing.T) {
			out, ok := symbolicPowerSubstitutionFallbackOutcome(in, "x", nil,
				&IntegrateOptions{AllowHeuristics: true, Params: q041hParams(in)}, nil)
			if !ok {
				t.Fatalf("declined")
			}
			if strings.Contains(out.Formatted, "Hypergeometric") || strings.Contains(out.Formatted, "AppellF1") {
				t.Errorf("special-function answer where an elementary one exists: %s", out.Formatted)
			}
			b24MustCertify(t, in, out.Formatted)
		})
	}
}
