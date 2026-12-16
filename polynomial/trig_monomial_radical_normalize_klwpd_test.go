package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-klwpd: tryIntegrateTrigMonomialRadicalNormalization (Bronstein, Symbolic
// Integration I, section 3.3 Lemma 3.3.2: an element algebraic over the constants is constant). RUBI
// 4.3.0 products of radicals of DIFFERENT trig monomials of one argument, such as
// sqrt(b*tan(e+f*x))/(a*sin(e+f*x))^(3/2), are normalized to one sin^A*cos^B integrand times a locally
// constant ratio of the integrand's own radicals.

type tmrnKlwpdRow struct {
	expr   string
	params []string
	// rubi is RUBI 4.3.0's antiderivative when the row has one; the others are checked by the
	// rendered both-sign numeric verifier.
	rubi string
}

var klwpdSinParams = []string{"a", "b", "e", "f"}
var klwpdSecParams = []string{"b", "d", "e", "f"}

func tmrnKlwpdRows() []tmrnKlwpdRow {
	return []tmrnKlwpdRow{
		{"sqrt(b*tan(e+f*x))/(a*sin(e+f*x))^(3/2)", klwpdSinParams,
			"-arctan(sqrt(cos(e+f*x)))*sqrt(cos(e+f*x))*sqrt(b*tan(e+f*x))/(a*f*sqrt(a*sin(e+f*x)))-atanh(sqrt(cos(e+f*x)))*sqrt(cos(e+f*x))*sqrt(b*tan(e+f*x))/(a*f*sqrt(a*sin(e+f*x)))"},
		{"1/(sqrt(a*sin(e+f*x))*sqrt(b*tan(e+f*x)))", klwpdSinParams,
			"arctan(sqrt(cos(e+f*x)))*sqrt(a*sin(e+f*x))/(a*f*sqrt(cos(e+f*x))*sqrt(b*tan(e+f*x)))-atanh(sqrt(cos(e+f*x)))*sqrt(a*sin(e+f*x))/(a*f*sqrt(cos(e+f*x))*sqrt(b*tan(e+f*x)))"},
		{"(b*tan(e+f*x))^(3/2)/(a*sin(e+f*x))^(5/2)", klwpdSinParams, ""},
		{"1/((a*sin(e+f*x))^(5/2)*sqrt(b*tan(e+f*x)))", klwpdSinParams, ""},
		{"sqrt(a*sin(e+f*x))/(b*tan(e+f*x))^(3/2)", klwpdSinParams, ""},
		{"1/((a*sin(e+f*x))^(3/2)*(b*tan(e+f*x))^(3/2))", klwpdSinParams, ""},
		{"(d*sec(e+f*x))^(1/2)*sqrt(b*tan(e+f*x))", klwpdSecParams,
			"-d*arctan(sqrt(b*sin(e+f*x))/sqrt(b))*sqrt(b)*sqrt(b*tan(e+f*x))/(f*sqrt(d*sec(e+f*x))*sqrt(b*sin(e+f*x)))+d*atanh(sqrt(b*sin(e+f*x))/sqrt(b))*sqrt(b)*sqrt(b*tan(e+f*x))/(f*sqrt(d*sec(e+f*x))*sqrt(b*sin(e+f*x)))"},
		{"(d*sec(e+f*x))^(5/2)*sqrt(b*tan(e+f*x))", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(3/2)*(b*tan(e+f*x))^(3/2)", klwpdSecParams, ""},
		{"(b*tan(e+f*x))^(3/2)/(d*sec(e+f*x))^(1/2)", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(3/2)/sqrt(b*tan(e+f*x))", klwpdSecParams,
			"d*arctan(sqrt(b*sin(e+f*x))/sqrt(b))*sqrt(d*sec(e+f*x))*sqrt(b*sin(e+f*x))/(f*sqrt(b)*sqrt(b*tan(e+f*x)))+d*atanh(sqrt(b*sin(e+f*x))/sqrt(b))*sqrt(d*sec(e+f*x))*sqrt(b*sin(e+f*x))/(f*sqrt(b)*sqrt(b*tan(e+f*x)))"},
		{"(d*sec(e+f*x))^(1/2)*(b*tan(e+f*x))^(5/2)", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(5/2)*(b*tan(e+f*x))^(5/2)", klwpdSecParams, ""},
		{"(b*tan(e+f*x))^(5/2)/(d*sec(e+f*x))^(3/2)", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(7/2)/sqrt(b*tan(e+f*x))", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(5/2)/(b*tan(e+f*x))^(3/2)", klwpdSecParams, ""},
		{"(d*sec(e+f*x))^(7/2)/(b*tan(e+f*x))^(5/2)", klwpdSecParams, ""},
		// variations: no parameters, numeric constants, csc/cot, a cos radical, a signed constant
		{"sqrt(sec(x))*sqrt(tan(x))", nil, ""},
		{"sqrt(2*csc(x))*sqrt(3*cot(x))", nil, ""},
		{"sqrt(a*cos(x))*sqrt(b*cot(x))", []string{"a", "b"}, ""},
		{"(a*cos(x))^(3/2)/sqrt(b*cot(x))", []string{"a", "b"}, ""},
		// a trig cofactor of the same argument stays in the image
		{"sin(x)^2*sqrt(sec(x))*sqrt(tan(x))", nil, ""},
		{"-sqrt(sec(2*x+1))*sqrt(tan(2*x+1))", nil, ""},
	}
}

func klwpdIntegrate(t *testing.T, row tmrnKlwpdRow) (string, time.Duration) {
	t.Helper()
	start := time.Now()
	got, err := IntegrateStringWithParams(row.expr, "x", row.params)
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("%s: error %v", row.expr, err)
	}
	return got, elapsed
}

func TestTrigMonomialRadicalNormalizationRows(t *testing.T) {
	for i, row := range tmrnKlwpdRows() {
		row := row
		t.Run(fmt.Sprintf("row%02d", i), func(t *testing.T) {
			got, elapsed := klwpdIntegrate(t, row)
			t.Logf("%s\n  -> %s\n  (%.2fs)", row.expr, got, elapsed.Seconds())
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s: no elementary answer: %q", row.expr, got)
			}
			if row.rubi != "" {
				if !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
					t.Fatalf("%s: answer %q is not equivalent to RUBI's %q", row.expr, got, row.rubi)
				}
				return
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
				t.Fatalf("%s: rendered verdict %v for %q, want Match", row.expr, v, got)
			}
		})
	}
}

func klwpdDirect(t *testing.T, expr string) (answer string, ok, proof bool, elapsed time.Duration) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", expr, errs)
	}
	start := time.Now()
	answer, ok = tryIntegrateTrigMonomialRadicalNormalization(parsed, "x", &proof)
	return answer, ok, proof, time.Since(start)
}

// The route itself answers (not a later stage), and the wrong copy of its answer is refuted.
func TestTrigMonomialRadicalNormalizationRouteAnswers(t *testing.T) {
	for _, expr := range []string{
		"(d*sec(e+f*x))^(1/2)*sqrt(b*tan(e+f*x))",
		"sqrt(b*tan(e+f*x))/(a*sin(e+f*x))^(3/2)",
		"(d*sec(e+f*x))^(3/2)*(b*tan(e+f*x))^(3/2)",
	} {
		answer, ok, proof, elapsed := klwpdDirect(t, expr)
		t.Logf("%s\n  -> %s\n  exactProof=%v (%.2fs)", expr, answer, proof, elapsed.Seconds())
		if !ok || strings.TrimSpace(answer) == "" {
			t.Fatalf("%s: route declined", expr)
		}
		// The multiplier carries the integrand's own radicals, so its branch is the integrand's.
		if !strings.Contains(answer, "tan(") {
			t.Fatalf("%s: answer %q does not carry the integrand's own tan radical", expr, answer)
		}
		if v := verifyRenderedAnswerNumeric(expr, answer, "x"); v != renderedMatch {
			t.Fatalf("%s: rendered verdict %v for %q, want Match", expr, v, answer)
		}
		// Negative control: a wrong copy is never a Match.
		if v := verifyRenderedAnswerNumeric(expr, "2*("+answer+")", "x"); v == renderedMatch {
			t.Fatalf("%s: a 2x copy of the answer is a Match", expr)
		}
	}
}

// The normalized image sin^A*cos^B of (a*cos(x))^(3/2)*sqrt(b*cot(x)) is cos(x)^2/sqrt(sin(x)), an
// elliptic integral (Chebyshev: A = -1/2, B = 2 fail all three integrality conditions). Running the
// inner pipeline on it costs minutes (the plain cos(x)^2/sqrt(sin(x)) does too), while the original
// integrand is decided in well under a second, so the route must decline before the inner call.
func TestTrigMonomialRadicalNormalizationDeclinesNonElementaryImageFast(t *testing.T) {
	for _, expr := range []string{
		"(a*cos(x))^(3/2)*sqrt(b*cot(x))",
		"sqrt(cos(x))*sqrt(tan(x))",          // sqrt(sin(x))
		"cos(x)^2*sqrt(cos(x))*sqrt(tan(x))", // the same with a trig cofactor
	} {
		_, ok, _, elapsed := klwpdDirect(t, expr)
		if ok {
			t.Fatalf("%s: route answered a non-elementary image", expr)
		}
		if elapsed > 2*time.Second {
			t.Fatalf("%s: decline took %v, want an immediate decline before the inner call", expr, elapsed)
		}
	}
}

func TestTrigMonomialRadicalNormalizationChebyshevCondition(t *testing.T) {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	for _, tc := range []struct {
		a, b *big.Rat
		want bool
	}{
		{r(-1, 1), r(-1, 2), true}, // A odd integer
		{r(1, 2), r(-1, 1), true},  // B odd integer
		{r(1, 2), r(3, 2), true},   // A + B = 2
		{r(-3, 2), r(-1, 2), true}, // A + B = -2
		{r(1, 2), r(0, 1), false},  // sqrt(sin): elliptic
		{r(-1, 2), r(2, 1), false}, // cos^2/sqrt(sin)
		{r(1, 2), r(1, 3), false},
		{r(2, 1), r(2, 1), true},  // A + B even
		{r(-3, 1), r(5, 3), true}, // A odd
	} {
		if got := tmrnSinCosPowerMayBeElementary(tc.a, tc.b); got != tc.want {
			t.Fatalf("A=%v B=%v: got %v, want %v", tc.a, tc.b, got, tc.want)
		}
	}
}

// Shapes the route must leave alone.
func TestTrigMonomialRadicalNormalizationDeclines(t *testing.T) {
	for _, expr := range []string{
		"(b*tan(c+d*x))^(7/2)",               // a single radical: the exact core owns it
		"sqrt(tan(x))*(3*tan(x))^(3/2)",      // two radicals, the same monomial up to a constant
		"(c*sin(x))^(1/2)/(d*cos(x))^(5/2)",  // image sin^(1/2)*cos^(-5/2): two radicals remain
		"(a*sin(x))^(9/2)/(b*sec(x))^(3/2)",  // image sin^(9/2)*cos^(3/2): two radicals remain
		"sqrt(a+b*tan(x))*sqrt(tan(x))",      // radicand is not a trig monomial
		"sqrt(tan(x))*sqrt(sin(2*x))",        // two trig arguments
		"sqrt(x)*sqrt(tan(x))",               // radicand in the bare variable
		"sqrt(sin(x))*sqrt(cos(x))",          // already normalized: no inner re-entry
		"tan(x)^n*sqrt(tan(x))*sqrt(sec(x))", // a symbolic exponent on an x-dependent base
		"sqrt(tan(x))*sqrt(sec(x)) + 1",      // not a product
	} {
		answer, ok, _, _ := klwpdDirect(t, expr)
		if ok {
			t.Fatalf("%s: route answered %q, want a decline", expr, answer)
		}
	}
}
