package polynomial

// Ferratica-px7xq: the constructibility toolkit decided by substring (cbrt(2) -> true,
// cuberoot(2)^3 -> false, "assumed quadratic" for everything else). It is now a three-valued exact
// decision (true / false / unknown), each verdict with its certificate. These tests pin the rows of
// the bug report and the general families behind them.

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

func px7xqNumber(t *testing.T, expr string) string {
	t.Helper()
	got, err := IsConstructibleNumberString(expr)
	if err != nil {
		t.Fatalf("IsConstructibleNumberString(%q) returned error: %v", expr, err)
	}
	return got
}

// px7xqPoly builds a monic polynomial from ascending integer coefficients.
func px7xqPoly(c ...int64) []*big.Rat {
	out := make([]*big.Rat, len(c))
	for i, x := range c {
		out[i] = big.NewRat(x, 1)
	}
	return out
}

// The exact rows of the bug report.
func TestPx7xqBugReportRows(t *testing.T) {
	for _, expr := range []string{"cbrt(2)", "2^(1/3)", "cos(pi/7)", "cos(pi/11)", "2*pi", "sqrt(2)+cuberoot(3)"} {
		if got := px7xqNumber(t, expr); got != "false" {
			t.Errorf("is_constructible_number(%s) = %q, want false", expr, got)
		}
	}
	// The value is 2, which is constructible.
	if got := px7xqNumber(t, "cuberoot(2)^3"); got != "true" {
		t.Errorf("is_constructible_number(cuberoot(2)^3) = %q, want true", got)
	}
	if got, err := GeneratedFieldBasisString("cbrt(2)"); err != nil || got != "[1, alpha, alpha^2]" {
		t.Errorf("generated_field_basis(cbrt(2)) = %q, %v; want [1, alpha, alpha^2]", got, err)
	}
	got, err := AlgebraicElementDataString("cbrt(2)")
	if err != nil || !strings.Contains(got, "minimal_polynomial = x^3 - 2") || !strings.Contains(got, "degree = 3") {
		t.Errorf("algebraic_element_data(cbrt(2)) = %q, %v; want minimal polynomial x^3 - 2 and degree 3", got, err)
	}
	// angle, polygon and number agree
	angle, err := IsConstructibleAngleString("2*pi/7")
	if err != nil || angle != "false" {
		t.Errorf("is_constructible_angle(2*pi/7) = %q, %v; want false", angle, err)
	}
	polygon, err := IsConstructiblePolygonString("7")
	if err != nil || !strings.HasPrefix(polygon, "false") {
		t.Errorf("is_constructible_polygon(7) = %q, %v; want false", polygon, err)
	}
	if got := px7xqNumber(t, "cos(2*pi/7)"); got != "false" {
		t.Errorf("is_constructible_number(cos(2*pi/7)) = %q, want false", got)
	}
}

// The verdict table: every row with the route that certifies it.
func TestPx7xqVerdictsAndRoutes(t *testing.T) {
	rows := []struct {
		expr    string
		verdict cvVerdict
		route   string
	}{
		// 1/2. structural and cyclotomic positives
		{"sqrt(2)", cvTrue, "structural"},
		{"sqrt(2+sqrt(2))", cvTrue, "structural"},
		{"(1+sqrt(5))/2", cvTrue, "structural"},
		{"2^(1/4)", cvTrue, "structural"}, // = sqrt(sqrt(2)), Galois group D4
		{"root(81,8)", cvTrue, "structural"},
		{"sqrt(2)+sqrt(3)+sqrt(5)", cvTrue, "structural"},
		{"1/(1+sqrt(2))", cvTrue, "structural"},
		{"sqrt(-1)", cvTrue, "structural"},
		{"0.75", cvTrue, "structural"},
		{"cos(2*pi/17)", cvTrue, "cyclotomic"},
		{"cos(2*pi/17)+1", cvTrue, "cyclotomic"},
		{"3*cos(pi/4)", cvTrue, "cyclotomic"},
		{"tan(pi/8)", cvTrue, "cyclotomic"},
		{"sin(pi/5)", cvTrue, "cyclotomic"},
		{"cos(2*pi/257)", cvTrue, "cyclotomic"},
		{"cos(2*pi/17)*sqrt(2)", cvTrue, "structural"},
		// 3. algebraic via the minimal polynomial
		{"cuberoot(2)^3", cvTrue, "minimal_polynomial"},
		{"cuberoot(2)*cuberoot(4)-2", cvTrue, "minimal_polynomial"},
		{"(cuberoot(2)+1)*(cuberoot(4)-cuberoot(2)+1)", cvTrue, "minimal_polynomial"},
		{"cuberoot(2)^3+2^(1/4)", cvTrue, "minimal_polynomial"}, // degree 4, Galois D4
		{"cuberoot(1+sqrt(2))^6", cvTrue, "minimal_polynomial"}, // degree 2
		{"cos(pi/7)*cos(2*pi/7)*cos(3*pi/7)", cvTrue, "minimal_polynomial"},
		{"cbrt(2)", cvFalse, "minimal_polynomial"},
		{"2^(1/3)", cvFalse, "minimal_polynomial"},
		{"root(2,3)", cvFalse, "minimal_polynomial"},
		{"2^(1/6)", cvFalse, "minimal_polynomial"},
		{"sqrt(2)+cuberoot(3)", cvFalse, "minimal_polynomial"}, // degree 6
		{"cuberoot(2)+cuberoot(3)", cvFalse, "minimal_polynomial"},
		{"cos(pi/7)+sqrt(2)", cvFalse, "minimal_polynomial"}, // degree 6
		{"1/(1+cuberoot(2))", cvFalse, "minimal_polynomial"},
		{"cuberoot(sqrt(2)+1)-cuberoot(sqrt(2)-1)", cvFalse, "minimal_polynomial"},
		{"cos(pi/7)", cvFalse, "cyclotomic"},
		{"cos(pi/11)", cvFalse, "cyclotomic"},
		{"cos(2*pi/7)", cvFalse, "cyclotomic"},
		{"cos(pi/9)", cvFalse, "cyclotomic"},
		{"cos(20*pi/180)", cvFalse, "cyclotomic"},
		{"2*cos(pi/9)-1", cvFalse, "cyclotomic"},
		{"tan(pi/7)", cvFalse, "cyclotomic"},
		// 4. transcendental
		{"pi", cvFalse, "transcendental"},
		{"2*pi", cvFalse, "transcendental"},
		{"pi+1", cvFalse, "transcendental"},
		{"sqrt(2)*pi", cvFalse, "transcendental"},
		{"sqrt(pi)", cvFalse, "transcendental"},
		{"pi^2", cvFalse, "transcendental"},
		{"1/pi", cvFalse, "transcendental"},
		{"e", cvFalse, "transcendental"},
		{"exp(1)", cvFalse, "transcendental"},
		{"log(2)", cvFalse, "transcendental"},
		{"cos(1)", cvFalse, "transcendental"},
		// 5. unknown: no certificate applies, and the answer must not be true or false
		{"x", cvUnknown, "undecided"},
		{"pi*e", cvUnknown, "undecided"},
		{"pi-pi", cvUnknown, "undecided"},
		{"cbrt(-8)", cvUnknown, "undecided"},                       // principal root is not real; branch not fixed
		{"cuberoot(2)^3+2^(1/8)", cvUnknown, "minimal_polynomial"}, // degree 8, Galois group not decided
	}
	for _, r := range rows {
		res, err := decideConstructibleNumber(r.expr)
		if err != nil {
			t.Errorf("%s: error %v", r.expr, err)
			continue
		}
		if res.Verdict != r.verdict || res.Route != r.route {
			t.Errorf("%s: verdict=%v route=%s, want verdict=%v route=%s\n  certificate: %s", r.expr, res.Verdict, res.Route, r.verdict, r.route, res.Reason)
		}
		if res.Reason == "" {
			t.Errorf("%s: verdict without a certificate", r.expr)
		}
		if strings.Contains(strings.ToLower(res.Reason), "assumed") {
			t.Errorf("%s: certificate relies on an assumption: %s", r.expr, res.Reason)
		}
	}
}

// Unknown is printed as unknown by every command, never as true or false.
func TestPx7xqUnknownIsExplicit(t *testing.T) {
	if got := px7xqNumber(t, "x"); got != "unknown" {
		t.Errorf("is_constructible_number(x) = %q, want unknown", got)
	}
	if got := px7xqNumber(t, "cuberoot(2)^3+2^(1/8)"); got != "unknown" {
		t.Errorf("is_constructible_number(2+2^(1/8)) = %q, want unknown (degree 8, Galois group not computed)", got)
	}
	if got, err := IsConstructibleAngleString("x"); err != nil || got != "unknown" {
		t.Errorf("is_constructible_angle(x) = %q, %v; want unknown", got, err)
	}
	data, err := ConstructibilityDegreeDataString("x")
	if err != nil || !strings.Contains(data, "constructible = unknown") || !strings.Contains(data, "route = undecided") {
		t.Errorf("constructibility_degree_data(x) = %q, %v; want an explicit unknown", data, err)
	}
	obs, err := ConstructibilityObstructionString("x")
	if err != nil || !strings.HasPrefix(obs, "undecided") {
		t.Errorf("constructibility_obstruction(x) = %q, %v; want undecided", obs, err)
	}
	// a point: false if some coordinate is certified false, else unknown if one is unknown
	for pt, want := range map[string]string{
		"[sqrt(2),1/2]": "true", "[cbrt(2),1]": "false", "[x,1]": "unknown", "[x,cbrt(2)]": "false",
	} {
		if got, err := IsConstructiblePointString(pt); err != nil || got != want {
			t.Errorf("is_constructible_point(%s) = %q, %v; want %s", pt, got, err, want)
		}
	}
}

// The obstruction command names the obstruction it certifies.
func TestPx7xqObstructionAndCertificateText(t *testing.T) {
	for expr, want := range map[string]string{
		"cuberoot(2)": "degree obstruction",
		"cos(pi/9)":   "degree obstruction",
		"pi":          "transcendence obstruction",
		"sqrt(2)":     "none",
	} {
		got, err := ConstructibilityObstructionString(expr)
		if err != nil || !strings.HasPrefix(got, want) {
			t.Errorf("constructibility_obstruction(%s) = %q, %v; want prefix %q", expr, got, err, want)
		}
	}
	// the degree-4 certificate names the resolvent cubic and the criterion
	res, err := decideConstructibleNumber("cuberoot(2)^3+2^(1/4)")
	if err != nil || res.Kind != "galois" || !strings.Contains(res.Reason, "resolvent cubic") {
		t.Errorf("degree-4 certificate = %+v, %v; want a resolvent-cubic certificate", res, err)
	}
	// the cyclotomic certificate names Gauss-Wantzel and the cyclotomic degree theorem
	res, err = decideConstructibleNumber("cos(2*pi/17)")
	if err != nil || !strings.Contains(res.Reason, "Gauss-Wantzel") || !strings.Contains(res.Reason, "VI Thm 3.1") {
		t.Errorf("cyclotomic certificate = %+v, %v; want Gauss-Wantzel and Lang VI Thm 3.1", res, err)
	}
	if res.Degree == nil || res.Degree.Int64() != 8 {
		t.Errorf("cos(2*pi/17) degree = %v, want 8", res.Degree)
	}
}

// Degree 4: constructible iff the Galois group is a 2-group, iff the resolvent cubic has a rational root.
func TestPx7xqQuarticGaloisCriterion(t *testing.T) {
	rows := []struct {
		name  string
		poly  []*big.Rat
		want  cvVerdict
		roots int // rational roots of the resolvent cubic
	}{
		{"x^4-2 (D4)", px7xqPoly(-2, 0, 0, 0, 1), cvTrue, 1},
		{"x^4+x^3+x^2+x+1 (C4, Q(zeta_5))", px7xqPoly(1, 1, 1, 1, 1), cvTrue, 1},
		{"x^4-10x^2+1 (V4, sqrt2+sqrt3)", px7xqPoly(1, 0, -10, 0, 1), cvTrue, 3},
		{"x^4+4x^2+2 (C4)", px7xqPoly(2, 0, 4, 0, 1), cvTrue, 1},
		{"x^4+x+1 (S4)", px7xqPoly(1, 1, 0, 0, 1), cvFalse, 0},
		{"x^4-x-1 (S4)", px7xqPoly(-1, -1, 0, 0, 1), cvFalse, 0},
		{"x^4+8x+12 (A4)", px7xqPoly(12, 8, 0, 0, 1), cvFalse, 0},
	}
	for _, r := range rows {
		two, n, cubic, err := cvQuarticTwoGroup(r.poly)
		if err != nil {
			t.Errorf("%s: %v", r.name, err)
			continue
		}
		if two != (r.want == cvTrue) || n != r.roots {
			t.Errorf("%s: twoGroup=%v rationalRoots=%d (cubic %s), want %v/%d", r.name, two, n, cvPolyString(cubic), r.want == cvTrue, r.roots)
		}
		if got := cvDecideMinPoly(r.poly); got.Verdict != r.want || got.Kind != "galois" {
			t.Errorf("%s: decision %v kind %s, want %v galois", r.name, got.Verdict, got.Kind, r.want)
		}
	}
	// the other degrees
	for _, r := range []struct {
		name string
		poly []*big.Rat
		want cvVerdict
	}{
		{"degree 1", px7xqPoly(-1, 1), cvTrue},
		{"x^2-2", px7xqPoly(-2, 0, 1), cvTrue},
		{"x^3-2", px7xqPoly(-2, 0, 0, 1), cvFalse},
		{"x^5-x-1", px7xqPoly(-1, -1, 0, 0, 0, 1), cvFalse},
		{"x^6-2", px7xqPoly(-2, 0, 0, 0, 0, 0, 1), cvFalse},
		{"x^8-2 (degree 8: undecided)", px7xqPoly(-2, 0, 0, 0, 0, 0, 0, 0, 1), cvUnknown},
	} {
		if got := cvDecideMinPoly(r.poly); got.Verdict != r.want {
			t.Errorf("%s: verdict %v, want %v (%s)", r.name, got.Verdict, r.want, got.Reason)
		}
	}
}

// The minimal polynomials are exact: right degree, vanishing at the value, and the conjugate
// factors that annihilating polynomials carry are discarded by the interval selection.
func TestPx7xqMinimalPolynomialEngine(t *testing.T) {
	rows := []struct {
		expr string
		val  float64
		deg  int
	}{
		{"sqrt(2)+cuberoot(3)", math.Sqrt2 + math.Cbrt(3), 6},
		{"cuberoot(2)+cuberoot(3)", math.Cbrt(2) + math.Cbrt(3), 9},
		{"sqrt(2)*cuberoot(3)", math.Sqrt2 * math.Cbrt(3), 6},
		{"sqrt(2)+sqrt(3)", math.Sqrt2 + math.Sqrt(3), 4},
		{"sqrt(2)-sqrt(3)", math.Sqrt2 - math.Sqrt(3), 4},
		{"1/(1+cuberoot(2))", 1 / (1 + math.Cbrt(2)), 3},
		{"cuberoot(1+sqrt(2))", math.Cbrt(1 + math.Sqrt2), 6},
		{"2^(3/4)", math.Pow(2, 0.75), 4},
		{"3^(-2/3)", math.Pow(3, -2.0/3), 3},
		{"4^(1/4)", math.Sqrt2, 2},
		{"8^(1/6)", math.Sqrt2, 2},
		{"cuberoot(8)", 2, 1},
		{"cos(2*pi/7)", math.Cos(2 * math.Pi / 7), 3},
		{"cos(pi/7)+sqrt(2)", math.Cos(math.Pi/7) + math.Sqrt2, 6},
		{"tan(pi/7)", math.Tan(math.Pi / 7), 6},
		{"sin(pi/9)", math.Sin(math.Pi / 9), 6},
		{"cos(2*pi/5)", math.Cos(2 * math.Pi / 5), 2},
		{"cos(pi/3)", 0.5, 1},
		{"cos(pi/2)", 0, 1},
		// annihilating polynomials with the value among several conjugate families
		{"cuberoot(2)-cuberoot(2)", 0, 1},
		{"cuberoot(2)+cuberoot(2)-2*cuberoot(2)", 0, 1},
		{"(cuberoot(2)+cuberoot(3))-(cuberoot(3)+cuberoot(2))", 0, 1},
	}
	for _, r := range rows {
		poly, err := cvExactMinimalPolynomial(r.expr)
		if err != nil {
			if strings.HasPrefix(r.expr, "(cuberoot(2)+cuberoot(3))-") && strings.Contains(err.Error(), "resource cap") {
				continue // degree 9 x 9 exceeds the engine's cap: it must decline, never guess
			}
			t.Errorf("%s: %v", r.expr, err)
			continue
		}
		if len(poly)-1 != r.deg {
			t.Errorf("%s: degree %d (%s), want %d", r.expr, len(poly)-1, cvPolyString(poly), r.deg)
		}
		var sum, scale float64
		for i := len(poly) - 1; i >= 0; i-- {
			c, _ := poly[i].Float64()
			sum = sum*r.val + c
			scale = scale*math.Abs(r.val) + math.Abs(c)
		}
		if math.Abs(sum) > 1e-9*math.Max(1, scale) {
			t.Errorf("%s: polynomial %s does not vanish at %v (residual %g)", r.expr, cvPolyString(poly), r.val, sum)
		}
	}
	// exact strings
	for expr, want := range map[string]string{
		"cbrt(2)":         "x^3 - 2",
		"cuberoot(2)^3":   "x - 2",
		"sqrt(2)+sqrt(3)": "x^4 - 10*x^2 + 1",
		"4^(1/4)":         "x^2 - 2",
		"1/2":             "x - 1/2",
	} {
		poly, err := cvExactMinimalPolynomial(expr)
		if err != nil || cvPolyString(poly) != want {
			t.Errorf("minimal polynomial of %s = %q, %v; want %q", expr, cvPolyString(poly), err, want)
		}
	}
}

// minimal_polynomial itself no longer prints a reducible x^q - c for a perfect power.
func TestPx7xqMinimalPolynomialStringIsMinimal(t *testing.T) {
	for expr, want := range map[string]string{
		"4^(1/4)":     "x^2 - 2",
		"8^(1/6)":     "x^2 - 2",
		"2^(3/4)":     "x^4 - 8",
		"sqrt(2)":     "x^2 - 2",
		"sqrt(8)":     "x^2 - 8",
		"cbrt(2)":     "x^3 - 2",
		"1/2":         "x - 1/2",
		"cuberoot(2)": "x^3 - 2",
	} {
		if got, err := MinimalPolynomialString(expr); err != nil || got != want {
			t.Errorf("minimal_polynomial(%s) = %q, %v; want %q", expr, got, err, want)
		}
	}
	// (-8)^(1/3): the principal root 1+i*sqrt(3) lies on a complex branch; x^3+8 is reducible, so
	// the command must decline rather than print it as "the" minimal polynomial.
	if got, err := MinimalPolynomialString("(-8)^(1/3)"); err == nil {
		t.Errorf("minimal_polynomial((-8)^(1/3)) = %q, want a decline (x^3+8 is reducible)", got)
	}
}

// algebraic_element_data reports the degree of the minimal polynomial it prints.
func TestPx7xqAlgebraicElementDataDegreeIsPolynomialDegree(t *testing.T) {
	for expr, want := range map[string][2]string{
		"sqrt(2)":             {"x^2 - 2", "2"},
		"cbrt(2)":             {"x^3 - 2", "3"},
		"cuberoot(2)":         {"x^3 - 2", "3"},
		"4^(1/4)":             {"x^2 - 2", "2"}, // not x^4 - 4
		"sqrt(2)+cuberoot(3)": {"x^6 - 6*x^4 - 6*x^3 + 12*x^2 - 36*x + 1", "6"},
		"cuberoot(2)^3":       {"x - 2", "1"},
		"1/2":                 {"x - 1/2", "1"},
	} {
		got, err := AlgebraicElementDataString(expr)
		if err != nil || !strings.Contains(got, "minimal_polynomial = "+want[0]) || !strings.Contains(got, "degree = "+want[1]) {
			t.Errorf("algebraic_element_data(%s) = %q, %v; want minimal_polynomial = %s, degree = %s", expr, got, err, want[0], want[1])
		}
	}
	if got, err := AlgebraicElementDataString("pi"); err == nil {
		t.Errorf("algebraic_element_data(pi) = %q, want an error (pi is not algebraic)", got)
	}
}

// generated_field_basis has [Q(alpha):Q] elements, never a guessed degree.
func TestPx7xqGeneratedFieldBasis(t *testing.T) {
	rows := map[string]string{
		"cbrt(2)":                "[1, alpha, alpha^2]",
		"sqrt(2)":                "[1, alpha]",
		"2^(1/4)":                "[1, alpha, alpha^2, alpha^3]",
		"4^(1/4)":                "[1, alpha]",
		"1/2":                    "[1]",
		"[cbrt(2)]":              "[1, alpha, alpha^2]",
		"[sqrt(2), sqrt(3)]":     "[1, alpha, alpha^2, alpha^3]",
		"[sqrt(2), cuberoot(3)]": "[1, alpha, alpha^2, alpha^3, alpha^4, alpha^5]",
	}
	for gens, want := range rows {
		if got, err := GeneratedFieldBasisString(gens); err != nil || got != want {
			t.Errorf("generated_field_basis(%s) = %q, %v; want %s", gens, got, err, want)
		}
	}
	// not certified: Q(sqrt2, sqrt8) = Q(sqrt2) has degree 2, below the product 4 of the degrees, and
	// the probe finds no primitive element of degree 4; an unsupported generator is not a number
	for _, gens := range []string{"[sqrt(2), sqrt(8)]", "x", "pi"} {
		if got, err := GeneratedFieldBasisString(gens); err == nil {
			t.Errorf("generated_field_basis(%s) = %q, want an error (degree not certified)", gens, got)
		}
	}
}

// The angle, the polygon and the number agree for every n (Gauss-Wantzel), and for every multiple
// 2*pi*k/n the verdict depends on n/gcd(k, n) only.
func TestPx7xqAnglePolygonNumberAgree(t *testing.T) {
	polygonVerdict := func(n int) string {
		s, err := ConstructibleNgonString(fmt.Sprint(n))
		if err != nil {
			t.Fatalf("polygon(%d): %v", n, err)
		}
		return strings.Fields(s)[0]
	}
	for n := 3; n <= 130; n++ {
		want := polygonVerdict(n)
		angle, err := IsConstructibleAngleString(fmt.Sprintf("2*pi/%d", n))
		if err != nil || angle != want {
			t.Errorf("is_constructible_angle(2*pi/%d) = %q, %v; polygon says %s", n, angle, err, want)
		}
		if got := px7xqNumber(t, fmt.Sprintf("cos(2*pi/%d)", n)); got != want {
			t.Errorf("is_constructible_number(cos(2*pi/%d)) = %q; polygon says %s", n, got, want)
		}
		if got := px7xqNumber(t, fmt.Sprintf("sin(2*pi/%d)", n)); got != want {
			t.Errorf("is_constructible_number(sin(2*pi/%d)) = %q; polygon says %s", n, got, want)
		}
	}
	gcd := func(a, b int) int {
		for b != 0 {
			a, b = b, a%b
		}
		return a
	}
	for n := 3; n <= 40; n++ {
		for k := 1; k < n; k++ {
			red := n / gcd(k, n)
			want := "true"
			if red >= 3 {
				want = polygonVerdict(red)
			}
			if got := px7xqNumber(t, fmt.Sprintf("cos(2*pi*%d/%d)", k, n)); got != want {
				t.Errorf("cos(2*pi*%d/%d) = %q, want %s (reduced index %d)", k, n, got, want, red)
			}
		}
	}
	// the angle itself: 60 degrees yes, trisected 60 degrees no, 1 radian no
	for angle, want := range map[string]string{"pi/3": "true", "pi/5": "true", "pi/9": "false", "pi/7": "false", "1": "false"} {
		if got, err := IsConstructibleAngleString(angle); err != nil || got != want {
			t.Errorf("is_constructible_angle(%s) = %q, %v; want %s", angle, got, err, want)
		}
	}
}

// An undefined expression is an error of the input, not a verdict.
func TestPx7xqUndefinedExpressionsAreErrors(t *testing.T) {
	for _, expr := range []string{"1/(sqrt(2)-sqrt(2))", "1/(cuberoot(2)*cuberoot(4)-2)", "tan(pi/2)", "1/0", "0^(-1)", "1/(1-1)", "", "sqrt("} {
		if got, err := IsConstructibleNumberString(expr); err == nil {
			t.Errorf("is_constructible_number(%q) = %q, want an error", expr, got)
		}
	}
}

// The decision is over Q: another base field is refused instead of silently ignored.
func TestPx7xqBaseField(t *testing.T) {
	if got, err := IsConstructibleNumberString("sqrt(2)", "Q"); err != nil || got != "true" {
		t.Errorf("is_constructible_number(sqrt(2), Q) = %q, %v; want true", got, err)
	}
	if got, err := IsConstructibleNumberString("sqrt(2)", "GF(5)"); err == nil {
		t.Errorf("is_constructible_number(sqrt(2), GF(5)) = %q, want an error", got)
	}
	if got, err := AlgebraicElementDataString("sqrt(2)", "GF(5)"); err == nil {
		t.Errorf("algebraic_element_data(sqrt(2), GF(5)) = %q, want an error (the degree is over Q)", got)
	}
	if got, err := AlgebraicElementDataString("sqrt(2)", "Q"); err != nil || !strings.Contains(got, "degree = 2") {
		t.Errorf("algebraic_element_data(sqrt(2), Q) = %q, %v", got, err)
	}
}

// Rigorous enclosures: they contain the true value and are narrow.
func TestPx7xqIntervalArithmetic(t *testing.T) {
	contains := func(iv cvIv, x float64, slack float64) bool {
		lo, _ := iv.lo.Float64()
		hi, _ := iv.hi.Float64()
		return lo-slack <= x && x <= hi+slack
	}
	narrow := func(iv cvIv, bits uint) bool {
		w := new(big.Rat).Sub(iv.hi, iv.lo)
		return w.Cmp(new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), bits))) < 0
	}
	pi := cvPiIv(96)
	if !contains(pi, math.Pi, 1e-15) || !narrow(pi, 90) {
		t.Errorf("cvPiIv(96) = [%s, %s]", pi.lo.FloatString(30), pi.hi.FloatString(30))
	}
	for _, r := range []*big.Rat{
		big.NewRat(0, 1), big.NewRat(1, 7), big.NewRat(1, 3), big.NewRat(1, 2), big.NewRat(2, 3), big.NewRat(1, 1),
		big.NewRat(5, 4), big.NewRat(-1, 5), big.NewRat(13, 6), big.NewRat(100, 7), big.NewRat(-9, 2),
	} {
		f, _ := r.Float64()
		iv := cvCosPiIv(r, 96)
		if !contains(iv, math.Cos(f*math.Pi), 1e-12) || !narrow(iv, 85) {
			t.Errorf("cvCosPiIv(%s) = [%s, %s], cos = %v", r.RatString(), iv.lo.FloatString(30), iv.hi.FloatString(30), math.Cos(f*math.Pi))
		}
	}
	// a sweep through every reduction branch (cos series, sin series, sign flips, periods)
	for num := int64(-60); num <= 60; num++ {
		r := big.NewRat(num, 12)
		f, _ := r.Float64()
		iv := cvCosPiIv(r, 128)
		if !contains(iv, math.Cos(f*math.Pi), 1e-12) || !narrow(iv, 115) {
			t.Errorf("cvCosPiIv(%s) = [%s, %s], cos = %v", r.RatString(), iv.lo.FloatString(30), iv.hi.FloatString(30), math.Cos(f*math.Pi))
		}
	}
	root, err := cvIvRoot(cvIvPoint(big.NewRat(2, 1)), 3, 80)
	if err != nil || !contains(root, math.Cbrt(2), 1e-15) || !narrow(root, 75) {
		t.Errorf("cvIvRoot(2, 3) = %v, %v", root, err)
	}
	if _, err := cvIvRoot(cvIv{lo: big.NewRat(-1, 1), hi: big.NewRat(1, 1)}, 2, 64); err == nil {
		t.Errorf("cvIvRoot of an interval straddling 0 must ask for more precision, not answer")
	}
	// a reducible annihilating polynomial: the enclosure of the VALUE selects the factor
	three, err := cvRoot(cvRationalAlg(big.NewRat(3, 1)), 2)
	if err != nil {
		t.Fatal(err)
	}
	two, err := cvRoot(cvRationalAlg(big.NewRat(2, 1)), 2)
	if err != nil {
		t.Fatal(err)
	}
	annih := cvPolyFromPowerSums(cvPowerSums(px7xqPoly(6, 0, -5, 0, 1), 4), 4) // (x^2-2)(x^2-3) = x^4-5x^2+6
	if len(annih) != 5 {
		t.Fatalf("annihilating polynomial has degree %d", len(annih)-1)
	}
	for _, c := range []struct {
		alg  *cvAlg
		want string
	}{{three, "x^2 - 3"}, {two, "x^2 - 2"}} {
		got, err := cvSelectFactor(annih, c.alg.eval)
		if err != nil || cvPolyString(got) != c.want {
			t.Errorf("cvSelectFactor selected %q, %v; want %s", cvPolyString(got), err, c.want)
		}
	}
}

// Pure radicals of ANY index are decided by Capelli's theorem when the engine's degree cap is
// exceeded, and the two agree wherever both apply.
func TestPx7xqPureRadicalCapelli(t *testing.T) {
	rows := []struct {
		expr    string
		verdict cvVerdict
		deg     int64
	}{
		{"2^(1/37)", cvFalse, 37},
		{"2^(5/37)", cvFalse, 37},
		{"2^(1/74)", cvFalse, 74},
		{"137438953472^(1/37)", cvTrue, 1}, // 2^37
		{"1^(1/37)", cvTrue, 1},
		{"(1/4)^(1/37)", cvFalse, 37},
		{"4^(1/74)", cvFalse, 37}, // = 2^(1/37)
		{"root(2,41)", cvFalse, 41},
		{"3^(1/38)", cvFalse, 38},
	}
	for _, r := range rows {
		res, err := decideConstructibleNumber(r.expr)
		if err != nil || res.Verdict != r.verdict || res.Degree == nil || res.Degree.Int64() != r.deg {
			t.Errorf("%s: %+v, %v; want %v with degree %d", r.expr, res, err, r.verdict, r.deg)
		}
	}
	for _, a := range []string{"2", "3", "4", "8", "9", "12", "16", "27", "36", "64", "81", "128", "625", "1/4", "8/27", "16/81"} {
		for q := 2; q <= 12; q++ {
			expr := fmt.Sprintf("(%s)^(1/%d)", a, q)
			node, err := parseStandaloneExpr(expr)
			if err != nil {
				t.Fatal(err)
			}
			cap, ok := cvPureRadical(node)
			if !ok {
				t.Errorf("%s: not recognized as a pure radical", expr)
				continue
			}
			poly, err := cvExactMinimalPolynomial(expr)
			if err != nil {
				t.Errorf("%s: engine: %v", expr, err)
				continue
			}
			if int64(len(poly)-1) != cap.Degree.Int64() {
				t.Errorf("%s: engine degree %d (%s) disagrees with Capelli degree %s", expr, len(poly)-1, cvPolyString(poly), cap.Degree)
			}
		}
	}
}

// Complex literals and Gaussian-rational denominators.
func TestPx7xqGaussianRationals(t *testing.T) {
	for expr, want := range map[string]string{"i": "true", "2+3*i": "true", "1/(1+i)": "true", "sqrt(i)": "true"} {
		if got, err := IsConstructibleNumberString(expr); err != nil || got != want {
			t.Errorf("is_constructible_number(%s) = %q, %v; want %s", expr, got, err, want)
		}
	}
	if got, err := IsConstructibleNumberString("1/(i-i)"); err == nil {
		t.Errorf("is_constructible_number(1/(i-i)) = %q, want an error (division by zero)", got)
	}
}

// Differential test of the engine: random radical expressions, the exact minimal polynomial must
// vanish at the independently computed float value, have degree at most the product of the atoms'
// degrees, and a wrong factor selection (a conjugate family) would show as a large residual.
func TestPx7xqRandomExpressionsVanishAtTheirValue(t *testing.T) {
	type atom struct {
		text string
		val  float64
		deg  int
	}
	atoms := []atom{
		{"sqrt(2)", math.Sqrt2, 2}, {"sqrt(3)", math.Sqrt(3), 2}, {"cuberoot(2)", math.Cbrt(2), 3},
		{"cuberoot(3)", math.Cbrt(3), 3}, {"2^(1/4)", math.Pow(2, 0.25), 4}, {"5^(1/3)", math.Cbrt(5), 3},
		{"cos(2*pi/7)", math.Cos(2 * math.Pi / 7), 3}, {"cos(pi/5)", math.Cos(math.Pi / 5), 2},
		{"3", 3, 1}, {"1/2", 0.5, 1}, {"2", 2, 1},
	}
	rng := rand.New(rand.NewSource(20261007))
	var gen func(depth int) (string, float64)
	gen = func(depth int) (string, float64) {
		if depth == 0 || rng.Intn(4) == 0 {
			a := atoms[rng.Intn(len(atoms))]
			return a.text, a.val
		}
		ls, lv := gen(depth - 1)
		rs, rv := gen(depth - 1)
		switch rng.Intn(5) {
		case 0:
			return "(" + ls + ")+(" + rs + ")", lv + rv
		case 1:
			return "(" + ls + ")-(" + rs + ")", lv - rv
		case 2:
			return "(" + ls + ")*(" + rs + ")", lv * rv
		case 3:
			if math.Abs(rv) < 1e-3 {
				return ls, lv
			}
			return "(" + ls + ")/(" + rs + ")", lv / rv
		default:
			if lv <= 0.1 {
				return ls, lv
			}
			return "sqrt(" + ls + ")", math.Sqrt(lv)
		}
	}
	ok, declined := 0, 0
	for i := 0; i < 200; i++ {
		expr, val := gen(2)
		poly, err := cvExactMinimalPolynomial(expr)
		if err != nil {
			declined++
			continue
		}
		ok++
		var sum, scale float64
		for j := len(poly) - 1; j >= 0; j-- {
			c, _ := poly[j].Float64()
			sum = sum*val + c
			scale = scale*math.Abs(val) + math.Abs(c)
		}
		if math.Abs(sum) > 1e-8*math.Max(1, scale) {
			t.Errorf("%s: polynomial %s does not vanish at %v (residual %g)", expr, cvPolyString(poly), val, sum)
		}
		// the polynomial must be irreducible: a second factorization finds a single factor
		fs, err := cvFactorQ(poly)
		if err != nil || len(fs) != 1 || len(fs[0]) != len(poly) {
			t.Errorf("%s: %s is not certified irreducible (%v)", expr, cvPolyString(poly), err)
		}
	}
	t.Logf("%d random expressions decided exactly, %d declined (degree cap)", ok, declined)
	if ok < 120 {
		t.Errorf("only %d of 200 random expressions were decided (%d declined)", ok, declined)
	}
}
