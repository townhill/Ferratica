package polynomial

import (
	"math"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Residues and pole data at points that are not rational numbers (Ferratica-pidcf,
// Ferratica-utlly; report_sunday.md sections 1 and 2). The expected values were computed
// independently with sympy.residue and, where sympy is wrong (tanh at i*pi/2, coth at i*pi), by
// mpmath contour integration.

func TestResidueAtAlgebraicPoints_pidcf(t *testing.T) {
	for _, tc := range []struct{ expr, variable, point, want string }{
		// The rows of the report.
		{"1/(z^2+1)", "z", "i", "(-1/2)*i"},
		{"1/(z^2+1)", "z", "-i", "(1/2)*i"},
		{"1/(z^2+4)", "z", "2*i", "(-1/4)*i"},
		{"z/(z^2+1)", "z", "i", "1/2"},
		{"1/(z^2+1)^2", "z", "i", "(-1/4)*i"},
		{"z^2/(z^2+1)^2", "z", "i", "(-1/4)*i"},
		{"1/(z^2-2*z+2)", "z", "1+i", "(-1/2)*i"},
		{"1/(z^2-2)", "z", "sqrt(2)", "1 / (2*sqrt(2))"},
		{"1/(z^2+z+1)", "z", "(-1+sqrt(-3))/2", "1/sqrt(-3)"},
		{"1/(z^3-1)", "z", "exp(2*pi*i/3)", "(sqrt(3)*i - 1) / 6"},
		{"1/(z^4+1)", "z", "exp(i*pi/4)", "(-i - 1) / (4*sqrt(2))"},
		// The same family.
		{"1/(z^2+1)^3", "z", "-i", "(3/16)*i"},
		{"z^3/(z^2+9)^2", "z", "3*i", "1/2"},
		{"1/(z^4+4)", "z", "1+i", "(-1/16)*i - (1/16)"},
		{"(z+1)/(z^2-3)^2", "z", "-sqrt(3)", "(1/36)*sqrt(3)"},
		{"1/((z^2-2)*(z^2-3))", "z", "sqrt(3)", "1 / (2*sqrt(3))"},
		{"1/(z^2-2*sqrt(2)*z+1)", "z", "sqrt(2)+1", "1/2"},
		{"1/(z^2+2*z+3)", "z", "-1+i*sqrt(2)", "-i / (2*sqrt(2))"},
		{"1/(z^6+1)", "z", "exp(i*pi/6)", "(-i - sqrt(3)) / 12"},
		{"1/(z^12-1)", "z", "exp(i*pi/6)", "(i + sqrt(3)) / 24"},
		{"1/(z^3+8)", "z", "1+i*sqrt(3)", "(-sqrt(3)*i - 1) / 24"},
		{"1/(z^2+a^2)", "z", "i*a", "-i / (2*a)"},
		{"1/(z^2+pi^2)", "z", "i*pi", "-i / (2*pi)"},
		{"1/(z^2-a)", "z", "sqrt(a)", "1 / (2*sqrt(a))"},
		{"1/(z^3-2)", "z", "2^(1/3)", "1/(3*cbrt(2)^2)"},
		{"1/(z-sqrt(-4))", "z", "2*i", "1"},
		{"1/((z-i)*(z-sqrt(-1)))", "z", "i", "0"},
		{"1/(z*(z-i)^2)", "z", "i", "1"},
		{"(z^2+1)/(z-i)^2", "z", "i", "2*i"},
		// Not a pole: a true zero residue.
		{"1/(z^2-2)", "z", "sqrt(3)", "0"},
		{"1/(z^2+1)", "z", "1+i", "0"},
		{"z/(z^2+a^2)^2", "z", "-i*a", "0"},
		// Controls of the report.
		{"1/(z-i)", "z", "i", "1"},
		{"1/(z-1-i)", "z", "1+i", "1"},
		{"1/(z-pi)", "z", "pi", "1"},
		{"1/(z^2-a^2)", "z", "a", "1 / (2*a)"},
		{"1/(z^2-1)", "z", "-1", "-1/2"},
		{"1/z", "z", "1", "0"},
		{"1/(1+z^2)", "z", "2", "0"},
	} {
		got, err := ResidueString(tc.expr, tc.variable, tc.point)
		if err != nil || got != tc.want {
			t.Errorf("residue(%s, %s, %s) = %q, %v; want %q", tc.expr, tc.variable, tc.point, got, err, tc.want)
		}
	}
}

func TestResidueAtCircularAndExponentialPoles_utlly(t *testing.T) {
	for _, tc := range []struct{ expr, point, want string }{
		{"1/(exp(z)-1)", "2*pi*i", "1"},
		{"1/(exp(z)-1)", "0", "1"},
		{"1/(exp(z)+1)", "i*pi", "-1"},
		{"1/(exp(2*z)-1)", "i*pi", "1/2"},
		{"1/(exp(3*z)-1)", "2*i*pi/3", "1/3"},
		{"z/(exp(z)-1)", "2*pi*i", "2*i*pi"},
		{"1/(exp(z)-1)^2", "2*pi*i", "-1"},
		{"tan(z)", "pi/2", "-1"},
		{"tan(z)", "pi", "0"},
		{"tan(z)", "3*pi/2", "-1"},
		{"tan(z)", "-pi/2", "-1"},
		{"cot(z)", "0", "1"},
		{"cot(z)", "pi/2", "0"},
		{"cot(z)", "pi", "1"},
		{"cot(z)", "3*pi/2", "0"},
		{"sec(z)", "pi/2", "-1"},
		{"sec(z)", "pi", "0"},
		{"sec(z)", "3*pi/2", "1"},
		{"csc(z)", "pi/2", "0"},
		{"csc(z)", "pi", "-1"},
		{"csc(z)", "3*pi/2", "0"},
		{"1/cos(z)", "pi/2", "-1"},
		{"1/cos(z)", "3*pi/2", "1"},
		{"1/sin(z)", "pi", "-1"},
		{"1/sin(z)", "pi/2", "0"},
		{"1/sin(z)", "3*pi/2", "0"},
		{"sin(z)/cos(z)", "-pi/2", "-1"},
		{"tan(2*z)", "pi/4", "-1/2"},
		{"tan(pi*z)", "1/2", "(-1)/pi"},
		{"cot(pi*z)", "3", "1 / pi"},
		{"tan(z)^2", "pi/2", "0"},
		{"z*tan(z)", "pi/2", "(-1/2)*pi"},
		{"z/sin(z)^2", "pi", "1"},
		{"sec(z)/(z-pi/2)^2", "pi/2", "-1/6"},
		{"tan(z)*cos(z-pi/2)", "pi/2", "-1"},
		{"1/(sin(z)-1/2)", "pi/6", "2 / sqrt(3)"},
		{"1/(cos(z)-1/2)", "pi/3", "(-2)/sqrt(3)"},
		{"1/(tan(z)-1)", "pi/4", "1/2"},
		{"tanh(z)", "i*pi/2", "1"},
		{"coth(z)", "i*pi", "1"},
		{"1/sinh(z)", "i*pi", "-1"},
		{"gamma(z)", "0", "1"},
		{"gamma(z)", "-1", "-1"},
		{"gamma(z)", "-2", "1/2"},
		{"gamma(z)", "-5", "-1/120"},
		{"gamma(2*z)", "-1/2", "-1/2"},
	} {
		got, err := ResidueString(tc.expr, "z", tc.point)
		if err != nil || got != tc.want {
			t.Errorf("residue(%s, z, %s) = %q, %v; want %q", tc.expr, tc.point, got, err, tc.want)
		}
	}
}

func TestPoleOrderAndSingularityTypeAwayFromRationalPoints_pidcf(t *testing.T) {
	for _, tc := range []struct{ expr, point, order, kind string }{
		{"1/(z^2+1)", "i", "1", "pole of order 1"},
		{"1/(z^2+1)", "-i", "1", "pole of order 1"},
		{"1/(z^2+1)^3", "-i", "3", "pole of order 3"},
		{"1/(z^2-2)^3", "sqrt(2)", "3", "pole of order 3"},
		{"1/(z^3-1)", "exp(2*pi*i/3)", "1", "pole of order 1"},
		{"1/((z-i)*(z-sqrt(-1)))", "i", "2", "pole of order 2"},
		{"tan(z)", "pi/2", "1", "pole of order 1"},
		{"1/cos(z)", "pi/2", "1", "pole of order 1"},
		{"1/(1-cos(z))", "2*pi", "2", "pole of order 2"},
		{"1/(exp(z)-1)", "2*pi*i", "1", "pole of order 1"},
		{"gamma(z)", "-3", "1", "pole of order 1"},
		{"(z^2+1)/(z-i)", "i", "0", "removable"},
		{"sin(z)/(z-pi)", "pi", "0", "removable"},
		{"1/(z^2+1)", "2", "0", "analytic"},
		{"tan(z)", "pi", "0", "analytic"},
	} {
		order, err := PoleOrderString(tc.expr, "z", tc.point)
		if err != nil || order != tc.order {
			t.Errorf("pole_order(%s, z, %s) = %q, %v; want %q", tc.expr, tc.point, order, err, tc.order)
		}
		kind, err := SingularityTypeString(tc.expr, "z", tc.point)
		if err != nil || kind != tc.kind {
			t.Errorf("singularity_type(%s, z, %s) = %q, %v; want %q", tc.expr, tc.point, kind, err, tc.kind)
		}
	}
}

func TestSeriesAtPolesAwayFromRationalPoints_pidcf(t *testing.T) {
	for _, tc := range []struct{ expr, variable, point, order, want string }{
		// The rows of the report (section 2).
		{"1/(z^2-2)", "z", "sqrt(2)", "2", "(1/2)/sqrt(2)/((z-sqrt(2))) - 1/8 + (1/16)/sqrt(2)*(z-sqrt(2)) - 1/64*(z-sqrt(2))^2"},
		{"1/(z^2+1)", "z", "i", "2", "-((1/2)*i)/((z-i)) + 1/4 + ((1/8)*i)*(z-i) - 1/16*(z-i)^2"},
		{"1/(exp(x)-1)", "x", "2*pi*i", "1", "1/((x-((2*pi)*i))) - 1/2 + 1/12*(x-((2*pi)*i))"},
		{"1/cos(x)", "x", "pi/2", "2", "-1/((x-((1/2)*pi))) - 1/6*(x-((1/2)*pi))"},
		{"1/(x^2+1)", "x", "oo", "3", "1/x^2"},
		// The same family.
		{"1/(x^2+1)", "x", "-oo", "5", "1/x^2 - 1/x^4"},
		{"x^3/(x-1)", "x", "oo", "2", "x^2 + x + 1 + 1/x + 1/x^2"},
		{"sec(x)", "x", "pi/2", "0", "-1/((x-((1/2)*pi)))"},
		{"tan(x)", "x", "pi/2", "2", "-1/((x-((1/2)*pi))) + 1/3*(x-((1/2)*pi))"},
		{"1/sin(x)", "x", "pi", "2", "-1/((x-pi)) - 1/6*(x-pi)"},
		{"cot(x)", "x", "pi", "2", "1/((x-pi)) - 1/3*(x-pi)"},
		{"csc(x)", "x", "pi", "3", "-1/((x-pi)) - 1/6*(x-pi) - 7/360*(x-pi)^3"},
		{"sec(x)", "x", "3*pi/2", "3", "1/((x-((3/2)*pi))) + 1/6*(x-((3/2)*pi)) + 7/360*((x-((3/2)*pi)))^3"},
		{"tan(x)", "x", "3*pi/2", "3", "-1/((x-((3/2)*pi))) + 1/3*(x-((3/2)*pi)) + 1/45*((x-((3/2)*pi)))^3"},
		{"1/sin(x)^2", "x", "pi", "2", "1/(x-pi)^2 + 1/3 + 1/15*(x-pi)^2"},
		{"1/(exp(x)+1)", "x", "i*pi", "2", "-1/((x-((pi)*i))) + 1/2 - 1/12*(x-((pi)*i))"},
		{"tanh(x)", "x", "i*pi/2", "2", "1/((x-(((1/2)*pi)*i))) + 1/3*(x-(((1/2)*pi)*i))"},
		{"sec(x)/(x-pi/2)^2", "x", "pi/2", "1", "-1/((x-((1/2)*pi)))^3 - 1/6/((x-((1/2)*pi))) - 7/360*(x-((1/2)*pi))"},
		{"cos(x)", "x", "pi", "3", "-1 + 1/2*(x-pi)^2"},
		// Control of the report.
		{"1/(1-x)", "x", "1", "2", "-1/((x-1))"},
	} {
		got, err := SeriesString(tc.expr, tc.variable, tc.point, tc.order)
		if err != nil || got != tc.want {
			t.Errorf("series(%s, %s, %s, %s) = %q, %v; want %q", tc.expr, tc.variable, tc.point, tc.order, got, err, tc.want)
		}
	}
	// gamma at its poles: the principal part is exact, the rest is in Digamma and PolyGamma at 1.
	for point, prefix := range map[string]string{"0": "1/x + Digamma(1)", "-1": "-1/((x-(-1))) - Digamma(1) - 1", "-2": "1/2/((x-(-2))) + (1/2)*Digamma(1) + 3/4"} {
		got, err := SeriesString("gamma(x)", "x", point, "1")
		if err != nil || !strings.HasPrefix(got, prefix) {
			t.Errorf("series(gamma(x), x, %s, 1) = %q, %v; want the prefix %q", point, got, err, prefix)
		}
	}
}

// Whatever the route, a result never holds a quotient by an exact zero, a function at a pole, or
// the symbol oo.
func TestSeriesAndResidueNeverDivideByZero_pidcf(t *testing.T) {
	type request struct{ expr, variable, point string }
	requests := []request{
		{"1/(z^2-2)", "z", "sqrt(2)"}, {"1/(z^2+1)", "z", "i"}, {"1/(exp(x)-1)", "x", "2*pi*i"},
		{"1/cos(x)", "x", "pi/2"}, {"gamma(x)", "x", "0"}, {"1/(x^2+1)", "x", "oo"},
		{"exp(1/x)", "x", "oo"}, {"1/(z^5-1)", "z", "exp(2*i*pi/5)"}, {"1/cos(x)", "x", "pi/8"},
		{"1/(cos(x)-cos(pi/8))", "x", "pi/8"}, {"tan(x)", "x", "5*pi/2"}, {"exp(z)/(z^2+1)", "z", "i"},
		{"1/(z^2-sqrt(2)-2^(1/3))", "z", "0"}, {"gamma(x)", "x", "-4"}, {"zeta(x)", "x", "1"},
	}
	for _, r := range requests {
		for _, order := range []string{"0", "2"} {
			out, err := SeriesString(r.expr, r.variable, r.point, order)
			if err != nil {
				continue // a decline is acceptable
			}
			if strings.Contains(out, "oo") || laurentGuardText(out) != nil || strings.Contains(out, "/0") {
				t.Errorf("series(%s, %s, %s, %s) = %q holds an undefined coefficient", r.expr, r.variable, r.point, order, out)
			}
		}
		if out, err := ResidueString(r.expr, r.variable, r.point); err == nil && laurentGuardText(out) != nil {
			t.Errorf("residue(%s, %s, %s) = %q is undefined", r.expr, r.variable, r.point, out)
		}
	}
}

// A zero test that cannot be decided exactly is a decline, never "nonzero".
func TestLaurentDeclinesUndecidedZeroTests_pidcf(t *testing.T) {
	for _, tc := range []struct{ expr, point string }{
		{"1/(z^5-1)", "exp(2*i*pi/5)"},     // a root of unity outside the multiquadratic fields
		{"1/(z*(z-pi-e))", "0"},            // pi and e are not known to be independent
		{"1/(z*(z-log(2)-log(3)))", "0"},   // two transcendental numbers
		{"1/(z*(z-sqrt(2)-2^(1/3)))", "0"}, // radicals of different index
		{"1/(z*(z-gamma(1/3)))", "0"},      // an opaque constant
		{"1/(z^2-a^2-1)", "sqrt(a^2+1)"},   // a radicand of even degree
		{"1/z", "oo"},                      // not a finite point
		{"1/(z^2+1)", "-oo"},
	} {
		if out, err := ResidueString(tc.expr, "z", tc.point); err == nil {
			t.Errorf("residue(%s, z, %s) = %q, want a decline", tc.expr, tc.point, out)
		}
		if out, err := PoleOrderString(tc.expr, "z", tc.point); err == nil {
			t.Errorf("pole_order(%s, z, %s) = %q, want a decline", tc.expr, tc.point, out)
		}
	}
	if out, err := SeriesString("exp(1/x)", "x", "oo", "3"); err == nil {
		t.Errorf("series(exp(1/x), x, oo, 3) = %q, want a decline", out)
	}
}

// Formally nonzero elements that ARE certified keep their answers.
func TestLaurentCertifiedConstants_pidcf(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"1/(z*(z-log(2)))", "(-1)/log(2)"},
		{"1/(z*(z-exp(a)))", "(-1)/exp(a)"},
		{"1/(z*(z-sqrt(a)))", "(-1)/sqrt(a)"},
		{"1/(z*(z-cos(1)))", "-sec(1)"},
		{"1/(z*(z-log(a)-pi))", "(-1)/(pi + log(a))"},
		{"1/(z*(z-sqrt(2)-sqrt(3)-sqrt(6)))", "(-1)/((sqrt(3) + 1)*sqrt(2) + sqrt(3))"},
	} {
		got, err := ResidueString(tc.expr, "z", "0")
		if err != nil || got != tc.want {
			t.Errorf("residue(%s, z, 0) = %q, %v; want %q", tc.expr, got, err, tc.want)
		}
	}
}

func TestSquareClassesIndependent_pidcf(t *testing.T) {
	rats := func(values ...int64) []*big.Rat {
		out := make([]*big.Rat, len(values))
		for i, v := range values {
			out[i] = big.NewRat(v, 1)
		}
		return out
	}
	for _, tc := range []struct {
		ds   []*big.Rat
		want bool
	}{
		{rats(2), true}, {rats(-1), true}, {rats(-1, 2, 3), true}, {rats(2, 3, 5, 7), true},
		{rats(6, 10, 15), false}, // 6*10*15 = 30^2
		{rats(2, 3, 6), false}, {rats(-1, -4), false}, {rats(2, 8), false}, {rats(4), false},
		{rats(-1, 3, -3), false}, {rats(6, 10), true}, {rats(2, 6, 10), true}, {rats(2, 6, 10, 15), false}, {rats(2, 3, 6, 5), false},
		{[]*big.Rat{big.NewRat(1, 2), big.NewRat(2, 1)}, false}, {[]*big.Rat{big.NewRat(3, 2), big.NewRat(1, 2)}, true},
	} {
		if got := squareClassesIndependent(tc.ds); got != tc.want {
			t.Errorf("squareClassesIndependent(%v) = %v, want %v", tc.ds, got, tc.want)
		}
	}
}

func TestPureRadicalIsIrreducible_pidcf(t *testing.T) {
	for _, tc := range []struct {
		n    int
		a    *big.Rat
		want bool
	}{
		{3, big.NewRat(2, 1), true}, {3, big.NewRat(8, 1), false}, {3, big.NewRat(-8, 27), false},
		{4, big.NewRat(2, 1), true}, {4, big.NewRat(4, 1), false}, {4, big.NewRat(-4, 1), false}, // X^4+4 factors
		{4, big.NewRat(-64, 1), false}, {4, big.NewRat(-1, 1), true}, {6, big.NewRat(8, 1), false},
		{6, big.NewRat(9, 1), false}, {6, big.NewRat(12, 1), true}, {2, big.NewRat(-1, 1), true},
		{5, big.NewRat(32, 243), false},
	} {
		if got := pureRadicalIsIrreducible(tc.n, tc.a); got != tc.want {
			t.Errorf("pureRadicalIsIrreducible(%d, %s) = %v, want %v", tc.n, tc.a.RatString(), got, tc.want)
		}
	}
}

// The radical values of cos and sin at multiples of pi/12 against math.Cos and math.Sin (a test
// oracle only).
func TestExactTrigAtTwelfths_pidcf(t *testing.T) {
	for k := int64(-30); k <= 30; k++ {
		r := big.NewRat(k, 12)
		angle := float64(k) * math.Pi / 12
		for name, reference := range map[string]float64{"cos": math.Cos(angle), "sin": math.Sin(angle)} {
			var value ast.Expr
			var ok bool
			if name == "cos" {
				value, ok = exactCosPiMultiple(r)
			} else {
				value, ok = exactSinPiMultiple(r)
			}
			if !ok {
				t.Fatalf("%s(%s*pi) has no exact value", name, r.RatString())
			}
			ev, err := NewAnswerEvaluator(ast.Format(value), "")
			if err != nil {
				t.Fatalf("%s(%s*pi) = %s: %v", name, r.RatString(), ast.Format(value), err)
			}
			got, _ := ev.Eval(nil).Re.Float64()
			if math.Abs(got-reference) > 1e-12 {
				t.Errorf("%s(%s*pi) = %s = %g, want %g", name, r.RatString(), ast.Format(value), got, reference)
			}
		}
	}
	if _, ok := exactCosPiMultiple(big.NewRat(1, 5)); ok {
		t.Errorf("cos(pi/5) is not in a multiquadratic field and must not be rewritten")
	}
	if _, ok := exactTrigAtPiMultiple("tan", big.NewRat(1, 2)); ok {
		t.Errorf("tan(pi/2) is a pole and has no value")
	}
}

func TestSquarefreeSplit_pidcf(t *testing.T) {
	s, primes, ok := squarefreeSplit(big.NewInt(2 * 2 * 3 * 49 * 11))
	if !ok || s.Int64() != 14 || len(primes) != 2 || primes[0].Int64() != 3 || primes[1].Int64() != 11 {
		t.Errorf("squarefreeSplit(6468) = %v, %v, %v", s, primes, ok)
	}
	// The product of two primes above the trial limit cannot be certified squarefree.
	big1, _ := new(big.Int).SetString("1000003", 10)
	big2, _ := new(big.Int).SetString("1000033", 10)
	if _, _, ok := squarefreeSplit(new(big.Int).Mul(big1, big2)); ok {
		t.Errorf("an unfactored cofactor was accepted")
	}
}

func TestLaurentGuardText_pidcf(t *testing.T) {
	for text, undefined := range map[string]bool{
		"1/0 + (-2*sqrt(2)/0)*(z-sqrt(2))":   true,
		"1/(i^2 + 1)":                        true,
		"1 / (exp(2*i*pi) - 1)":              true,
		"sec((1/2)*pi) + x":                  true,
		"gamma(0) + (Digamma(0)*gamma(0))*x": true,
		"1/(sqrt(2)^2 - 2)":                  true,
		"cot(pi)":                            true,
		"(1 - cos(pi/2))^(-1) + 1/sin(pi)":   true,
		"-1/((x-1))":                         false,
		"1/x + Digamma(1)":                   false,
		"-((1/2)*i)/((z-i)) + 1/4":           false,
		"1 / (2*a)":                          false,
		"sin(1/2*pi)/(1+cos(1/2*pi))":        false,
		"1/((x-((1/2)*pi)))":                 false,
		"(1/2)/sqrt(2)/((z-sqrt(2))) - 1/8":  false,
	} {
		if got := laurentGuardText(text) != nil; got != undefined {
			t.Errorf("laurentGuardText(%q) refused = %v, want %v", text, got, undefined)
		}
	}
}
