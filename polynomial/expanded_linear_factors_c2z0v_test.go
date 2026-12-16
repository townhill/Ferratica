package polynomial

import (
	"math/big"
	"runtime"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-c2z0v: RUBI 1.3.1 line 19 is 1/((a+b*x)*(c+d*x)*(e+f*x))^3 multiplied out. The multi-linear-power
// route read linear factors from the source text only, so the exact core integrated it with the cubic as ONE factor: 35 s,
// then a 781,461 character answer whose check took 66 s. The split alone gives the rows below their short answers. The
// core's answer was that long because a gcd of two denominators differing by the factor 2 gave up above the node cap;
// the first two tests pin that repair, which serves the denominators that do not split.

const c2z0vCubic = "(a*c*e+(b*c*e+a*d*e+a*c*f)*x+(b*d*e+b*c*f+a*d*f)*x^2+b*d*f*x^3)"

func c2z0vPoly(t *testing.T, text string) *PolyMV {
	t.Helper()
	rf, err := NewFieldBuilder("x").BuildNormalized(mustParseExpr(t, text))
	if err != nil || rf == nil || !rf.Den.IsOne() {
		t.Fatalf("%s: %v, %v", text, rf, err)
	}
	return rf.Num
}

// The gcd of D and r*D, r rational, is D up to a unit at every size. Above maxGCDTermSize the remainder sequence does not
// start, and Brown's fallback declined this pair on its default budget.
func TestPolyMVGCDOfAssociatesAboveTheNodeCap(t *testing.T) {
	d := c2z0vPoly(t, "((b*c-a*d)*(b*g-a*f)*(c*f-d*g))^4")
	if n := countPolyMVTerms(d); 2*n <= maxGCDTermSize {
		t.Fatalf("D has %d nodes: the pair is below the cap and the test shows nothing", n)
	}
	for _, ratio := range []*big.Rat{big.NewRat(2, 1), big.NewRat(-3, 5), big.NewRat(1, 1)} {
		scaled := d.Mul(NewPolyConst(ratio))
		for name, pair := range map[string][2]*PolyMV{"(r*D, D)": {scaled, d}, "(D, r*D)": {d, scaled}} {
			g, decided := polyMVGCDDecided(pair[0], pair[1])
			if !decided {
				t.Errorf("r = %s, gcd%s is undecided (g has %d nodes)", ratio, name, countPolyMVTerms(g))
				continue
			}
			for _, operand := range pair {
				if q, err := PolyMVExactDiv(operand, g); err != nil || !q.IsConstant() || q.IsZero() {
					t.Errorf("r = %s, gcd%s is not an associate of its operands: quotient %v, %v", ratio, name, q, err)
				}
			}
		}
		if lcm := polyMVLCM(scaled, d); len(polyMVToDense(lcm)) != len(polyMVToDense(d)) {
			t.Errorf("r = %s: lcm(r*D, D) has %d terms, D has %d", ratio, len(polyMVToDense(lcm)), len(polyMVToDense(d)))
		}
	}
	// Not associates: the same monomials with one other coefficient, and one more monomial. The gcd is a unit, and the
	// result, decided or not, must divide both operands.
	for name, other := range map[string]*PolyMV{
		"one other coefficient": d.Add(c2z0vPoly(t, "b^8*c^8*g^4*f^4/7")),
		"one more monomial":     d.Add(polyOne),
	} {
		g, _ := polyMVGCDDecided(other, d)
		if !g.IsConstant() || g.IsZero() {
			t.Errorf("%s: g has %d nodes, want a unit", name, countPolyMVTerms(g))
		}
	}
}

// Coefficient denominators D, 2*D, 6*D have the common denominator 6*D, not their product.
func TestCommonDenominatorOfAssociateDenominators(t *testing.T) {
	d := c2z0vPoly(t, "((b*c-a*d)*(b*g-a*f)*(c*f-d*g))^4")
	p := NewPolyOverFieldZero()
	for k, scale := range []int64{1, 2, 6} {
		den := d.Mul(NewPolyConst(big.NewRat(scale, 1)))
		p = p.Add(NewPolyOverFieldMonomial("x", &RationalFunc{Num: NewPolyVar("a"), Den: den}, k+1))
	}
	rf, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil {
		t.Fatal(err)
	}
	if got, want := len(polyMVToDense(rf.Den)), len(polyMVToDense(d)); got != want {
		t.Fatalf("the common denominator has %d terms, want %d", got, want)
	}
	// Exact value: rf = a*(x + x^2/2 + x^3/6)/D.
	want := &RationalFunc{Num: c2z0vPoly(t, "a*(6*x+3*x^2+x^3)"), Den: d.Mul(NewPolyConst(big.NewRat(6, 1)))}
	if !rf.Num.Mul(want.Den).Sub(want.Num.Mul(rf.Den)).IsZero() {
		t.Fatal("the combined fraction has another value")
	}
}

func TestCollectExpandedLinearFactors(t *testing.T) {
	for _, tc := range []struct {
		base    string
		degrees []int // the multiplicities, in descending order; nil: declined
	}{
		{c2z0vCubic, []int{1, 1, 1}},
		{"a*c+(a*d+b*c)*x+b*d*x^2", []int{1, 1}},
		{"a+(a+b)*x+b*x^2", []int{1, 1}},                                       // (1+x)*(a+b*x)
		{"a/c+(a*d+b)*x/c+b*d*x^2/c", []int{1, 1}},                             // rational coefficients
		{"a^2*c+(a^2*d+2*a*b*c)*x+(2*a*b*d+b^2*c)*x^2+b^2*d*x^3", []int{2, 1}}, // (a+b*x)^2*(c+d*x)
		{"a^3*x+3*a^2*b*x^2+3*a*b^2*x^3+b^3*x^4", []int{3, 1}},                 // x*(a+b*x)^3
		{"a*d*g+(c*d^2+a*g^2)*x+c*d*g*x^2", []int{1, 1}},                       // (d+g*x)*(a*g+c*d*x): {d,g}, {a,c,d,g}
		{"a*e+(b*e+a)*x+b*x^2", []int{1, 1}},                                   // e alone is transcendental over Q
		{"a*pi+(b*pi+a)*x+b*x^2", []int{1, 1}},                                 // pi alone too
		{"c1*a+(a+c1*b)*x+b*x^2", []int{1, 1}},                                 // c1 is also the builder's name for e
		{"(3+x)*(a*e+(b*e+a)*x+b*x^2)^2", []int{1, 2, 2}},                      // a typed factor and an outer power
		{"-a*c-(a*d+b*c)*x-b*d*x^2", []int{1, 1}},
		{"-a*c*x+(a*d+b*c)*x^2-b*d*x^3", []int{1, 1, 1}},                                     // -x*(a-b*x)*(c-d*x)
		{"(a/c+(a*d+b)*x/c+b*d*x^2/c)^3", []int{3, 3}},                                       // unit 1/c^3
		{"g*(5*a^2*c+5*(a^2*d+2*a*b*c)*x+5*(2*a*b*d+b^2*c)*x^2+5*b^2*d*x^3)^2", []int{4, 2}}, // unit g*5^2
		{"(x-log(2))*(a*c+(a*d+b*c)*x+b*d*x^2)", nil},                                        // the typed factor has another constant
		{"(pi+x)*(a*e+(b*e+a)*x+b*x^2)", nil},                                                // pi in one factor, e in the other
		{"(c1+x)*(a*e+(b*e+a)*x+b*x^2)", nil},                                                // c1 would be read as e
		{"a^2-x^2", nil},                                                                     // one set of parameters
		{"a^2+2*a*b*x+b^2*x^2", nil},                                                         // one factor
		{"a*c+b*c*x+a*d*x^2+b*d*x^3", nil},                                                   // (a+b*x)*(c+d*x^2)
		{"a*pi*e+(a*pi+a*e+b*pi*e)*x+(a+b*pi+b*e)*x^2+b*x^3", nil},                           // no relation between pi and e is excluded
		{"a*log(2)+(a+b*log(2))*x+b*x^2", nil},                                               // another constant of the builder
		{"a*i+(a+b*i)*x+b*x^2", nil},                                                         // i is algebraic
		{"a*sqrt(x)+b*x", nil},
		{"2+3*x+x^2", nil},
	} {
		t.Run(tc.base, func(t *testing.T) {
			fb := NewFieldBuilder("x")
			factors, unit, ok := collectMultiLinearPowerDenominatorFactors(mustParseExpr(t, tc.base), "x", fb, true)
			if !ok {
				if tc.degrees != nil {
					t.Fatal("declined")
				}
				return
			}
			if tc.degrees == nil {
				t.Fatalf("not declined: %d factors", len(factors))
			}
			if len(factors) != len(tc.degrees) {
				t.Fatalf("%d factors, want %d", len(factors), len(tc.degrees))
			}
			count := map[int]int{}
			product := NewPolyOverFieldConst(unit)
			for i, f := range factors {
				count[f.n]++
				count[tc.degrees[i]]--
				if sign := polyMVLeadingSign(f.alpha.Num); sign < 0 || sign == 0 && polyMVLeadingSign(f.beta.Num) < 0 {
					t.Errorf("factor (%s) + (%s)*x: want the constant term (or x, without one) positive", f.alpha, f.beta)
				}
				linear := NewPolyOverFieldMonomial("x", f.beta, 1).Add(NewPolyOverFieldConst(f.alpha))
				for k := 0; k < f.n; k++ {
					product = product.Mul(linear)
				}
			}
			for n, surplus := range count {
				if surplus != 0 {
					t.Errorf("multiplicity %d occurs %+d times too often, want %v", n, surplus, tc.degrees)
				}
			}
			rf, err := fb.BuildNormalized(mustParseExpr(t, tc.base))
			if err != nil {
				t.Fatal(err)
			}
			whole := convertPolyMVToPolyOverField(rf.Num, "x").Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, rf.Den)))
			if !whole.Sub(product).IsZero() {
				t.Fatalf("unit * product = %s, want %s", product, whole)
			}
		})
	}
}

// Every row is N/D with D a product of linear powers multiplied out. The ceiling pins the cost (TotalAlloc does not
// depend on the load), the length pins the swell; "before" is the exact core's answer at 2b2c41455.
func TestExpandedLinearFactorRows(t *testing.T) {
	abcdef, abcdgh := []string{"a", "b", "c", "d", "e", "f"}, []string{"a", "b", "c", "d", "g", "h"}
	abcd := abcdef[:4]
	for _, tc := range []struct {
		integrand string
		params    []string
		logs      int
		maxLen    int
		maxGiB    float64
	}{
		{"1/" + c2z0vCubic, abcdef, 3, 400, 0.5},          // before: a root sum over the cubic
		{"1/" + c2z0vCubic + "^2", abcdef, 3, 2000, 1.5},  // before: 3,126 characters
		{"1/" + c2z0vCubic + "^3", abcdef, 3, 7000, 10},   // RUBI 1.3.1 line 19. before: 781,461 characters, 54 GiB
		{"x^2/" + c2z0vCubic + "^3", abcdef, 3, 7000, 12}, // before: 771,775 characters, 66 GiB
		{"1/(a*c+(a*d+b*c)*x+b*d*x^2)^4", abcd, 2, 1500, 0.5},
		{"(x^3+a)/(x*(a*c+(a*d+b*c)*x+b*d*x^2)^2)", abcd, 3, 2500, 1},
		{"1/(a+(a+b)*x+b*x^2)^3", abcd[:2], 2, 700, 0.5},
		{"1/(a^2*c+(a^2*d+2*a*b*c)*x+(2*a*b*d+b^2*c)*x^2+b^2*d*x^3)^2", abcd, 2, 1500, 1},
		{"1/(2*a*c+2*(a*d+b*c)*x+2*b*d*x^2)^3", abcd, 2, 1500, 1}, // content, sign and parameter denominators
		{"1/(-a*c-(a*d+b*c)*x-b*d*x^2)^3", abcd, 2, 1500, 1},
		{"1/(a/c+(a*d+b)*x/c+b*d*x^2/c)^2", abcd, 2, 1500, 1},
		{"1/(a*c/3-(a*d+b*c/6)*x+b*d*x^2/2)^2", abcd, 2, 1500, 1},
		{"1/((2*a+2*b*x)^2*(a*c+(a*d+b*c)*x+b*d*x^2)^2)", abcd, 2, 1500, 1},                 // a typed factor proportional to one of the split factors
		{"1/(x*(a*c+(a*d+b*c)*x+b*d*x^2)^2*(a*g+(a*h+b*g)*x+b*h*x^2))", abcdgh, 4, 2500, 3}, // two expanded factors that share a+b*x
		{"(a+b*x)^2/(a*c+(a*d+b*c)*x+b*d*x^2)^2", abcd, 0, 1500, 1},                         // the numerator cancels a factor
		{"x^7/(a*c+(a*d+b*c)*x+b*d*x^2)^2", abcd, 2, 1500, 1},                               // improper
		{"1/(a*x^2+b*x^3)^2", abcd[:2], 2, 1500, 1},                                         // alpha = 0 with multiplicity 2
		{"1/(a+(2*a+b)*x+(a+2*b)*x^2+b*x^3)^2", abcd[:2], 2, 1500, 1},                       // (1+x)^2*(a+b*x)
		{"1/(a*e+(b*e+a)*x+b*x^2)^2", abcd[:2], 2, 1500, 1},                                 // e and pi are the constants
		{"1/(a*pi+(b*pi+a)*x+b*x^2)^2", abcd[:2], 2, 1500, 1},
	} {
		t.Run(tc.integrand, func(t *testing.T) {
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			answer, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			runtime.ReadMemStats(&after)
			if err != nil {
				t.Fatal(err)
			}
			if IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "Σ") {
				t.Fatalf("no explicit answer: %.200s", answer)
			}
			if got := strings.Count(answer, "log("); got != tc.logs {
				t.Errorf("%d logarithms, want %d", got, tc.logs)
			}
			if len(answer) > tc.maxLen {
				t.Fatalf("%d characters, want at most %d", len(answer), tc.maxLen)
			}
			if gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30); gib > tc.maxGiB {
				t.Errorf("allocated %.1f GiB, want at most %.1f", gib, tc.maxGiB)
			}
			c2z0vCheckDerivative(t, tc.integrand, answer)
		})
	}
}

// On x < 0 the second radical image has the denominator -x^2*(a+b*x)^2, multiplied out. Its factor must be a+b*x as on
// x > 0, not -a-b*x: then the two images are proportional and the answer is one sum with the factor sqrt(c*x^2)/x.
func TestExpandedLinearFactorsOfBothRadicalImagesAgree(t *testing.T) {
	answer, err := IntegrateStringWithParams("1/(x*(a+b*x)^2*sqrt(c*x^2))", "x", []string{"a", "b", "c"})
	if err != nil {
		t.Fatal(err)
	}
	if got := strings.Count(answer, "log("); got != 2 {
		t.Errorf("%d logarithms, want 2: %s", got, answer)
	}
}

// The numerator is a multiple of B', B the factor in the source: the integral is one power or one logarithm of B, and the
// partial fraction of 1/B^8 has sixteen terms.
func TestExpandedLinearFactorsKeepTheDerivativeOfAPower(t *testing.T) {
	for integrand, want := range map[string]string{
		"(b+2*c*x)/(b*x+c*x^2)^8":                         "(b*x+c*x^2)^7",
		"(b+2*c*x)/(b*x+c*x^2)":                           "log(b*x+c*x^2)",
		"g*(a*d+b*c+2*b*d*x)/(a*c+(a*d+b*c)*x+b*d*x^2)^3": "(a*c+(a*d+b*c)*x+b*d*x^2)^2",
	} {
		t.Run(integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d", "g"})
			if err != nil {
				t.Fatal(err)
			}
			if len(answer) > len(integrand)+20 {
				t.Errorf("answer %s, want a multiple of %s or its inverse", answer, want)
			}
			if strings.Contains(want, "log") && strings.Count(answer, "log(") != 1 {
				t.Errorf("answer %s, want a multiple of %s", answer, want)
			}
			c2z0vCheckDerivative(t, integrand, answer)
		})
	}
	if _, ok := tryIntegrateMultiLinearPowerPartialFractions(mustParseExpr(t, "(b+3*c*x)/(b*x+c*x^2)^8"), "x"); !ok {
		t.Error("(b+3*c*x)/(b*x+c*x^2)^8 is not such a derivative and must be split")
	}
}

// c2z0vCheckDerivative compares D(answer) with the integrand exactly at two rational points of (x, parameters). The
// derivative of rational functions and logarithms of linear polynomials is a rational function. The parameters are
// replaced before the differentiation, which keeps it in Q(x); so are e and pi, which such an identity holds for as
// indeterminates.
func c2z0vCheckDerivative(t *testing.T, integrand, answer string) {
	t.Helper()
	for _, point := range []map[string]*big.Rat{
		{"a": big.NewRat(2, 3), "b": big.NewRat(-5, 7), "c": big.NewRat(11, 5), "d": big.NewRat(3, 2), "e": big.NewRat(-7, 4), "f": big.NewRat(13, 9), "g": big.NewRat(6, 5), "h": big.NewRat(-4, 9), "pi": big.NewRat(22, 7), "x": big.NewRat(5, 8)},
		{"a": big.NewRat(-9, 4), "b": big.NewRat(8, 3), "c": big.NewRat(1, 6), "d": big.NewRat(-10, 7), "e": big.NewRat(12, 5), "f": big.NewRat(2, 11), "g": big.NewRat(-3, 8), "h": big.NewRat(7, 2), "pi": big.NewRat(-5, 3), "x": big.NewRat(-17, 10)},
	} {
		atPoint := func(text string) ast.Expr {
			expr := mustParseExpr(t, text)
			for name, value := range point {
				if name != "x" {
					expr = substituteSymbolAST(expr, name, ratAST(value))
				}
			}
			return expr
		}
		derivative, err := DifferentiateString(ast.Format(atPoint(answer)), "x")
		if err != nil {
			t.Fatalf("differentiate: %v", err)
		}
		got, okGot := evalExactRationalExprAtRational(mustParseExpr(t, derivative), "x", point["x"])
		want, okWant := evalExactRationalExprAtRational(atPoint(integrand), "x", point["x"])
		if !okGot || !okWant {
			t.Fatalf("no rational value (derivative %v, integrand %v)", okGot, okWant)
		}
		if got.Cmp(want) != 0 {
			t.Errorf("D(answer) = %s, integrand = %s", got.FloatString(20), want.FloatString(20))
		}
	}
}
