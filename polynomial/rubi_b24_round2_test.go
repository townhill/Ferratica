package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 24, second round: the K(w) shortcut of the one-radical elliptic engine, the odd tangent power
// beside sec in derivative-divides, the m = -1 case of the binomial symbolic-degree route, the half-odd radical
// powers of the arcsin by-parts route and the split-text retry of the arctan-atanh rewrite.

// algInv of an element of K(w) is its inverse in K(w), and the product with the element is 1.
func TestB24EllipticInverseInKW(t *testing.T) {
	cx := newEkCtx()
	// a = (1 - 2w)/(3 + w)
	num := ekPoly{ekConst(1), ekConst(-2)}
	den := ekPoly{ekConst(3), ekConst(1)}
	a, err := ekwNew(cx, num, den)
	if err != nil {
		t.Fatal(err)
	}
	x := algFromKW(a)
	if !x.inKW() {
		t.Fatal("an element of K(w) not recognized")
	}
	inv, err := algInv(cx, x)
	if err != nil {
		t.Fatal(err)
	}
	if !inv.inKW() {
		t.Fatalf("inverse of a K(w) element left K(w): %v", inv)
	}
	prod, err := algMul(cx, x, inv)
	if err != nil {
		t.Fatal(err)
	}
	one := algOne()
	for i := range prod {
		d, err := ekwSub(cx, prod[i], one[i])
		if err != nil {
			t.Fatal(err)
		}
		if !d.isZero() {
			t.Fatalf("x * x^-1 != 1 at coordinate %d", i)
		}
	}
	// an element with an S C coordinate is not in K(w)
	y := algZero()
	y[0], y[3] = ekwOne(), ekwOne()
	if y.inKW() {
		t.Fatal("1 + S C reported in K(w)")
	}
}

// The prepass and the decomposition decline (a+b*sec(u)+c*tan(u))^(k/2)*sec(u)^(-k/2) and its csc mirror in
// every mode with little work: no product of the radicands is linear in w, and no inverse is taken through the
// norm over Q(a, b, c) (before the shortcut a single mode ran for minutes).
func TestB24EllipticPrepassDeclinesCheaply(t *testing.T) {
	const maxWork = 200000 // a fifteenth of ellipticWorkLimit; the measured runs are under 20000
	for _, in := range []string{
		"(a+b*sec(d+e*x)+c*tan(d+e*x))^(1/2)/sec(d+e*x)^(1/2)",
		"sec(d+e*x)^(1/2)/(a+b*sec(d+e*x)+c*tan(d+e*x))^(1/2)",
		"sqrt(a+b*sec(d+e*x)+c*tan(d+e*x))*sqrt(cos(d+e*x))",
		"(a+c*cot(d+e*x)+b*csc(d+e*x))^(1/2)/csc(d+e*x)^(1/2)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		for mode := ellipticModeCos; mode <= ellipticModeShift; mode++ {
			cx := newEkCtx()
			func() {
				defer func() {
					if r := recover(); r != nil {
						t.Errorf("%s mode %d: work limit reached (%v)", in, mode, r)
					}
				}()
				_, _ = ellipticDecompose(cx, parsed, "x", mode)
			}()
			if cx.work > maxWork {
				t.Errorf("%s mode %d: %d units of work", in, mode, cx.work)
			}
		}
	}
}

// tan(theta)^(2k) beside u = sec(theta) is (u^2 - 1)^k in the derivative-divides image, expanded for k > 0.
func TestB24DerivativeDividesOddTangentImage(t *testing.T) {
	cases := []struct{ in, g, want string }{
		{"(a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x)^3", "sec(e+f*x)", "u^2"},
		{"(a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x)^5", "sec(e+f*x)", "u^4"},
		{"(a+b*csc(x)^2)^(1/2)*cot(x)^3", "csc(x)", "u^2"},
	}
	for _, tc := range cases {
		parsed, _ := parser.Parse(tc.in)
		g, _ := parser.Parse(tc.g)
		h, unit, ok := derivativeDividesImageWithUnit(parsed, g, "x", "u", "K")
		if !ok || unit != nil {
			t.Errorf("%s: no image for u = %s", tc.in, tc.g)
			continue
		}
		text := formatExpr(h)
		if containsVariable(h, "x") || !strings.Contains(text, tc.want) {
			t.Errorf("%s: image %s (want a polynomial in u with %s)", tc.in, text, tc.want)
		}
	}
	// (u^2 - 1)^k expanded: k = 3 gives -1 + 3u^2 - 3u^4 + u^6
	got := ddUnitSquareMinusOnePower(ast.NewVar("u"), 3)
	for _, u := range []int64{2, 3} {
		v, ok := evalNumericRationalConstant(substituteSymbolAST(got, "u", ast.NewNumberLiteral(big.NewRat(u, 1))))
		want := new(big.Rat).SetInt64((u*u - 1) * (u*u - 1) * (u*u - 1))
		if !ok || v.Cmp(want) != 0 {
			t.Errorf("(u^2-1)^3 at u=%d: got %v, want %v (%s)", u, v, want, formatExpr(got))
		}
	}
	// tan beside sec of ANOTHER argument is not rewritten
	parsed, _ := parser.Parse("sec(2*x)^n*tan(x)^3")
	g, _ := parser.Parse("sec(2*x)")
	if h, _, ok := derivativeDividesImageWithUnit(parsed, g, "x", "u", "K"); ok && !containsVariable(h, "x") {
		t.Errorf("tan(x)^2 rewritten through sec(2*x): %s", formatExpr(h))
	}
}

// The m = -1 case of the binomial symbolic-degree route: chain rule through X = x^n or (c*x)^n, for a symbolic
// p only (a rational p is elementary by Chebyshev's theorem and declined).
func TestB24BinomialSymbolicDegreeReciprocal(t *testing.T) {
	for _, in := range []string{"(a+b*x^n)^(1/2)/x", "1/(x*(a+b*(c*x)^n)^3)"} {
		parsed, _ := parser.Parse(in)
		if ans, ok := binomialSymbolicDegreeCandidate(parsed, "x"); ok {
			t.Errorf("%s: an elementary integral answered by the special-function route: %s", in, ans)
		}
	}
	for _, in := range []string{
		"(a+b*(c*x)^n)^p/x",
		"(a+b*x^n)^p/x",
		"3*(a+b*x^n)^q/(f*x)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		ans, ok := binomialSymbolicDegreeCandidate(parsed, "x")
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		if ver := verifyHypergeometricAnswerByComplexAD(in, ans, "x"); !ver.Certifies() {
			t.Errorf("%s: not certified: %s (%s)", in, ans, ver.Details)
		}
	}
}

// The odd tangent power beside (c*sec)^n end to end (RUBI 4.5.3 rows 462-463): derivative divides with
// u = sec, the linearity retry over (u^2 - 1)^k, and the m = -1 piece through the binomial route.
func TestB24OddTangentBesideSecantPower(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates a 7-parameter row")
	}
	in := "(a+b*(c*sec(e+f*x))^n)^p*tan(e+f*x)^3"
	out, ok := derivativeDividesFallbackOutcome(in, "x", nil, &IntegrateOptions{Params: []string{"a", "b", "c", "e", "f", "n", "p"}, AllowHeuristics: true}, nil)
	if !ok || out == nil {
		t.Fatalf("%s: derivative divides declined", in)
	}
	b24MustCertify(t, in, out.Formatted)
}

// Half-odd powers of the radicand in the arcsin by-parts route (RUBI 5.1.1 rows 148-153).
func TestB24ArcsinHalfOddRadicalPowers(t *testing.T) {
	for _, in := range []string{
		"x^m*(d-c^2*d*x^2)^(1/2)*(a+b*arcsin(c*x))",
		"x^m*(d-c^2*d*x^2)^(3/2)*(a+b*arcsin(c*x))",
		"x^m*(a+b*arcsin(c*x))/(d-c^2*d*x^2)^(3/2)",
		"x^m*(a+b*arccos(c*x))/(d-c^2*d*x^2)^(3/2)",
		"x^2*(a+b*arcsin(c*x))/(d-c^2*d*x^2)^(5/2)",
	} {
		parsed, errs := parser.Parse(in)
		if len(errs) > 0 {
			t.Fatal(errs)
		}
		ans, ok := asbpAnswer(parsed, "x")
		if !ok {
			t.Errorf("%s: declined", in)
			continue
		}
		b24MustCertify(t, in, ans)
	}
}

// The arctan-atanh rewrite retries its ordinary request on the split logarithm (RUBI 5.3.2 row 1279).
func TestB24ArctanLogSquareSplitRequest(t *testing.T) {
	if testing.Short() {
		t.Skip("weight-3 polylogarithm reduction")
	}
	in := "arctan(x)*log(1+x^2)/x"
	out, ok := arctanAtanhRewriteFallbackOutcome(in, "x", nil, &IntegrateOptions{AllowHeuristics: true}, nil)
	if !ok || out == nil {
		t.Fatalf("%s: declined", in)
	}
	b24MustCertify(t, in, out.Formatted)
}

// integrateByLinearTerms carries a piece answer it cannot parse (a root sum) as opaque text.
func TestB24LinearTermsCarryRootSumPieces(t *testing.T) {
	parsed, _ := parser.Parse("(a+b*x)*sqrt(x)")
	rootSum := "Σ_{z: z^2 - 2 = 0} z*log(x - z)"
	total, ok := integrateByLinearTerms(parsed, "x", func(string) (string, bool) { return rootSum, true })
	if !ok || strings.Count(total, rootSum) != 2 {
		t.Fatalf("root-sum pieces not carried: %v %s", ok, total)
	}
	if _, ok := integrateByLinearTerms(parsed, "x", func(string) (string, bool) { return "log(x", true }); ok {
		t.Fatal("an unparseable non-root-sum piece was accepted")
	}
}

// The linearity retry of derivative divides runs only on images with a symbolic power.
func TestB24DerivativeDividesSymbolicPowerPredicate(t *testing.T) {
	for in, want := range map[string]bool{
		"(a+b*(c*u)^n)^p*(u^2-1)/u": true,
		"(a+b*u)^p/u":               true,
		"(a+b*u)^(3/2)*(u^2-1)":     false,
		"u^2/(1+u^4)":               false,
		"exp(n)*u":                  false,
	} {
		parsed, _ := parser.Parse(in)
		if got := ddHasSymbolicPower(parsed, "u"); got != want {
			t.Errorf("%s: ddHasSymbolicPower = %v, want %v", in, got, want)
		}
	}
}

// The chart reads as before batch 24 first (whole, then term by term) and with the Laurent factors last
// (regressions of the first round: sec^n*(a+a*sec)^4 lost its answer at Euler's e, (a+b*sec)^3*(e*sin)^m timed
// out); every row answers through the chart with the declared parameter e.
func TestB24ChartPositiveIntegerLaurentPowersExpand(t *testing.T) {
	if testing.Short() {
		t.Skip("two full pipeline runs")
	}
	for _, tc := range []struct {
		in     string
		params []string
	}{
		{"sec(e+f*x)^n*(a+a*sec(e+f*x))^4", []string{"a", "e", "f", "n"}},
		{"(a+b*sec(c+d*x))^3*(e*sin(c+d*x))^m", []string{"a", "b", "c", "d", "e", "m"}},
		// a chart reading that certifies only with the alias ee sampled is passed over for one that certifies
		// at Euler's e, the caller's reading (certifiesWithEulerRestored)
		{"sec(e+f*x)^4*(a+a*sec(e+f*x))^m", []string{"a", "e", "f", "m"}},
		// no reading but the Laurent one (RUBI 4.5.2.2 rows 173-174)
		{"(g*sec(e+f*x))^p*(a+a*sec(e+f*x))^2*(c-c*sec(e+f*x))", []string{"a", "c", "e", "f", "g", "p"}},
	} {
		out, err := IntegrateExpr(tc.in, "x", &IntegrateOptions{Params: tc.params, AllowHeuristics: true})
		if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
			t.Errorf("%s: no answer (%v %v)", tc.in, out, err)
		}
	}
}

// The inverse-trig substitution integrates a polynomial cofactor term by term; the real-axis check runs on each
// polylogarithm piece, since the sum can carry a root-sum piece of an ordinary request (RUBI 5.1.2 row 101).
func TestB24InverseTrigSubstitutionPolynomialCofactor(t *testing.T) {
	if testing.Short() {
		t.Skip("a full pipeline run with eight parameters")
	}
	in := "(f+g*x+h*x^2)*(a+b*arcsin(c*x))/(d+e*x)^3"
	out, err := IntegrateExpr(in, "x", &IntegrateOptions{Params: []string{"a", "b", "c", "d", "e", "f", "g", "h"}, AllowHeuristics: true})
	if err != nil || out == nil || out.Status != IntegrationStatusSuccess || out.Certificate == nil ||
		out.Certificate.Method != "inverse-trig-substitution" {
		t.Fatalf("%s: %v %v", in, out, err)
	}
	// not this route's class: no inverse call, and a split of a+b*arctan(c*x) itself
	for _, other := range []string{"x^m*(A+B*x^3)/(a+b*x^3)^2", "x^(-3-2*p)*(d+e*x^2)^p*(a+b*arctan(c*x))"} {
		parsed, _ := parser.Parse(other)
		if itsLinearSplitApplies(parsed, "x") {
			t.Errorf("%s: the linear split applies", other)
		}
	}
}
