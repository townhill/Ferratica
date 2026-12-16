package polynomial

// Ferratica-salv, review round 2. Four defects of the pre-exact root-sum routes that the
// first salv change left open, each pinned here by a test that does not trust the routine's own
// machinery: the Sigma is expanded by test-only code (salvExpandRootSums) over roots written down
// below, and the principal-branch complex AD of cdEval differentiates the result.
//
//  1. SIBLING EMITTERS NAMED THE BOUND ROOT "z" UNCONDITIONALLY. For an integration variable named
//     z the summand is log(z - z) = log(0); for a PARAMETER named z the substitution x -> z merges
//     the parameter with the root, so 1/(z*x^3-1) read Sigma_{z: z*z^3-1=0}, a sum over the roots
//     of z^4 = 1 instead of the roots of z0*w^3 = 1 for the parameter z0. tryRootSum then stamped
//     the answer verified. Every emitter now takes a NEW name (rootSumBoundVariable).
//  2. polynomialDegreeASTInVariable multiplied and added degrees in unchecked int, so
//     (x^4294967296)^4294967296 = x^(2^64) read as degree 0 and "proved" an improper numerator
//     proper; the residue sum was emitted with the unreduced numerator and the polynomial part was
//     silently dropped. A bound that does not fit an int now proves nothing and the callers decline.
//     tryIntegrateXMinusOneOverXnMinusOneSymbolicSum also lacked the IsInt64 guard of the x^n+1
//     route (2^64+12 wrapped to 12).
//  3. The degree guard of the x^n+1 route does not bound work: below the degree bound the cost and
//     the size of the answer scale with the coefficient bits. The route now also declines on an
//     estimated output size.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"regexp"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// bvBoundVariableRe reads the bound variable of every "Σ_{b:" header of an answer.
var bvBoundVariableRe = regexp.MustCompile(`Σ_\{\s*([A-Za-z_][A-Za-z_0-9]*)\s*:`)

// bvDerivativeError is salvDerivativeError with parameters: the Sigma blocks of answer are expanded
// over the given roots, d/dvariable is taken by cdEval at salvSamplePoints with the parameters
// bound to the given values, and the worst |D(answer) - integrand| / (1 + |integrand|) is returned.
func bvDerivativeError(t *testing.T, answer, integrand, variable string, roots []complex128, params map[string]complex128) (float64, int) {
	t.Helper()
	expanded := salvExpandRootSums(t, answer, variable, roots)
	aAST, errs := parser.Parse(expanded)
	if len(errs) > 0 || aAST == nil {
		t.Fatalf("expanded answer for %q does not parse: %v", answer, errs)
	}
	iAST, errs := parser.Parse(integrand)
	if len(errs) > 0 || iAST == nil {
		t.Fatalf("integrand %q does not parse: %v", integrand, errs)
	}
	worst, checked := 0.0, 0
	for _, x := range salvSamplePoints {
		env := map[string]complex128{"i": complex(0, 1)}
		for k, v := range params {
			env[k] = v
		}
		env[variable] = x
		got, err := cdEval(aAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating d/d%s of %q at %v: %v", variable, answer, x, err)
		}
		want, err := cdEval(iAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating %q at %v: %v", integrand, x, err)
		}
		if e := cmplx.Abs(got.d-want.v) / (1 + cmplx.Abs(want.v)); e > worst {
			worst = e
		}
		checked++
	}
	return worst, checked
}

func bvRequireDerivative(t *testing.T, answer, integrand, variable string, roots []complex128, params map[string]complex128) {
	t.Helper()
	worst, checked := bvDerivativeError(t, answer, integrand, variable, roots, params)
	if checked != len(salvSamplePoints) {
		t.Fatalf("only %d of %d sample points were comparable for %q", checked, len(salvSamplePoints), answer)
	}
	if !(worst < 1e-8) {
		t.Fatalf("d/d%s of %q differs from %q (params %v): worst relative error %.3e", variable, answer, integrand, params, worst)
	}
}

// bvRequireNewBoundVariable fails when a bound variable of the answer equals the integration
// variable or a parameter, or when a summand is log(v - v).
func bvRequireNewBoundVariable(t *testing.T, answer, variable string, params map[string]complex128) {
	t.Helper()
	bounds := bvBoundVariableRe.FindAllStringSubmatch(answer, -1)
	for _, m := range bounds {
		b := m[1]
		if strings.EqualFold(b, variable) {
			t.Fatalf("bound variable %q is the integration variable in %q", b, answer)
		}
		for p := range params {
			if strings.EqualFold(b, p) {
				t.Fatalf("bound variable %q is the parameter %q in %q", b, p, answer)
			}
		}
	}
	if strings.Contains(answer, "log("+variable+" - "+variable+")") {
		t.Fatalf("the summand is log(%[1]s - %[1]s) in %q", variable, answer)
	}
}

func bvScaledRoots(scale complex128, base []complex128) []complex128 {
	out := make([]complex128, len(base))
	for i, r := range base {
		out[i] = scale * r
	}
	return out
}

// bvCubeRootOf returns the principal cube root of c (the roots of w^3 = c are r*omega^k).
func bvCubeRootOf(c complex128) complex128 { return cmplx.Pow(c, complex(1.0/3, 0)) }

func bvQuadraticRoots(a, b, c complex128) []complex128 {
	d := cmplx.Sqrt(b*b - 4*a*c)
	return []complex128{(-b + d) / (2 * a), (-b - d) / (2 * a)}
}

func bvParseExpr(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", s, errs)
	}
	return e
}

// --- the helper itself ---------------------------------------------------------------------

func TestRootSumBoundVariableChoosesANewName(t *testing.T) {
	for _, tc := range []struct {
		expr, variable, preferred, want string
	}{
		{"1/(a*x^3-b)", "x", "z", "z"},
		{"1/(a*z^3-b)", "z", "z", "w"},
		{"1/(z*x^3-1)", "x", "z", "w"},
		{"1/(w*x^3-z)", "x", "z", "z1"},
		{"1/(w*z1*x^3-z)", "x", "z", "z2"},
		{"1/(w*x^3-z)", "w", "z", "z1"},
		// case-insensitive: Z is not a safe spelling next to z
		{"1/(a*Z^3-b)", "Z", "z", "w"},
		{"1/(Z*x^3-1)", "x", "z", "w"},
		{"1/(a*r^3-b)", "r", "r", "w"},
	} {
		got := rootSumBoundVariable(bvParseExpr(t, tc.expr), tc.variable, tc.preferred)
		if got != tc.want {
			t.Errorf("rootSumBoundVariable(%q, %q, %q) = %q, want %q", tc.expr, tc.variable, tc.preferred, got, tc.want)
		}
	}
}

// --- (1) sibling emitters: the bound root is a new name ------------------------------------

// tryIntegrateXMinusOneOverXnMinusOneSymbolicSum recognises only (v-1)/(v^n-1), so only the
// integration variable can collide with the root.
func TestRootSumBoundVariableXMinusOneSibling(t *testing.T) {
	for _, variable := range []string{"x", "z", "w", "t", "s"} {
		for _, n := range []int{10, 11, 12} {
			variable, n := variable, n
			t.Run(fmt.Sprintf("%s/n=%d", variable, n), func(t *testing.T) {
				expr := fmt.Sprintf("(%[1]s-1)/(%[1]s^%[2]d-1)", variable, n)
				got, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(bvParseExpr(t, expr), variable)
				if !ok {
					t.Fatalf("declined %q", expr)
				}
				bvRequireNewBoundVariable(t, got, variable, nil)
				bvRequireDerivative(t, got, expr, variable, salvRootsOfUnity(n, false), nil)
			})
		}
	}
}

func TestRootSumBoundVariableXMinusOneThroughIntegrateExpr(t *testing.T) {
	const expr = "(z-1)/(z^12-1)"
	outcome, err := IntegrateExpr(expr, "z", nil)
	if err != nil || outcome == nil {
		t.Fatalf("IntegrateExpr(%q): %v %v", expr, outcome, err)
	}
	if outcome.Status != IntegrationStatusSuccess {
		t.Fatalf("status for %q: %q", expr, outcome.Status)
	}
	bvRequireNewBoundVariable(t, outcome.Formatted, "z", nil)
	bvRequireDerivative(t, outcome.Formatted, expr, "z", salvRootsOfUnity(12, false), nil)
	if outcome.Certificate == nil || !outcome.Certificate.Verified {
		t.Fatalf("certificate: %#v", outcome.Certificate)
	}
}

type bvProperCase struct {
	expr, variable string
	params         map[string]complex128
	roots          []complex128
	sigma          bool // the answer keeps the Sigma display (otherwise an explicit closed form)
}

func bvProperCases() []bvProperCase {
	omega := salvRootsOfUnity(3, false)
	return []bvProperCase{
		// the integration variable is z
		{"1/(a*z^3-b)", "z", map[string]complex128{"a": 2, "b": 5}, bvScaledRoots(bvCubeRootOf(2.5), omega), true},
		{"z/(a*z^3-b)", "z", map[string]complex128{"a": 3, "b": -2}, bvScaledRoots(bvCubeRootOf(-2.0/3), omega), true},
		{"z/(a*z^2+b*z+c)", "z", map[string]complex128{"a": 2, "b": 1, "c": 3}, bvQuadraticRoots(2, 1, 3), true},
		// a PARAMETER named z
		{"1/(z*x^3-1)", "x", map[string]complex128{"z": 2}, bvScaledRoots(bvCubeRootOf(0.5), omega), true},
		{"x/(z*x^3-b)", "x", map[string]complex128{"z": 1.5, "b": 4}, bvScaledRoots(bvCubeRootOf(4/1.5), omega), true},
		{"x/(z*x^2+b*x+c)", "x", map[string]complex128{"z": 2, "b": 1, "c": 3}, bvQuadraticRoots(2, 1, 3), true},
		// parameters named like the first and the second choice of root name
		{"1/(w*x^3-z)", "x", map[string]complex128{"w": 2, "z": 5}, bvScaledRoots(bvCubeRootOf(2.5), omega), true},
		{"x/(w*x^3-z)", "x", map[string]complex128{"w": 2, "z": 5}, bvScaledRoots(bvCubeRootOf(2.5), omega), true},
		// explicit closed forms (quadratic denominators with a numerator free of the root)
		{"1/(z*x^2+b*x+c)", "x", map[string]complex128{"z": 2, "b": 1, "c": 3}, nil, false},
		{"1/(a*z^2+b*z+c)", "z", map[string]complex128{"a": 2, "b": 1, "c": 3}, nil, false},
	}
}

// tryIntegrateProperRationalSimpleRootSymbolicSum, at route level and through the whole pipeline.
func TestRootSumBoundVariableProperRationalSibling(t *testing.T) {
	kept := bvProperCases()
	for _, c := range kept {
		c := c
		t.Run(c.expr+"/"+c.variable, func(t *testing.T) {
			got, ok := tryIntegrateProperRationalSimpleRootSymbolicSum(bvParseExpr(t, c.expr), c.variable)
			if !ok {
				t.Fatalf("route declined %q", c.expr)
			}
			if c.sigma != strings.Contains(got, "Σ_{") {
				t.Fatalf("route answer %q: Sigma display = %v, want %v", got, !c.sigma, c.sigma)
			}
			bvRequireNewBoundVariable(t, got, c.variable, c.params)
			bvRequireDerivative(t, got, c.expr, c.variable, c.roots, c.params)

			start := time.Now()
			outcome, err := IntegrateExpr(c.expr, c.variable, nil)
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q): %v %v", c.expr, outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("status for %q: %q (%s)", c.expr, outcome.Status, outcome.Formatted)
			}
			bvRequireNewBoundVariable(t, outcome.Formatted, c.variable, c.params)
			bvRequireDerivative(t, outcome.Formatted, c.expr, c.variable, c.roots, c.params)
			t.Logf("pipeline answer in %v: %s", time.Since(start).Round(time.Millisecond), outcome.Formatted)
		})
	}
}

// The reproductions of the review, character for character.
func TestRootSumBoundVariableReviewReproductions(t *testing.T) {
	for _, tc := range []struct {
		expr, variable, bad string
	}{
		{"(z-1)/(z^12-1)", "z", "log(z - z)"},
		{"1/(a*z^3-b)", "z", "log(z - z)"},
		{"1/(z*x^3-1)", "x", "Σ_{z: z*z^3 - 1 = 0}"},
	} {
		got, err := IntegrateString(tc.expr, tc.variable)
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
		}
		if strings.Contains(got, tc.bad) {
			t.Errorf("IntegrateString(%q) still contains %q: %s", tc.expr, tc.bad, got)
		}
	}
}

// --- (2) overflow of the AST degree bound --------------------------------------------------

func TestBoundArithmeticIsChecked(t *testing.T) {
	if v, ok := boundAddChecked(math.MaxInt, 1); ok {
		t.Fatalf("MaxInt + 1 = %d accepted", v)
	}
	if v, ok := boundAddChecked(math.MaxInt-1, 1); !ok || v != math.MaxInt {
		t.Fatalf("(MaxInt-1) + 1 = %d, %v", v, ok)
	}
	if v, ok := boundMulChecked(1<<32, 1<<32); ok {
		t.Fatalf("2^32 * 2^32 = %d accepted", v)
	}
	if v, ok := boundMulChecked(1<<32, 1<<31); ok {
		t.Fatalf("2^32 * 2^31 = 2^63 = %d accepted", v)
	}
	if v, ok := boundMulChecked(1<<32, (1<<31)-1); !ok || v != (1<<32)*((1<<31)-1) {
		t.Fatalf("2^32 * (2^31-1) = %d, %v", v, ok)
	}
	if v, ok := boundMulChecked(0, math.MaxInt); !ok || v != 0 {
		t.Fatalf("0 * MaxInt = %d, %v", v, ok)
	}
	if _, ok := boundMulChecked(-1, 3); ok {
		t.Fatalf("a negative bound accepted")
	}
}

func TestPolynomialDegreeASTDeclinesOnOverflow(t *testing.T) {
	for _, expr := range []string{
		"(x^4294967296)^4294967296",                   // 2^32 * 2^32 = 2^64
		"(x^4294967296)^2147483648",                   // 2^63 > MaxInt
		"x*(x^4294967296)^4294967296",                 // the same inside a product
		"(x^4294967296+1)^4294967296",                 // the same through a sum
		"x^4611686018427387904*x^4611686018427387904", // 2^62 + 2^62 = 2^63 in a product
		"(x^2147483648)^2147483648*(x^2147483648)^2147483648",
	} {
		if d, ok := polynomialDegreeASTInVariable(bvParseExpr(t, expr), "x"); ok {
			t.Errorf("polynomialDegreeASTInVariable(%q) = %d, want a decline (the degree does not fit an int)", expr, d)
		}
	}
	// Large degrees that DO fit are still reported exactly.
	for _, tc := range []struct {
		expr string
		want int
	}{
		{"x^4294967296", 1 << 32},
		{"(x^65536)^65536", 1 << 32},
		{"(x^4294967296)^2147483647", (1 << 32) * ((1 << 31) - 1)},
		{"(x^3+1)^7*x^2", 23},
		{"3^100000", 0},
		{"(x+1)^0", 0},
	} {
		d, ok := polynomialDegreeASTInVariable(bvParseExpr(t, tc.expr), "x")
		if !ok || d != tc.want {
			t.Errorf("polynomialDegreeASTInVariable(%q) = %d, %v, want %d", tc.expr, d, ok, tc.want)
		}
	}
}

// The three reproductions of the review, route level only (the integrand has degree 2^64: never
// hand it to anything that would try to build it).
func TestRootSumRoutesDeclineWhenTheDegreeBoundOverflows(t *testing.T) {
	for _, num := range []string{
		"(x^4294967296)^4294967296",
		"x*(x^4294967296)^4294967296",
		"(x^4294967296+1)^4294967296",
	} {
		for _, den := range []string{"(x^11+1)", "(1+x^5)", "(x^10+1)"} {
			expr := num + "/" + den
			if got, ok := tryIntegrateOneOverXnPlusOneSymbolicSum(bvParseExpr(t, expr), "x"); ok {
				t.Errorf("x^n+1 route accepted %q: %s", expr, truncateForMessage(got))
			}
		}
	}
	for _, expr := range []string{
		"((x^4294967296)^4294967296)/((x-a)*(x-b))",
		"(x*(x^4294967296)^4294967296)/((x-a)*(x-b)*(x-c))",
		"((x^4294967296+1)^4294967296)/((x-a)*(x-b))",
	} {
		if got, ok := tryIntegrateRationalOverSimpleLinearFactors(bvParseExpr(t, expr), "x", nil); ok {
			t.Errorf("linear-factor route accepted %q: %s", expr, truncateForMessage(got))
		}
	}
}

func TestXMinusOneSiblingRejectsAnExponentBeyondInt64(t *testing.T) {
	for _, expr := range []string{
		"(x-1)/(x^18446744073709551628-1)", // 2^64 + 12 would wrap to 12
		"(x-1)/(x^9223372036854775820-1)",  // 2^63 + 12 does not fit an int64
		"(x-1)/(x^18446744073709551616-1)", // 2^64 would wrap to 0
	} {
		if got, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(bvParseExpr(t, expr), "x"); ok {
			t.Errorf("accepted %q: %s", expr, truncateForMessage(got))
		}
	}
	// A large exponent that fits an int64 is a legitimate input, not a wrap (n = 2^31 + 5 here is
	// written, not expanded).
	if _, ok := tryIntegrateXMinusOneOverXnMinusOneSymbolicSum(bvParseExpr(t, "(x-1)/(x^2147483653-1)"), "x"); !ok {
		t.Errorf("declined (x-1)/(x^2147483653-1), an exponent that fits an int64")
	}
}

// --- (3) the size of the answer is bounded by coefficient bits as well as by degree -----------

func TestNumeratorCoefficientBitBound(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want int
	}{
		{"1", 0},
		{"x", 0},
		{"2", 1},
		{"3", 2},
		{"4", 2},
		{"5", 3},
		{"x+1", 1},
		{"x-1", 1},
		{"(x+1)^1000", 1000},
		{"3^100*x+1", 201}, // ceil(log2 3) = 2 per factor, so 3^100 is charged 200 bits, +1 for the sum
		{"-x^12", 0},
		{"2*x^12+3", 3},
	} {
		got, ok := numeratorCoefficientBitBound(bvParseExpr(t, tc.expr))
		if !ok || got != tc.want {
			t.Errorf("numeratorCoefficientBitBound(%q) = %d, %v, want %d", tc.expr, got, ok, tc.want)
		}
	}

	// The bound really is an upper bound: ||P||_1 <= 2^bound, checked against an independent
	// expansion with big.Int, and so is every coefficient of the remainder modulo x^n+1 (a signed
	// sum of coefficients of P), which is what the route writes out.
	for _, expr := range []string{
		"(x+1)^40", "(3*x-2)^25", "(7*x^2+5*x-9)^12", "(x^3+11)*(x^2-13)^9", "-(x-1)^31", "(2*x+3)^2*(5*x-7)^3+x^4",
	} {
		bound, ok := numeratorCoefficientBitBound(bvParseExpr(t, expr))
		if !ok {
			t.Fatalf("no bound for %q", expr)
		}
		coefs := bvExpandPolynomial(t, bvParseExpr(t, expr))
		limit := new(big.Int).Lsh(big.NewInt(1), uint(bound))
		l1 := new(big.Int)
		for _, c := range coefs {
			l1.Add(l1, new(big.Int).Abs(c))
		}
		if l1.Cmp(limit) > 0 {
			t.Errorf("%q: L1 norm %v exceeds 2^%d", expr, l1, bound)
		}
		for _, n := range []int{5, 7, 11} {
			rem := map[int]*big.Int{}
			for d, c := range coefs { // x^d = (-1)^q x^r mod x^n+1 with d = q*n + r
				q, r := d/n, d%n
				if rem[r] == nil {
					rem[r] = new(big.Int)
				}
				if q%2 == 0 {
					rem[r].Add(rem[r], c)
				} else {
					rem[r].Sub(rem[r], c)
				}
			}
			for r, c := range rem {
				if new(big.Int).Abs(c).Cmp(limit) > 0 {
					t.Errorf("%q mod x^%d+1: coefficient of x^%d exceeds 2^%d", expr, n, r, bound)
				}
			}
		}
	}
	for _, expr := range []string{"sin(x)", "x^a", "x/3", "(x+1)^(1/2)", "x^(-1)"} {
		if _, ok := numeratorCoefficientBitBound(bvParseExpr(t, expr)); ok {
			t.Errorf("numeratorCoefficientBitBound(%q) should decline", expr)
		}
	}
}

// bvExpandPolynomial expands an integer-coefficient polynomial in x spelled with + - * ^ with
// big.Int arithmetic of its own, independent of BuildPolyOverField.
func bvExpandPolynomial(t *testing.T, e ast.Expr) map[int]*big.Int {
	t.Helper()
	mul := func(a, b map[int]*big.Int) map[int]*big.Int {
		out := map[int]*big.Int{}
		for i, x := range a {
			for j, y := range b {
				if out[i+j] == nil {
					out[i+j] = new(big.Int)
				}
				out[i+j].Add(out[i+j], new(big.Int).Mul(x, y))
			}
		}
		return out
	}
	add := func(a, b map[int]*big.Int, sign int64) map[int]*big.Int {
		out := map[int]*big.Int{}
		for i, x := range a {
			out[i] = new(big.Int).Set(x)
		}
		for i, y := range b {
			if out[i] == nil {
				out[i] = new(big.Int)
			}
			out[i].Add(out[i], new(big.Int).Mul(y, big.NewInt(sign)))
		}
		return out
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if !n.Value.IsInt() {
			t.Fatalf("non-integer literal %v", n.Value)
		}
		return map[int]*big.Int{0: new(big.Int).Set(n.Value.Num())}
	case *ast.Symbol:
		return map[int]*big.Int{1: big.NewInt(1)}
	case *ast.UnaryExpr:
		inner := bvExpandPolynomial(t, n.Expr)
		if n.Op == ast.UnaryMinus {
			return add(map[int]*big.Int{}, inner, -1)
		}
		return inner
	case *ast.BinaryExpr:
		l, r := bvExpandPolynomial(t, n.Left), map[int]*big.Int(nil)
		switch n.Op {
		case ast.BinaryAdd:
			return add(l, bvExpandPolynomial(t, n.Right), 1)
		case ast.BinarySub:
			return add(l, bvExpandPolynomial(t, n.Right), -1)
		case ast.BinaryMul:
			r = bvExpandPolynomial(t, n.Right)
			return mul(l, r)
		case ast.BinaryPow:
			exp := int(n.Right.(*ast.NumberLiteral).Value.Num().Int64())
			out := map[int]*big.Int{0: big.NewInt(1)}
			for k := 0; k < exp; k++ {
				out = mul(out, l)
			}
			return out
		}
	}
	t.Fatalf("unsupported node %T", e)
	return nil
}

// OVERRIDE guard: a numerator with a modest degree and huge coefficients is declined fast, with a
// decline (not a wrong answer), and moderate ones are still answered correctly.
func TestBinomialRootSumBitBudget(t *testing.T) {
	// At HEAD of the first salv change these three took 5.6 s, 12 s and 28 s and returned 12, 24
	// and 47 MB. They must now decline immediately.
	for _, expr := range []string{
		"(3^100*x+1)^500/(x^11+1)",
		"(3^200*x+1)^500/(x^11+1)",
		"(3^400*x+1)^500/(x^11+1)",
		"3^1000000*x^12/(x^11+1)", // two million bits in a single coefficient
	} {
		start := time.Now()
		got, ok := directBinomialRoute(t, expr, "x")
		if elapsed := time.Since(start); elapsed > 2*time.Second {
			t.Errorf("%q took %v to decide", expr, elapsed)
		}
		if ok {
			t.Errorf("route answered %q beyond its size budget: %s", expr, truncateForMessage(got))
		}
	}
	// Still answered, and correctly: moderate degree and coefficients.
	for _, tc := range []struct {
		expr string
		n    int
	}{
		{"(x+1)^14/(x^11+1)", 11},
		{"(2*x+1)^14/(x^13+1)", 13},
		{"(2*x^2-x+5)^5/(x^7+1)", 7},
		{"(x^3-2)^7/(x^5+1)", 5},
	} {
		got, ok := directBinomialRoute(t, tc.expr, "x")
		if !ok {
			t.Fatalf("recogniser declined %q within its size budget", tc.expr)
		}
		salvRequireDerivative(t, got, tc.expr, "x", salvRootsOfUnity(tc.n, true))
	}
	// Inside the budget the answer is still given even where float64 could not check it: a single
	// huge coefficient on a short numerator (13 terms, 2800 bits for the largest), and the dense
	// (x+1)^1000 the degree guard was calibrated on (about 1.0 million estimated bits).
	for _, expr := range []string{"(7^1000*x^12+1)/(x^11+1)", "(x+1)^1000/(x^11+1)"} {
		if _, ok := directBinomialRoute(t, expr, "x"); !ok {
			t.Errorf("recogniser declined %q, which is inside the budget", expr)
		}
	}
}

// --- the same defect in the other emitters found by the audit ----------------------------------

// bvExpandSigma rewrites every block "Σ_{b:<cond>=0} (COEFF)*log(ARG - b)" of answer into the
// explicit sum over the supplied roots, COEFF(b := root)*log(ARG - root). Unlike
// salvExpandRootSums the logarithm may carry any argument ARG (these emitters write the
// substituted radical there); b must not occur in ARG, which is exactly the property under test.
func bvExpandSigma(t *testing.T, answer string, roots []complex128) string {
	t.Helper()
	var out strings.Builder
	rest := answer
	for {
		idx := strings.Index(rest, "Σ_{")
		if idx < 0 {
			out.WriteString(rest)
			return out.String()
		}
		out.WriteString(rest[:idx])
		body := rest[idx+len("Σ_{"):]
		colon := strings.Index(body, ":")
		closeBrace := strings.Index(body, "}")
		if colon < 1 || closeBrace < colon {
			t.Fatalf("unrecognised root-sum header in %q", answer)
		}
		bound := strings.TrimSpace(body[:colon])
		after := strings.TrimLeft(body[closeBrace+1:], " ")
		coeffEnd, ok := salvBalancedGroup(after, 0)
		if !ok {
			t.Fatalf("no parenthesised coefficient after the header in %q", answer)
		}
		coeff := after[:coeffEnd]
		if !strings.HasPrefix(after[coeffEnd:], "*log(") {
			t.Fatalf("unexpected factor %q after the coefficient in %q", after[coeffEnd:], answer)
		}
		logStart := coeffEnd + len("*log")
		logEnd, ok := salvBalancedGroup(after, logStart)
		if !ok {
			t.Fatalf("unbalanced log in %q", answer)
		}
		inner := after[logStart+1 : logEnd-1]
		var arg string
		switch {
		case strings.HasSuffix(inner, " - "+bound):
			arg = strings.TrimSuffix(inner, " - "+bound)
		case strings.HasSuffix(inner, ")-"+bound):
			arg = strings.TrimSuffix(inner, "-"+bound)
		default:
			t.Fatalf("log argument %q does not end with the bound variable %q in %q", inner, bound, answer)
		}
		boundRe := regexp.MustCompile(`\b` + regexp.QuoteMeta(bound) + `\b`)
		if boundRe.MatchString(arg) {
			t.Fatalf("the bound variable %q occurs inside the log argument %q: it is merged with the integration variable or a parameter (%q)", bound, arg, answer)
		}
		terms := make([]string, 0, len(roots))
		for _, r := range roots {
			lit := fmt.Sprintf("(%.17f%+.17f*i)", real(r), imag(r))
			terms = append(terms, boundRe.ReplaceAllString(coeff, lit)+"*log(("+arg+") - "+lit+")")
		}
		out.WriteString("(" + strings.Join(terms, " + ") + ")")
		rest = after[logEnd:]
	}
}

func bvSigmaDerivativeError(t *testing.T, answer, integrand, variable string, roots []complex128) float64 {
	t.Helper()
	aAST := bvParseExpr(t, bvExpandSigma(t, answer, roots))
	iAST := bvParseExpr(t, integrand)
	worst := 0.0
	for _, x := range salvSamplePoints {
		env := map[string]complex128{"i": complex(0, 1), variable: x}
		got, err := cdEval(aAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating d/d%s of %q at %v: %v", variable, answer, x, err)
		}
		want, err := cdEval(iAST, variable, env)
		if err != nil {
			t.Fatalf("evaluating %q at %v: %v", integrand, x, err)
		}
		if e := cmplx.Abs(got.d-want.v) / (1 + cmplx.Abs(want.v)); e > worst {
			worst = e
		}
	}
	return worst
}

// bvPolynomialRoots finds all complex roots of the integer polynomial sum coef[k]*x^k (Durand-
// Kerner iteration, test-only and independent of the package's root finders).
func bvPolynomialRoots(coef []float64) []complex128 {
	n := len(coef) - 1
	lead := coef[n]
	monic := make([]complex128, n+1)
	for k := range coef {
		monic[k] = complex(coef[k]/lead, 0)
	}
	roots := make([]complex128, n)
	z := complex(0.4, 0.9)
	roots[0] = 1
	for k := 1; k < n; k++ {
		roots[k] = roots[k-1] * z
	}
	for iter := 0; iter < 2000; iter++ {
		moved := 0.0
		for i := range roots {
			num := complex(0, 0)
			for k := n; k >= 0; k-- {
				num = num*roots[i] + monic[k]
			}
			den := complex(1, 0)
			for j := range roots {
				if j != i {
					den *= roots[i] - roots[j]
				}
			}
			delta := num / den
			roots[i] -= delta
			moved += cmplx.Abs(delta)
		}
		if moved < 1e-15 {
			break
		}
	}
	return roots
}

// tryIntegrateLCMRadicalBaseVar substitutes x = u^n and emits the root sum of the rational
// integrand in u through tryIntegrateSquarefreeRationalSymbolicSumHighDegree, then back-substitutes
// u = x^(1/n). For the integration variable z the bound root (always called z) was merged with it:
// log((z^(1/3)) - z).
func TestRootSumBoundVariableLCMRadicalSibling(t *testing.T) {
	for _, tc := range []struct {
		expr, variable string
	}{
		{"x^(1/3)/(x^4+1)", "x"},
		{"z^(1/3)/(z^4+1)", "z"},
		{"w^(1/3)/(w^4+1)", "w"},
		{"u^(1/3)/(u^4+1)", "u"},
	} {
		tc := tc
		t.Run(tc.variable, func(t *testing.T) {
			outcome, err := IntegrateExpr(tc.expr, tc.variable, nil)
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr(%q): %v %v", tc.expr, outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess || !strings.Contains(outcome.Formatted, "Σ_{") {
				t.Fatalf("expected a root-sum answer for %q, got %s: %s", tc.expr, outcome.Status, outcome.Formatted)
			}
			bvRequireNewBoundVariable(t, outcome.Formatted, tc.variable, nil)
			if w := bvSigmaDerivativeError(t, outcome.Formatted, tc.expr, tc.variable, salvRootsOfUnity(12, true)); !(w < 1e-8) {
				t.Fatalf("d/d%s of %q differs from %q: worst relative error %.3e", tc.variable, outcome.Formatted, tc.expr, w)
			}
		})
	}
}

// tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic wrote the bound root r unconditionally.
func TestRootSumBoundVariableNestedRadicalQuadraticSibling(t *testing.T) {
	// Roots of r^8-4r^6+8r^5+20r^4-48r^3+40r^2-8r+1, lowest degree first.
	roots := bvPolynomialRoots([]float64{1, -8, 40, -48, 20, 8, -4, 0, 1})
	for _, variable := range []string{"x", "r", "w", "t"} {
		variable := variable
		t.Run(variable, func(t *testing.T) {
			expr := fmt.Sprintf("sqrt(%[1]s+sqrt(1+%[1]s))/(1+%[1]s^2)", variable)
			got, ok := tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic(bvParseExpr(t, expr), variable)
			if !ok {
				t.Fatalf("declined %q", expr)
			}
			bvRequireNewBoundVariable(t, got, variable, nil)
			if w := bvSigmaDerivativeError(t, got, expr, variable, roots); !(w < 1e-8) {
				t.Fatalf("d/d%s of %q differs from %q: worst relative error %.3e", variable, got, expr, w)
			}
		})
	}
	// The spelling for every variable other than r is the historical one (the pins rely on it).
	got, ok := tryIntegrateSqrtVarPlusSqrtOnePlusVarOverQuadratic(bvParseExpr(t, "sqrt(x+sqrt(1+x))/(1+x^2)"), "x")
	if !ok || !strings.HasPrefix(got, "Σ_{r:r^8-4*r^6+8*r^5+20*r^4-48*r^3+40*r^2-8*r+1=0}") {
		t.Fatalf("the spelling for x changed: %q", got)
	}
}
