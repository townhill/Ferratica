package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-aszb9: combineIntegrationResults used to append the log/arctan parts of both
// summands, so a partial-fraction sum printed c1*arctan(u) + c2*arctan(u) + c3*arctan(u) instead of
// (c1+c2+c3)*arctan(u), and dropped nothing when the coefficients cancelled.

const bronsteinEx221 = "(x^7-24*x^4-4*x^2+8*x-8)/(x^8+6*x^6+12*x^4+8*x^2)"

func aszb9Rat(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }

func aszb9X() *RationalFunc { return NewRationalFunc(NewPolyVar("x"), polyOne) }

func aszb9XSquared() *RationalFunc {
	x := NewPolyVar("x")
	return NewRationalFunc(x.Mul(x), polyOne)
}

func aszb9Terms(t *testing.T, terms []*RealLogTerm) []string {
	t.Helper()
	out := make([]string, 0, len(terms))
	for _, tm := range terms {
		if tm == nil {
			out = append(out, "<nil>")
			continue
		}
		kind := "log"
		if tm.IsArctan {
			kind = "arctan"
		} else if tm.IsArcsin {
			kind = "arcsin"
		}
		out = append(out, tm.Coeff.String()+"*"+kind+"("+tm.Arg.String()+")")
	}
	return out
}

func TestMergeLikeRealLogTermsCollectsLikeArctanTerms(t *testing.T) {
	// Arrange: three arctan(x) terms with coefficients 1, -11/2, 9/2 (sum 0), then 1, 1/2 (sum 3/2).
	cancelling := []*RealLogTerm{
		{Coeff: aszb9Rat(1, 1), Arg: aszb9X(), IsArctan: true},
		{Coeff: aszb9Rat(-11, 2), Arg: aszb9X(), IsArctan: true},
		{Coeff: aszb9Rat(9, 2), Arg: aszb9X(), IsArctan: true},
	}
	// Act + Assert: the whole group vanishes.
	if got := mergeLikeRealLogTerms(cancelling); len(got) != 0 {
		t.Fatalf("cancelling arctan terms must vanish, got %v", aszb9Terms(t, got))
	}

	collapsing := []*RealLogTerm{
		{Coeff: aszb9Rat(1, 1), Arg: aszb9X(), IsArctan: true},
		{Coeff: aszb9Rat(1, 2), Arg: aszb9X(), IsArctan: true},
	}
	got := mergeLikeRealLogTerms(collapsing)
	if len(got) != 1 {
		t.Fatalf("like arctan terms must collapse to one, got %v", aszb9Terms(t, got))
	}
	if want := aszb9Rat(3, 2); got[0].Coeff.Sub(want).IsZero() == false || !got[0].IsArctan {
		t.Fatalf("collapsed coefficient = %s, want 3/2 (arctan=%v)", got[0].Coeff, got[0].IsArctan)
	}
}

func TestMergeLikeRealLogTermsKeepsUnlikeTermsAndSurvivorOrder(t *testing.T) {
	// Different argument, same argument but a different function (log vs arctan vs arcsin), and
	// a lone term: none of them may be merged, and their order is preserved.
	in := []*RealLogTerm{
		{Coeff: aszb9Rat(1, 1), Arg: aszb9X(), IsArctan: true},
		{Coeff: aszb9Rat(2, 1), Arg: aszb9XSquared(), IsArctan: true},
		{Coeff: aszb9Rat(3, 1), Arg: aszb9X()},
		{Coeff: aszb9Rat(4, 1), Arg: aszb9X(), IsArcsin: true},
		{Coeff: aszb9Rat(5, 1), Arg: aszb9X(), IsArctan: true}, // merges into the first term
	}
	got := mergeLikeRealLogTerms(in)
	want := []string{"6*arctan(x)", "2*arctan(x^2)", "3*log(x)", "4*arcsin(x)"}
	have := aszb9Terms(t, got)
	if strings.Join(have, ";") != strings.Join(want, ";") {
		t.Fatalf("merge result = %v, want %v", have, want)
	}
}

func TestMergeLikeRealLogTermsDoesNotMutateInput(t *testing.T) {
	a := &RealLogTerm{Coeff: aszb9Rat(1, 1), Arg: aszb9X(), IsArctan: true}
	b := &RealLogTerm{Coeff: aszb9Rat(2, 1), Arg: aszb9X(), IsArctan: true}
	in := []*RealLogTerm{a, b}
	before := strings.Join(aszb9Terms(t, in), ";")
	_ = mergeLikeRealLogTerms(in)
	if after := strings.Join(aszb9Terms(t, in), ";"); after != before {
		t.Fatalf("input terms were modified: %s -> %s", before, after)
	}
	if len(in) != 2 || in[0] != a || in[1] != b {
		t.Fatalf("input slice was modified")
	}
}

func TestCombineIntegrationResultsDoesNotAliasInputSlices(t *testing.T) {
	// a's slice has spare capacity, so append(a.ArctanParts, ...) would write into it.
	backing := make([]*RealLogTerm, 1, 8)
	backing[0] = &RealLogTerm{Coeff: aszb9Rat(1, 1), Arg: aszb9X(), IsArctan: true}
	logBacking := make([]LogPart, 0, 8)
	a := &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: NewPolyOverFieldConst(rationalOne),
		ArctanParts: backing, LogParts: logBacking, IsElementary: true,
	}
	b := &IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: NewPolyOverFieldConst(rationalOne),
		ArctanParts:  []*RealLogTerm{{Coeff: aszb9Rat(2, 1), Arg: aszb9XSquared(), IsArctan: true}},
		LogParts:     []LogPart{{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: NewPolyOverFieldConst(rationalOne)}},
		IsElementary: true,
	}
	got := combineIntegrationResults(a, b)
	if len(got.ArctanParts) != 2 || len(got.LogParts) != 1 {
		t.Fatalf("combined parts = %d arctan, %d log; want 2, 1", len(got.ArctanParts), len(got.LogParts))
	}
	if backing[:2][1] != nil {
		t.Fatalf("combineIntegrationResults wrote into a's ArctanParts backing array")
	}
	if logBacking[:1][0].ArgPoly != nil {
		t.Fatalf("combineIntegrationResults wrote into a's LogParts backing array")
	}
}

func TestCombineIntegrationResultsMergesLikeArctanTerms(t *testing.T) {
	mk := func(c *RationalFunc) *IntegrationResult {
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: NewPolyOverFieldConst(rationalOne),
			ArctanParts:  []*RealLogTerm{{Coeff: c, Arg: aszb9X(), IsArctan: true}},
			IsElementary: true,
		}
	}
	got := combineIntegrationResults(mk(aszb9Rat(1, 1)), mk(aszb9Rat(1, 2)))
	if len(got.ArctanParts) != 1 {
		t.Fatalf("want one arctan term, got %v", aszb9Terms(t, got.ArctanParts))
	}
	got = combineIntegrationResults(got, mk(aszb9Rat(-3, 2)))
	if len(got.ArctanParts) != 0 {
		t.Fatalf("arctan terms summing to zero must vanish, got %v", aszb9Terms(t, got.ArctanParts))
	}
}

// --- RootSum (LogPart) terms -------------------------------------------------------------

// aszb9RootSum builds Σ_{c2 z² + c0 = 0} z·log(p·z·x + q).
func aszb9RootSum(c2, c0, p, q int64) LogPart {
	coeff := polyOverFieldFromRationalCoeffs("z", []*big.Rat{big.NewRat(c0, 1), new(big.Rat), big.NewRat(c2, 1)})
	z := NewRationalFunc(NewPolyVar("z"), polyOne)
	arg := NewPolyOverFieldConst(aszb9Rat(q, 1)).Add(NewPolyOverFieldMonomial("x", z.Mul(aszb9Rat(p, 1)), 1))
	return LogPart{CoeffPoly: coeff, ArgPoly: arg}
}

func aszb9LogPartsDerivative(t *testing.T, parts []LogPart) *RationalFunc {
	t.Helper()
	field := NewDifferentialField("x")
	num, den, err := differentiateLogParts(parts, field.DerivOp, field)
	if err != nil {
		t.Fatalf("differentiateLogParts: %v", err)
	}
	rf, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil {
		t.Fatalf("convert derivative: %v", err)
	}
	return rf
}

func TestMergeLikeLogPartsCancelsBronsteinEx221Residues(t *testing.T) {
	// The three arctan(x/sqrt(2)) RootSums of Bronstein Ex 2.2.1 are 1, -11/2 and 9/2 times one
	// another (the sign of the scale is fixed by A(kz) = lambda*A(z) with a constant lambda).
	parts := []LogPart{
		aszb9RootSum(8, 1, -2, 1),
		aszb9RootSum(32, 121, -4, -11),
		aszb9RootSum(32, 81, -4, 9),
	}
	if got := mergeLikeLogParts(parts); len(got) != 0 {
		t.Fatalf("1 - 11/2 + 9/2 = 0, so every term must vanish; got %d terms", len(got))
	}
}

func TestMergeLikeLogPartsCollapsesToScaledRootSumWithSameDerivative(t *testing.T) {
	// Arrange: L1 + L2 with L2 = -11/2 L1, so the sum is -9/2 L1, a single RootSum.
	l1 := aszb9RootSum(8, 1, -2, 1)
	l2 := aszb9RootSum(32, 121, -4, -11)
	parts := []LogPart{l1, l2}
	before := strings.Join([]string{l1.CoeffPoly.String(), l1.ArgPoly.String(), l2.CoeffPoly.String(), l2.ArgPoly.String()}, "|")

	// Act
	got := mergeLikeLogParts(parts)

	// Assert: one term, the inputs untouched, and the derivative of the merged list equals the
	// derivative of the original list exactly (they differ only by a constant of integration).
	if len(got) != 1 {
		t.Fatalf("want one merged RootSum, got %d", len(got))
	}
	after := strings.Join([]string{parts[0].CoeffPoly.String(), parts[0].ArgPoly.String(), parts[1].CoeffPoly.String(), parts[1].ArgPoly.String()}, "|")
	if before != after || len(parts) != 2 {
		t.Fatalf("mergeLikeLogParts modified its input")
	}
	d0 := aszb9LogPartsDerivative(t, parts)
	d1 := aszb9LogPartsDerivative(t, got)
	if !d0.Sub(d1).IsZero() {
		t.Fatalf("merged derivative %s != original derivative %s", d1, d0)
	}
}

func TestMergeLikeLogPartsKeepsUnrelatedRootSums(t *testing.T) {
	// 8z^2+1 versus 2z^2+1: the roots are related by the rational k = 2, but the arguments
	// -2zx+1 and -2zx+1 do not scale to a constant multiple of each other (A2(2z) = -4zx+1).
	notProportionalArg := []LogPart{aszb9RootSum(8, 1, -2, 1), aszb9RootSum(2, 1, -2, 1)}
	if got := mergeLikeLogParts(notProportionalArg); len(got) != 2 {
		t.Fatalf("terms with non-proportional arguments must be kept, got %d", len(got))
	}
	// 8z^2+1 versus 8z^2+3: the root ratio sqrt(3) is irrational, so no rational k exists.
	irrationalRatio := []LogPart{aszb9RootSum(8, 1, -2, 1), aszb9RootSum(8, 3, -2, 1)}
	if got := mergeLikeLogParts(irrationalRatio); len(got) != 2 {
		t.Fatalf("terms with an irrational root ratio must be kept, got %d", len(got))
	}
	// An arctan LogPart or one with a generalized coefficient is never merged.
	arc := aszb9RootSum(8, 1, -2, 1)
	arc.IsArctan = true
	same := aszb9RootSum(8, 1, -2, 1)
	if got := mergeLikeLogParts([]LogPart{arc, same}); len(got) != 2 {
		t.Fatalf("IsArctan LogParts must not be merged, got %d", len(got))
	}
}

// --- End to end --------------------------------------------------------------------------

func aszb9IntegrateVerified(t *testing.T, expr string) string {
	t.Helper()
	out, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%s): %v", expr, err)
	}
	ver := VerifyByDifferentiation(expr, out, "x")
	if ver == nil || !ver.Certifies() {
		t.Fatalf("D(%s) is not certified as an antiderivative of %s", out, expr)
	}
	t.Logf("%s -> %s (certified=%v)", expr, out, ver.Certifies())
	return out
}

func TestBronsteinEx221HasNoArctanTerm(t *testing.T) {
	out := aszb9IntegrateVerified(t, bronsteinEx221)
	if strings.Contains(out, "arctan") {
		t.Fatalf("1 - 11/2 + 9/2 = 0: the arctan terms must cancel, got %s", out)
	}
	if want := "(3*x^3 + 8*x^2 + 6*x + 4)/(x^5 + 4*x^3 + 4*x) + log(x)"; out != want {
		t.Fatalf("Ex 2.2.1 = %s, want %s", out, want)
	}
	// Bronstein's own answer (p.41) differs from ours by at most a constant.
	book := "1/x + 6*x/(x^2+2)^2 - (x-3)/(x^2+2) + log(x)"
	if !RubiResultEquivalent(bronsteinEx221, "x", out, book) {
		t.Fatalf("%s is not equivalent to the book answer %s", out, book)
	}
}

func TestPartialFractionSumsGiveOneMergedArctanTerm(t *testing.T) {
	cases := []struct {
		name, expr, arg string
	}{
		{"sqrt2 powers", "1/x+1/(x^2+2)+1/(x^2+2)^2", "arctan(x/sqrt(2))"},
		{"sqrt2 powers weighted", "1/x+1/(x^2+2)+3/(x^2+2)^2", "arctan(x/sqrt(2))"},
		{"sqrt3 with a log factor", "1/(x*(x^2+2)^2)+1/(x^2+3)^2+5/(x^2+3)", "arctan(x/sqrt(3))"},
		{"rational arctan", "1/(x-1)+1/(x^2+1)+1/(x^2+1)^2", "arctan(x)"},
		{"rational arctan, many factors", "x/(x^2+2)+1/(x^2+1)+1/(x^2+1)^2+1/(x^2+2)^3+1/x^2", "arctan(x)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out := aszb9IntegrateVerified(t, tc.expr)
			if n := strings.Count(out, tc.arg); n != 1 {
				t.Fatalf("%s: want exactly one %s term, got %d in %s", tc.expr, tc.arg, n, out)
			}
		})
	}
}

func TestPartialFractionSumWithCancellingArctanCoefficientsDropsTheTerm(t *testing.T) {
	// The cancellation is across the j-terms of ONE factor. d/dx[x/(x^2+2)] = (2-x^2)/(x^2+2)^2
	// = 4/(x^2+2)^2 - 1/(x^2+2), so 1/x + 4/(x^2+2)^2 - 1/(x^2+2) integrates to
	// log(x) + x/(x^2+2) with no arctangent: the two arctan(x/sqrt(2)) terms must cancel.
	expr := "1/x+4/(x^2+2)^2-1/(x^2+2)"
	out := aszb9IntegrateVerified(t, expr)
	if strings.Contains(out, "arctan") {
		t.Fatalf("the arctan coefficients cancel (1*... - 1*... + ...); got %s", out)
	}
}
