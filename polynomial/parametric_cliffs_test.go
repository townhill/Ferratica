package polynomial

// Regression tests for the Q(params) cost cliffs exposed once Brown's gcd let the Trager App. A.1
// descent of the RUBI 1.1.2.5 genus-2 family go deeper (Ferratica-vibh, ecnq, vz4t, kj3a,
// 50fh). Each checks the exact algebra, not just termination.

import (
	"errors"
	"math/big"
	"testing"
	"time"
)

func cliffsPolyMV(t *testing.T, expr string, params []string) *PolyMV {
	t.Helper()
	rf := zeroResidueTestRF(t, expr, params)
	if !rf.Den.IsConstant() {
		t.Fatalf("%q is not a polynomial", expr)
	}
	return rf.Num.Mul(NewPolyConst(new(big.Rat).Inv(brownPolyMVConstValue(rf.Den))))
}

// ecnq: Trager App. A.2 Case 3, f*B' + g*B = C with g = ((n-1)/n)*f', over Q(a..f). It used to
// stall in SPDE's extended Euclid; the constant-base coefficient system decides it.
func TestCase3RDE_ParametricCoefficientSystem(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	fRF := zeroResidueTestRF(t, "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", params)
	fPoly := brownTestPoly(t, "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", params)
	ext := &RadicalExtension{Var: "y", Degree: 2, Radicand: fRF}
	D := CreateBaseDiffOperator("x")
	fp, err := fPoly.Differentiate()
	if err != nil {
		t.Fatal(err)
	}
	g := scalePolyOverField(fp, NewRationalConst(ratHalf()))
	// B = x + a: C = f*B' + g*B.
	B := brownTestPoly(t, "x+a", params)
	C := normalizePolyOverFieldInput(fPoly.Add(g.Mul(B)))
	type out struct {
		alg *RationalFunc
		ok  bool
	}
	r := sqrtCompositumWithTimeout(t, 60*time.Second, func() out {
		a, ok := solveCase3AlgebraicPartByRDE(C, fPoly, ext, D, "x")
		return out{a, ok}
	})
	if !r.ok {
		t.Fatalf("expected the algebraic part B*y (= B*f/y) for B = x + a")
	}
	want := zeroResidueTestRF(t, "x+a", params).Mul(NewRationalFunc(NewPolyVar("y"), polyOne))
	if d := r.alg.Sub(want).Simplify(); !d.IsZero() {
		t.Fatalf("algebraic part %s, want %s", r.alg.String(), want.String())
	}
	// No polynomial solution: C = 1 (the bound is max(0, 0-6+1) = 0 and g*b0 = 1 is impossible).
	r2 := sqrtCompositumWithTimeout(t, 60*time.Second, func() out {
		a, ok := solveCase3AlgebraicPartByRDE(NewPolyOverFieldConst(rationalOne), fPoly, ext, D, "x")
		return out{a, ok}
	})
	if r2.ok {
		t.Fatalf("C = 1 has no polynomial B, got %s", r2.alg.String())
	}
}

// vibh: a/p + c/q with p | q must come out over q, not p*q (the Hermite remainder shape).
func TestDenseRationalAddNestedDenominators(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	p := cliffsPolyMV(t, "(a+b*x^2)^2*(c+d*x^2)", params)
	q := p.Mul(cliffsPolyMV(t, "(e+f*x^2)*(a+c*x+d*x^3)", params))
	n1 := cliffsPolyMV(t, "x+b", params)
	n2 := cliffsPolyMV(t, "c*x^2+e", params)
	A := rationalFuncToDense(&RationalFunc{Num: n1, Den: p})
	Cq := rationalFuncToDense(&RationalFunc{Num: n2, Den: q})
	if len(A.den)*len(Cq.den) < minNestedDenominatorTermProduct {
		t.Fatalf("test operands too small to exercise the branch")
	}
	sum := denseRationalToRationalFunc(denseRationalAdd(A, Cq))
	// Exact value: (n1*(q/p) + n2)/q.
	qOverP, err := PolyMVExactDiv(q, p)
	if err != nil {
		t.Fatal(err)
	}
	want := NewRationalFunc(n1.Mul(qOverP).Add(n2), q)
	if d := sum.Sub(want).Simplify(); !d.IsZero() {
		t.Fatalf("nested-denominator sum is wrong")
	}
	if countPolyMVTerms(sum.Den) > countPolyMVTerms(q) {
		t.Fatalf("sum denominator has %d terms, more than q's %d: the smaller denominator was multiplied in",
			countPolyMVTerms(sum.Den), countPolyMVTerms(q))
	}
}

// vz4t: scalars and binomial monomials invert without the multiplication-matrix solve.
func TestInvertModMinimalPolynomial_ScalarAndMonomial(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	R := brownTestPoly(t, "(a+b*x)*(c+d*x^2)", params)
	minPoly := constructMinimalPolyNthRoot("y", R, 3)
	c := zeroResidueTestRF(t, "(a*x+b)/(c+d*x)", params)
	check := func(a, inv *PolyOverField) {
		t.Helper()
		_, rem, err := PolyDivide(a.Mul(inv), minPoly)
		if err != nil {
			t.Fatal(err)
		}
		if d := normalizePolyOverFieldInput(rem.Sub(NewPolyOverFieldConst(rationalOne))); !d.IsZero() {
			t.Fatalf("a*inv mod minPoly = %s, want 1", rem.String())
		}
	}
	for k := 0; k < 3; k++ {
		var a *PolyOverField
		if k == 0 {
			a = NewPolyOverFieldConst(c)
		} else {
			a = NewPolyOverFieldMonomial("y", c, k)
		}
		inv, ok := invertScalarOrMonomialModMinimalPolynomial(a, minPoly, "y", nil)
		if !ok {
			t.Fatalf("k=%d: fast path declined", k)
		}
		check(a, inv)
	}
	if _, ok := invertScalarOrMonomialModMinimalPolynomial(
		NewPolyOverFieldMonomial("y", c, 1).Add(NewPolyOverFieldConst(rationalOne)), minPoly, "y", nil); ok {
		t.Fatalf("a two-term element must be left to the general solve")
	}
}

// vz4t: the Kummer generator-norm cofactor makes den*C radical-free, and the Q(x)-only scope
// holds.
func TestKummerCofactorByGeneratorNorms(t *testing.T) {
	rads := []monomialRadical{
		{v: "y1", g: cliffsPolyMV(t, "x", nil), d: 3},
		{v: "y2", g: cliffsPolyMV(t, "x+1", nil), d: 2},
	}
	den := NewPolyVar("y1").Add(NewPolyVar("y2")).Add(NewPolyConst(big.NewRat(1, 1)))
	cof, norm, _, ok := kummerCofactorByGeneratorNorms(den, rads)
	if !ok {
		t.Fatalf("generator norms declined")
	}
	prod := reduceRadicalsModTower(den.Mul(cof), rads)
	if d := prod.Sub(norm); !d.IsZero() {
		t.Fatalf("den*C = %s differs from the norm %s", prod.String(), norm.String())
	}
	for _, r := range rads {
		if polyHasVariable(norm, r.v) {
			t.Fatalf("norm still involves %s", r.v)
		}
	}
	if polyHasVariable(norm, radicalZetaVar) || polyHasVariable(cof, radicalZetaVar) {
		t.Fatalf("zeta leaked")
	}
	param := []monomialRadical{{v: "y1", g: cliffsPolyMV(t, "a+b*x", []string{"a", "b"}), d: 3}, rads[1]}
	if !kummerInputsHaveSymbolicCoefficients(polyOne, den, param, "x") {
		t.Fatalf("a parametric radicand must be reported as symbolic")
	}
	if kummerInputsHaveSymbolicCoefficients(polyOne, den, rads, "x") {
		t.Fatalf("a Q(x) tower must not be reported as symbolic")
	}
}

// kj3a: the budgeted resultant declines with ErrCoefficientWorkBudget and is exact otherwise.
func TestResultantWithFieldBudget(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	A := brownTestPoly(t, "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)+x", params)
	B := brownTestPoly(t, "(c*x+d)*(e*x^2+f*x+a)", params)
	exact, err := ResultantWithField(A, B, nil)
	if err != nil {
		t.Fatal(err)
	}
	budgeted, err := ResultantWithFieldBudget(A, B, NewDifferentialField("x"), 1<<30)
	if err != nil {
		t.Fatalf("generous budget: %v", err)
	}
	if d := normalizePolyOverFieldInput(exact.Sub(budgeted)); !d.IsZero() {
		t.Fatalf("budgeted resultant differs from the exact one")
	}
	if _, err := ResultantWithFieldBudget(A, B, NewDifferentialField("x"), 16); !errors.Is(err, ErrCoefficientWorkBudget) {
		t.Fatalf("a 16-bit budget must decline with ErrCoefficientWorkBudget, got %v", err)
	}
}

// PR #131 review: a budgeted call with a nil field must still honour maxBits instead of silently
// falling back to the unbudgeted Resultant (resultantWithFieldBudget's old `if field == nil {
// return Resultant(A, B) }` dropped a positive maxBits). Reachable via IntegrateLogPartGeneral,
// which calls ResultantWithFieldBudget with a nil field.
func TestResultantWithFieldBudget_NilField(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	A := brownTestPoly(t, "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)+x", params)
	B := brownTestPoly(t, "(c*x+d)*(e*x^2+f*x+a)", params)
	exact, err := ResultantWithField(A, B, nil)
	if err != nil {
		t.Fatal(err)
	}
	budgeted, err := ResultantWithFieldBudget(A, B, nil, 1<<30)
	if err != nil {
		t.Fatalf("generous budget: %v", err)
	}
	if d := normalizePolyOverFieldInput(exact.Sub(budgeted)); !d.IsZero() {
		t.Fatalf("budgeted nil-field resultant differs from the exact one")
	}
	if _, err := ResultantWithFieldBudget(A, B, nil, 16); !errors.Is(err, ErrCoefficientWorkBudget) {
		t.Fatalf("a 16-bit budget with a nil field must decline with ErrCoefficientWorkBudget, got %v", err)
	}
}

// fieldWithAlgebraicConstant builds Q(x) with a single algebraic constant s, minimal polynomial
// s^2 - c, for the fieldReductionFingerprint / memo-key tests below.
func fieldWithAlgebraicConstant(t *testing.T, c *big.Rat) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	s := NewPolyVar("s")
	minPoly := s.Mul(s).Sub(NewPolyConst(c))
	if err := field.AddAlgebraicConstant(minPoly, "s", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant(s^2 - %s): %v", c.String(), err)
	}
	return field
}

// PR #131 review: fieldReductionFingerprint must render everything
// reducePolyOverFieldForExactArithmetic reads from a field -- the algebraic constants AND the
// algebraic extensions, in application order -- so that two fields with the same relations
// collapse to the same key and two fields with different relations do not.
func TestFieldReductionFingerprint(t *testing.T) {
	if got := fieldReductionFingerprint(nil); got != "nil" {
		t.Fatalf("nil field fingerprint = %q, want %q", got, "nil")
	}
	if got := fieldReductionFingerprint(NewDifferentialField("x")); got != "plain" {
		t.Fatalf("bare field fingerprint = %q, want %q", got, "plain")
	}

	s2a := fieldWithAlgebraicConstant(t, big.NewRat(2, 1))
	s2b := fieldWithAlgebraicConstant(t, big.NewRat(2, 1))
	s3 := fieldWithAlgebraicConstant(t, big.NewRat(3, 1))
	fp2a, fp2b, fp3 := fieldReductionFingerprint(s2a), fieldReductionFingerprint(s2b), fieldReductionFingerprint(s3)
	if fp2a != fp2b {
		t.Fatalf("two separately built s^2-2 fields must have equal fingerprints: %q vs %q", fp2a, fp2b)
	}
	if fp2a == fp3 {
		t.Fatalf("s^2-2 and s^2-3 fields must have different fingerprints, both %q", fp2a)
	}
	if fp2a == "plain" || fp2a == "nil" {
		t.Fatalf("algebraic-constant field fingerprint = %q, must differ from plain/nil", fp2a)
	}

	radicand1 := brownTestPoly(t, "x^2+1", nil)
	minPoly1 := constructMinimalPolyNthRoot("y", radicand1, 2)
	if minPoly1 == nil {
		t.Fatalf("constructMinimalPolyNthRoot(y^2-(x^2+1)) returned nil")
	}
	e1 := NewDifferentialField("x")
	if err := e1.AddAlgebraicExtension(minPoly1, "y"); err != nil {
		t.Fatalf("AddAlgebraicExtension(y^2-(x^2+1)): %v", err)
	}
	radicand2 := brownTestPoly(t, "x^2+2", nil)
	minPoly2 := constructMinimalPolyNthRoot("y", radicand2, 2)
	if minPoly2 == nil {
		t.Fatalf("constructMinimalPolyNthRoot(y^2-(x^2+2)) returned nil")
	}
	e2 := NewDifferentialField("x")
	if err := e2.AddAlgebraicExtension(minPoly2, "y"); err != nil {
		t.Fatalf("AddAlgebraicExtension(y^2-(x^2+2)): %v", err)
	}
	fpe1, fpe2 := fieldReductionFingerprint(e1), fieldReductionFingerprint(e2)
	if fpe1 == "plain" {
		t.Fatalf("algebraic-extension field fingerprint must differ from plain")
	}
	if fpe1 == fpe2 {
		t.Fatalf("y^2-(x^2+1) and y^2-(x^2+2) extension fields must have different fingerprints, both %q", fpe1)
	}
}

// PR #131 review's scenario: a field mutated in place after an overrun for its ORIGINAL contents
// was memoized. The old key (a bare "plain"/pointer) does not change when the field's algebraic
// constant is replaced, so the memo would wrongly keep returning the stale overrun for the new,
// small-coefficient field. A = z^2 + s^3*z + 1, B = z + s^2: Res_z(A,B) = A(-s^2) reduces (mod
// s^2 = c) to c^2 - c^2*s + 1. With c = 2*10^30 that is ~201 bits (overruns a 64-bit budget); with
// c = 2 it is 5 - 4*s (tiny).
func TestResultantWithFieldBudget_MemoFollowsFieldContents(t *testing.T) {
	sVar := NewPolyVar("s")
	s2 := sVar.Mul(sVar)
	s3 := s2.Mul(sVar)

	A := NewPolyOverFieldMonomial("z", rationalOne, 2).
		Add(NewPolyOverFieldMonomial("z", NewRationalFunc(s3, polyOne), 1)).
		Add(NewPolyOverFieldConst(rationalOne))
	B := NewPolyOverFieldMonomial("z", rationalOne, 1).
		Add(NewPolyOverFieldConst(NewRationalFunc(s2, polyOne)))

	cBig := new(big.Int).Exp(big.NewInt(10), big.NewInt(30), nil)
	cBig.Mul(cBig, big.NewInt(2))
	cRat := new(big.Rat).SetInt(cBig)

	const maxBits = 64
	F := fieldWithAlgebraicConstant(t, cRat)
	if _, err := ResultantWithFieldBudget(A, B, F, maxBits); !errors.Is(err, ErrCoefficientWorkBudget) {
		t.Fatalf("first call (s^2 - 2e30) must overrun the %d-bit budget, got err=%v", maxBits, err)
	}

	// Mutate F IN PLACE: swap its algebraic constant for s^2 - 2. Same A, B, maxBits; the
	// resultant this now computes is tiny.
	small := fieldWithAlgebraicConstant(t, big.NewRat(2, 1))
	F.ConstField.AlgebraicConstants = small.ConstField.AlgebraicConstants

	budgeted, err := ResultantWithFieldBudget(A, B, F, maxBits)
	if err != nil {
		t.Fatalf("second call after mutating F to s^2 - 2 must succeed, got err=%v", err)
	}
	exact, err := ResultantWithField(A, B, F)
	if err != nil {
		t.Fatalf("unbudgeted resultant with the mutated field: %v", err)
	}
	if d := normalizePolyOverFieldInput(exact.Sub(budgeted)); !d.IsZero() {
		t.Fatalf("budgeted resultant after mutation differs from the exact one")
	}
}

// 50fh / f8t8: the public text is "Non-elementary integral" only for the certified family members
// (zero residues, Trager App. A.1 + Liouville + Bronstein Ch.6), and "undecided" for those whose
// residue at infinity is nonzero, where the verdict is the compositum heuristic.
//
// cqd6 / 5fzl: the third case's residue at infinity is nonzero but the parametric infinity-divisor
// torsion decision (parametric_infinity_nontorsion.go) now closes it too: at the first good
// integer specialization of a..f on the max-norm grid, [inf+ - inf-] on the descended sextic
// reduces to two good primes with incompatible mod-p Pell orders (Trager Ch.6 Sec 6.2-6.3,
// Thm 6.4 / Cor 6.5), proving the class non-torsion — so it is now "Non-elementary integral"
// rather than undecided.
func TestAs7dFamilyPublicVerdicts(t *testing.T) {
	params := []string{"a", "b", "c", "d", "e", "f"}
	cases := []struct {
		expr string
		want string
	}{
		{"1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))", "Non-elementary integral"},
		{"sqrt(c+d*x^2)/((a+b*x^2)^(3/2)*(e+f*x^2)^(3/2))", "Non-elementary integral"},
		{"(a+b*x^2)^(3/2)/(sqrt(c+d*x^2)*sqrt(e+f*x^2))", "Non-elementary integral"},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			type out struct {
				text string
				err  error
			}
			r := sqrtCompositumWithTimeout(t, 180*time.Second, func() out {
				o, err := IntegrateExpr(tc.expr, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
				if err != nil {
					return out{"", err}
				}
				return out{publicIntegrationText(o), nil}
			})
			if r.err != nil {
				t.Fatalf("IntegrateExpr: %v", r.err)
			}
			// RUBI batch 20 (Ferratica-khymv): the even three-quadratic-radical integrands are genus 1 in u = x^2 and now get a
			// certified Legendre elliptic answer; that satisfies the pin as a non-elementary verdict does
			// (special_answer_pin_helpers_test.go). An elementary or uncertified answer still fails.
			if r.text != tc.want && !(tc.want == "Non-elementary integral" && specialAnswerCertifies(tc.expr, r.text)) {
				t.Fatalf("public text %q, want %q", r.text, tc.want)
			}
		})
	}
}

// vz4t end to end: the mixed-index parametric compositum with a SUM denominator used to hang in
// the general route's Bareiss solve (and, once that was fixed, in the Kummer route's pieces, the
// scalar inverse, Brown overruns and the constant-field-power check). It must now terminate
// without claiming an elementary answer.
func TestVz4tMixedIndexSumDenominatorTerminates(t *testing.T) {
	expr := "1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x))"
	type out struct {
		res string
		err error
	}
	r := sqrtCompositumWithTimeout(t, 240*time.Second, func() out {
		s, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "e", "f"})
		return out{s, err}
	})
	if r.err == nil && r.res != "" && !IsNoElementaryAnswerOutput(r.res) {
		t.Fatalf("unexpected elementary claim for %s: %q", expr, r.res)
	}
}
