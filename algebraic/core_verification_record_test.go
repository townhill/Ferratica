package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ua9ub: the trace said "Certified verdict: verified elementary primitive" for
// every elementary core result, and most steps verify only against the Hermite remainder h. These
// tests pin the record behind the label: it is set only where the result was differentiated back
// to the integrand, and the label follows it.

func xElement(ext *AlgebraicExtension) *AlgebraicFunction {
	x := polynomial.NewRationalFunc(polynomial.NewPolyVar("x"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(x), ext)
}

func yElement(ext *AlgebraicExtension) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalOne(), 1), ext)
}

func ratElement(ext *AlgebraicExtension, n, d int64) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(n, d))), ext)
}

func TestCoreVerificationRecord_TraceLabelFollowsTheRecord(t *testing.T) {
	t.Run("unrecorded elementary result is labelled unverified", func(t *testing.T) {
		tr := &holoTraceCollector{}
		traceAlgebraicOutcome(tr, &IntegrationResult{IsElementary: true}, nil)
		if v := tr.find("Certified verdict"); v != "" {
			t.Fatalf("an unverified result was traced as a certified verdict: %q", v)
		}
		if tr.find("Unverified (no certificate)|") == "" {
			t.Fatalf("the unverified result was not labelled unverified: %v", tr.steps)
		}
		if e := tr.find("Elementary|"); e == "" || strings.Contains(e, "exact in the function field") {
			t.Fatalf("the elementary step claims exactness for an unverified result: %q", e)
		}
	})
	for name, res := range map[string]*IntegrationResult{
		"core record":                       {IsElementary: true, verifiedInCore: true},
		"exported record (VerifiedExactly)": {IsElementary: true, VerifiedExactly: true},
	} {
		res := res
		t.Run(name+" is labelled certified", func(t *testing.T) {
			tr := &holoTraceCollector{}
			traceAlgebraicOutcome(tr, res, nil)
			if tr.find("Certified verdict|verified elementary primitive") == "" {
				t.Fatalf("a verified result was not traced as a certified verdict: %v", tr.steps)
			}
			if !strings.Contains(tr.find("Elementary|"), "exact in the function field") {
				t.Fatalf("the elementary step of a verified result lost its exactness note: %v", tr.steps)
			}
			if v := tr.find("Unverified"); v != "" {
				t.Fatalf("a verified result was also traced as unverified: %q", v)
			}
		})
	}
	t.Run("a non-elementary result never reads the elementary record", func(t *testing.T) {
		res := &IntegrationResult{IsElementary: false, verifiedInCore: true, VerifiedExactly: true}
		if res.verifiedAgainstIntegrand() {
			t.Fatal("a non-elementary result reported as a verified elementary primitive")
		}
	})
}

// TestCoreVerificationRecord_DecompositionCheck: f = D(g) + h is decided exactly, and every way of
// getting the prefix wrong is caught. The rewrites before Hermite (polynomial-numerator reduction,
// exact-part extraction) hold by construction only, so this check is what ties a step's
// verification against h to the integrand.
func TestCoreVerificationRecord_DecompositionCheck(t *testing.T) {
	f, field := splitIntegrand(t, "x^2/sqrt(1-x^2)")
	ext, D := f.Extension, field.DerivOp
	g := xElement(ext).Mul(yElement(ext)).Scale(polynomial.NewRationalConst(big.NewRat(-1, 2)))
	dg, err := g.Deriv(D)
	if err != nil {
		t.Fatalf("D(g): %v", err)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	h := f.Add(dg.Scale(minusOne))
	if !decomposesExactly(f, g, h, D, field) {
		t.Fatal("the exact decomposition f = D(g) + h was rejected")
	}
	if !decomposesExactly(f, nil, f, D, field) {
		t.Fatal("f = D(0) + f was rejected")
	}
	for name, tc := range map[string]struct{ g, h *AlgebraicFunction }{
		"g off by a factor":    {g.Scale(polynomial.NewRationalConst(big.NewRat(2, 1))), h},
		"h off by a constant":  {g, h.Add(ratElement(ext, 1, 1))},
		"rational part missed": {nil, h},
		"remainder missed":     {g, nil},
	} {
		if decomposesExactly(f, tc.g, tc.h, D, field) {
			t.Errorf("%s: a wrong decomposition was accepted", name)
		}
	}
	other, _ := splitIntegrand(t, "1/sqrt(1-x^2)") // same curve, another extension object
	if decomposesExactly(f, nil, other, D, field) {
		t.Error("elements of another extension object were compared")
	}

	res := &IntegrationResult{IsElementary: true}
	if recordVerifiedOverRemainder(res, f, g.Scale(polynomial.NewRationalConst(big.NewRat(2, 1))), h, D, field); res.verifiedInCore {
		t.Error("a result was recorded verified over a wrong decomposition")
	}
	if recordVerifiedOverRemainder(res, f, g, h, D, field); !res.verifiedInCore {
		t.Error("a result was not recorded over an exact decomposition")
	}
	declined := &IntegrationResult{IsElementary: false}
	if recordVerifiedOverRemainder(declined, f, g, h, D, field); declined.verifiedInCore {
		t.Error("a non-elementary result was recorded verified")
	}
}

// TestCompleteQuadraticRationalLogPart_RecordsOnlyARealCheck: the legacy completion's own test
// differentiates every term with an argument as c·log(v), and its pass-through for arcsin terms
// tests nothing. Neither may be recorded as a verification; the outcome itself is unchanged.
func TestCompleteQuadraticRationalLogPart_RecordsOnlyARealCheck(t *testing.T) {
	type tc struct {
		name, curve string
		h           func(ext *AlgebraicExtension) *AlgebraicFunction
		term        func(ext *AlgebraicExtension) LogTerm
		wantOK      bool
		wantChecked bool
	}
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	oneOverX := func(ext *AlgebraicExtension) *AlgebraicFunction {
		inv, err := xElement(ext).Inv()
		if err != nil {
			t.Fatalf("1/x: %v", err)
		}
		return inv
	}
	oneOverY := func(ext *AlgebraicExtension) *AlgebraicFunction {
		inv, err := yElement(ext).Inv()
		if err != nil {
			t.Fatalf("1/y: %v", err)
		}
		return inv
	}
	cases := []tc{
		{"plain log, checked by the subtraction", "1/sqrt(1+x^2)", oneOverX,
			func(ext *AlgebraicExtension) LogTerm { return LogTerm{Coeff: one, Argument: xElement(ext)} }, true, true},
		{"arctan term subtracted as a log: accepted, not a check", "1/sqrt(1+x^2)", oneOverX,
			func(ext *AlgebraicExtension) LogTerm {
				return LogTerm{Coeff: one, Argument: xElement(ext), IsArctan: true}
			}, true, false},
		{"zero h returned unsubtracted: accepted, not a check", "1/sqrt(1+x^2)",
			func(ext *AlgebraicExtension) *AlgebraicFunction { return ratElement(ext, 0, 1) },
			func(ext *AlgebraicExtension) LogTerm { return LogTerm{Coeff: one, Argument: xElement(ext)} }, true, false},
		{"arcsin pass-through, true derivative", "1/sqrt(1-x^2)", oneOverY,
			func(ext *AlgebraicExtension) LogTerm {
				return LogTerm{Coeff: one, Argument: xElement(ext), IsArcsin: true}
			}, true, true},
		{"arcsin pass-through, wrong coefficient", "1/sqrt(1-x^2)", oneOverY,
			func(ext *AlgebraicExtension) LogTerm {
				return LogTerm{Coeff: two, Argument: xElement(ext), IsArcsin: true}
			}, true, false},
	}
	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			f, field := splitIntegrand(t, c.curve)
			ext := f.Extension
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("basis: %v", err)
			}
			_, ok, checked, err := completeQuadraticRationalLogPart(c.h(ext), []LogTerm{c.term(ext)}, basis, field.DerivOp, field)
			if err != nil {
				t.Fatalf("completion: %v", err)
			}
			if ok != c.wantOK || checked != c.wantChecked {
				t.Fatalf("ok=%v verified=%v, want ok=%v verified=%v", ok, checked, c.wantOK, c.wantChecked)
			}
		})
	}
}

// TestLogTermsCheapToRecord: the record-only check of the rational parameterization traces a
// RootSum only over Q in degree <= 2. A trace over Q(params), over a number field or through a
// quartic residue field ran for minutes on RUBI tangent-chart rows (3 s without the check), so
// those terms are left unrecorded; plain terms always qualify.
func TestLogTermsCheapToRecord(t *testing.T) {
	f, field := splitIntegrand(t, "1/sqrt(1+x^2)")
	ext := f.Extension
	poly := func(s string, n, d int64, deg int) *polynomial.PolyOverField {
		// n/d * s^deg + 1 in the root variable s.
		return polynomial.NewPolyOverFieldMonomial(s, polynomial.NewRationalConst(big.NewRat(n, d)), deg).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	}
	param := polynomial.NewRationalFunc(polynomial.NewPolyVar("a"), polynomial.NewPolyConst(big.NewRat(1, 1)))
	rootSum := func(P *polynomial.PolyOverField, arg *AlgebraicFunction) LogTerm {
		return LogTerm{CoeffPoly: P, Argument: arg}
	}
	xPlusY := xElement(ext).Add(yElement(ext))
	aTimesY := yElement(ext).Scale(param)
	cases := []struct {
		name  string
		terms []LogTerm
		field *polynomial.DifferentialField
		want  bool
	}{
		{"plain log with a parameter", []LogTerm{{Coeff: param, Argument: aTimesY}}, field, true},
		{"quadratic RootSum over Q", []LogTerm{rootSum(poly("z", -2, 1, 2), xPlusY)}, field, true},
		{"quartic RootSum over Q", []LogTerm{rootSum(poly("z", 8, 1, 4), xPlusY)}, field, false},
		{"quadratic RootSum, parameter in the argument", []LogTerm{rootSum(poly("z", -2, 1, 2), aTimesY)}, field, false},
		{"quadratic RootSum, parameter in the residue polynomial",
			[]LogTerm{rootSum(polynomial.NewPolyOverFieldMonomial("z", param, 2).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())), xPlusY)},
			field, false},
		{"RootSum behind a quartic VerifyAs form",
			[]LogTerm{{CoeffPoly: poly("z", -2, 1, 2), Argument: xPlusY, VerifyAs: []LogTerm{rootSum(poly("z", 8, 1, 4), xPlusY)}}},
			field, false},
	}
	for _, c := range cases {
		if got := logTermsCheapToRecord(c.terms, ext, c.field); got != c.want {
			t.Errorf("%s: cheap=%v, want %v", c.name, got, c.want)
		}
	}
	_, fieldI := splitIntegrand(t, "1/((x+sqrt(2))*sqrt(1+x^2))")
	if !fieldI.HasAlgebraicConstants() {
		t.Fatal("test setup: expected an algebraic constant in the field of 1/((x+sqrt(2))*sqrt(1+x^2))")
	}
	if logTermsCheapToRecord([]LogTerm{rootSum(poly("z", -2, 1, 2), xPlusY)}, ext, fieldI) {
		t.Error("a RootSum over a field with algebraic constants was accepted for the record-only check")
	}
}

// TestCoreVerificationRecord_RoutesRecordOnlyWhatTheyVerify runs the pipeline over integrands that
// reach different acceptance sites (the legacy and trace completions of the quadratic log part, the
// rational parameterization, the degree-3 gate, the residue-free and Pell routes at infinity, the
// hyperelliptic route over Q(params)) and checks the record against an independent exact
// differentiation of the whole result against f. The squarefree-model transport does not
// differentiate its transported answer, so it is not recorded, and its trace says so.
func TestCoreVerificationRecord_RoutesRecordOnlyWhatTheyVerify(t *testing.T) {
	cases := []struct {
		expr         string
		wantRecorded bool
	}{
		{"1/sqrt(1-x^2)", true},
		{"x^2/sqrt(1-x^2)", true},
		{"sqrt(x^2+1)", true},
		{"1/(x*sqrt(x^2+1))", true},
		{"1/((x+1)*sqrt(x^2+1))", true},
		{"sqrt(x+1)/x", true},
		{"sqrt(a+b*x)", true},
		{"x/(x+1)^(1/3)", true},
		{"1/sqrt(a-x^2)", true},
		{"((x-1)^2*(x+1))^(1/3)/x^2", true},
		{"1/(x*sqrt(1-x^3))", true},
		{"(3*x^4+4*x)/sqrt(x^4+2*x)", true},
		{"x/sqrt(x^4+10*x^2-96*x-71)", true},
		{"x^2/sqrt(x^6+c^3)", true},
		{"sqrt(x^2+a)/(x*(x-1))", true},
		{"sqrt(x^2*(x+1))/x", false},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			f, field := splitIntegrand(t, c.expr)
			res, err := IntegrateWithFieldTraced(f, nil, field.DerivOp, field, nil)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("expected an elementary result, got res=%v err=%v", res, err)
			}
			if got := res.verifiedAgainstIntegrand(); got != c.wantRecorded {
				t.Fatalf("recorded=%v, want %v", got, c.wantRecorded)
			}
			basis, err := ComputeIntegralBasis(f.Extension)
			if err != nil {
				t.Fatalf("basis: %v", err)
			}
			// The record must never claim more than an independent check of the whole result.
			if !verifyIntegrationResultExactly(f, res, basis, field.DerivOp, field) {
				t.Fatalf("the result does not differentiate back to the integrand (recorded=%v)", res.verifiedAgainstIntegrand())
			}
			tr := &holoTraceCollector{}
			traceAlgebraicOutcome(tr, res, nil)
			if certified := tr.find("Certified verdict|") != ""; certified != c.wantRecorded {
				t.Fatalf("trace certified=%v, want %v: %v", certified, c.wantRecorded, tr.steps)
			}
		})
	}
}
