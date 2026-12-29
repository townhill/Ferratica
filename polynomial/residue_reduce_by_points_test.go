package polynomial

import (
	"errors"
	"strings"
	"testing"
)

// The residue criterion from evaluation points (residue_reduce_by_points.go, Ferratica-zm7jq).

// pointsField is Q(x)(t1)(t2) with t1 = log(x), t2 = log(x+1), after the radicals given (name, radicand,
// index) and with the constants declared as parameters.
func pointsField(t *testing.T, radicals [][3]string, params ...string) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	for _, r := range radicals {
		index := map[string]int{"2": 2, "3": 3}[r[2]]
		rel := NewPolyOverFieldMonomial(r[0], rationalOne, index).Add(NewPolyOverFieldConst(mustParseRational(t, r[1]).Neg()))
		if err := field.AddAlgebraicExtension(rel, r[0]); err != nil {
			t.Fatal(err)
		}
	}
	if err := field.AddLogExtension(mustParseRational(t, "x"), "t1"); err != nil {
		t.Fatal(err)
	}
	if err := field.AddLogExtension(mustParseRational(t, "x + 1"), "t2"); err != nil {
		t.Fatal(err)
	}
	field.SyncDerivationFromExtensions()
	field.FreeParameters = NewParameterRegistry(params...)
	return field
}

// pointsFraction writes f as a fraction of polynomials in t2.
func pointsFraction(t *testing.T, f *RationalFunc) (num, den *PolyOverField) {
	t.Helper()
	f = f.Simplify()
	num, e1 := PolyMVToPolyOverFieldSafe(f.Num, "t2")
	den, e2 := PolyMVToPolyOverFieldSafe(f.Den, "t2")
	if e1 != nil || e2 != nil {
		t.Fatalf("%v is not a fraction in t2: %v %v", f, e1, e2)
	}
	return num, den
}

// logPartsDifferentiateTo checks sum over the roots of c*D(g)/g = f exactly in the field.
func logPartsDifferentiateTo(t *testing.T, parts []LogPart, f *RationalFunc, field *DifferentialField) {
	t.Helper()
	n, d, err := differentiateLogParts(parts, field.DerivOp, field)
	if err != nil {
		t.Fatalf("differentiating the log parts: %v", err)
	}
	got, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
	if err != nil {
		t.Fatal(err)
	}
	if !IsZeroInField(got.Sub(f).Simplify(), field) {
		t.Fatalf("the log parts differentiate to %v, want %v", got, f)
	}
}

func logDerivative(field *DifferentialField, u *RationalFunc) *RationalFunc {
	return field.DerivOp.DerivRationalFunc(u).Div(u).Simplify()
}

func arctanDerivative(field *DifferentialField, u *RationalFunc) *RationalFunc {
	return field.DerivOp.DerivRationalFunc(u).Div(rationalOne.Add(u.Mul(u))).Simplify()
}

// D(atan(u*v)) with u and v from different generators: the residues are the roots of 4z^2 + 1, whatever
// the coefficient field. Over Q(x)(log x) the resultant over k(z) left its work budget.
func TestResiduesAtPointsArctangentOfAProduct(t *testing.T) {
	for _, tc := range []struct {
		name     string
		radicals [][3]string
		u        string
	}{
		{"two logarithms", nil, "t1*t2"},
		{"logarithms and x", nil, "(x^2 + 1)*t1*t2 + x"},
		{"a square root below", [][3]string{{"y1", "x + 1", "2"}}, "y1*t2"},
		{"a cube root below", [][3]string{{"y1", "x + 2", "3"}}, "y1*t1*t2"},
		{"two radicals below", [][3]string{{"y1", "x + 1", "2"}, {"y2", "x + 2", "3"}}, "y1*y2*t2"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			field := pointsField(t, tc.radicals)
			f := arctanDerivative(field, mustParseRational(t, tc.u))
			num, den := pointsFraction(t, f)
			before := residueAtPointsDecisions.Load()
			got := residueReduceAtPoints(num, den, field.DerivOp, field, "t2")
			if got == nil || !got.elementary || got.cert != nil || len(got.parts) != 1 {
				t.Fatalf("got %+v", got)
			}
			if residueAtPointsDecisions.Load() != before+1 {
				t.Fatal("the decision was not counted")
			}
			q := got.parts[0].CoeffPoly
			if q.Degree() != 2 || !getCoeffAtDegree(q, 1).IsZero() ||
				!getCoeffAtDegree(q, 2).Sub(getCoeffAtDegree(q, 0).Mul(NewRationalFuncFromInt(4))).IsZero() {
				t.Fatalf("the residue polynomial is %v, want a multiple of 4z^2 + 1", q)
			}
			logPartsDifferentiateTo(t, got.parts, f, field)
		})
	}
}

// Rational residues, a parameter as a residue, and a repeated residue.
func TestResiduesAtPointsLogarithms(t *testing.T) {
	field := pointsField(t, nil, "a")
	t1, t2 := mustParseRational(t, "t1"), mustParseRational(t, "t2")
	a := mustParseRational(t, "a")
	for name, f := range map[string]*RationalFunc{
		"residues 1 and a":   logDerivative(field, t2.Sub(t1)).Add(a.Mul(logDerivative(field, t2.Add(t1)))),
		"a repeated residue": logDerivative(field, t2.Sub(t1)).Add(logDerivative(field, t2.Add(t1).Add(mustParseRational(t, "x")))),
		"residues a and -a":  a.Mul(logDerivative(field, t2.Sub(t1))).Sub(a.Mul(logDerivative(field, t2.Add(t1)))),
		"residue 2/3":        mustParseRational(t, "2/3").Mul(logDerivative(field, t2.Mul(t2).Add(t1))),
	} {
		t.Run(name, func(t *testing.T) {
			num, den := pointsFraction(t, f)
			got := residueReduceAtPoints(num, den, field.DerivOp, field, "t2")
			if got == nil || !got.elementary || got.cert != nil {
				t.Fatalf("got %+v", got)
			}
			logPartsDifferentiateTo(t, got.parts, f, field)
		})
	}
}

// A residue that is not a constant is a proof (Theorem 5.6.1(ii)); the terms of the constant residues are
// still returned over a purely transcendental coefficient field.
func TestResiduesAtPointsNonconstantResidue(t *testing.T) {
	field := pointsField(t, nil, "a")
	t1, t2 := mustParseRational(t, "t1"), mustParseRational(t, "t2")
	one := logDerivative(field, t2.Add(t1))
	for _, tc := range []struct {
		name  string
		f     *RationalFunc
		parts int
	}{
		{"1/(t2^2 + t1)", mustParseRational(t, "1/(t2^2 + t1)"), 0},
		{"a parameter in the denominator", mustParseRational(t, "1/(t2^2 + a*t1)"), 0},
		{"with a constant residue", one.Add(mustParseRational(t, "1/(t2 + x)")), 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			num, den := pointsFraction(t, tc.f)
			got := residueReduceAtPoints(num, den, field.DerivOp, field, "t2")
			if got == nil || got.elementary || got.cert == nil || !strings.Contains(got.cert.Theorem, "5.6.1") {
				t.Fatalf("got %+v", got)
			}
			if len(got.parts) != tc.parts {
				t.Fatalf("%d log parts, want %d", len(got.parts), tc.parts)
			}
			if tc.parts == 1 {
				logPartsDifferentiateTo(t, got.parts, one, field)
			}
		})
	}
}

// Over radicals a constant of the field is algebraic of degree at most the product of the indices, so more
// values than that at points modulo one prime prove that a coefficient is not a constant.
func TestResiduesAtPointsNonconstantResidueOverRadicals(t *testing.T) {
	field := pointsField(t, [][3]string{{"y1", "x + 1", "2"}})
	num, den := pointsFraction(t, mustParseRational(t, "1/(t2^2 - y1)"))
	got := residueReduceAtPoints(num, den, field.DerivOp, field, "t2")
	if got == nil || got.elementary || got.cert == nil || !strings.Contains(got.cert.Statement, "a constant takes at most 2") {
		t.Fatalf("got %+v", got)
	}

	// y1^2 = x and y2^2 = 4x do not define a field: no verdict.
	dependent := pointsField(t, [][3]string{{"y1", "x", "2"}, {"y2", "4*x", "2"}})
	num, den = pointsFraction(t, mustParseRational(t, "1/(t2^2 - y1*y2 - y1)"))
	if got := residueReduceAtPoints(num, den, dependent.DerivOp, dependent, "t2"); got != nil && !got.elementary {
		t.Fatalf("a verdict over radicals that do not define a field: %+v", got)
	}
}

// What the route leaves to the remainder sequence.
func TestResiduesAtPointsDeclines(t *testing.T) {
	field := pointsField(t, nil)
	// One generator below t: the remainder sequence over k(z) is cheap there.
	single := NewDifferentialField("x")
	if err := single.AddLogExtension(mustParseRational(t, "x"), "t2"); err != nil {
		t.Fatal(err)
	}
	single.SyncDerivationFromExtensions()
	num, den := pointsFraction(t, mustParseRational(t, "1/(t2^2 + x)"))
	if got := residueReduceAtPoints(num, den, single.DerivOp, single, "t2"); got != nil {
		t.Fatalf("one generator: got %+v", got)
	}
	// Not a proper fraction.
	k := &algebraicFieldArith{}
	improper := NewPolyOverFieldMonomial("t2", rationalOne, 2)
	d := NewPolyOverFieldMonomial("t2", rationalOne, 2).Add(NewPolyOverFieldConst(mustParseRational(t, "t1")))
	if _, _, _, err := k.residuesByPoints(improper, d, field.DerivOp, field, "z", true); !errors.Is(err, errResiduesByPoints) {
		t.Fatalf("an improper fraction: %v", err)
	}
	// A zero numerator has no residues to find.
	if got := residueReduceAtPoints(NewPolyOverFieldZero(), d, field.DerivOp, field, "t2"); got != nil {
		t.Fatalf("zero numerator: got %+v", got)
	}
}

// The proof step: q(a/Dd) = 0 modulo d holds for the residue polynomial and fails for any other, and the
// log arguments must account for every pole.
func TestResiduesAtPointsCandidateIsProved(t *testing.T) {
	field := pointsField(t, nil)
	f := arctanDerivative(field, mustParseRational(t, "t1*t2"))
	num, den := pointsFraction(t, f)
	k := &algebraicFieldArith{}
	d, err := k.monic(den)
	if err != nil {
		t.Fatal(err)
	}
	a, err := k.canonPoly(num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv())))
	if err != nil {
		t.Fatal(err)
	}
	dd, err := field.DerivOp.DerivPolyOverField(d)
	if err != nil {
		t.Fatal(err)
	}
	z2 := NewPolyOverFieldMonomial("z", rationalOne, 2)
	right := z2.Add(NewPolyOverFieldConst(mustParseRational(t, "1/4")))
	for _, tc := range []struct {
		q    *PolyOverField
		want bool
	}{
		{right, true},
		{right.Mul(NewPolyOverFieldMonomial("z", rationalOne, 1)), true}, // a multiple still vanishes
		{z2.Add(NewPolyOverFieldConst(mustParseRational(t, "1/3"))), false},
		{z2.Sub(NewPolyOverFieldConst(mustParseRational(t, "1/4"))), false},
		{NewPolyOverFieldMonomial("z", rationalOne, 1).Add(NewPolyOverFieldConst(mustParseRational(t, "1/2"))), false},
	} {
		got, err := k.vanishesAtResidues(tc.q, a, dd, d)
		if err != nil || got != tc.want {
			t.Errorf("q = %v: vanishes %v (%v), want %v", tc.q, got, err, tc.want)
		}
	}
	if _, err := k.residuePartsAt(a, d, dd, z2.Add(NewPolyOverFieldConst(mustParseRational(t, "1/3"))), field, "z", true); !errors.Is(err, errResiduesByPoints) {
		t.Errorf("a wrong candidate was not refused: %v", err)
	}
	// Only one of two residues: the arguments cover half of the poles.
	two := logDerivative(field, mustParseRational(t, "t2 - t1")).Add(mustParseRational(t, "2").Mul(logDerivative(field, mustParseRational(t, "t2 + t1"))))
	num, den = pointsFraction(t, two)
	if d, err = k.monic(den); err != nil {
		t.Fatal(err)
	}
	if a, err = k.canonPoly(num.Mul(NewPolyOverFieldConst(den.LeadingCoeff().Inv()))); err != nil {
		t.Fatal(err)
	}
	if dd, err = field.DerivOp.DerivPolyOverField(d); err != nil {
		t.Fatal(err)
	}
	onlyOne := NewPolyOverFieldMonomial("z", rationalOne, 2).Sub(NewPolyOverFieldMonomial("z", mustParseRational(t, "2"), 1)).Add(NewPolyOverFieldConst(rationalOne)) // (z-1)^2
	if _, err := k.residuePartsAt(a, d, dd, onlyOne, field, "z", true); !errors.Is(err, errResiduesByPoints) {
		t.Errorf("a candidate that misses the residue 2 was not refused: %v", err)
	}
}

// The whole pipeline on derivatives whose residue polynomial the remainder sequence did not reach.
func TestResiduesAtPointsInThePipeline(t *testing.T) {
	for _, antiderivative := range []string{
		"atan(log(x*(x-3)+5)*tan(x))",
		"atan(atan(x+2)*log(log(x+5)+4))",
		"atan(log(tan(x)+1)*(x+2))",
		"atan(log(x-1)*log((2*x+3)^2+3))",
		"atan((x+1)*atan(atan(x+2)))",
		"log(log(x)*tan(x)+exp(x))",
	} {
		t.Run(antiderivative, func(t *testing.T) {
			integrand, err := DifferentiateString(antiderivative, "x")
			if err != nil {
				t.Fatal(err)
			}
			before := residueAtPointsDecisions.Load()
			outcome, err := IntegrateExpr(integrand, "x", nil)
			if err != nil || outcome == nil {
				t.Fatal(err)
			}
			if outcome.Semantics != IntegrationSemanticProvedElementary {
				t.Errorf("%s, answer %s", outcome.Semantics, outcome.Formatted)
			}
			if residueAtPointsDecisions.Load() == before {
				t.Error("the residues were not decided at evaluation points")
			}
		})
	}
}
