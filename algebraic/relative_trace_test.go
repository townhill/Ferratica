package algebraic

import (
	"math/big"
	"testing"

	"ferratica/parser"
	"ferratica/polynomial"
)

// quadraticConstantField returns a differential field carrying exactly one algebraic constant,
// sqrt(3), together with its variable name and sqrt(3) as a RationalFunc.
func quadraticConstantField(t *testing.T) (*polynomial.DifferentialField, string, *polynomial.RationalFunc) {
	t.Helper()
	parsed, errs := parser.Parse("sqrt(3)*x")
	if len(errs) > 0 {
		t.Fatalf("parse failed: %v", errs[0])
	}
	builder := polynomial.NewFieldBuilder("x")
	builder.SetPromoteNumericRadicalsToConstantField(true)
	if _, _, err := builder.BuildFraction(parsed); err != nil {
		t.Fatalf("field build failed: %v", err)
	}
	field := builder.Field
	if field.ConstField == nil || len(field.ConstField.AlgebraicConstants) != 1 {
		t.Fatalf("expected exactly one algebraic constant, got %+v", field.ConstField)
	}
	constVar := field.ConstField.AlgebraicConstants[0].MinimalPoly.Var
	if constVar == "" {
		t.Fatal("algebraic constant has no variable")
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	return field, constVar, polynomial.NewRationalFunc(polynomial.NewPolyVar(constVar), one)
}

// TestKIsZeroUsesTheConstantRelation pins the exact zero test that makes relative arithmetic
// sound: alpha^2 - 3 is a nonzero expression over Q(alpha) but IS zero in K = Q(sqrt3). Without
// the canonical power-basis form, every downstream comparison would be unreliable.
func TestKIsZeroUsesTheConstantRelation(t *testing.T) {
	field, _, sqrt3 := quadraticConstantField(t)

	rel := sqrt3.Mul(sqrt3).Sub(polynomial.NewRationalConst(big.NewRat(3, 1))) // alpha^2 - 3
	zero, err := kIsZero(rel, field)
	if err != nil {
		t.Fatalf("kIsZero: %v", err)
	}
	if !zero {
		t.Fatalf("alpha^2-3 not recognized as zero in K = Q(sqrt3)")
	}

	// A genuinely nonzero element must not be swallowed.
	nonzero, err := kIsZero(sqrt3, field)
	if err != nil {
		t.Fatalf("kIsZero: %v", err)
	}
	if nonzero {
		t.Fatal("sqrt3 reported zero; the zero test is degenerate")
	}
}

// TestResidueRootPowerSumsOverKHandValues pins the K-valued Newton recurrence against values
// computed by hand for P(z) = z^2 - (2+sqrt3) z + 1 over K = Q(sqrt3):
//
//	p_0 = 2
//	p_1 = sum of roots      = 2 + sqrt3
//	p_2 = p_1^2 - 2*prod    = (2+sqrt3)^2 - 2 = 4 + 4sqrt3 + 3 - 2 = 5 + 4sqrt3
//
// These are elements of K, not of Q -- which is the whole point: the absolute routine cannot
// even represent them.
func TestResidueRootPowerSumsOverKHandValues(t *testing.T) {
	field, _, sqrt3 := quadraticConstantField(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))

	// P = z^2 - (2+sqrt3) z + 1
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", two.Add(sqrt3).Neg(), 1)).
		Add(polynomial.NewPolyOverFieldConst(one))

	sums, err := residueRootPowerSumsOverK(P, 2, field)
	if err != nil {
		t.Fatalf("residueRootPowerSumsOverK: %v", err)
	}
	if len(sums) != 3 {
		t.Fatalf("got %d power sums, want 3", len(sums))
	}

	want := []*polynomial.RationalFunc{
		two,
		two.Add(sqrt3),
		polynomial.NewRationalConst(big.NewRat(5, 1)).
			Add(sqrt3.Mul(polynomial.NewRationalConst(big.NewRat(4, 1)))),
	}
	labels := []string{"p0 = 2", "p1 = 2+sqrt3", "p2 = 5+4*sqrt3"}
	for i, w := range want {
		diff := sums[i].Sub(w)
		zero, zerr := kIsZero(diff, field)
		if zerr != nil {
			t.Fatalf("%s: kIsZero: %v", labels[i], zerr)
		}
		if !zero {
			t.Fatalf("%s: got %v", labels[i], sums[i])
		}
	}
}

// TestResidueRootPowerSumsOverKMatchesRationalRoutine cross-checks the new K-valued recurrence
// against the trusted rational one on polynomials whose coefficients happen to lie in Q. The two
// implementations are independent, so agreement on the overlap is real evidence that the
// generalization did not perturb the recurrence -- in particular the "i = k term is REPLACED by
// k*e_k" subtlety.
func TestResidueRootPowerSumsOverKMatchesRationalRoutine(t *testing.T) {
	field, _, _ := quadraticConstantField(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	konst := func(c int64) *polynomial.PolyOverField {
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(c, 1)))
	}

	cases := []*polynomial.PolyOverField{
		// z^2 + z + 1
		polynomial.NewPolyOverFieldMonomial("z", one, 2).
			Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).Add(konst(1)),
		// z^3 - 2
		polynomial.NewPolyOverFieldMonomial("z", one, 3).Add(konst(-2)),
		// 343 z^6 + 49 z^3 + 4  (the non-monic case the rational routine pins by hand)
		polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(343, 1)), 6).
			Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(49, 1)), 3)).
			Add(konst(4)),
		// z^4 - (4/27) z^2 - 1/8748  (the descent polynomial from the target's residue orbit)
		polynomial.NewPolyOverFieldMonomial("z", one, 4).
			Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(-4, 27)), 2)).
			Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-1, 8748)))),
	}

	for ci, P := range cases {
		upTo := P.Degree()
		wantQ, err := residueRootPowerSums(P, upTo)
		if err != nil {
			t.Fatalf("case %d: rational power sums: %v", ci, err)
		}
		gotK, err := residueRootPowerSumsOverK(P, upTo, field)
		if err != nil {
			t.Fatalf("case %d: K power sums: %v", ci, err)
		}
		if len(gotK) != len(wantQ) {
			t.Fatalf("case %d: got %d sums, want %d", ci, len(gotK), len(wantQ))
		}
		for k := range wantQ {
			diff := gotK[k].Sub(polynomial.NewRationalConst(new(big.Rat).Set(wantQ[k])))
			zero, zerr := kIsZero(diff, field)
			if zerr != nil {
				t.Fatalf("case %d p%d: kIsZero: %v", ci, k, zerr)
			}
			if !zero {
				t.Fatalf("case %d: p%d = %v, rational routine says %v", ci, k, gotK[k], wantQ[k])
			}
		}
	}
}

// TestTraceOverPKMatchesRationalTraceOnQ cross-checks the relative trace contraction against the
// trusted rational one for a coefficient and polynomial that both lie over Q. Tr_{L/K} and
// Tr_{L/Q} coincide exactly when K = Q, so any divergence here is an implementation error rather
// than a mathematical difference.
func TestTraceOverPKMatchesRationalTraceOnQ(t *testing.T) {
	field, _, _ := quadraticConstantField(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")
	oneMV := polynomial.NewPolyConst(big.NewRat(1, 1))

	// P = z^2 + z + 1 over Q.
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldMonomial("z", one, 1)).
		Add(polynomial.NewPolyOverFieldConst(one))

	sumsQ, err := residueRootPowerSums(P, P.Degree())
	if err != nil {
		t.Fatalf("rational power sums: %v", err)
	}
	sumsK, err := residueRootPowerSumsOverK(P, P.Degree(), field)
	if err != nil {
		t.Fatalf("K power sums: %v", err)
	}

	// Coefficients to trace: z, z^2, a z-free value, and one with an x-dependent denominator.
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), oneMV)
	cases := []*polynomial.RationalFunc{
		z,
		z.Mul(z),
		polynomial.NewRationalConst(big.NewRat(7, 3)),
		z.Mul(polynomial.NewRationalFunc(oneMV, x.Add(oneMV))),
	}

	for ci, c := range cases {
		wantRF, werr := traceRationalFuncOverP(c, P, "z", sumsQ)
		if werr != nil {
			t.Fatalf("case %d: rational trace: %v", ci, werr)
		}
		gotRF, gerr := traceRationalFuncOverPK(c, P, "z", sumsK, field)
		if gerr != nil {
			t.Fatalf("case %d: relative trace: %v", ci, gerr)
		}
		zero, zerr := kIsZero(gotRF.Sub(wantRF), field)
		if zerr != nil {
			t.Fatalf("case %d: kIsZero: %v", ci, zerr)
		}
		if !zero {
			t.Fatalf("case %d: relative trace %v != rational trace %v", ci, gotRF, wantRF)
		}
	}
}

// TestRelativeTraceOnKCoefficientPolynomial exercises the case that motivates the whole relative
// apparatus: a residue polynomial whose coefficients genuinely leave Q.
//
// Take P(z) = z^2 - sqrt3 over K = Q(sqrt3). Its roots are the two square roots of sqrt3, i.e.
// +-3^(1/4), which do NOT lie in K -- so [L:K] = 2 and L = K(3^(1/4)), the very field the RUBI
// answer for the target lives in. By hand:
//
//	p_0 = 2                       (the relative degree)
//	p_1 = sum of roots     = 0
//	p_2 = sum of squares   = 2*sqrt3
//
// and hence Tr_{L/K}(1) = 2, Tr_{L/K}(z) = 0, Tr_{L/K}(z^2) = 2*sqrt3.
//
// The last value is the point of the exercise: it is an element of K \ Q. The absolute routine
// cannot even represent it -- residueRootPowerSums rejects P outright because its coefficients
// are not rational -- which is exactly why an absolute trace collapses the target into Q(x,y).
func TestRelativeTraceOnKCoefficientPolynomial(t *testing.T) {
	field, _, sqrt3 := quadraticConstantField(t)
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	oneMV := polynomial.NewPolyConst(big.NewRat(1, 1))

	// P = z^2 - sqrt3
	P := polynomial.NewPolyOverFieldMonomial("z", one, 2).
		Add(polynomial.NewPolyOverFieldConst(sqrt3.Neg()))

	// The absolute routine must refuse this polynomial; if it ever accepts it, it would be
	// silently computing the wrong trace.
	if _, err := residueRootPowerSums(P, 2); err == nil {
		t.Fatal("the rational power-sum routine accepted a K-coefficient polynomial; " +
			"it would compute Tr_{L/Q} where Tr_{L/K} is required")
	}

	sums, err := residueRootPowerSumsOverK(P, 2, field)
	if err != nil {
		t.Fatalf("residueRootPowerSumsOverK: %v", err)
	}
	wantSums := []*polynomial.RationalFunc{
		polynomial.NewRationalConst(big.NewRat(2, 1)),
		polynomial.NewRationalZero(),
		sqrt3.Mul(polynomial.NewRationalConst(big.NewRat(2, 1))),
	}
	for i, w := range wantSums {
		zero, zerr := kIsZero(sums[i].Sub(w), field)
		if zerr != nil {
			t.Fatalf("p%d: kIsZero: %v", i, zerr)
		}
		if !zero {
			t.Fatalf("p%d = %v, want %v", i, sums[i], w)
		}
	}

	// Trace the same three coefficients through the contraction.
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar("z"), oneMV)
	cases := []struct {
		name string
		c    *polynomial.RationalFunc
		want *polynomial.RationalFunc
	}{
		{"Tr(1) = 2", one, polynomial.NewRationalConst(big.NewRat(2, 1))},
		{"Tr(z) = 0", z, polynomial.NewRationalZero()},
		{"Tr(z^2) = 2*sqrt3", z.Mul(z), sqrt3.Mul(polynomial.NewRationalConst(big.NewRat(2, 1)))},
	}
	for _, tc := range cases {
		got, gerr := traceRationalFuncOverPK(tc.c, P, "z", sums, field)
		if gerr != nil {
			t.Fatalf("%s: %v", tc.name, gerr)
		}
		zero, zerr := kIsZero(got.Sub(tc.want), field)
		if zerr != nil {
			t.Fatalf("%s: kIsZero: %v", tc.name, zerr)
		}
		if !zero {
			t.Fatalf("%s: got %v", tc.name, got)
		}
	}

	// Tr(z^2) must genuinely mention the constant: a relative trace lands in K, not in Q.
	trZ2, err := traceRationalFuncOverPK(z.Mul(z), P, "z", sums, field)
	if err != nil {
		t.Fatalf("Tr(z^2): %v", err)
	}
	if !rationalFuncDependsOnVarName(trZ2, field.ConstField.AlgebraicConstants[0].MinimalPoly.Var) {
		t.Fatalf("Tr_{L/K}(z^2) = %v does not mention the constant; it collapsed into Q, which is "+
			"the absolute-trace failure this machinery exists to avoid", trZ2)
	}
}
