package polynomial

import (
	"testing"
	"time"
)

// r2v09NestedConstantField is Q(c)(y)(x) with c^2 = 2048 an algebraic constant of the
// ConstantFieldSpec and y^2 = 2/c an algebraic extension with a constant minimal polynomial:
// the tower the field builder makes for sqrt(2/sqrt(2048)), the constant of int(dx/(x^4+2)).
func r2v09NestedConstantField(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	if err := field.AddAlgebraicConstant(mustParseRational(t, "c^2 - 2048").Num, "c", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 2).Add(NewPolyOverFieldConst(mustParseRational(t, "-2/c")))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("AddAlgebraicExtension: %v", err)
	}
	return field
}

func TestConstantTowerReadsConstantsAndConstantExtensions(t *testing.T) {
	// Arrange
	field := r2v09NestedConstantField(t)

	// Act
	tower := newConstantTower(field)

	// Assert
	if tower == nil {
		t.Fatal("no constant tower for Q(c)(y)")
	}
	if len(tower.generators) != 2 || tower.generators[0].name != "y" || tower.generators[1].name != "c" {
		t.Fatalf("generators = %+v, want y (top) then c", tower.generators)
	}
	if len(tower.functionVars) != 0 {
		t.Fatalf("function generators = %v, want none", tower.functionVars)
	}
}

func TestConstantTowerHasNoGeneratorsOverQ(t *testing.T) {
	if tower := newConstantTower(NewDifferentialField("x")); tower != nil {
		t.Fatalf("Q(x) has no algebraic constant, got %+v", tower.generators)
	}
	if _, ok := NormalizeRationalFuncOverConstantTower(mustParseRational(t, "1/x"), NewDifferentialField("x")); ok {
		t.Fatal("the normal form must decline when the field has no algebraic constant")
	}
}

// Two spellings of one element of K(x) must have the same normal form. Each pair differs by a
// factor that cancels only modulo y^2 = 2/c, c^2 = 2048, so RationalFunc.Simplify leaves both
// as they are.
func TestConstantTowerNormalFormIdentifiesSpellings(t *testing.T) {
	field := r2v09NestedConstantField(t)
	tower := newConstantTower(field)
	cases := []struct {
		name, a, b string
	}{
		{
			name: "quadratic factor of x^4+2, multiplied by c*x^2 - 8*y*c*x - 64",
			a:    "4*y/(x^2 - 8*y*x + 32*y^2)",
			b:    "(4*y*c*x^2 - 64*x - 256*y)/((x^4 - 16*y*x^3 - 2)*c + 128*x^2)",
		},
		{
			name: "the conjugate factor",
			a:    "-4*y/(x^2 + 8*y*x + 32*y^2)",
			b:    "(-4*y*c*x^2 - 64*x + 256*y)/((x^4 + 16*y*x^3 - 2)*c + 128*x^2)",
		},
		{
			name: "x^4+2 written with y^2 unreduced",
			a:    "(-16*y*c*x^2 + 1024*y)/(c*(x^4 + 2))",
			b:    "(-16*y*x^2*c^2 + 1024*y*c)/((x^4 - 64*y^2*x^2)*c^2 + 128*x^2*c + 4096)",
		},
		{
			name: "a constant: y^4 = 1/512",
			a:    "1/512",
			b:    "y^4",
		},
		{
			name: "inverse of a constant",
			a:    "1/y",
			b:    "y*c/2",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Arrange
			a, b := mustParseRational(t, tc.a), mustParseRational(t, tc.b)

			// Act
			na, okA := tower.normalize(a)
			nb, okB := tower.normalize(b)

			// Assert
			if !okA || !okB {
				t.Fatalf("normal form declined: %v %v", okA, okB)
			}
			if na.String() != nb.String() {
				t.Fatalf("normal forms differ:\n  %s\n  %s", na, nb)
			}
			for _, v := range rdeSortedVariables(NewRationalFunc(na.Den, polyOne)) {
				if tower.isGenerator[v] {
					t.Fatalf("denominator %v mentions the constant %s", na.Den, v)
				}
			}
			if diff, ok := tower.normalize(a.Sub(b)); !ok || !diff.IsZero() {
				t.Fatalf("a - b normalizes to %v (ok=%v), want 0", diff, ok)
			}
		})
	}
}

// The sum of the two quadratic-factor fractions must come out over x^4+2, their lcm in K[x],
// not over the product of their rewritten denominators.
func TestConstantTowerNormalFormSharesDenominators(t *testing.T) {
	// Arrange
	tower := newConstantTower(r2v09NestedConstantField(t))
	p := mustParseRational(t, "(4*y*c*x^2 - 64*x - 256*y)/((x^4 - 16*y*x^3 - 2)*c + 128*x^2)")
	q := mustParseRational(t, "-4*y/(x^2 + 8*y*x + 32*y^2)")

	// Act
	sum, ok := tower.normalize(p.Add(q))

	// Assert
	if !ok {
		t.Fatal("normal form declined")
	}
	den := convertPolyMVToPolyOverField(sum.Den, "x")
	if den.Degree() != 4 {
		t.Fatalf("denominator %v has degree %d in x, want 4 (x^4+2)", sum.Den, den.Degree())
	}
	want, _ := tower.normalize(mustParseRational(t, "64*y^2*x/(x^4+2)"))
	if sum.String() != want.String() {
		t.Fatalf("sum = %v, want %v", sum, want)
	}
}

func TestConstantTowerNormalFormDistinguishesDifferentElements(t *testing.T) {
	tower := newConstantTower(r2v09NestedConstantField(t))
	a, _ := tower.normalize(mustParseRational(t, "4*y/(x^2 - 8*y*x + 32*y^2)"))
	b, _ := tower.normalize(mustParseRational(t, "4*y/(x^2 + 8*y*x + 32*y^2)"))
	if a.String() == b.String() {
		t.Fatalf("distinct elements share the normal form %v", a)
	}
	if diff, ok := tower.normalize(mustParseRational(t, "y^2 - 1/c")); !ok || diff.IsZero() {
		t.Fatalf("y^2 - 1/c = 1/c is nonzero, got %v (ok=%v)", diff, ok)
	}
}

// An algebraic FUNCTION generator is outside the scope of the normal form: it must decline, not
// guess.
func TestConstantTowerNormalFormDeclinesAlgebraicFunctions(t *testing.T) {
	// Arrange
	field := r2v09NestedConstantField(t)
	minPoly := NewPolyOverFieldMonomial("s", rationalOne, 2).Add(NewPolyOverFieldConst(mustParseRational(t, "-x")))
	if err := field.AddAlgebraicExtension(minPoly, "s"); err != nil {
		t.Fatalf("AddAlgebraicExtension(sqrt(x)): %v", err)
	}
	tower := newConstantTower(field)
	if tower == nil || !tower.functionVars["s"] || tower.isGenerator["s"] {
		t.Fatalf("sqrt(x) must be a function generator, got %+v", tower)
	}

	// Act
	_, okFunction := tower.normalize(mustParseRational(t, "y/(s + 1)"))
	withoutFunction, okPlain := tower.normalize(mustParseRational(t, "y^3/(x + c)"))

	// Assert
	if okFunction {
		t.Fatal("an element mentioning sqrt(x) must be declined")
	}
	if !okPlain || withoutFunction.IsZero() {
		t.Fatalf("an element free of sqrt(x) must still be normalized, got %v ok=%v", withoutFunction, okPlain)
	}
}

func TestIsConstantUnderFieldDerivationOverConstantTower(t *testing.T) {
	field := r2v09NestedConstantField(t)
	if err := field.AddPrimitiveExtension(mustParseRational(t, "4*y/(x^2 + 8*y*x + 32*y^2)"), "a3"); err != nil {
		t.Fatalf("AddPrimitiveExtension(a3): %v", err)
	}
	field.SyncDerivationFromExtensions()
	cases := []struct {
		name, f string
		want    bool
	}{
		{"a number of K", "y^3*c + 1/y", true},
		{"a ratio that is constant only modulo the relations", "(c*x^2 - 8*y*c*x + 64)/(x^2 - 8*y*x + 32*y^2)", true},
		{"ratio of the two arctangent derivatives", "(x^2 - 8*y*x + 32*y^2)/(x^2 + 8*y*x + 32*y^2)", false},
		{"the primitive itself", "a3", false},
		{"a primitive times a constant", "y*a3 + c", false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := IsConstantUnderFieldDerivation(mustParseRational(t, tc.f), field); got != tc.want {
				t.Fatalf("IsConstantUnderFieldDerivation(%s) = %v, want %v", tc.f, got, tc.want)
			}
		})
	}
}

// derivativeNonzeroAtPoint may only say "nonzero" on a proof: a constant must never be reported.
func TestConstantTowerDerivativeNonzeroAtPointNeverRejectsConstants(t *testing.T) {
	field := r2v09NestedConstantField(t)
	tower := newConstantTower(field)
	for _, f := range []string{"y", "c/(y + 3)", "(c*x^2 - 8*y*c*x + 64)/(x^2 - 8*y*x + 32*y^2)", "7"} {
		if tower.derivativeNonzeroAtPoint(mustParseRational(t, f), field.DerivOp) {
			t.Fatalf("%s is a constant but its derivative was reported nonzero", f)
		}
	}
	if !tower.derivativeNonzeroAtPoint(mustParseRational(t, "y*x/(x^2 + c)"), field.DerivOp) {
		t.Fatal("D(y*x/(x^2+c)) != 0 was not detected")
	}
}

// r2v09RemainderTower is the tower of the remainder of int(log(x)/(x^4+2)) by parts,
// V/x with V = int(dx/(x^4+2)): two arctangents, log(x^4+2) and the logarithm of the ratio of
// the two quadratic factors, over K = Q(c)(y). D(t5) is given in the spelling the field builder
// stores, with y^2 unreduced, and the field asks for canonical constant arithmetic as the
// builder's does.
func r2v09RemainderTower(t *testing.T) *DifferentialField {
	t.Helper()
	field := r2v09NestedConstantField(t)
	field.CanonicalConstantArithmetic = true
	for _, ext := range []struct{ name, deriv string }{
		{"a3", "4*y/(x^2 + 8*y*x + 32*y^2)"},
		{"a4", "-4*y/(x^2 - 8*y*x + 32*y^2)"},
		{"t4", "4*x^3/(x^4 + 2)"},
		{"t5", "(-16*y*x^2*c^2 + 1024*y*c)/((x^4 - 64*y^2*x^2)*c^2 + 128*x^2*c + 4096)"},
	} {
		if err := field.AddPrimitiveExtension(mustParseRational(t, ext.deriv), ext.name); err != nil {
			t.Fatalf("AddPrimitiveExtension(%s): %v", ext.name, err)
		}
	}
	field.SyncDerivationFromExtensions()
	return field
}

// Ferratica-r2v09: the limited integration problem y/(2x) = Db + c*D(t5), b in
// K(x)(a3, a4), did not return (over ten minutes in ParamRdeNormalDenominator). It has no
// solution: int(y/(2x)) = (y/2)*log(x), and log(x) is not in K(x)(a3, a4, t4) nor a constant
// multiple of t5 modulo it. The solution space of the parametric Risch DE is computed
// completely, so the answer is a decided "no solution". Measured on the code before the fix:
// this call ran 70 s and the solvable variant below did not finish in two minutes.
func TestLimitedIntegrationOverNestedConstantTowerReturns(t *testing.T) {
	// Arrange
	field := r2v09RemainderTower(t)
	a := mustParseRational(t, "y/(2*x)")
	dt := field.DerivOp.VarDeriv["t5"]

	// Act
	start := time.Now()
	b, c, decision, reason := limitedIntegrateInCoefficientField(a, dt, field.DerivOp, field, "t5")
	elapsed := time.Since(start)

	// Assert
	t.Logf("decision=%v reason=%q elapsed=%v", decision, reason, elapsed)
	if decision != rdeDecidedNoSolution {
		t.Fatalf("decision=%v reason=%q b=%v c=%v, want a decided \"no solution\"", decision, reason, b, c)
	}
	if elapsed > 60*time.Second {
		t.Fatalf("limited integration took %v", elapsed)
	}
}

// The same problem with a right-hand side that IS solvable: a = D(a3) + 3*D(t5) + D(1/x) has
// b = a3 + 1/x, c = 3. The returned pair is checked by differentiation.
func TestLimitedIntegrationOverNestedConstantTowerSolves(t *testing.T) {
	// Arrange
	field := r2v09RemainderTower(t)
	D := field.DerivOp
	dt := D.VarDeriv["t5"]
	wantB := mustParseRational(t, "a3 + 1/x")
	a := D.DerivRationalFunc(wantB).Add(dt.Mul(mustParseRational(t, "3")))
	tower := newConstantTower(field)

	// Act
	b, c, decision, reason := limitedIntegrateInCoefficientField(a, dt, D, field, "t5")

	// Assert
	if decision != rdeSolved {
		t.Fatalf("decision=%v reason=%q, want a solution", decision, reason)
	}
	residual, ok := tower.normalize(D.DerivRationalFunc(b).Add(c.Mul(dt)).Sub(a))
	if !ok || !residual.IsZero() {
		t.Fatalf("Db + c*Dt - a = %v (ok=%v), want 0; b=%v c=%v", residual, ok, b, c)
	}
	if dc, ok := tower.normalize(D.DerivRationalFunc(c)); !ok || !dc.IsZero() {
		t.Fatalf("c = %v is not a constant", c)
	}
}

// Exercise both the original batch row and related logarithmic differentials
// over distinct splitting fields through the public service.
func TestLogTimesQuarticDenominatorFamilyReturns(t *testing.T) {
	for _, row := range []struct {
		expr string
		a    int
	}{
		{"(1+x^3)*log(x)/(2+x^4)", 2}, {"log(x)/(x^4+2)", 2}, {"log(x)/(x^4+1)", 1}, {"x*log(x)/(x^4+3)", 3},
	} {
		expr := row.expr
		t.Run(expr, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			work := opts.routeWorkContext()
			outcome, err := IntegrateExpr(expr, "x", opts)
			if work.maxPrimitiveDepth != 0 {
				t.Fatalf("constructed recursive primitive by-parts subproblems: %s", work)
			}
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr: outcome=%v err=%v", outcome, err)
			}
			if outcome.Status != IntegrationStatusSuccess {
				t.Fatalf("status=%v formatted=%q", outcome.Status, outcome.Formatted)
			}
			if outcome.Certificate == nil || !outcome.Certificate.Verified {
				t.Fatalf("answer not verified: %+v", outcome.Certificate)
			}
			if !quarticLogDerivativeZero(t, expr, outcome.Formatted, row.a) {
				t.Fatal("nonzero symbolic derivative residual")
			}
			if quarticLogDerivativeZero(t, expr, outcome.Formatted+" + x", row.a) {
				t.Fatal("accepted answer perturbed by x")
			}
		})
	}
}
