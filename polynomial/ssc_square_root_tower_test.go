package polynomial

import (
	"math/big"
	"testing"
)

// Tests for Singer-Saunders-Caviness Proposition 5.4 and its field F*.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_16.png = journal p. 981 for the proposition,
// _Page_4.png = journal p. 969 for Example 1.2, _Page_18.png = journal p. 983 for Example 7.1.

func sscStar(t *testing.T, src string) (*FieldBuilder, *SquareRootTower) {
	t.Helper()
	builder, _ := sscFieldAndTower(t, src)
	star, err := AdjoinSquareRootsOfGenerators(builder.Field)
	if err != nil {
		t.Fatalf("AdjoinSquareRootsOfGenerators(%q): %v", src, err)
	}
	return builder, star
}

// F* must itself be a purely exponential extension of C(x), as Proposition 5.4 asserts, and
// every generator of F must reappear as the square of a generator of F*.
func TestSquareRootTowerIsPurelyExponential(t *testing.T) {
	srcs := []string{
		"exp(x) + exp(-exp(x)+x/2)",
		"exp(x) + exp(-exp(2*x)+x)",
		"exp(-x^2)",
		"exp(x) + exp(x^2) + exp(exp(x))",
		"exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)",
	}
	for _, src := range srcs {
		t.Run(src, func(t *testing.T) {
			builder, star := sscStar(t, src)

			tower, err := AnalyzePurelyExponentialTower(star.Star)
			if err != nil {
				t.Fatalf("F* is not purely exponential: %v", err)
			}
			if got, want := tower.TranscendenceDegree(), len(builder.Field.Extensions); got != want {
				t.Fatalf("tr.deg F* = %d, want %d (adjoining square roots must not change it)", got, want)
			}

			// theta_k = (theta_k^{1/2})^2 for every generator.
			for _, ext := range builder.Field.Extensions {
				root, ok := star.SquareRootOf(ext.Var)
				if !ok {
					t.Fatalf("generator %q has no square root in F*", ext.Var)
				}
				img, ok := star.Image[ext.Var]
				if !ok {
					t.Fatalf("generator %q has no image in F*", ext.Var)
				}
				if !root.Mul(root).Simplify().Sub(img).Simplify().IsZero() {
					t.Fatalf("image of %q is %s, want (%s)^2", ext.Var, img.String(), root.String())
				}
			}
		})
	}
}

// Transport must be a map of DIFFERENTIAL fields, not merely of fields: differentiating after
// transporting has to agree with transporting after differentiating. If that failed, every later
// stage would be reasoning about a different function.
func TestSquareRootTowerTransportCommutesWithDerivation(t *testing.T) {
	srcs := []string{
		"exp(x) + exp(-exp(x)+x/2)",
		"exp(x) + exp(-exp(2*x)+x)",
		"exp(x) + exp(x^2) + exp(exp(x))",
	}
	for _, src := range srcs {
		t.Run(src, func(t *testing.T) {
			builder, star := sscStar(t, src)

			// Every generator, plus a few compound elements built over the same field.
			var elems []*RationalFunc
			for _, ext := range builder.Field.Extensions {
				elems = append(elems, NewRationalFunc(NewPolyVar(ext.Var), polyOne).Simplify())
			}
			x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
			elems = append(elems, x, NewRationalOne())
			if len(builder.Field.Extensions) >= 2 {
				a := NewRationalFunc(NewPolyVar(builder.Field.Extensions[0].Var), polyOne)
				b := NewRationalFunc(NewPolyVar(builder.Field.Extensions[1].Var), polyOne)
				elems = append(elems,
					a.Mul(b).Simplify(),
					a.Add(b).Simplify(),
					a.Div(b).Simplify(),
					a.Mul(x).Add(b).Simplify(),
				)
			}
			for _, e := range elems {
				if err := star.VerifyTransportCommutesWithDerivation(e); err != nil {
					t.Fatalf("%v", err)
				}
			}
		})
	}
}

// Example 1.2, p. 969. This is the reason Proposition 5.4 exists:
//
//	int exp(-exp x + x/2) dx = sqrt(pi) * erf(exp(x/2)),  and exp(x/2) is NOT in
//	F = C(x, exp x, exp(-exp x + x/2)).
//
// In F* the witness becomes available. With u = exp(x/2) and v = exp(-u^2) = exp(-exp x), both
// in F*, the integrand is gamma = 2 u' v, which is precisely the shape (4.1) of Theorem 4.1
// with a_i = 0 and b = 2.
func TestSquareRootTowerExample12WitnessBecomesAvailable(t *testing.T) {
	builder, star := sscStar(t, "exp(x) + exp(-exp(x)+x/2)")

	t1 := builder.Field.Extensions[0] // exp(x)
	t2 := builder.Field.Extensions[1] // exp(-exp x + x/2)

	// u = exp(x/2) is the square root of exp(x), which F* supplies.
	u, ok := star.SquareRootOf(t1.Var)
	if !ok {
		t.Fatalf("F* has no square root of %q", t1.Var)
	}
	// It is genuinely new: exp(x/2) is not an element of F.
	if rationalFuncDependsOnVar(u, t1.Var) || rationalFuncDependsOnVar(u, t2.Var) {
		t.Fatalf("u = %s must be written over F*'s generators, not F's", u.String())
	}

	gamma, err := star.Transport(NewRationalFunc(NewPolyVar(t2.Var), polyOne).Simplify())
	if err != nil {
		t.Fatalf("Transport(gamma): %v", err)
	}

	// v = exp(-u^2) = gamma / u, since gamma = exp(-exp x) * exp(x/2) = v * u.
	v := gamma.Div(u).Simplify()

	D := star.Star.DerivOp

	// The defining relation of Theorem 4.1: v' = (-u^2)' v.
	uSq := u.Mul(u).Simplify()
	negUSq := rationalZero.Sub(uSq).Simplify()
	lhs := D.DerivRationalFunc(v).Simplify()
	rhs := D.DerivRationalFunc(negUSq).Mul(v).Simplify()
	if !lhs.Sub(rhs).Simplify().IsZero() {
		t.Fatalf("v' = %s but (-u^2)' v = %s; v must satisfy v' = (-u^2)' v",
			lhs.String(), rhs.String())
	}

	// gamma = 2 u' v.
	two := NewRationalConst(big.NewRat(2, 1))
	want := two.Mul(D.DerivRationalFunc(u)).Mul(v).Simplify()
	if !gamma.Sub(want).Simplify().IsZero() {
		t.Fatalf("gamma = %s but 2 u' v = %s", gamma.String(), want.String())
	}

	// Theorem 4.1 also asserts u^2, v^2 and u'v lie in F -- here, in the transported copy of F.
	// u^2 = exp(x) is the image of t1.
	if !uSq.Sub(star.Image[t1.Var]).Simplify().IsZero() {
		t.Fatalf("u^2 = %s, want the image of %q = %s", uSq.String(), t1.Var, star.Image[t1.Var].String())
	}
}

// Example 7.1, p. 983. E = C(x, exp x, exp(-exp(2x)+x)) with gamma = exp(-exp(2x)+x).
// Here u = exp(x) already lies in F, so gamma = u'v with b = 1 and no square root is needed --
// but the construction must not break the case that already worked.
func TestSquareRootTowerExample71(t *testing.T) {
	builder, star := sscStar(t, "exp(x) + exp(-exp(2*x)+x)")

	t1 := builder.Field.Extensions[0] // exp(x)
	t2 := builder.Field.Extensions[1] // exp(-exp(2x)+x)

	// u = exp(x), transported into F* as (exp(x/2))^2.
	u, err := star.Transport(NewRationalFunc(NewPolyVar(t1.Var), polyOne).Simplify())
	if err != nil {
		t.Fatalf("Transport(u): %v", err)
	}
	gamma, err := star.Transport(NewRationalFunc(NewPolyVar(t2.Var), polyOne).Simplify())
	if err != nil {
		t.Fatalf("Transport(gamma): %v", err)
	}

	D := star.Star.DerivOp
	v := gamma.Div(u).Simplify() // v = exp(-exp(2x))

	uSq := u.Mul(u).Simplify()
	negUSq := rationalZero.Sub(uSq).Simplify()
	lhs := D.DerivRationalFunc(v).Simplify()
	rhs := D.DerivRationalFunc(negUSq).Mul(v).Simplify()
	if !lhs.Sub(rhs).Simplify().IsZero() {
		t.Fatalf("v' = %s but (-u^2)' v = %s", lhs.String(), rhs.String())
	}

	// gamma = u' v exactly (b = 1), because u = exp(x) has u' = u.
	want := D.DerivRationalFunc(u).Mul(v).Simplify()
	if !gamma.Sub(want).Simplify().IsZero() {
		t.Fatalf("gamma = %s but u' v = %s", gamma.String(), want.String())
	}
}

// Section 7 (p. 982) forms F* first and only then repairs to minimal rank. The construction must
// therefore leave a minimal-rank field minimal, or the ordering of the two steps would matter in
// a way the paper does not allow for.
func TestSquareRootTowerPreservesMinimalRankOnPaperExamples(t *testing.T) {
	for _, src := range []string{
		"exp(x) + exp(-exp(x)+x/2)",
		"exp(x) + exp(-exp(2*x)+x)",
		"exp(-x^2)",
	} {
		t.Run(src, func(t *testing.T) {
			_, star := sscStar(t, src)
			tower, err := AnalyzePurelyExponentialTower(star.Star)
			if err != nil {
				t.Fatalf("AnalyzePurelyExponentialTower(F*): %v", err)
			}
			minimal, err := tower.IsMinimalRank()
			if err != nil {
				t.Fatalf("IsMinimalRank(F*): %v", err)
			}
			if !minimal {
				v, _ := tower.CheckMinimalRank()
				t.Fatalf("F* lost minimal rank: %s", v.String())
			}
		})
	}
}

// Every generator of F* is exp of HALF the (rewritten) operand of the corresponding generator
// of F. That is the whole construction, so it is checked directly.
func TestSquareRootTowerHalvesOperands(t *testing.T) {
	builder, star := sscStar(t, "exp(x) + exp(-exp(2*x)+x)")

	half := NewRationalConst(big.NewRat(1, 2))
	for _, ext := range builder.Field.Extensions {
		rootName := star.Root[ext.Var]
		var rootExt *Extension
		for _, e := range star.Star.Extensions {
			if e.Var == rootName {
				rootExt = e
			}
		}
		if rootExt == nil {
			t.Fatalf("F* has no generator named %q", rootName)
		}
		// Transport the original operand into F*, halve it, and compare.
		transported, err := star.Transport(ext.Operand)
		if err != nil {
			t.Fatalf("Transport(operand of %q): %v", ext.Var, err)
		}
		want := transported.Mul(half).Simplify()
		if !rootExt.Operand.Sub(want).Simplify().IsZero() {
			t.Fatalf("F* generator %q has operand %s, want %s",
				rootName, rootExt.Operand.String(), want.String())
		}
	}
}

func TestAdjoinSquareRootsRejectsNonExponentialFields(t *testing.T) {
	for _, src := range []string{"log(x) + x", "tan(x)", "sqrt(x^2+1)"} {
		t.Run(src, func(t *testing.T) {
			field := sscBuildField(t, src)
			if _, err := AdjoinSquareRootsOfGenerators(field); err == nil {
				t.Fatalf("expected rejection for %q", src)
			}
		})
	}
	if _, err := AdjoinSquareRootsOfGenerators(nil); err == nil {
		t.Fatal("expected an error for a nil field")
	}
}

func TestSquareRootTowerTransportErrors(t *testing.T) {
	var star *SquareRootTower
	if _, err := star.Transport(NewRationalOne()); err == nil {
		t.Fatal("expected an error for a nil tower")
	}
	_, real := sscStar(t, "exp(-x^2)")
	if _, err := real.Transport(nil); err == nil {
		t.Fatal("expected an error for a nil element")
	}
	if _, ok := real.SquareRootOf("nosuchvar"); ok {
		t.Fatal("SquareRootOf must report failure for an unknown generator")
	}
}

// A field with no generators is already F*: the construction must be a no-op, not an error.
func TestSquareRootTowerEmptyField(t *testing.T) {
	field := sscBuildField(t, "x^2 + 1/x")
	star, err := AdjoinSquareRootsOfGenerators(field)
	if err != nil {
		t.Fatalf("AdjoinSquareRootsOfGenerators on a generator-free field: %v", err)
	}
	if len(star.Star.Extensions) != 0 {
		t.Fatalf("F* should have no generators, got %d", len(star.Star.Extensions))
	}
	x := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	got, err := star.Transport(x)
	if err != nil {
		t.Fatalf("Transport(x): %v", err)
	}
	if !got.Sub(x).Simplify().IsZero() {
		t.Fatalf("Transport(x) = %s, want x", got.String())
	}
}
