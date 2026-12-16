package algebraic

// Ferratica-v33p, piece A2, at the algebraic API: restoreGenusZeroPriorForBridge hands
// the generic pipeline's outcome back instead of a VERIFIED genus-0 pullback only on the
// request's top-level field (polynomial.DifferentialField.TopLevelRequest).
//
// Its premise is that the polynomial cascade's conic route (the Bronstein Ch. 5 sqrt-quadratic
// decomposition) runs afterwards on the same integrand. That holds for the top-level field and
// for nothing else: the exact core's Trager App. A.1 split (Trager/images/Appendix/page_286.png
// and page_287.png, printed pp.289-290) descends (1-2x)^(3/2)*sqrt(3+5x)/(2+3x) to the term
// ((1-2x)/(3x+2))*y with y^2 = 3-x-10x^2 and integrates it in the simple radical field
// F_e = Q(x)(y) of lower degree, where nothing runs the decomposition. The tests call
// integrateFromPolynomial, the entry point the polynomial package reaches, with the same
// integrand and curve and only the flag changed.

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// v33pConicInputs builds fNum/fDen over y = "y1" on y^2 = c0 + c1 x + c2 x^2 for the integrand
// num(x)*y/den(x), and a fresh field carrying the algebraic extension (AddAlgebraicExtension
// mutates its receiver, so every call gets its own).
func v33pConicInputs(t *testing.T, c0, c1, c2 int64, num, den [2]int64) (fNum, fDen, minPoly *polynomial.PolyOverField, newField func() *polynomial.DifferentialField) {
	t.Helper()
	one := polynomial.NewRationalOne()
	x := polynomial.NewPolyVar("x")
	lin := func(a, b int64) *polynomial.RationalFunc { // a*x + b over 1
		p := x.Mul(polynomial.NewPolyConst(big.NewRat(a, 1))).Add(polynomial.NewPolyConst(big.NewRat(b, 1)))
		return polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1)))
	}
	Q := x.Mul(x).Mul(polynomial.NewPolyConst(big.NewRat(c2, 1))).
		Add(x.Mul(polynomial.NewPolyConst(big.NewRat(c1, 1)))).
		Add(polynomial.NewPolyConst(big.NewRat(c0, 1)))
	qRF := polynomial.NewRationalFunc(Q, polynomial.NewPolyConst(big.NewRat(1, 1)))
	minPoly = polynomial.NewPolyOverFieldMonomial("y1", one, 2).Add(polynomial.NewPolyOverFieldConst(qRF.Neg()))
	fNum = polynomial.NewPolyOverFieldMonomial("y1", lin(num[0], num[1]), 1)
	fDen = polynomial.NewPolyOverFieldConst(lin(den[0], den[1]))
	newField = func() *polynomial.DifferentialField {
		field := polynomial.NewDifferentialField("x")
		if err := field.AddAlgebraicExtension(minPoly, "y1"); err != nil {
			t.Fatalf("AddAlgebraicExtension: %v", err)
		}
		return field
	}
	return fNum, fDen, minPoly, newField
}

func v33pRequireElementaryAndVerified(t *testing.T, res *polynomial.IntegrationResult, err error, fNum, fDen *polynomial.PolyOverField, field *polynomial.DifferentialField) {
	t.Helper()
	if err != nil {
		t.Fatalf("integrateFromPolynomial error: %v", err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("expected the verified genus-0 pullback, got %+v", res)
	}
	ver := polynomial.VerifyIntegrationResult(res, fNum, fDen, field,
		&polynomial.VerificationOptions{SkipNonElementary: true, SkipAlgebraic: false})
	if ver == nil || !ver.Valid || ver.IsSkipped() {
		details := ""
		if ver != nil {
			details = ver.Details
		}
		t.Fatalf("elementary result does not verify by exact differentiation: %s", details)
	}
}

// The witness: on y^2 = 3-x-10x^2 the term ((1-2x)/(3x+2))*y. The generic pipeline cannot do it
// (the residue at infinity is declined), the pullback can, and the sqrt-quadratic decomposition
// handles it, so the restore fires exactly when the field is the top-level one.
func TestIntegrateFromPolynomial_GenusZeroBridgeGatedOnTopLevelField(t *testing.T) {
	fNum, fDen, minPoly, newField := v33pConicInputs(t, 3, -1, -10, [2]int64{-2, 1}, [2]int64{3, 2})

	t.Run("internal caller gets the verified pullback", func(t *testing.T) {
		field := newField()
		if field.TopLevelRequest {
			t.Fatalf("a fresh field must not be top-level")
		}
		res, err := integrateFromPolynomial(fNum, fDen, minPoly, "x", "y1", field.DerivOp, field, polynomial.NoOpTracer{})
		v33pRequireElementaryAndVerified(t, res, err, fNum, fDen, field)
	})

	t.Run("nil field is not top-level", func(t *testing.T) {
		field := newField()
		res, err := integrateFromPolynomial(fNum, fDen, minPoly, "x", "y1", field.DerivOp, nil, polynomial.NoOpTracer{})
		v33pRequireElementaryAndVerified(t, res, err, fNum, fDen, field)
	})

	// PIN, on purpose: on the top-level field the public cascade's conic route answers after the
	// core, so the generic pipeline's own reasonless decline is handed back, exactly as before the
	// genus-0 completion existed. It is an uncertified decline, never a non-elementary proof.
	t.Run("top-level field gets the generic outcome", func(t *testing.T) {
		field := newField()
		field.TopLevelRequest = true
		res, err := integrateFromPolynomial(fNum, fDen, minPoly, "x", "y1", field.DerivOp, field, polynomial.NoOpTracer{})
		if err != nil {
			t.Fatalf("integrateFromPolynomial error: %v", err)
		}
		if res == nil {
			t.Fatalf("nil result")
		}
		if res.IsElementary {
			t.Fatalf("top-level field: expected the restored generic outcome, got an elementary result")
		}
		if res.NonElementaryReason != "" {
			t.Fatalf("the restored outcome is an UNCERTIFIED decline and must carry no reason, got %q", res.NonElementaryReason)
		}
	})
}

// The family. Whatever the generic pipeline does on these genus-0 integrands, an internal caller
// (TopLevelRequest false) must always get an elementary, exactly verified answer, and the
// top-level field must get either that answer or a reasonless decline, never an error and never a
// reasoned non-elementary verdict (declining is not a proof).
func TestIntegrateFromPolynomial_GenusZeroBridgeFamily(t *testing.T) {
	cases := []struct {
		name          string
		c0, c1, c2    int64
		num, den      [2]int64
		strictRestore bool // top-level must be the restored decline (generic pipeline fails here)
	}{
		{"(1-2x)*y/(3x+2), y^2=3-x-10x^2", 3, -1, -10, [2]int64{-2, 1}, [2]int64{3, 2}, true},
		{"y/(3x+2), y^2=3-x-10x^2", 3, -1, -10, [2]int64{0, 1}, [2]int64{3, 2}, false},
		{"(3+5x)*y/(2+3x), y^2=3-x-10x^2", 3, -1, -10, [2]int64{5, 3}, [2]int64{3, 2}, false},
		{"y/(x+2), y^2=2-x^2", 2, 0, -1, [2]int64{0, 1}, [2]int64{1, 2}, false},
		{"x*y/(x-2), y^2=3-x-x^2", 3, -1, -1, [2]int64{1, 0}, [2]int64{1, -2}, false},
		{"(2-x)*y/(2x+1), y^2=2-x-3x^2", 2, -1, -3, [2]int64{-1, 2}, [2]int64{2, 1}, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fNum, fDen, minPoly, newField := v33pConicInputs(t, tc.c0, tc.c1, tc.c2, tc.num, tc.den)

			field := newField()
			res, err := integrateFromPolynomial(fNum, fDen, minPoly, "x", "y1", field.DerivOp, field, polynomial.NoOpTracer{})
			v33pRequireElementaryAndVerified(t, res, err, fNum, fDen, field)

			top := newField()
			top.TopLevelRequest = true
			tres, terr := integrateFromPolynomial(fNum, fDen, minPoly, "x", "y1", top.DerivOp, top, polynomial.NoOpTracer{})
			if terr != nil {
				t.Fatalf("top-level field: error %v", terr)
			}
			if tres == nil {
				t.Fatalf("top-level field: nil result")
			}
			t.Logf("top-level field: elementary=%v (false means the restore fired)", tres.IsElementary)
			if tres.IsElementary {
				if tc.strictRestore {
					t.Fatalf("top-level field: expected the restored generic decline for this integrand")
				}
				v33pRequireElementaryAndVerified(t, tres, nil, fNum, fDen, top)
				return
			}
			if tres.NonElementaryReason != "" {
				t.Fatalf("top-level field: a restored decline must be reasonless, got %q", tres.NonElementaryReason)
			}
		})
	}
}
