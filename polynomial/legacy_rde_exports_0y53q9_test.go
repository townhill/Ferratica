package polynomial

import (
	"errors"
	"testing"
)

// Regression tests for Ferratica-0y53q.9 (review finding D9): the exported legacy entry
// points RdeBoundDegreePrim, PolyRischDECancelPrim[WithField] and RischDEPoly[WithField] now run
// the decided Chapter 6 driver steps (Bronstein, Symbolic Integration I, RdeBoundDegreePrim
// printed p.198, Bronstein/Images/Chapter 6/page_214.png; PolyRischDECancelPrim p.212,
// page_228.png). Every positive is verified here by substitution; every negative asserted here is
// a decided one.

func lg0y53qLogD() *DiffOperator {
	return &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": NewRationalFunc(polyOne, NewPolyVar("x"))}}
}

// lg0y53qPoly parses src (in x and the free symbol t) as a polynomial in t over Q(x).
func lg0y53qPoly(t *testing.T, src string) *PolyOverField {
	t.Helper()
	r := nl0y53qRF(t, src)
	if polyMVDependsOnVar(r.Den, "t") {
		t.Fatalf("%s is not a polynomial in t", src)
	}
	p := RationalFuncToPolyOverField(r, "t")
	if p == nil {
		t.Fatalf("cannot convert %s", src)
	}
	return normalizePolyOverFieldInput(p)
}

// TestLegacyRde0y53q9BoundDegreePrimWitnesses: the four D9(a) rows. Each witness solves
// a*Dq + b*q = c over t = log(x); the old code returned deg(witness) - 1.
func TestLegacyRde0y53q9BoundDegreePrimWitnesses(t *testing.T) {
	D := lg0y53qLogD()
	fb := rjcsr3Field(t, "log")
	for _, row := range []struct {
		b, c, witness string
		want          int
	}{
		{"-(3/x + 1)", "-(x + 1)*t^2", "t^3 + x*t^2", 3},
		{"-(2/x + 1)", "-(x + 1)*t", "t^2 + x*t", 2},
		{"-(5/x + 1)", "-(x + 1)*t^4", "t^5 + x*t^4", 5},
		{"-(3/x + 2*x)", "-(x + 2*x^3)*t^2", "t^3 + x^2*t^2", 3},
	} {
		a := lg0y53qPoly(t, "t")
		b, c, w := lg0y53qPoly(t, row.b), lg0y53qPoly(t, row.c), lg0y53qPoly(t, row.witness)
		dw, err := D.DerivPolyOverField(w)
		if err != nil {
			t.Fatal(err)
		}
		if lhs := normalizePolyOverFieldInput(a.Mul(dw).Add(b.Mul(w)).Sub(c)); !lhs.IsZero() {
			t.Fatalf("bad test data: witness %s leaves %v", row.witness, lhs)
		}
		for _, op := range []*DiffOperator{D, fb.Field.DerivOp} {
			res, err := RdeBoundDegreePrim(a, b, c, op, "t")
			if err != nil {
				t.Fatalf("b = %s: %v", row.b, err)
			}
			if res.IsInfinite || res.NoSolution || res.Bound < w.Degree() {
				t.Fatalf("b = %s, c = %s: bound %+v is below the witness degree %d", row.b, row.c, res, w.Degree())
			}
			if res.Bound != row.want {
				t.Fatalf("b = %s: bound %d, book bound %d", row.b, res.Bound, row.want)
			}
			// RdeBoundDegree dispatches to the same function.
			if res2, err := RdeBoundDegree(a, b, c, op, "t"); err != nil || res2.Bound != row.want {
				t.Fatalf("RdeBoundDegree(b = %s): %+v %v", row.b, res2, err)
			}
		}
	}
}

// TestLegacyRde0y53q9BoundDegreePrimBookExample: Example 6.3.1 (printed p.198):
// k = Q(x, t0), t0 = exp(-1/x), t = log(x), a = t^2, b = -t^2/x^2 - 1/x, deg c = 4; d_a = d_b, so
// alpha = 1/x^2 = D(t0)/t0, beta = -1/x = -Dt, n = max(3, -1) = 3.
func TestLegacyRde0y53q9BoundDegreePrimBookExample(t *testing.T) {
	fb := NewFieldBuilder("x")
	x := rjcsr3RF(t, fb, "x")
	if err := fb.Field.AddExpExtension(NewRationalFuncFromInt(-1).Div(x), "t0"); err != nil {
		t.Fatalf("exp extension: %v", err)
	}
	if err := fb.Field.AddLogExtension(x, "t"); err != nil {
		t.Fatalf("log extension: %v", err)
	}
	D := fb.Field.DerivOp
	invX := rationalOne.Div(x)
	a := NewPolyOverFieldMonomial("t", rationalOne, 2)
	b := NewPolyOverFieldMonomial("t", invX.Mul(invX).Neg(), 2).Add(NewPolyOverFieldConst(invX.Neg()))
	c := NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(2).Mul(x).Sub(rationalOne), 4)
	res, err := RdeBoundDegreePrim(a, b, c, D, "t")
	if err != nil {
		t.Fatalf("RdeBoundDegreePrim: %v", err)
	}
	if res.IsInfinite || res.Bound != 3 {
		t.Fatalf("Example 6.3.1: got %+v, the book has n = 3", res)
	}
}

// TestLegacyRde0y53q9CancelPrimLogDerivativeBranch: the D9(c) rows. b = -1/x = Dz/z with
// z = 1/x is the opening branch of PolyRischDECancelPrim (p.212): D(zq) = zc.
func TestLegacyRde0y53q9CancelPrimLogDerivativeBranch(t *testing.T) {
	D := lg0y53qLogD()
	fb := rjcsr3Field(t, "log")
	b := lg0y53qPoly(t, "-1/x")
	for _, row := range []struct {
		c, witness string
	}{
		{"2*t", "x*t^2"},
		{"t + 1", "x*t + x*t^2/2"},
		{"7*t^6", "x*t^7"},
		{"1", "x*t"},
		{"3*t^2 + 1", "x*t^3 + x*t"},
	} {
		c, w := lg0y53qPoly(t, row.c), lg0y53qPoly(t, row.witness)
		if ok, err := VerifyRischDESolution(w, b, c, D); err != nil || !ok {
			t.Fatalf("bad test data: %s does not solve Dq - q/x = %s", row.witness, row.c)
		}
		n := w.Degree()
		check := func(api string, q *PolyOverField) {
			t.Helper()
			if q == nil {
				t.Fatalf("%s(c = %s): no solution returned", api, row.c)
			}
			if polyOverFieldCoeffsDependOnVar(q, "t") {
				t.Fatalf("%s(c = %s): malformed polynomial %v (coefficients mention t)", api, row.c, q)
			}
			if q.Degree() > n {
				t.Fatalf("%s(c = %s): solution %v exceeds the bound %d", api, row.c, q, n)
			}
			if ok, err := VerifyRischDESolution(q, b, c, D); err != nil || !ok {
				t.Fatalf("%s(c = %s): %v does not solve the equation", api, row.c, q)
			}
		}
		res, err := PolyRischDECancelPrim(b, c, D, "t", n)
		if err != nil || !res.HasSolution {
			t.Fatalf("PolyRischDECancelPrim(c = %s, n = %d): %+v %v", row.c, n, res, err)
		}
		check("PolyRischDECancelPrim", res.Q)
		res, err = PolyRischDECancelPrimWithField(b, c, fb.Field.DerivOp, "t", n, fb.Field)
		if err != nil || !res.HasSolution {
			t.Fatalf("PolyRischDECancelPrimWithField(c = %s, n = %d): %+v %v", row.c, n, res, err)
		}
		check("PolyRischDECancelPrimWithField", res.Q)
		rp, err := RischDEPoly(b, c, D, "t")
		if err != nil || !rp.HasSolution {
			t.Fatalf("RischDEPoly(c = %s): %+v %v", row.c, rp, err)
		}
		check("RischDEPoly", rp.Y)
	}
}

// TestLegacyRde0y53q9DecidedNegativesKeepTheirVerdict: negatives the driver decides stay
// negatives (HasSolution = false, err = nil).
func TestLegacyRde0y53q9DecidedNegativesKeepTheirVerdict(t *testing.T) {
	D := lg0y53qLogD()
	// Dq - q/x = 2t: every solution is x*t^2 + C*x (degree 2), so none has degree <= 1.
	res, err := PolyRischDECancelPrim(lg0y53qPoly(t, "-1/x"), lg0y53qPoly(t, "2*t"), D, "t", 1)
	if err != nil || res == nil || res.HasSolution {
		t.Fatalf("Dq - q/x = 2t, deg q <= 1: expected a decided no-solution, got %+v %v", res, err)
	}
	// Dq = t/(x+1) over t = log(x): the t^0 level asks 1/(x+1) = Dv + c/x, impossible (residue
	// at x = -1); so ∫ log(x)/(x+1) has no antiderivative in Q(x)[t] (it is a dilogarithm).
	rp, err := RischDEPoly(NewPolyOverFieldZero(), lg0y53qPoly(t, "t/(x + 1)"), D, "t")
	if err != nil || rp == nil || rp.HasSolution {
		t.Fatalf("Dq = t/(x+1): expected a decided no-solution, got %+v %v", rp, err)
	}
	// Dq + q = t over t = log(x): b = 1 is not a log-derivative in Q(x), so deg q = deg c = 1 and
	// the leading coefficient solves Dy + y = 1 in Q(x) (y = 1); the t^0 level then asks
	// Dy + y = -1/x, which has no solution in Q(x) (a pole of y at 0 would give a double pole).
	rp, err = RischDEPoly(NewPolyOverFieldConst(rationalOne), lg0y53qPoly(t, "t"), D, "t")
	if err != nil || rp == nil || rp.HasSolution {
		t.Fatalf("Dq + q = t: expected a decided no-solution, got %+v %v", rp, err)
	}
}

// TestLegacyRde0y53q9NonMonomialDeclines: a "monomial" whose derivative is a derivative in k
// (Dt = x = D(x^2/2)) admits every cancellation index, so no bound and no negative is proved.
func TestLegacyRde0y53q9NonMonomialDeclines(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": NewRationalFunc(NewPolyVar("x"), polyOne)}}
	b := lg0y53qPoly(t, "-x^2*t")
	a := lg0y53qPoly(t, "t^2 + 1")
	if res, err := RdeBoundDegreePrim(a, b, NewPolyOverFieldConst(rationalOne), D, "t"); err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("expected a decline, got %+v %v", res, err)
	}
	// Dt = 0: t is a constant of D, not a monomial.
	D0 := &DiffOperator{VarDeriv: map[string]*RationalFunc{"x": rationalOne, "t": rationalZero}}
	if res, err := PolyRischDECancelPrim(lg0y53qPoly(t, "-1/x"), lg0y53qPoly(t, "t"), D0, "t", 3); err == nil || !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("Dt = 0: expected a decline, got %+v %v", res, err)
	}
}
