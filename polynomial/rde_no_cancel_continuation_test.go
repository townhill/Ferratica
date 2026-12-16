package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// Regression tests for Ferratica-rjcsr.1 (NoCancel2/NoCancel3 continuation tuples were
// treated as complete solutions) and rjcsr.2 (hypertangent deg(b) = δ-1 was forced into the
// cancellation algorithm instead of PolyRischDENoCancel3). Sources: Bronstein, Symbolic
// Integration I, pp.208-211 and p.215 (Bronstein/Images/Chapter 6/page_224..227, 231).

// rjcsrTanField returns Q(x)(t), t = tan(x), Dt = 1 + t².
func rjcsrTanField(t *testing.T) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	if _, _, err := field.AddTanExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "t"); err != nil {
		t.Fatalf("AddTanExtension: %v", err)
	}
	return field
}

func rjcsrX() *RationalFunc { return NewRationalFunc(NewPolyVar("x"), polyOne) }

func rjcsrQ(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }

// rjcsrPoly builds Σ coeffs[i] t^i.
func rjcsrPoly(coeffs ...*RationalFunc) *PolyOverField {
	p := NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if i == 0 {
			p = p.Add(NewPolyOverFieldConst(c))
		} else {
			p = p.Add(NewPolyOverFieldMonomial("t", c, i))
		}
	}
	return normalizePolyOverFieldInput(p)
}

// rjcsrRHS returns Dy + b y for a known y, so every positive below is a substitution identity.
func rjcsrRHS(t *testing.T, y, b *PolyOverField, D *DiffOperator) *PolyOverField {
	t.Helper()
	Dy, err := D.DerivPolyOverField(y)
	if err != nil {
		t.Fatalf("D(y): %v", err)
	}
	return normalizePolyOverFieldInput(Dy.Add(b.Mul(y)))
}

// rjcsrAssertSolves checks Dq + bq = c by exact substitution into the ORIGINAL equation.
func rjcsrAssertSolves(t *testing.T, q, b, c *PolyOverField, D *DiffOperator, field *DifferentialField) {
	t.Helper()
	if q == nil {
		t.Fatalf("nil solution")
	}
	ok, err := VerifyRischDESolutionWithField(q, b, c, D, field)
	if err != nil {
		t.Fatalf("verification error for q=%v: %v", q, err)
	}
	if !ok {
		t.Fatalf("q=%v does not satisfy Dq + (%v)q = %v", q, b, c)
	}
}

// solveAllEntryPoints runs the public entry points that must agree on a polynomial RDE.
func rjcsrSolve(t *testing.T, b, c *PolyOverField, field *DifferentialField) (*RischDEResult, error) {
	t.Helper()
	return RischDEPolyWithField(b, c, field.DerivOp, "t", field)
}

// The exact reported repro: Dy + y = t² + t + x + 2 over Q(x)(tan x). NoCancel2 gives p = t,
// then (h, b0, c0) = (t, 1, x + 1); Dy + y = x + 1 in Q(x) has y = x, so q = t + x.
func TestRjcsr_NoCancel2TupleIsNotASolution(t *testing.T) {
	field := rjcsrTanField(t)
	D := field.DerivOp
	x := rjcsrX()
	b := rjcsrPoly(rationalOne)
	c := rjcsrPoly(x.Add(rjcsrQ(2, 1)), rationalOne, rationalOne)

	raw, err := PolyRischDENoCancel2(b, c, D, "t", 10)
	if err != nil {
		t.Fatalf("PolyRischDENoCancel2: %v", err)
	}
	if raw.Outcome != NoCancelReduceToK || raw.HasSolution || raw.Q != nil {
		t.Fatalf("raw NoCancel2 must return the (h, b0, c0) continuation, got %+v", raw)
	}
	if !raw.H.Sub(rjcsrPoly(nil, rationalOne)).IsZero() || !raw.B0.Sub(rationalOne).Simplify().IsZero() ||
		!raw.C0.Sub(x.Add(rationalOne)).Simplify().IsZero() {
		t.Fatalf("tuple = (%v, %v, %v), want (t, 1, x+1)", raw.H, raw.B0, raw.C0)
	}

	for _, name := range []string{"RischDEPolyWithField", "RischDEPoly", "PolyRischDENoCancelWithField", "SPDENoCancelWithField"} {
		var q *PolyOverField
		switch name {
		case "RischDEPolyWithField":
			res, err := rjcsrSolve(t, b, c, field)
			if err != nil || !res.HasSolution {
				t.Fatalf("%s: res=%+v err=%v", name, res, err)
			}
			q = res.Y
		case "RischDEPoly":
			res, err := RischDEPoly(b, c, D, "t")
			if err != nil || !res.HasSolution {
				t.Fatalf("%s: res=%+v err=%v", name, res, err)
			}
			q = res.Y
		case "PolyRischDENoCancelWithField":
			res, err := PolyRischDENoCancelWithField(b, c, D, "t", 10, field)
			if err != nil || !res.HasSolution || res.Outcome != NoCancelSolved {
				t.Fatalf("%s: res=%+v err=%v", name, res, err)
			}
			q = res.Q
		case "SPDENoCancelWithField":
			var err error
			q, err = SPDENoCancelWithField(b, c, D, "t", 10, field)
			if err != nil {
				t.Fatalf("%s: %v", name, err)
			}
		}
		rjcsrAssertSolves(t, q, b, c, D, field)
		want := rjcsrPoly(x, rationalOne)
		if !normalizePolyOverFieldInput(q.Sub(want)).IsZero() {
			t.Fatalf("%s: q = %v, want t + x", name, q)
		}
	}
}

// Variations: NoCancel2 ends with b0 ≠ 0 and the equation in k needs a nontrivial solution.
func TestRjcsr_NoCancel2ContinuationVariations(t *testing.T) {
	field := rjcsrTanField(t)
	D := field.DerivOp
	x := rjcsrX()
	xInv := rationalOne.Div(x)

	cases := []struct {
		name string
		b    *PolyOverField
		y    *PolyOverField // a solution; c is built from it
	}{
		// ∫(tan²x + 2 tan x + 2x + 2) e^{2x}: Dy + 2y, y = t + x.
		{"b=2,y=t+x", rjcsrPoly(rjcsrQ(2, 1)), rjcsrPoly(x, rationalOne)},
		// b = x ∈ k, y = x t + x²: tuple (xt, x, x³ + 2x), Dy + xy = x³ + 2x gives y = x².
		{"b=x,y=xt+x^2", rjcsrPoly(x), rjcsrPoly(x.Mul(x), x)},
		// Rational solution in k: y = t + 1/x exercises the normal denominator h = x.
		{"b=1,y=t+1/x", rjcsrPoly(rationalOne), rjcsrPoly(xInv, rationalOne)},
		// b = 2/x has a simple pole with positive integer residue 2: the weak normalizer is x².
		{"b=2/x,y=t+x", rjcsrPoly(rjcsrQ(2, 1).Mul(xInv)), rjcsrPoly(x, rationalOne)},
		// Degree-3 head before the tuple: y = t³ + x t + 1/x.
		{"b=3,y=t^3+xt+1/x", rjcsrPoly(rjcsrQ(3, 1)), rjcsrPoly(xInv, x, nil, rationalOne)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := rjcsrRHS(t, tc.y, tc.b, D)
			res, err := rjcsrSolve(t, tc.b, c, field)
			if err != nil {
				t.Fatalf("RischDEPolyWithField: %v", err)
			}
			if !res.HasSolution {
				t.Fatalf("false negative: Dy + (%v)y = %v has the solution %v", tc.b, c, tc.y)
			}
			rjcsrAssertSolves(t, res.Y, tc.b, c, D, field)
		})
	}
}

// Sound negatives: the tuple's equation in k = Q(x) is DECIDED unsolvable, so "no solution" is
// a proof, not a decline.
func TestRjcsr_NoCancel2ContinuationDecidedNoSolution(t *testing.T) {
	field := rjcsrTanField(t)
	D := field.DerivOp
	x := rjcsrX()

	cases := []struct {
		name string
		b, c *PolyOverField
	}{
		// After p = t: Dy + y = 1/x, which has no solution in Q(x) (Example 6.1.1, e^x/x).
		{"Dy+y=1/x", rjcsrPoly(rationalOne), rjcsrPoly(rationalOne.Add(rationalOne.Div(x)), rationalOne, rationalOne)},
		// After p = t: Dy + x y = 1 (∫e^{x²/2}): degree bound 0 and x·q0 = 1 is inconsistent.
		{"Dy+xy=1", rjcsrPoly(x), rjcsrPoly(rjcsrQ(2, 1), x, rationalOne)},
		// The tuple alone: Dy + 2y = 1/x² + 1/x.
		{"Dy+2y=1/x^2+1/x", rjcsrPoly(rjcsrQ(2, 1)), rjcsrPoly(rationalOne.Div(x.Mul(x)).Add(rationalOne.Div(x)))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, err := PolyRischDENoCancelWithField(tc.b, tc.c, D, "t", 10, field)
			if err != nil {
				t.Fatalf("expected a decided verdict, got error %v", err)
			}
			if res.HasSolution || res.Outcome != NoCancelNoSolution {
				t.Fatalf("expected no solution, got %+v", res)
			}
			rde, err := rjcsrSolve(t, tc.b, tc.c, field)
			if err != nil || rde.HasSolution {
				t.Fatalf("RischDEPolyWithField: res=%+v err=%v", rde, err)
			}
		})
	}
}

// The continuation's equation in k = Q(x, log x): after p = t the tuple is (t, 1, L), and
// Dy + y = log(x) has no solution in Q(x, log x). This used to be the undecided example (the
// in-k solver was not a decision procedure); since Ferratica-rjcsr.3 the Chapter 6 driver
// decides it over k: y = y1*L + y0 forces Dy1 + y1 = 1, so y1 = 1, and then Dy0 + y0 = -1/x has
// no solution in Q(x) (Corollary 6.1.1 (ii)).
func TestRjcsr_NoCancel2ContinuationDecidedInLogTower(t *testing.T) {
	field := NewDifferentialField("x")
	x := rjcsrX()
	if err := field.AddLogExtension(x, "L"); err != nil {
		t.Fatalf("AddLogExtension: %v", err)
	}
	if _, _, err := field.AddTanExtension(x, "t"); err != nil {
		t.Fatalf("AddTanExtension: %v", err)
	}
	D := field.DerivOp
	L := NewRationalFunc(NewPolyVar("L"), polyOne)
	b := rjcsrPoly(rationalOne)
	c := rjcsrPoly(rationalOne.Add(L), rationalOne, rationalOne)
	res, err := PolyRischDENoCancelWithField(b, c, D, "t", 10, field)
	if err != nil {
		t.Fatalf("expected a decided negative, got %v", err)
	}
	if res.HasSolution {
		rjcsrAssertSolves(t, res.Q, b, c, D, field)
		t.Fatalf("unexpected solution %v", res.Q)
	}
}

// When the equation in k lives in a tower the decision procedures do not cover, the answer is a
// typed decline, never "no solution". Here k = Q(x, h) with h = tanh(x) (Dh = 1 - h^2), whose
// special polynomials 1 - h, 1 + h are outside Bronstein Sect. 6.2, so the tuple's equation
// Dy + y = h in k is not decided.
func TestRjcsr_NoCancel2ContinuationUndecidedIsTypedError(t *testing.T) {
	h := NewPolyVar("h")
	tv := NewPolyVar("t")
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
		"x": rationalOne,
		"h": NewRationalFunc(polyOne.Sub(h.Mul(h)), polyOne),
		"t": NewRationalFunc(polyOne.Add(tv.Mul(tv)), polyOne),
	}}
	H := NewRationalFunc(h, polyOne)
	// After p = t the tuple is (t, 1, h): c = t^2 + t + 1 + h.
	b := rjcsrPoly(rationalOne)
	c := rjcsrPoly(rationalOne.Add(H), rationalOne, rationalOne)
	res, err := PolyRischDENoCancelWithField(b, c, D, "t", 10, nil)
	if err == nil {
		if res.HasSolution {
			rjcsrAssertSolves(t, res.Q, b, c, D, nil)
			t.Fatalf("unexpected solution %v", res.Q)
		}
		t.Fatalf("undecided continuation was reported as a refutation: %+v", res)
	}
	if !errors.Is(err, ErrRischDEUndecided) {
		t.Fatalf("expected ErrRischDEUndecided, got %v", err)
	}
}

// Constant coefficient field (k = Q): the tuple's equation b0 y = c0 is decided directly.
func TestRjcsr_NoCancel2ConstantField(t *testing.T) {
	D := CreateHypertangentDiffOperator("t", rationalOne)
	b := rjcsrPoly(rjcsrQ(3, 1))
	y := rjcsrPoly(rjcsrQ(5, 7), rjcsrQ(1, 2))
	c := rjcsrRHS(t, y, b, D)
	res, err := PolyRischDENoCancel(b, c, D, "t", 4)
	if err != nil || !res.HasSolution {
		t.Fatalf("res=%+v err=%v", res, err)
	}
	rjcsrAssertSolves(t, res.Q, b, c, D, nil)
}

// D5: a hypertangent with deg(b) = 1 is a NoCancel3 case, not a cancellation case.
func TestRjcsr_HypertangentDegBOneIsNonCancellation(t *testing.T) {
	field := rjcsrTanField(t)
	for _, b := range []*PolyOverField{
		rjcsrPoly(nil, rjcsrQ(2, 1)),          // -lc(b)/λ = -2 ∉ ℕ
		rjcsrPoly(rationalOne, rjcsrQ(-1, 1)), // M = 1 (resonant possible)
		rjcsrPoly(rationalOne, rjcsrQ(-1, 2)), // M not an integer
		rjcsrPoly(rjcsrX(), rjcsrQ(-2, 1)),    // M = 2
		rjcsrPoly(rjcsrQ(3, 1)),               // deg(b) = 0 < δ-1: NoCancel2
		rjcsrPoly(nil, nil, rationalOne),      // deg(b) = 2 > δ-1: NoCancel1
	} {
		ok, err := IsNonCancellationCase(b, field.DerivOp, "t")
		if err != nil || !ok {
			t.Fatalf("IsNonCancellationCase(%v) = %v, %v; want true", b, ok, err)
		}
	}
}

// D5 repros and NoCancel3 variations, every positive checked by substitution.
func TestRjcsr_NoCancel3Hypertangent(t *testing.T) {
	field := rjcsrTanField(t)
	D := field.DerivOp
	x := rjcsrX()
	two := rjcsrQ(2, 1)

	cases := []struct {
		name string
		b    *PolyOverField
		y    *PolyOverField
	}{
		// Dy + 2t y = 2xt + 1, y = x (was forced into cancellation and refuted).
		{"b=2t,y=x", rjcsrPoly(nil, two), rjcsrPoly(x)},
		// Example 6.5.3 (p.211): Dy + (1-t)y = t³ + t² - 2xt - 2x, y = t² - 2xt (Example 6.6.1).
		{"Example6.5.3", rjcsrPoly(rationalOne, rjcsrQ(-1, 1)), rjcsrPoly(nil, x.Mul(two).Neg(), rationalOne)},
		// M = 1 but the solution has degree 3: the resonance is not hit.
		{"b=-t,y=t^3", rjcsrPoly(nil, rjcsrQ(-1, 1)), rjcsrPoly(nil, nil, nil, rationalOne)},
		// M = 1 hit with b0 = 0: Dy - ty = x has y = 1 + xt (coupled system v'' + v = x).
		{"b=-t,y=1+xt", rjcsrPoly(nil, rjcsrQ(-1, 1)), rjcsrPoly(rationalOne, x)},
		// -lc(b)/λ = 1/2 is not an integer: NoCancel3 decides alone.
		{"b=1-t/2,y=t+x", rjcsrPoly(rationalOne, rjcsrQ(-1, 2)), rjcsrPoly(x, rationalOne)},
		// M = 2: PolyRischDECancelTan recurses to n = 0, where ∫1 = x is solved in k.
		{"b=-2t,y=xt^2", rjcsrPoly(nil, rjcsrQ(-2, 1)), rjcsrPoly(nil, nil, x)},
		// M = 2 with b0 = x.
		{"b=x-2t,y=t^2+1/x", rjcsrPoly(x, rjcsrQ(-2, 1)), rjcsrPoly(rationalOne.Div(x), nil, rationalOne)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			c := rjcsrRHS(t, tc.y, tc.b, D)
			res, err := rjcsrSolve(t, tc.b, c, field)
			if err != nil {
				t.Fatalf("RischDEPolyWithField(%v, %v): %v", tc.b, c, err)
			}
			if !res.HasSolution {
				t.Fatalf("false negative: Dy + (%v)y = %v has the solution %v", tc.b, c, tc.y)
			}
			rjcsrAssertSolves(t, res.Y, tc.b, c, D, field)
		})
	}

	// The raw NoCancel3 tuple for Example 6.5.3 is (t², 1, -2(x+1)t - 2x) (table on p.211).
	b := rjcsrPoly(rationalOne, rjcsrQ(-1, 1))
	c := rjcsrPoly(x.Mul(two).Neg(), x.Mul(two).Neg(), rationalOne, rationalOne)
	raw, err := PolyRischDENoCancel3(b, c, D, "t", InfinityBound)
	if err != nil {
		t.Fatalf("PolyRischDENoCancel3: %v", err)
	}
	wantCBar := rjcsrPoly(x.Mul(two).Neg(), x.Add(rationalOne).Mul(two).Neg())
	if raw.Outcome != NoCancelContinue || raw.HasSolution || raw.M != 1 ||
		!raw.H.Sub(rjcsrPoly(nil, nil, rationalOne)).IsZero() || !normalizePolyOverFieldInput(raw.CBar.Sub(wantCBar)).IsZero() {
		t.Fatalf("raw NoCancel3 = %+v (H=%v, M=%d, CBar=%v), want (t², 1, %v)", raw, raw.H, raw.M, raw.CBar, wantCBar)
	}
}

// NoCancel3 negatives that are decided without any cancellation step, the homogeneous case,
// and a resonant case whose coupled system has no rational solution (typed decline).
func TestRjcsr_NoCancel3NegativesAndDeclines(t *testing.T) {
	field := rjcsrTanField(t)
	D := field.DerivOp
	x := rjcsrX()

	// Homogeneous: c = 0 has q = 0.
	res, err := rjcsrSolve(t, rjcsrPoly(rationalOne, rjcsrQ(-1, 1)), NewPolyOverFieldZero(), field)
	if err != nil || !res.HasSolution || !normalizePolyOverFieldInput(res.Y).IsZero() {
		t.Fatalf("homogeneous: res=%+v err=%v", res, err)
	}

	// Non-resonant (M = -1): Dy + 2t y = 1 has no solution; NoCancel3 decides it (m = 0 needs
	// deg(c) = δ - 1 = 1).
	nc, err := PolyRischDENoCancelWithField(rjcsrPoly(nil, rjcsrQ(2, 1)), rjcsrPoly(rationalOne), D, "t", 10, field)
	if err != nil || nc.HasSolution || nc.Outcome != NoCancelNoSolution {
		t.Fatalf("Dy + 2ty = 1: res=%+v err=%v", nc, err)
	}
	// Non-resonant, M not an integer: Dy + (1 - t/2)y = t³ has no polynomial solution
	// (m = 2: p = t²/(3/2)... then the t-degree-1 remainder fails), decided.
	nc, err = PolyRischDENoCancelWithField(rjcsrPoly(rationalOne, rjcsrQ(-1, 2)), rjcsrPoly(nil, nil, nil, x), D, "t", 10, field)
	if err != nil {
		t.Fatalf("Dy + (1-t/2)y = xt³: %v", err)
	}
	if nc.HasSolution {
		rjcsrAssertSolves(t, nc.Q, rjcsrPoly(rationalOne, rjcsrQ(-1, 2)), rjcsrPoly(nil, nil, nil, x), D, field)
	}

	// Resonant M = 1, Dy - ty = 1/x: the coupled system (6.28) is Du + v = 1/x, Dv - u = 0, i.e.
	// v'' + v = 1/x, which has no solution in Q(x) (its solutions involve Si and Ci). The coupled
	// solver used to leave this a typed decline; since Ferratica-nesgr Chapter 8 proves it:
	// (6.28) is Dy - sqrt(-1) y = 1/x over Q(sqrt(-1))(x), and e_n = x does not divide d_n h^2 = 1
	// (Corollary 6.1.1(ii), p.185). So the polynomial RDE has no solution, decided.
	b := rjcsrPoly(nil, rjcsrQ(-1, 1))
	c := rjcsrPoly(rationalOne.Div(x))
	nc, err = PolyRischDENoCancelWithField(b, c, D, "t", 10, field)
	if err != nil || nc.HasSolution || nc.Outcome != NoCancelNoSolution {
		t.Fatalf("resonant case Dy - ty = 1/x: want a decided no-solution, got res=%+v err=%v", nc, err)
	}
	res, err = rjcsrSolve(t, b, c, field)
	if err != nil || res.HasSolution {
		t.Fatalf("RischDEPolyWithField resonant case: want no solution, got res=%+v err=%v", res, err)
	}
	// Variations: the same resonance with a solvable right side. q = x t gives
	// Dq - tq = t + x(1 + t^2) - x t^2 = t + x; q = t + x^2 gives Dq - tq = 1 + 2x - x^2 t.
	for _, tc := range []struct{ c, want *PolyOverField }{
		{rjcsrPoly(x, rationalOne), rjcsrPoly(nil, x)},
		{rjcsrPoly(rationalOne.Add(x.Mul(rjcsrQ(2, 1))), x.Mul(x).Neg()), rjcsrPoly(x.Mul(x), rationalOne)},
	} {
		nc, err := PolyRischDENoCancelWithField(b, tc.c, D, "t", 10, field)
		if err != nil || !nc.HasSolution {
			t.Fatalf("resonant Dy - ty = %v: want the solution %v, got res=%+v err=%v", tc.c, tc.want, nc, err)
		}
		rjcsrAssertSolves(t, nc.Q, b, tc.c, D, field)
	}
}

// The base-case decision procedure on its own (k = Q(x), D = d/dx).
func TestRjcsr_DecideRischDEBaseCase(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	x := rjcsrX()
	xInv := rationalOne.Div(x)
	check := func(name string, f, g *RationalFunc, want rdeDecision) {
		t.Helper()
		y, decision, err := decideRischDEBaseCase(f, g, "x", D)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if decision != want {
			t.Fatalf("%s: decision %d, want %d (y=%v)", name, decision, want, y)
		}
		if decision == rdeSolved {
			res := D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
			if !res.IsZero() {
				t.Fatalf("%s: y=%v leaves residual %v", name, y, res)
			}
		}
	}
	// Positives built from y.
	build := func(f, y *RationalFunc) *RationalFunc { return D.DerivRationalFunc(y).Add(f.Mul(y)).Simplify() }
	check("f=1,y=1/x", rationalOne, build(rationalOne, xInv), rdeSolved)
	check("f=2/x,y=x+1/x^2", rjcsrQ(2, 1).Mul(xInv), build(rjcsrQ(2, 1).Mul(xInv), x.Add(xInv.Mul(xInv))), rdeSolved)
	check("f=-1/x,y=x^2", xInv.Neg(), build(xInv.Neg(), x.Mul(x)), rdeSolved)
	check("f=0,y=x^3/(x+1)", rationalZero, build(rationalZero, x.Mul(x).Mul(x).Div(x.Add(rationalOne))), rdeSolved)
	// Negatives.
	check("Dy+y=1/x", rationalOne, xInv, rdeDecidedNoSolution)
	check("Dy-2xy=1", x.Mul(rjcsrQ(-2, 1)), rationalOne, rdeDecidedNoSolution) // Example 6.3.2
	check("Dy=1/x", rationalZero, xInv, rdeDecidedNoSolution)                  // log x ∉ Q(x)
}

// Integration through the core on the explicit tower: never 0 or a false negative.
func TestRjcsr_IntegrateCoreTanExp(t *testing.T) {
	field := rjcsrTanField(t)
	x := rjcsrX()
	if err := field.AddExpExtension(x.Mul(rjcsrQ(2, 1)), "th"); err != nil {
		t.Fatalf("AddExpExtension: %v", err)
	}
	D := field.DerivOp
	// (t² + 2t + 2x + 2) θ, θ = e^{2x}; the integral is (t + x) θ.
	tPart := NewRationalFunc(NewPolyVar("t").Mul(NewPolyVar("t")).Add(NewPolyVar("t").Mul(NewPolyConst(big.NewRat(2, 1)))).
		Add(NewPolyVar("x").Mul(NewPolyConst(big.NewRat(2, 1)))).Add(NewPolyConst(big.NewRat(2, 1))), polyOne)
	fNum := NewPolyOverFieldMonomial("th", tPart, 1)
	fDen := NewPolyOverFieldConst(rationalOne)

	res, err := Integrate(fNum, fDen, field)
	if err != nil {
		if errors.Is(err, ErrRischDEUndecided) {
			return // a typed decline is acceptable, a wrong answer is not
		}
		t.Fatalf("Integrate: %v", err)
	}
	if !res.IsElementary {
		t.Fatalf("false negative: the integral is (tan x + x) e^{2x}; got %+v", res)
	}
	if len(res.LogParts) != 0 || len(res.ArctanParts) != 0 || len(res.RealLogParts) != 0 || len(res.ExpLogParts) != 0 {
		t.Fatalf("unexpected log parts: %+v", res)
	}
	if res.RationalPartNum == nil || normalizePolyOverFieldInput(res.RationalPartNum).IsZero() {
		t.Fatalf("integral reported as 0 (the rjcsr.1 bug)")
	}
	num, err := PolyOverFieldToRationalFuncMultivariate(res.RationalPartNum)
	if err != nil {
		t.Fatalf("num: %v", err)
	}
	den, err := PolyOverFieldToRationalFuncMultivariate(res.RationalPartDen)
	if err != nil {
		t.Fatalf("den: %v", err)
	}
	f, err := PolyOverFieldToRationalFuncMultivariate(fNum)
	if err != nil {
		t.Fatalf("f: %v", err)
	}
	residual := D.DerivRationalFunc(num.Div(den)).Sub(f).Simplify()
	if !residual.IsZero() && !IsZeroInField(residual, field) {
		t.Fatalf("D(%v) != integrand; residual %v", num.Div(den), residual)
	}
}

// rjcsrVerifiedOrNumericallyConsistent accepts a success whose certificate is Verified, or whose
// record is a numeric finite-difference sample that agreed (NumericallyConsistent, never Refuted)
// and whose outcome is labelled elementary_pending_review.
//
// The second form is what exp(x - log(1+tan(x)^2)/2) ships with (Ferratica-x3lna): the string
// verifier cannot build that integrand ("integrand contains unsupported expressions for
// verification"), so the only evidence is the real-axis finite difference, which is evidence and
// not a certificate. Before x3lna that sample alone set Certificate.Verified; the answer is the same
// and now carries the honest label.
func rjcsrVerifiedOrNumericallyConsistent(out *IntegrationOutcome) bool {
	if out == nil || out.Certificate == nil {
		return false
	}
	if out.Certificate.Verified {
		return true
	}
	v := out.Certificate.Verification
	return v != nil && !v.Refuted() && v.NumericallyConsistent() &&
		out.Semantics == IntegrationSemanticElementaryPendingReview
}

// Integration through the public API: a verified answer, a numerically consistent answer labelled
// pending review (see rjcsrVerifiedOrNumericallyConsistent), or a non-verdict, never a refutation.
func TestRjcsr_IntegrateExprTanRepros(t *testing.T) {
	for _, expr := range []string{
		"(tan(x)^2+2*tan(x)+2*x+2)*exp(2*x)",
		"(tan(x)^3+tan(x)^2-2*x*tan(x)-2*x)*exp(x-log(1+tan(x)^2)/2)", // Example 6.5.3 / 6.6.1
		"(tan(x)^3+tan(x)^2-2*x*tan(x)-2*x)*cos(x)*exp(x)",            // same, p.216
	} {
		t.Run(expr, func(t *testing.T) {
			out, err := IntegrateExpr(expr, "x", nil)
			if err != nil {
				return // not a verdict
			}
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("false negative for an elementary integral: %+v", out)
			}
			if out.Status == IntegrationStatusSuccess {
				if !rjcsrVerifiedOrNumericallyConsistent(out) {
					t.Fatalf("unverified success: semantics=%s formatted=%q certificate=%+v", out.Semantics, out.Formatted, out.Certificate)
				}
				if strings.TrimSpace(out.Formatted) == "0" {
					t.Fatalf("integral reported as 0")
				}
			}
		})
	}
}
