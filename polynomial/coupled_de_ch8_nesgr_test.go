package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// Planted solutions of the coupled differential system (8.1), Bronstein Ch.8 p.257
// (Ferratica-nesgr). With f1 = 0, f2 = 1 and the planted y1 = t^d, y2 = x*t^(d-1),
//
//	Dy1 + f1*y1 - f2*y2 = g1,   Dy2 + f2*y1 + f1*y2 = g2
//
// defines g1, g2 in k[t]. A solver that follows Ch.8 must find a solution of degree <= d (the
// system's solution is unique when the homogeneous system has only the zero solution, which
// holds here: y1 + y2*sqrt(-1) = c*exp(-sqrt(-1)*x) is not in k(t) for these towers).
func plantedCoupledTower(t *testing.T, kind string) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	xRF := NewRationalFunc(NewPolyVar("x"), polyOne)
	var err error
	switch kind {
	case "log":
		err = field.AddLogExtension(xRF, "t")
	case "exp":
		err = field.AddExpExtension(xRF, "t")
	case "tan":
		_, _, err = field.AddTanExtension(xRF, "t")
	}
	if err != nil {
		t.Fatalf("%s tower: %v", kind, err)
	}
	return field
}

func plantedCoupledRHS(t *testing.T, field *DifferentialField, d int) (y1, y2, g1, g2 *PolyOverField) {
	t.Helper()
	D := field.DerivOp
	y1 = NewPolyOverFieldMonomial("t", rationalOne, d)
	y2 = NewPolyOverFieldMonomial("t", NewRationalFunc(NewPolyVar("x"), polyOne), d-1)
	Dy1, err := D.DerivPolyOverField(y1)
	if err != nil {
		t.Fatal(err)
	}
	Dy2, err := D.DerivPolyOverField(y2)
	if err != nil {
		t.Fatal(err)
	}
	return y1, y2, normalizePolyOverFieldInput(Dy1.Sub(y2)), normalizePolyOverFieldInput(Dy2.Add(y1))
}

func TestCoupledDESystemPlantedSolutionsNesgr(t *testing.T) {
	for _, kind := range []string{"log", "exp", "tan"} {
		for d := 1; d <= 3; d++ {
			t.Run(fmt.Sprintf("%s/d=%d", kind, d), func(t *testing.T) {
				field := plantedCoupledTower(t, kind)
				_, _, g1, g2 := plantedCoupledRHS(t, field, d)
				res, err := CoupledDESystem(NewPolyOverFieldZero(), NewPolyOverFieldConst(rationalOne), g1, g2, field, "t", 0)
				if err != nil {
					t.Fatalf("error: %v", err)
				}
				if res == nil || !res.HasSolution {
					t.Fatalf("no solution reported for planted y1 = t^%d, y2 = x*t^%d (g1 = %v, g2 = %v)", d, d-1, g1, g2)
				}
				D := field.DerivOp
				Dy1, _ := D.DerivPolyOverField(res.Y1)
				Dy2, _ := D.DerivPolyOverField(res.Y2)
				r1 := normalizePolyOverFieldInput(Dy1.Sub(res.Y2).Sub(g1))
				r2 := normalizePolyOverFieldInput(Dy2.Add(res.Y1).Sub(g2))
				if !r1.IsZero() || !r2.IsZero() {
					t.Fatalf("returned (%v, %v) does not solve the system: residuals %v, %v", res.Y1, res.Y2, r1, r2)
				}
			})
		}
	}
}

func rfX(t *testing.T, s string) *RationalFunc {
	t.Helper()
	if s == "0" {
		return rationalZero
	}
	return mustParseRational(t, s)
}

func tanTowerNesgr(t *testing.T, arg string) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	if _, _, err := field.AddTanExtension(rfX(t, arg), "t"); err != nil {
		t.Fatalf("tan(%s) tower: %v", arg, err)
	}
	return field
}

func kConst(r *RationalFunc) *PolyOverField { return NewPolyOverFieldConst(r) }

// Bronstein Ex 5.10.2 (pp.169-170): sin(x)/x with t = tan(x/2). CoupledDESystem(0, 1, 2/x, 0)
// returns "no solution": the right side 2/x has a pole that no solution in Q(x) can produce
// (Corollary 6.1.1(ii): e_n = x does not divide d_n h^2 = 1).
func TestCoupledDESystemEx5102NoSolutionNesgr(t *testing.T) {
	field := tanTowerNesgr(t, "x/2")
	res, err := CoupledDESystemInK(kConst(rationalZero), kConst(rationalOne), kConst(rfX(t, "2/x")), kConst(rationalZero), field, "t", 0)
	if err != nil {
		t.Fatalf("not decided: %v", err)
	}
	if res.HasSolution || res.Decision != rdeDecidedNoSolution || res.Certificate == nil {
		t.Fatalf("want a certified no-solution, got %+v", res)
	}
	if res.Certificate.Theorem != "Corollary 6.1.1(ii), p.185" || !strings.Contains(res.Certificate.Step, "RdeNormalDenominator") {
		t.Fatalf("certificate %v", res.Certificate)
	}
	// Variations: other right sides with a simple pole, and a solvable neighbour.
	for _, g := range []string{"1/x", "2/(x+1)", "x/(x^2+1)"} {
		res, err := CoupledDESystemInK(kConst(rationalZero), kConst(rationalOne), kConst(rfX(t, g)), kConst(rationalZero), field, "t", 0)
		if err != nil || res.HasSolution || res.Certificate == nil {
			t.Errorf("g1 = %s: want a certified no-solution, got %+v, %v", g, res, err)
		}
	}
	res, err = CoupledDESystemInK(kConst(rationalZero), kConst(rationalOne), kConst(rfX(t, "x")), kConst(rationalZero), field, "t", 0)
	if err != nil || !res.HasSolution {
		t.Fatalf("Dc - d = x, Dd + c = 0 has the solution (1, -x) (spec §2.1): %+v, %v", res, err)
	}
	if !res.Y1.LeadingCoeff().Sub(rationalOne).IsZero() || !res.Y2.LeadingCoeff().Add(rfX(t, "x")).IsZero() {
		t.Fatalf("want (1, -x), got (%v, %v)", res.Y1, res.Y2)
	}
}

// Bronstein Ex 5.10.3 (pp.170-171): CoupledDESystem(0, 6, x^2, 1) = (x/18 + 1/6, 1/108 - x^2/6).
func TestCoupledDESystemEx5103Nesgr(t *testing.T) {
	field := tanTowerNesgr(t, "x")
	res, err := CoupledDESystemInK(kConst(rationalZero), kConst(NewRationalFuncFromInt(6)), kConst(rfX(t, "x^2")), kConst(rationalOne), field, "t", 0)
	if err != nil || !res.HasSolution {
		t.Fatalf("want the book's solution, got %+v, %v", res, err)
	}
	if !res.Y1.LeadingCoeff().Sub(rfX(t, "x/18+1/6")).IsZero() || !res.Y2.LeadingCoeff().Sub(rfX(t, "1/108-x^2/6")).IsZero() {
		t.Fatalf("got (%v, %v)", res.Y1, res.Y2)
	}
}

// Bronstein Ex 8.4.1 (pp.265-267), k = Q(x), t = tan(x).
func TestCoupledDESystemEx841Nesgr(t *testing.T) {
	field := tanTowerNesgr(t, "x")
	// Step 4: CoupledDESystem(0, 4x - 2, 2 - 8x^2, 4 - 4x) = (-1, 2x + 1).
	res, err := CoupledDESystemInK(kConst(rationalZero), kConst(rfX(t, "4*x-2")), kConst(rfX(t, "2-8*x^2")), kConst(rfX(t, "4-4*x")), field, "t", 0)
	if err != nil || !res.HasSolution || !res.Y1.LeadingCoeff().Add(rationalOne).IsZero() || !res.Y2.LeadingCoeff().Sub(rfX(t, "2*x+1")).IsZero() {
		t.Fatalf("step 4: want (-1, 2x+1), got %+v, %v", res, err)
	}
	// Step 6b: CoupledDESystem(0, 4x, 0, 4x) = (1, 0).
	res, err = CoupledDESystemInK(kConst(rationalZero), kConst(rfX(t, "4*x")), kConst(rationalZero), kConst(rfX(t, "4*x")), field, "t", 0)
	if err != nil || !res.HasSolution || !res.Y1.LeadingCoeff().Sub(rationalOne).IsZero() || !res.Y2.IsZero() {
		t.Fatalf("step 6b: want (1, 0), got %+v, %v", res, err)
	}
	// Step 3: z1 + z2 sqrt(-1) = c1(sqrt(-1)) + c2(sqrt(-1)) sqrt(-1) = 2(1 - 4x^2) + 4(1 - x) sqrt(-1).
	q := ksArith{a: NewRationalFuncFromInt(-1), t: "t"}
	c1 := NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(-1), 2).Add(NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(2), 1)).Add(kConst(rfX(t, "1-8*x^2")))
	c2 := kConst(rfX(t, "2-4*x"))
	z := q.add(q.evalAtS(c1), q.mul(q.evalAtS(c2), ksElem{rationalZero, rationalOne}))
	if !z.u.Sub(rfX(t, "2*(1-4*x^2)")).IsZero() || !z.v.Sub(rfX(t, "4*(1-x)")).IsZero() {
		t.Fatalf("step 3: z = %v", z)
	}
	// (8.15): the whole polynomial problem, bound 2 (Lemma 6.3.5), solution (t - 1, 2x).
	f1 := NewPolyOverFieldMonomial("t", NewRationalFuncFromInt(-2), 1)
	out, err := CoupledDESystem(f1, kConst(rfX(t, "4*x")), c1, c2, field, "t", 0)
	if err != nil || !out.HasSolution {
		t.Fatalf("(8.15): %+v, %v", out, err)
	}
	wantQ1 := NewPolyOverFieldMonomial("t", rationalOne, 1).Sub(kConst(rationalOne))
	if !normalizePolyOverFieldInput(out.Y1.Sub(wantQ1)).IsZero() || !normalizePolyOverFieldInput(out.Y2.Sub(kConst(rfX(t, "2*x")))).IsZero() {
		t.Fatalf("(8.15): want (t - 1, 2x), got (%v, %v)", out.Y1, out.Y2)
	}
}

// Soundness sweep: for planted solutions the solver may decline, but it must never certify
// "no solution", and every solution it returns must satisfy the system.
func TestCoupledDESystemNeverRefutesPlantedSolutionsNesgr(t *testing.T) {
	type tower struct {
		name  string
		build func() *DifferentialField
	}
	towers := []tower{
		{"log", func() *DifferentialField { return plantedCoupledTower(t, "log") }},
		{"exp", func() *DifferentialField { return plantedCoupledTower(t, "exp") }},
		{"tan", func() *DifferentialField { return plantedCoupledTower(t, "tan") }},
		{"tan2", func() *DifferentialField { return tanTowerNesgr(t, "x/2") }},
	}
	poly := func(terms ...string) *PolyOverField {
		p := NewPolyOverFieldZero()
		for i, s := range terms {
			if s == "" {
				continue
			}
			p = p.Add(NewPolyOverFieldMonomial("t", rfX(t, s), i))
		}
		return normalizePolyOverFieldInput(p)
	}
	bs := [][2]*PolyOverField{
		{poly(), poly("1")}, {poly("1"), poly()}, {poly("x"), poly("1")}, {poly(), poly("x")},
		{poly("", "1"), poly()}, {poly("", "-2"), poly("x")}, {poly("1", "1"), poly("1")},
		{poly(), poly()}, {poly("", "", "1"), poly("1")},
	}
	qs := [][2]*PolyOverField{
		{poly("2"), poly("3")}, {poly("x"), poly("1/x")}, {poly("", "1"), poly("x")},
		{poly("2", "", "1"), poly()}, {poly("1", "x", "1"), poly("", "1")}, {poly("", "", "", "1"), poly("x", "", "x")},
	}
	solved, undecided := 0, 0
	defer func() { t.Logf("planted sweep: %d solved, %d undecided, 0 refuted", solved, undecided) }()
	for _, tw := range towers {
		for bi, b := range bs {
			for qi, q := range qs {
				field := tw.build()
				D := field.DerivOp
				dq1, _ := D.DerivPolyOverField(q[0])
				dq2, _ := D.DerivPolyOverField(q[1])
				g1 := normalizePolyOverFieldInput(dq1.Add(b[0].Mul(q[0])).Sub(b[1].Mul(q[1])))
				g2 := normalizePolyOverFieldInput(dq2.Add(b[1].Mul(q[0])).Add(b[0].Mul(q[1])))
				// Chapter 8 alone (no legacy fallback), so the counts measure the decision procedure.
				res := coupledSystemPolyCh8(field, "t", b[0], b[1], g1, g2, -1)
				switch res.Decision {
				case rdeUndecided:
					undecided++
					t.Logf("%s b%d q%d: undecided: %s", tw.name, bi, qi, res.Reason)
					continue
				case rdeDecidedNoSolution:
					t.Errorf("%s b%d q%d: certified no-solution %v for a planted solution (%v, %v)", tw.name, bi, qi, res.Certificate, q[0], q[1])
					continue
				}
				if !coupledPolyResidualZero(D, b[0], b[1], g1, g2, res.Q.p1, res.Q.p2) {
					t.Errorf("%s b%d q%d: returned %v does not solve the system", tw.name, bi, qi, res.Q)
				}
				solved++
				// The public entry point agrees.
				if out, err := CoupledDESystem(b[0], b[1], g1, g2, field, "t", 0); err != nil || !out.HasSolution {
					t.Errorf("%s b%d q%d: CoupledDESystem: %+v, %v", tw.name, bi, qi, out, err)
				}
			}
		}
	}
}

// Soundness sweep for the field problem over the base field Q(x) (Chapter 6 over Q(sqrt(-1))(x)):
// planted solutions with poles, coefficients f with simple poles of integer and non-integer
// residue (the weak normalizer), never refuted; every returned solution satisfies (8.1).
func TestCoupledSystemOverBaseFieldNeverRefutesPlantedNesgr(t *testing.T) {
	field := tanTowerNesgr(t, "x")
	k, _, err := newRDECoeffField(field.DerivOp, field, "t", 0)
	if err != nil || !k.base {
		t.Fatalf("coefficient field: %v base=%v", err, k != nil && k.base)
	}
	D := k.D
	fs := [][2]string{{"0", "1"}, {"1", "0"}, {"1/x", "0"}, {"2/x", "1"}, {"0", "1/x"}, {"x", "x"}, {"-3/x", "2"}, {"1/(x^2+1)", "x"}, {"0", "0"}}
	ys := [][2]string{{"1", "0"}, {"x", "1/x"}, {"1/x^2", "x/(x+1)"}, {"x^3", "-x"}, {"1/(x^2+1)", "0"}, {"x^4/(x-1)^2", "1/x^3"}}
	solved := 0
	for fi, f := range fs {
		for yi, y := range ys {
			f1, f2 := rfX(t, f[0]), rfX(t, f[1])
			y1, y2 := rfX(t, y[0]), rfX(t, y[1])
			g1 := D.DerivRationalFunc(y1).Add(f1.Mul(y1)).Sub(f2.Mul(y2)).Simplify()
			g2 := D.DerivRationalFunc(y2).Add(f2.Mul(y1)).Add(f1.Mul(y2)).Simplify()
			res := coupledSystemOverField(k, NewRationalFuncFromInt(-1), f1, f2, g1, g2)
			switch res.Decision {
			case rdeDecidedNoSolution:
				t.Errorf("f%d y%d: certified no-solution %v for the planted (%v, %v)", fi, yi, res.Certificate, y1, y2)
			case rdeUndecided:
				t.Errorf("f%d y%d: undecided over the base field: %s", fi, yi, res.Reason)
			default:
				r1 := D.DerivRationalFunc(res.Y1).Add(f1.Mul(res.Y1)).Sub(f2.Mul(res.Y2)).Sub(g1).Simplify()
				r2 := D.DerivRationalFunc(res.Y2).Add(f2.Mul(res.Y1)).Add(f1.Mul(res.Y2)).Sub(g2).Simplify()
				if !r1.IsZero() || !r2.IsZero() {
					t.Errorf("f%d y%d: (%v, %v) does not solve (8.1)", fi, yi, res.Y1, res.Y2)
				}
				solved++
			}
		}
	}
	t.Logf("base field sweep: %d solved", solved)
}

// Ex 5.10.2 end to end: the exact core proves sin(x)/x not elementary through the coupled system
// and records the certificate, without changing what is printed (NonElementaryReason stays empty).
func TestSinOverXCarriesCertificateNesgr(t *testing.T) {
	for _, expr := range []string{"sin(x)/x", "sin(x)/(x+1)", "cos(x)/x", "sin(2*x)/x"} {
		core, err := integrateExprExactCore(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("%s: core: %v", expr, err)
		}
		r := core.Result
		if r.IsElementary {
			t.Fatalf("%s: core claims an elementary integral", expr)
		}
		c := r.NonElementaryCertificate
		if c == nil {
			t.Fatalf("%s: no certificate", expr)
		}
		if c.Theorem != "Theorem 5.10.3, p.167 (proof pp.168-169)" || c.Inner == nil || c.Inner.Theorem != "Corollary 6.1.1(ii), p.185" {
			t.Fatalf("%s: certificate chain %v", expr, c)
		}
		if r.NonElementaryReason != "" {
			t.Fatalf("%s: the certificate must not change the public classification (NonElementaryReason %q)", expr, r.NonElementaryReason)
		}
	}
}

// The printed PolyRischDENoCancel2 box (p.209) reports "no solution" when deg(c) < delta - 1 and
// n != 0, though q in k may remain: t = tan(x), b = 1, q = t^2 + 2 has bound n = 2; removing t^2
// leaves c = 2 with n = 1, where the box computes m = -1. Lemma 6.5.1(ii) forces q in k there.
func TestNoCancel2RemainderInKNesgr(t *testing.T) {
	field := tanTowerNesgr(t, "x")
	D := field.DerivOp
	for _, tc := range []struct{ b1, b2, q1, q2 *PolyOverField }{
		{kConst(rationalOne), NewPolyOverFieldZero(), NewPolyOverFieldMonomial("t", rationalOne, 2).Add(kConst(NewRationalFuncFromInt(2))), NewPolyOverFieldZero()},
		{kConst(rationalOne), kConst(rationalOne), NewPolyOverFieldMonomial("t", rationalOne, 3).Add(kConst(rfX(t, "x"))), kConst(rationalOne)},
		{NewPolyOverFieldZero(), NewPolyOverFieldZero(), NewPolyOverFieldMonomial("t", rationalOne, 2).Add(kConst(rfX(t, "x^2"))), kConst(rfX(t, "x"))},
	} {
		dq1, _ := D.DerivPolyOverField(tc.q1)
		dq2, _ := D.DerivPolyOverField(tc.q2)
		g1 := normalizePolyOverFieldInput(dq1.Add(tc.b1.Mul(tc.q1)).Sub(tc.b2.Mul(tc.q2)))
		g2 := normalizePolyOverFieldInput(dq2.Add(tc.b2.Mul(tc.q1)).Add(tc.b1.Mul(tc.q2)))
		res := coupledSystemPolyCh8(field, "t", tc.b1, tc.b2, g1, g2, -1)
		if res.Decision != rdeSolved || !coupledPolyResidualZero(D, tc.b1, tc.b2, g1, g2, res.Q.p1, res.Q.p2) {
			t.Errorf("b = (%v, %v), planted (%v, %v): %+v", tc.b1, tc.b2, tc.q1, tc.q2, res)
		}
	}
}
