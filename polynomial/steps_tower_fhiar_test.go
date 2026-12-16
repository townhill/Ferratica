package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Tower justification in steps mode and the full (9.9) exponential check (Ferratica-fhiar).
// The recorded values are compared with Bronstein Ex 5.2.1 and Ex 5.2.2 (printed pp.134-135, read
// off Bronstein/Images/Chapter 5/page_150.png and page_151.png) and Corollary 9.3.1 (p.284).

func fhTower(t *testing.T, expr string) *StepsReport {
	t.Helper()
	rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	return rep
}

func fhStep(t *testing.T, rep *StepsReport, id string) *DerivationStep {
	t.Helper()
	for _, s := range rep.TowerSteps {
		if s.ID == id {
			return s
		}
	}
	ids := make([]string, 0, len(rep.TowerSteps))
	for _, s := range rep.TowerSteps {
		ids = append(ids, s.ID)
	}
	t.Fatalf("%s: no tower step %q among %v", rep.Expr, id, ids)
	return nil
}

// Ex 5.2.1: t1 = log x and t2 = log(x+1) are monomials; for log(2x^2 + 2x), (9.8) is
// r_1/x + r_2/(x+1) = (2x+1)/(x^2+x) with the rational solution r_1 = r_2 = 1 (p.135; the page
// prints the second unknown as "r+2"), so c = t3 - t1 - t2 is a new constant.
func TestStepsEx521TowerFhiar(t *testing.T) {
	rep := fhTower(t, "log(x)*log(x+1)*log(2*x^2+2*x)")
	t1 := fhStep(t, rep, "tower.log.t1")
	k3Equal(t, "Da/a for t1", k3Work(t, t1, "(9.8): Σ r_i·(those derivatives) = Da/a, with Da/a"), "1/x")
	if k3Work(t, t1, "rational solutions") != "none" {
		t.Fatalf("t1 must be certified a monomial")
	}
	t2 := fhStep(t, rep, "tower.log.t2")
	k3Equal(t, "Da/a for t2", k3Work(t, t2, "(9.8): Σ r_i·(those derivatives) = Da/a, with Da/a"), "1/(x+1)")
	if !strings.Contains(k3Work(t, t2, "(9.8) unknowns"), "D(t1) = 1 / x") || k3Work(t, t2, "rational solutions") != "none" {
		t.Fatalf("t2 certificate: %+v", t2.Work)
	}
	dep := fhStep(t, rep, "tower.log.dependent")
	k3Equal(t, "Da/a for t3", k3Work(t, dep, "(9.8): Σ r_i·(those derivatives) = Da/a, with Da/a"), "(2*x+1)/(x^2+x)")
	if got := k3Work(t, dep, "rational solution"); got != "r(t1) = 1, r(t2) = 1" {
		t.Fatalf("(9.8) solution %q, want r(t1) = 1, r(t2) = 1", got)
	}
	k3Equal(t, "v", k3Work(t, dep, "v = Σ r_i t_i + Σ r_i u_i"), "t1 + t2")
	if !strings.Contains(k3Work(t, dep, "log(a) - v"), "clogd") {
		t.Fatalf("the constant c = t3 - t1 - t2 must be kept: %q", k3Work(t, dep, "log(a) - v"))
	}
}

// Ex 5.2.2: exp(x + log(x)/2). The builder splits exp(x)*exp(log(x)/2) (a recorded, labelled
// rewrite) and reads b = (1/2)*log x as the (9.9) solution r = 1/2, so exp(b) = x^(1/2) is
// algebraic, the book's conclusion (c = t3^2/(x t1) is a constant). The book's t1 = exp(2x) is
// presented here as exp(x)^2 over the monomial exp(x), for which (9.9) has no solution.
func TestStepsEx522TowerFhiar(t *testing.T) {
	rep := fhTower(t, "exp(2*x)+exp(x+log(x)/2)")
	norm := fhStep(t, rep, "tower.normalize")
	if norm.Deviation == "" {
		t.Fatalf("the normalization must be labelled as not a book step")
	}
	half := fhStep(t, rep, "tower.exp.log")
	if got := k3Work(t, half, "rational solution"); got != "r = 1/2" {
		t.Fatalf("(9.9) solution %q", got)
	}
	if !strings.Contains(k3Work(t, half, "exp(b) = f^(p/q)"), "radical") {
		t.Fatalf("exp(log(x)/2) must be adjoined as a radical: %+v", half.Work)
	}
	fam := fhStep(t, rep, "tower.exp.family")
	if got := k3Work(t, fam, "exp(2*x)"); got != "exp(x)^2" {
		t.Fatalf("exp(2x) = %q", got)
	}
	e := fhStep(t, rep, "tower.exp.t1")
	k3Equal(t, "Db", k3Work(t, e, "(9.9): Σ r_i·(those derivatives) = Db, with Db"), "1")
	if k3Work(t, e, "rational solutions") != "none" {
		t.Fatalf("exp(x) must be certified a monomial")
	}
}

// log(x^2) + log(x): the rewrite of log(x) through t1 = log(x^2) and its constant.
func TestStepsDependentLogFhiar(t *testing.T) {
	for _, tc := range []struct{ expr, solution, v string }{
		{"log(x^2)+log(x)", "r(t1) = 1/2", "t1/2"},
		{"log(x^3)+log(x)", "r(t1) = 1/3", "t1/3"},
	} {
		rep := fhTower(t, tc.expr)
		dep := fhStep(t, rep, "tower.log.dependent")
		if got := k3Work(t, dep, "rational solution"); got != tc.solution {
			t.Fatalf("%s: solution %q, want %q", tc.expr, got, tc.solution)
		}
		k3Equal(t, tc.expr+" v", k3Work(t, dep, "v = Σ r_i t_i + Σ r_i u_i"), tc.v)
		if !strings.Contains(k3Work(t, dep, "log(a) - v"), "clogd") {
			t.Fatalf("%s: constant %q", tc.expr, k3Work(t, dep, "log(a) - v"))
		}
	}
}

// A tangent monomial: (9.15) has no solution over Q(x).
func TestStepsTanTowerFhiar(t *testing.T) {
	rep := fhTower(t, "x*tan(x)")
	s := fhStep(t, rep, "tower.tan.u1")
	k3Equal(t, "Db", k3Work(t, s, "(9.15): Σ r_i·(those derivatives) = Db, with Db"), "1")
	if k3Work(t, s, "rational solutions") != "none" || s.Algorithm.Box != "Bronstein pp.290-291" {
		t.Fatalf("tan certificate %+v", s)
	}
}

// The full (9.9) check: exponentials dependent through several exponents with FRACTIONAL r_i.
// Before, ConstructElementaryExtension rejected the third exponential and the public API returned an
// error; now the exponents are rewritten over a Z-basis of their lattice.
func TestExpLatticeGeneratorsFhiar(t *testing.T) {
	for _, tc := range []struct {
		expr       string
		generators int
	}{
		{"exp(x)+exp(x^2)+exp((x+x^2)/2)", 2},
		{"exp(x)+exp(x^2)+exp((x+x^2)/3)+exp(x/2)", 2},
		{"exp(x)+exp(x^3)+exp(x^2)+exp((x+x^2+x^3)/2)", 3},
		{"exp(2*x)+exp(3*x^2)+exp(x+x^2)", 2},
	} {
		if _, err := IntegrateStringWithRenderMode(tc.expr, "x", AlgebraicLogDisplayExplicit, OutputSyntaxText); err != nil {
			t.Fatalf("%s: the public API failed: %v", tc.expr, err)
		}
		rep := fhTower(t, tc.expr)
		exps := 0
		for _, line := range rep.Tower {
			if line.Kind == "hyperexponential monomial" {
				exps++
			}
		}
		if exps != tc.generators {
			t.Fatalf("%s: %d exponential monomials %+v, want %d", tc.expr, exps, rep.Tower, tc.generators)
		}
		for _, line := range rep.Tower {
			if line.Kind == "hyperexponential monomial" {
				fhStep(t, rep, "tower.exp."+line.Var) // each generator carries its (9.9) certificate
			}
		}
	}
}

// An elementary integrand whose tower needs the lattice is now integrated and verified:
// ∫ exp(x) + 2x exp(x^2) + (1 + 2x) exp((x + x^2)/2) = exp(x) + exp(x^2) + 2 exp((x + x^2)/2).
func TestExpLatticeElementaryIntegralFhiar(t *testing.T) {
	for _, expr := range []string{
		"exp(x)+2*x*exp(x^2)+(1+2*x)*exp((x+x^2)/2)",
		"exp(x)+2*x*exp(x^2)+(1+2*x)*exp((x+x^2)/3)",
	} {
		out, err := integrateStringOutcome(expr, "x", nil, AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", expr, err)
		}
		if out.Status != IntegrationStatusSuccess || out.Certificate == nil || !out.Certificate.Verified {
			t.Fatalf("%s: outcome %+v %q", expr, out.Status, out.Formatted)
		}
	}
}

// Dependencies the builder already writes with INTEGER r_i keep their presentation: the lattice
// pass leaves them alone.
func TestExpLatticeLeavesIntegerDependenciesFhiar(t *testing.T) {
	rep := fhTower(t, "exp(x)+exp(x^2)+exp(x+x^2)")
	var gens []string
	for _, line := range rep.Tower {
		if line.Kind == "hyperexponential monomial" {
			gens = append(gens, line.Expression)
		}
	}
	if len(gens) != 2 || gens[0] != "exp(x)" || gens[1] != "exp(x^2)" {
		t.Fatalf("generators %v, want exp(x), exp(x^2)", gens)
	}
}

func fhRats(vals ...[2]int64) []*big.Rat {
	out := make([]*big.Rat, len(vals))
	for i, v := range vals {
		out[i] = big.NewRat(v[0], v[1])
	}
	return out
}

// The lattice of (1, 0), (0, 1), (1/2, 1/2) has determinant 1/2; every vector has integer
// coordinates in the computed basis.
func TestRationalLatticeBasisFhiar(t *testing.T) {
	vecs := [][]*big.Rat{fhRats([2]int64{1, 1}, [2]int64{0, 1}), fhRats([2]int64{0, 1}, [2]int64{1, 1}), fhRats([2]int64{1, 2}, [2]int64{1, 2})}
	basis, ok := rationalLatticeBasis(vecs, 2)
	if !ok {
		t.Fatal("no basis")
	}
	if d := new(big.Rat).Abs(ratDeterminant(basis)); d.Cmp(big.NewRat(1, 2)) != 0 {
		t.Fatalf("determinant %s, want 1/2", d)
	}
	for _, v := range vecs {
		n, ok := ratCoordinates(basis, v)
		if !ok {
			t.Fatalf("%v not in the span", v)
		}
		for _, c := range n {
			if !c.IsInt() {
				t.Fatalf("coordinates %v of %v are not integers", n, v)
			}
		}
	}
	// Integer dependencies in build order need no lattice; a fractional one does.
	members := []expLatticeMember{
		{m: &expGeneratorMember{order: 0}, vec: fhRats([2]int64{1, 1}, [2]int64{0, 1})},
		{m: &expGeneratorMember{order: 1}, vec: fhRats([2]int64{0, 1}, [2]int64{1, 1})},
		{m: &expGeneratorMember{order: 2}, vec: fhRats([2]int64{1, 1}, [2]int64{1, 1})},
	}
	if expComponentNeedsLattice(members) {
		t.Fatalf("(1,1) is an integer combination of (1,0) and (0,1)")
	}
	members[2].vec = fhRats([2]int64{1, 2}, [2]int64{1, 2})
	if !expComponentNeedsLattice(members) {
		t.Fatalf("(1/2,1/2) needs the lattice")
	}
}
