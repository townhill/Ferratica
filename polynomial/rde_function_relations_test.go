package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// Regression tests for Ferratica-cwp38: a Risch differential equation over k(t) whose
// coefficient field k holds an algebraic FUNCTION generator s. The driver read s as a free symbol,
// so an equation whose data had been reduced modulo the relation of s lost its solution and
// "no solution" was reported with a certificate.

type functionRelationTower struct {
	name     string
	degree   int    // s^degree = radicand
	radicand string // in x
	kind     string // "log": t = log(arg), "exp": t = exp(arg)
	arg      string // in x and s
}

func functionRelationField(t *testing.T, tower functionRelationTower) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	minPoly := NewPolyOverFieldMonomial("s", rationalOne, tower.degree).
		Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, tower.radicand)))
	if err := fb.Field.AddAlgebraicExtension(minPoly, "s"); err != nil {
		t.Fatalf("%s: adjoining s: %v", tower.name, err)
	}
	arg := rjcsr3RF(t, fb, tower.arg)
	var err error
	if tower.kind == "exp" {
		err = fb.Field.AddExpExtension(arg, "t")
	} else {
		err = fb.Field.AddLogExtension(arg, "t")
	}
	if err != nil {
		t.Fatalf("%s: adjoining t: %v", tower.name, err)
	}
	return fb
}

func functionRelationReduce(t *testing.T, field *DifferentialField, r *RationalFunc) *RationalFunc {
	t.Helper()
	reduced, err := ReduceRationalFuncModuloField(r, field)
	if err != nil {
		t.Fatalf("reducing %v: %v", r, err)
	}
	return reduced.Simplify()
}

var functionRelationTowers = []functionRelationTower{
	{"sqrt/log", 2, "x^2+1", "log", "x"},
	{"sqrt/exp", 2, "x^2+1", "exp", "x"},
	{"cbrt/log", 3, "x^2+1", "log", "x"},
	{"cbrt/exp", 3, "x+1", "exp", "x"},
	{"sqrt/log over s", 2, "x^2+1", "log", "x+s"},
	{"sqrt/exp over s", 2, "x^2+1", "exp", "s"},
}

type functionRelationEquation struct {
	f, w   string // f = "D:u" stands for Du, "L2:u" for 2*Du/u
	solved bool   // the driver must find the solution; otherwise it may leave the equation undecided
}

// functionRelationData builds f and g = Dw + f*w, reduced modulo the relation of s on request.
func functionRelationData(t *testing.T, fb *FieldBuilder, eq functionRelationEquation, reduce bool) (f, g, w *RationalFunc) {
	t.Helper()
	field := fb.Field
	if src, ok := strings.CutPrefix(eq.f, "D:"); ok {
		f = field.DerivOp.DerivRationalFunc(rjcsr3RF(t, fb, src))
	} else if n, src, ok := strings.Cut(eq.f, ":"); ok { // "L2:u" is 2*Du/u
		u := rjcsr3RF(t, fb, src)
		f = rjcsr3RF(t, fb, n[1:]).Mul(field.DerivOp.DerivRationalFunc(u)).Div(u).Simplify()
	} else {
		f = rjcsr3RF(t, fb, eq.f)
	}
	w = rjcsr3RF(t, fb, eq.w)
	g = field.DerivOp.DerivRationalFunc(w).Add(f.Mul(w)).Simplify()
	if reduce {
		f, g = functionRelationReduce(t, field, f), functionRelationReduce(t, field, g)
	}
	if !IsZeroInField(rjcsr3Residual(field, f, g, w), field) {
		t.Fatalf("bad test data: %v does not solve Dy + (%v)y = %v", w, f, g)
	}
	return f, g, w
}

// Dy + f*y = Dw + f*w has the solution w, whatever spelling f and g are given in. Before the fix 18
// of the reduced equations came back as a certified "no solution". The Chapter 6 driver is called
// directly: RischDEGeneral's historic search, which runs after "undecided", never proves a negative
// and takes many seconds on the equations with poles.
func TestRdeFunctionRelationKeepsConstructedSolutions(t *testing.T) {
	for _, tower := range functionRelationTowers {
		for _, eq := range []functionRelationEquation{
			{"D:(s+t^2)/2", "s", tower.kind == "log"}, // the equation of the bead
			{"D:(s+t^2)/2", "s*t+x", tower.kind == "log"},
			{"s*t+x", "s", true},
			{"s*t^2+1", "s*t+s^2/x", true},
			{"s", "s*t", false},
			{"1/s", "t", false},
			{"s*t", "s/(t-x)", true},
			{"s*t", "1/(t-s)", true},
			{"1/(t-s)", "s*t", tower.kind == "log"},
			{"s/(t^2+x)", "1/(t-s)", tower.kind == "log"},
			// Positive integer residues at t = s: the weak normalizer needs the root n = 1, 2 of
			// resultant(d1, a - z*Dd1), whose coefficients mention s.
			// Most then ask a question in Q(x)(s), which only the algebraic package's solver decides:
			// algebraic/coefficient_family_test.go requires those solutions.
			{"L1:t-s", "x/(t-s)", tower.name == "sqrt/exp"},
			{"L2:t-s", "(t+x)/(t-s)^2", tower.name == "sqrt/exp"},
			{"L2:t^2-s", "t/(t^2-s)", tower.name == "sqrt/exp"},
		} {
			for _, reduce := range []bool{false, true} {
				t.Run(fmt.Sprintf("%s f=%s w=%s reduced=%t", tower.name, eq.f, eq.w, reduce), func(t *testing.T) {
					t.Parallel()
					fb := functionRelationField(t, tower)
					f, g, w := functionRelationData(t, fb, eq, reduce)
					y, dec, reason, cert, err := rischDEChapter6(f, g, fb.Field.DerivOp, fb.Field, "t", 0)
					switch {
					case dec == rdeDecidedNoSolution:
						t.Fatalf("Dy + (%v)y = %v reported no solution (%v); %v is one", f, g, cert, w)
					case dec == rdeSolved:
						if !IsZeroInField(rjcsr3Residual(fb.Field, f, g, y), fb.Field) {
							t.Fatalf("y = %v does not solve Dy + (%v)y = %v", y, f, g)
						}
					case eq.solved:
						t.Fatalf("Dy + (%v)y = %v is undecided (%s, %v); %v is a solution", f, g, reason, err, w)
					}
				})
			}
		}
	}
}

// The public entry point on the equation of the bead.
func TestRdeFunctionRelationBeadEquation(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	f, g, _ := functionRelationData(t, fb, functionRelationEquation{f: "D:(s+t^2)/2", w: "s"}, true)
	res, err := RischDEGeneral(f, g, fb.Field.DerivOp, fb.Field, "t")
	if err != nil || !res.HasSolution {
		t.Fatalf("Dy + (%v)y = %v: %+v, %v", f, g, res, err)
	}
	if !IsZeroInField(rjcsr3Residual(fb.Field, f, g, res.Y), fb.Field) {
		t.Fatalf("y = %v is not a solution", res.Y)
	}
}

// g = D(1/(t-s)) written with a denominator free of s: (t+s)^2 cancels only modulo s^2 = x^2+1, so
// the denominator t^2-x^2-1 squared is not the true one, and a normal-denominator test that trusts it
// proves nothing.
func TestRdeFunctionRelationHiddenCommonFactor(t *testing.T) {
	for _, tower := range functionRelationTowers {
		if tower.degree != 2 {
			continue
		}
		t.Run(tower.name, func(t *testing.T) {
			fb := functionRelationField(t, tower)
			field := fb.Field
			w := rjcsr3RF(t, fb, "1/(t-s)")
			conj := rjcsr3RF(t, fb, "t+s")
			den := rjcsr3RF(t, fb, "t^2-x^2-1")
			num := field.DerivOp.DerivRationalFunc(w).Mul(rjcsr3RF(t, fb, "(t-s)^2")).Mul(conj).Mul(conj)
			g := functionRelationReduce(t, field, num).Div(den.Mul(den)).Simplify()
			if !IsZeroInField(rjcsr3Residual(field, rationalZero, g, w), field) {
				t.Fatalf("bad test data")
			}
			if y, dec, reason, _, err := rischDEChapter6(rationalZero, g, field.DerivOp, field, "t", 0); dec != rdeSolved ||
				!IsZeroInField(rjcsr3Residual(field, rationalZero, g, y), field) {
				t.Fatalf("Dy = %v: decision %v, y = %v (%s, %v); %v is a solution", g, dec, y, reason, err, w)
			}
		})
	}
}

// Equations over the same towers that really have no solution stay PROVED: the steps they need are
// exact after reduction. Dy + s*t*y = 1: deg(y)+1 = deg(1) = 0 is impossible for a primitive t, and
// for t = exp(x) y is a polynomial in 1/t and t whose top term cannot cancel. A simple pole of g that
// f does not have is never a pole of Dy + f*y (Corollary 6.1.1(ii), p.185).
func TestRdeFunctionRelationKeepsProvedNegatives(t *testing.T) {
	for _, c := range []struct {
		tower int
		f, g  string
	}{
		{0, "s*t", "1"}, {2, "s*t", "1"}, {4, "s*t+x", "s"},
		{0, "s*t", "s*t^3+1"},
		{0, "s*t", "s/(t-s)"}, {1, "s*t", "1/(t-s)"}, {2, "s*t", "x/(t-s)"}, {0, "0", "1/(t-s)"},
		{0, "s*t", "s/(t-x)"}, {1, "s*t", "s/(t-x)"}, {3, "s*t", "(s+t)/(t^2-x)"},
	} {
		tower := functionRelationTowers[c.tower]
		t.Run(tower.name+" f="+c.f+" g="+c.g, func(t *testing.T) {
			fb := functionRelationField(t, tower)
			f, g := rjcsr3RF(t, fb, c.f), rjcsr3RF(t, fb, c.g)
			y, dec, reason, cert, err := rischDEChapter6(f, g, fb.Field.DerivOp, fb.Field, "t", 0)
			if dec != rdeDecidedNoSolution || cert == nil {
				t.Fatalf("Dy + (%v)y = %v: decision %v, y = %v, reason %q, err %v; want a proof", f, g, dec, y, reason, err)
			}
		})
	}
}

// Without the field the relation of s is unknown: the single-step entry points must not prove a
// negative, and with the field they must respect the relation.
func TestRdeFunctionRelationSingleSteps(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	D := fb.Field.DerivOp
	f, g, w := functionRelationData(t, fb, functionRelationEquation{f: "s*t+x", w: "s"}, true)
	b, c := normalizePolyOverFieldInput(RationalFuncToPolyOverField(f, "t")), normalizePolyOverFieldInput(RationalFuncToPolyOverField(g, "t"))
	for _, field := range []*DifferentialField{nil, fb.Field} {
		if res, err := PolyRischDENoCancelWithField(b, c, D, "t", 3, field); err == nil && !res.HasSolution {
			t.Errorf("PolyRischDENoCancel (field known: %t) reported no solution; %v is one", field != nil, w)
		} else if field != nil && err != nil {
			t.Errorf("PolyRischDENoCancel with the field: %v", err)
		}
		if res, err := RischDEPolyWithField(b, c, D, "t", field); err == nil && !res.HasSolution {
			t.Errorf("RischDEPoly (field known: %t) reported no solution; %v is one", field != nil, w)
		} else if field != nil && err != nil {
			t.Errorf("RischDEPoly with the field: %v", err)
		}
	}

	// SPDE: a = t^2-x^2-1 and b = (t-s)*t share the factor t-s, which only a gcd over k sees.
	a := normalizePolyOverFieldInput(RationalFuncToPolyOverField(rjcsr3RF(t, fb, "t^2-x^2-1"), "t"))
	sb := normalizePolyOverFieldInput(RationalFuncToPolyOverField(rjcsr3RF(t, fb, "(t-s)*t"), "t"))
	aRF, _ := polyOverFieldToRF(a)
	bRF, _ := polyOverFieldToRF(sb)
	q := rjcsr3RF(t, fb, "s*t+1")
	rhs := functionRelationReduce(t, fb.Field, aRF.Mul(D.DerivRationalFunc(q)).Add(bRF.Mul(q)))
	sc := normalizePolyOverFieldInput(RationalFuncToPolyOverField(rhs, "t"))
	for _, field := range []*DifferentialField{nil, fb.Field} {
		if res, err := SPDEWithField(a, sb, sc, D, "t", 1, field); err == nil && !res.HasSolution {
			t.Errorf("SPDE (field known: %t) reported no solution; %v is one", field != nil, q)
		} else if field != nil && err != nil {
			t.Errorf("SPDE with the field: %v", err)
		}
	}
}

// Chapter 7: the span is complete only when the arithmetic was exact.
func TestRdeFunctionRelationParametric(t *testing.T) {
	for _, tower := range functionRelationTowers {
		fb := functionRelationField(t, tower)
		f, g, w := functionRelationData(t, fb, functionRelationEquation{f: "s*t+x", w: "s"}, true)
		sols, complete, _ := ParametricRischDEBasis(f, []*RationalFunc{g}, fb.Field.DerivOp, fb.Field, "t")
		found := false
		for _, s := range sols {
			found = found || (s.C[0] != nil && !IsZeroInField(s.C[0], fb.Field))
		}
		if complete && !found {
			t.Errorf("%s: a complete span without the solution (1, %v)", tower.name, w)
		}
	}
}

// Towers with more than one relation: two radicals, a radical over a radical, and an algebraic
// constant beside a radical function.
func TestRdeFunctionRelationSeveralRelations(t *testing.T) {
	for _, tc := range []struct {
		name string
		rels [][2]string // generator, monic relation without its leading square: v^2 = radicand
	}{
		{"sqrt(x), sqrt(x+1)", [][2]string{{"r", "x"}, {"s", "x+1"}}},
		{"nested", [][2]string{{"r", "x"}, {"s", "r+1"}}},
		{"sqrt(2), sqrt(x^2+1)", [][2]string{{"r", "2"}, {"s", "x^2+1"}}},
	} {
		for _, eq := range []functionRelationEquation{
			{"s*t+r", "r*s", true},
			{"r*s*t", "1/(t-r*s)", true},
			{"L2:t-r-s", "x/(t-r-s)", false},
		} {
			t.Run(tc.name+" f="+eq.f+" w="+eq.w, func(t *testing.T) {
				t.Parallel()
				fb := NewFieldBuilder("x")
				for _, rel := range tc.rels {
					m := NewPolyOverFieldMonomial(rel[0], rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, rel[1])))
					if err := fb.Field.AddAlgebraicExtension(m, rel[0]); err != nil {
						t.Fatal(err)
					}
				}
				if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
					t.Fatal(err)
				}
				f, g, w := functionRelationData(t, fb, eq, true)
				y, dec, reason, cert, err := rischDEChapter6(f, g, fb.Field.DerivOp, fb.Field, "t", 0)
				if dec == rdeUndecided && !eq.solved {
					return // needs the algebraic package, see above
				}
				if dec != rdeSolved || !IsZeroInField(rjcsr3Residual(fb.Field, f, g, y), fb.Field) {
					t.Fatalf("Dy + (%v)y = %v: decision %v (%s, %v, %v); %v is a solution", f, g, dec, reason, cert, err, w)
				}
			})
		}
	}
}

// PolyRischDENoCancel3 over t = tan(s): -lc(b)/lambda and m*lambda + lc(b) with lambda = Ds are
// integers or zero only modulo s^2 = x^2+1. q = t^2 solves Dq + bq = c at the resonant degree 2.
func TestRdeFunctionRelationNoCancel3(t *testing.T) {
	fb := functionRelationTanField(t)
	D, field := fb.Field.DerivOp, fb.Field
	poly := func(r *RationalFunc) *PolyOverField {
		return normalizePolyOverFieldInput(RationalFuncToPolyOverField(functionRelationReduce(t, field, r), "t"))
	}
	ds := D.VarDeriv["s"]
	for m := 1; m <= 3; m++ {
		bRF := ds.Mul(rjcsr3RF(t, fb, fmt.Sprintf("-%d*t", m))).Add(rationalOne)
		q := rjcsr3RF(t, fb, fmt.Sprintf("t^%d", m))
		c := poly(D.DerivRationalFunc(q).Add(bRF.Mul(q)))
		res, err := PolyRischDENoCancelWithField(poly(bRF), c, D, "t", m+2, field)
		if err == nil && !res.HasSolution {
			t.Errorf("m = %d: reported no solution; t^%d is one", m, m)
		}
	}
}

func functionRelationTanField(t *testing.T) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	m := NewPolyOverFieldMonomial("s", rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, "x^2+1")))
	if err := fb.Field.AddAlgebraicExtension(m, "s"); err != nil {
		t.Fatal(err)
	}
	if _, _, err := fb.Field.AddTanExtension(rjcsr3RF(t, fb, "s"), "t"); err != nil {
		t.Fatal(err)
	}
	return fb
}

// A coefficient that mentions a generator above t is not in k(t): the single-step entry points must
// refuse it. t = log(x), then s^2 = x^2+1; (x+s)*t solves Dq - q/s = (x+s)/x because
// 1/s = D(x+s)/(x+s).
func TestRdeFunctionRelationGeneratorAboveT(t *testing.T) {
	fb := NewFieldBuilder("x")
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
		t.Fatal(err)
	}
	m := NewPolyOverFieldMonomial("s", rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, "x^2+1")))
	if err := fb.Field.AddAlgebraicExtension(m, "s"); err != nil {
		t.Fatal(err)
	}
	b := NewPolyOverFieldConst(rjcsr3RF(t, fb, "-s/(x^2+1)"))
	c := NewPolyOverFieldConst(rjcsr3RF(t, fb, "(x+s)/x"))
	if res, err := RischDEPolyWithField(b, c, fb.Field.DerivOp, "t", fb.Field); err == nil && !res.HasSolution {
		t.Error("RischDEPoly reported no solution; (x+s)*t is one")
	}
	a := normalizePolyOverFieldInput(NewPolyOverFieldMonomial("t", rationalOne, 1))
	b1 := NewPolyOverFieldMonomial("t", rjcsr3RF(t, fb, "-s/(x^2+1)"), 1).Add(NewPolyOverFieldConst(rjcsr3RF(t, fb, "-5/x-1")))
	q := rjcsr3RF(t, fb, "(x+s)*t^5+(x+s)*x*t^4")
	aRF, _ := polyOverFieldToRF(a)
	bRF, _ := polyOverFieldToRF(b1)
	rhs := functionRelationReduce(t, fb.Field, aRF.Mul(fb.Field.DerivOp.DerivRationalFunc(q)).Add(bRF.Mul(q)))
	c1 := normalizePolyOverFieldInput(RationalFuncToPolyOverField(rhs, "t"))
	if res, err := rdeBoundDegreePrimWithField(a, b1, c1, fb.Field.DerivOp, "t", fb.Field); err == nil && (res.NoSolution || res.Bound < 5) {
		t.Errorf("degree bound %+v excludes the solution %v", res, q)
	}
}

// A result from k can mention a generator that f, g and Dt do not reach. Its relation must be applied too,
// or a zero coefficient keeps the degree up and a cancellation loop reports a false "no solution".
func TestRdeDriverReduceCoversLaterGenerators(t *testing.T) {
	fb := NewFieldBuilder("x")
	for _, g := range []struct{ v, radicand string }{{"s", "x^2+1"}, {"r", "x+1"}, {"q", "r+x"}} {
		minPoly := NewPolyOverFieldMonomial(g.v, rationalOne, 2).Sub(NewPolyOverFieldConst(rjcsr3RF(t, fb, g.radicand)))
		if err := fb.Field.AddAlgebraicExtension(minPoly, g.v); err != nil {
			t.Fatal(err)
		}
	}
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
		t.Fatal(err)
	}
	D, field := fb.Field.DerivOp, fb.Field
	for _, tc := range []struct{ lead string }{
		{"r^2-x-1"},               // one later generator
		{"s*(r^2-x-1)"},           // beside the known one
		{"q^2-r-x"},               // a nested later generator
		{"(r*s)^2-(x+1)*(x^2+1)"}, // both relations at once
		{"1/(r+1)-(r-1)/x"},       // in a denominator
	} {
		functions, err := functionFieldArith(D, field, "t", rjcsr3RF(t, fb, "s"))
		if err != nil || functions == nil {
			t.Fatalf("arithmetic over s: %v, %v", functions, err)
		}
		d := &rdeDriver{D: D, field: field, t: "t", functions: functions}
		p := NewPolyOverFieldMonomial("t", rjcsr3RF(t, fb, tc.lead), 2).Add(NewPolyOverFieldMonomial("t", rjcsr3RF(t, fb, "r"), 1))
		if got := d.reduce(p); !d.decided() || got.Degree() != 1 {
			t.Errorf("(%s)*t^2 + r*t reduces to %v (decided %v), want degree 1", tc.lead, got, d.decided())
		}
	}
}

// The Chapter 7 step below a primitive reads the generators of k as free symbols: Db + c*Dt = a is solvable
// for each a here, and "no solution" must not be reported as decided.
func TestPrimitiveLimitedIntegrationNeverDeniesOverGenerator(t *testing.T) {
	fb := functionRelationField(t, functionRelationTowers[0])
	D, field := fb.Field.DerivOp, fb.Field
	for _, b := range []string{"s", "x*s", "1/s", "s/(x+1)", "s^3+x"} {
		a := functionRelationReduce(t, field, D.DerivRationalFunc(rjcsr3RF(t, fb, b)).Add(rjcsr3RF(t, fb, "2/x")))
		_, _, solved, err := solveLimitedIntegratePrimitiveByParametricRDE(a, rjcsr3RF(t, fb, "1/x"), D, field, "x")
		if !solved && err == nil {
			t.Errorf("b = %s, c = 2: decided unsolvable", b)
		}
	}
}
