package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-jxnaf: the Risch structure theorem (Bronstein Thm 9.3.1, p.283) refutes
// alpha = sum m_i*eta_i + Dz/z in a tower of logarithms and exponentials when alpha and the eta_i
// are derivatives of elements of the tower and alpha is outside the Q-span of the eta_i and of the
// Dt_i (logarithms), Dt_i/t_i (exponentials). The RUBI 3.5 row
// log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^p/x left two such questions undecided, and the
// undecided Chapter 6 driver fell through to the historic search (83-95 s in SPDE).

// jxnafTower builds C(x)(t1 = log x)(t2 = x^n)(t4 = log L)(t5 = L^q) with L = clogd + n*t1 and
// C = Q(a,b,m,n,p,q,clogd), then the exponential t6 = x^m on top, and returns the coefficient
// field of t6.
func jxnafTower(t *testing.T, extra func(field *DifferentialField)) (*rdeCoeffField, *DifferentialField) {
	t.Helper()
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	field := NewDifferentialField("x")
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	for _, name := range []string{"a", "b", "m", "n", "p", "q", "clogd"} {
		field.DerivOp.ConstantVars[name] = true
	}
	// The declared free parameters; clogd = log(c) is a constant the builder named.
	field.FreeParameters = NewParameterRegistry("a", "b", "m", "n", "p", "q")
	if extra != nil {
		extra(field)
	}
	steps := []struct {
		log     bool
		operand *RationalFunc
		name    string
	}{
		{true, rf("x"), "t1"},
		{false, rf("n").Mul(rf("t1")), "t2"},
		{true, rf("clogd").Add(rf("n").Mul(rf("t1"))), "t4"},
		{false, rf("q").Mul(rf("t4")), "t5"},
		{false, rf("m").Mul(rf("t1")), "t6"},
	}
	for _, s := range steps {
		var err error
		if s.log {
			err = field.AddLogExtension(s.operand, s.name)
		} else {
			err = field.AddExpExtension(s.operand, s.name)
		}
		if err != nil {
			t.Fatalf("adjoining %s: %v", s.name, err)
		}
	}
	k, _, err := newRDECoeffField(field.DerivOp, field, "t6", 0)
	if err != nil {
		t.Fatalf("newRDECoeffField: %v", err)
	}
	if k.top != "t5" {
		t.Fatalf("expected the coefficient field with top t5, got %q", k.top)
	}
	return k, field
}

func TestRDEStructureTheoremRefutesParametricLogDerivatives(t *testing.T) {
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	rat := func(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }
	x, t1, t2, t5 := rf("x"), rf("t1"), rf("t2"), rf("t5")
	m, n, p, q, clogd := rf("m"), rf("n"), rf("p"), rf("q"), rf("clogd")
	L := clogd.Add(n.Mul(t1))
	xL := x.Mul(L)
	eta := m.Div(x) // D(x^m)/x^m

	k, _ := jxnafTower(t, nil)

	refuted := []struct {
		name  string
		alpha *RationalFunc
	}{
		// RdeSpecialDenomExp of the row: the 1/(x*L) component needs -p*q in Q + Q*q.
		{"-q*p*n/(x*L)", q.Neg().Mul(p).Mul(n).Div(xL)},
		// RdeBoundDegreeExp of the row: the 1/x component needs -(p+j)*m in Q + Q*n.
		{"-p*m/x", p.Neg().Mul(m).Div(x)},
		// The two shifted questions of the run over t7 = log w.
		{"(clogd+(-q*p+t1+1)*n)/(x*L)", clogd.Add(q.Neg().Mul(p).Add(t1).Add(rat(1, 1)).Mul(n)).Div(xL)},
		{"((1-p*m)*clogd-t1*p*n*m+(t1+1)*n)/(x*L)", rat(1, 1).Sub(p.Mul(m)).Mul(clogd).Sub(t1.Mul(p).Mul(n).Mul(m)).Add(t1.Add(rat(1, 1)).Mul(n)).Div(xL)},
		// Variation: a free parameter over x.
		{"a/x", rf("a").Div(x)},
	}
	for _, tc := range refuted {
		t.Run("refuted "+tc.name, func(t *testing.T) {
			if !k.structureRefutesLogDerivative(tc.alpha, eta) {
				t.Fatalf("%s = j*(m/x) + Dz/z must be refuted by the structure theorem", tc.name)
			}
			if _, _, d := k.parametricLogDerivativeWitness(tc.alpha, eta); d != rdeDecidedNoSolution {
				t.Fatalf("parametricLogDerivativeWitness(%s, m/x) = %v, want decided no solution", tc.name, d)
			}
			if !k.refuteParametricLogDerivative(tc.alpha, []*RationalFunc{eta}) {
				t.Fatalf("refuteParametricLogDerivative(%s, m/x) must refute", tc.name)
			}
		})
	}

	solvable := []struct {
		name  string
		alpha *RationalFunc
		eta   *RationalFunc
		z     *RationalFunc // alpha = j*eta + Dz/z holds with this z and the integer j
		j     int64
	}{
		{"2*n/x over n/x, j = 2", rat(2, 1).Mul(n).Div(x), n.Div(x), rat(1, 1), 2},
		{"3/x + q*n/(x*L), z = x^3*t5", rat(3, 1).Div(x).Add(q.Mul(n).Div(xL)), eta, x.Mul(x).Mul(x).Mul(t5), 0},
		{"-2*m/x, j = -2", rat(-2, 1).Mul(m).Div(x), eta, rat(1, 1), -2},
		{"n/(x*L), z = L", n.Div(xL), eta, L, 0},
		// p replaced by the integer 2 in the first question: z = t5^(-2).
		{"-2*q*n/(x*L), z = t5^(-2)", rat(-2, 1).Mul(q).Mul(n).Div(xL), eta, rat(1, 1).Div(t5.Mul(t5)), 0},
	}
	for _, tc := range solvable {
		t.Run("not refuted "+tc.name, func(t *testing.T) {
			// The fixture really is a solution.
			lhs := k.D.DerivRationalFunc(tc.z).Div(tc.z).Add(rat(tc.j, 1).Mul(tc.eta))
			if !lhs.Sub(tc.alpha).Simplify().IsZero() {
				t.Fatalf("fixture error: j*eta + Dz/z = %v, alpha = %v", lhs.Simplify(), tc.alpha)
			}
			if k.structureRefutesLogDerivative(tc.alpha, tc.eta) {
				t.Fatalf("%s has a solution and was refuted", tc.name)
			}
			if _, _, d := k.parametricLogDerivativeWitness(tc.alpha, tc.eta); d == rdeDecidedNoSolution {
				t.Fatalf("%s has a solution and parametricLogDerivativeWitness refuted it", tc.name)
			}
			if k.refuteParametricLogDerivative(tc.alpha, []*RationalFunc{tc.eta}) {
				t.Fatalf("%s has a solution and refuteParametricLogDerivative refuted it", tc.name)
			}
		})
	}

	t.Run("rational multiple is not decided", func(t *testing.T) {
		// -(1/2)*m/x = -(1/2)*eta lies in the Q-span although no INTEGER j exists: the theorem
		// gives rational r_i, so this test says nothing.
		if k.structureRefutesLogDerivative(rat(-1, 2).Mul(eta), eta) {
			t.Fatal("alpha in the Q-span of eta must not be refuted by the structure test")
		}
	})

	t.Run("alpha that is not a derivative in the tower is not decided", func(t *testing.T) {
		// 1/(x+1) = D log(x+1), and log(x+1) is not in the tower: Thm 9.3.1 needs v in K.
		if k.structureRefutesLogDerivative(rat(1, 1).Div(x.Add(rat(1, 1))), eta) {
			t.Fatal("1/(x+1) is not a derivative of an element of the tower: must decline")
		}
		// p/(x+1) likewise, although its residue is a free parameter.
		if k.structureRefutesLogDerivative(p.Div(x.Add(rat(1, 1))), eta) {
			t.Fatal("p/(x+1) is not a derivative of an element of the tower: must decline")
		}
	})

	t.Run("eta that is not a derivative in the tower is not decided", func(t *testing.T) {
		if k.structureRefutesLogDerivative(p.Neg().Mul(m).Div(x), rat(1, 1).Div(x.Add(rat(1, 1)))) {
			t.Fatal("eta = 1/(x+1) is not a derivative of an element of the tower: must decline")
		}
	})

	t.Run("logarithmic derivative without eta", func(t *testing.T) {
		// p/x = Dz/z: z = x^p is not in the tower (p and n are independent).
		if !k.structureRefutesLogDerivative(p.Div(x)) {
			t.Fatal("p/x = Dz/z must be refuted")
		}
		if _, d := k.logDerivative(p.Div(x)); d != rdeDecidedNoSolution {
			t.Fatalf("logDerivative(p/x) = %v, want decided no solution", d)
		}
		// 2*n/x = D(t2^2)/t2^2 with t2 = x^n in the tower.
		two := rat(2, 1).Mul(n).Div(x)
		z := t2.Mul(t2)
		if !k.D.DerivRationalFunc(z).Div(z).Sub(two).Simplify().IsZero() {
			t.Fatal("fixture error: D(t2^2)/t2^2 != 2*n/x")
		}
		if k.structureRefutesLogDerivative(two) {
			t.Fatal("2*n/x = D(t2^2)/t2^2 must not be refuted")
		}
		if _, d := k.logDerivative(two); d == rdeDecidedNoSolution {
			t.Fatal("logDerivative(2*n/x) was wrongly refuted")
		}
	})
}

func TestRDEStructureTheoremRefuterDeclinesOutsideItsHypotheses(t *testing.T) {
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	x, m, p := rf("x"), rf("m"), rf("p")
	alpha := p.Neg().Mul(m).Div(x)
	eta := m.Div(x)

	t.Run("algebraic constant in the problem", func(t *testing.T) {
		k, _ := jxnafTower(t, func(field *DifferentialField) {
			iPoly := NewPolyVar("i")
			if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(NewPolyConst(big.NewRat(1, 1))), "i", 0); err != nil {
				t.Fatalf("AddAlgebraicConstant: %v", err)
			}
		})
		if k.structureRefutesLogDerivative(alpha, eta) {
			t.Fatal("with an algebraic constant the Q-span test over free symbols is not a proof: must decline")
		}
	})

	t.Run("tangent generator in the tower", func(t *testing.T) {
		field := NewDifferentialField("x")
		field.DerivOp.ConstantVars = map[string]bool{"m": true, "p": true}
		if err := field.AddLogExtension(x, "t1"); err != nil {
			t.Fatalf("AddLogExtension: %v", err)
		}
		if _, name, err := field.AddTanExtension(x, "t2"); err != nil || name == "" {
			t.Fatalf("AddTanExtension: name %q, err %v", name, err)
		}
		if err := field.AddExpExtension(m.Mul(rf("t1")), "t3"); err != nil {
			t.Fatalf("AddExpExtension: %v", err)
		}
		k, _, err := newRDECoeffField(field.DerivOp, field, "t3", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if k.structureRefutesLogDerivative(alpha, eta) {
			t.Fatal("a tangent generator is outside the log/exp tower handled here: must decline")
		}
	})

	t.Run("no tower record", func(t *testing.T) {
		D := &DiffOperator{VarDeriv: map[string]*RationalFunc{
			"x":  rationalOne,
			"t1": rationalOne.Div(x),
			"t3": m.Div(x).Mul(rf("t3")),
		}, ConstantVars: map[string]bool{"m": true, "p": true}}
		k, _, err := newRDECoeffField(D, nil, "t3", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if k.structureRefutesLogDerivative(alpha, eta) {
			t.Fatal("without the tower's extension records the generators are not certified: must decline")
		}
	})
}

// The builder names numbers (log 2, log 3, log 6, log c, pi, ...) with constant symbols that sit
// next to the declared parameters in ConstantVars but are NOT independent: log 6 = log 2 + log 3.
// Over C(x)(6^x) the question log 3 = j*log 2 + Dz/z has the solution j = 1, z = 6^x/2^x in the
// full problem, so a refuter that read the three symbols as independent would be wrong
// (6^x/(2^x*3^x) and x^log(6)*exp(x)/(x^log(2)*x^log(3)) reach it). Only declared parameters may
// be read as independent, and only equations free of the other constants may refute.
func TestRDEStructureTheoremRefuterTrustsOnlyDeclaredParameters(t *testing.T) {
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	x, k2, k3, k6, p := rf("x"), rf("k2"), rf("k3"), rf("k6"), rf("p")
	build := func(t *testing.T, declared *ParameterRegistry) *rdeCoeffField {
		t.Helper()
		field := NewDifferentialField("x")
		field.DerivOp.ConstantVars = map[string]bool{"k2": true, "k3": true, "k6": true, "p": true}
		field.FreeParameters = declared
		if err := field.AddExpExtension(k6.Mul(x), "t1"); err != nil { // 6^x
			t.Fatalf("AddExpExtension(k6*x): %v", err)
		}
		if err := field.AddExpExtension(x, "t2"); err != nil {
			t.Fatalf("AddExpExtension(x): %v", err)
		}
		k, _, err := newRDECoeffField(field.DerivOp, field, "t2", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if k.top != "t1" {
			t.Fatalf("expected the coefficient field C(x)(6^x) with top t1, got %q", k.top)
		}
		return k
	}

	t.Run("builder constants are never independent", func(t *testing.T) {
		for name, declared := range map[string]*ParameterRegistry{
			"no registry":     nil,
			"only p declared": NewParameterRegistry("p"),
		} {
			k := build(t, declared)
			if k.structureRefutesLogDerivative(k3, k2) {
				t.Fatalf("%s: log 3 = j*log 2 + Dz/z must not be refuted (log 6 = log 2 + log 3)", name)
			}
			if _, _, d := k.parametricLogDerivativeWitness(k3, k2); d == rdeDecidedNoSolution {
				t.Fatalf("%s: parametricLogDerivativeWitness refuted log 3 = j*log 2 + Dz/z", name)
			}
			if k.refuteParametricLogDerivative(k3, []*RationalFunc{k2}) {
				t.Fatalf("%s: refuteParametricLogDerivative refuted log 3 = j*log 2 + Dz/z", name)
			}
			if k.structureRefutesLogDerivative(k3) {
				t.Fatalf("%s: log 3 = Dz/z must not be refuted from undeclared constants", name)
			}
		}
	})

	t.Run("the same shape over declared parameters is refuted", func(t *testing.T) {
		// Control: with k2, k3, k6 genuinely free the Q-span test applies, so the cases above
		// decline because of the registry and not for some other reason.
		k := build(t, NewParameterRegistry("k2", "k3", "k6", "p"))
		if !k.structureRefutesLogDerivative(k3, k2) {
			t.Fatal("k3 = j*k2 + Dz/z with free parameters k2, k3, k6 must be refuted")
		}
	})

	t.Run("a denominator that may be zero declines", func(t *testing.T) {
		// k2+k3-k6 is 0 for the numbers the symbols stand for: nothing may be concluded from an
		// element written over it.
		k := build(t, NewParameterRegistry("p"))
		if k.structureRefutesLogDerivative(p.Div(k2.Add(k3).Sub(k6)), rationalOne) {
			t.Fatal("an element over the denominator k2+k3-k6 must leave the question undecided")
		}
	})

	t.Run("a builder constant may be an algebraic function of a parameter", func(t *testing.T) {
		// PR #404 review: with k6 = exp(log p + log 2) = 2*p the generator t1 = exp(k6*x) has
		// Dt1/t1 = k6 = 2*p, so 2*p = Dz/z IS solvable (z = t1) although p and k6 look unrelated.
		// Every equation here contains k6, so nothing may be concluded.
		two := NewRationalConst(big.NewRat(2, 1))
		k := build(t, NewParameterRegistry("p"))
		if k.structureRefutesLogDerivative(two.Mul(p)) {
			t.Fatal("2*p = Dz/z has the solution z = exp(k6*x) when k6 = 2*p: must not be refuted")
		}
		if k.structureRefutesLogDerivative(p, rationalOne) {
			t.Fatal("p = j*1 + Dz/z: the only equation contains k6 (p = j + r*k6): must not be refuted")
		}
	})

	t.Run("an equation free of builder constants still refutes", func(t *testing.T) {
		// Over C(x)(log x)(top) with no builder constant in the basis: p/x = j*(1/x) + Dz/z needs
		// p in Q + Q, whatever k6 is elsewhere in the problem.
		field := NewDifferentialField("x")
		field.DerivOp.ConstantVars = map[string]bool{"k6": true, "p": true}
		field.FreeParameters = NewParameterRegistry("p")
		if err := field.AddLogExtension(x, "t1"); err != nil {
			t.Fatalf("AddLogExtension: %v", err)
		}
		if err := field.AddExpExtension(k6.Mul(x), "t2"); err != nil {
			t.Fatalf("AddExpExtension: %v", err)
		}
		k, _, err := newRDECoeffField(field.DerivOp, field, "t2", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if !k.structureRefutesLogDerivative(p.Div(x), rationalOne.Div(x)) {
			t.Fatal("p/x = j/x + Dz/z over C(x)(log x) must be refuted: p is a declared parameter")
		}
		if k.structureRefutesLogDerivative(k6.Div(x), rationalOne.Div(x)) {
			t.Fatal("k6/x = j/x + Dz/z: k6 is a builder constant and may be rational: must decline")
		}
	})

	t.Run("a declared name the builder reused is not a parameter", func(t *testing.T) {
		fb := NewFieldBuilderWithParams("x", []string{"a", "clog1"})
		name := fb.ensureLogOfConstantElement(NewRationalConst(big.NewRat(2, 1)))
		reg := fb.Field.FreeParameters
		if !reg.IsDeclared("a") || reg.IsDeclared(name) {
			t.Fatalf("builder constant %q: IsDeclared(a) = %v, IsDeclared(%s) = %v", name, reg.IsDeclared("a"), name, reg.IsDeclared(name))
		}
		if cloneDifferentialField(fb.Field).FreeParameters != reg || fb.Field.GetSubField() != nil && fb.Field.GetSubField().FreeParameters != reg {
			t.Fatal("derived fields must share the registry")
		}
	})

	t.Run("the jxnaf alphas need the registry", func(t *testing.T) {
		k, _ := jxnafTower(t, func(field *DifferentialField) { field.FreeParameters = nil })
		m, pp := rf("m"), rf("p")
		if k.structureRefutesLogDerivative(pp.Neg().Mul(m).Div(x), m.Div(x)) {
			t.Fatal("without declared parameters every constant is a builder constant: must decline")
		}
	})
}

// End to end: the row and its family. Before the structure-theorem refutation the target row took
// 83-95 s solo (28 s before q041h) in the historic search, and V2 (numeric m) ran past 60 s; the
// elementary loci must keep their answers.
func init() {
	BLRegisterSubprocCase("jxnaf-log-power-family", checkJxnafLogPowerFamily)
}

func TestJxnafLogPowerFamilyDecidesWithoutHistoricSearch(t *testing.T) {
	// A hang bound, not a performance assertion: about 15 s solo for the whole family.
	BLRunBounded(t, "jxnaf-log-power-family", loadbudget.Scale(180*time.Second))
}

func checkJxnafLogPowerFamily(t *testing.T) {
	for _, tc := range []struct {
		name       string
		input      string
		params     []string
		elementary bool
	}{
		{"target row", "log(c*x^n)^(-1+q)*(a*x^m+b*log(c*x^n)^q)^p/x", []string{"a", "b", "c", "m", "n", "p", "q"}, false},
		{"c = 1, n = 1", "log(x)^(-1+q)*(a*x^m+b*log(x)^q)^p/x", []string{"a", "b", "m", "p", "q"}, false},
		{"numeric m = 2", "log(c*x^n)^(-1+q)*(a*x^2+b*log(c*x^n)^q)^p/x", []string{"a", "b", "c", "n", "p", "q"}, false},
		{"m = 0 is an exact derivative", "log(c*x^n)^(-1+q)*(a+b*log(c*x^n)^q)^p/x", []string{"a", "b", "c", "n", "p", "q"}, true},
	} {
		start := time.Now()
		answer, err := IntegrateStringWithParams(tc.input, "x", tc.params, NoOpTracer{})
		t.Logf("%s: %s (%v, err %v)", tc.name, answer, time.Since(start), err)
		if err != nil {
			t.Fatalf("%s: %v", tc.name, err)
		}
		if got := !IsNoElementaryAnswerOutput(answer) && answer != ""; got != tc.elementary {
			t.Fatalf("%s: elementary answer = %v, want %v (%s)", tc.name, got, tc.elementary, answer)
		}
	}
}
