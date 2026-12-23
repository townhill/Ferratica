package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the global approach to (E₃) in the logarithmic case (mixed_global_algebraic_part.go;
// Bronstein, "Integration of elementary functions", JSC 9 (1990), Prop 2.15 and (S_log2), p.146,
// worked example pp.147-148). The towers are k = Q(x), θ = t1 = log(x) (Dt1 = 1/x), y^n = a ∈ k[t1].
// sfVar and sfConst come from split_fibre_log_part_test.go.

// ggpLogField is Q(x)(t1), t1 = log(x), as the field builder writes it.
func ggpLogField(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	if err := field.AddLogExtension(sfVar("x"), "t1"); err != nil {
		t.Fatalf("AddLogExtension: %v", err)
	}
	return field
}

// ggpRadical returns y^n − a over the base variable t1.
func ggpRadical(a *polynomial.RationalFunc, n int) *AlgebraicExtension {
	F := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), n).
		Sub(polynomial.NewPolyOverFieldConst(a))
	return NewAlgebraicExtension(F, "t1", "y")
}

// ggpElem returns Σ c_j y^j in ext.
func ggpElem(ext *AlgebraicExtension, cs ...*polynomial.RationalFunc) *AlgebraicFunction {
	rep := polynomial.NewPolyOverFieldZero()
	for j, c := range cs {
		if c == nil || c.IsZero() {
			continue
		}
		if j == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(c))
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, j))
	}
	return NewAlgebraicFunction(rep, ext)
}

func ggpDeriv(t *testing.T, v *AlgebraicFunction, D *polynomial.DiffOperator) *AlgebraicFunction {
	t.Helper()
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("D(v): %v", err)
	}
	return dv
}

func ggpEqual(a, b *polynomial.RationalFunc) bool {
	if a == nil {
		a = polynomial.NewRationalZero()
	}
	if b == nil {
		b = polynomial.NewRationalZero()
	}
	return a.Sub(b).Simplify().IsZero()
}

// ggpCheckSolved asserts a solved, exactly verified outcome and re-runs the exact check itself.
func ggpCheckSolved(t *testing.T, f *AlgebraicFunction, D *polynomial.DiffOperator, field *polynomial.DifferentialField, got *GlobalAlgebraicPartResult) {
	t.Helper()
	if got.Status != GlobalAlgebraicPartSolved {
		t.Fatalf("status %s, want solved (reason %q)", got.Status, got.Reason)
	}
	if got.Result == nil || !got.Result.VerifiedExactly || got.V == nil {
		t.Fatalf("solved without a verified result")
	}
	if !verifyIntegrationResultExactly(f, got.Result, got.Basis, D, field) {
		t.Fatalf("independent re-check: f − v' − Σ d_j v_j'/v_j ≠ 0")
	}
	// v = Σ B_i w_i, recomputed from the reported B_i.
	sum := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	for i, b := range got.B {
		sum = sum.Add(got.Basis.Elements[i].Scale(b))
	}
	if !algebraicFunctionIsZero(sum.Add(got.V.Scale(sfConst(-1, 1)))) {
		t.Fatalf("V is not Σ B_i w_i")
	}
}

// ggpCheckB1UpToConstant: the first equation fixes B_1 only up to an additive constant.
func ggpCheckB1UpToConstant(t *testing.T, D *polynomial.DiffOperator, got, want *polynomial.RationalFunc) {
	t.Helper()
	if d := D.DerivRationalFunc(got.Sub(want)); d != nil && !d.Simplify().IsZero() {
		t.Fatalf("B_1 = %v, want %v + a constant", got, want)
	}
}

// TestGlobalAlgebraicPartPaperExample is the oracle of p.147-148. The integrand
//
//	f = (((3x+1)θ − x³ + x²)y − (2x² − x − 1)θ − 2x³ + x² + x) / (xθ² − (x³ − 2x²)θ − x⁴ + x³)
//
// on y² = θ + x has the log part 2·log(x + y) (p.147); the remaining integrand is
// g = (x+1)y/(xθ + x²), with w_2'/w_2 = (x+1)/(2xθ + 2x²) (M_22 = x+1, E = 2xθ + 2x²), and (S_log2)
// has the solution (B_1, B_2, t) = (0, 2, 0) (p.148): v = 2y, no lower logarithm.
func TestGlobalAlgebraicPartPaperExample(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one, two := sfConst(1, 1), sfConst(2, 1)
	ext := ggpRadical(th.Add(x), 2)
	field := ggpLogField(t)
	D := field.DerivOp

	x2, x3, x4 := x.Mul(x), x.Mul(x).Mul(x), x.Mul(x).Mul(x).Mul(x)
	den := x.Mul(th).Mul(th).Sub(x3.Sub(two.Mul(x2)).Mul(th)).Sub(x4).Add(x3)
	yNum := sfConst(3, 1).Mul(x).Add(one).Mul(th).Sub(x3).Add(x2)
	cNum := two.Mul(x2).Sub(x).Sub(one).Mul(th).Neg().Sub(two.Mul(x3)).Add(x2).Add(x)
	f := ggpElem(ext, cNum.Div(den), yNum.Div(den))

	// Transcription check: f − 2·D(x+y)/(x+y) = (x+1)y/(xθ + x²).
	u := ggpElem(ext, x, one)
	uInv, err := u.Inv()
	if err != nil {
		t.Fatal(err)
	}
	g := f.Add(ggpDeriv(t, u, D).Mul(uInv).Scale(sfConst(-2, 1)))
	wantG := ggpElem(ext, nil, x.Add(one).Div(x.Mul(th).Add(x2)))
	if !algebraicFunctionIsZero(g.Add(wantG.Scale(sfConst(-1, 1)))) {
		t.Fatalf("paper transcription: f − 2·dlog(x+y) = %v, want (x+1)y/(xθ+x²)", g)
	}

	// Both shapes of the field: k(θ) alone, and k(θ)(y) with y on top.
	withY := ggpLogField(t)
	if err := withY.AddAlgebraicExtension(ext.MinimalPoly, "y"); err != nil {
		t.Fatal(err)
	}
	for name, fld := range map[string]*polynomial.DifferentialField{"k(θ)": field, "k(θ)(y)": withY} {
		t.Run(name, func(t *testing.T) {
			got := SolveLogarithmicGlobalAlgebraicPart(g, fld.DerivOp, fld)
			ggpCheckSolved(t, g, fld.DerivOp, fld, got)
			if !ggpEqual(got.Coefficients[1], x.Add(one).Div(x.Mul(th).Add(x2))) {
				t.Fatalf("A_2/U = %v, want (x+1)/(xθ+x²)", got.Coefficients[1])
			}
			if !ggpEqual(got.LogDerivatives[1], x.Add(one).Div(two.Mul(x).Mul(th).Add(two.Mul(x2)))) {
				t.Fatalf("M_22/E = %v, want (x+1)/(2xθ+2x²)", got.LogDerivatives[1])
			}
			if !ggpEqual(got.B[0], nil) || !ggpEqual(got.B[1], two) {
				t.Fatalf("(B_1, B_2) = (%v, %v), want (0, 2)", got.B[0], got.B[1])
			}
			if len(got.LogTerms) != 0 || len(got.ArctanTerms) != 0 {
				t.Fatalf("t = %d lower logarithms, want 0", len(got.LogTerms)+len(got.ArctanTerms))
			}
			if !algebraicFunctionIsZero(got.V.Add(ggpElem(ext, nil, two).Scale(sfConst(-1, 1)))) {
				t.Fatalf("v = %v, want 2y", got.V)
			}
			t.Logf("p.148 oracle: B = %v, v = %v", got.B, got.V.Rep)
		})
	}
}

// TestGlobalAlgebraicPartHandBuilt integrates f = D(v) + (lower logarithms) for hand-picked
// v = B_1 + Σ B_i w_i, B_i ∈ Q(x)[θ], and checks that the unique B_i (i ≥ 2) come back exactly and
// B_1 up to a constant.
func TestGlobalAlgebraicPartHandBuilt(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	cases := []struct {
		name    string
		a       *polynomial.RationalFunc
		n       int
		B       []*polynomial.RationalFunc // in the integral basis
		lower   *polynomial.RationalFunc   // added to D(v); must integrate in k with logarithms only
		wantB1  *polynomial.RationalFunc   // B_1 up to a constant, when not B[0]
		wantLog bool                       // a lower logarithm (or arctangent) must come back
	}{
		{"y^2=θ+x^2, v=xθ+(θ+1/x)y, +2/(x+1)", th.Add(x.Mul(x)), 2,
			[]*polynomial.RationalFunc{x.Mul(th), th.Add(one.Div(x))}, sfConst(2, 1).Div(x.Add(one)), nil, true},
		{"y^2=θ+x, v=θ^2+xθy", th.Add(x), 2,
			[]*polynomial.RationalFunc{th.Mul(th), x.Mul(th)}, nil, nil, false},
		// (3/2)·log(x) = (3/2)·θ is a polynomial in θ: IntegratePrimitive returns it in B_1, a
		// solution of the same equation with no lower logarithm.
		{"y^2=θ+x, v=(x^2+θ)y, +(3/2)/x", th.Add(x), 2,
			[]*polynomial.RationalFunc{nil, x.Mul(x).Add(th)}, sfConst(3, 2).Div(x), sfConst(3, 2).Mul(th), false},
		// A non-squarefree radicand: w_2 = y/θ (d_2 = θ), so v = x·w_2 = x·y/θ.
		{"y^2=θ^2(θ+x), v=x·y/θ", th.Mul(th).Mul(th.Add(x)), 2,
			[]*polynomial.RationalFunc{nil, x}, nil, nil, false},
		{"y^2=θ+x^2, v=y/x, +1/(x^2+1)", th.Add(x.Mul(x)), 2,
			[]*polynomial.RationalFunc{nil, one.Div(x)}, one.Div(x.Mul(x).Add(one)), nil, true},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			field := ggpLogField(t)
			D := field.DerivOp
			ext := ggpRadical(c.a, c.n)
			got := ggpSolveBuilt(t, ext, D, field, c.B, c.lower)
			wantB1 := orZero(c.B[0])
			if c.wantB1 != nil {
				wantB1 = c.wantB1
			}
			ggpCheckB1UpToConstant(t, D, got.B[0], wantB1)
			for i := 1; i < len(c.B); i++ {
				if !ggpEqual(got.B[i], c.B[i]) {
					t.Fatalf("B_%d = %v, want %v", i+1, got.B[i], c.B[i])
				}
			}
			if c.wantLog && len(got.LogTerms)+len(got.ArctanTerms) == 0 {
				t.Fatalf("the lower logarithm is missing")
			}
			for _, lt := range got.LogTerms {
				t.Logf("lower log term: %s", lt.String())
			}
			for _, at := range got.ArctanTerms {
				t.Logf("lower arctan term: %v*arctan(%v)", at.Coeff, at.Arg)
			}
		})
	}
}

func orZero(r *polynomial.RationalFunc) *polynomial.RationalFunc {
	if r == nil {
		return polynomial.NewRationalZero()
	}
	return r
}

// ggpSolveBuilt forms v from the basis coordinates B, f = D(v) + lower, and solves (E₃) for f.
func ggpSolveBuilt(t *testing.T, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField,
	B []*polynomial.RationalFunc, lower *polynomial.RationalFunc) *GlobalAlgebraicPartResult {
	t.Helper()
	probe := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, sfConst(1, 1)), D, field)
	if probe.Basis == nil {
		t.Fatalf("setting declined: %s", probe.Reason)
	}
	v := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	for i, b := range B {
		if b != nil {
			v = v.Add(probe.Basis.Elements[i].Scale(b))
		}
	}
	f := ggpDeriv(t, v, D)
	if lower != nil {
		f = f.Add(ggpElem(ext, lower))
	}
	got := SolveLogarithmicGlobalAlgebraicPart(f, D, field)
	ggpCheckSolved(t, f, D, field, got)
	return got
}

// TestGlobalAlgebraicPartCubeRoot is the cube-root variation y³ = θ + x (basis 1, y, y²) and a
// non-squarefree cube y³ = θ²(θ + x) (basis 1, y, y²/θ).
func TestGlobalAlgebraicPartCubeRoot(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	cases := []struct {
		name string
		a    *polynomial.RationalFunc
		B    []*polynomial.RationalFunc
	}{
		{"y^3=θ+x, v=x^2θ+θy+xy^2", th.Add(x), []*polynomial.RationalFunc{x.Mul(x).Mul(th), th, x}},
		{"y^3=θ+x, v=(θ^2+1)y^2", th.Add(x), []*polynomial.RationalFunc{nil, nil, th.Mul(th).Add(sfConst(1, 1))}},
		{"y^3=θ^2(θ+x), v=θy+x·y^2/θ", th.Mul(th).Mul(th.Add(x)), []*polynomial.RationalFunc{nil, th, x}},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			field := ggpLogField(t)
			D := field.DerivOp
			ext := ggpRadical(c.a, 3)
			got := ggpSolveBuilt(t, ext, D, field, c.B, nil)
			ggpCheckB1UpToConstant(t, D, got.B[0], orZero(c.B[0]))
			for i := 1; i < 3; i++ {
				if !ggpEqual(got.B[i], c.B[i]) {
					t.Fatalf("B_%d = %v, want %v", i+1, got.B[i], c.B[i])
				}
			}
		})
	}
}

// TestGlobalAlgebraicPartProvedNoSolution: each negative must be the PROVED one, with its theorem.
func TestGlobalAlgebraicPartProvedNoSolution(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	cases := []struct {
		name     string
		a        *polynomial.RationalFunc
		f        []*polynomial.RationalFunc // coefficients of 1, y, ...
		equation int
		reason   string // substring of the reason
		theorem  string // substring of the theorem
	}{
		// A_1/U not in k[θ]: the first equation's right side is a polynomial in θ.
		{"A_1/U = 1/(θ+x)", th.Add(x), []*polynomial.RationalFunc{one.Div(th.Add(x))}, 1, "is not in k[t1]", "Lemma 1.2"},
		{"A_1/U = x/θ, with a solvable y-part", th.Add(x), []*polynomial.RationalFunc{x.Div(th), sfConst(1, 2).Div(x.Mul(th.Add(x)))}, 1, "is not in k[t1]", "Lemma 1.2"},
		// ∫log(x)/(x+1) is not elementary: the limited integration of the leading coefficient
		// 1/(x+1) w.r.t. Dθ = 1/x has no solution (Thm 5.8.1).
		{"∫θ/(x+1)", th.Add(x), []*polynomial.RationalFunc{th.Div(x.Add(one))}, 1, "not elementary", "Thm 5.8.1"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			field := ggpLogField(t)
			ext := ggpRadical(c.a, 2)
			got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, c.f...), field.DerivOp, field)
			if got.Status != GlobalAlgebraicPartNoSolution {
				t.Fatalf("status %s, want no solution (reason %q)", got.Status, got.Reason)
			}
			if got.Equation != c.equation || !strings.Contains(got.Reason, c.reason) || !strings.Contains(got.Theorem, c.theorem) {
				t.Fatalf("equation %d reason %q theorem %q; want equation %d, reason ~%q, theorem ~%q",
					got.Equation, got.Reason, got.Theorem, c.equation, c.reason, c.theorem)
			}
			if !strings.Contains(got.Theorem, "Prop 2.15") {
				t.Fatalf("the theorem does not cite Prop 2.15: %q", got.Theorem)
			}
			t.Logf("proved: equation %d: %s [%s]", got.Equation, got.Reason, got.Theorem)
		})
	}
}

// TestGlobalAlgebraicPartRadicalEquationNoSolution: ∫sqrt(x + log x) dx. The second equation
// B' + (x+1)/(2x(θ+x))·B = 1 has no solution in k(θ); RischDEGeneral must PROVE it (else the test
// fails, so a silent decline is visible). Variations scale the right-hand side.
func TestGlobalAlgebraicPartRadicalEquationNoSolution(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	for _, c := range []struct {
		name string
		rhs  *polynomial.RationalFunc
	}{
		{"y", sfConst(1, 1)},
		{"y/x", sfConst(1, 1).Div(x)},
		{"θ·y", th},
	} {
		t.Run(c.name, func(t *testing.T) {
			field := ggpLogField(t)
			ext := ggpRadical(th.Add(x), 2)
			got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, nil, c.rhs), field.DerivOp, field)
			if got.Status != GlobalAlgebraicPartNoSolution || got.Equation != 2 {
				t.Fatalf("status %s equation %d (reason %q), want a proved no solution of equation 2", got.Status, got.Equation, got.Reason)
			}
			if !strings.Contains(got.Theorem, "RischDE") {
				t.Fatalf("theorem %q does not name the RDE", got.Theorem)
			}
			t.Logf("proved: %s [%s]", got.Reason, got.Theorem)
		})
	}
}

// TestGlobalAlgebraicPartDeclines: preconditions that fail are declines, never verdicts.
func TestGlobalAlgebraicPartDeclines(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	t.Run("non-normal integrand", func(t *testing.T) {
		field := ggpLogField(t)
		ext := ggpRadical(th.Add(x), 2)
		f := ggpElem(ext, one.Div(th.Mul(th)))
		got := SolveLogarithmicGlobalAlgebraicPart(f, field.DerivOp, field)
		if got.Status != GlobalAlgebraicPartDeclined || !strings.Contains(got.Reason, "not normal") {
			t.Fatalf("status %s reason %q, want a decline for a non-normal integrand", got.Status, got.Reason)
		}
	})
	t.Run("no field", func(t *testing.T) {
		ext := ggpRadical(th.Add(x), 2)
		got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, one), logOverQx(), nil)
		if got.Status != GlobalAlgebraicPartDeclined {
			t.Fatalf("status %s, want declined", got.Status)
		}
	})
	t.Run("radicand without a layer prime to n", func(t *testing.T) {
		// y^4 = (θ+x)^2 is reducible (y^2 = ±(θ+x)): no certificate, so a decline.
		field := ggpLogField(t)
		ext := ggpRadical(th.Add(x).Mul(th.Add(x)), 4)
		got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, one.Div(th.Add(x))), field.DerivOp, field)
		if got.Status != GlobalAlgebraicPartDeclined || !strings.Contains(got.Reason, "prime to 4") {
			t.Fatalf("status %s reason %q, want the coprime-layer decline", got.Status, got.Reason)
		}
	})
	t.Run("radicand not integral over k[θ]", func(t *testing.T) {
		field := ggpLogField(t)
		ext := ggpRadical(one.Div(th).Add(x), 2)
		got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, one), field.DerivOp, field)
		if got.Status != GlobalAlgebraicPartDeclined || !strings.Contains(got.Reason, "not integral") {
			t.Fatalf("status %s reason %q, want the integrality decline", got.Status, got.Reason)
		}
	})
	t.Run("algebraic constants block a proof", func(t *testing.T) {
		field := ggpLogField(t)
		c2 := polynomial.NewPolyVar("c1").Mul(polynomial.NewPolyVar("c1")).Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
		if err := field.AddAlgebraicConstant(c2, "c1", 0); err != nil {
			t.Fatal(err)
		}
		ext := ggpRadical(th.Add(x), 2)
		got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, one.Div(th.Add(x))), field.DerivOp, field)
		if got.Status != GlobalAlgebraicPartDeclined || !strings.Contains(got.Reason, "algebraic constants") {
			t.Fatalf("status %s reason %q, want a decline (no proof over algebraic constants)", got.Status, got.Reason)
		}
	})
	t.Run("derivation disagrees with the field", func(t *testing.T) {
		field := ggpLogField(t)
		ext := ggpRadical(th.Add(x), 2)
		D := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{"x": one, "t1": one}}
		got := SolveLogarithmicGlobalAlgebraicPart(ggpElem(ext, one), D, field)
		if got.Status != GlobalAlgebraicPartDeclined || !strings.Contains(got.Reason, "differs") {
			t.Fatalf("status %s reason %q, want the derivation-mismatch decline", got.Status, got.Reason)
		}
	})
}

// TestGlobalAlgebraicPartTowerAndParameter: k itself a tower (θ = log(log x) over Q(x)(log x)),
// and a declared parameter in the radicand.
func TestGlobalAlgebraicPartTowerAndParameter(t *testing.T) {
	x, t1, t2, a := sfVar("x"), sfVar("t1"), sfVar("t2"), sfVar("a")
	one := sfConst(1, 1)
	t.Run("θ=log(log x), y^2=θ+x^2, v=x·t1+θy, +1/(x+1)", func(t *testing.T) {
		field := polynomial.NewDifferentialField("x")
		if err := field.AddLogExtension(x, "t1"); err != nil {
			t.Fatal(err)
		}
		if err := field.AddLogExtension(t1, "t2"); err != nil {
			t.Fatal(err)
		}
		F := polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(t2.Add(x.Mul(x))))
		ext := NewAlgebraicExtension(F, "t2", "y")
		got := ggpSolveBuilt(t, ext, field.DerivOp, field, []*polynomial.RationalFunc{x.Mul(t1), t2}, one.Div(x.Add(one)))
		ggpCheckB1UpToConstant(t, field.DerivOp, got.B[0], x.Mul(t1))
		if !ggpEqual(got.B[1], t2) {
			t.Fatalf("B_2 = %v, want t2", got.B[1])
		}
	})
	t.Run("parameter a: y^2=θ+a·x, v=(θ+a)y", func(t *testing.T) {
		field := ggpLogField(t)
		field.DerivOp.ConstantVars = map[string]bool{"a": true}
		ext := ggpRadical(sfVar("t1").Add(a.Mul(x)), 2)
		got := ggpSolveBuilt(t, ext, field.DerivOp, field, []*polynomial.RationalFunc{nil, sfVar("t1").Add(a)}, nil)
		if !ggpEqual(got.B[1], sfVar("t1").Add(a)) {
			t.Fatalf("B_2 = %v, want t1 + a", got.B[1])
		}
	})
}

func TestMixedGlobalJointRamification(t *testing.T) {
	s := newMRTestSetting(t, true, 6, func(x, th *polynomial.RationalFunc) *polynomial.RationalFunc {
		return powRationalFunc(th, 2).Mul(powRationalFunc(th.Add(x), 3))
	})
	got := SolveLogarithmicGlobalAlgebraicPart(s.deriv(s.y()), s.D, s.field)
	if got.Status != GlobalAlgebraicPartSolved || !got.Result.VerifiedExactly {
		t.Fatalf("joint orders 2 and 3: %+v", got)
	}
}
