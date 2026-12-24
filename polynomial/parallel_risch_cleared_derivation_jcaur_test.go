package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-jcaur: the phase-4 extactic Darboux search (degreeTwoExtacticDarbouxSpecialsMV)
// built its matrix of iterated cleared derivatives through derivClearedPolyMV, one multivariate
// gcd per term, and expanded the 6x6 determinant by the plain Laplace recursion. On the towers
// the exponent-lattice pass (q041h) newly builds -- x, x^n and one or two radicals over
// Q(a,b,c,d,n) -- that cost 11-30 s per integral for a search that returned nothing. The fix
// changes no mathematics: the same derivation evaluated on the generator images, and the same
// determinant with each minor computed once. These tests pin both equalities and the time.

func jcaurRat(n, d int64) *PolyMV { return NewPolyConst(big.NewRat(n, d)) }

type jcaurField struct {
	name     string
	field    *DifferentialField
	clearDen *PolyMV
}

// jcaurFields returns differential fields with their cleared denominators, covering polynomial,
// rational and algebraic generator derivatives, a parameter, and a clearDen that fails to clear.
func jcaurFields() []jcaurField {
	x := NewPolyVar("x")
	n := NewPolyVar("n")

	// D t = t^2 (nonlinear polynomial derivative).
	nonlinear := NewDifferentialField("x")
	tv := NewPolyVar("t")
	nonlinear.DerivOp.VarDeriv["t"] = NewRationalFunc(tv.Mul(tv), polyOne)
	nonlinear.Extensions = append(nonlinear.Extensions, &Extension{Var: "t", Type: ExtensionPrimitive, Deriv: nonlinear.DerivOp.VarDeriv["t"]})

	// D u = (1+u^2)/2 with clearDen 2.
	tangent := NewDifferentialField("x")
	u := NewPolyVar("u")
	tangent.DerivOp.VarDeriv["u"] = NewRationalFunc(polyMVPow(u, 2).Add(polyOne), jcaurRat(2, 1))
	tangent.Extensions = append(tangent.Extensions, &Extension{Var: "u", Type: ExtensionTan, Deriv: tangent.DerivOp.VarDeriv["u"]})

	// The shape of the bead's rows: t = x^n with D t = n*t/x, y^2 = a + b*t with
	// D y = b*n*t/(2*x*y), over the parameters a, b, n. clearDen = 2*x*y.
	power := func() *DifferentialField {
		f := NewDifferentialField("x")
		f.DerivOp.ConstantVars = map[string]bool{"a": true, "b": true, "n": true}
		t := NewPolyVar("t")
		y := NewPolyVar("y")
		b := NewPolyVar("b")
		f.DerivOp.VarDeriv["t"] = NewRationalFunc(n.Mul(t), x)
		f.DerivOp.VarDeriv["y"] = NewRationalFunc(b.Mul(n).Mul(t), jcaurRat(2, 1).Mul(x).Mul(y))
		f.Extensions = append(f.Extensions,
			&Extension{Var: "t", Type: ExtensionExp, Deriv: f.DerivOp.VarDeriv["t"]},
			&Extension{Var: "y", Type: ExtensionAlgebraic, Deriv: f.DerivOp.VarDeriv["y"]},
		)
		return f
	}
	powerDen := jcaurRat(2, 1).Mul(x).Mul(NewPolyVar("y"))

	return []jcaurField{
		{"nonlinear", nonlinear, polyOne},
		{"tangent", tangent, jcaurRat(2, 1)},
		{"power-radical", power(), powerDen},
		// clearDen = x clears D t but not D y: polynomials in y must take the fallback.
		{"power-radical-uncleared", power(), x},
		// clearDen = 1 clears neither.
		{"power-radical-no-clearing", power(), polyOne},
	}
}

func jcaurPolynomials() []*PolyMV {
	x := NewPolyVar("x")
	tv := NewPolyVar("t")
	u := NewPolyVar("u")
	y := NewPolyVar("y")
	a := NewPolyVar("a")
	n := NewPolyVar("n")
	return []*PolyMV{
		polyZero,
		polyOne,
		jcaurRat(-7, 3),
		a,
		n.Mul(a).Add(polyOne),
		x,
		tv,
		u,
		y,
		polyMVPow(x, 3).Sub(x.Mul(jcaurRat(5, 2))),
		tv.Mul(x).Add(a),
		polyMVPow(tv, 2).Mul(n).Add(x.Mul(tv)).Sub(a),
		polyMVPow(u, 3).Add(u.Mul(x)).Add(polyOne),
		y.Mul(tv).Add(polyMVPow(x, 2)),
		polyMVPow(y, 2).Mul(x).Sub(tv.Mul(a)).Add(n),
		polyMVPow(y, 3).Mul(polyMVPow(tv, 2)).Mul(polyMVPow(x, 2)).Add(y.Mul(a)).Sub(jcaurRat(1, 4)),
		// y^2 - a - b*t: D of the defining relation, zero only modulo the relation.
		polyMVPow(y, 2).Sub(a).Sub(NewPolyVar("b").Mul(tv)),
	}
}

func TestClearedDerivationMatchesDerivClearedPolyMVJcaur(t *testing.T) {
	for _, tc := range jcaurFields() {
		t.Run(tc.name, func(t *testing.T) {
			derivation := newClearedDerivation(tc.field, tc.clearDen, nil)
			declined, compared := 0, 0
			for _, p := range jcaurPolynomials() {
				want, wantOK := derivClearedPolyMV(tc.field, tc.clearDen, p)
				got, gotOK := derivation.apply(p)
				if gotOK != wantOK {
					t.Fatalf("p = %s: ok = %v, derivClearedPolyMV ok = %v", p, gotOK, wantOK)
				}
				if !wantOK {
					declined++
					continue
				}
				compared++
				if !got.Sub(want).IsZero() {
					t.Fatalf("p = %s: got %s, want %s", p, got, want)
				}
				// Iterate once more: the extactic rows are repeated applications.
				want2, want2OK := derivClearedPolyMV(tc.field, tc.clearDen, want)
				got2, got2OK := derivation.apply(got)
				if got2OK != want2OK || (want2OK && !got2.Sub(want2).IsZero()) {
					t.Fatalf("p = %s: second derivative got %v (%v), want %v (%v)", p, got2, got2OK, want2, want2OK)
				}
			}
			t.Logf("%d polynomials compared, %d declined by both", compared, declined)
			if compared < 6 {
				t.Fatalf("only %d polynomials compared", compared)
			}
		})
	}
}

// TestClearedDerivationIsNotVacuousJcaur: a derivation that differs must be told apart, so the
// equality above is a real check. Doubling clearDen doubles every nonzero image.
func TestClearedDerivationIsNotVacuousJcaur(t *testing.T) {
	tc := jcaurFields()[2]
	tampered := newClearedDerivation(tc.field, tc.clearDen.Mul(jcaurRat(2, 1)), nil)
	p := polyMVPow(NewPolyVar("y"), 3).Mul(NewPolyVar("t")).Add(NewPolyVar("x"))
	want, ok := derivClearedPolyMV(tc.field, tc.clearDen, p)
	got, gotOK := tampered.apply(p)
	if !ok || !gotOK || want.IsZero() {
		t.Fatalf("setup: ok=%v gotOK=%v want=%v", ok, gotOK, want)
	}
	if got.Sub(want).IsZero() {
		t.Fatalf("a doubled clearDen produced the same image %s", got)
	}
	if !got.Sub(want.Mul(jcaurRat(2, 1))).IsZero() {
		t.Fatalf("doubled clearDen: got %s, want 2*(%s)", got, want)
	}
}

// jcaurPermutationDeterminant is the Leibniz sum, an independent reference.
func jcaurPermutationDeterminant(matrix [][]*PolyMV) *PolyMV {
	n := len(matrix)
	perm := make([]int, n)
	used := make([]bool, n)
	out := polyZero
	var rec func(row int, negative bool, product *PolyMV)
	rec = func(row int, negative bool, product *PolyMV) {
		if row == n {
			if negative {
				product = product.Neg()
			}
			out = out.Add(product)
			return
		}
		for c := 0; c < n; c++ {
			if used[c] {
				continue
			}
			inversions := 0
			for r := 0; r < row; r++ {
				if perm[r] > c {
					inversions++
				}
			}
			entry := matrix[row][c]
			if entry == nil {
				entry = polyZero
			}
			used[c] = true
			perm[row] = c
			rec(row+1, negative != (inversions%2 == 1), product.Mul(entry))
			used[c] = false
		}
	}
	rec(0, false, polyOne)
	return out
}

func TestPolyMVMatrixDeterminantMemoizedMatchesLeibnizJcaur(t *testing.T) {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	a := NewPolyVar("a")
	// A deterministic family of entries, with zeros and nils mixed in.
	entry := func(r, c, salt int) *PolyMV {
		switch (3*r + 5*c + salt) % 7 {
		case 0:
			return polyZero
		case 1:
			return nil
		case 2:
			return polyMVPow(x, r+1).Add(jcaurRat(int64(c+1), 1))
		case 3:
			return y.Mul(jcaurRat(int64(r-c), int64(salt+2))).Add(a)
		case 4:
			return x.Mul(y).Sub(a.Mul(jcaurRat(int64(salt+1), 3)))
		case 5:
			return jcaurRat(int64(2*r-c+salt), 1)
		default:
			return polyMVPow(y, c%3).Mul(a).Add(x)
		}
	}
	nonzero := 0
	for n := 2; n <= 6; n++ {
		for salt := 0; salt < 4; salt++ {
			matrix := make([][]*PolyMV, n)
			for r := range matrix {
				matrix[r] = make([]*PolyMV, n)
				for c := range matrix[r] {
					matrix[r][c] = entry(r, c, salt)
				}
			}
			want := jcaurPermutationDeterminant(matrix)
			got := polyMVMatrixDeterminant(matrix, nil)
			if got == nil || !got.Sub(want).IsZero() {
				t.Fatalf("n=%d salt=%d: got %v, want %v", n, salt, got, want)
			}
			if !want.IsZero() {
				nonzero++
			}
		}
	}
	if nonzero < 8 {
		t.Fatalf("only %d nonzero determinants: the family does not exercise the expansion", nonzero)
	}

	// The sign convention on its own: swapping two rows negates.
	m := [][]*PolyMV{{x, polyOne, y}, {a, x, polyOne}, {y, a, x.Add(y)}}
	swapped := [][]*PolyMV{m[1], m[0], m[2]}
	d, ds := polyMVMatrixDeterminant(m, nil), polyMVMatrixDeterminant(swapped, nil)
	if d.IsZero() || !d.Add(ds).IsZero() {
		t.Fatalf("row swap: det %s, swapped %s", d, ds)
	}
}

// jcaurRowBudget bounds one of the bead's rows. The two rows below took 26 s and 30 s at a load
// average of 23 before the fix, 25 s and 29 s of it in the extactic search; with the fix 2.8 s
// and 3.0 s at the same load, and 4.1 s and 5.6 s at a load average of 48. Scaled for shard load.
const jcaurRowBudget = 12 * time.Second

func TestExtacticSearchRowsFinishJcaur(t *testing.T) {
	if testing.Short() {
		t.Skip("integrates two parametric rows end to end")
	}
	rows := []struct {
		expr   string
		params []string
	}{
		{"(x^(4*(-1+n))*(a+b*x^n))^(1/4)", []string{"a", "b", "n"}},
		{"(x^(3*(-1+n))*(a+b*x^n))^(1/3)", []string{"a", "b", "n"}},
	}
	for _, row := range rows {
		t.Run(row.expr, func(t *testing.T) {
			type result struct {
				outcome *IntegrationOutcome
				err     error
			}
			done := make(chan result, 1)
			start := time.Now()
			go func() {
				o, err := integrateStringOutcome(row.expr, "x", row.params, AlgebraicLogDisplayExplicit)
				done <- result{o, err}
			}()
			budget := loadbudget.Scale(jcaurRowBudget)
			select {
			case r := <-done:
				if r.err != nil {
					t.Fatalf("integrate: %v", r.err)
				}
				t.Logf("status %s in %v", r.outcome.Status, time.Since(start).Round(time.Millisecond))
				if r.outcome.Status != IntegrationStatusSuccess {
					t.Fatalf("status %s, want an answer (%q)", r.outcome.Status, r.outcome.Formatted)
				}
			case <-time.After(budget):
				t.Fatalf("did not finish in %v: the phase-4 extactic search is slow again", budget)
			}
		})
	}
}
