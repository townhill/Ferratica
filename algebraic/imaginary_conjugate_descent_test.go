package algebraic

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/polynomial"
)

// Ferratica-sat8k: Galois descent over the imaginary unit at the core entry
// (imaginary_conjugate_descent.go).

func satI(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

func satPowMV(p *polynomial.PolyMV, n int) *polynomial.PolyMV {
	out := satI(1)
	for k := 0; k < n; k++ {
		out = out.Mul(p)
	}
	return out
}

func satImaginaryField(t *testing.T) *polynomial.DifferentialField {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	i := polynomial.NewPolyVar("i")
	if err := field.AddAlgebraicConstant(i.Mul(i).Add(satI(1)), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	return field
}

// satModel returns y^2 - (1 - x^4) (or y^2 - radicand when given) as a PolyOverField.
func satModel(radicand *polynomial.PolyMV) *polynomial.PolyOverField {
	return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 2).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(radicand, satI(1))))
}

func satTarget() (num, den *polynomial.PolyOverField) {
	x, i := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("i")
	n := satI(2).Mul(satPowMV(x.Add(i), 2))
	d := satPowMV(x.Sub(i), 6)
	return polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(n, satI(1)), 1),
		polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(d, satI(1)))
}

func satQuartic() *polynomial.PolyMV {
	return satI(1).Sub(satPowMV(polynomial.NewPolyVar("x"), 4))
}

// The core input of the RUBI sec^(7/2) row must return promptly (1010 s before the descent) and
// decisively.
func TestImaginaryConjugateDescentTargetCore(t *testing.T) {
	field := satImaginaryField(t)
	num, den := satTarget()
	type out struct {
		res *polynomial.IntegrationResult
		err error
	}
	done := make(chan out, 1)
	start := time.Now()
	go func() {
		res, err := integrateFromPolynomial(num, den, satModel(satQuartic()), "x", "y", field.DerivOp, field, polynomial.NoOpTracer{})
		done <- out{res, err}
	}()
	select {
	case o := <-done:
		t.Logf("returned in %v", time.Since(start).Round(time.Millisecond))
		if o.err != nil || o.res == nil {
			t.Fatalf("err=%v res=%v", o.err, o.res)
		}
		// Not elementary: the real part has the second-kind remainder -(2/15)*x^2/y, whose integral
		// is not elementary by Chebyshev's theorem (HANG_INVESTIGATION_Tuesday.md section 5.5). The
		// verdict must be a PROOF carried through the descent.
		if o.res.IsElementary || !strings.Contains(o.res.NonElementaryReason, "Trager App. A.1") {
			t.Fatalf("want a proved non-elementary verdict through the descent, got elementary=%v reason=%q",
				o.res.IsElementary, o.res.NonElementaryReason)
		}
		t.Logf("reason=%.200q", o.res.NonElementaryReason)
	case <-time.After(loadbudget.Scale(60 * time.Second)):
		t.Fatal("integration did not finish within the load-scaled 60 s bound")
	}
}

// The descent applies exactly under its hypotheses; every refusal is (nil, false).
func TestImaginaryConjugateDescentScope(t *testing.T) {
	field := satImaginaryField(t)
	num, den := satTarget()
	x, i := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("i")
	call := func(model *polynomial.PolyOverField, f *polynomial.DifferentialField) bool {
		_, ok := integrateByImaginaryConjugateDescent(num, den, model, "x", "y", f.DerivOp, f, polynomial.NoOpTracer{})
		return ok
	}
	if !call(satModel(satQuartic()), field) {
		t.Error("the target model must be handled")
	}
	cases := []struct {
		name  string
		model *polynomial.PolyOverField
		field *polynomial.DifferentialField
	}{
		{"radicand mentions i", satModel(satI(1).Sub(i.Mul(satPowMV(x, 3)))), field},
		{"radicand is a square (odd kernel of degree 0)", satModel(satPowMV(x.Add(satI(1)), 2)), field},
		{"no imaginary unit in the field", satModel(satQuartic()), polynomial.NewDifferentialField("x")},
		{"cubic model", polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 3).
			Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(satQuartic(), satI(1)))), field},
	}
	for _, tc := range cases {
		if call(tc.model, tc.field) {
			t.Errorf("%s: must decline", tc.name)
		}
	}
}

// The descent's F = k(x, y): a coefficient carrying a non-constant tower symbol, or a D(x) that is
// not in k(x), is outside the theorem and must decline (Ferratica-hdo74 trace: baseVar = y1,
// a radical over u, with D(y1) = -u/y1 and u in the coefficients).
func TestImaginaryConjugateDescentDeclinesOutsideKxy(t *testing.T) {
	x, i, u := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("i"), polynomial.NewPolyVar("u")
	model := satModel(satQuartic())

	// u is a tower generator: D(u) = 1.
	towerField := satImaginaryField(t)
	towerField.DerivOp.VarDeriv["u"] = polynomial.NewRationalOne()
	n := satI(2).Mul(satPowMV(x.Add(i), 2)).Mul(u)
	d := satPowMV(x.Sub(i), 6)
	num := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalFunc(n, satI(1)), 1)
	den := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(d, satI(1)))
	if _, ok := integrateByImaginaryConjugateDescent(num, den, model, "x", "y", towerField.DerivOp, towerField, polynomial.NoOpTracer{}); ok {
		t.Error("a coefficient with the tower generator u must decline")
	}

	// D(x) = u with u non-constant: x is not a monomial over the constants.
	derivField := satImaginaryField(t)
	derivField.DerivOp.VarDeriv["u"] = polynomial.NewRationalOne()
	derivField.DerivOp.VarDeriv["x"] = polynomial.NewRationalFunc(u, satI(1))
	tnum, tden := satTarget()
	if _, ok := integrateByImaginaryConjugateDescent(tnum, tden, model, "x", "y", derivField.DerivOp, derivField, polynomial.NoOpTracer{}); ok {
		t.Error("D(x) outside k(x) must decline")
	}

	// Control: u as a declared parameter (D(u) = 0) is a constant, so the descent applies.
	paramField := satImaginaryField(t)
	paramField.DerivOp.VarDeriv["u"] = polynomial.NewRationalZero()
	if _, ok := integrateByImaginaryConjugateDescent(num, den, model, "x", "y", paramField.DerivOp, paramField, polynomial.NoOpTracer{}); !ok {
		t.Error("a parameter u (D(u) = 0) must not block the descent")
	}
}
