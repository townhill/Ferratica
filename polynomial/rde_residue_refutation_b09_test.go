package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-razx0: a logarithmic derivative has integer residues, so a residue that is a
// free parameter (or any non-rational constant) refutes f = Dz/z and alpha = m*eta + Dz/z. The
// RUBI 3.3 row (h+i*x)^q*(a+b*log(c*(e+f*x)))^p/(d*e+d*f*x) left both questions undecided (the
// imaginary unit disables the base decider, the tower level had only heuristics) and the Chapter
// 6 driver fell through to the historic search, which ran for over an hour.
func TestRDEResidueRefutationDecidesParametricLogDerivatives(t *testing.T) {
	rf := func(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }
	rat := func(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }
	x, i, a, b, e, f, h, p, q := rf("x"), rf("i"), rf("a"), rf("b"), rf("e"), rf("f"), rf("h"), rf("p"), rf("q")

	field := NewDifferentialField("x")
	iPoly := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(NewPolyConst(big.NewRat(1, 1))), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	if field.DerivOp.ConstantVars == nil {
		field.DerivOp.ConstantVars = map[string]bool{}
	}
	for _, name := range []string{"a", "b", "e", "f", "h", "p", "q"} {
		field.DerivOp.ConstantVars[name] = true
	}
	// L = log(e+f*x): D(L) = f/(e+f*x). t2 = log(x) is only there so that k0(L) is a coefficient field.
	if err := field.AddLogExtension(e.Add(f.Mul(x)), "t1"); err != nil {
		t.Fatalf("AddLogExtension(e+f*x): %v", err)
	}
	if err := field.AddLogExtension(x, "t2"); err != nil {
		t.Fatalf("AddLogExtension(x): %v", err)
	}
	L := rf("t1")
	DL := f.Div(e.Add(f.Mul(x)))

	t.Run("base field with the imaginary unit", func(t *testing.T) {
		k, _, err := newRDECoeffField(field.DerivOp, field, "t1", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if k.top != "x" {
			t.Fatalf("expected the coefficient field Q(params, i)(x), got top %q", k.top)
		}
		// -q*i/(h+i*x) = -q * D(h+i*x)/(h+i*x): residue -q, a free parameter.
		alpha := q.Neg().Mul(i).Div(h.Add(i.Mul(x)))
		if _, d := k.logDerivative(alpha); d != rdeDecidedNoSolution {
			t.Fatalf("-q*i/(h+i*x) must be refuted as a logarithmic derivative, got decision %v", d)
		}
		// i/x = i * Dx/x: residue i, not a rational number.
		if _, d := k.logDerivative(i.Div(x)); d != rdeDecidedNoSolution {
			t.Fatalf("i/x must be refuted, got %v", d)
		}
		// 2*i/(h+i*x) = D((h+i*x)^2)/(h+i*x)^2: residue 2, must NOT be refuted.
		two := rat(2, 1).Mul(i).Div(h.Add(i.Mul(x)))
		if k.residuesRefuteLogDerivative(two, nil) {
			t.Fatal("2*i/(h+i*x) has residue 2 and must not be refuted")
		}
		// (1/2)*i/(h+i*x) = (1/2)*D(h+i*x)/(h+i*x): residue 1/2. Since Ferratica-x6nfz a
		// rational residue that is not an integer refutes too: the monic residue polynomial of a
		// logarithmic derivative has integer roots, hence integer coefficients (Vieta).
		half := rat(1, 2).Mul(i).Div(h.Add(i.Mul(x)))
		if !k.residuesRefuteLogDerivative(half, nil) {
			t.Fatal("the residue 1/2 is not an integer: (1/2)*D(h+i*x)/(h+i*x) must be refuted")
		}
		// A double pole: the leading coefficient of chi vanishes, nothing is decided here.
		dbl := rat(1, 1).Div(h.Add(i.Mul(x)).Mul(h.Add(i.Mul(x))))
		if k.residuesRefuteLogDerivative(dbl, nil) {
			t.Fatal("a double pole must be left to the caller, not refuted by the residue test")
		}
	})

	t.Run("log tower with a parametric residue and eta in the subfield", func(t *testing.T) {
		k, _, err := newRDECoeffField(field.DerivOp, field, "t2", 0)
		if err != nil {
			t.Fatalf("newRDECoeffField: %v", err)
		}
		if k.top != "t1" {
			t.Fatalf("expected the coefficient field k0(L) with top t1, got %q", k.top)
		}
		eta := q.Mul(i).Div(h.Add(i.Mul(x)))
		// -p*b*DL/(a+b*L) = -p * D(a+b*L)/(a+b*L): residue -p at a+b*L, a free parameter.
		alpha := p.Neg().Mul(b).Mul(DL).Div(a.Add(b.Mul(L)))
		if _, _, d := k.parametricLogDerivativeWitness(alpha, eta); d != rdeDecidedNoSolution {
			t.Fatalf("-p*D(a+b*L)/(a+b*L) = m*eta + Dz/z must be refuted, got %v", d)
		}
		if _, d := k.logDerivative(alpha); d != rdeDecidedNoSolution {
			t.Fatalf("-p*D(a+b*L)/(a+b*L) = Dz/z must be refuted, got %v", d)
		}
		// 3*D(a+b*L)/(a+b*L) = D((a+b*L)^3)/(a+b*L)^3 is a logarithmic derivative: never refuted.
		three := rat(3, 1).Mul(b).Mul(DL).Div(a.Add(b.Mul(L)))
		if k.residuesRefuteLogDerivative(three, eta) {
			t.Fatal("3*D(a+b*L)/(a+b*L) has residue 3 and must not be refuted")
		}
		if _, _, d := k.parametricLogDerivativeWitness(three, eta); d == rdeDecidedNoSolution {
			t.Fatal("3*D(a+b*L)/(a+b*L) = 0*eta + Dz/z was wrongly refuted")
		}
		// An eta with a pole in L is not handled by the residue test.
		etaL := rat(1, 1).Div(a.Add(b.Mul(L)))
		if k.residuesRefuteLogDerivative(alpha, etaL) {
			t.Fatal("eta with a pole in the top generator must leave the question undecided")
		}
	})
}
