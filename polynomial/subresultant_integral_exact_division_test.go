package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

// Ferratica-izrbj. Bronstein's SubResultant (Symbolic Integration I, Sec. 1.5, p.24)
// runs over an integral domain D and divides every pseudo-remainder by beta_i, a division that
// "is always exact" in D. ResidueReduce runs it over D = Q[params, z], so beta_i is multivariate,
// and its PolyMV main variable (the alphabetically smallest variable present) need not be the
// coefficient's. divExactByPolyMV used the univariate polyMVQuoRem, which refuses to divide
// across different main variables, so EXACT divisions were reported as inexact and
// int((c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a-b*x^4)) failed outright.

func izrbjRF(num *PolyMV) *RationalFunc { return NewRationalFunc(num, polyOne) }

func izrbjCoefficients(p *PolyOverField) map[int]*RationalFunc {
	out := map[int]*RationalFunc{}
	p = normalizePolyOverFieldInput(p)
	if p.Const != nil && !p.Const.IsZero() {
		out[0] = p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		out[t.Exp] = t.Coeff
	}
	return out
}

func izrbjRequireSamePoly(t *testing.T, got, want *PolyOverField) {
	t.Helper()
	g, w := izrbjCoefficients(got), izrbjCoefficients(want)
	if len(g) != len(w) {
		t.Fatalf("got %d nonzero coefficients, want %d: got %s, want %s", len(g), len(w), got, want)
	}
	for exp, wc := range w {
		gc, ok := g[exp]
		if !ok || !gc.Sub(wc).IsZero() {
			t.Fatalf("coefficient of degree %d: got %v, want %v", exp, gc, wc)
		}
	}
}

func TestDivExactByPolyMVDividesAcrossMainVariables(t *testing.T) {
	a, b, c, f, g, h, z := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c"), NewPolyVar("f"),
		NewPolyVar("g"), NewPolyVar("h"), NewPolyVar("z")
	four := NewPolyConst(big.NewRat(4, 1))
	three := NewPolyConst(big.NewRat(3, 1))

	// beta_2 of the reported integrand: (b*(4*b*z + f))^2, main variable b.
	root := b.Mul(four.Mul(b).Mul(z).Add(f))
	betaCross := root.Mul(root)
	// A beta whose main variable a is the coefficient's own.
	betaSame := a.Add(z).Mul(b)

	q2 := h.Mul(g).Sub(z)           // main variable g
	q1 := mvPow(a, 3).Mul(z).Add(c) // main variable a
	q0 := a.Add(z.Mul(z))           // main variable a
	poly := func(beta *PolyMV, den *PolyMV) *PolyOverField {
		return NewPolyOverFieldMonomial("x", NewRationalFunc(q2.Mul(beta), den), 2).
			Add(NewPolyOverFieldMonomial("x", NewRationalFunc(q1.Mul(beta), den), 1)).
			Add(NewPolyOverFieldConst(NewRationalFunc(q0.Mul(beta), den)))
	}
	quotient := func(den *PolyMV) *PolyOverField {
		return NewPolyOverFieldMonomial("x", NewRationalFunc(q2, den), 2).
			Add(NewPolyOverFieldMonomial("x", NewRationalFunc(q1, den), 1)).
			Add(NewPolyOverFieldConst(NewRationalFunc(q0, den)))
	}

	// Keep the regression honest: the coefficient and beta must really have different main
	// variables, the case polyMVQuoRem refused.
	if lead := q1.Mul(betaCross); lead.Var == betaCross.Var {
		t.Fatalf("test precondition: want different main variables, got %q for both", lead.Var)
	}

	t.Run("beta main variable differs from the coefficient's", func(t *testing.T) {
		got, err := divExactByPolyMV(poly(betaCross, polyOne), betaCross, "z")
		if err != nil {
			t.Fatalf("exact division reported as inexact: %v", err)
		}
		izrbjRequireSamePoly(t, got, quotient(polyOne))
	})
	t.Run("beta shares the coefficient's main variable", func(t *testing.T) {
		got, err := divExactByPolyMV(poly(betaSame, polyOne), betaSame, "z")
		if err != nil {
			t.Fatalf("exact division reported as inexact: %v", err)
		}
		izrbjRequireSamePoly(t, got, quotient(polyOne))
	})
	t.Run("z-free denominator is kept", func(t *testing.T) {
		got, err := divExactByPolyMV(poly(betaCross, c), betaCross, "z")
		if err != nil {
			t.Fatalf("exact division reported as inexact: %v", err)
		}
		izrbjRequireSamePoly(t, got, quotient(c))
	})
	t.Run("constant beta", func(t *testing.T) {
		got, err := divExactByPolyMV(poly(three, polyOne), three, "z")
		if err != nil {
			t.Fatalf("division by a constant failed: %v", err)
		}
		izrbjRequireSamePoly(t, got, quotient(polyOne))
	})

	declines := []struct {
		name string
		p    *PolyOverField
		beta *PolyMV
	}{
		// b does not occur in h*z+1, so (b*(4*b*z+f))^2 cannot divide it.
		{"beta variable absent from the coefficient", NewPolyOverFieldConst(izrbjRF(h.Mul(z).Add(polyOne))), betaCross},
		// a*z+1 and (a+z)*b share the main variable a, and b does not divide z.
		{"same main variable, inexact", NewPolyOverFieldMonomial("x", izrbjRF(a.Mul(z).Add(polyOne)), 1), betaSame},
		{"z-dependent denominator", NewPolyOverFieldMonomial("x", NewRationalFunc(betaCross, z), 1), betaCross},
	}
	for _, tc := range declines {
		t.Run(tc.name, func(t *testing.T) {
			if got, err := divExactByPolyMV(tc.p, tc.beta, "z"); err == nil {
				t.Fatalf("expected a decline, got %s", got)
			}
		})
	}
}

// izrbjResidueReduceInputs builds the integralized inputs ResidueReduce passes to the PRS for
// int((c + d*x + m*x^2 + f*x^3 + g*x^4 + h*x^5 + k*x^6)/(a + sign*b*x^4)) after polynomial
// division: den = a + sign*b*x^4 and b*(remainder - z*den'), with h or k optionally zero.
func izrbjResidueReduceInputs(sign int64, withH, withK bool) (*PolyOverField, *PolyOverField) {
	a, b, c, d, f := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c"), NewPolyVar("d"), NewPolyVar("f")
	g, h, k, m, z := NewPolyVar("g"), NewPolyVar("h"), NewPolyVar("k"), NewPolyVar("m"), NewPolyVar("z")
	s := NewPolyConst(big.NewRat(sign, 1))
	// x^4 = sign*(den - a)/b, so the remainder of the numerator is
	// f*x^3 + (m - sign*k*a/b)*x^2 + (d - sign*h*a/b)*x + (c - sign*g*a/b).
	x2, x1, x0 := m.Mul(b), d.Mul(b), c.Mul(b).Sub(s.Mul(g).Mul(a))
	if withK {
		x2 = x2.Sub(s.Mul(k).Mul(a))
	}
	if withH {
		x1 = x1.Sub(s.Mul(h).Mul(a))
	}
	four := NewPolyConst(big.NewRat(4, 1))
	den := NewPolyOverFieldMonomial("x", izrbjRF(s.Mul(b)), 4).Add(NewPolyOverFieldConst(izrbjRF(a)))
	// b*(f - z*4*sign*b) is the x^3 coefficient of b*(remainder - z*den').
	poly := NewPolyOverFieldMonomial("x", izrbjRF(b.Mul(f).Sub(four.Mul(s).Mul(b).Mul(b).Mul(z))), 3).
		Add(NewPolyOverFieldMonomial("x", izrbjRF(x2), 2)).
		Add(NewPolyOverFieldMonomial("x", izrbjRF(x1), 1)).
		Add(NewPolyOverFieldConst(izrbjRF(x0)))
	return den, poly
}

// The integral-domain PRS must agree element by element with the field PRS: both run the same
// recurrence (Bronstein p.24), one with exact division in Q[params, z], the other with inverses
// in Q(params, z). Before the fix every one of these failed at step 2.
func TestSubresultantPRSIntegralDomainMatchesFieldPRSOverParameters(t *testing.T) {
	cases := []struct {
		name         string
		sign         int64
		withH, withK bool
	}{
		{"a-b*x^4, five coefficients", -1, false, false},
		{"a-b*x^4, with h", -1, true, false},
		{"a-b*x^4, with k", -1, false, true},
		{"a+b*x^4, five coefficients", 1, false, false},
		{"a+b*x^4, with h", 1, true, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			den, poly := izrbjResidueReduceInputs(tc.sign, tc.withH, tc.withK)
			integral, err := SubresultantPRSIntegralDomain(den, poly, "z")
			if err != nil {
				t.Fatalf("integral-domain PRS failed: %v", err)
			}
			field, err := SubresultantPRS(den, poly)
			if err != nil {
				t.Fatalf("field PRS failed: %v", err)
			}
			if len(integral) != len(field) {
				t.Fatalf("PRS lengths differ: integral %d, field %d", len(integral), len(field))
			}
			for i := range integral {
				if !integral[i].Sub(field[i]).IsZero() {
					t.Fatalf("R_%d differs:\n integral %s\n field    %s", i, integral[i], field[i])
				}
			}
			// deg 4, 3, 2, 1, 0 and the terminating zero: a normal PRS ending in the resultant.
			if got := integral[len(integral)-2].Degree(); got != 0 {
				t.Fatalf("last nonzero remainder has degree %d, want the degree-0 resultant", got)
			}
		})
	}
}

// Bronstein Example 1.5.2 (p.25): A = 3t*x^2 - t^3 - 4 and B = x^2 + t^3*x - 9 in Z[t][x] give
// R_2 = 3t^4*x + t^3 - 27t + 4 and R_3 = resultant(A, B). Substituting t -> s*t is an injective
// ring map, so over Z[s, t] the PRS must be the image of the published one.
func TestSubresultantPRSIntegralDomainBronsteinExample152(t *testing.T) {
	rat := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	for _, tc := range []struct {
		name string
		tv   *PolyMV
	}{
		{"Z[t]", NewPolyVar("t")},
		{"Z[s,t] with t -> s*t", NewPolyVar("s").Mul(NewPolyVar("t"))},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tt := tc.tv
			A := NewPolyOverFieldMonomial("x", izrbjRF(rat(3).Mul(tt)), 2).
				Add(NewPolyOverFieldConst(izrbjRF(mvPow(tt, 3).Add(rat(4)).Neg())))
			B := NewPolyOverFieldMonomial("x", izrbjRF(polyOne), 2).
				Add(NewPolyOverFieldMonomial("x", izrbjRF(mvPow(tt, 3)), 1)).
				Add(NewPolyOverFieldConst(izrbjRF(rat(-9))))
			wantR2 := NewPolyOverFieldMonomial("x", izrbjRF(rat(3).Mul(mvPow(tt, 4))), 1).
				Add(NewPolyOverFieldConst(izrbjRF(mvPow(tt, 3).Sub(rat(27).Mul(tt)).Add(rat(4)))))
			wantR3 := rat(-3).Mul(mvPow(tt, 10)).Sub(rat(12).Mul(mvPow(tt, 7))).Add(mvPow(tt, 6)).
				Sub(rat(54).Mul(mvPow(tt, 4))).Add(rat(8).Mul(mvPow(tt, 3))).Add(rat(729).Mul(mvPow(tt, 2))).
				Sub(rat(216).Mul(tt)).Add(rat(16))

			prs, err := SubresultantPRSIntegralDomain(A, B, "t")
			if err != nil {
				t.Fatalf("integral-domain PRS failed: %v", err)
			}
			if len(prs) != 5 || !prs[4].IsZero() {
				t.Fatalf("want (R_0, ..., R_3, 0), got %d elements: %v", len(prs), prs)
			}
			izrbjRequireSamePoly(t, prs[2], wantR2)
			izrbjRequireSamePoly(t, prs[3], NewPolyOverFieldConst(izrbjRF(wantR3)))
		})
	}
}

func TestResidueReducePRSFailureKeepsBothCauses(t *testing.T) {
	budget := errPolynomialCoefficientWorkBudget
	other := errors.New("subresultant (integral domain): leading coefficient has non-trivial denominator")
	cases := []struct {
		name             string
		field, integral  error
		wantBudget       bool
		wantMessageParts []string
	}{
		{"field over budget, integral structural", budget, other, true, []string{"field: polynomial coefficient-work", "integral domain: subresultant"}},
		{"integral over budget", other, budget, true, []string{"field: subresultant", "integral domain: polynomial coefficient-work"}},
		{"neither over budget", other, other, false, nil},
		{"no field cause", nil, budget, true, []string{"integral-domain subresultant PRS failed"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			err := residueReducePRSFailure(tc.field, tc.integral)
			if got := errors.Is(err, errPolynomialCoefficientWorkBudget); got != tc.wantBudget {
				t.Fatalf("errors.Is(budget) = %v, want %v (err = %v)", got, tc.wantBudget, err)
			}
			for _, part := range tc.wantMessageParts {
				if !strings.Contains(err.Error(), part) {
					t.Fatalf("error %q does not mention %q", err, part)
				}
			}
		})
	}
}

var izrbjParamSets = []map[string]complex128{
	{"a": complex(1.3, 0.4), "b": complex(0.7, -0.2), "c": complex(-0.6, 0.3), "d": complex(1.1, 0.5),
		"e": complex(0.4, -0.9), "f": complex(-1.2, 0.2), "g": complex(0.8, 0.6), "h": complex(-0.3, -0.7),
		"k": complex(0.9, 0.1), "m": complex(-0.5, 0.8), "n": complex(0.6, -0.4), "p": complex(-0.8, -0.3)},
	{"a": complex(-0.9, 0.6), "b": complex(1.4, 0.3), "c": complex(0.5, -0.8), "d": complex(-0.7, -0.4),
		"e": complex(1.2, 0.7), "f": complex(0.3, -0.6), "g": complex(-1.1, 0.2), "h": complex(0.6, 0.9),
		"k": complex(-0.4, 0.5), "m": complex(0.7, 0.3), "n": complex(-0.6, -0.9), "p": complex(1.0, -0.2)},
}

var izrbjSampleXs = []complex128{
	complex(0.31, 0.17), complex(-0.43, 0.29), complex(0.57, -0.21), complex(0.12, 0.44),
}

// izrbjOuterSampleXs lie outside every pole of (a+b*x^4)*(c+d*x^4) for izrbjParamSets (radii
// 0.86-1.17). Near the origin x^11 is below 1e-3, so a central difference there measures
// roundoff rather than the answer.
var izrbjOuterSampleXs = []complex128{
	complex(1.6, 0.3), complex(-1.7, 0.5), complex(1.2, -1.3), complex(-0.4, 1.9),
}

// End to end: the reported RUBI rows (1.1.3.8 rows 246, 249, 252 and 255, where this parser reads
// "i" as the imaginary unit), free-parameter variants of the family, and two 1.1.3.4 rows. Each
// failed with "both field and integral-domain subresultant PRS failed" before the fix. The 1.1.3.4
// rows need residueReducePRSFailure: their integral-domain PRS stops on a coefficient-growth guard,
// so only the field PRS's budget overrun selects the pole-root fallback.
func TestIntegrateParametricBinomialDenominatorFamilyIzrbj(t *testing.T) {
	quartic := []string{"a", "b", "c", "d", "e", "f", "g", "h"}
	free := []string{"a", "b", "c", "d", "m", "f", "g", "h", "k"}
	cases := []struct {
		integrand string
		params    []string
		xs        []complex128
	}{
		{"(c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a-b*x^4)", quartic, izrbjSampleXs},
		{"(c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a+b*x^4)", quartic, izrbjSampleXs},
		{"(c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a-b*x^4)^2", quartic, izrbjSampleXs},
		{"(c+d*x+e*x^2+f*x^3+g*x^4+h*x^5+i*x^6)/(a+b*x^4)^2", quartic, izrbjSampleXs},
		{"(c+d*x+m*x^2+f*x^3+g*x^4+h*x^5+k*x^6)/(a-b*x^4)", free, izrbjSampleXs},
		{"(c+d*x+m*x^2+f*x^3+g*x^4+h*x^5+k*x^6)/(a+b*x^4)", free, izrbjSampleXs},
		{"(c+d*x+m*x^2+f*x^3+g*x^4+h*x^5+k*x^6+n*x^7+p*x^8)/(a-b*x^5)", append(append([]string{}, free...), "n", "p"), izrbjSampleXs},
		{"x^11/((a+b*x^4)*(c+d*x^4))", []string{"a", "b", "c", "d"}, izrbjOuterSampleXs},
		{"x^15/((a+b*x^4)*(c+d*x^4))", []string{"a", "b", "c", "d"}, izrbjOuterSampleXs},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("integration failed: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("rational integrand reported non-elementary: %s", answer)
			}
			for _, params := range izrbjParamSets {
				v, err := verifyByComplexADAtRootSumAware(answer, tc.integrand, "x", params, tc.xs)
				if err != nil || v.checked == 0 {
					t.Fatalf("verification did not run for %v: err=%v excluded=%v", params, err, v.excluded)
				}
				if v.worst >= 1e-6 {
					t.Fatalf("d/dx(answer) != integrand for %v: worst=%v answer=%s", params, v.worst, answer)
				}
				// The checker must be able to fail: an answer off by x is rejected.
				wrong, err := verifyByComplexADAtRootSumAware(answer+" + x", tc.integrand, "x", params, tc.xs)
				if err != nil || wrong.checked == 0 || wrong.worst < 1e-3 {
					t.Fatalf("checker accepted a wrong answer for %v: worst=%v err=%v", params, wrong.worst, err)
				}
			}
		})
	}
}
