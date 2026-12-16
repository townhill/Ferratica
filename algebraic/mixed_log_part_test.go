package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the log part of the logarithmic mixed case (mixed_log_part.go; Bronstein 1990,
// Prop 2.13, p.141), on k(θ, y) with θ = log x, k = Q(x).

// TestMixedLogPartElementary: f = D(v) + c·D(W)/W, so ∫f = v + c·log W. Each member changes one
// ingredient of the log part: the residue places (ramified, one sheet, whole fibre, infinity), the
// torsion order of the residue divisor, and whether an algebraic part v remains for (E₃).
func TestMixedLogPartElementary(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	one := sfConst(1, 1)
	field := mirLogField(t)
	D := field.DerivOp
	quo := func(t *testing.T, a, b *AlgebraicFunction) *AlgebraicFunction {
		inv, err := b.Inv()
		if err != nil {
			t.Fatalf("inverse: %v", err)
		}
		return a.Mul(inv)
	}
	cases := []struct {
		name string
		A    *polynomial.RationalFunc
		v    func(e *AlgebraicExtension) *AlgebraicFunction
		W    func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction
		c    *big.Rat
	}{
		// Bronstein 1990, p.147 (with the numerator (x+1)² the printed example lost): one sheet over
		// θ = x² − x, and the place at infinity.
		{"2y + 2·log(x+y), y^2 = θ + x", th.Add(x),
			func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, sfConst(2, 1)) },
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, x, one) },
			big.NewRat(2, 1)},
		// div(y·(x+y)) = p₀ + p₂ − 2·p∞ with p₀ the RAMIFIED place over θ = −x, where τ = r·z₀ = 2·z₀.
		{"log(y·(x+y)), y^2 = θ + x", th.Add(x), nil,
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction {
				return mirElem(e, nil, one).Mul(mirElem(e, x, one))
			},
			big.NewRat(1, 1)},
		{"3·log(y+x), y^2 = θ + x^2", th.Add(x.Mul(x)), nil,
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, x, one) },
			big.NewRat(3, 1)},
		{"x·y + log(x^2+y), y^2 = θ + x^4", th.Add(x.Mul(x).Mul(x).Mul(x)),
			func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, x) },
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, x.Mul(x), one) },
			big.NewRat(1, 1)},
		// (0, ±x) are flexes of Y^2 = X^3 + x^2, so div((y−x)/(y+x)) = 3·((0,x) − (0,−x)): the residue
		// divisor has order 3 and the log coefficient is 1/3.
		{"y + (1/3)·log((y−x)/(y+x)), y^2 = θ^3 + x^2", th.Mul(th).Mul(th).Add(x.Mul(x)),
			func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, one) },
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction {
				return quo(t, mirElem(e, x.Neg(), one), mirElem(e, x, one))
			},
			big.NewRat(1, 3)},
		// (y + θ)(y − θ) = x: W is a unit at every finite place, so every residue is at the two
		// places over θ = ∞, told apart by y/θ → ±1.
		{"x·y + log(y+θ), y^2 = θ^2 + x", th.Mul(th).Add(x),
			func(e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, nil, x) },
			func(t *testing.T, e *AlgebraicExtension) *AlgebraicFunction { return mirElem(e, th, one) },
			big.NewRat(1, 1)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := mirRadical(tc.A, 2)
			W := tc.W(t, ext)
			dW, err := W.Deriv(D)
			if err != nil {
				t.Fatalf("D(W): %v", err)
			}
			f := quo(t, dW, W).Scale(polynomial.NewRationalConst(tc.c))
			if tc.v != nil {
				dv, err := tc.v(ext).Deriv(D)
				if err != nil {
					t.Fatalf("D(v): %v", err)
				}
				f = f.Add(dv)
			}
			basis := mirBasis(ext)
			res, ok := mixedLogCaseOutcome(f, basis, D, field)
			if !ok || res == nil {
				t.Fatalf("driver declined on an elementary integrand")
			}
			if !res.IsElementary || !res.VerifiedExactly {
				t.Fatalf("result elementary=%v verified=%v, want an exactly verified elementary result", res.IsElementary, res.VerifiedExactly)
			}
			if !verifyIntegrationResultExactly(f, res, basis, D, field) {
				t.Fatalf("the returned result does not differentiate back to f")
			}
			if len(res.LogTerms) == 0 {
				t.Fatalf("no log term returned for a nonzero residue divisor")
			}
		})
	}
}

// TestMixedLogPartNonTorsionProofs: f = y/(x²θ) on y² = θ³ + aθ + x² has τ = ±1 at the places
// (0, ±x) and none elsewhere, so D = (0,x) − (0,−x) ~ 2·(0,x) in the class group. (0,x) has infinite
// order (at x = 2, [2](0,2) = (1/16, −127/64) resp. (1/16, −129/64) is not integral, Nagell-Lutz),
// so no multiple of D is principal and ∫f is not elementary (Prop 2.13). The reduction orders in
// the certificate were checked independently (4 mod 5 and 5 mod 7; 9 mod 5 and 5 mod 7).
func TestMixedLogPartNonTorsionProofs(t *testing.T) {
	for _, expr := range []string{
		"sqrt(log(x)^3-log(x)+x^2)/(x^2*log(x))",
		"sqrt(log(x)^3+log(x)+x^2)/(x^2*log(x))",
	} {
		t.Run(expr, func(t *testing.T) {
			o := mlcIntegrate(t, expr)
			if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
				t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
			}
			for _, want := range []string{"logarithmic mixed case", "log part", "no positive multiple of D is principal", "Prop 2.13"} {
				if !strings.Contains(o.ExactResult.NonElementaryReason, want) {
					t.Fatalf("reason %q lacks %q", o.ExactResult.NonElementaryReason, want)
				}
			}
			if !o.ExactResult.NonElementaryByMixedLogCase {
				t.Fatalf("the proof is not marked as the mixed case's (algebraicResultToPolynomial)")
			}
		})
	}
}

// TestMixedLogCaseMarkOnlyOnItsProofs: the mark that lets special-function routes follow a proof is
// set only for the mixed case's certificate, never for another algebraic-core proof (here the
// first/second-kind obstruction of x/((x+2)·√(1+x⁴)), proved over Q(x) under D = d/dx).
func TestMixedLogCaseMarkOnlyOnItsProofs(t *testing.T) {
	o := mlcIntegrate(t, "x/((x+2)*sqrt(1+x^4))")
	if o.ExactResult == nil || o.ExactResult.IsElementary || o.ExactResult.NonElementaryReason == "" {
		t.Fatalf("status %v, want a core proof", o.Status)
	}
	if o.ExactResult.NonElementaryByMixedLogCase || strings.Contains(o.ExactResult.NonElementaryReason, "mixed case") {
		t.Fatalf("another proof carries the mixed case's mark: %q", o.ExactResult.NonElementaryReason)
	}
}

// TestMixedLogPartTorsionThenAlgebraicPart: on y² = θ³ + x² the same divisor has order 3, so the log
// part is (1/3)·log W, and the verdict comes from (E₃) for the rest (Props 2.13 and 2.15).
func TestMixedLogPartTorsionThenAlgebraicPart(t *testing.T) {
	o := mlcIntegrate(t, "sqrt(log(x)^3+x^2)/(x^2*log(x))")
	if o.Semantics != polynomial.IntegrationSemanticProvedNonElementary || o.ExactResult == nil {
		t.Fatalf("semantics %v, want proved_non_elementary", o.Semantics)
	}
	for _, want := range []string{"algebraic part", "has order 3", "(S_log2)", "2.13"} {
		if !strings.Contains(o.ExactResult.NonElementaryReason, want) {
			t.Fatalf("reason %q lacks %q", o.ExactResult.NonElementaryReason, want)
		}
	}
}

// The residue of y/(x²θ) at (0, ±sqrt(q) x) is ±sqrt(q).
// On the twist, the difference of the two points is non-torsion for
// θ³−θ+q x². For θ³+q x² it has order three.
func TestMixedLogPartIrrationalResidues(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	field := mirLogField(t)
	for _, q := range []int64{2, 3} {
		rad := th.Mul(th).Mul(th).Add(sfConst(q, 1).Mul(x).Mul(x))
		ext := mirRadical(rad.Sub(th), 2)
		f := mirElem(ext, nil, sfConst(1, 1).Div(x.Mul(x).Mul(th)))
		res, ok := mixedLogCaseOutcome(f, mirBasis(ext), field.DerivOp, field)
		if !ok || res.IsElementary || res.Certificate == nil || res.Certificate.MixedLogCase == nil || !strings.Contains(res.Certificate.MixedLogCase.Reason, "Y=y/sqrt") {
			t.Fatalf("q=%d: expected proof from the twist, got %+v", q, res)
		}
		ext = mirRadical(rad, 2)
		h := mirElem(ext, nil, sfConst(1, 1).Div(th).Sub(sfConst(2, 3)).Div(rad))
		res, ok = mixedLogCaseOutcome(h, mirBasis(ext), field.DerivOp, field)
		if !ok || !res.IsElementary || !res.VerifiedExactly || len(res.LogTerms) != 1 || res.LogTerms[0].CoeffPoly == nil {
			t.Fatalf("q=%d: expected a verified quadratic trace, got %+v", q, res)
		}
	}
}

// TestMixedLogPartBronsteinP147: the corrected p.147 example end to end, and the printed one, whose
// numerator (x²+x+1) makes it non-elementary by the resultant criterion (Prop 2.9).
func TestMixedLogPartBronsteinP147(t *testing.T) {
	o := mlcIntegrate(t, "((x^2+2*x+1)*sqrt(x+log(x))+(3*x+1)*log(x)+3*x^2+x)/((x*log(x)+x^2)*sqrt(x+log(x))+x^2*log(x)+x^3)")
	if o.Status != polynomial.IntegrationStatusSuccess || o.ExactResult == nil || !o.ExactResult.IsElementary {
		t.Fatalf("corrected p.147: status %v semantics %v, want a verified elementary answer", o.Status, o.Semantics)
	}
	printed := mlcIntegrate(t, "((x^2+x+1)*sqrt(x+log(x))+(3*x+1)*log(x)+3*x^2+x)/((x*log(x)+x^2)*sqrt(x+log(x))+x^2*log(x)+x^3)")
	if printed.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
		t.Fatalf("printed p.147: semantics %v, want proved_non_elementary", printed.Semantics)
	}
}

// On y²=(θ+b)x² the two normal fibres at θ=0,1 give independent
// residue directions 1/sqrt(b),1/sqrt(b+1). Adding θ³−θ leaves
// those residues unchanged but changes the divisor class on the curve.
func TestMixedLogPartIndependentQuadraticResidues(t *testing.T) {
	x, th := sfVar("x"), sfVar("t1")
	field := mirLogField(t)
	one := sfConst(1, 1)
	for _, b := range []int64{2, 3, 5} {
		rad := th.Add(sfConst(b, 1)).Mul(x).Mul(x)
		num := one.Div(th).Add(one.Div(th.Sub(one)))
		for _, higher := range []bool{false, true} {
			if higher {
				rad = rad.Add(th.Mul(th).Mul(th)).Sub(th)
			}
			ext := mirRadical(rad, 2)
			h := mirElem(ext, nil, num.Div(rad))
			res, ok := mixedLogCaseOutcome(h, mirBasis(ext), field.DerivOp, field)
			if !ok || res.IsElementary == higher || (res.IsElementary && (!res.VerifiedExactly || len(res.LogTerms) < 2)) || (!res.IsElementary && (res.Certificate == nil || res.Certificate.MixedLogCase == nil)) {
				t.Fatalf("b=%d higher=%t: %+v", b, higher, res)
			}
		}
	}
}
