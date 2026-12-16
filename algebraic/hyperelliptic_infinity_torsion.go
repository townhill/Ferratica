package algebraic

import (
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Bead Ferratica-qjoq: the infinity-divisor logarithm on y^2 = q(x) over K = Q(params).
//
// Phase 6F (tryInfinityPellLogOutcome) and Phase 6G (certifyInfinityDivisorNonTorsion) only handle
// radicands with RATIONAL coefficients (univariateRatCoeffs), so a parametric radicand such as
// x^6 + c^3 fell through ErrInfinityResidueLogPartUnsupported to the decline "IntegrateLogPart
// failed" although int x^2/sqrt(x^6+c^3) dx = (1/3)*log(x^3 + sqrt(x^6+c^3)). The public pipeline
// also merges sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2) into this single radical.
//
// The decision is the polynomial package's DecideAntiInvariantHyperellipticIntegral (Trager Ch.6
// Sec 6.1-6.3, Bronstein Ch.6), applied to the y^1 part of the reduced differential
// h = h0(x) + C(x)*y:
//
//   - h0 is a K(x) differential. When all residues of h vanish except those at infinity, h0 has
//     zero residues as well (an unramified place contributes equally at conjugate places, a
//     ramified place contributes 0 to the anti-invariant part, and at infinity the two residues of h
//     cancel), so the integral of h0 is a RATIONAL function of x. The decline hint
//     ErrInfinityResidueLogPartUnsupported is only a hint, so nothing here relies on it: the
//     integral of h0 is computed and a logarithmic term makes this route DECLINE.
//   - C*y dx is decided exactly by the polynomial package: finite residues certified zero, then
//     the torsion of [inf+ - inf-] over K.
//
// Every elementary answer is re-verified by exact differentiation in the function field before it
// is returned; an undecided or unverifiable case is (nil, false) and the caller continues exactly
// as before.

// HyperellipticInfinityDivisorCertificate marks a non-elementary verdict proved by the polynomial
// package's decision of the anti-invariant part on a hyperelliptic curve (Ferratica-qjoq).
type HyperellipticInfinityDivisorCertificate struct {
	Description     string
	SourceCitations []string
}

func tryHyperellipticInfinityTorsionOutcome(
	g *AlgebraicFunction,
	h *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	tracer polynomial.Tracer,
) (*IntegrationResult, bool) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	if g == nil || g.Rep == nil || h == nil || h.Rep == nil || h.Rep.IsZero() ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil || D == nil {
		return nil, false
	}
	ext := basis.Extension
	if h.Extension != ext || g.Extension != ext {
		return nil, false // AlgebraicFunction arithmetic needs one shared extension object
	}
	baseVar, extVar := ext.BaseVar, ext.ExtVar
	if baseVar == "" || extVar == "" || baseVar == extVar {
		return nil, false
	}
	decline := func(why string) (*IntegrationResult, bool) {
		tracer.AddStep("Hyperelliptic infinity divisor", "Not decided here ("+why+"); declining.", "")
		return nil, false
	}

	// D must be the plain derivation d/dx on K(x): D(x) = 1 and D(k) = 0 for every parameter.
	if dx, ok := D.VarDeriv[baseVar]; !ok || dx == nil || !dx.Sub(polynomial.NewRationalOne()).Simplify().IsZero() {
		return decline("the derivation does not map the base variable to 1")
	}
	if field != nil && field.HasAlgebraicConstants() {
		// An algebraic constant (sqrt(2), i, ...) satisfies a relation that the parametric
		// specialization certificates do not know about.
		return decline("the constant field has algebraic constants")
	}

	// y^2 = q with q a POLYNOMIAL in x (any coefficients in Q(params)).
	mp := ext.MinimalPoly
	if mp.Degree() != 2 || mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp != 2 ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.Simplify().IsOne() {
		return decline("the minimal polynomial is not y^2 - q")
	}
	q, okQ := extensionRadicand(ext)
	if !okQ || q == nil {
		return decline("the radicand is not a polynomial")
	}
	qPoly, err := polynomial.PolyMVToPolyOverFieldSafe(q, baseVar)
	if err != nil || qPoly == nil {
		return decline("the radicand is not a polynomial in the base variable")
	}

	// h = h0 + C*y.
	rep := h.Rep
	h0 := polynomial.NewRationalZero()
	if rep.Const != nil {
		h0 = rep.Const.Simplify()
	}
	var C *polynomial.RationalFunc
	for t := rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.Simplify().IsZero() {
			continue
		}
		if t.Exp != 1 || C != nil || rep.Var != extVar {
			return decline("the differential is not of the form h0 + C*y")
		}
		C = t.Coeff.Simplify()
	}
	if C == nil || C.IsZero() {
		return decline("no y^1 part")
	}

	// Every symbol other than x that occurs must be a constant of the differential field (D = 0)
	// and not a tower generator: the decision works over K = Q(params).
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	checked := [][]string{
		polynomial.RationalFuncVariableNames(polynomial.NewRationalFunc(q, one)),
		polynomial.RationalFuncVariableNames(h0),
		polynomial.RationalFuncVariableNames(C),
	}
	for _, vars := range checked {
		for _, v := range vars {
			if v == baseVar {
				continue
			}
			if v == extVar {
				return decline("a coefficient mentions the extension generator")
			}
			if dv, ok := D.VarDeriv[v]; ok && dv != nil && !dv.IsZero() {
				return decline("a coefficient symbol " + v + " is not a constant")
			}
			if field != nil {
				for _, fe := range field.Extensions {
					if fe != nil && fe.Var == v {
						return decline("a coefficient symbol " + v + " is a tower generator")
					}
				}
			}
		}
	}

	polyRes, decided := polynomial.DecideAntiInvariantHyperellipticIntegral(C, qPoly, baseVar, extVar, tracer)
	if !decided || polyRes == nil {
		return decline("the anti-invariant part was not decided")
	}

	// The y^0 part must integrate to a rational function.
	R := polynomial.NewRationalZero()
	if !h0.IsZero() {
		var okR bool
		R, okR = polynomial.IntegrateRationalFunctionPurelyRational(h0, baseVar)
		if !okR || R == nil {
			return decline("the y^0 part has a logarithmic or undecided integral")
		}
	}

	if !polyRes.IsElementary {
		reason := polyRes.NonElementaryReason
		if reason == "" {
			return decline("the non-elementary verdict carries no certified reason")
		}
		reason = "certified non-elementary (hyperelliptic infinity divisor): " + reason
		res := buildNonElementaryResultWithReason(g, h, nil, basis, D, reason)
		if res.Certificate != nil {
			res.Certificate.HyperellipticInfinityDivisor = &HyperellipticInfinityDivisorCertificate{
				Description: reason,
				SourceCitations: []string{
					"Trager/images/Chapter 6: torsion of the residue divisor decides the logarithmic part (Sec 6.1-6.3)",
					"Bronstein Ch.6: the Risch differential equation B' + (Q'/(2Q))*B = C decides exactness",
					"Liouville: the y^1 part of an elementary differential is elementary (sigma: y -> -y)",
				},
			}
		}
		tracer.AddStep("Hyperelliptic infinity divisor", reason, "")
		return res, true
	}

	// Elementary: convert R + B*y + kappa*log(A + (B'/s)*y) into this package's representation.
	if len(polyRes.LogParts) > 0 || len(polyRes.ExpLogParts) > 0 || len(polyRes.ArctanParts) > 0 || len(polyRes.RealLogParts) > 1 {
		return decline("unexpected shape of the elementary result")
	}
	if polyRes.RationalPartDen != nil && !polyRes.RationalPartDen.IsOne() {
		return decline("the rational part of the anti-invariant integral has a denominator")
	}
	zeroAlg := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	total := zeroAlg
	if !R.IsZero() {
		total = total.Add(NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(R), ext))
	}
	if polyRes.RationalPartNum != nil && !polyRes.RationalPartNum.IsZero() {
		if polyRes.RationalPartNum.Var != extVar && polyRes.RationalPartNum.Head != nil {
			return decline("the rational part is not in the extension generator")
		}
		total = total.Add(NewAlgebraicFunction(polyRes.RationalPartNum, ext))
	}

	var logTerms []LogTerm
	var v *AlgebraicFunction
	var kappa *polynomial.RationalFunc
	if len(polyRes.RealLogParts) == 1 {
		lt := polyRes.RealLogParts[0]
		if lt == nil || lt.Coeff == nil || lt.Arg == nil || lt.IsArctan || lt.IsArcsin || lt.Coeff.IsZero() {
			return decline("unexpected logarithmic term")
		}
		var okA bool
		v, okA = rationalToAlgebraic(lt.Arg, ext)
		if !okA || v == nil || v.Rep == nil || v.Rep.IsZero() {
			return decline("the logarithm argument could not be embedded in the function field")
		}
		kappa = lt.Coeff.Simplify()
		logTerms = []LogTerm{{Coeff: kappa, Argument: v}}
	}

	// Exact verification: D(total) + kappa*D(v)/v = h. Multiplying by v (a unit: its norm is the
	// nonzero constant of the Pell identity), the test is the polynomial identity
	//
	//	v*(D(total) - h) + kappa*D(v) = 0
	//
	// in K(x)[y]/(y^2 - q), decided by reduction and an exact zero test of every coefficient.
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	dTotal, derr := total.Deriv(D)
	if derr != nil {
		return decline("differentiation of the candidate failed")
	}
	diff := dTotal.Add(h.Scale(minusOne))
	var resid *AlgebraicFunction
	if v == nil {
		resid = diff
	} else {
		dv, derr2 := v.Deriv(D)
		if derr2 != nil {
			return decline("differentiation of the logarithm argument failed")
		}
		resid = v.Mul(diff).Add(dv.Scale(kappa))
	}
	if !algebraicFunctionIsZero(resid) {
		return decline("the candidate did not differentiate back to the integrand")
	}

	res := &IntegrationResult{
		RationalPart: g.Add(total),
		LogTerms:     logTerms,
		IsElementary: true,
	}
	tracer.AddStep("Hyperelliptic infinity divisor",
		fmt.Sprintf("Anti-invariant part decided over Q(params) (torsion of [∞₊−∞₋], Trager Ch.6) and the answer verified exactly by differentiation in the function field: %d logarithmic term(s).", len(logTerms)), "")
	return res, true
}
