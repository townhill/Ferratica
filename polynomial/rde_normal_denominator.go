package polynomial

import "fmt"

// RdeNormalDenominatorResult holds the transformed non-parametric equation:
// for Dy + f*y = g, with q = y*H, we get A*Dq + B*q = C.
type RdeNormalDenominatorResult struct {
	A          *PolyOverField
	B          *RationalFunc
	C          *RationalFunc
	H          *PolyOverField
	NoSolution bool

	// Certificate says why there is no solution (Corollary 6.1.1(ii), p.185); set exactly when
	// NoSolution is. It is data: the decision is NoSolution.
	Certificate *NoSolutionCertificate

	// The intermediate values of the box (p.185), kept so that steps mode can record them:
	// (d_n, d_s) = SplitFactor(denominator f), (e_n, e_s) = SplitFactor(denominator g),
	// P = gcd(d_n, e_n). H is the h of the box (also set when NoSolution).
	DN, DS, EN, ES, P *PolyOverField
}

func rdeMonicPoly(p *PolyOverField) (*PolyOverField, error) {
	if p == nil {
		return nil, fmt.Errorf("rdeMonicPoly: nil polynomial")
	}
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() {
		return p, nil
	}
	monic, _, err := PolyMonic(p)
	if err != nil {
		return nil, err
	}
	return normalizePolyOverFieldInput(monic), nil
}

// RdeNormalDenominator implements Bronstein §6.1 (normal denominator step).
//
// Given f,g in k(t), it either proves no solution in k(t), or returns
// (A,B,C,H) such that for any solution y of Dy + f*y = g, q = y*H satisfies:
//
//	A*Dq + B*q = C.
func RdeNormalDenominator(f, g *RationalFunc, D *DiffOperator, fieldVar string) (*RdeNormalDenominatorResult, error) {
	return RdeNormalDenominatorWithField(f, g, D, fieldVar, nil)
}

// rdeNDReduce reduces p modulo the algebraic-constant relations of field (identity when field is
// nil or has none). review 2026-10-29: reduce modulo the algebraic-constant relation; unreduced
// residuals produced a false NoSolution.
func rdeNDReduce(p *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	return noCancelReduce(p, field)
}

// rdeNDGCD is the monic gcd in K[t], K carrying the algebraic constants of field.
func rdeNDGCD(a, b *PolyOverField, field *DifferentialField) (*PolyOverField, error) {
	if noCancelAlgebraic(field) {
		return PolyGCDModuloField(a, b, field)
	}
	return PolyGCD(a, b)
}

// rdeNDDivide is Euclidean division in K[t], K carrying the algebraic constants of field.
func rdeNDDivide(a, b *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField, error) {
	if noCancelAlgebraic(field) {
		return PolyDivideModuloField(a, b, field)
	}
	return PolyDivide(a, b)
}

// RdeNormalDenominatorWithField is RdeNormalDenominator over a coefficient field that may carry
// algebraic constants (c^2 = 2): gcds and divisions are taken in K[t] (PolyGCDModuloField,
// PolyDivideModuloField), the derivatives and products are reduced modulo the relations, and
// b and c are reduced before they are returned. With field == nil (or no algebraic constants)
// it is RdeNormalDenominator unchanged.
//
// Residual gap: SplitFactor (splitfactor.go) has no field-aware variant (its Squarefree and gcd
// are plain). The denominators are reduced modulo the relations before the split, so a factor
// that is a repeated or special factor only modulo the relation, and is not visible after that
// reduction, is still classified by plain arithmetic. The repeated-factor case does not matter
// here (e_n, d_n keep every factor either way, and the gcds below are field-aware); the
// special-versus-normal classification is the part that would need a field-aware SplitFactor.
func RdeNormalDenominatorWithField(f, g *RationalFunc, D *DiffOperator, fieldVar string, field *DifferentialField) (*RdeNormalDenominatorResult, error) {
	if D == nil {
		return nil, fmt.Errorf("RdeNormalDenominator: DiffOperator must not be nil")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("RdeNormalDenominator: fieldVar must not be empty")
	}

	if f == nil {
		f = rationalZero
	}
	if g == nil {
		g = rationalZero
	}

	k, err := newRDEPolyArith(D, field, fieldVar, f, g)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	// The box reads the denominators of f and g, so both must be in lowest terms over k.
	if f, err = k.lowestTerms(f, fieldVar); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	if g, err = k.lowestTerms(g, fieldVar); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}

	fDen := convertPolyMVToPolyOverField(f.Den, fieldVar)
	gDen := convertPolyMVToPolyOverField(g.Den, fieldVar)
	if fDen == nil || fDen.IsZero() || gDen == nil || gDen.IsZero() {
		return nil, fmt.Errorf("RdeNormalDenominator: zero denominator")
	}
	var rerr error
	if fDen, rerr = k.reduce(fDen); rerr != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", rerr)
	}
	if gDen, rerr = k.reduce(gDen); rerr != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", rerr)
	}

	// (d_n, d_s) <- SplitFactor(denominator(f), D)
	dN, dS, err := k.splitFactor(fDen)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: SplitFactor(denominator(f)) failed: %w", err)
	}
	dN, err = k.monic(dN)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of d_n failed: %w", err)
	}

	// (e_n, e_s) <- SplitFactor(denominator(g), D)
	eN, eS, err := k.splitFactor(gDen)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: SplitFactor(denominator(g)) failed: %w", err)
	}
	eN, err = k.monic(eN)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of e_n failed: %w", err)
	}

	// p <- gcd(d_n, e_n)
	p, err := k.gcd(dN, eN)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: gcd(d_n, e_n) failed: %w", err)
	}
	p, err = k.monic(p)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of p failed: %w", err)
	}

	// h <- gcd(e_n, de_n/dt) / gcd(p, dp/dt)
	eNPrime, err := eN.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: d(e_n)/dt failed: %w", err)
	}
	if eNPrime, err = k.reduce(eNPrime); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	hNum, err := k.gcd(eN, eNPrime)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: gcd(e_n, d(e_n)/dt) failed: %w", err)
	}
	hNum, err = k.monic(hNum)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of h numerator failed: %w", err)
	}

	pPrime, err := p.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: d(p)/dt failed: %w", err)
	}
	if pPrime, err = k.reduce(pPrime); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	hDen, err := k.gcd(p, pPrime)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: gcd(p, d(p)/dt) failed: %w", err)
	}
	hDen, err = k.monic(hDen)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of h denominator failed: %w", err)
	}

	h, rem, err := k.divide(hNum, hDen)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: h division failed: %w", err)
	}
	if rem, err = k.reduce(rem); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	if !rem.IsZero() {
		return nil, fmt.Errorf("RdeNormalDenominator: h division is not exact")
	}
	h, err = k.monic(h)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: monic normalization of h failed: %w", err)
	}

	// If e_n ∤ d_n h^2 then there is no solution in k(t).
	dNh, err := k.reduce(dN.Mul(h))
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	scale, err := rdeNDReduce(dNh.Mul(h), field) // d_n*h^2
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	_, divRem, err := k.divide(scale, eN)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: divisibility test failed: %w", err)
	}
	if divRem, err = k.reduce(divRem); err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	if !divRem.IsZero() {
		if gen := unknownFunctionRelationIn(D, field, f, g, D.VarDeriv[fieldVar]); gen != "" {
			return nil, rdeUndecidedError("RdeNormalDenominator: no solution found, but the relation of the algebraic generator %s is not known", gen)
		}
		return &RdeNormalDenominatorResult{
			NoSolution: true, H: h, DN: dN, DS: dS, EN: eN, ES: eS, P: p,
			Certificate: newNoSolution("RdeNormalDenominator (Bronstein p.185)", "Corollary 6.1.1(ii), p.185",
				"e_n = %s does not divide d_n*h^2 = %s", certValue(eN), certValue(scale)),
		}, nil
	}

	Dh, err := D.DerivPolyOverField(h)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: D(h) failed: %w", err)
	}

	// return (d_n*h, d_n*h*f - d_n*D(h), d_n*h^2*g, h)
	//
	// Convert with the rational-coefficient-aware helper rather than ToPolyMV: when the
	// coefficient field k is itself a rational-function field (e.g. k = Q(c,d) for a
	// parametric integrand like acot(a*x)/(c+d*x^2)^(3/2)), these polynomials in t can
	// legitimately carry rational-function coefficients with nontrivial denominators.
	// ToPolyMV assumes polynomial coefficients and would panic on them; the multivariate
	// conversion clears the coefficient denominators correctly instead.
	a := dNh
	aRF, err := polyOverFieldToRationalFuncMultivariate(a)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: converting d_n*h failed: %w", err)
	}
	dNDh, err := k.reduce(dN.Mul(Dh))
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
	}
	dNDhRF, err := polyOverFieldToRationalFuncMultivariate(dNDh)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: converting d_n*D(h) failed: %w", err)
	}
	scaleRF, err := polyOverFieldToRationalFuncMultivariate(scale)
	if err != nil {
		return nil, fmt.Errorf("RdeNormalDenominator: converting d_n*h^2 failed: %w", err)
	}

	b := aRF.Mul(f).Sub(dNDhRF).Simplify()
	c := scaleRF.Mul(g).Simplify()
	if k.functions != nil {
		// b and c lie in k<t>: their denominators lose every normal factor only over k.
		if b, err = k.lowestTerms(b, fieldVar); err != nil {
			return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
		}
		if c, err = k.lowestTerms(c, fieldVar); err != nil {
			return nil, fmt.Errorf("RdeNormalDenominator: %w", err)
		}
	} else if noCancelAlgebraic(field) {
		if rb, rerr := ReduceRationalFuncModuloField(b, field); rerr != nil {
			return nil, fmt.Errorf("RdeNormalDenominator: %w", rerr)
		} else if rb != nil {
			b = rb.Simplify()
		}
		if rc, rerr := ReduceRationalFuncModuloField(c, field); rerr != nil {
			return nil, fmt.Errorf("RdeNormalDenominator: %w", rerr)
		} else if rc != nil {
			c = rc.Simplify()
		}
	}

	return &RdeNormalDenominatorResult{
		A:  a,
		B:  b,
		C:  c,
		H:  h,
		DN: dN, DS: dS, EN: eN, ES: eS, P: p,
	}, nil
}
