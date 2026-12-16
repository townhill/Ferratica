package polynomial

import (
	"fmt"
	"math/big"
	"os"
)

// Power descent of the residue reduction.
//
// Let t be a hyperexponential monomial over k, Dt = η·t with η ∈ k, and let the simple fraction
// a/d ∈ k(t) (deg a < deg d, d squarefree, gcd(a, d) = 1) have a, d ∈ k[t^n] for some n ≥ 2. Then
// θ = t^n is again a hyperexponential monomial over k, Dθ = nη·θ, and k(θ) is a differential
// subfield of k(t) that contains a/d. Write a = A(θ) and d = Δ(θ), and let D_θ be the derivation
// of k(θ).
//
// Residues. Dd = D(Δ(t^n)) = (D_θ Δ)(t^n) by the chain rule, so a − zDd = (A − zD_θΔ)(t^n). By
// Theorem 1.4.1 (p.19, the resultant as a product over roots) every root β of Δ gives the n roots
// ζ^j β^{1/n} of Δ(t^n), at which (A − zD_θΔ)(t^n) takes the value (A − zD_θΔ)(β) n times, and the
// leading coefficient of Δ(t^n) is raised to n·deg(A − zD_θΔ), hence
//
//	resultant_t(d, a − zDd) = resultant_θ(Δ, A − zD_θΔ)^n.
//
// Both Rothstein-Trager resultants have the same roots, the residues (Theorem 5.6.1, p.149), and
// their splitting factorizations w.r.t. κ_D satisfy r_n = (r_n^θ)^n, so r_n ∈ k iff r_n^θ ∈ k: the
// residue criterion of Theorem 5.6.1(ii) returns the same verdict over both fields.
//
// Log arguments. For a residue α, gcd_t(d, a − αDd) = gcd_θ(Δ, A − αD_θΔ)(t^n), because the
// Euclidean algorithm on two polynomials in t^n never leaves k(α)[t^n]. The Lazard-Rioboo-Trager
// arguments S_i(α, θ) (Theorem 2.5.1, p.49) are those gcds up to a unit of k(α), and a constant
// factor does not change the derivative of a logarithm (p.51), so the sum (5.8) on p.149 over k(t)
// is the sum over k(θ) with θ replaced by t^n, term by term.
//
// Why descend. Over k(t) every pseudo-remainder of two polynomials in t^n is again a polynomial
// in t^n, so the subresultant PRS drops its degree by n at EVERY step. Such an abnormal PRS powers
// its leading coefficients at each step (β_i = −r_{i−1}γ_i^{δ_i}, p.23) and its resultant needs the
// Theorem 1.5.3 correction τ_k (SubResultant, p.24). On 1/(a+b*sinh(x)^8) over Q(a,b) the
// denominator has degree 16, the PRS degrees are 16, 16, 14, ..., 2, 0, the integral-domain PRS
// tripped its coefficient-growth guard, and with the guards lifted the correction alone took 48 s
// of a 52 s residue reduction. Over k(θ) the same reduction is a normal PRS of degree 8 with no
// correction. The mathematics is unchanged: it is ResidueReduce (p.153) run in the differential
// subfield that contains the integrand.
//
// The descent applies only to hyperexponential t. For a primitive t (Dt = η ∈ k) D(t^n) =
// nηt^{n−1} ∉ k(t^n), and for a hypertangent t (Dt = η(1+t²)) D(t^n) = nηt^{n−1}(1+t²) ∉ k(t^n), so
// k(t^n) is not a differential subfield there (ResidueReduceHypertangent is separate anyway).

// residuePowerDescentDisabled switches the descent off. It exists for tests that compare the
// descended and the direct computation of the same log part.
var residuePowerDescentDisabled = false

// residueReduceByPowerDescent runs ResidueReduce over k(t^n) when the simple fraction a/den lies
// in that differential subfield, and maps the log arguments back to k(t). applied is false when
// the descent does not apply (t is not hyperexponential under D, or the exponents of a and den
// have gcd 1); the caller then continues over k(t). When it applies, the result is the result of
// ResidueReduce over k(t), and an error from the inner reduction is returned as such.
func residueReduceByPowerDescent(
	a, den *PolyOverField,
	D *DiffOperator,
	field *DifferentialField,
	step *DerivationStep,
	tracer Tracer,
	tracers []Tracer,
) (parts []LogPart, elementary bool, applied bool, err error) {
	if residuePowerDescentDisabled || D == nil {
		return nil, false, false, nil
	}
	den = normalizePolyOverFieldInput(den)
	a = normalizePolyOverFieldInput(a)
	t := den.Var
	if t == "" || (a.Var != "" && a.Var != t) {
		return nil, false, false, nil
	}
	eta, ok := hyperexponentialRatio(D, t)
	if !ok {
		return nil, false, false, nil
	}
	n := polyOverFieldExponentGCD(a, polyOverFieldExponentGCD(den, 0))
	if n < 2 {
		return nil, false, false, nil
	}

	denTheta, err := polyOverFieldScaleExponents(den, 1, n)
	if err != nil {
		return nil, false, true, fmt.Errorf("ResidueReduce: power descent of the denominator: %w", err)
	}
	aTheta, err := polyOverFieldScaleExponents(a, 1, n)
	if err != nil {
		return nil, false, true, fmt.Errorf("ResidueReduce: power descent of the numerator: %w", err)
	}
	// D_θ on k(θ): the same derivation on k, and Dθ = nη·θ. θ keeps the name t, so every
	// polynomial in θ is a PolyOverField in t whose exponents are the θ-exponents.
	DTheta := D.Clone()
	DTheta.VarDeriv[t] = D.VarDeriv[t].Mul(NewRationalConst(big.NewRat(int64(n), 1)))
	if os.Getenv("BL_RESIDUE_DESCENT_LOG") != "" {
		// Calibration line for corpus screens: which integrands take the descent, and how far.
		fmt.Fprintf(os.Stderr, "[residue-descent] %s^%d deg=%d\n", t, n, den.Degree())
	}

	tracer.AddStep("Power Descent",
		fmt.Sprintf("a and d are polynomials in %s^%d; the residues are computed over k(%s^%d), "+
			"a hyperexponential monomial with D(%s^%d) = %d*(%s)*%s^%d, and the log arguments are "+
			"mapped back by %s -> %s^%d (resultant_t = resultant_theta^%d by Thm 1.4.1, p.19)",
			t, n, t, n, t, n, n, eta.String(), t, n, t, t, n, n),
		fmt.Sprintf("Δ = %s, A = %s", denTheta, aTheta))
	if step != nil {
		step.AddWork(fmt.Sprintf("A and D are polynomials in θ = %s^%d", t, n),
			fmt.Sprintf("Dθ = %d*(%s)*θ, Δ(θ) = %s, A(θ) = %s", n, eta.String(), denTheta, aTheta))
		step.Deviation = fmt.Sprintf("the integrand lies in the differential subfield k(%s^%d), so the "+
			"box is run there: resultant_%s(D, A - z*D(D)) = resultant_θ(Δ, A - z*D(Δ))^%d (Thm 1.4.1, "+
			"p.19) has the same roots, and the log arguments are the subfield's with θ = %s^%d", t, n, t, n, t, n)
	}

	innerParts, elementary, err := ResidueReduceWithField(aTheta, denTheta, DTheta, field, tracers...)
	if err != nil {
		return nil, false, true, fmt.Errorf("ResidueReduce: over k(%s^%d): %w", t, n, err)
	}
	parts = make([]LogPart, 0, len(innerParts))
	for _, lp := range innerParts {
		arg := normalizePolyOverFieldInput(lp.ArgPoly)
		if arg.Var != "" && arg.Var != t {
			return nil, false, true, fmt.Errorf(
				"ResidueReduce: power descent returned a log argument in %q, not in %q", arg.Var, t)
		}
		lifted, err := polyOverFieldScaleExponents(arg, n, 1)
		if err != nil {
			return nil, false, true, fmt.Errorf("ResidueReduce: power descent of a log argument: %w", err)
		}
		lp.ArgPoly = lifted
		parts = append(parts, lp)
	}
	return parts, elementary, true, nil
}

// hyperexponentialRatio returns η when D(t) = η·t with η ∈ k free of t (t is a hyperexponential
// monomial under D), and ok = false otherwise.
func hyperexponentialRatio(D *DiffOperator, t string) (eta *RationalFunc, ok bool) {
	if D == nil || D.VarDeriv == nil || t == "" {
		return nil, false
	}
	dt, found := D.VarDeriv[t]
	if !found || dt == nil || dt.IsZero() || dt.Num == nil || dt.Den == nil {
		return nil, false
	}
	if polyMVDependsOnVar(dt.Den, t) {
		return nil, false
	}
	quotient, err := PolyMVExactDiv(dt.Num, newPolyVarExp(t, 1))
	if err != nil || quotient == nil || quotient.IsZero() || polyMVDependsOnVar(quotient, t) {
		return nil, false
	}
	return NewRationalFunc(quotient, dt.Den), true
}

// polyOverFieldExponentGCD folds the exponents of the nonzero positive-degree terms of p into the
// running gcd g (gcd(0, e) = e, so g = 0 starts the fold).
func polyOverFieldExponentGCD(p *PolyOverField, g int) int {
	if p == nil {
		return g
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		g = gcdInt(g, term.Exp)
	}
	return g
}

// polyOverFieldScaleExponents returns p with every exponent e replaced by e/div*mul, keeping the
// coefficients and the term order. div must divide every exponent (div = 1 lifts, mul = 1
// descends); an exponent that div does not divide is an error.
func polyOverFieldScaleExponents(p *PolyOverField, mul, div int) (*PolyOverField, error) {
	if mul < 1 || div < 1 {
		return nil, fmt.Errorf("polyOverFieldScaleExponents: factors %d/%d are not positive", mul, div)
	}
	p = normalizePolyOverFieldInput(p)
	if p.IsZero() || p.Head == nil {
		return p, nil
	}
	out := &PolyOverField{Var: p.Var, Const: p.Const}
	var last *TermOverField
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp%div != 0 {
			return nil, fmt.Errorf("polyOverFieldScaleExponents: exponent %d of %s is not a multiple of %d",
				term.Exp, p.Var, div)
		}
		next := &TermOverField{Coeff: term.Coeff, Exp: term.Exp / div * mul}
		if last == nil {
			out.Head = next
		} else {
			last.Next = next
		}
		last = next
	}
	return out, nil
}
