package algebraic

import (
	"math/big"

	"ferratica/polynomial"
)

// The exact check of a candidate log part against the integrand (Ferratica-6nbz4).

// mixedLogAnswerPointTries bounds the rational points tried for the refutation below; a point is
// unusable when a denominator vanishes there.
const mixedLogAnswerPointTries = 3

// mixedLogTermsAnswer returns g + Σ c_i·log(u_i) as a verified answer when its derivative is f
// exactly: D(g) + Σ c_i·D(u_i)/u_i = f with c_i ∈ Q and u_i ∈ K. K is a field (res certifies F
// irreducible and k(θ) purely transcendental, newMixedResultantInput) and no u_i is zero: it is
// reduced modulo F and has a coefficient that is not the zero fraction. So the identity is
// equivalent to W = 0 for
//
//	W = (f − D(g))·Π_i u_i − Σ_i c_i·D(u_i)·Π_{j≠i} u_j,
//
// which needs no inverse. It is the one exact differentiation of this answer: the check through
// D(u_i)/u_i (verifyMixedCaseResult) inverts each argument, which took 8.6 s after 4.9 s for this
// identity on the generator of a two-residue divisor of a quartic curve. ok = false means "not
// shown"; the caller then computes the remainder in full.
//
// Before the products are formed in K, W is evaluated at a rational point
// (mixedLogIdentityRefutedAtPoint). A nonzero value proves W ≠ 0 and saves the products for an
// answer that has an algebraic part still to come; a zero value proves nothing, and only the
// exact identity accepts.
func mixedLogTermsAnswer(res *mixedCurveResidues, f, g *AlgebraicFunction, terms []LogTerm, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (*IntegrationResult, bool) {
	if res == nil || f == nil || f.Rep == nil || D == nil || len(terms) == 0 {
		return nil, false
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	left := f
	if g != nil && g.Rep != nil && !polyOverFieldVanishes(g.Rep) {
		dg, err := g.Deriv(D)
		if err != nil || dg == nil || g.Extension != f.Extension || dg.Extension != f.Extension {
			return nil, false
		}
		left = f.Add(dg.Scale(minusOne))
	}
	derivs := make([]*AlgebraicFunction, len(terms))
	for i, term := range terms {
		u := term.Argument
		if term.Coeff == nil || term.CoeffPoly != nil || term.RootCoeffPoly != nil || term.AlgArgument != nil ||
			term.IsArctan || term.IsArcsin || u == nil || u.Rep == nil || u.Extension != f.Extension {
			return nil, false
		}
		// c·log(u) has the derivative c·D(u)/u only for a constant c.
		if _, rational := mxRFRat(term.Coeff); !rational || u.Rep.Degree() >= res.in.n || polyOverFieldVanishes(u.Rep) {
			return nil, false
		}
		du, err := u.Deriv(D)
		if err != nil || du == nil || du.Rep == nil {
			return nil, false
		}
		derivs[i] = du
	}
	if mixedLogIdentityRefutedAtPoint(res.in, left, terms, derivs) {
		return nil, false
	}
	for _, term := range terms {
		left = left.Mul(term.Argument)
	}
	right := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), f.Extension)
	for i, term := range terms {
		part := derivs[i].Scale(term.Coeff)
		for j, other := range terms {
			if j != i {
				part = part.Mul(other.Argument)
			}
		}
		right = right.Add(part)
	}
	if !algebraicFunctionIsZeroInField(left.Add(right.Scale(minusOne)), field) {
		return nil, false
	}
	return &IntegrationResult{RationalPart: g, LogTerms: terms, IsElementary: true, VerifiedExactly: true, verifiedInCore: true}, true
}

// mixedLogIdentityRefutedAtPoint reports that W = left·Π u_i − Σ c_i·derivs[i]·Π_{j≠i} u_j is NOT
// zero in K, by its value at a rational point. false means "not refuted", never "zero".
//
// WHY THIS IS A PROOF. Let S be the ring of the fractions in the generators of k and θ whose
// denominator does not vanish at the point. Evaluation S → Q is a ring homomorphism, F is monic
// in y with coefficients in S, so it extends to S[y]/(F) → Q[y]/(F̄); and S[y]/(F) embeds in K,
// because division by the monic F stays in S[y]. With the coefficients of left, the u_i and the
// derivatives all in S, the value computed below is the image of W, and the image of 0 is 0.
func mixedLogIdentityRefutedAtPoint(in *mixedResultantInput, left *AlgebraicFunction, terms []LogTerm, derivs []*AlgebraicFunction) bool {
	n := in.n
	curve := coeffsFromPoly(in.F, n+1)
	elems := []*AlgebraicFunction{left}
	for i, term := range terms {
		elems = append(elems, term.Argument, derivs[i])
	}
	rows := [][]*polynomial.RationalFunc{curve}
	for _, e := range elems {
		if e == nil || e.Rep == nil || e.Rep.Degree() >= n {
			return false
		}
		rows = append(rows, coeffsFromPoly(e.Rep, n))
	}
	vars := mgkVariables(rows)
	for shift := 0; shift < mixedLogAnswerPointTries; shift++ {
		values, ok := mgkEvaluateRational(rows, n+1, mxRationalPoint(vars, shift))
		if !ok {
			continue
		}
		modulus := values[0]
		if modulus[n].Cmp(big.NewRat(1, 1)) != 0 {
			return false
		}
		// The first usable point decides: values[1] is left, values[2i+2] is u_i and
		// values[2i+3] its derivative, each of degree below n.
		w := values[1][:n]
		for i := range terms {
			w = mlaMulMod(w, values[2*i+2][:n], modulus)
		}
		for i, term := range terms {
			c, _ := mxRFRat(term.Coeff)
			part := make([]*big.Rat, n)
			for d := range part {
				part[d] = new(big.Rat).Mul(c, values[2*i+3][d])
			}
			for j := range terms {
				if j != i {
					part = mlaMulMod(part, values[2*j+2][:n], modulus)
				}
			}
			for d := range w {
				w[d] = new(big.Rat).Sub(w[d], part[d])
			}
		}
		for _, c := range w {
			if c.Sign() != 0 {
				return true
			}
		}
		return false
	}
	return false
}

// mlaMulMod is a·b in Q[y]/(modulus), modulus monic of degree n = len(a) = len(b).
func mlaMulMod(a, b, modulus []*big.Rat) []*big.Rat {
	n := len(a)
	prod := make([]*big.Rat, 2*n-1)
	for d := range prod {
		prod[d] = new(big.Rat)
	}
	t := new(big.Rat)
	for i, x := range a {
		if x.Sign() == 0 {
			continue
		}
		for j, y := range b {
			prod[i+j].Add(prod[i+j], t.Mul(x, y))
		}
	}
	for d := 2*n - 2; d >= n; d-- {
		lead := prod[d]
		if lead.Sign() == 0 {
			continue
		}
		for j := 0; j < n; j++ {
			prod[d-n+j].Sub(prod[d-n+j], t.Mul(lead, modulus[j]))
		}
	}
	return prod[:n]
}
