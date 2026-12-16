package polynomial

import (
	"fmt"
	"math/big"
	"sort"
)

// The square search of Singer-Saunders-Caviness Proposition 6.2, p. 982.
//
// Source images: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_16.png and _Page_17.png = journal
// pp. 981-982.
//
//	PROPOSITION 6.2. Let P in K(x_1, ..., x_n) with P not in K. Then there exist only a finite
//	number of values alpha in Ktilde such that P + alpha = Q^2 for some Q in K(x_1, ..., x_n).
//	Furthermore, if K is computable, we can find these alpha.
//
// WHERE IT IS CALLED FROM. Section 7, p. 983, takes K = E_{s-2} and the variables x_1, ..., x_n
// to be the LEVEL-(s-1) generators, with
//
//	P = n_s1 u_s1 + ... + n_sm_s u_sm_s   in E_{s-1} but not in E_{s-2},
//	alpha = sum_{i<s} n_ij u_ij + c       in E_{s-2}.
//
// So alpha is an arbitrary element of K, not a constant of the differential field. It shifts
// only the part of P of theta-degree zero, which is what makes the search tractable.
//
// THE POLYNOMIAL CASE IS DECIDED EXACTLY, AND alpha IS UNIQUE. Suppose Q_1^2 = P + a_1 and
// Q_2^2 = P + a_2 with P in K[vars] and P not in K. Then (Q_1 - Q_2)(Q_1 + Q_2) = a_1 - a_2 is
// an element of K. If a_1 = a_2 the product is zero, so Q_2 = +/- Q_1. If a_1 != a_2 the product
// is a nonzero element of K, so both factors are units in K[vars], hence lie in K, hence
// Q_1 = ((Q_1 - Q_2) + (Q_1 + Q_2))/2 lies in K -- and then P = Q_1^2 - a_1 lies in K,
// contradicting the hypothesis. So there is at most one alpha, and it is COMPUTED rather than
// searched for: run the square-root iteration graded by theta-degree and stop when the remainder
// has theta-degree zero. That remainder, negated, is alpha.
//
// UNIQUENESS FAILS ONCE DENOMINATORS APPEAR, which is why Proposition 6.2 says "finite" and not
// "one". Counterexample, with a single variable x over K = Q:
//
//	P = (x^2+1)^2/x^2 - a,   P + a = ((x^2+1)/x)^2   and   P + (a-4) = ((x^2-1)/x)^2,
//
// since (x^2+1)^2 - 4x^2 = (x^2-1)^2. Two distinct shifts for one P. SquareShifts therefore
// refuses to answer for a P whose denominator involves the variables, rather than returning the
// single shift the polynomial argument would give. See ErrSquareShiftRationalCase.

// SquareShift is one solution of P + alpha = Q^2.
type SquareShift struct {
	// Alpha is the shift, an element of K.
	Alpha *RationalFunc
	// Root is Q. The opposite root -Q gives the same Alpha and is not listed separately.
	Root *RationalFunc
}

// ErrSquareShiftRationalCase reports that P has the search variables in its denominator, the
// case in which Proposition 6.2's solution set can have more than one element.
//
// DOCUMENTED INCOMPLETENESS (CLAUDE.md section 7). The reduction is known and is the paper's
// own (p. 982): writing P = A/B in lowest terms and Q = S/T in lowest terms, the identity
// (A + alpha B)/B = S^2/T^2 with gcd(A + alpha B, B) = gcd(A, B) = 1 forces
//
//	B = c T^2   and   A + alpha B = c S^2   for a single constant c,
//
// so B must be a square up to a constant -- testable once, independently of alpha -- and the
// remainder is S^2 - alpha T^2 = A/c, which is Lemma 6.1's shape. When deg A > deg T^2 the top
// of S is fixed by A alone and alpha satisfies a univariate polynomial whose roots finish the
// job; when deg A <= deg T^2 one writes S = sqrt(alpha) T + R with deg R < deg T and must solve
// A/c = 2 sqrt(alpha) T R + R^2, which needs multivariate elimination the repository does not
// have (only FactorUnivariateQ and FactorBivariateQ).
//
// Returning this error rather than a possibly incomplete list is the safety-critical choice: a
// decision procedure that silently dropped a shift would report erf-non-elementary on a case it
// never decided.
type ErrSquareShiftRationalCase struct {
	// Element is the P that could not be handled.
	Element string
	// Vars are the search variables occurring in its denominator.
	Vars []string
}

func (e *ErrSquareShiftRationalCase) Error() string {
	return fmt.Sprintf(
		"square shift search for %s: the search variables %v occur in the denominator; "+
			"Proposition 6.2's solution set can then have more than one element and the remaining "+
			"sub-case needs multivariate elimination, so no answer is reported rather than a partial one",
		e.Element, e.Vars)
}

// sscThetaPoly represents an element of K[theta_1, ..., theta_m] as a map from theta-monomial to
// its coefficient in K. K itself is whatever field the remaining variables generate.
type sscThetaPoly struct {
	vars  map[string]bool
	terms map[string]*RationalFunc
}

func newSSCThetaPoly(vars map[string]bool) *sscThetaPoly {
	return &sscThetaPoly{vars: vars, terms: make(map[string]*RationalFunc)}
}

// asThetaPoly rewrites r as a polynomial in vars with coefficients in K, or reports that its
// denominator involves those variables.
func asThetaPoly(r *RationalFunc, vars map[string]bool) (*sscThetaPoly, error) {
	if r == nil {
		return nil, fmt.Errorf("asThetaPoly: nil element")
	}
	r = r.Simplify()
	out := newSSCThetaPoly(vars)
	if r.IsZero() {
		return out, nil
	}
	if r.Num == nil || r.Den == nil || r.Den.IsZero() {
		return nil, fmt.Errorf("asThetaPoly: malformed rational function")
	}

	var offending []string
	for v := range vars {
		if polyMVDependsOnVar(r.Den, v) {
			offending = append(offending, v)
		}
	}
	if len(offending) > 0 {
		sort.Strings(offending)
		return nil, &ErrSquareShiftRationalCase{Element: r.String(), Vars: offending}
	}

	// Group the numerator's monomials by their theta-part; the rest of each monomial belongs to
	// the coefficient.
	numerators := make(map[string]*PolyMV)
	for key, coeff := range polyMVToDense(r.Num) {
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		thetaKey, restKey := splitMonomialKey(key, vars)
		piece := monomialKeyToPolyMV(restKey, coeff)
		if existing, ok := numerators[thetaKey]; ok {
			numerators[thetaKey] = existing.Add(piece)
		} else {
			numerators[thetaKey] = piece
		}
	}
	for thetaKey, num := range numerators {
		c := NewRationalFunc(num, r.Den).Simplify()
		if c.IsZero() {
			continue
		}
		out.terms[thetaKey] = c
	}
	return out, nil
}

func (p *sscThetaPoly) isZero() bool { return p == nil || len(p.terms) == 0 }

func (p *sscThetaPoly) clone() *sscThetaPoly {
	out := newSSCThetaPoly(p.vars)
	for k, v := range p.terms {
		out.terms[k] = v
	}
	return out
}

func (p *sscThetaPoly) addTerm(key string, coeff *RationalFunc) {
	if coeff == nil || coeff.IsZero() {
		return
	}
	if existing, ok := p.terms[key]; ok {
		sum := existing.Add(coeff).Simplify()
		if sum.IsZero() {
			delete(p.terms, key)
			return
		}
		p.terms[key] = sum
		return
	}
	p.terms[key] = coeff.Simplify()
}

func (p *sscThetaPoly) sub(q *sscThetaPoly) *sscThetaPoly {
	out := p.clone()
	for k, v := range q.terms {
		out.addTerm(k, rationalZero.Sub(v).Simplify())
	}
	return out
}

func (p *sscThetaPoly) mul(q *sscThetaPoly) *sscThetaPoly {
	out := newSSCThetaPoly(p.vars)
	for ka, va := range p.terms {
		for kb, vb := range q.terms {
			out.addTerm(multiplyMonomialKeys(ka, kb), va.Mul(vb).Simplify())
		}
	}
	return out
}

// thetaDegree is the highest total degree among the theta-monomials present. The zero element
// and any element of K have degree 0.
func (p *sscThetaPoly) thetaDegree() int {
	best := 0
	for k := range p.terms {
		if d := monomialKeyTotalDegree(k); d > best {
			best = d
		}
	}
	return best
}

// leadingKey is the greatest theta-monomial present under graded lex.
func (p *sscThetaPoly) leadingKey() (string, bool) {
	if len(p.terms) == 0 {
		return "", false
	}
	keys := make([]string, 0, len(p.terms))
	for k := range p.terms {
		keys = append(keys, k)
	}
	return sortedMonomialKeysByDegree(keys, nil)[0], true
}

// constantPart is the coefficient of the empty theta-monomial, i.e. the part lying in K.
func (p *sscThetaPoly) constantPart() *RationalFunc {
	if c, ok := p.terms[""]; ok {
		return c
	}
	return rationalZero
}

// hasOnlyConstantTerm reports whether every term has theta-degree zero.
func (p *sscThetaPoly) hasOnlyConstantTerm() bool {
	for k := range p.terms {
		if monomialKeyTotalDegree(k) != 0 {
			return false
		}
	}
	return true
}

func (p *sscThetaPoly) toRationalFunc() *RationalFunc {
	out := rationalZero
	for k, v := range p.terms {
		out = out.Add(v.Mul(monomialKeyToRationalFunc(k)))
	}
	return out.Simplify()
}

// SquareShifts finds every alpha in K with P + alpha = Q^2, where P is regarded as an element of
// K[vars] and K is generated by the remaining variables.
//
// It returns at most one shift, which the uniqueness argument in this file's header proves is
// all there can be for a polynomial P. A P whose denominator involves vars yields
// *ErrSquareShiftRationalCase rather than a partial answer.
//
// P must not lie in K, matching Proposition 6.2's hypothesis.
func SquareShifts(P *RationalFunc, vars []string) ([]SquareShift, error) {
	if P == nil {
		return nil, fmt.Errorf("SquareShifts: nil element")
	}
	varSet := make(map[string]bool, len(vars))
	for _, v := range vars {
		if v != "" {
			varSet[v] = true
		}
	}
	if len(varSet) == 0 {
		return nil, fmt.Errorf("SquareShifts: no search variables given")
	}

	poly, err := asThetaPoly(P, varSet)
	if err != nil {
		return nil, err
	}
	if poly.isZero() || poly.hasOnlyConstantTerm() {
		return nil, fmt.Errorf(
			"SquareShifts: %s lies in K, but Proposition 6.2 requires P not in K", P.Simplify().String())
	}

	// A square has even degree in the search variables.
	if poly.thetaDegree()%2 != 0 {
		return nil, nil
	}

	leadKey, ok := poly.leadingKey()
	if !ok {
		return nil, nil
	}
	halfKey, even := halveMonomialKey(leadKey)
	if !even {
		return nil, nil
	}
	leadCoeff := poly.terms[leadKey]
	rootCoeff, outcome := sqrtRationalFuncExact(leadCoeff)
	switch outcome {
	case sscSqrtOK:
	case sscSqrtNeedsAlgebraicConstant:
		return nil, &ErrNeedsAlgebraicConstant{
			Radicand: leadCoeff.Simplify().String(),
			Context:  "leading coefficient of the square shift search",
		}
	default:
		return nil, nil
	}

	Q := newSSCThetaPoly(varSet)
	Q.addTerm(halfKey, rootCoeff)
	twoLead := rootCoeff.Mul(NewRationalConst(big.NewRat(2, 1))).Simplify()
	if twoLead.IsZero() {
		return nil, nil
	}

	// Each iteration strictly lowers the theta-degree of the remainder, which starts at
	// deg(P); the ceiling turns a broken invariant into a loud failure rather than a spin.
	maxIterations := poly.thetaDegree() + 2
	prevDegree := -1
	for iter := 0; ; iter++ {
		if iter > maxIterations {
			return nil, fmt.Errorf(
				"SquareShifts: square-root iteration for %s failed to terminate within %d steps",
				P.Simplify().String(), maxIterations)
		}
		rem := poly.sub(Q.mul(Q))
		if rem.hasOnlyConstantTerm() {
			// Q^2 = P + alpha, so alpha = Q^2 - P = -(P - Q^2).
			alpha := rationalZero.Sub(rem.constantPart()).Simplify()
			root := Q.toRationalFunc()

			// Verify rather than trust.
			check := root.Mul(root).Sub(P).Sub(alpha).Simplify()
			if !check.IsZero() {
				return nil, fmt.Errorf(
					"SquareShifts: internal: (%s)^2 - (%s) - (%s) = %s, expected 0",
					root.String(), P.Simplify().String(), alpha.String(), check.String())
			}
			return []SquareShift{{Alpha: alpha, Root: root}}, nil
		}

		remLead, ok := rem.leadingKey()
		if !ok {
			return nil, nil
		}
		rdeg := monomialKeyTotalDegree(remLead)
		if prevDegree >= 0 && rdeg >= prevDegree {
			return nil, nil
		}
		prevDegree = rdeg

		quotKey, divisible := divideMonomialKeys(remLead, halfKey)
		if !divisible {
			return nil, nil
		}
		Q.addTerm(quotKey, rem.terms[remLead].Div(twoLead).Simplify())
	}
}
