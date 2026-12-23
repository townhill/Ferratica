package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/polynomial"
)

// Certificates about a general curve F(θ, y) = 0 over k(θ) in the mixed case
// (Ferratica-6nbz4): F ∈ k[θ][y] monic in y of degree n ≥ 2, not a binomial y^n − g.
// Example: sqrt(x + sqrt(x + log x)) gives F = y^4 − 2x·y^2 + x^2 − x − θ.
//
// Both certificates PROVE what they say or return nothing. A missing certificate is a decline
// by the caller, never a statement that F is reducible.

// mixedCurveInfinityNewton reports whether the Newton polygon of F at θ = ∞ is a single edge of
// slope d_0/n with gcd(d_0, n) = 1, and returns d_0 = deg_θ(a_0). With F = y^n + Σ_{j<n} a_j·y^j
// and d_j = deg_θ(a_j) the condition is
//
//	d_0 ≥ 1,   gcd(d_0, n) = 1,   n·d_j ≤ d_0·(n − j) for 0 < j < n.
//
// It proves that F is irreducible over k(θ) and that θ = ∞ is totally ramified: exactly one place
// p_∞ of K = k(θ)[y]/(F) lies over it, of degree 1 over k, with e = n, v(θ) = −n and v(y) = −d_0.
//
// PROOF. For d_j ≤ 0 (0 < j < n) this is Stichtenoth, Algebraic Function Fields and Codes, 2nd
// ed., Prop 3.1.15 case (2), printed p.76. The same argument (its (3.8)-(3.9), the strict
// triangle inequality) gives the general statement. Let y be a root of F in any field K_1 =
// k(θ)[y]/(G), G an irreducible monic factor of F of degree m, let p be a place of K_1 over
// θ = ∞ with ramification index e ≤ m, and ν = v_p(y). Then v_p(a_j) = −e·d_j ≥ −e·d_0·(n−j)/n
// and v_p(a_0) = −e·d_0 < 0. In y^n + Σ_{0<j<n} a_j·y^j + a_0 = 0 the least valuation must occur
// twice. If ν ≥ 0, or if n·ν > −e·d_0, every term but a_0 has valuation > −e·d_0. If
// n·ν < −e·d_0, every term but y^n has valuation > n·ν. So n·ν = −e·d_0, and gcd(n, d_0) = 1
// gives n | e ≤ m ≤ n. Hence m = n (F is irreducible) and e = n, and Σ e_p·f_p = n (Stichtenoth
// Thm 3.1.11, p.74) leaves one place with f = 1.
func mixedCurveInfinityNewton(F *polynomial.PolyOverField, theta, y string) (int, bool) {
	if F == nil || F.Var != y || F.Degree() < 2 || !F.LeadingCoeff().Simplify().IsOne() {
		return 0, false
	}
	n := F.Degree()
	cs := coeffsFromPoly(F, n)
	degree := func(c *polynomial.RationalFunc) (deg int, zero, ok bool) {
		if c == nil || c.Simplify().IsZero() {
			return 0, true, true
		}
		p, ok := rationalFuncAsPolyInVar(c, theta, y)
		if !ok || p.IsZero() {
			return 0, false, false
		}
		return max(p.Degree(), 0), false, true
	}
	d0, zero, ok := degree(cs[0])
	if !ok || zero || d0 < 1 || gcdInt(d0, n) != 1 {
		return 0, false
	}
	for j := 1; j < n; j++ {
		dj, zero, ok := degree(cs[j])
		if !ok {
			return 0, false
		}
		if !zero && n*dj > d0*(n-j) {
			return 0, false
		}
	}
	return d0, true
}

// mixedCurveSpecializationAttempts caps the rational points tried by the specialization
// certificate. It is a search budget for a sufficient condition (CLAUDE.md §7): past it the
// caller has no certificate and declines.
const mixedCurveSpecializationAttempts = 36

// mixedCurveIrreducibilityCertificate returns a description of a PROOF that the monic
// F ∈ k[θ][y] is irreducible over k(θ), k = Q(lowerVars) purely transcendental, or "" when it
// has none. It tries, in order:
//
//  1. the Newton polygon at θ = ∞ (mixedCurveInfinityNewton), valid over any k;
//  2. a rational specialization. Let R be the local ring of Q[lowerVars, θ] at a rational point
//     where no coefficient denominator of F vanishes. R is a regular local ring, hence
//     integrally closed, with fraction field k(θ), and F ∈ R[y] is monic. A factorization
//     F = G·H over k(θ) into monic factors has coefficients integral over R (they are symmetric
//     functions of roots of F), so in R, and reduces to a factorization of the image of F over
//     the residue field Q. So one image that is CERTIFIED irreducible over Q
//     (polyOverFieldIrreducibleOverQ: certified-complete factorization) proves F irreducible.
//     This is the argument of (*mrCurve).certifyField for any number of generators of k;
//  3. (*mrCurve).certifyField itself, whose Kronecker encoding also covers curves over Q(x)
//     with no irreducible rational image among the points tried.
func mixedCurveIrreducibilityCertificate(F *polynomial.PolyOverField, theta, y string, lowerVars []string,
	ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) string {
	if d0, ok := mixedCurveInfinityNewton(F, theta, y); ok {
		return fmt.Sprintf("Newton polygon at %s = ∞: one edge of slope %d/%d in lowest terms "+
			"(Stichtenoth Prop 3.1.15, p.76)", theta, d0, F.Degree())
	}
	if how := mixedCurveIrreducibleBySpecialization(F, theta, y, lowerVars); how != "" {
		return how
	}
	if cv, ok := mrCurveBase(ext, D, field); ok && cv.certifyField(F) {
		return "certified factorization of the Kronecker image over Q(" + field.BaseVar + ")"
	}
	return ""
}

func mixedCurveIrreducibleBySpecialization(F *polynomial.PolyOverField, theta, y string, lowerVars []string) string {
	if F == nil || F.Var != y || F.Degree() < 2 || !F.LeadingCoeff().Simplify().IsOne() {
		return ""
	}
	n := F.Degree()
	cs := coeffsFromPoly(F, n)
	vars := append([]string(nil), lowerVars...)
	sort.Strings(vars)
	cands := mxSpecializationCandidates
	attempts := 0
	for shift := 0; shift < len(cands); shift++ {
		for _, tv := range cands {
			if attempts++; attempts > mixedCurveSpecializationAttempts {
				return ""
			}
			assign := map[string]*big.Rat{theta: big.NewRat(tv, 1)}
			for j, v := range vars {
				assign[v] = big.NewRat(cands[(shift+j)%len(cands)], 1)
			}
			image := polynomial.NewPolyOverFieldMonomial(y, polynomial.NewRationalOne(), n)
			defined := true
			for j, c := range cs {
				val, why := parametricEvalRationalFunc(c, assign)
				if why != "" {
					defined = false
					break
				}
				if val.Sign() == 0 {
					continue
				}
				if j == 0 {
					image = image.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(val)))
				} else {
					image = image.Add(polynomial.NewPolyOverFieldMonomial(y, polynomial.NewRationalConst(val), j))
				}
			}
			if defined && polyOverFieldIrreducibleOverQ(image) {
				return "the image at " + mixedCurvePointText(assign) + " is certified irreducible over Q " +
					"(F is monic over the regular local ring of that point)"
			}
		}
	}
	return ""
}

func mixedCurvePointText(assign map[string]*big.Rat) string {
	names := make([]string, 0, len(assign))
	for v := range assign {
		names = append(names, v)
	}
	sort.Strings(names)
	parts := make([]string, len(names))
	for i, v := range names {
		parts[i] = v + " = " + assign[v].RatString()
	}
	return strings.Join(parts, ", ")
}
