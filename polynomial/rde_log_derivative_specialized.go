package polynomial

// The residue refutation of a logarithmic derivative at rational points of the parameters
// (Ferratica-mjw0q).
//
// residuesRefuteLogDerivative proves f != sum m_i*eta_i + Dz/z (m_i in Z, z in k*) from the Rothstein-Trager
// polynomial chi(z) = resultant_t(B, A*d - z*N) (DB = N/d, B the part of den(f) coprime to the den(eta_i)): when
// deg_z chi = deg_t B, the roots of the monic chi are the residues of f at the roots of B, which such an f would
// have in Z (Bronstein, Symbolic Integration I, Theorem 4.4.3 and the residue of Dz/z at a normal place), so the
// monic chi would lie in Z[z]. Over Q(i)(c, d, m, n)(w) the symbolic resultant of degree 7 exceeded its work
// limit on the RUBI row (a+i*a*tan(e+f*x))^m*(c+d*tan(e+f*x))^n; the question stayed undecided and the driver
// ran the historic search for 80 s.
//
// The test survives specialization. Let sigma substitute rational numbers for the transcendental variables
// (algebraically independent over Q(alpha)) with deg_t sigma(B) = deg_t B. For B of leading coefficient l,
// resultant_t(sigma B, sigma S) = sigma(l)^(deg sigma S - deg S) * sigma(chi) (the roots of sigma B are the images of
// the roots of B), a nonzero constant times sigma(chi). If moreover the computed resultant has z-degree deg_t B,
// then sigma does not kill the leading coefficient of chi and its monic form is sigma(monic chi). A monic chi in
// Z[z] is fixed by sigma. Hence each of these refutes:
//
//   - at one admissible point, a coefficient of the monic resultant is not a rational integer;
//   - two admissible points give different monic resultants.
//
// Nothing else is concluded: a run that refutes nothing leaves the symbolic test to run as before.

import (
	"math/big"
	"sort"
)

// rdeLogDerivativeSpecializations bounds the admissible points the specialized refutation compares.
const rdeLogDerivativeSpecializations = 3

// residuesRefuteBySpecialization reports a PROOF that the residues of f at the roots of B are not all rational
// integers, from chi(z) = resultant_t(B, S0 - z*S1) at rational points (S0 = A*d, S1 = N; see the file comment).
// false decides nothing.
func (k *rdeCoeffField) residuesRefuteBySpecialization(B, S0, S1 *PolyOverField) bool {
	B, S0, S1 = normalizePolyOverFieldInput(B), normalizePolyOverFieldInput(S0), normalizePolyOverFieldInput(S1)
	degB := B.Degree()
	if degB < 1 {
		return false
	}
	vars, alpha, ok := k.specializationVariables(B, S0, S1)
	if !ok {
		return false
	}
	var fld *DifferentialField
	if alpha != "" {
		if fld = rdeSingleConstantField(k.algebraicField(), alpha); fld == nil {
			return false
		}
	}
	primes := rtSpecializationPrimes(8*len(vars) + 8)
	var previous []*big.Rat
	admissible := 0
	for attempt := 0; attempt < 8 && admissible < rdeLogDerivativeSpecializations; attempt++ {
		subs := map[string]*RationalFunc{}
		for i, v := range vars {
			subs[v] = NewRationalConst(big.NewRat(int64(primes[i+attempt*len(vars)]+attempt), 1))
		}
		sB, sS0, sS1, okS := rdeSpecializeAll(subs, B, S0, S1)
		if !okS {
			continue
		}
		if fld != nil {
			if sB, okS = rdeCanonicalPoly(sB, fld); !okS {
				continue
			}
		}
		if sB.Degree() != degB {
			continue
		}
		coords, okC := rdeZResultantCoords(sB, sS0, sS1, alpha, fld)
		if !okC || rdeZDegree(coords) != degB {
			continue
		}
		monic, integral := rdeMonicRationalCoefficients(coords, degB)
		if !integral {
			return true
		}
		if previous != nil && !rdeSameRats(previous, monic) {
			return true
		}
		previous = monic
		admissible++
		if len(vars) == 0 {
			break // nothing is specialized: every point is the same
		}
	}
	return false
}

// specializationVariables sorts the variables of the coefficients of ps into the transcendental ones (to be
// specialized) and at most one algebraic constant alpha; ok = false for anything else.
func (k *rdeCoeffField) specializationVariables(ps ...*PolyOverField) (vars []string, alpha string, ok bool) {
	fld := k.algebraicField()
	seen := map[string]bool{}
	for _, p := range ps {
		coeffs := []*RationalFunc{p.Const}
		for term := p.Head; term != nil; term = term.Next {
			coeffs = append(coeffs, term.Coeff)
		}
		for _, c := range coeffs {
			if c == nil {
				continue
			}
			for _, v := range rdeSortedVariables(c) {
				if seen[v] {
					continue
				}
				seen[v] = true
				switch {
				case k.varIsTranscendental(v):
					vars = append(vars, v)
				case fld != nil && fld.GetAlgebraicConstant(v) != nil && (alpha == "" || alpha == v):
					alpha = v
				default:
					return nil, "", false
				}
			}
		}
	}
	sort.Strings(vars)
	return vars, alpha, true
}

// rdeSpecializeAll substitutes subs into the coefficients of every polynomial; ok = false when a substitution
// fails (a denominator vanishes).
func rdeSpecializeAll(subs map[string]*RationalFunc, ps ...*PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField, bool) {
	out := make([]*PolyOverField, len(ps))
	for i, p := range ps {
		if len(subs) == 0 {
			out[i] = p
			continue
		}
		s, err := substituteInPolyOverFieldCoeffs(p, subs)
		if err != nil || s == nil {
			return nil, nil, nil, false
		}
		out[i] = normalizePolyOverFieldInput(s)
	}
	return out[0], out[1], out[2], true
}

// rdeMonicRationalCoefficients reads the monic form of r(z) = sum_j coords[j](z)*alpha^j (degree deg): it returns
// the rational coefficients q_e = c_e/lc (e < deg) and integral = true when every one is a rational integer. A
// coefficient c_e/lc outside Q (c_e not a rational multiple of lc in the power basis) or a non-integer q_e gives
// integral = false.
func rdeMonicRationalCoefficients(coords [][]*big.Rat, deg int) ([]*big.Rat, bool) {
	lead := -1
	for j, c := range coords {
		if c[deg].Sign() != 0 {
			lead = j
			break
		}
	}
	if lead < 0 {
		return nil, false
	}
	lc := coords[lead][deg]
	out := make([]*big.Rat, deg)
	for e := 0; e < deg; e++ {
		q := new(big.Rat).Quo(coords[lead][e], lc)
		for _, c := range coords {
			if new(big.Rat).Mul(q, c[deg]).Cmp(c[e]) != 0 {
				return nil, false // c_e is not a rational multiple of lc
			}
		}
		if !q.IsInt() {
			return nil, false
		}
		out[e] = q
	}
	return out, true
}

func rdeSameRats(a, b []*big.Rat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}
