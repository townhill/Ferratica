package polynomial

import (
	"errors"
	"fmt"
	"sort"
)

// Czichowski's logarithmic part (Bronstein, Symbolic Integration I, §2.6, pp.53-54).
//
// Theorem 2.6.1 (p.53): let D in K[x] be squarefree with deg(D) > 0, gcd(A, D) = 1, and let
// B = {P_1, ..., P_m} be the reduced Gröbner basis of the ideal (D, A - t·D') in K[t, x] for pure
// lex order x > t, sorted by increasing highest term. Then
//
//	(i)   lc_x(pp_x(P_i)) = 1 for 1 <= i <= m,
//	(ii)  content_x(P_{i+1}) divides content_x(P_i) in K[t],
//	(iii) ∫ A/D dx = Σ_{i=1}^{m-1} Σ_{a | Q_i(a)=0} a·log(pp_x(P_{i+1})(a, x)),
//	      Q_i = content_x(P_i)/content_x(P_{i+1}).
//
// The algorithm box IntRationalLogPart (p.54) returns exactly these pairs (Q_i, S_i = pp_x(P_{i+1})).
// Example 2.6.1 (p.54): for (x^4-3x^2+6)/(x^6-5x^4+5x^2+4), B = {4t^2+1, x^3+2tx^2-3x-4t}, so
// Q_1 = 4t^2+1 and S_1 = P_2.
//
// The residue polynomial P_1 alone is NOT enough: the eliminant of the ideal is squarefree, so
// it carries no multiplicities, and the logarithm argument of a residue α is the gcd
// gcd(D, A - α D'), whose degree is NOT the multiplicity of α in P_1 (Ferratica-0y53q.4,
// review finding R2). The log arguments must come from the basis itself, as here.
//
// The theorem is stated over K[x] with D' = dD/dx. czichowskiResidueReduce also accepts the
// monomial extension k(t) of ResidueReduce, where the residues must be constants; it then only
// RETURNS a log part after verifyResidueLogParts has checked it exactly, so the theorem is a
// way of FINDING the S_i, never the certificate for them.

// errCzichowskiDeclined marks a Czichowski computation that did not produce a verified
// logarithmic part. It is a decline, never a proof that the integrand is not elementary.
var errCzichowskiDeclined = errors.New("Czichowski log part declined")

// czichowskiLogTerm is one inner sum Σ_{Q(α)=0} α·log S(α, x) of Theorem 2.6.1(iii).
type czichowskiLogTerm struct {
	// Q is monic in zVar (the book's t).
	Q *PolyOverField
	// S is monic in xVar; its coefficients are polynomials in zVar.
	S *PolyOverField
}

// czichowskiLogTerms computes the reduced lex Gröbner basis of (den, poly) with x > z and reads
// off the eliminant P_1 and the pairs (Q_i, pp_x(P_{i+1})) of Bronstein p.54. The hypotheses (i)
// and (ii) of Theorem 2.6.1 are checked, not assumed: a basis that violates either is a decline.
func czichowskiLogTerms(den, poly *PolyOverField, xVar, zVar string) (*PolyOverField, []czichowskiLogTerm, error) {
	f, err := polyOverFieldToBivar(den, xVar, zVar)
	if err != nil {
		return nil, nil, fmt.Errorf("Czichowski: denominator conversion failed: %w", err)
	}
	g, err := polyOverFieldToBivar(poly, xVar, zVar)
	if err != nil {
		return nil, nil, fmt.Errorf("Czichowski: second generator conversion failed: %w", err)
	}
	gb, err := buchbergerLexXThenZ([]*bivarPoly{f, g})
	if err != nil {
		return nil, nil, err
	}
	basis := make([]*bivarPoly, 0, len(gb))
	for _, p := range gb {
		if p != nil && !p.isZero() {
			basis = append(basis, p)
		}
	}
	// "(P_1, ..., P_m) must be sorted by increasing highest term" (p.54).
	sort.SliceStable(basis, func(i, j int) bool {
		lmi, _, _ := basis[i].leadingTerm()
		lmj, _, _ := basis[j].leadingTerm()
		return compareLexXThenZ(lmi, lmj) < 0
	})
	if len(basis) < 2 {
		return nil, nil, fmt.Errorf("%w: reduced basis has %d element(s), need an eliminant and a polynomial in %s",
			errCzichowskiDeclined, len(basis), xVar)
	}

	contents := make([]*PolyOverField, len(basis))
	pps := make([]map[int]*PolyOverField, len(basis))
	for i, p := range basis {
		coeffs, err := bivarCoefficientsInZ(p, zVar)
		if err != nil {
			return nil, nil, err
		}
		xFree := len(coeffs) == 1 && coeffs[0] != nil
		if (i == 0) != xFree {
			return nil, nil, fmt.Errorf("%w: basis element %d is %s, expected exactly one eliminant (P_1)",
				errCzichowskiDeclined, i+1, map[bool]string{true: "free of " + xVar, false: "not free of " + xVar}[xFree])
		}
		content, pp, err := czichowskiContentAndPrimitivePart(coeffs, zVar)
		if err != nil {
			return nil, nil, fmt.Errorf("%w: content of P_%d: %v", errCzichowskiDeclined, i+1, err)
		}
		contents[i] = content
		pps[i] = pp
	}

	eliminant := contents[0]
	var terms []czichowskiLogTerm
	for i := 0; i+1 < len(basis); i++ {
		// Q_i = content_x(P_i)/content_x(P_{i+1}), an exact quotient by Theorem 2.6.1(ii).
		q, rem, err := PolyDivide(contents[i], contents[i+1])
		if err != nil {
			return nil, nil, fmt.Errorf("%w: Q_%d division failed: %v", errCzichowskiDeclined, i+1, err)
		}
		if !rem.IsZero() {
			return nil, nil, fmt.Errorf("%w: content_x(P_%d) does not divide content_x(P_%d) (Theorem 2.6.1(ii))",
				errCzichowskiDeclined, i+2, i+1)
		}
		if q.Degree() < 1 {
			continue
		}
		q, _, err = PolyMonic(q)
		if err != nil {
			return nil, nil, err
		}
		s, err := czichowskiArgumentModQ(pps[i+1], q, xVar, zVar)
		if err != nil {
			return nil, nil, fmt.Errorf("%w: S_%d: %v", errCzichowskiDeclined, i+1, err)
		}
		terms = append(terms, czichowskiLogTerm{Q: q, S: s})
	}
	return eliminant, terms, nil
}

// bivarCoefficientsInZ writes p as Σ_k c_k(z) x^k and returns k -> c_k.
func bivarCoefficientsInZ(p *bivarPoly, zVar string) (map[int]*PolyOverField, error) {
	out := make(map[int]*PolyOverField)
	for m, c := range p.terms {
		if c == nil || c.IsZero() {
			continue
		}
		if m.X < 0 || m.Z < 0 {
			return nil, fmt.Errorf("Czichowski: negative exponent in basis element")
		}
		cur := out[m.X]
		if cur == nil {
			cur = NewPolyOverFieldZero()
		}
		out[m.X] = cur.Add(NewPolyOverFieldMonomial(zVar, c.Simplify(), m.Z))
	}
	for k, c := range out {
		if c.IsZero() {
			delete(out, k)
		}
	}
	return out, nil
}

// czichowskiContentAndPrimitivePart returns the monic content in K[z] of Σ_k c_k(z) x^k and its
// primitive part, normalized so that its leading coefficient in x is 1. Theorem 2.6.1(i) says
// lc_x(pp_x(P_i)) = 1, i.e. it lies in K; a leading coefficient that still depends on z
// violates the theorem's hypotheses and is reported as an error.
func czichowskiContentAndPrimitivePart(coeffs map[int]*PolyOverField, zVar string) (*PolyOverField, map[int]*PolyOverField, error) {
	exps := make([]int, 0, len(coeffs))
	for k := range coeffs {
		exps = append(exps, k)
	}
	if len(exps) == 0 {
		return nil, nil, fmt.Errorf("zero polynomial")
	}
	sort.Ints(exps)
	var content *PolyOverField
	for _, k := range exps {
		c := coeffs[k]
		if content == nil {
			content = c
			continue
		}
		g, err := PolyGCD(content, c)
		if err != nil {
			return nil, nil, err
		}
		content = g
	}
	content, _, err := PolyMonic(normalizePolyOverFieldInput(content))
	if err != nil {
		return nil, nil, err
	}
	pp := make(map[int]*PolyOverField, len(coeffs))
	for _, k := range exps {
		quo, rem, err := PolyDivide(coeffs[k], content)
		if err != nil {
			return nil, nil, err
		}
		if !rem.IsZero() {
			return nil, nil, fmt.Errorf("content does not divide the coefficient of x^%d", k)
		}
		pp[k] = quo
	}
	lead := pp[exps[len(exps)-1]]
	if lead.Degree() != 0 {
		return nil, nil, fmt.Errorf("lc_x(pp_x) = %s depends on %s (Theorem 2.6.1(i))", lead, zVar)
	}
	leadInv := lead.LeadingCoeff().Inv()
	for k, c := range pp {
		pp[k] = c.Mul(NewPolyOverFieldConst(leadInv))
	}
	return content, pp, nil
}

// czichowskiArgumentModQ builds S = Σ_k (c_k mod Q)(z) x^k as a polynomial in xVar whose
// coefficients are polynomials in zVar of degree < deg Q. Reducing modulo Q changes no value at
// a root of Q, which is all the sum over Q(α) = 0 reads.
func czichowskiArgumentModQ(pp map[int]*PolyOverField, q *PolyOverField, xVar, zVar string) (*PolyOverField, error) {
	out := NewPolyOverFieldZero()
	for k, c := range pp {
		_, rem, err := PolyDivide(c, q)
		if err != nil {
			return nil, err
		}
		coeff, err := polyOverFieldToRationalFuncMultivariate(rem)
		if err != nil {
			return nil, err
		}
		if coeff.IsZero() {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(xVar, coeff, k))
	}
	out = normalizePolyOverFieldInput(out)
	if out.Degree() < 1 {
		return nil, fmt.Errorf("log argument has degree %d in %s", out.Degree(), xVar)
	}
	return out, nil
}

// czichowskiResidueReduce is ResidueReduce through Czichowski's algorithm (Bronstein p.54).
// a = num mod den, poly = a - z·D(den). It returns the log part only when every residue is a
// constant and verifyResidueLogParts certifies Σ α·D(S_α)/S_α against a/den exactly; any other
// outcome is an error wrapping errCzichowskiDeclined (or the structural budget error). It never
// returns elementary = false: a non-constant residue is declined, because the theorem it relies
// on covers K[x] only.
func czichowskiResidueReduce(a, den, poly *PolyOverField, D *DiffOperator, zVar string, field *DifferentialField) ([]LogPart, error) {
	xVar := den.Var
	if xVar == "" || den.Degree() < 1 {
		return nil, fmt.Errorf("%w: denominator must have positive degree in a main variable", errCzichowskiDeclined)
	}
	eliminant, terms, err := czichowskiLogTerms(den, poly, xVar, zVar)
	if err != nil {
		return nil, err
	}
	if err := checkResidueResultantStructuralBudget(eliminant); err != nil {
		return nil, err
	}
	rn, _, err := SplitFactor(eliminant, D)
	if err != nil {
		return nil, fmt.Errorf("%w: SplitFactor failed: %v", errCzichowskiDeclined, err)
	}
	if rn.Degree() > 0 {
		return nil, fmt.Errorf("%w: residues are not all constants (normal part %s of the eliminant)",
			errCzichowskiDeclined, rn)
	}

	var parts []LogPart
	for _, term := range terms {
		factors := []*PolyOverField{term.Q}
		const maxDegreeToFactor = 18
		if term.Q.Degree() > 1 && term.Q.Degree() <= maxDegreeToFactor {
			if fs, ferr := FactorUnivariateQ(term.Q); ferr == nil {
				var nonConst []*PolyOverField
				for _, fct := range fs {
					if fct != nil && fct.Degree() >= 1 {
						nonConst = append(nonConst, fct)
					}
				}
				if len(nonConst) > 0 {
					factors = nonConst
				}
			}
		}
		for _, fct := range factors {
			monic, _, err := PolyMonic(fct)
			if err != nil {
				return nil, err
			}
			s := term.S
			if monic.Degree() < term.Q.Degree() {
				s, err = reduceArgPolyModQ(term.S, monic, zVar)
				if err != nil {
					return nil, fmt.Errorf("%w: reducing S modulo %s: %v", errCzichowskiDeclined, monic, err)
				}
			}
			parts = append(parts, LogPart{CoeffPoly: monic, ArgPoly: s})
		}
	}
	parts = splitLogPartContent(parts, D)
	if err := verifyResidueLogParts(a, den, D, zVar, parts, field); err != nil {
		return nil, fmt.Errorf("%w: %v", errCzichowskiDeclined, err)
	}
	return parts, nil
}
