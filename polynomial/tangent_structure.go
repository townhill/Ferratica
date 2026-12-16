package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Tangent structure theorem: decide whether t = tan(b) is a monomial over K, and when it is not,
// express it over the existing generators (Ferratica-0y53q.2, review finding C2).
//
// SOURCE. Bronstein, Symbolic Integration I (2nd ed.), Ch. 9:
//   - Theorem 9.3.2(ii), printed p.288 (Bronstein/Images/Chapter 9/page_304.png), proof on
//     pp.289-290: if Dv = Du/(u²+1) for u, v in K then v + Σ_{i∈A} r_i t_i + Σ_{i∈T} r_i a_i ∈ C
//     with r_i ∈ Q, where t_i = arctan(·) for i ∈ A and t_i = tan(a_i) for i ∈ T.
//   - Corollary 9.3.2(iv), printed p.290 (page_306.png), eq. (9.15), proof on p.291
//     (page_307.png): √−1·Db is the logarithmic derivative of a K(√−1)-radical iff there are
//     r_i ∈ Q with Σ_{i∈A} r_i Dt_i + Σ_{i∈T} r_i Dt_i/(t_i²+1) = Db.
//   - The algorithm on printed p.292 (page_308.png): if (9.15) has a solution, t = tan(b) is
//     ALGEBRAIC over C(c)(t_1, ..., t_n) for a new constant c; otherwise t is a monomial over K and
//     Const(K(t)) = Const(K) by Theorem 5.10.1. Both need √−1 ∉ K.
//
// Since Dt_i/(t_i²+1) = Da_i for a tangent and Dt_i = D(arctan u_i) for an arctangent, (9.15) says
// Db = Σ r_i Dθ_i over the ANGLES θ_i (θ_i = a_i for i ∈ T, θ_i = t_i for i ∈ A), so
//
//	b = Σ r_i θ_i + c,  c ∈ C,                                                         (*)
//
// and every θ_i has a tangent in K: tan(a_i) = t_i, tan(arctan u_i) = u_i. When every r_i is an
// integer, tan(b) is a RATIONAL function of the tan θ_i and tan(c) (multiple-angle and addition
// formulas). A non-integer r_i on a tangent is removed by re-basing that tangent on the smaller
// angle a_i/q (tan a_i is then a rational function of tan(a_i/q), and the Q-span of the T-angles,
// hence the monomial property of every later generator, is unchanged). A non-integer r_i on an
// arctangent makes tan(b) algebraic of degree > 1 over K (tan(arctan(x)/2) = (√(1+x²)−1)/x), which
// is not representable without an algebraic extension, so the extension is REFUSED with a typed
// error -- never adjoined as if it were a monomial, and never turned into a negative verdict.
//
// THE DEFECT THIS REPLACES. Only CheckTanDependencyWithFactor ran: it looked at tangent operands
// only (never arctangents), accepted only the factors ±1, ±2, ±1/2, and for 1/2 returned no
// substitution, after which AddTanExtension adjoined the dependent tangent anyway. So tan(3x) over
// tan(x), tan(x/2) over tan(x) and tan(3·arctan x) over arctan(x) became "monomials", and
// ∫tan x·tan 3x, ∫tan x·tan(x/2), ∫tan(3 arctan x) were Undecided.

// ErrTangentNotRepresentable reports that tan(b) is algebraic over the current field by
// Theorem 9.3.2(ii) but is not a rational function of the existing generators (and cannot be made
// one by re-basing a tangent). The builder declines with it; it is not a verdict on the integral.
var ErrTangentNotRepresentable = errors.New("dependent tangent is algebraic but not rational over the current generators")

// errTangentRebaseRequired is returned by the field-level AddTanExtension when tan(b) becomes
// rational only after re-basing an existing tangent on a smaller angle. Only FieldBuilder can
// re-base, because it must also rewrite the values it has already built.
var errTangentRebaseRequired = fmt.Errorf("%w: an existing tangent must be re-based on a smaller angle", ErrTangentNotRepresentable)

// errTanStructureInconclusive reports that the (9.15) system returned a combination that failed
// the exact derivative check, so neither "dependent" nor "monomial" is proved.
var errTanStructureInconclusive = errors.New("tan structure check inconclusive: the Corollary 9.3.2(iv) combination failed exact verification")

// maxTangentAngleMultiple bounds |n| in tan(n·θ) written as a rational function of tan θ (a
// degree-|n| rational function). CLAUDE.md §7 override: a resource guardrail only. A larger
// multiple DECLINES with ErrTangentNotRepresentable; it never adjoins a dependent tangent and
// never yields a verdict. The complete behaviour is the same multiple-angle expansion without
// the bound.
const maxTangentAngleMultiple = 256

// tanPair is a tangent in projective form tan θ = p/q, so that tan(π/2) = 1/0 is representable
// in intermediate sums.
type tanPair struct {
	p, q *RationalFunc
}

func tanPairZero() tanPair { return tanPair{p: rationalZero, q: rationalOne} }

// tanPairAdd is the addition formula tan(α+β) = (tan α + tan β)/(1 − tan α tan β) in projective
// form: (p1 q2 + p2 q1) / (q1 q2 − p1 p2).
func tanPairAdd(a, b tanPair) tanPair {
	return tanPair{
		p: a.p.Mul(b.q).Add(b.p.Mul(a.q)).Simplify(),
		q: a.q.Mul(b.q).Sub(a.p.Mul(b.p)).Simplify(),
	}
}

// tanPairMultiple returns tan(n·θ) from tan θ = p/q: with (q + i·p)^n = R + i·I, tan(nθ) = I/R
// (de Moivre on q + i·p = |·|·e^{iθ}). Computed by binary powering on the pair (R, I).
func tanPairMultiple(a tanPair, n int64) (tanPair, error) {
	if n == 0 {
		return tanPairZero(), nil
	}
	neg := n < 0
	if neg {
		n = -n
	}
	if n > maxTangentAngleMultiple {
		return tanPair{}, fmt.Errorf("%w: tan(%d·θ) exceeds the multiple-angle bound %d", ErrTangentNotRepresentable, n, maxTangentAngleMultiple)
	}
	// complex multiply (r1 + i s1)(r2 + i s2)
	mul := func(r1, s1, r2, s2 *RationalFunc) (*RationalFunc, *RationalFunc) {
		return r1.Mul(r2).Sub(s1.Mul(s2)).Simplify(), r1.Mul(s2).Add(s1.Mul(r2)).Simplify()
	}
	accR, accI := rationalOne, rationalZero
	baseR, baseI := a.q, a.p
	for n > 0 {
		if n&1 == 1 {
			accR, accI = mul(accR, accI, baseR, baseI)
		}
		n >>= 1
		if n > 0 {
			baseR, baseI = mul(baseR, baseI, baseR, baseI)
		}
	}
	if neg {
		accI = accI.Neg()
	}
	return tanPair{p: accI, q: accR}, nil
}

func (a tanPair) rational() (*RationalFunc, error) {
	if a.q == nil || a.q.IsZero() {
		return nil, fmt.Errorf("%w: the angle sum has an infinite tangent", ErrTangentNotRepresentable)
	}
	return a.p.Div(a.q).Simplify(), nil
}

// tanMultipleAngleRational returns tan(n·θ) as a rational function of the variable tanVar = tan θ.
func tanMultipleAngleRational(n int64, tanVar string) (*RationalFunc, error) {
	pair, err := tanPairMultiple(tanPair{p: NewRationalFunc(NewPolyVar(tanVar), polyOne), q: rationalOne}, n)
	if err != nil {
		return nil, err
	}
	return pair.rational()
}

// tanAngleTerm is one element of T ∪ A in (*): an angle θ ∈ K with known Dθ and, when available,
// tan θ ∈ K.
type tanAngleTerm struct {
	ext   *Extension
	angle *RationalFunc // θ: the operand a_i for i ∈ T, the generator t_i for an inverse tangent
	deriv *RationalFunc // Dθ
	tan   *tanPair      // tan θ, nil when it is not available in K
	// tangent marks i ∈ T: the generator can be re-based on θ/q.
	tangent bool
}

// collectTanAngleTerms lists T ∪ A for the tower of df.
//
// A is every generator whose derivative has the form Du/(u²+1) for some u ∈ K, i.e. an arctangent
// in the sense of Bronstein (9.11): arctan(u) (tan = u), arccot(u) = arctan(1/u) up to a constant
// (tan = 1/u), arcsin(u) = arctan(u/√(1−u²)) (tan = u/s) and arccos(u) (tan = s/u), where s is the
// field element √(1−u²) that the builder used in D(arcsin u) = Du/s.
//
// Other primitive generators (arcsec, arccsc, non-elementary primitives) are included WITHOUT a
// tangent: if (9.15) needs one of them the dependency is real but not representable, and the
// builder declines rather than adjoin a dependent tangent.
func collectTanAngleTerms(df *DifferentialField) []tanAngleTerm {
	if df == nil || df.DerivOp == nil {
		return nil
	}
	var terms []tanAngleTerm
	for _, ext := range df.Extensions {
		if ext == nil {
			continue
		}
		genVar := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
		genDeriv := ext.Deriv
		if genDeriv == nil || genDeriv.IsZero() {
			if df.DerivOp.VarDeriv != nil {
				genDeriv = df.DerivOp.VarDeriv[ext.Var]
			}
		}
		switch ext.Type {
		case ExtensionTan:
			if ext.Operand == nil {
				continue
			}
			da := df.DerivOp.DerivRationalFunc(ext.Operand)
			if da == nil || da.IsZero() {
				continue // tan(constant): a constant, not an element of T
			}
			terms = append(terms, tanAngleTerm{ext: ext, angle: ext.Operand, deriv: da.Simplify(),
				tan: &tanPair{p: genVar, q: rationalOne}, tangent: true})
		case ExtensionArctan, ExtensionArccot, ExtensionArcsin, ExtensionArccos:
			if genDeriv == nil || genDeriv.IsZero() {
				continue
			}
			term := tanAngleTerm{ext: ext, angle: genVar, deriv: genDeriv.Simplify()}
			if u := ext.Operand; u != nil {
				du := df.DerivOp.DerivRationalFunc(u)
				switch ext.Type {
				case ExtensionArctan:
					term.tan = &tanPair{p: u, q: rationalOne}
				case ExtensionArccot:
					term.tan = &tanPair{p: rationalOne, q: u}
				case ExtensionArcsin:
					// D(arcsin u) = Du/s, so s = Du/D(arcsin u) and tan(arcsin u) = u/s.
					if du != nil && !du.IsZero() {
						term.tan = &tanPair{p: u.Mul(genDeriv).Simplify(), q: du}
					}
				case ExtensionArccos:
					// D(arccos u) = −Du/s, so s = −Du/D(arccos u) and tan(arccos u) = s/u.
					if du != nil && !du.IsZero() {
						term.tan = &tanPair{p: du.Neg(), q: u.Mul(genDeriv).Simplify()}
					}
				}
			}
			terms = append(terms, term)
		case ExtensionArcsec, ExtensionArccsc, ExtensionPrimitive, ExtensionErf, ExtensionEi, ExtensionLi,
			ExtensionSi, ExtensionCi, ExtensionLi2, ExtensionTi2, ExtensionClausen2, ExtensionEllipticF,
			ExtensionEllipticE, ExtensionFresnelS, ExtensionFresnelC, ExtensionGammaInc, ExtensionDigamma,
			ExtensionPolyGamma, ExtensionIncompleteBeta:
			if genDeriv == nil || genDeriv.IsZero() {
				continue
			}
			terms = append(terms, tanAngleTerm{ext: ext, angle: genVar, deriv: genDeriv.Simplify()})
		}
	}
	return terms
}

// tanStructureDependency is a solution of (9.15): b = Σ coeffs_i·θ_i + offset with D(offset) = 0.
type tanStructureDependency struct {
	terms  []tanAngleTerm
	coeffs []*big.Rat // nonzero, aligned with terms
	offset *RationalFunc
}

// tanMonomialCertificate records that (9.15) has no solution r_i ∈ Q over the field it was
// computed for, so tan(operand) is a monomial over that field (Bronstein printed p.292,
// Theorem 5.10.1). Only analyzeTanStructure creates one; it is tied to the field and its height.
type tanMonomialCertificate struct {
	field          *DifferentialField
	extensionCount int
	operand        *RationalFunc
}

// analyzeTanStructure solves (9.15) for t = tan(b) over df. Exactly one of the dependency and the
// certificate is non-nil when err is nil. b must not be a constant (tan of a constant is a
// constant, not a monomial; callers handle it separately).
func analyzeTanStructure(b *RationalFunc, df *DifferentialField) (*tanStructureDependency, *tanMonomialCertificate, error) {
	if b == nil || df == nil || df.DerivOp == nil {
		return nil, nil, fmt.Errorf("analyzeTanStructure: missing argument or derivation")
	}
	db := df.DerivOp.DerivRationalFunc(b)
	if db == nil || IsZeroInField(db.Simplify(), df) {
		return nil, nil, fmt.Errorf("analyzeTanStructure: tan of a constant is not a monomial candidate")
	}
	db = db.Simplify()
	certify := func() (*tanStructureDependency, *tanMonomialCertificate, error) {
		if err := checkTanExponentialDependency(db, df); err != nil {
			return nil, nil, err
		}
		return nil, &tanMonomialCertificate{field: df, extensionCount: len(df.Extensions), operand: b}, nil
	}

	terms := collectTanAngleTerms(df)
	if len(terms) == 0 {
		return certify()
	}
	target, err := ReduceRationalFuncModuloField(db, df)
	if err != nil {
		return nil, nil, err
	}
	derivs := make([]*RationalFunc, len(terms))
	for i, t := range terms {
		d, err := ReduceRationalFuncModuloField(t.deriv, df)
		if err != nil {
			return nil, nil, err
		}
		derivs[i] = d
	}
	coeffs, ok, err := solveConstantLinearCombinationRFQ(target, derivs)
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		return certify()
	}

	dep := &tanStructureDependency{}
	sum := rationalZero
	angleSum := rationalZero
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		r, ok := rationalFuncAsRat(c)
		if !ok || r == nil {
			return nil, nil, errTanStructureInconclusive
		}
		dep.terms = append(dep.terms, terms[i])
		dep.coeffs = append(dep.coeffs, r)
		sum = sum.Add(terms[i].deriv.Mul(c))
		angleSum = angleSum.Add(terms[i].angle.Mul(c))
	}
	if len(dep.terms) == 0 || !IsZeroInField(sum.Sub(db).Simplify(), df) {
		return nil, nil, errTanStructureInconclusive
	}
	dep.offset = b.Sub(angleSum).Simplify()
	if !IsConstantInField(dep.offset, df) {
		return nil, nil, errTanStructureInconclusive
	}
	return dep, nil, nil
}

// checkTanExponentialDependency covers the case √−1 ∈ K, where Theorem 9.3.2 does not apply:
// there tan(b) = −√−1 (e^{2√−1 b} − 1)/(e^{2√−1 b} + 1) is dependent whenever 2√−1·Db is a
// Q-combination of the logarithmic and exponential angles (Corollary 9.3.1(ii), printed p.284).
// That rewrite is not implemented, so such a tangent is refused. Without √−1 in K this is a no-op.
func checkTanExponentialDependency(db *RationalFunc, df *DifferentialField) error {
	iVar := imaginaryUnitConstantVar(df)
	if iVar == "" {
		return nil
	}
	var derivs []*RationalFunc
	for _, term := range buildStructureTheoremBasis(df) {
		if term.ext == nil || (term.ext.Type != ExtensionLog && term.ext.Type != ExtensionExp) {
			continue
		}
		d, err := ReduceRationalFuncModuloField(term.deriv, df)
		if err != nil {
			return err
		}
		derivs = append(derivs, d)
	}
	if len(derivs) == 0 {
		return nil
	}
	two := NewRationalConst(big.NewRat(2, 1))
	target, err := ReduceRationalFuncModuloField(db.Mul(two).Mul(NewRationalFunc(NewPolyVar(iVar), polyOne)), df)
	if err != nil {
		return err
	}
	if _, ok, err := solveConstantLinearCombinationRFQ(target, derivs); err == nil && ok {
		return fmt.Errorf("%w: with √−1 in the field, the tangent depends on an existing exponential or logarithm", ErrTangentNotRepresentable)
	}
	return nil
}

// imaginaryUnitConstantVar returns the name of an algebraic constant with minimal polynomial
// z² + 1, or "".
func imaginaryUnitConstantVar(df *DifferentialField) string {
	if df == nil || df.ConstField == nil {
		return ""
	}
	for _, alg := range df.ConstField.AlgebraicConstants {
		if alg == nil || alg.MinimalPoly == nil {
			continue
		}
		mp := alg.MinimalPoly
		if mp.Var == "" {
			continue
		}
		z := NewPolyVar(mp.Var)
		if mp.Sub(z.Mul(z).Add(polyOne)).IsZero() {
			return mp.Var
		}
	}
	return ""
}

// rationalTangent returns tan(b) = tan(Σ n_i θ_i + offset) as an element of K when every
// coefficient is an integer. tanOfOffset supplies tan(offset) for the constant offset.
func (dep *tanStructureDependency) rationalTangent(tanOfOffset func(c *RationalFunc) (tanPair, error)) (*RationalFunc, error) {
	if dep == nil {
		return nil, fmt.Errorf("rationalTangent: no dependency")
	}
	acc := tanPairZero()
	for i, term := range dep.terms {
		r := dep.coeffs[i]
		if term.tan == nil {
			return nil, fmt.Errorf("%w: tan(b) depends on %s, whose tangent is not in the field", ErrTangentNotRepresentable, term.ext.Var)
		}
		if !r.IsInt() {
			if term.tangent {
				return nil, errTangentRebaseRequired
			}
			return nil, fmt.Errorf("%w: tan(b) involves (%s)·%s, an algebraic function of degree > 1 over the field", ErrTangentNotRepresentable, r.RatString(), term.ext.Var)
		}
		if !r.Num().IsInt64() {
			return nil, fmt.Errorf("%w: multiple %s is too large", ErrTangentNotRepresentable, r.RatString())
		}
		mult, err := tanPairMultiple(*term.tan, r.Num().Int64())
		if err != nil {
			return nil, err
		}
		acc = tanPairAdd(acc, mult)
	}
	if dep.offset != nil && !dep.offset.IsZero() {
		if tanOfOffset == nil {
			return nil, fmt.Errorf("%w: no tangent available for the constant offset", ErrTangentNotRepresentable)
		}
		shift, err := tanOfOffset(dep.offset)
		if err != nil {
			return nil, err
		}
		acc = tanPairAdd(acc, shift)
	}
	return acc.rational()
}

// adjoinCertifiedTanMonomial adds the hypertangent monomial t = tan(f), Dt = (1+t²)·Df, for the
// operand of cert. The certificate must come from analyzeTanStructure on THIS field at its
// CURRENT height, so a dependent tangent can no longer be adjoined (Ferratica-0y53q.2).
func (df *DifferentialField) adjoinCertifiedTanMonomial(cert *tanMonomialCertificate, varName string) error {
	if cert == nil || cert.field != df || cert.extensionCount != len(df.Extensions) {
		return fmt.Errorf("tan extension %s: no structure-theorem monomial certificate for the current field", varName)
	}
	if df.Contains(varName) {
		return fmt.Errorf("variable %s already exists in the field", varName)
	}
	recordTowerTanMonomial(df, varName, cert.operand)
	df.appendTanExtension(cert.operand, varName)
	return nil
}

// appendTanExtension appends t = tan(f) with Dt = (1 + t²)·Df without any check. Callers: the
// certified monomial above, and tan of a CONSTANT f (Dt = 0, a new constant, not a monomial).
func (df *DifferentialField) appendTanExtension(f *RationalFunc, varName string) {
	Df := df.DerivOp.DerivRationalFunc(f)
	tPoly := NewPolyVar(varName)
	onePlusTSquared := NewRationalFunc(tPoly.Mul(tPoly).Add(polyOne), polyOne)
	Dt := onePlusTSquared.Mul(Df)
	ext := &Extension{
		Var:     varName,
		Type:    ExtensionTan,
		Operand: f,
		Deriv:   Dt,
	}
	df.Extensions = append(df.Extensions, ext)
	df.DerivOp.VarDeriv[varName] = Dt
}
