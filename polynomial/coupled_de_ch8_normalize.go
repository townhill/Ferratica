package polynomial

// Normal form of the coupled system (8.2) over the base field k = C(x), D = d/dx, C = Q(parameters)
// (Ferratica-r3l84). Two exact changes of presentation are made before Chapter 6 runs,
// and undone on its outcome.
//
// WHY. Chapter 6 runs in coupled_de_ch8.go in EXPANDED form over C. For
// sin(a+b/(c+d*x)^3)/(e+f*x)^2 the system has f = -3*b*s/(d^3*(x+c/d)^4) and
// g = 2/(f^2*(x+e/f)^2). The SPDE Euclid chain (p.203) on (x+c/d)^4*(x+e/f) then inverts a
// constant whose norm, expanded in five parameters, prints in 700,000 characters, and one such
// step did not finish in 54 minutes. The same system with the pole of f at 0 and the other pole a
// single symbol, f = K1*s/x^4, g = K2/(x+K3)^2, is decided in a quarter of a second.
//
// 1. TRANSLATION. For r in C, sigma: x -> x + r is a field automorphism of C(s)(x), and
//    sigma D = D sigma: D is the derivation over C(s) with D x = 1, so is sigma^-1 D sigma
//    (D(x + r) = 1), and a derivation of C(s)(x) over C(s) is determined by its value at x. So
//    (y1, y2) solves (8.2) iff (sigma y1, sigma y2) solves the image system. r is the centroid of
//    the poles of f, which turns a single pole (x + c/d)^m into the monomial x^m. (A one-line
//    derivation, not a statement of Bronstein Ch.8.)
//
// 2. CONSTANT COMPRESSION. Each of f1, f2, g1, g2 is written N / prod_k D_k^k with the D_k the
//    monic squarefree layers of its denominator (Yun, Bronstein section 1.7, p.32). Every
//    coefficient of N and of the D_k that is not a rational number is written q*K_j, K_j a fresh
//    constant symbol with value v_j in C, q rational (values that are rational multiples of one
//    another share a symbol). This gives a system over C' = Q(K_1..K_m) and the map
//    phi: K_j -> v_j carrying it to the given one.
//      a. phi is a field EMBEDDING C' -> C when v_1..v_m are algebraically independent over Q.
//         That is proved by the Jacobian (dv_j/dp_l) having rank m at an exact rational point:
//         Lang, Algebra (GTM 211), VIII section 5, Proposition 5.5 (printed p.372); the argument is
//         written out in integrate_image_constant_compression.go, whose prover is reused here
//         (constantCompressor.independent). If independence is not proved, nothing is compressed.
//      b. A solution over C'(x) maps under phi (extended by x -> x, s -> s; all K_j and parameters
//         are constants, so phi commutes with D) to a solution of the given system.
//      c. "No solution" over C'(x) transfers too. Identify C' with phi(C'), a subfield of C. By
//         Theorem 6.1.2 (p.185) and Corollary 6.3.1 (p.199) every solution y in C(s)(x) of (8.3)
//         is p/h with h and the degree bound n computed from f and g alone (gcds and the integer
//         test on -lc(B)/lc(A) do not change under the constant extension C(s)/C'(s); weak
//         normalization, Theorem 6.1.1, likewise). The coefficients of p then satisfy a linear
//         system over C'(s), and a linear system over a field that has a solution in an extension
//         field has one in the field itself (equal ranks). So no solution over C'(s)(x) means no
//         solution over C(s)(x).
//
// The compressed system is checked to map to the translated one under phi (coupledNormalize),
// every solution is checked against the ORIGINAL system before it is returned, and a
// transformation that does not apply (no parametric centroid, independence not proved, symbol
// cap) leaves the system as given: this file changes cost, never a verdict.
//
// CLAUDE.md section 7 override: at most compressionMaxSymbols symbols (shared with the image
// compression). The correct version has no cap; beyond it the system is solved uncompressed.

import (
	"math/big"
	"sort"
)

// coupledBaseCentre returns the centroid r = -p_{m-1}/(m p_m) of the roots of the denominator
// p = p_m t^m + ... of f = f1 + f2 s, the coefficient of y in (8.3). It reports false when f has
// no pole, or when r is a rational number: without a parameter in r the expansion costs nothing
// and the equation is left as given.
func coupledBaseCentre(t string, f1, f2 *RationalFunc) (*RationalFunc, bool) {
	for _, f := range []*RationalFunc{f2, f1} {
		if f == nil || f.IsZero() || f.Den == nil {
			continue
		}
		den := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(f.Den, t))
		m := den.Degree()
		if m < 1 {
			continue
		}
		lead, next := getCoeffAtDegree(den, m), getCoeffAtDegree(den, m-1)
		if lead == nil || lead.IsZero() || next == nil || next.IsZero() {
			return nil, false
		}
		r := next.Neg().Div(lead.Mul(NewRationalFuncFromInt(m))).Simplify()
		if _, numeric := rationalFuncAsRat(r); numeric {
			return nil, false
		}
		return r, true
	}
	return nil, false
}

// coupledTranslate returns h(t + r).
func coupledTranslate(h *RationalFunc, t string, r *RationalFunc) *RationalFunc {
	shifted := NewRationalFunc(NewPolyVar(t), polyOne).Add(r)
	return substituteVarInRationalFunc(h, t, shifted).Simplify()
}

// coupledSquarefreeLayers returns the monic squarefree layers D_1, D_2, ... (index k-1 holds D_k,
// possibly 1) of the monic real polynomial p in C[t]: p = prod D_k^k. Yun's algorithm (Bronstein
// section 1.7, p.32) with the gcds of k(s)[t], which are those of k[t] for real operands.
func (q ksArith) coupledSquarefreeLayers(D *DiffOperator, p *PolyOverField) ([]*PolyOverField, bool) {
	real := func(x *PolyOverField) ksPoly { return kspNorm(ksPoly{x, NewPolyOverFieldZero()}) }
	P := real(p)
	dP, err := q.pderiv(D, P)
	if err != nil {
		return nil, false
	}
	c, err := q.pgcd(P, dP)
	if err != nil {
		return nil, false
	}
	w, ok1, err1 := q.pexquo(P, c)
	y, ok2, err2 := q.pexquo(dP, c)
	if err1 != nil || err2 != nil || !ok1 || !ok2 {
		return nil, false
	}
	var layers []*PolyOverField
	for w.deg() > 0 {
		dw, err := q.pderiv(D, w)
		if err != nil {
			return nil, false
		}
		z := q.psub(y, dw)
		g, err := q.pgcd(w, z)
		if err != nil || !g.p2.IsZero() {
			return nil, false
		}
		layers = append(layers, simplifyPolyOverFieldCoeffs(g.p1))
		var okw, oky bool
		if w, okw, err = q.pexquo(w, g); err != nil || !okw {
			return nil, false
		}
		if y, oky, err = q.pexquo(z, g); err != nil || !oky {
			return nil, false
		}
		if len(layers) > p.Degree() {
			return nil, false
		}
	}
	return layers, true
}

// coupledCompressCoeff is constantCompressor.coeff for C = Q(parameters) (no algebraic constant
// to reduce by): a rational number unchanged, otherwise q*K_j with c = q*v_j.
func coupledCompressCoeff(cc *constantCompressor, c *RationalFunc) (*RationalFunc, bool) {
	if c == nil || c.IsZero() {
		return NewRationalZero(), true
	}
	c = c.Simplify()
	if r, ok := rationalFuncAsRat(c); ok {
		return NewRationalConst(r), true
	}
	for _, kc := range cc.consts {
		if r, ok := rationalFuncAsRat(c.Div(kc.value).Simplify()); ok && r.Sign() != 0 {
			return compressedSymbolTimes(kc.name, r), true
		}
	}
	if len(cc.consts) >= compressionMaxSymbols {
		return nil, false
	}
	name := freshAffineDescentSymbol(cc.taken)
	cc.consts = append(cc.consts, compressedConstant{name: name, value: c})
	return compressedSymbolTimes(name, big.NewRat(1, 1)), true
}

// coupledCompressPoly compresses every coefficient of p in C[t] and returns it as an element of
// C'[t] inside C'(t).
func coupledCompressPoly(cc *constantCompressor, p *PolyOverField, t string) (*RationalFunc, bool) {
	p = normalizePolyOverFieldInput(p)
	tv := NewRationalFunc(NewPolyVar(t), polyOne)
	out := NewRationalZero()
	for e := p.Degree(); e >= 0; e-- {
		c, ok := coupledCompressCoeff(cc, getCoeffAtDegree(p, e))
		if !ok {
			return nil, false
		}
		out = out.Mul(tv).Add(c)
	}
	return out, true
}

// coupledCompressRational compresses h = N / prod D_k^k layer by layer (step 2).
func (q ksArith) coupledCompressRational(cc *constantCompressor, D *DiffOperator, h *RationalFunc) (*RationalFunc, bool) {
	if h == nil || h.IsZero() {
		return NewRationalZero(), true
	}
	if h.Num == nil || h.Den == nil {
		return nil, false
	}
	num := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(h.Num, q.t))
	den := normalizePolyOverFieldInput(convertPolyMVToPolyOverField(h.Den, q.t))
	lead := getCoeffAtDegree(den, den.Degree())
	if lead == nil || lead.IsZero() {
		return nil, false
	}
	inv := NewPolyOverFieldConst(lead.Inv())
	num, den = simplifyPolyOverFieldCoeffs(num.Mul(inv)), simplifyPolyOverFieldCoeffs(den.Mul(inv))
	out, ok := coupledCompressPoly(cc, num, q.t)
	if !ok {
		return nil, false
	}
	if den.Degree() < 1 {
		return out, true
	}
	layers, ok := q.coupledSquarefreeLayers(D, den)
	if !ok {
		return nil, false
	}
	for k, layer := range layers {
		if layer.Degree() < 1 {
			continue
		}
		lc, ok := coupledCompressPoly(cc, layer, q.t)
		if !ok {
			return nil, false
		}
		for i := 0; i <= k; i++ {
			out = out.Div(lc)
		}
	}
	return out, true
}

// coupledBareParameter reports whether v is a single parameter symbol.
func coupledBareParameter(v *RationalFunc) bool {
	vars := rdeSortedVariables(v)
	if len(vars) != 1 {
		return false
	}
	return v.Sub(NewRationalFunc(NewPolyVar(vars[0]), polyOne)).Simplify().IsZero()
}

// coupledNormalForm is the outcome of steps 1 and 2: the system to solve and the way back.
type coupledNormalForm struct {
	f1, f2, g1, g2 *RationalFunc
	shift          *RationalFunc            // r of step 1, or nil
	values         map[string]*RationalFunc // K_j -> v_j of step 2, or nil
}

// coupledNormalize applies the translation and the compression that apply. changed = false means
// neither does.
func (q ksArith) coupledNormalize(D *DiffOperator, f1, f2, g1, g2 *RationalFunc) (*coupledNormalForm, bool) {
	nf := &coupledNormalForm{f1: f1, f2: f2, g1: g1, g2: g2}
	if r, ok := coupledBaseCentre(q.t, f1, f2); ok {
		nf.shift = r
		nf.f1, nf.f2 = coupledTranslate(f1, q.t, r), coupledTranslate(f2, q.t, r)
		nf.g1, nf.g2 = coupledTranslate(g1, q.t, r), coupledTranslate(g2, q.t, r)
	}
	taken := map[string]bool{q.t: true}
	for _, h := range []*RationalFunc{nf.f1, nf.f2, nf.g1, nf.g2} {
		for _, v := range rdeSortedVariables(h) {
			taken[v] = true
		}
	}
	cc := newConstantCompressor(nil, taken)
	in := []*RationalFunc{nf.f1, nf.f2, nf.g1, nf.g2}
	out := make([]*RationalFunc, len(in))
	for i, h := range in {
		c, ok := q.coupledCompressRational(cc, D, h)
		if !ok {
			return nf, nf.shift != nil
		}
		out[i] = c
	}
	// A value that is a bare parameter is already a symbol: compress only when some value is not.
	gain := false
	for _, kc := range cc.consts {
		if !coupledBareParameter(kc.value) {
			gain = true
		}
	}
	if !gain || !cc.independent(nil) {
		return nf, nf.shift != nil
	}
	values := make(map[string]*RationalFunc, len(cc.consts))
	for _, kc := range cc.consts {
		values[kc.name] = kc.value
	}
	// phi must carry the compressed system to the translated one EXACTLY. A "no solution" is not
	// re-verified downstream, so the reconstruction (layers, multiplicities, leading coefficient)
	// is checked here; any mismatch leaves the system uncompressed.
	for i, c := range out {
		image, err := substituteInRational(c, values)
		if err != nil || image == nil || !image.Sub(in[i]).Simplify().IsZero() {
			return nf, nf.shift != nil
		}
	}
	nf.values = values
	nf.f1, nf.f2, nf.g1, nf.g2 = out[0], out[1], out[2], out[3]
	return nf, true
}

// restore maps a solution component of the normal form back to the given system: phi, then the
// inverse translation.
func (nf *coupledNormalForm) restore(y *RationalFunc, t string) (*RationalFunc, error) {
	if nf.values != nil {
		var err error
		if y, err = substituteInRational(y, nf.values); err != nil {
			return nil, err
		}
	}
	if nf.shift != nil {
		y = coupledTranslate(y, t, nf.shift.Neg())
	}
	return y.Simplify(), nil
}

// describe names the transformation for a certificate.
func (nf *coupledNormalForm) describe(t string) string {
	s := ""
	if nf.shift != nil {
		s = t + " -> " + t + " + (" + nf.shift.String() + ")"
	}
	if nf.values != nil {
		names := make([]string, 0, len(nf.values))
		for name := range nf.values {
			names = append(names, name)
		}
		sort.Strings(names)
		for _, name := range names {
			if s != "" {
				s += ", "
			}
			s += name + " = " + nf.values[name].String()
		}
	}
	return s
}

// coupledSystemBaseNormalized solves (8.2) over C(x) in its normal form and maps the outcome
// back. ok = false means no transformation applies and the caller solves the system as given.
func coupledSystemBaseNormalized(q ksArith, D *DiffOperator, f1, f2, g1, g2 *RationalFunc) (*coupledFieldResult, bool) {
	nf, changed := q.coupledNormalize(D, f1, f2, g1, g2)
	if !changed {
		return nil, false
	}
	res := coupledSystemBaseAsGiven(q, D, nf.f1, nf.f2, nf.g1, nf.g2)
	switch res.Decision {
	case rdeSolved:
		y1, err := nf.restore(res.Y1, q.t)
		if err != nil {
			return coupledUndecided("coupled system: %v", err), true
		}
		y2, err := nf.restore(res.Y2, q.t)
		if err != nil {
			return coupledUndecided("coupled system: %v", err), true
		}
		// The restored solution is checked against the ORIGINAL system (8.2).
		r1 := D.DerivRationalFunc(y1).Add(f1.Mul(y1)).Add(q.a.Mul(f2).Mul(y2)).Sub(g1).Simplify()
		r2 := D.DerivRationalFunc(y2).Add(f2.Mul(y1)).Add(f1.Mul(y2)).Sub(g2).Simplify()
		if !r1.IsZero() || !r2.IsZero() {
			return coupledUndecided("coupled system: restored candidate (%v, %v) fails (8.2)", y1, y2), true
		}
		return &coupledFieldResult{Y1: y1, Y2: y2, Decision: rdeSolved}, true
	case rdeDecidedNoSolution:
		return coupledNone(&NoSolutionCertificate{
			Step:      "CoupledDESystem over C(x), normal form",
			Theorem:   "translation commutes with D = d/dx; constant compression is a field embedding (Lang VIII Prop. 5.5) and (8.3) is linear over the constants (Theorem 6.1.2 p.185, Corollary 6.3.1 p.199)",
			Statement: "the system has a solution iff its normal form under " + nf.describe(q.t) + " has one",
			Inner:     res.Certificate,
		}), true
	}
	return res, true
}
