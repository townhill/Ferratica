package algebraic

import (
	"errors"
	"fmt"
	"math/big"

	"ferratica/polynomial"
)

// Genus-0 completion over a parametric constant field (Ferratica-xxwqk).
//
// conic_rational_pullback.go and conic_quadratic_twist.go complete the quadratic core on a conic
// y^2 = Q(x) over Q. With symbolic parameters, K = Q(a, c, d, ...) is still a field of constants
// (D(param) = 0), the curve is still genus 0, and every integral on it is still elementary. The
// two constructions do not depend on K being Q:
//
//   - The pencil of lines through a point (x0, y0) of the conic with x0, y0 in K is a birational
//     map K(x, y) ~= K(t) defined over K (the formulas at the top of conic_rational_pullback.go
//     use only field operations and Q(x0) = y0^2).
//   - Trager's trace descent (Trager/images/Chapter 5/page_273.png, printed p.274) is stated for
//     an arbitrary constant field K' and a finite extension E of it: if f dx = sum c_i dv_i/v_i
//     with the v_i over E, [E:K'] = j, then j f dx = sum c_i dN(v_i)/N(v_i), N the norm from E to
//     K'. Here E = K'(alpha), alpha^2 = d with d = Q(x0) a NON-SQUARE of K, so [E:K'] = 2 and
//     the twist w^2 = d*Q(x) has the K-point (x0, d).
//
// What does NOT carry over is the decision whether a K-point exists. Over Q it is Legendre's
// theorem (conic_legendre.go); over Q(params) there is no analogue here, so this file never
// claims "no point": it takes a K-point when one of the cheap constructions below produces one,
// and otherwise twists. The twist needs no existence decision at all, only some x0 in K that is
// not a pole of the integrand with Q(x0) != 0. Whether Q(x0) is a square only decides which of
// the two constructions applies, and the final answer is accepted only after exact verification.
//
// Three structural choices make this tractable over Q(params) (measurements in the bead):
//
//  1. Hermite reduction FIRST, in the function field (HermiteReduceWithField): f = D(v) + h with h
//     having only simple finite poles. Only h is pulled back, so the t-line sees a small rational
//     function, and the large Hermite rational part never travels through t = (y - y0)/(x - x0).
//  2. The t-line integrand is assembled REDUCED BY CONSTRUCTION, as polynomials in t over K (see
//     conicPencilIntegrand): multivariate RationalFunc.Simplify over five or more variables does
//     not reliably cancel the (t^2 - A)^k factors the naive product carries.
//  3. The twist descent works with d in K (descendTwistLogPart), alpha a formal square root.

// parametricConicConstant returns the predicate "v denotes a constant of K" for the parametric
// genus-0 route: anything but the curve's own variables and the derivation's non-constant
// generators. Algebraic constants (sqrt(2), i, ...) are excluded: the non-square decision for the
// twist scalar d is made in Q(params), and over Q(alpha)(params) it would be the wrong field.
// Without a field only D.ConstantVars count as parameters.
func parametricConicConstant(ext *AlgebraicExtension, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) func(string) bool {
	return func(v string) bool {
		if v == "" || v == ext.BaseVar || v == ext.ExtVar {
			return false
		}
		if field != nil {
			if field.GetAlgebraicConstant(v) != nil ||
				(field.ConstField != nil && field.ConstField.ConstVar != "" && field.ConstField.ConstVar == v) {
				return false
			}
		}
		if D != nil {
			if dv, ok := D.VarDeriv[v]; ok && dv != nil && !dv.IsZero() {
				return false
			}
		}
		if field != nil {
			return isConstantSymbol(v, ext, field)
		}
		return D != nil && D.ConstantVars[v]
	}
}

// polyMVOnlyMentionsPred reports whether every variable of p satisfies allowed.
func polyMVOnlyMentionsPred(p *polynomial.PolyMV, allowed func(string) bool) bool {
	if p == nil {
		return true
	}
	if p.Var != "" && !allowed(p.Var) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !polyMVOnlyMentionsPred(t.Coeff, allowed) {
			return false
		}
	}
	return true
}

// parametricConicModel returns (a, b, c) in K when ext is y^2 = a*x^2 + b*x + c with deg Q in
// {1, 2} and Q squarefree, every coefficient a constant of K (isConst).
func parametricConicModel(ext *AlgebraicExtension, isConst func(string) bool) (a, b, c *polynomial.RationalFunc, ok bool) {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" {
		return nil, nil, nil, false
	}
	min := ext.MinimalPoly
	if min.Degree() != 2 || min.Head == nil || min.Head.Exp != 2 || !isOne(min.Head.Coeff) ||
		min.Head.Next != nil || min.Const == nil {
		return nil, nil, nil, false
	}
	Z := min.Const.Neg()
	if Z == nil || Z.Den == nil || Z.Num == nil {
		return nil, nil, nil, false
	}
	allowed := func(v string) bool { return v == ext.BaseVar || isConst(v) }
	if !polyMVOnlyMentionsPred(Z.Num, allowed) || !polyMVOnlyMentionsPred(Z.Den, isConst) {
		return nil, nil, nil, false
	}
	zPoly, err := polyMVToPolyOverField(Z.Num, ext.BaseVar)
	if err != nil || zPoly == nil {
		return nil, nil, nil, false
	}
	den := polynomial.NewRationalFunc(Z.Den, polynomial.NewPolyConst(big.NewRat(1, 1)))
	a, b, c = polynomial.NewRationalZero(), polynomial.NewRationalZero(), polynomial.NewRationalZero()
	if zPoly.Const != nil {
		c = zPoly.Const.Div(den)
	}
	for t := zPoly.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 2:
			a = t.Coeff.Div(den)
		case 1:
			b = t.Coeff.Div(den)
		case 0:
			c = t.Coeff.Div(den)
		default:
			return nil, nil, nil, false
		}
	}
	switch {
	case !a.IsZero():
		if b.Mul(b).Sub(a.Mul(c).Mul(polynomial.NewRationalConst(big.NewRat(4, 1)))).IsZero() {
			return nil, nil, nil, false // Q is a square: y is rational, not a genuine extension
		}
	case b.IsZero():
		return nil, nil, nil, false // Q constant
	}
	return a, b, c, true
}

// isParametricConicIntegrand reports whether f dx lives on a genus-0 conic over K(x), K a field of
// constants generated over Q by symbolic parameters, with D(x) = 1, and is NOT already in the
// scope of the rational completion (isRationalConicIntegrand).
func isParametricConicIntegrand(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) bool {
	if f == nil || f.Rep == nil || basis == nil || basis.Extension == nil || D == nil {
		return false
	}
	ext := basis.Extension
	if dx := D.VarDeriv[ext.BaseVar]; dx == nil || !dx.IsOne() {
		return false
	}
	if isRationalConicIntegrand(f, basis, D) {
		return false
	}
	isConst := parametricConicConstant(ext, D, field)
	if _, _, _, ok := parametricConicModel(ext, isConst); !ok {
		return false
	}
	allowed := func(v string) bool { return v == ext.BaseVar || isConst(v) }
	coeffOK := func(r *polynomial.RationalFunc) bool {
		return r == nil || (polyMVOnlyMentionsPred(r.Num, allowed) && polyMVOnlyMentionsPred(r.Den, allowed))
	}
	if !coeffOK(f.Rep.Const) {
		return false
	}
	for t := f.Rep.Head; t != nil; t = t.Next {
		if !coeffOK(t.Coeff) {
			return false
		}
	}
	return true
}

// kSquareRoot returns s in K with s^2 = r, re-checked exactly. ok=false means "no square root was
// found", which callers only use to pick between two equally valid constructions.
func kSquareRoot(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	s, ok := exactSquareRootInK(r)
	if !ok || s == nil || !s.Mul(s).Sub(r).IsZero() {
		return nil, false
	}
	return s, true
}

// conicChart is one way to put the B-part on a t-line: the pencil through the K-point (x0, y0)
// of the conic itself (d == nil), or the pencil through the point (x0, d) of the quadratic twist
// w^2 = d*Q(x), d = Q(x0) not found to be a square in K.
type conicChart struct {
	x0, y0, d *polynomial.RationalFunc
}

// parametricTwistPointCap bounds the walk x0 = 0, 1, -1, ... for a chart point. Every x0 that is
// not a root of Q gives a valid chart and Q has at most two roots, so the cap is never reached;
// reaching it would be a typed decline (the caller reports ErrGenusZeroConicUnsupported), never a
// verdict.
const parametricTwistPointCap = 16

// parametricConicCharts returns the charts to try, in order. Every one of them is valid; they are
// tried in turn only because an expensive step (residue reduction over K) can budget-decline on
// one chart and not on another.
//
//  1. Linear Q: the branch point (-c/b, 0).
//  2. The first integer x0 in 0, 1, -1, 2, -2, ... with Q(x0) != 0: the K-point (x0, sqrt(Q(x0)))
//     when Q(x0) is a square in K, otherwise the twist by d = Q(x0). x0 = 0 makes d the constant
//     coefficient of Q, the smallest twist scalar available, and that size propagates into every
//     coefficient of the t-line integral and of the descended log arguments (x0 = 1, d = a+b+c,
//     made the exact verification of (A+B*x)*(a+b*x+c*x^2)^(3/2)/x^5 run for minutes; x0 = 0
//     takes 0.2 s). Unlike findQuadraticTwistPoint, x0 may be a pole of the integrand: a pole at
//     the chart point only moves a pole of the t-line integrand to t = infinity, which the
//     rational integration handles like any other, and the answer is verified exactly anyway.
//  3. The K-points no search finds: a root of Q when the discriminant is a square, and a finite
//     point on a line through a point at infinity when a is a square (as in
//     findRationalConicPoint).
//
// Not finding a K-point is never a claim that none exists; the twist needs no existence decision.
func parametricConicCharts(a, b, c *polynomial.RationalFunc) []conicChart {
	zero := polynomial.NewRationalZero()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	var charts []conicChart
	if a.IsZero() {
		charts = append(charts, conicChart{x0: c.Div(b).Neg(), y0: zero})
	}
	try := func(n int64) bool {
		xv := polynomial.NewRationalConst(big.NewRat(n, 1))
		dv := a.Mul(xv).Mul(xv).Add(b.Mul(xv)).Add(c)
		if dv.IsZero() {
			return false
		}
		if s, sq := kSquareRoot(dv); sq {
			charts = append(charts, conicChart{x0: xv, y0: s})
		} else {
			charts = append(charts, conicChart{x0: xv, d: dv})
		}
		return true
	}
	if !try(0) {
	walk:
		for n := int64(1); n <= parametricTwistPointCap; n++ {
			for _, sign := range []int64{1, -1} {
				if try(sign * n) {
					break walk
				}
			}
		}
	}
	if !a.IsZero() {
		disc := b.Mul(b).Sub(a.Mul(c).Mul(polynomial.NewRationalConst(big.NewRat(4, 1))))
		if s, sq := kSquareRoot(disc); sq {
			charts = append(charts, conicChart{x0: s.Sub(b).Div(two.Mul(a)), y0: zero})
		}
		if k, sq := kSquareRoot(a); sq {
			s := zero
			if b.IsZero() {
				s = polynomial.NewRationalOne()
			}
			x := c.Sub(s.Mul(s)).Div(two.Mul(k).Mul(s).Sub(b))
			charts = append(charts, conicChart{x0: x, y0: k.Mul(x).Add(s)})
		}
	}
	return charts
}

// conicPencilData holds the pencil of lines through (x0, y0) on w^2 = A*x^2 + B*x + C as
// polynomials in t over K: x = N/Dn, w = W/Dn, dx/dt = -2W/Dn^2, with
//
//	Dn = t^2 - A,  N = x0*t^2 - 2*y0*t + A*x0 + B,  W = -y0*t^2 + (2*A*x0 + B)*t - A*y0.
//
// (W = y0*Dn + t*(N - x0*Dn) from w = y0 + t*(x - x0); expanding N'*Dn - N*Dn' gives -2W.)
type conicPencilData struct {
	tVar     string
	Dn, N, W *polynomial.PolyOverField
	A, B, C  *polynomial.RationalFunc
	x0, y0   *polynomial.RationalFunc
}

func newConicPencilData(A, B, C, x0, y0 *polynomial.RationalFunc, tVar string) *conicPencilData {
	mono := func(c *polynomial.RationalFunc, e int) *polynomial.PolyOverField {
		if c == nil || c.IsZero() {
			return polynomial.NewPolyOverFieldZero()
		}
		if e == 0 {
			return polynomial.NewPolyOverFieldConst(c)
		}
		return polynomial.NewPolyOverFieldMonomial(tVar, c, e)
	}
	one := polynomial.NewRationalOne()
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	Dn := mono(one, 2).Add(mono(A.Neg(), 0))
	N := mono(x0, 2).Add(mono(two.Mul(y0).Neg(), 1)).Add(mono(A.Mul(x0).Add(B), 0))
	W := mono(y0.Neg(), 2).Add(mono(two.Mul(A).Mul(x0).Add(B), 1)).Add(mono(A.Mul(y0).Neg(), 0))
	return &conicPencilData{tVar: tVar, Dn: Dn, N: N, W: W, A: A, B: B, C: C, x0: x0, y0: y0}
}

// parameterization returns the chart as a rationalParameterization of ext (whose curve must be
// w^2 = A*x^2 + B*x + C), for the twist descent, which needs paramVar and backSub only.
func (pd *conicPencilData) parameterization(ext *AlgebraicExtension) *rationalParameterization {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	X := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), one)
	Y := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.ExtVar), one)
	return &rationalParameterization{
		paramVar: pd.tVar,
		baseVar:  ext.BaseVar,
		extVar:   ext.ExtVar,
		backSub:  Y.Sub(pd.y0).Div(X.Sub(pd.x0)),
	}
}

// homogeneousCompose returns sum_k p_k * N^k * Dn^(deg-k) for p = sum_k p_k x^k of degree deg, so
// that p(N/Dn) = result / Dn^deg. Every operation is a K[t] product or sum.
func homogeneousCompose(p *polynomial.PolyOverField, N, Dn *polynomial.PolyOverField) (*polynomial.PolyOverField, int) {
	deg := p.Degree()
	if deg <= 0 {
		if p.IsZero() {
			return polynomial.NewPolyOverFieldZero(), 0
		}
		return polynomial.NewPolyOverFieldConst(p.LeadingCoeff()), 0
	}
	coeff := make([]*polynomial.RationalFunc, deg+1)
	if p.Const != nil && !p.Const.IsZero() {
		coeff[0] = p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg {
			coeff[t.Exp] = t.Coeff
		}
	}
	nPow := make([]*polynomial.PolyOverField, deg+1)
	dPow := make([]*polynomial.PolyOverField, deg+1)
	nPow[0] = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	dPow[0] = nPow[0]
	for i := 1; i <= deg; i++ {
		nPow[i] = nPow[i-1].Mul(N)
		dPow[i] = dPow[i-1].Mul(Dn)
	}
	sum := polynomial.NewPolyOverFieldZero()
	for k := 0; k <= deg; k++ {
		if coeff[k] == nil || coeff[k].IsZero() {
			continue
		}
		sum = sum.Add(nPow[k].Mul(dPow[deg-k]).Mul(polynomial.NewPolyOverFieldConst(coeff[k])))
	}
	return sum, deg
}

func polyOverFieldPow(p *polynomial.PolyOverField, e int) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	for i := 0; i < e; i++ {
		out = out.Mul(p)
	}
	return out
}

// errParametricResidueFieldTooLarge marks a decline that no other chart avoids: a t-line
// denominator factor of degree >= 3 over a parametric K gives a residue field of degree >= 3,
// which the exact verification cannot differentiate at bounded cost (parametricRootSumVerifiable).
var errParametricResidueFieldTooLarge = errors.New("parametric conic: residue field of degree >= 3 over K")

// conicPencilIntegrand returns num and pairwise coprime factors F_1, ..., F_k in K[t] with
// B(x(t)) * w(t) * x'(t) = num / (F_1 * ... * F_k), for B = P/V in K(x):
//
//	B(x(t)) * w(t) * x'(t) = (Phom/Vhom) * Dn^(v-p) * (W/Dn) * (-2W/Dn^2) = -2 * Phom * W^2 * Dn^(v-p-3) / Vhom,
//
// Phom, Vhom the homogeneous compositions (homogeneousCompose, multiplicative in its argument).
// The factors are the images of the finite poles of B and, last, a power of Dn for the two places
// over x = infinity. When x0 is a root of V, the factor x - x0 is kept apart: its image
// N - x0*Dn = (2*A*x0 + B) - 2*y0*t is linear (the line through the chart point meets x = x0
// once more, at t = infinity), and kept apart its residue does not get mixed into the residue
// field of the other poles.
//
// The only common factors of numerator and denominator are known in advance: Dn and W are
// coprime unless A = 0 (then t | W and Dn = t^2; a root of Dn shared with W forces b^2 = 4ac,
// excluded by the model), Phom and Vhom inherit the coprimality of P and V, Phom and Vhom never
// vanish at a root of Dn (there they equal lc * N^deg, and N, Dn are coprime for the same
// discriminant reason), and W is shared with Vhom exactly when V has a factor in common with Q (a
// pole at a branch point). Those are cancelled by exact division, the last through gcds with the
// quadratic W; no other gcd is computed.
func conicPencilIntegrand(B *polynomial.RationalFunc, baseVar string, pd *conicPencilData) (num *polynomial.PolyOverField, factors []*polynomial.PolyOverField, err error) {
	P, err := polyMVToPolyOverField(B.Num, baseVar)
	if err != nil {
		return nil, nil, err
	}
	V, err := polyMVToPolyOverField(B.Den, baseVar)
	if err != nil {
		return nil, nil, err
	}
	vFactors := []*polynomial.PolyOverField{V}
	if V.Degree() >= 2 && evalPolyOverFieldAt(V, pd.x0).IsZero() {
		lin := polynomial.NewPolyOverFieldMonomial(baseVar, polynomial.NewRationalOne(), 1).
			Add(polynomial.NewPolyOverFieldConst(pd.x0.Neg()))
		if V1, derr := polynomial.PolyDivideExact(V, lin); derr == nil {
			vFactors = []*polynomial.PolyOverField{lin, V1}
		}
	}
	Phom, p := homogeneousCompose(P, pd.N, pd.Dn)
	v := V.Degree()
	vHoms := make([]*polynomial.PolyOverField, 0, len(vFactors))
	for _, vf := range vFactors {
		h, _ := homogeneousCompose(vf, pd.N, pd.Dn)
		vHoms = append(vHoms, h)
	}
	num = Phom.Mul(pd.W).Mul(pd.W).Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(-2, 1))))
	dnPart := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	if k := v - p - 3; k >= 0 {
		num = num.Mul(polyOverFieldPow(pd.Dn, k))
	} else {
		dnPart = polyOverFieldPow(pd.Dn, -k)
	}
	// W shared with Vhom (a pole of B at a root of Q): at most the two factors of W^2.
	wLeft := 2
	for i := range vHoms {
		for wLeft > 0 && vHoms[i].Degree() >= 1 {
			g, gerr := polynomial.PolyGCD(pd.W, vHoms[i])
			if gerr != nil {
				return nil, nil, fmt.Errorf("conicPencilIntegrand: gcd with W: %w", gerr)
			}
			if g == nil || g.Degree() < 1 {
				break
			}
			q, derr := polynomial.PolyDivideExact(vHoms[i], g)
			if derr != nil {
				break
			}
			n2, derr := polynomial.PolyDivideExact(num, g)
			if derr != nil {
				break
			}
			vHoms[i], num = q, n2
			wLeft--
		}
	}
	// A = 0: t divides W and Dn = t^2.
	if pd.A.IsZero() {
		tPoly := polynomial.NewPolyOverFieldMonomial(pd.tVar, polynomial.NewRationalOne(), 1)
		for dnPart.Degree() >= 1 && (dnPart.Const == nil || dnPart.Const.IsZero()) {
			q, derr := polynomial.PolyDivideExact(dnPart, tPoly)
			if derr != nil {
				break
			}
			n2, derr := polynomial.PolyDivideExact(num, tPoly)
			if derr != nil {
				break
			}
			dnPart, num = q, n2
		}
	}
	// A finite-pole factor of degree >= 3 with parametric coefficients (V has a factor of degree
	// >= 2 that is not split off above) gives a residue field of degree >= 3 over K, which the
	// exact verification cannot differentiate at bounded cost (parametricRootSumVerifiable). The
	// residues are those of f dx, the same on every chart, so decline before the partial-fraction
	// extended gcds spend the time. (The Dn power is not tested: its residue field is the
	// quadratic one of the two places over infinity, whatever the exponent.)
	for i, h := range vHoms {
		if h.Degree() >= 3 && !polyOverFieldCoeffsInQOfVar(h, pd.tVar) && squarefreeRadicalDegree(vFactors[i]) >= 2 {
			return nil, nil, errParametricResidueFieldTooLarge
		}
	}
	// Constant factors move into the numerator.
	for _, f := range append(vHoms, dnPart) {
		if f.Degree() >= 1 {
			factors = append(factors, f)
			continue
		}
		if f.IsZero() {
			return nil, nil, fmt.Errorf("conicPencilIntegrand: zero denominator factor")
		}
		num = num.Mul(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne().Div(f.LeadingCoeff())))
	}
	return num, factors, nil
}

// squarefreeRadicalDegree returns the degree of the squarefree part of p (the product of its
// distinct irreducible factors), or deg p when the squarefree decomposition fails.
func squarefreeRadicalDegree(p *polynomial.PolyOverField) int {
	sq, err := polynomial.Squarefree(p)
	if err != nil {
		return p.Degree()
	}
	deg := 0
	for i := 1; i < len(sq); i++ {
		if sq[i] != nil && sq[i].Degree() > 0 {
			deg += sq[i].Degree()
		}
	}
	return deg
}

// evalPolyOverFieldAt returns p(v) for p in K[x] and v in K, by Horner's rule.
func evalPolyOverFieldAt(p *polynomial.PolyOverField, v *polynomial.RationalFunc) *polynomial.RationalFunc {
	deg := p.Degree()
	if deg < 0 {
		return polynomial.NewRationalZero()
	}
	coeff := make([]*polynomial.RationalFunc, deg+1)
	if p.Const != nil {
		coeff[0] = p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp >= 0 && t.Exp <= deg {
			coeff[t.Exp] = t.Coeff
		}
	}
	acc := polynomial.NewRationalZero()
	for k := deg; k >= 0; k-- {
		acc = acc.Mul(v)
		if coeff[k] != nil {
			acc = acc.Add(coeff[k])
		}
	}
	return acc
}

// integratePencilIntegrand integrates num / (F_1 * ... * F_k) dt completely in RootSum form,
// splitting it first into partial fractions Q + sum a_i/F_i (one extended gcd per factor against
// the product of the others), so that the residues at different factors -- the finite poles and
// the places over x = infinity -- land in SEPARATE residue polynomials. Residue reduction of the
// whole integrand would return their product, a residue field of higher degree (biquadratic
// K(sqrt r1, sqrt r2) instead of two quadratic ones), whose exact verification over a parametric K
// is out of reach. Same integral either way.
func integratePencilIntegrand(num *polynomial.PolyOverField, factors []*polynomial.PolyOverField, tVar string) (*polynomial.RationalFunc, []polynomial.LogPart, error) {
	one := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	full := one
	for _, f := range factors {
		full = full.Mul(f)
	}
	if len(factors) <= 1 {
		return integrateRationalRootSumPOF(num, full, tVar)
	}
	quot, rem, err := polynomial.PolyDivide(num, full)
	if err != nil {
		return nil, nil, err
	}
	pieces := [][2]*polynomial.PolyOverField{{quot, one}}
	cur := rem
	for i := 0; i < len(factors)-1; i++ {
		F := factors[i]
		rest := one
		for _, g := range factors[i+1:] {
			rest = rest.Mul(g)
		}
		s, u, g, err := polynomial.PolyExtendedGCD(F, rest)
		if err != nil || g == nil || g.Degree() != 0 || g.IsZero() {
			return nil, nil, fmt.Errorf("integratePencilIntegrand: denominator factors are not coprime")
		}
		gInv := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne().Div(g.LeadingCoeff()))
		// cur = cur*s*F/g + cur*u*rest/g, so cur/(F*rest) = (cur*u/g)/F + (cur*s/g)/rest.
		_, a, err := polynomial.PolyDivide(cur.Mul(u).Mul(gInv), F)
		if err != nil {
			return nil, nil, err
		}
		pieces = append(pieces, [2]*polynomial.PolyOverField{a, F})
		if _, cur, err = polynomial.PolyDivide(cur.Mul(s).Mul(gInv), rest); err != nil {
			return nil, nil, err
		}
	}
	pieces = append(pieces, [2]*polynomial.PolyOverField{cur, factors[len(factors)-1]})
	total := polynomial.NewRationalZero()
	var logs []polynomial.LogPart
	for _, piece := range pieces {
		if piece[0] == nil || piece[0].IsZero() {
			continue
		}
		r, l, err := integrateRationalRootSumPOF(piece[0], piece[1], tVar)
		if err != nil {
			return nil, nil, err
		}
		if r != nil {
			total = total.Add(r)
		}
		logs = append(logs, l...)
	}
	return total, logs, nil
}

// mapPencilLogParts maps the RootSum log parts of the t-line integral back onto ext through
// t = backSub(x, y) (a K-point chart, no twist): sum_{q(z)=0} z log S(z, t) becomes the LogTerm
// with CoeffPoly q and argument S(z, t(x, y)) reduced modulo q.
func mapPencilLogParts(logParts []polynomial.LogPart, p *rationalParameterization, ext *AlgebraicExtension,
	field *polynomial.DifferentialField) ([]LogTerm, bool) {
	tVal, ok := rationalToAlgebraic(p.backSub, ext)
	if !ok || tVal == nil {
		return nil, false
	}
	var out []LogTerm
	for _, lp := range logParts {
		if lp.IsArctan || lp.RootCoeffPoly != nil || lp.HasAlgebraicCoeff() || lp.ArgPoly == nil {
			return nil, false
		}
		if lp.CoeffPoly == nil || lp.CoeffPoly.Degree() <= 0 {
			r := polynomial.NewRationalZero()
			if lp.CoeffPoly != nil && lp.CoeffPoly.Const != nil {
				r = lp.CoeffPoly.Const
			}
			if r.IsZero() {
				continue
			}
			arg, err := evalLogArgAtSubstitution(lp.ArgPoly, "", nil, tVal, ext, nil)
			if err != nil || algebraicFunctionIsZero(arg) {
				return nil, false
			}
			out = append(out, LogTerm{Coeff: r, Argument: arg})
			continue
		}
		zVar := lp.CoeffPoly.Var
		zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
		mod := &modReduction{poly: lp.CoeffPoly, v: zVar, field: field}
		arg, err := evalLogArgAtSubstitution(lp.ArgPoly, zVar, zRF, tVal, ext, mod)
		if err != nil || algebraicFunctionIsZero(arg) {
			return nil, false
		}
		out = append(out, LogTerm{CoeffPoly: lp.CoeffPoly, Argument: arg})
	}
	return out, true
}

// tryParametricConicCompletion integrates f dx on a conic over K(x), K = Q(params), by Hermite
// reduction in the function field followed by the pencil pullback (a K-point) or the quadratic
// twist and Trager's trace descent (no K-point found) on the remainder. The result is returned
// only after verifyIntegrationResultExactly accepts it against f.
func tryParametricConicCompletion(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator,
	field *polynomial.DifferentialField) (*IntegrationResult, bool) {
	if !isParametricConicIntegrand(f, basis, D, field) {
		return nil, false
	}
	ext := basis.Extension
	a, b, c, ok := parametricConicModel(ext, parametricConicConstant(ext, D, field))
	if !ok {
		return nil, false
	}
	v, h, err := HermiteReduceWithField(f, basis, D, field)
	if err != nil || h == nil || h.Rep == nil {
		return nil, false
	}
	// The remainder is f - D(v) accumulated as PolyMV fractions; over a parametric K its
	// coefficients keep common factors (Hermite's own v gets the same cancellation), and an
	// unreduced B = P/V would put spurious factors of degree 2*deg V into the t-line denominator.
	h = cancelAlgebraicFunctionCoefficientsInBaseRing(h)
	if h.Rep.Degree() > 1 {
		return nil, false
	}
	A := h.Rep.Const
	if A == nil {
		A = polynomial.NewRationalZero()
	}
	B := polynomial.NewRationalZero()
	for t := h.Rep.Head; t != nil; t = t.Next {
		switch t.Exp {
		case 0:
			A = t.Coeff
		case 1:
			B = t.Coeff
		default:
			return nil, false
		}
	}

	// A-part: an ordinary rational integral over K(x).
	aRatPart, aLogParts, err := integrateRationalRootSum(A, ext.BaseVar)
	if err != nil {
		return nil, false
	}
	logTerms, ok := mapConicPlaneLogParts(aLogParts, ext)
	if !ok {
		return nil, false
	}
	rationalPart := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(aRatPart), ext)
	if v != nil && v.Rep != nil {
		rationalPart = rationalPart.Add(v)
	}

	vfield := field
	if vfield == nil {
		vfield = polynomial.NewDifferentialField(ext.BaseVar)
		vfield.DerivOp = D
	}
	// assemble verifies one candidate. final reports a decline that no other chart can avoid: the
	// residue polynomials are the same on every chart (they are the residues of f dx).
	assemble := func(bRat *AlgebraicFunction, bLogs []LogTerm) (res *IntegrationResult, ok, final bool) {
		rp := rationalPart
		if bRat != nil {
			rp = rp.Add(bRat)
		}
		terms := append(append([]LogTerm(nil), logTerms...), bLogs...)
		for i := range terms {
			terms[i] = conicMarkExplicitRootPair(conicNormalizeLogArgument(conicBareRootForm(terms[i]), ext.BaseVar))
			if !parametricRootSumVerifiable(terms[i]) {
				return nil, false, true
			}
		}
		res = &IntegrationResult{RationalPart: rp, LogTerms: terms, IsElementary: true}
		if !verifyIntegrationResultExactly(f, res, basis, D, vfield) {
			return nil, false, false
		}
		res.VerifiedExactly = true
		return res, true, false
	}
	if B.IsZero() {
		res, ok, _ := assemble(nil, nil)
		return res, ok
	}
	tVar := freshChartParameterName(ext, D, f, h)
	for _, chart := range parametricConicCharts(a, b, c) {
		bRat, bLogs, ok := integrateParametricConicBPart(f, h, B, a, b, c, chart, tVar, ext, D, field)
		if !ok {
			continue
		}
		res, ok, final := assemble(bRat, bLogs)
		if ok {
			return res, true
		}
		if final {
			break
		}
	}
	return nil, false
}

// integrateParametricConicBPart integrates B(x)*y dx (B in K(x)) on y^2 = a*x^2 + b*x + c through
// one chart and returns the rational part on ext and the log terms.
func integrateParametricConicBPart(f, h *AlgebraicFunction, B, a, b, c *polynomial.RationalFunc, chart conicChart,
	tVar string, ext *AlgebraicExtension, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (*AlgebraicFunction, []LogTerm, bool) {
	x0, y0, d := chart.x0, chart.y0, chart.d
	if d == nil {
		pd := newConicPencilData(a, b, c, x0, y0, tVar)
		num, factors, err := conicPencilIntegrand(B, ext.BaseVar, pd)
		if err != nil {
			return nil, nil, false
		}
		gT, logParts, err := integratePencilIntegrand(num, factors, tVar)
		if err != nil {
			return nil, nil, false
		}
		p := pd.parameterization(ext)
		var rat *AlgebraicFunction
		if gT != nil && !gT.IsZero() {
			gXY, err := substituteRationalWithMap(gT, map[string]*polynomial.RationalFunc{tVar: p.backSub})
			if err != nil {
				return nil, nil, false
			}
			var ok bool
			if rat, ok = rationalToAlgebraic(gXY, ext); !ok {
				return nil, nil, false
			}
		}
		logs, ok := mapPencilLogParts(logParts, p, ext, field)
		if !ok {
			return nil, nil, false
		}
		return rat, logs, true
	}

	// Twist: C_d: w^2 = d*Q(x) through (x0, d); B*y dx = (1/alpha) * B*(alpha*y) dx, alpha^2 = d.
	dA, dB, dC := d.Mul(a), d.Mul(b), d.Mul(c)
	wVar := freshTwistName(ext, D, ext.ExtVar+"_tw", f, h)
	X := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	QD := X.Mul(X).Mul(dA).Add(X.Mul(dB)).Add(dC)
	minPolyD := polynomial.NewPolyOverFieldMonomial(wVar, polynomial.NewRationalOne(), 2).
		Add(polynomial.NewPolyOverFieldConst(QD.Neg()))
	extD := NewAlgebraicExtension(minPolyD, ext.BaseVar, wVar)

	pd := newConicPencilData(dA, dB, dC, x0, d, tVar)
	num, factors, err := conicPencilIntegrand(B, ext.BaseVar, pd)
	if err != nil {
		return nil, nil, false
	}
	gT, logParts, err := integratePencilIntegrand(num, factors, tVar)
	if err != nil {
		return nil, nil, false
	}
	p := pd.parameterization(extD)

	var rat *AlgebraicFunction
	if gT != nil && !gT.IsZero() {
		gXW, err := substituteRationalWithMap(gT, map[string]*polynomial.RationalFunc{tVar: p.backSub})
		if err != nil {
			return nil, nil, false
		}
		gAlg, ok := rationalToAlgebraic(gXW, extD)
		if !ok || gAlg == nil || gAlg.Rep == nil {
			return nil, nil, false
		}
		P1 := polynomial.NewRationalZero()
		for t := gAlg.Rep.Head; t != nil; t = t.Next {
			switch t.Exp {
			case 0:
			case 1:
				P1 = t.Coeff
			default:
				return nil, nil, false
			}
		}
		rat = NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, P1, 1), ext)
	}

	var logs []LogTerm
	for _, lp := range logParts {
		descended, ok := descendTwistLogPart(lp, p, ext, extD, d, field)
		if !ok {
			return nil, nil, false
		}
		logs = append(logs, descended...)
	}
	return rat, logs, true
}

// freshTwistName returns base, or base1, base2, ..., a name not used by the curve, the derivation
// or the integrands.
func freshTwistName(ext *AlgebraicExtension, D *polynomial.DiffOperator, base string, integrands ...*AlgebraicFunction) string {
	used := parameterizationUsedNames(ext, D, integrands...)
	name := base
	for i := 1; used[name]; i++ {
		name = fmt.Sprintf("%s%d", base, i)
	}
	return name
}

// conicBareRootForm rewrites sum_{P(z)=0} (lambda*z) * log v(z), lambda in K, as
// sum_{P(u/lambda)=0} u * log v(u/lambda): the same sum with u = lambda*z running over the roots of
// the rescaled polynomial. The bare-root shape is the one the formatter's root-extraction and
// real-form conversions accept (a generalized coefficient c(z) disables them, see
// resolveLogCoefficient; paisBareRootForm does the same for AlgArgument terms). Over a parametric
// K they still print as a sum over the roots, but a residue polynomial with rational coefficients
// gets the explicit form. The result is verified like any other term, so the rewrite is certified
// by the caller's exact verification.
func conicBareRootForm(lt LogTerm) LogTerm {
	rc, P := lt.RootCoeffPoly, lt.CoeffPoly
	if rc == nil || P == nil || P.Var == "" || rc.Var != P.Var || rc.Degree() != 1 ||
		(rc.Const != nil && !rc.Const.IsZero()) || rc.Head == nil || rc.Head.Next != nil ||
		lt.Argument == nil || lt.Argument.Rep == nil || lt.AlgArgument != nil {
		return lt
	}
	lambda := rc.Head.Coeff
	zVar := P.Var
	if lambda == nil || lambda.IsZero() || polyMVContainsVar(lambda.Num, zVar) || polyMVContainsVar(lambda.Den, zVar) {
		return lt
	}
	invLambda := lambda.Inv()
	P2 := polynomial.NewPolyOverFieldZero()
	if P.Const != nil && !P.Const.IsZero() {
		P2 = P2.Add(polynomial.NewPolyOverFieldConst(P.Const))
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if t.Exp == 0 {
			P2 = P2.Add(polynomial.NewPolyOverFieldConst(t.Coeff))
			continue
		}
		P2 = P2.Add(polynomial.NewPolyOverFieldMonomial(zVar, t.Coeff.Mul(powRationalFuncLocal(invLambda, t.Exp)), t.Exp))
	}
	zSub := map[string]*polynomial.RationalFunc{
		zVar: polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1))).Mul(invLambda),
	}
	arg := lt.Argument.Rep
	arg2 := polynomial.NewPolyOverFieldZero()
	if arg.Const != nil && !arg.Const.IsZero() {
		c, err := substituteRationalWithMap(arg.Const, zSub)
		if err != nil {
			return lt
		}
		arg2 = arg2.Add(polynomial.NewPolyOverFieldConst(c))
	}
	for t := arg.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		c, err := substituteRationalWithMap(t.Coeff, zSub)
		if err != nil {
			return lt
		}
		if t.Exp == 0 {
			arg2 = arg2.Add(polynomial.NewPolyOverFieldConst(c))
			continue
		}
		arg2 = arg2.Add(polynomial.NewPolyOverFieldMonomial(arg.Var, c, t.Exp))
	}
	out := lt
	out.CoeffPoly = P2
	out.Argument = NewAlgebraicFunction(arg2, lt.Argument.Extension)
	out.RootCoeffPoly = nil
	out.VerifyAs = nil
	return out
}

// parametricRootSumVerifiable reports whether the exact verification can differentiate a log term
// at bounded cost. CLAUDE.md §7 override (Ferratica-xxwqk): a RootSum whose residue
// polynomial has degree > 2 with coefficients in K = Q(params) (a RELATIVE residue field of
// degree >= 3) is only differentiable through the compositum Bareiss solve over K(x, z), which
// does not finish over several symbolic parameters (1/((d+e*x+f*x^2)*sqrt(a+c*x^2)): minutes,
// killed). Such a result is declined (the caller reports ErrGenusZeroConicUnsupported and the
// integrand goes to the fallback routes as before), never returned unverified. The correct
// version verifies these terms by a closed-form trace over K (Newton sums of the residue
// polynomial, as quadraticRootSumLogDerivative does for degree 2) or by specialization with an
// exact certificate.
func parametricRootSumVerifiable(lt LogTerm) bool {
	P := lt.CoeffPoly
	if P == nil || P.Degree() <= 2 || P.Var == "" {
		return true
	}
	return polyOverFieldCoeffsInQOfVar(P, P.Var)
}

// conicNormalizeLogArgument shrinks the argument of a bare-root RootSum term
// sum_{P(z)=0} z * log v(z) whose roots sum to zero (P has no z^(n-1) term), which is the shape of
// every descended twist term and of a residue pair +-r. Two rescalings leave the antiderivative
// unchanged up to an additive constant:
//
//   - by a z-free g in K(x, y): sum_z z log(g v) = sum_z z log v + (sum_z z) log g, and sum_z z = 0;
//   - by an x-free k(z): sum_z z log k(z) is a constant.
//
// So the argument's coefficients (in y) are put over their common z-free denominator, which is
// dropped, and then divided by their common factor when that factor is z-free or x-free. The
// result is verified with every other term, so a failed or partial normalization only costs
// size. RootSum terms with a nonzero root sum, and plain c*log(v) terms (for which neither
// rescaling is free), are returned unchanged.
func conicNormalizeLogArgument(lt LogTerm, baseVar string) LogTerm {
	P := lt.CoeffPoly
	if P == nil || P.Degree() < 2 || P.Var == "" || lt.RootCoeffPoly != nil || lt.Argument == nil ||
		lt.Argument.Rep == nil || lt.AlgArgument != nil || len(lt.VerifyAs) != 0 {
		return lt
	}
	zVar := P.Var
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp == P.Degree()-1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return lt // nonzero root sum
		}
	}
	arg := lt.Argument.Rep
	type coeffAt struct {
		exp int
		c   *polynomial.RationalFunc
	}
	var cs []coeffAt
	if arg.Const != nil && !arg.Const.IsZero() {
		cs = append(cs, coeffAt{0, arg.Const})
	}
	for t := arg.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			cs = append(cs, coeffAt{t.Exp, t.Coeff})
		}
	}
	if len(cs) == 0 {
		return lt
	}
	// Common z-free denominator.
	L := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range cs {
		if polyMVContainsVar(c.c.Den, zVar) {
			return lt
		}
		g := polynomial.PolyMVGCD(L, c.c.Den)
		if g == nil || g.IsZero() {
			return lt
		}
		q, err := polynomial.PolyMVExactDiv(c.c.Den, g)
		if err != nil || q == nil || !q.Mul(g).Sub(c.c.Den).IsZero() {
			return lt
		}
		L = L.Mul(q)
	}
	nums := make([]*polynomial.PolyMV, len(cs))
	for i, c := range cs {
		q, err := polynomial.PolyMVExactDiv(L, c.c.Den)
		if err != nil || q == nil || !q.Mul(c.c.Den).Sub(L).IsZero() {
			return lt
		}
		nums[i] = c.c.Num.Mul(q)
	}
	// Common factor that is z-free or x-free.
	G := nums[0]
	for _, n := range nums[1:] {
		if G = polynomial.PolyMVGCD(G, n); G == nil || G.IsZero() {
			return lt
		}
	}
	if !polyMVContainsVar(G, zVar) || !polyMVContainsVar(G, baseVar) {
		for i, n := range nums {
			q, err := polynomial.PolyMVExactDiv(n, G)
			if err != nil || q == nil || !q.Mul(G).Sub(n).IsZero() {
				return lt
			}
			nums[i] = q
		}
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range cs {
		coeff := polynomial.NewRationalFunc(nums[i], one)
		if c.exp == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(coeff))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial(arg.Var, coeff, c.exp))
		}
	}
	out := lt
	out.Argument = NewAlgebraicFunction(rep, lt.Argument.Extension)
	return out
}

// conicMarkExplicitRootPair flags a bare-root RootSum over a quadratic with no linear term for the
// explicit two-root display (LogTerm.ExplicitRootPair). Over a parametric K the formatter can
// neither factor the quadratic nor pick a real form (the sign of the radicand is unknown), so
// without the flag these terms print as a Σ over the roots, which callers that re-parse an inner
// integral cannot read. The formatter re-checks the shape and keeps the Σ when it does not fit.
func conicMarkExplicitRootPair(lt LogTerm) LogTerm {
	P := lt.CoeffPoly
	if P == nil || P.Degree() != 2 || P.Var == "" || lt.RootCoeffPoly != nil || lt.Argument == nil {
		return lt
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Exp == 1 && t.Coeff != nil && !t.Coeff.IsZero() {
			return lt
		}
	}
	lt.ExplicitRootPair = true
	lt.ExplicitRootPairConstantNorm = conicRootPairNormIsConstant(lt)
	return lt
}

// conicRootPairNormIsConstant reports whether, for the argument v = N0 + z*N1 of a RootSum over
// p2*z^2 + p0, the norm (N0 + r*N1)(N0 - r*N1) = N0^2 - S*N1^2 (S = r^2 = -p0/p2), computed in
// the function field, is a constant of K. Then r*log(v(r)) - r*log(v(-r)) = 2*r*log(v(r)) -
// r*log(norm), and the second term is a constant. This is the norm identity of Euler's
// substitution; it holds for the residue pairs at infinity of a conic (1/sqrt(Q): norm
// b^2 - 4ac).
func conicRootPairNormIsConstant(lt LogTerm) bool {
	P := lt.CoeffPoly
	ext := lt.Argument.Extension
	if P == nil || P.Degree() != 2 || ext == nil || lt.Argument.Rep == nil {
		return false
	}
	zVar := P.Var
	lc := P.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return false
	}
	monic := P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	S := polynomial.NewRationalZero()
	if monic.Const != nil {
		S = monic.Const.Neg()
	}
	for t := monic.Head; t != nil; t = t.Next {
		if t.Exp == 0 {
			S = t.Coeff.Neg()
		}
	}
	n0 := polynomial.NewPolyOverFieldZero()
	n1 := polynomial.NewPolyOverFieldZero()
	add := func(c *polynomial.RationalFunc, exp int) bool {
		if c == nil || c.IsZero() {
			return true
		}
		even, odd, err := splitAlphaLinear(c, zVar, monic)
		if err != nil || even == nil || odd == nil {
			return false
		}
		if exp == 0 {
			n0 = n0.Add(polynomial.NewPolyOverFieldConst(even))
			n1 = n1.Add(polynomial.NewPolyOverFieldConst(odd))
		} else {
			n0 = n0.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, even, exp))
			n1 = n1.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, odd, exp))
		}
		return true
	}
	rep := lt.Argument.Rep
	if !add(rep.Const, 0) {
		return false
	}
	for t := rep.Head; t != nil; t = t.Next {
		if !add(t.Coeff, t.Exp) {
			return false
		}
	}
	N0 := NewAlgebraicFunction(n0, ext)
	N1 := NewAlgebraicFunction(n1, ext)
	norm := N0.Mul(N0).Add(N1.Mul(N1).Scale(S.Neg()))
	if norm == nil || norm.Rep == nil || norm.Rep.Degree() > 0 {
		return false
	}
	c := norm.Rep.Const
	if c == nil || c.IsZero() {
		return false
	}
	return !polyMVContainsVar(c.Num, ext.BaseVar) && !polyMVContainsVar(c.Den, ext.BaseVar) &&
		!polyMVContainsVar(c.Num, zVar) && !polyMVContainsVar(c.Den, zVar)
}
