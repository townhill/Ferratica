package polynomial

import (
	"fmt"
	"math/big"
)

// ExactRootExpression represents one exact symbolic root expression with a
// deterministic branch tag.
type ExactRootExpression struct {
	Expr   string
	Branch string
	// RealPart and ImagPart, when both are set, are REAL-radical expressions for Re(Expr) and
	// Im(Expr) under the repository's root convention (principal sqrt and cbrt; the real cube
	// root of a negative constant r is printed -cbrt(-r), cardano_real_cbrt_2je1n.go). They are supplied only where
	// such expressions exist: Cardano with Δ > 0 (one real root, so u and v are real) and the
	// binomial cubic. The explicit-root LogToReal display (explicit_root_log_to_real.go,
	// Ferratica-t9nj8) uses them for the a + ib split of Bronstein's LogToReal (p.69).
	RealPart string
	ImagPart string
}

// ExactRootExpressionResult is the structured result of root-expression synthesis.
type ExactRootExpressionResult struct {
	Roots     []ExactRootExpression
	Supported bool
	Reason    string
}

// BuildExactRootExpressions builds exact symbolic roots (no numeric approximation)
// for constant-coefficient univariate polynomials.
//
// Supported:
//   - Generic degrees 1..3
//   - Generic quartic via Ferrari's formula (with a stable biquadratic fast path)
//   - Binomial family z^n + c for any n>=1 (branch-tagged)
func BuildExactRootExpressions(p *PolyOverField) ExactRootExpressionResult {
	coeffs, deg, ok, reason := monicConstantCoefficients(p)
	if !ok {
		return ExactRootExpressionResult{Supported: false, Reason: reason}
	}
	if deg <= 0 {
		return ExactRootExpressionResult{Supported: false, Reason: "degree must be >= 1"}
	}

	// Binomial family z^n + c (used by residue-polynomial families z^n+c).
	if isMonicBinomial(coeffs, deg) {
		return buildBinomialRoots(deg, coeffs[0])
	}

	switch deg {
	case 1:
		return buildLinearRoots(coeffs)
	case 2:
		return buildQuadraticRoots(coeffs)
	case 3:
		return buildCubicRoots(coeffs)
	case 4:
		return buildQuarticRoots(coeffs)
	default:
		return ExactRootExpressionResult{Supported: false, Reason: fmt.Sprintf("unsupported degree %d", deg)}
	}
}

func monicConstantCoefficients(p *PolyOverField) (map[int]*big.Rat, int, bool, string) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return nil, 0, false, "nil/zero polynomial"
	}
	if p.Var == "" {
		return nil, 0, false, "constant polynomial"
	}

	deg := p.Degree()
	if deg < 0 {
		return nil, 0, false, "invalid degree"
	}

	coeffs := make(map[int]*big.Rat)
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		r := extractConstantRational(t.Coeff)
		if r == nil {
			return nil, 0, false, "non-constant coefficient"
		}
		coeffs[t.Exp] = new(big.Rat).Set(r)
	}
	if p.Const != nil && !p.Const.IsZero() {
		r := extractConstantRational(p.Const)
		if r == nil {
			return nil, 0, false, "non-constant constant-term"
		}
		coeffs[0] = new(big.Rat).Set(r)
	}

	lc, ok := coeffs[deg]
	if !ok || lc.Sign() == 0 {
		return nil, 0, false, "missing leading coefficient"
	}
	invLC := new(big.Rat).Inv(new(big.Rat).Set(lc))
	for exp, c := range coeffs {
		coeffs[exp] = new(big.Rat).Mul(c, invLC)
	}
	coeffs[deg] = big.NewRat(1, 1)
	return coeffs, deg, true, ""
}

func isMonicBinomial(coeffs map[int]*big.Rat, deg int) bool {
	if deg < 1 {
		return false
	}
	for exp, c := range coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		if exp == deg || exp == 0 {
			continue
		}
		return false
	}
	_, ok0 := coeffs[0]
	return ok0
}

func buildLinearRoots(coeffs map[int]*big.Rat) ExactRootExpressionResult {
	a0 := coeffOrZero(coeffs, 0)
	root := ratExpr(new(big.Rat).Neg(a0))
	return ExactRootExpressionResult{
		Supported: true,
		Roots:     []ExactRootExpression{{Expr: root, Branch: "branch_0"}},
	}
}

func buildQuadraticRoots(coeffs map[int]*big.Rat) ExactRootExpressionResult {
	b := coeffOrZero(coeffs, 1)
	c := coeffOrZero(coeffs, 0)
	minusB := new(big.Rat).Neg(b)
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), c))
	discExpr := ratExpr(disc)
	r0 := fmt.Sprintf("(%s + sqrt(%s))/2", ratExpr(minusB), discExpr)
	r1 := fmt.Sprintf("(%s - sqrt(%s))/2", ratExpr(minusB), discExpr)
	return ExactRootExpressionResult{
		Supported: true,
		Roots:     []ExactRootExpression{{Expr: r0, Branch: "branch_0"}, {Expr: r1, Branch: "branch_1"}},
	}
}

func buildCubicRoots(coeffs map[int]*big.Rat) ExactRootExpressionResult {
	a := coeffOrZero(coeffs, 2)
	b := coeffOrZero(coeffs, 1)
	c := coeffOrZero(coeffs, 0)

	// Depressed cubic via x = t - a/3, then t^3 + p t + q = 0.
	a2 := new(big.Rat).Mul(a, a)
	a3 := new(big.Rat).Mul(a2, a)
	p := new(big.Rat).Sub(new(big.Rat).Set(b), new(big.Rat).Quo(a2, big.NewRat(3, 1)))
	q := new(big.Rat).Add(
		new(big.Rat).Sub(new(big.Rat).Quo(new(big.Rat).Mul(big.NewRat(2, 1), a3), big.NewRat(27, 1)), new(big.Rat).Quo(new(big.Rat).Mul(a, b), big.NewRat(3, 1))),
		c,
	)

	qHalf := new(big.Rat).Quo(new(big.Rat).Set(q), big.NewRat(2, 1))
	minusQHalf := new(big.Rat).Neg(qHalf)
	pThird := new(big.Rat).Quo(new(big.Rat).Set(p), big.NewRat(3, 1))
	delta := new(big.Rat).Add(new(big.Rat).Mul(qHalf, qHalf), new(big.Rat).Mul(new(big.Rat).Mul(pThird, pThird), pThird))

	u := fmt.Sprintf("cbrt(%s + sqrt(%s))", ratExpr(minusQHalf), ratExpr(delta))
	v := fmt.Sprintf("cbrt(%s - sqrt(%s))", ratExpr(minusQHalf), ratExpr(delta))
	if delta.Sign() >= 0 {
		// Real radicands: Cardano needs the REAL cube roots, and cbrt is the principal one, so a
		// negative radicand r is printed as -cbrt(-r) (Ferratica-2je1n). For delta < 0 the
		// radicands are complex conjugates off the cut, the principal roots are conjugates too, and
		// u*v = |u|^2 = -p/3 > 0 as required: those stay as printed.
		u = realCbrtOfRatPlusSqrtText(minusQHalf, 1, delta)
		v = realCbrtOfRatPlusSqrtText(minusQHalf, -1, delta)
	}
	minus := "" // " - a/3", nothing for a = 0
	shift := ratExpr(new(big.Rat).Quo(new(big.Rat).Set(a), big.NewRat(3, 1)))
	if a.Sign() != 0 {
		minus = " - " + shift
	}
	omega := "(-1 + sqrt(-3))/2"
	omega2 := "(-1 - sqrt(-3))/2"

	r0 := fmt.Sprintf("%s + %s%s", u, v, minus)
	r1 := fmt.Sprintf("(%s)*(%s) + (%s)*(%s)%s", omega, u, omega2, v, minus)
	r2 := fmt.Sprintf("(%s)*(%s) + (%s)*(%s)%s", omega2, u, omega, v, minus)
	roots := []ExactRootExpression{
		{Expr: r0, Branch: "branch_0"},
		{Expr: r1, Branch: "branch_1"},
		{Expr: r2, Branch: "branch_2"},
	}
	if delta.Sign() > 0 {
		// One real root. Both cbrt arguments are real, so u and v are the REAL cube roots and
		// u·v = cbrt(q²/4 - Δ) = -p/3 as Cardano requires. With ω = (-1 + i√3)/2:
		// r1 = -(u+v)/2 - a/3 + i·√3(u-v)/2 and r2 = conj(r1); u > v because sqrt(Δ) > 0.
		re := fmt.Sprintf("-(%s + %s)/2", u, v)
		if a.Sign() != 0 {
			re += " - (" + shift + ")"
		}
		im := fmt.Sprintf("sqrt(3)*(%s - %s)/2", u, v)
		roots[0].RealPart, roots[0].ImagPart = r0, "0"
		roots[1].RealPart, roots[1].ImagPart = re, im
		roots[2].RealPart, roots[2].ImagPart = re, "-"+im
	}
	return ExactRootExpressionResult{Supported: true, Roots: roots}
}

func buildQuarticRoots(coeffs map[int]*big.Rat) ExactRootExpressionResult {
	// Stable quartic subset first: biquadratic z^4 + b z^2 + d.
	a := coeffOrZero(coeffs, 3)
	c := coeffOrZero(coeffs, 1)
	if a.Sign() != 0 || c.Sign() != 0 {
		return buildQuarticRootsFerrari(coeffs)
	}

	b := coeffOrZero(coeffs, 2)
	d := coeffOrZero(coeffs, 0)
	disc := new(big.Rat).Sub(new(big.Rat).Mul(b, b), new(big.Rat).Mul(big.NewRat(4, 1), d))
	minusB := new(big.Rat).Neg(b)
	y1 := fmt.Sprintf("(%s + sqrt(%s))/2", ratExpr(minusB), ratExpr(disc))
	y2 := fmt.Sprintf("(%s - sqrt(%s))/2", ratExpr(minusB), ratExpr(disc))

	roots := []ExactRootExpression{
		{Expr: fmt.Sprintf("sqrt(%s)", y1), Branch: "branch_0"},
		{Expr: fmt.Sprintf("-sqrt(%s)", y1), Branch: "branch_1"},
		{Expr: fmt.Sprintf("sqrt(%s)", y2), Branch: "branch_2"},
		{Expr: fmt.Sprintf("-sqrt(%s)", y2), Branch: "branch_3"},
	}
	return ExactRootExpressionResult{Supported: true, Roots: roots}
}

func buildQuarticRootsFerrari(coeffs map[int]*big.Rat) ExactRootExpressionResult {
	// Monic quartic:
	//   x^4 + a x^3 + b x^2 + c x + d = 0.
	//
	// We use the depressed-quartic Ferrari form with:
	//   x = y - a/4
	//   y^4 + p y^2 + q y + r = 0
	//
	// Branches are deterministic: branch_0..branch_3 follow the ordered
	// ± combinations in the formulas below with principal sqrt/cbrt branches.
	a := coeffOrZero(coeffs, 3)
	b := coeffOrZero(coeffs, 2)
	c := coeffOrZero(coeffs, 1)
	d := coeffOrZero(coeffs, 0)

	a2 := rootRatMul(a, a)
	a3 := rootRatMul(a2, a)
	a4 := rootRatMul(a2, a2)

	p := rootRatSub(b, rootRatQuo(rootRatMul(big.NewRat(3, 1), a2), big.NewRat(8, 1)))
	q := rootRatAdd(rootRatSub(c, rootRatQuo(rootRatMul(a, b), big.NewRat(2, 1))), rootRatQuo(a3, big.NewRat(8, 1)))
	r := rootRatAdd(
		rootRatSub(d, rootRatQuo(rootRatMul(a, c), big.NewRat(4, 1))),
		rootRatSub(rootRatQuo(rootRatMul(a2, b), big.NewRat(16, 1)), rootRatQuo(rootRatMul(big.NewRat(3, 1), a4), big.NewRat(256, 1))),
	)

	// Ferrari auxiliaries.
	// P = -p^2/12 - r
	// Q = -p^3/108 + p r/3 - q^2/8
	P := rootRatSub(rootRatNeg(rootRatQuo(rootRatMul(p, p), big.NewRat(12, 1))), r)
	Q := rootRatAdd(
		rootRatAdd(rootRatNeg(rootRatQuo(rootRatMul(rootRatMul(p, p), p), big.NewRat(108, 1))), rootRatQuo(rootRatMul(p, r), big.NewRat(3, 1))),
		rootRatNeg(rootRatQuo(rootRatMul(q, q), big.NewRat(8, 1))),
	)

	pExpr := ratExpr(p)
	qExpr := ratExpr(q)
	PExpr := ratExpr(P)
	QExpr := ratExpr(Q)
	aOver4Expr := ratExpr(rootRatQuo(a, big.NewRat(4, 1)))

	// q = 0: the depressed quartic is y^4 + p y^2 + r, a quadratic in y^2. Ferrari's sign pairing
	// below runs through 2q/W, so it says nothing when q = 0: the resolvent root it picks can make
	// W = 0 (0/0), or give two values that are not roots at all (Ferratica-jkxx7: the
	// residue polynomial 32z^4 - 32z^3 + 24z^2 - 8z + 1 of (1+x+x^2+x^3)/(1+x^4)).
	if q.Sign() == 0 {
		return depressedBiquadraticRoots(p, r, rootRatNeg(rootRatQuo(a, big.NewRat(4, 1))))
	}

	// y = -5p/6 + t, where t = U - P/(3U) is Cardano's root of t^3 + P t + Q = 0 (U^3 = R). Any
	// root of that cubic serves, and W = sqrt(p + 2y) is nonzero for every one of them when q != 0
	// (at y = -p/2 the Ferrari resolvent equals -q^2/8). Prefer, in order:
	//   - a rational root: the Galois group of the quartic then lies in D4 and the roots need
	//     square roots only, with no cube root of a complex number;
	//   - t = cbrt(-Q) when P = 0, where Cardano's U can be 0 and -P/(3U) would divide by it;
	//   - Cardano's formula.
	var yExpr string
	yP := "-(5/6)*(" + pExpr + ") + "
	if p.Sign() == 0 {
		yP = ""
	}
	if t0, ok := cubicRationalRoot(P, Q); ok {
		yExpr = ratExpr(rootRatAdd(rootRatNeg(rootRatQuo(rootRatMul(big.NewRat(5, 1), p), big.NewRat(6, 1))), t0))
	} else if P.Sign() == 0 {
		yExpr = fmt.Sprintf("%scbrt(%s)", yP, ratExpr(rootRatNeg(Q)))
	} else {
		RExpr := fmt.Sprintf("-(%s)/2 + sqrt((%s)^2/4 + (%s)^3/27)", QExpr, QExpr, PExpr)
		UExpr := fmt.Sprintf("cbrt(%s)", RExpr)
		yExpr = fmt.Sprintf("%s(%s) - (%s)/(3*(%s))", yP, UExpr, PExpr, UExpr)
	}
	wP, sP := "("+pExpr+") + ", "3*("+pExpr+") + " // nothing for p = 0
	if p.Sign() == 0 {
		wP, sP = "", ""
	}
	WExpr := fmt.Sprintf("sqrt(%s2*(%s))", wP, yExpr)

	sPlusExpr := fmt.Sprintf("-(%s2*(%s) + 2*(%s)/(%s))", sP, yExpr, qExpr, WExpr)
	sMinusExpr := fmt.Sprintf("-(%s2*(%s) - 2*(%s)/(%s))", sP, yExpr, qExpr, WExpr)
	shiftExpr := fmt.Sprintf("-(%s) + ", aOver4Expr)
	if a.Sign() == 0 {
		shiftExpr = ""
	}

	r0 := fmt.Sprintf("%s((%s) + sqrt(%s))/2", shiftExpr, WExpr, sPlusExpr)
	r1 := fmt.Sprintf("%s((%s) - sqrt(%s))/2", shiftExpr, WExpr, sPlusExpr)
	r2 := fmt.Sprintf("%s(-(%s) + sqrt(%s))/2", shiftExpr, WExpr, sMinusExpr)
	r3 := fmt.Sprintf("%s(-(%s) - sqrt(%s))/2", shiftExpr, WExpr, sMinusExpr)

	return ExactRootExpressionResult{
		Supported: true,
		Roots: []ExactRootExpression{
			{Expr: r0, Branch: "branch_0"},
			{Expr: r1, Branch: "branch_1"},
			{Expr: r2, Branch: "branch_2"},
			{Expr: r3, Branch: "branch_3"},
		},
	}
}

// depressedBiquadraticRoots returns shift ± sqrt(Y), Y = (-p ± sqrt(p^2 - 4r))/2: the roots of
// (z - shift)^4 + p (z - shift)^2 + r.
func depressedBiquadraticRoots(p, r, shift *big.Rat) ExactRootExpressionResult {
	disc := rootRatSub(rootRatMul(p, p), rootRatMul(big.NewRat(4, 1), r))
	minusP := rootRatNeg(p)
	y1 := fmt.Sprintf("(%s + sqrt(%s))/2", ratExpr(minusP), ratExpr(disc))
	y2 := fmt.Sprintf("(%s - sqrt(%s))/2", ratExpr(minusP), ratExpr(disc))
	prefix := ""
	if shift.Sign() != 0 {
		prefix = ratExpr(shift) + " + "
	}
	roots := []ExactRootExpression{
		{Expr: fmt.Sprintf("%ssqrt(%s)", prefix, y1), Branch: "branch_0"},
		{Expr: fmt.Sprintf("%s(-sqrt(%s))", prefix, y1), Branch: "branch_1"},
		{Expr: fmt.Sprintf("%ssqrt(%s)", prefix, y2), Branch: "branch_2"},
		{Expr: fmt.Sprintf("%s(-sqrt(%s))", prefix, y2), Branch: "branch_3"},
	}
	if shift.Sign() == 0 {
		roots[1].Expr = fmt.Sprintf("-sqrt(%s)", y1)
		roots[3].Expr = fmt.Sprintf("-sqrt(%s)", y2)
	}
	return ExactRootExpressionResult{Supported: true, Roots: roots}
}

// cubicRationalRoot returns a rational root of t^3 + P t + Q, if one exists. The cubic is monic
// with rational coefficients, so its linear factors over Q are its rational roots.
func cubicRationalRoot(P, Q *big.Rat) (*big.Rat, bool) {
	cubic := NewPolyOverFieldMonomial("t", NewRationalOne(), 3)
	if P.Sign() != 0 {
		cubic = cubic.Add(NewPolyOverFieldMonomial("t", NewRationalConst(P), 1))
	}
	if Q.Sign() != 0 {
		cubic = cubic.Add(NewPolyOverFieldConst(NewRationalConst(Q)))
	}
	if Q.Sign() == 0 {
		return new(big.Rat), true // t = 0
	}
	factors, err := FactorUnivariateQ(cubic)
	if err != nil {
		return nil, false
	}
	for _, f := range factors {
		if f == nil || f.Degree() != 1 {
			continue
		}
		coeffs, deg, ok, _ := monicConstantCoefficients(f)
		if !ok || deg != 1 {
			continue
		}
		return rootRatNeg(coeffOrZero(coeffs, 0)), true
	}
	return nil, false
}

func buildBinomialRoots(deg int, c *big.Rat) ExactRootExpressionResult {
	if c == nil {
		return ExactRootExpressionResult{Supported: false, Reason: "missing constant term"}
	}
	minusC := new(big.Rat).Neg(new(big.Rat).Set(c))
	mExpr := ratExpr(minusC)

	switch deg {
	case 1:
		return ExactRootExpressionResult{Supported: true, Roots: []ExactRootExpression{{Expr: mExpr, Branch: "branch_0"}}}
	case 2:
		return ExactRootExpressionResult{Supported: true, Roots: []ExactRootExpression{{Expr: fmt.Sprintf("sqrt(%s)", mExpr), Branch: "branch_0"}, {Expr: fmt.Sprintf("-sqrt(%s)", mExpr), Branch: "branch_1"}}}
	case 3:
		// The real cube root of -c, printed so that the principal cbrt has that value
		// (Ferratica-2je1n): RealPart and ImagPart below are real only for a real r.
		r := realCbrtOfRatText(minusC)
		omega := "(-1 + sqrt(-3))/2"
		omega2 := "(-1 - sqrt(-3))/2"
		// r is the real cube root of the rational -c, so ω·r and ω²·r are
		// conjugates with real part -r/2 and imaginary parts ±√3·r/2.
		re := fmt.Sprintf("-(%s)/2", r)
		im := fmt.Sprintf("sqrt(3)*(%s)/2", r)
		return ExactRootExpressionResult{Supported: true, Roots: []ExactRootExpression{
			{Expr: r, Branch: "branch_0", RealPart: r, ImagPart: "0"},
			{Expr: fmt.Sprintf("(%s)*(%s)", omega, r), Branch: "branch_1", RealPart: re, ImagPart: im},
			{Expr: fmt.Sprintf("(%s)*(%s)", omega2, r), Branch: "branch_2", RealPart: re, ImagPart: "-" + im},
		}}
	case 4:
		r := fmt.Sprintf("(%s)^(1/4)", mExpr)
		i := "sqrt(-1)"
		return ExactRootExpressionResult{Supported: true, Roots: []ExactRootExpression{{Expr: r, Branch: "branch_0"}, {Expr: "-" + r, Branch: "branch_1"}, {Expr: fmt.Sprintf("%s*(%s)", i, r), Branch: "branch_2"}, {Expr: fmt.Sprintf("-%s*(%s)", i, r), Branch: "branch_3"}}}
	default:
		base := fmt.Sprintf("(%s)^(1/%d)", mExpr, deg)
		roots := make([]ExactRootExpression, 0, deg)
		for k := 0; k < deg; k++ {
			roots = append(roots, ExactRootExpression{
				Expr:   fmt.Sprintf("(%s)*omega(%d,%d)", base, deg, k),
				Branch: fmt.Sprintf("branch_%d", k),
			})
		}
		return ExactRootExpressionResult{Supported: true, Roots: roots}
	}
}

func coeffOrZero(coeffs map[int]*big.Rat, exp int) *big.Rat {
	if c, ok := coeffs[exp]; ok && c != nil {
		return new(big.Rat).Set(c)
	}
	return big.NewRat(0, 1)
}

func rootRatAdd(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Add(new(big.Rat).Set(a), new(big.Rat).Set(b))
}

func rootRatSub(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Sub(new(big.Rat).Set(a), new(big.Rat).Set(b))
}

func rootRatMul(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Mul(new(big.Rat).Set(a), new(big.Rat).Set(b))
}

func rootRatQuo(a, b *big.Rat) *big.Rat {
	return new(big.Rat).Quo(new(big.Rat).Set(a), new(big.Rat).Set(b))
}

func rootRatNeg(a *big.Rat) *big.Rat {
	return new(big.Rat).Neg(new(big.Rat).Set(a))
}

func ratExpr(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.Denom().Cmp(big.NewInt(1)) == 0 {
		return r.Num().String()
	}
	return r.String()
}
