package polynomial

// Half-integer powers of a + R*cosh(w), by Legendre's E and F, and the hyperbolic integrands that reduce to
// them (RUBI 6.7 miscellaneous hyperbolic, batch 25). Post-failure route, outermost request only.
//
// CLASS (all with u = alpha*x + beta, every x-free symbol a parameter, q a half-integer, i.e. 2q odd):
//  1. x * sinh(u) * cosh(u)^m and x * cosh(u) * sinh(u)^m (m a half-integer; sech and csch spelled as the negative
//     powers), by parts down to the x-free power cosh(u)^(m+1), sinh(u)^(m+1);
//  2. (a*cosh(u) + b*sinh(u))^q and (a0 + b*cosh(u) + c*sinh(u))^q;
//  3. (a0 + b*cosh(u)*sinh(u))^q, the double angle b*cosh(u)*sinh(u) = (b/2) sinh(2u).
//
// MATHEMATICS.
//  1. Normal form. Every base is written A = a0 + R0*cosh(w) with w affine in x. a*cosh u + b*sinh u =
//     R0*cosh(u + phi) for R0^2 = a^2 - b^2 and phi = log((a+b)/R0) (then exp(phi) = (a+b)/R0, cosh(phi) =
//     a/R0, sinh(phi) = b/R0, an identity for every choice of the root R0). sinh(z) = -i*cosh(z + i*pi/2) (so
//     sinh u = -i cosh(u + i pi/2) and b*cosh u*sinh u = (b/2) sinh(2u) = -(i b/2) cosh(2u + i pi/2)).
//  2. The base cases (NIST Handbook 19.2.4, 19.2.5 with cos(i w) = cosh(w), and a + b cos(theta) = (a+b)(1 - k^2
//     sin^2(theta/2)) for k^2 = 2b/(a+b)):
//        int (a0 + R0 cosh w)^(1/2) dw  = -2 i sqrt(a0+R0) E(i w/2 | 2 R0/(a0+R0)),
//        int (a0 + R0 cosh w)^(-1/2) dw = -2 i F(i w/2 | 2 R0/(a0+R0)) / sqrt(a0+R0).
//     sqrt(a0+R0) is written N = sqrt(A)/sqrt(A/(a0+R0)), which is a locally constant square root of a0+R0:
//     A/(a0+R0) = 1 + (2 R0/(a0+R0)) sinh^2(w/2) is exactly the radicand of the Legendre integrand, so
//     d/dw of the answer is sqrt(A) (resp. 1/sqrt(A)) with the radical of the INTEGRAND, a branch-exact identity.
//  3. The recurrence. With A = a0 + R0 cosh w, cosh w = (A - a0)/R0 and sinh^2 w = ((A - a0)^2 - R0^2)/R0^2,
//        d/dw [R0 sinh(w) A^m] = (m+1) A^(m+1) - a0 (2m+1) A^m + m (a0^2 - R0^2) A^(m-1),
//     so the integrals J_q = int A^q dw satisfy
//        (m+1) J_(m+1) = R0 sinh(w) A^m + a0 (2m+1) J_m - m (a0^2 - R0^2) J_(m-1),
//     which gives every odd multiple of 1/2 from J_(1/2), J_(-1/2) (upward, and downward for m != 0 as
//        m (a0^2 - R0^2) J_(m-1) = R0 sinh(w) A^m + a0 (2m+1) J_m - (m+1) J_(m+1)).
//  4. By parts, for C one of cosh, sinh and C' its derivative: int x C'(u) C(u)^m dx = x C^(m+1)/((m+1) alpha) -
//     (1/((m+1) alpha)) int C^(m+1) dx.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides. A decline is
// "not handled", never a verdict (a0^2 = R0^2, the degenerate base, is declined, as is any spelling outside the
// class).

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hcpTriple is elem + e*E + f*F with e, f, elem source texts ("0" for none).
type hcpTriple struct{ elem, e, f string }

func hcpZ(s string) bool { return s == "" || s == "0" }

func hcpSum(a, b string) string {
	switch {
	case hcpZ(a):
		return b
	case hcpZ(b):
		return a
	}
	return "(" + a + "+" + b + ")"
}

func hcpProd(a, b string) string {
	if hcpZ(a) || hcpZ(b) {
		return "0"
	}
	return "(" + a + ")*(" + b + ")"
}

func hcpRat(r *big.Rat) string {
	if r.IsInt() {
		return "(" + r.Num().String() + ")"
	}
	return "(" + r.Num().String() + "/" + r.Denom().String() + ")"
}

func (t hcpTriple) scale(k string) hcpTriple {
	return hcpTriple{hcpProd(k, t.elem), hcpProd(k, t.e), hcpProd(k, t.f)}
}

func (t hcpTriple) plus(o hcpTriple) hcpTriple {
	return hcpTriple{hcpSum(t.elem, o.elem), hcpSum(t.e, o.e), hcpSum(t.f, o.f)}
}

// hcpBase is A = a0 + R0*cosh(w) with w affine in x, every field a source text.
type hcpBase struct {
	A, a0, R0, w, w1 string
	recip            string // 1/A as the integrand spells it, when its square root is the one the integrand has
	memo             map[int]hcpTriple
}

func (b *hcpBase) mParam() string {
	if hcpZ(b.a0) {
		return "2"
	}
	return "2*(" + b.R0 + ")/((" + b.a0 + ")+(" + b.R0 + "))"
}

func (b *hcpBase) apr() string {
	if hcpZ(b.a0) {
		return "(" + b.R0 + ")"
	}
	return "((" + b.a0 + ")+(" + b.R0 + "))"
}

func (b *hcpBase) nroot() string {
	return "(" + b.power(big.NewRat(1, 2)) + "/sqrt((" + b.A + ")/" + b.apr() + "))"
}

// power is A^m for a half-integer m, in the square root the integrand is written with: sqrt(A), or 1/sqrt(1/A) when
// recip is set. The derivative of the answer holds for either root, because (1/sqrt(1/A))^2 = A.
func (b *hcpBase) power(m *big.Rat) string {
	if b.recip != "" {
		return "(" + b.recip + ")^" + hcpRat(new(big.Rat).Neg(m))
	}
	if m.Cmp(big.NewRat(1, 2)) == 0 {
		return "sqrt(" + b.A + ")"
	}
	return "(" + b.A + ")^" + hcpRat(m)
}

// delta is a0^2 - R0^2.
func (b *hcpBase) delta() string {
	if hcpZ(b.a0) {
		return "(-(" + b.R0 + ")^2)"
	}
	return "((" + b.a0 + ")^2-(" + b.R0 + ")^2)"
}

// tm is R0*sinh(w)*A^m.
func (b *hcpBase) tm(m *big.Rat) string {
	return "(" + b.R0 + ")*sinh(" + b.w + ")*" + b.power(m)
}

// J returns int A^(n/2) dw (n odd) as elem + e*E + f*F, E and F the elliptic calls in w.
func (b *hcpBase) J(n int) hcpTriple {
	if b.memo == nil {
		b.memo = map[int]hcpTriple{}
	}
	if t, ok := b.memo[n]; ok {
		return t
	}
	var out hcpTriple
	switch {
	case n == 1:
		out = hcpTriple{"0", "(-2*i*" + b.nroot() + ")", "0"}
	case n == -1:
		out = hcpTriple{"0", "0", "(-2*i/" + b.nroot() + ")"}
	case n > 1:
		// (m+1) J_(m+1) = T_m + a0 (2m+1) J_m - m delta J_(m-1), m = (n-2)/2.
		m := big.NewRat(int64(n-2), 2)
		jm, jm1 := b.J(n-2), b.J(n-4)
		acc := hcpTriple{b.tm(m), "0", "0"}
		if !hcpZ(b.a0) {
			acc = acc.plus(jm.scale("(" + b.a0 + ")*" + hcpRat(new(big.Rat).Add(new(big.Rat).Mul(m, big.NewRat(2, 1)), big.NewRat(1, 1)))))
		}
		acc = acc.plus(jm1.scale("(-1)*" + hcpRat(m) + "*" + b.delta()))
		out = acc.scale(hcpRat(new(big.Rat).Inv(new(big.Rat).Add(m, big.NewRat(1, 1)))))
	default:
		// J_(m-1) = [T_m + a0 (2m+1) J_m - (m+1) J_(m+1)]/(m delta), m = (n+2)/2.
		m := big.NewRat(int64(n+2), 2)
		jp, jm := b.J(n+4), b.J(n+2)
		acc := jp.scale("(-1)*" + hcpRat(new(big.Rat).Add(m, big.NewRat(1, 1))))
		if !hcpZ(b.a0) {
			acc = acc.plus(jm.scale("(" + b.a0 + ")*" + hcpRat(new(big.Rat).Add(new(big.Rat).Mul(m, big.NewRat(2, 1)), big.NewRat(1, 1)))))
		}
		acc = acc.plus(hcpTriple{b.tm(m), "0", "0"})
		out = acc.scale("1/(" + hcpRat(m) + "*" + b.delta() + ")")
	}
	b.memo[n] = out
	return out
}

// Answer is int A^(n/2) dx = (1/w1) * J(n) with the elliptic calls written out.
func (b *hcpBase) Answer(n int) string {
	t := b.J(n)
	parts := []string{}
	if !hcpZ(t.elem) {
		parts = append(parts, t.elem)
	}
	if !hcpZ(t.e) {
		parts = append(parts, "("+t.e+")*elliptic_e(i*("+b.w+")/2,"+b.mParam()+")")
	}
	if !hcpZ(t.f) {
		parts = append(parts, "("+t.f+")*elliptic_f(i*("+b.w+")/2,"+b.mParam()+")")
	}
	if len(parts) == 0 {
		return "0"
	}
	return "(" + strings.Join(parts, "+") + ")/(" + b.w1 + ")"
}

// hcpFactors is an integrand read as coef * x^xpow * prod F(u)^e, F in sinh, cosh, sech, csch, plus at most one
// sum factor S^e.
type hcpFactors struct {
	xpow  *big.Rat
	coef  []ast.Expr
	hyp   map[string]*big.Rat // sinh, cosh -> exponent (sech, csch folded in as the negative powers)
	arg   ast.Expr
	sum   ast.Expr
	sumEx *big.Rat
	// cschRoot: a fractional power of csch(u) occurs, so the integrand's square root is sqrt(csch(u)), not sqrt(sinh(u)).
	cschRoot bool
}

func newHcpFactors() *hcpFactors {
	return &hcpFactors{xpow: new(big.Rat), hyp: map[string]*big.Rat{"sinh": new(big.Rat), "cosh": new(big.Rat)}}
}

func (f *hcpFactors) addArg(a ast.Expr) bool {
	if f.arg == nil {
		f.arg = a
		return true
	}
	return sfbpKey(f.arg) == sfbpKey(a)
}

// hcpCollect reads e^mult into f; false for anything outside the class.
func hcpCollect(e ast.Expr, variable string, mult *big.Rat, f *hcpFactors) bool {
	if !containsVariable(e, variable) {
		if mult.Cmp(big.NewRat(1, 1)) == 0 {
			f.coef = append(f.coef, cloneExprAST(e))
		} else {
			f.coef = append(f.coef, ast.NewPower(cloneExprAST(e), ast.NewNumberLiteral(new(big.Rat).Set(mult))))
		}
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name != variable {
			return false
		}
		f.xpow.Add(f.xpow, mult)
		return true
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus || !mult.IsInt() {
			return false
		}
		if mult.Num().Bit(0) == 1 {
			f.coef = append(f.coef, ast.NewInteger(big.NewInt(-1)))
		}
		return hcpCollect(n.Expr, variable, mult, f)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return hcpCollect(n.Left, variable, mult, f) && hcpCollect(n.Right, variable, mult, f)
		case ast.BinaryDiv:
			return hcpCollect(n.Left, variable, mult, f) && hcpCollect(n.Right, variable, new(big.Rat).Neg(mult), f)
		case ast.BinaryPow:
			r, ok := ratOfExpr(n.Right)
			if !ok {
				return false
			}
			return hcpCollect(n.Left, variable, new(big.Rat).Mul(mult, r), f)
		case ast.BinaryAdd, ast.BinarySub:
			if f.sum != nil {
				return false
			}
			f.sum, f.sumEx = e, new(big.Rat).Set(mult)
			return true
		}
		return false
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		name := strings.ToLower(n.Callee.Name)
		switch name {
		case "sqrt":
			return hcpCollect(n.Args[0], variable, new(big.Rat).Mul(mult, big.NewRat(1, 2)), f)
		case "sinh", "cosh":
			if !f.addArg(n.Args[0]) {
				return false
			}
			f.hyp[name].Add(f.hyp[name], mult)
			return true
		case "csch", "sech":
			if !f.addArg(n.Args[0]) {
				return false
			}
			f.cschRoot = f.cschRoot || (name == "csch" && !mult.IsInt())
			dual := map[string]string{"csch": "sinh", "sech": "cosh"}[name]
			f.hyp[dual].Sub(f.hyp[dual], mult)
			return true
		}
	}
	return false
}

func hcpCoefProduct(coef []ast.Expr) string {
	if len(coef) == 0 {
		return "1"
	}
	parts := make([]string, len(coef))
	for i, c := range coef {
		parts[i] = "(" + strings.TrimSpace(formatExpr(c)) + ")"
	}
	return strings.Join(parts, "*")
}

func hcpIsHalfOdd(r *big.Rat) bool {
	return r != nil && !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) == 0
}

func hcpHalfIndex(r *big.Rat) int { return int(new(big.Rat).Mul(r, big.NewRat(2, 1)).Num().Int64()) }

// hcpSumTerms splits a sum into its terms with signs.
func hcpSumTerms(e ast.Expr, sign int, out *[]ast.Expr) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryAdd {
			hcpSumTerms(n.Left, sign, out)
			hcpSumTerms(n.Right, sign, out)
			return
		}
		if n.Op == ast.BinarySub {
			hcpSumTerms(n.Left, sign, out)
			hcpSumTerms(n.Right, -sign, out)
			return
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			hcpSumTerms(n.Expr, -sign, out)
			return
		}
	}
	if sign < 0 {
		*out = append(*out, ast.NewMul(ast.NewInteger(big.NewInt(-1)), cloneExprAST(e)))
		return
	}
	*out = append(*out, e)
}

// hcpUnit is the affine argument u = alpha*x + beta as source texts.
type hcpUnit struct {
	u, alpha string
}

func hcpAffine(arg ast.Expr, variable string) (hcpUnit, bool) {
	alpha, _, ok := invTrigAffine(arg, variable)
	if !ok {
		return hcpUnit{}, false
	}
	return hcpUnit{u: "(" + strings.TrimSpace(formatExpr(arg)) + ")", alpha: "(" + strings.TrimSpace(formatExpr(alpha)) + ")"}, true
}

// hcpSumBase reads a sum of constant, cosh(u), sinh(u), cosh(u)*sinh(u) terms into the normal form A = a0 + R0 cosh(w).
func hcpSumBase(sum ast.Expr, variable string) (*hcpBase, bool) {
	var terms []ast.Expr
	hcpSumTerms(sum, 1, &terms)
	var arg ast.Expr
	coefs := map[string][]ast.Expr{}
	for _, t := range terms {
		f := newHcpFactors()
		if !hcpCollect(t, variable, big.NewRat(1, 1), f) || f.sum != nil || f.xpow.Sign() != 0 {
			return nil, false
		}
		s, c := f.hyp["sinh"], f.hyp["cosh"]
		one := big.NewRat(1, 1)
		kind := ""
		switch {
		case s.Sign() == 0 && c.Sign() == 0:
			kind = "const"
		case s.Sign() == 0 && c.Cmp(one) == 0:
			kind = "cosh"
		case c.Sign() == 0 && s.Cmp(one) == 0:
			kind = "sinh"
		case c.Cmp(one) == 0 && s.Cmp(one) == 0:
			kind = "cs"
		default:
			return nil, false
		}
		if kind != "const" {
			if arg != nil && sfbpKey(arg) != sfbpKey(f.arg) {
				return nil, false
			}
			arg = f.arg
		}
		coefs[kind] = append(coefs[kind], ast.Expr(nil))
		coefs[kind][len(coefs[kind])-1] = ast.Expr(ast.NewNumberLiteral(big.NewRat(1, 1)))
		cs := hcpCoefProduct(f.coef)
		parsed := mustParseOrNil(cs)
		if parsed == nil {
			return nil, false
		}
		coefs[kind][len(coefs[kind])-1] = parsed
	}
	if arg == nil {
		return nil, false
	}
	un, ok := hcpAffine(arg, variable)
	if !ok {
		return nil, false
	}
	sumText := func(k string) string {
		if len(coefs[k]) == 0 {
			return "0"
		}
		parts := make([]string, len(coefs[k]))
		for i, c := range coefs[k] {
			parts[i] = "(" + strings.TrimSpace(formatExpr(c)) + ")"
		}
		return "(" + strings.Join(parts, "+") + ")"
	}
	aText, bText, cText, dText := sumText("const"), sumText("cosh"), sumText("sinh"), sumText("cs")
	A := "(" + strings.TrimSpace(formatExpr(sum)) + ")"
	switch {
	case hcpZ(dText) && (!hcpZ(bText) || !hcpZ(cText)):
		R0 := "sqrt((" + bText + ")^2-(" + cText + ")^2)"
		if hcpZ(bText) {
			R0 = "sqrt(-(" + cText + ")^2)"
		}
		phi := "log((" + bText + "+" + cText + ")/" + R0 + ")"
		return &hcpBase{A: A, a0: aText, R0: R0, w: un.u + "+" + phi, w1: un.alpha}, true
	case !hcpZ(dText) && hcpZ(bText) && hcpZ(cText):
		return &hcpBase{A: A, a0: aText, R0: "(-i*" + dText + "/2)", w: "2*" + un.u + "+i*pi/2", w1: "(2*" + un.alpha + ")"}, true
	}
	return nil, false
}

// hcpAnswer is the antiderivative for the integrands of the file comment, "" when the integrand is outside it.
func hcpAnswer(parsed ast.Expr, variable string) (string, bool) {
	f := newHcpFactors()
	if !hcpCollect(parsed, variable, big.NewRat(1, 1), f) {
		return "", false
	}
	coef := hcpCoefProduct(f.coef)
	s, c := f.hyp["sinh"], f.hyp["cosh"]
	one := big.NewRat(1, 1)
	if f.sum != nil {
		// coef * S^q with no other x dependence.
		if f.xpow.Sign() != 0 || s.Sign() != 0 || c.Sign() != 0 || !hcpIsHalfOdd(f.sumEx) {
			return "", false
		}
		base, ok := hcpSumBase(f.sum, variable)
		if !ok {
			return "", false
		}
		return "(" + coef + ")*(" + base.Answer(hcpHalfIndex(f.sumEx)) + ")", true
	}
	if f.arg == nil || f.xpow.Cmp(one) != 0 {
		return "", false
	}
	un, ok := hcpAffine(f.arg, variable)
	if !ok {
		return "", false
	}
	var name string
	var m *big.Rat
	switch {
	case s.Cmp(one) == 0 && hcpIsHalfOdd(c):
		name, m = "cosh", c
	case c.Cmp(one) == 0 && hcpIsHalfOdd(s):
		name, m = "sinh", s
	default:
		return "", false
	}
	q := new(big.Rat).Add(m, one)
	base := &hcpBase{A: "(" + name + "(" + strings.TrimSpace(formatExpr(f.arg)) + "))", a0: "0", R0: "1", w: un.u, w1: un.alpha}
	if name == "sinh" {
		base.R0, base.w = "(-i)", un.u+"+i*pi/2"
		base.w1 = un.alpha
		if f.cschRoot {
			// sqrt(csch(u)) = -1/sqrt(sinh(u)) for real u < 0 (Corless-Jeffrey p.32, Ferratica-uvrv3). For
			// cosh(u) > 0 the two roots agree.
			base.recip = "csch(" + strings.TrimSpace(formatExpr(f.arg)) + ")"
		}
	}
	qa := "(" + hcpRat(q) + "*" + un.alpha + ")"
	k := hcpHalfIndex(q)
	return "(" + coef + ")*(" + variable + "*" + base.power(q) + "/" + qa + "-(" + base.Answer(k) + ")/" + qa + ")", true
}

func hyperbolicCoshPowerFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(expr, "sinh") && !strings.Contains(expr, "cosh") && !strings.Contains(expr, "sech") && !strings.Contains(expr, "csch") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := hcpRun(parsed, variable)
	if !ok {
		return nil, false
	}
	if _, perr := parser.Parse(answer); len(perr) > 0 {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "hyperbolic-cosh-power not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "Normal form A = a0 + R0 cosh(w), the half-integer powers by Legendre E and F (NIST Handbook 19.2.4, 19.2.5 with cos(i w) = " +
		"cosh w) and the recurrence in the exponent, by parts for x times a hyperbolic radical; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-cosh-power-elliptic", "Hyperbolic Radical Elliptic Reduction", reason), true
}

func hcpRun(parsed ast.Expr, variable string) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			answer, ok = "", false
		}
	}()
	return hcpAnswer(parsed, variable)
}

// hcpSkipsCore reports x * (hyperbolic radical) spelled with sech or csch: the exact core grinds for minutes on the
// algebraic tower of sqrt(sech(u)) before it declines (RUBI 6.7 x*sinh(u)*sech(u)^(3/2)), so the request goes straight to the
// post-failure chain, where the by-parts route answers. Only the by-parts shape of the file comment is skipped.
func hcpSkipsCore(expr, variable string) bool {
	if !strings.Contains(expr, "sech") && !strings.Contains(expr, "csch") && !strings.Contains(expr, "sinh") && !strings.Contains(expr, "cosh") {
		return false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	f := newHcpFactors()
	if !hcpCollect(parsed, variable, big.NewRat(1, 1), f) {
		return false
	}
	one := big.NewRat(1, 1)
	if f.sum != nil {
		// A half-integer power of a + b*cosh(u) + c*sinh(u) with every coefficient a parameter: the exact core spends minutes on
		// the algebraic tower (the fifth and seventh half-powers) before the post-failure route answers.
		if f.xpow.Sign() != 0 || f.hyp["sinh"].Sign() != 0 || f.hyp["cosh"].Sign() != 0 || !hcpIsHalfOdd(f.sumEx) {
			return false
		}
		// Only with symbolic coefficients (two parameters at least): a numeric b, c can make the sum a perfect exponential
		// (cosh(x) + sinh(x) = exp(x)), which the exact core answers elementarily.
		if len(extractSymbolicParams(parsed, variable)) < 2 {
			return false
		}
		if _, ok := hcpSumBase(f.sum, variable); !ok {
			return false
		}
		// a^2 = b^2 - c^2 degenerates the curve: the rotated-amplitude candidate of the pre-exact stage answers it
		// elementarily in a fraction of a second ((b*cosh(x)+c*sinh(x)+sqrt(b^2-c^2))^(5/2), RUBI 6.7.1, batch 17), and
		// skipping the core would skip that stage.
		if _, rotated := tryIntegrateRotatedAmplitudePowerHyperbolic(parsed, variable); rotated {
			return false
		}
		return true
	}
	if !strings.Contains(expr, "sech") && !strings.Contains(expr, "csch") {
		return false
	}
	if f.arg == nil || f.xpow.Cmp(one) != 0 {
		return false
	}
	s, c := f.hyp["sinh"], f.hyp["cosh"]
	return (s.Cmp(one) == 0 && hcpIsHalfOdd(c)) || (c.Cmp(one) == 0 && hcpIsHalfOdd(s))
}
