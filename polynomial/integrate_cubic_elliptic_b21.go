package polynomial

// A rational function times a square root of a CUBIC polynomial of x, reduced to Legendre's incomplete elliptic
// integrals F, E, Pi (RUBI batch 21, genus-1 integrals over y^2 = cubic). Post-failure route, outermost request
// only; the sibling of integrate_quartic_elliptic_b20.go for a root at infinity.
//
// CLASS. integrand = sum of terms c * A(x) * prod_i P_i(x)^(r_i) (c free of x, A rational in x over Q(params), each
// r_i a half-integer) with the bases P_i polynomials of degrees d_i, sum d_i = 3, B = prod P_i having three distinct
// roots. Each P_i^(r_i) = P_i^(n_i) sqrt(P_i), n_i = r_i - 1/2, and with yloc = prod sqrt(P_i) AS THE USER WROTE IT
// the term is G(x)/yloc with G = c A prod P_i^(n_i + 1): two radicals sqrt(L) sqrt(Q) need no merged radical, since
// the ratio of yloc to the principal root of B is only ever used through E^2 = constant (Corless-Jeffrey, Thm 1).
// Constant radicals of the integrand (sqrt(3), 2^(2/3), a^(1/3), (b/a)^(1/3), ...) are abstracted to K symbols and
// restored in the finished answer; the roots of B come from integrate_cubic_elliptic_b21_roots.go.
//
// MATHEMATICS. B = lc (x-e0)(x-e1)(x-e2). The affine map w = (x - e0)/alpha, alpha = e1 - e0 (the Mobius map of
// integrate_quartic_elliptic_b20.go with the fourth branch point at infinity) sends e0, e1, e2 to 0, 1, 1/m with
// m = alpha/(e2 - e0), and x - e0 = alpha w, x - e1 = -alpha (1-w), x - e2 = -(e2-e0)(1 - m w), so
//   Yw^2 := w (1-w)(1 - m w) = prod(x - e_i)/(alpha^2 (e2 - e0)),
// E = Yw/yloc has E^2 = 1/(lc alpha^2 (e2-e0)), a constant. G dx/yloc = E g(w) dw/Yw with g(w) = alpha G(e0 + alpha w),
// and dw/Yw = 2 dphi/Delta (sin phi = sqrt(w), Delta = sqrt(1 - m w)): NIST Handbook 19.2.4 (F), 19.2.5 (E), 19.2.7
// (Pi) and 19.29 (the reduction), executed by `ellipticReduce` / `ellipticParts.answer` of the one-radical engine
// (Hermite part, F, E, Pi at the other poles). The unit test checks the affine identities and the
// reduction numerically.
//
// ACCEPTANCE. verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides, then the real-axis
// check; a decline is "not handled", never a verdict. CLAUDE.md section 7: stand-in symbols (roots of one base,
// constant radicals) are independent indeterminates, their algebraic relations unused; the formulas are rational in
// them and specialise wherever no denominator vanishes, and the certificate refutes any failure. The six
// assignments of the roots to (e0, e1, e2) are tried in turn.

import (
	"fmt"
	"math/big"
	"os"
	"runtime/debug"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// ceWorkLimit is the ekCtx work limit of one assignment; a deterministic guard, never a verdict.
const ceWorkLimit = 3000000

// ceTerm is one term c * A(x) * prod P_i^(n_i) sqrt(P_i).
type ceTerm struct {
	c     ast.Expr
	ngen  ekPoly // numerator of A apart from the linear factors
	dgen  ekPoly // denominator of A apart from the linear factors
	lins  []ceLin
	bases []*ceBase
	n     []int
}

// ceLin is the linear factor (c0 + c1 x)^k of A, k signed. Linear factors are kept apart so that no polynomial
// gcd over the large field is run on them (their coprimality with the rest is tested by evaluation).
type ceLin struct {
	c0, c1 *RationalFunc
	k      int
}

// ceFactorSet accumulates A = ngen/dgen * prod lins.
type ceFactorSet struct {
	ngen, dgen ekPoly
	lins       []ceLin
}

// addPower multiplies the set by base^r for a rational function base (r an integer).
func (f *ceFactorSet) addPower(cx *ekCtx, base ast.Expr, variable string, r int) error {
	b, err := qeToEkw(cx, base, variable)
	if err != nil {
		return err
	}
	if r == 0 {
		return nil
	}
	bn, bd := b.num.trim(), b.den.trim()
	if len(bd) == 1 && len(bn) == 2 {
		inv, err := ekInv(cx, bd[0])
		if err != nil {
			return err
		}
		f.lins = append(f.lins, ceLin{ekMul(cx, bn[0], inv), ekMul(cx, bn[1], inv), r})
		return nil
	}
	if r < 0 {
		bn, bd, r = bd, bn, -r
	}
	f.ngen = ekpMul(cx, f.ngen, ekpPow(cx, bn, r))
	f.dgen = ekpMul(cx, f.dgen, ekpPow(cx, bd, r))
	return nil
}

// ceIsRadicalConstant reports whether the variable-free node is a sqrt or a power with a non-integer exponent.
func ceIsRadicalConstant(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		return n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := ratOfExpr(n.Right)
			return !ok || !r.IsInt()
		}
	}
	return false
}

// ceAbstractConstants replaces each variable-free radical constant by a fresh K symbol recorded in rename.
func ceAbstractConstants(e ast.Expr, variable string, rename map[string]ast.Expr, byKey map[string]string) ast.Expr {
	if !containsVariable(e, variable) && ceIsRadicalConstant(e) {
		key := sfbpKey(e)
		name, ok := byKey[key]
		if !ok {
			name = fmt.Sprintf("ceK%d", len(byKey)+1)
			byKey[key] = name
			rename[name] = cloneExprAST(e)
		}
		return ast.NewVar(name)
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l := ceAbstractConstants(n.Left, variable, rename, byKey)
		r := ceAbstractConstants(n.Right, variable, rename, byKey)
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: ceAbstractConstants(n.Expr, variable, rename, byKey)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ceAbstractConstants(a, variable, rename, byKey)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// ceBaseCoefs reads a base as coefficients over K (lowest first), a single constant denominator required.
func ceBaseCoefs(cx *ekCtx, base ast.Expr, variable string) ([]*RationalFunc, error) {
	b, err := qeToEkw(cx, base, variable)
	if err != nil {
		return nil, err
	}
	if len(b.den.trim()) != 1 {
		return nil, errEllipticDecline
	}
	invDen, err := ekInv(cx, b.den[0])
	if err != nil {
		return nil, err
	}
	var coef []*RationalFunc
	for _, ck := range b.num.trim() {
		coef = append(coef, ekMul(cx, ck, invDen))
	}
	if len(coef) < 2 || len(coef) > 4 {
		return nil, errEllipticDecline
	}
	return coef, nil
}

type ceFactor struct {
	base ast.Expr
	exp  *big.Rat
}

// ceCollect splits the term into its x-free constant, the factors of A with integer powers and the merged
// half-integer powers.
func ceCollect(cx *ekCtx, term ast.Expr, variable string) (c ast.Expr, fs *ceFactorSet, halves []*ceFactor, err error) {
	nums, dens, sign := collectMulFactors(term)
	c = ast.NewInteger(big.NewInt(int64(sign)))
	fs = &ceFactorSet{ngen: ekPoly{ekConst(1)}, dgen: ekPoly{ekConst(1)}}
	index := map[string]*ceFactor{}
	handle := func(f ast.Expr, inverse bool) error {
		if !containsVariable(f, variable) {
			if inverse {
				c = ast.NewDiv(c, cloneExprAST(f))
			} else {
				c = ast.NewMul(c, cloneExprAST(f))
			}
			return nil
		}
		base, r := qeSplitPower(f)
		if inverse {
			r = new(big.Rat).Neg(r)
		}
		if !r.IsInt() && r.Denom().Cmp(big.NewInt(2)) != 0 {
			return errEllipticDecline
		}
		if r.IsInt() && !containsHalf(base) {
			if !r.Num().IsInt64() || r.Num().Int64() > 40 || r.Num().Int64() < -40 {
				return errEllipticDecline
			}
			return fs.addPower(cx, base, variable, int(r.Num().Int64()))
		}
		key := sfbpKey(base)
		if fct, ok := index[key]; ok {
			fct.exp.Add(fct.exp, r)
			return nil
		}
		fct := &ceFactor{base: base, exp: new(big.Rat).Set(r)}
		index[key] = fct
		halves = append(halves, fct)
		return nil
	}
	for _, f := range nums {
		if err = handle(f, false); err != nil {
			return
		}
	}
	for _, f := range dens {
		if err = handle(f, true); err != nil {
			return
		}
	}
	return
}

// containsHalf is true when the polynomial base itself holds a radical (not a supported base).
func containsHalf(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); !ok || !r.IsInt() {
					found = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			found = true
		}
	}
	walk(e)
	return found
}

// ceDecomposeTerm reads one additive term; radical=false when it has no half-integer power of a polynomial.
func ceDecomposeTerm(cx *ekCtx, term ast.Expr, variable string) (t *ceTerm, radical bool, err error) {
	defer func() {
		if r := recover(); r != nil {
			t, radical, err = nil, true, errEllipticDecline
		}
	}()
	c, fs, halves, err := ceCollect(cx, term, variable)
	if err != nil {
		return nil, false, err
	}
	t = &ceTerm{c: c, ngen: fs.ngen, dgen: fs.dgen, lins: fs.lins}
	for _, h := range halves {
		if h.exp.IsInt() {
			if !h.exp.Num().IsInt64() || containsHalf(h.base) {
				return nil, true, errEllipticDecline
			}
			fs2 := &ceFactorSet{ngen: t.ngen, dgen: t.dgen, lins: t.lins}
			if err := fs2.addPower(cx, h.base, variable, int(h.exp.Num().Int64())); err != nil {
				return nil, true, err
			}
			t.ngen, t.dgen, t.lins = fs2.ngen, fs2.dgen, fs2.lins
			continue
		}
		coef, err := ceBaseCoefs(cx, h.base, variable)
		if err != nil {
			return nil, true, err
		}
		n := new(big.Rat).Sub(h.exp, big.NewRat(1, 2))
		if !n.Num().IsInt64() || n.Num().Int64() > 12 || n.Num().Int64() < -14 {
			return nil, true, errEllipticDecline
		}
		t.bases = append(t.bases, &ceBase{ast: h.base, coef: coef})
		t.n = append(t.n, int(n.Num().Int64()))
	}
	if len(t.bases) == 0 {
		return nil, false, nil
	}
	return t, true, nil
}

// ceFlatten lists (base index, root) pairs of all bases.
func ceFlatten(bases []*ceBase) []ceRoot {
	var out []ceRoot
	for _, b := range bases {
		out = append(out, b.roots...)
	}
	return out
}

// ceAnswerTerm returns the certified answer text of one radical term (constants already abstracted), or ok=false.
func ceAnswerTerm(term ast.Expr, variable string, params []string, consts map[string]ast.Expr, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			ceTrace("panic: %v\n%s", r, ceStack())
			answer, ok = "", false
		}
	}()
	cx := newEkCtx()
	cx.e1 = false
	cx.limit = ceWorkLimit
	t, radical, err := ceDecomposeTerm(cx, term, variable)
	if err != nil || !radical {
		return "", false
	}
	deg := 0
	for _, b := range t.bases {
		deg += len(b.coef) - 1
	}
	if deg != 3 {
		return "", false
	}
	rename := map[string]ast.Expr{}
	for _, b := range t.bases {
		if !ceFillRoots(cx, b, rename) {
			ceTrace("roots declined")
			return "", false
		}
	}
	allParams := append(append([]string{}, params...), ceKeys(consts)...)
	if !ceVerifyRoots(t.bases, variable, allParams, consts) {
		ceTrace("root verification failed")
		return "", false
	}
	roots := ceFlatten(t.bases)
	for _, perm := range [][3]int{{0, 1, 2}, {1, 2, 0}, {2, 0, 1}, {1, 0, 2}, {0, 2, 1}, {2, 1, 0}} {
		cxi := newEkCtx()
		cxi.e1 = false
		cxi.limit = ceWorkLimit
		parts, err := ceParts(cxi, t, variable, roots, perm, rename)
		if err != nil {
			ceTrace("parts: %v", err)
			if cxi.work > cxi.limit {
				return "", false
			}
			continue
		}
		ans, err := parts.answer(append(allParams, ceKeys(rename)...), opts)
		if err != nil {
			ceTrace("decline: %v", err)
			continue
		}
		ans = ceRestoreConstants(ans, consts)
		if verifyHypergeometricAnswerByComplexAD(formatExpr(ceRestoreConstantsAST(term, consts)), ans, variable).Certifies() {
			ceTrace("work %d", cxi.work)
			return ans, true
		}
		ceTrace("uncertified answer for perm %v", perm)
	}
	return "", false
}

func ceTrace(format string, args ...interface{}) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "cubic-elliptic [%s] "+format+"\n", append([]interface{}{time.Now().Format("15:04:05.000")}, args...)...)
	}
}

func ceKeys(m map[string]ast.Expr) []string {
	var out []string
	for k := range m {
		out = append(out, k)
	}
	sortStrings(out)
	return out
}

// ceRestoreConstantsAST substitutes the constant radicals back for their symbols.
func ceRestoreConstantsAST(e ast.Expr, consts map[string]ast.Expr) ast.Expr {
	for _, n := range ceKeys(consts) {
		e = substituteSymbolAST(e, n, consts[n])
	}
	return e
}

func ceRestoreConstants(ans string, consts map[string]ast.Expr) string {
	if len(consts) == 0 {
		return ans
	}
	e, err := parser.Parse(ans)
	if len(err) > 0 || e == nil {
		return ans
	}
	return formatExpr(ceRestoreConstantsAST(e, consts))
}

// ceIntegrateByTerms integrates each additive term: radical terms by the cubic reduction, the others together by
// a nested request. At least one radical term must be reduced.
func ceIntegrateByTerms(parsed ast.Expr, variable string, params []string, consts map[string]ast.Expr, opts *IntegrateOptions) (string, bool) {
	var parts []string
	var rest []ast.Expr
	elliptic := 0
	for _, term := range additiveTermsWithSigns(parsed) {
		cx := newEkCtx()
		cx.limit = ceWorkLimit
		_, radical, err := ceDecomposeTerm(cx, term, variable)
		if err != nil {
			ceTrace("term %q: %v", sfbpKey(term), err)
			return "", false
		}
		if !radical {
			rest = append(rest, ceRestoreConstantsAST(term, consts))
			continue
		}
		ans, ok := ceAnswerTerm(term, variable, params, consts, opts)
		if !ok {
			return "", false
		}
		parts = append(parts, "("+ans+")")
		elliptic++
	}
	if elliptic == 0 {
		return "", false
	}
	if len(rest) > 0 {
		sum := rest[0]
		for _, r := range rest[1:] {
			sum = ast.NewAdd(sum, r)
		}
		inherit := func(inner *IntegrateOptions) {
			if opts != nil {
				inheritRequestLimits(opts)(inner)
			}
			inner.nestedWork = true
		}
		el, ok := postFailureFormula(integrateInnerOutcomeWith(sfbpKey(sum), variable, params, inherit))
		if !ok {
			return "", false
		}
		parts = append(parts, "("+el+")")
	}
	return strings.Join(parts, " + "), true
}

func ceStack() string {
	if os.Getenv("BL_PREEXACT_DECISIONS") == "" {
		return ""
	}
	return string(debug.Stack())
}
