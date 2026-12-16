package polynomial

// Appell F1 antiderivatives of C * x^m * P(x) * (a + b*L^n + c*L^(2n))^p with L = x or L = d + e*x
// (Ferratica-sdga8; RUBI 1.2.2.2 (d*x)^(m/2)*(a+b*x^2+c*x^4)^(p/2), 1.2.2.4
// (f*x)^(m/2)*(d+e*x^2)*(a+b*x^2+c*x^4)^(p/2), 1.2.3.2 x^m*(a+b*x^3+c*x^6)^(p/2) and
// x^2/sqrt(a+b*(d+e*x)^3+c*(d+e*x)^6)).
//
// n >= 2 is an integer (n = 1 is the quadratic of integrate_appell_linear_quadratic.go), P is a
// polynomial cofactor, m is rational, x^m may carry locally constant units (c x)^r / x^r as in the
// binomial route, and p is a non-integer rational or a symbolic x-free exponent. The route is a
// post-failure fallback inside appellF1FallbackOutcome (integrate_binomial_hypergeometric.go): it runs
// only after every elementary route has failed, so a special-function answer never preempts an
// elementary one, and ok=false is always "not handled", never a verdict.
//
// THE MATH. Write T = a + b*L^n + c*L^(2n), D = b^2 - 4*a*c and, for sigma = +1, -1,
//
//	X_sigma = -2*c*L^n / (b - sigma*sqrt(D)).
//
// Since (b - sqrt(D))(b + sqrt(D)) = b^2 - D = 4*a*c,
//
//	a (1 - X_+)(1 - X_-) = a + 2*a*c*L^n * 2*b/(4*a*c) + 4*a*c^2*L^(2n)/(4*a*c) = T,
//
// a polynomial identity over K(sqrt(D)) (sqrt(D) any fixed root; the other root only exchanges X_+
// and X_-). It is RUBI's split c*(L^n - r1)*(L^n - r2) = a*(1 + 2*c*L^n/(b - s))*(1 + 2*c*L^n/(b + s)).
//
// LEMMA A (NIST Handbook of Mathematical Functions 2010, Ch.16, eq 16.13.1, p.413; the proof is in the
// header of integrate_binomial_hypergeometric.go). With s = (nu+1)/n not in {0,-1,-2,...},
//
//	d/du [ u^(nu+1)/(nu+1) F1(s; -p, -p; s+1; alpha*u^n, beta*u^n) ] = u^nu (1 - alpha*u^n)^p (1 - beta*u^n)^p,
//
// termwise from (s)_N/(s+1)_N = s/(s+N) and the binomial series, formal in p (a symbolic p is generic).
//
// LEMMA B (Corless & Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1 p.30). The
// ratio R = T^p / ((1 - X_+)^p (1 - X_-)^p) of principal powers has logarithmic derivative
// p T'/T - p (log((1-X_+)(1-X_-)))' = p (log(T/a))' - p (log T)' + 0 = 0 wherever it is analytic, so it
// is locally constant and is kept as written. For a rational p = k + phi with k = trunc(p) (z^(k+phi) =
// z^k z^phi exactly for an integer k) the integer part is exact: T^k / ((1-X_+)^k (1-X_-)^k) = a^k, so
// R = a^k T^phi / ((1-X_+)^phi (1-X_-)^phi), RUBI's display.
//
// PIECES. Expand the cofactor into monomials, u^nu with u = L (for L = d+e*x: x = (u-d)/e, dx = du/e,
// exact). A piece with s = (nu+1)/n not an integer gets Lemma A times R. A piece with s an integer is
// pulled back exactly by w = u^n (u^nu du = w^(s-1) dw/n, an integer power, so no unwinding unit) to
// int w^(s-1) (a + b*w + c*w^2)^p dw, which the full pipeline integrates (for a half-integer p it is a
// genus-0 quadratic radical); its primitive H gives the piece H(L^n)/n, used only when the inner
// outcome is evidence in the sense of route_inner_evidence.go. When there is no such evidence and
// s >= 1, Lemma A still applies (s+1 is not a nonpositive integer). The cofactor's symbolic monomials
// are merged before the pieces are read, so a coefficient that cancels is no piece, and the answer
// needs at least one piece with s not an integer (otherwise every piece pulls back to a quadratic
// radical: the integrand is elementary and not this route's).
//
// Every answer is accepted only when verifyHypergeometricAnswerByComplexAD certifies it against the
// integrand as written, at two parameter bindings. GENERIC ASSUMPTIONS: a, b, c, D (and e for a
// shift) are nonzero; a numeric guard declines bindings where any vanishes (b = 0 is the binomial
// a + c*x^(2n) of the binomial route, a = 0 or c = 0 a binomial, D = 0 a perfect square).

import (
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// maxTrinomialAppellCofactorPower caps the integer power of a polynomial cofactor factor.
	maxTrinomialAppellCofactorPower = 8
	// maxTrinomialAppellCofactorTerms caps the expanded cofactor (symbolic coefficients multiply out).
	maxTrinomialAppellCofactorTerms = 256
)

// trinomialRadicand is T = a + b*L^n + c*L^(2n), L = x (shift false) or L = d + e*x (shift true).
type trinomialRadicand struct {
	base    ast.Expr // T as written
	atom    ast.Expr // L as written
	shift   bool
	d, e    ast.Expr // L = d + e*x when shift; d may be a literal 0
	a, b, c ast.Expr
	n       int64
	key     string
}

// trinomialIntegrand is C * Pi_j (c_j x)^(r_j) * x^mu * P(x) * T^p.
type trinomialIntegrand struct {
	cRat *big.Rat
	cAST []ast.Expr
	mu   *big.Rat
	// muSym is the parameter part of a symbolic exponent of x (empty for a rational exponent) and
	// symUnits the factors (c*x)^E that carry one (integrate_appell_trinomial_symbolic.go).
	muSym    expForm
	symUnits []symbolicVarPower
	scaled   []scaledVarPower
	poly     map[int64]*binomialGroup // P(x) by power of x
	tri      *trinomialRadicand
	p        expForm
}

// parseTrinomialRadicand reads base as a + b*L^n + c*L^(2n) with all three coefficients present,
// first with L = x, then with L one of the linear bases of an integer power inside base.
func parseTrinomialRadicand(base ast.Expr, variable string) (*trinomialRadicand, bool) {
	if tr, ok := trinomialInAtom(base, variable, nil); ok {
		return tr, true
	}
	for _, atom := range linearPowerBases(base, variable) {
		if tr, ok := trinomialInAtom(base, variable, atom); ok {
			return tr, true
		}
	}
	return nil, false
}

// trinomialInAtom collects base as a polynomial in the atom (the variable itself when atom is nil)
// and accepts exactly the exponent groups {0, n, 2n}, 2 <= n, 2n <= the binomial degree cap.
func trinomialInAtom(base ast.Expr, variable string, atom ast.Expr) (*trinomialRadicand, bool) {
	tr := &trinomialRadicand{base: base, atom: ast.NewVariable(variable)}
	work, v := base, variable
	if atom != nil {
		d, e, ok := linearCoefficients(atom, variable)
		if !ok {
			return nil, false
		}
		v = freshVariableName("t", base)
		work = trinomialReplaceSubexpr(base, formatExpr(atom), ast.NewVariable(v))
		if exprDependsOnVariable(work, variable) {
			return nil, false
		}
		tr.atom, tr.shift, tr.d, tr.e = atom, true, d, e
	}
	groups := map[int64]*binomialGroup{}
	if !collectBinomialTerms(work, 1, v, groups) || len(groups) != 3 {
		return nil, false
	}
	n := int64(0)
	for k := range groups {
		if k > 0 && (n == 0 || k < n) {
			n = k
		}
	}
	if n < 2 || 2*n > maxBinomialHypergeometricDegree || groups[0] == nil || groups[n] == nil || groups[2*n] == nil {
		return nil, false
	}
	tr.n = n
	tr.a, _ = binomialGroupExpr(groups[0])
	tr.b, _ = binomialGroupExpr(groups[n])
	tr.c, _ = binomialGroupExpr(groups[2*n])
	if tr.a == nil || tr.b == nil || tr.c == nil {
		return nil, false // a group that cancels to 0
	}
	tr.key = formatExpr(tr.atom) + "|" + big.NewInt(n).String() + "|" + formatExpr(tr.a) + "|" + formatExpr(tr.b) + "|" + formatExpr(tr.c)
	return tr, true
}

// linearCoefficients reads atom as d + e*x (d possibly 0, e nonzero), both free of x.
func linearCoefficients(atom ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	groups := map[int64]*binomialGroup{}
	if !collectBinomialTerms(atom, 1, variable, groups) {
		return nil, nil, false
	}
	for k := range groups {
		if k != 0 && k != 1 {
			return nil, nil, false
		}
	}
	if groups[1] == nil {
		return nil, nil, false
	}
	e, _ := binomialGroupExpr(groups[1])
	if e == nil {
		return nil, nil, false
	}
	var d ast.Expr
	if groups[0] != nil {
		d, _ = binomialGroupExpr(groups[0])
	}
	return orLiteralZero(d), e, true
}

// linearPowerBases lists, without repeats, the x-dependent bases of integer powers inside e that are
// not the bare variable: the candidates for L in a + b*L^n + c*L^(2n).
func linearPowerBases(e ast.Expr, variable string) []ast.Expr {
	var out []ast.Expr
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch t := n.(type) {
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && exprDependsOnVariable(t.Left, variable) && !isSymbolNamed(t.Left, variable) {
				if r, ok := evalNumericRationalConstant(t.Right); ok && r.IsInt() && r.Sign() > 0 {
					if key := formatExpr(t.Left); !seen[key] {
						seen[key] = true
						out = append(out, t.Left)
					}
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return out
}

// trinomialReplaceSubexpr replaces every subtree printing as key by a copy of repl.
func trinomialReplaceSubexpr(e ast.Expr, key string, repl ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	if formatExpr(e) == key {
		return cloneExprAST(repl)
	}
	switch t := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: t.Op, Left: trinomialReplaceSubexpr(t.Left, key, repl), Right: trinomialReplaceSubexpr(t.Right, key, repl)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: trinomialReplaceSubexpr(t.Expr, key, repl)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = trinomialReplaceSubexpr(a, key, repl)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	}
	return cloneExprAST(e)
}

// matchTrinomialIntegrand recognizes C * Pi (c_j x)^(r_j) * x^mu * P(x) * T^p: x-free factors, powers
// of x, scaled powers (c x)^r, exactly one trinomial base (repeated equal bases merged by adding
// exponents, exact for principal powers of one value) and polynomial cofactors raised to a positive
// integer power. A rational integer p is declined (the integrand is rational).
func matchTrinomialIntegrand(expr ast.Expr, variable string) (*trinomialIntegrand, bool) {
	if expr == nil {
		return nil, false
	}
	// The certificate binds at most len(hypergeometricVerifyParamSets[0]) parameters: decide that before
	// any expansion.
	if len(collectFreeParams(expr, variable)) > len(hypergeometricVerifyParamSets[0]) {
		return nil, false
	}
	in := &trinomialIntegrand{cRat: big.NewRat(1, 1), mu: new(big.Rat), muSym: newExpForm(nil), p: newExpForm(nil),
		poly: map[int64]*binomialGroup{0: {rat: big.NewRat(1, 1)}}}
	cofactorDeg := int64(0)
	for _, f := range flattenMulFactors(expr) {
		if !exprDependsOnVariable(f, variable) {
			if r, ok := evalNumericRationalConstant(f); ok {
				in.cRat.Mul(in.cRat, r)
			} else {
				in.cAST = append(in.cAST, f)
			}
			continue
		}
		if r, ok := matchVarPowerFactor(f, variable); ok {
			in.mu.Add(in.mu, r)
			continue
		}
		if coef, coefRat, r, ok := matchScaledVarPowerFactor(f, variable); ok {
			in.mu.Add(in.mu, r)
			if r.IsInt() {
				rat, num, den, ok := binomialIntegerPowerParts(coef, coefRat, r)
				if !ok {
					return nil, false
				}
				in.cRat.Mul(in.cRat, rat)
				in.cAST = append(in.cAST, num...)
				for _, d := range den {
					in.cAST = append(in.cAST, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), d))
				}
			} else {
				in.scaled = append(in.scaled, scaledVarPower{node: f, r: r})
			}
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		if handled, okS := in.absorbSymbolicXPower(f, base, expSym, variable); handled {
			if !okS {
				return nil, false
			}
			continue
		}
		if tr, ok := parseTrinomialRadicand(base, variable); ok {
			if in.tri != nil && in.tri.key != tr.key {
				return nil, false
			}
			if in.tri == nil {
				in.tri = tr
			}
			ef, ok := peeledExpForm(exp, expSym)
			if !ok {
				return nil, false
			}
			in.p = in.p.plus(ef)
			continue
		}
		if expSym != nil || !exp.IsInt() || exp.Sign() <= 0 || exp.Cmp(big.NewRat(maxTrinomialAppellCofactorPower, 1)) > 0 {
			return nil, false
		}
		groups := map[int64]*binomialGroup{}
		if !collectBinomialTerms(base, 1, variable, groups) {
			return nil, false
		}
		deg := int64(0)
		for k, g := range groups {
			if k < 0 {
				return nil, false
			}
			groups[k] = trinomialCanonicalGroup(g)
			if k > deg {
				deg = k
			}
		}
		for i := int64(0); i < exp.Num().Int64(); i++ {
			if cofactorDeg += deg; cofactorDeg > maxBinomialHypergeometricDegree {
				return nil, false
			}
			in.poly = trinomialPolyMul(in.poly, groups)
			if trinomialPolyTerms(in.poly) > maxTrinomialAppellCofactorTerms {
				return nil, false
			}
		}
	}
	if in.tri == nil || in.cRat.Sign() == 0 || in.p.isZero() || in.p.isRationalInteger() || !fitsInt64Rat(in.mu) {
		return nil, false
	}
	if c, ok := in.p.constant(); ok && !fitsInt64Rat(c) {
		return nil, false
	}
	if len(in.poly) == 0 {
		return nil, false // the cofactor cancelled to 0
	}
	if len(in.symUnits) > 0 && !in.hasSymbolicXExponent() {
		return nil, false // the parameters cancelled: the units belong to no rational-exponent piece
	}
	if in.tri.shift && in.hasSymbolicXExponent() {
		return nil, false // a symbolic power of x does not re-expand in u = d + e*x
	}
	if in.tri.shift {
		// x^mu and P(x) are re-expanded in u = d + e*x: only a polynomial in x pulls back to monomials.
		if len(in.scaled) > 0 || !in.mu.IsInt() || in.mu.Sign() < 0 || in.mu.Num().Int64() > maxBinomialHypergeometricDegree {
			return nil, false
		}
		in.poly = trinomialPolyMul(in.poly, map[int64]*binomialGroup{in.mu.Num().Int64(): {rat: big.NewRat(1, 1)}})
		in.mu = new(big.Rat)
	}
	return in, true
}

// trinomialGroupMul multiplies two coefficient groups (rational part plus symbolic terms).
func trinomialGroupMul(g, h *binomialGroup) *binomialGroup {
	out := &binomialGroup{rat: new(big.Rat).Mul(g.rat, h.rat)}
	if g.rat.Sign() != 0 {
		for _, t := range h.syms {
			out.syms = append(out.syms, binomialTerm{coef: new(big.Rat).Mul(g.rat, t.coef), syms: t.syms})
		}
	}
	if h.rat.Sign() != 0 {
		for _, t := range g.syms {
			out.syms = append(out.syms, binomialTerm{coef: new(big.Rat).Mul(h.rat, t.coef), syms: t.syms})
		}
	}
	for _, s := range g.syms {
		for _, t := range h.syms {
			syms := append(append([]ast.Expr(nil), s.syms...), t.syms...)
			out.syms = append(out.syms, binomialTerm{coef: new(big.Rat).Mul(s.coef, t.coef), syms: syms})
		}
	}
	return out
}

// trinomialGroupAdd returns g + h.
func trinomialGroupAdd(g, h *binomialGroup) *binomialGroup {
	out := &binomialGroup{rat: new(big.Rat).Add(g.rat, h.rat)}
	out.syms = append(append(out.syms, g.syms...), h.syms...)
	return out
}

// trinomialCanonicalGroup merges like monomials of a coefficient group: each symbolic term is read as
// coef * Pi atom^k (an atom being a factor that is not an integer power, keyed by its printed text),
// terms with the same atoms and exponents are added, zero coefficients dropped, and a term whose
// exponents all cancel joins the rational part. An identically zero polynomial in the atoms thus
// becomes the empty group (rat 0, no terms), so a cancelled piece is never mistaken for a present one.
func trinomialCanonicalGroup(g *binomialGroup) *binomialGroup {
	out := &binomialGroup{rat: new(big.Rat).Set(g.rat)}
	type monomial struct {
		coef  *big.Rat
		exps  map[string]int64
		bases map[string]ast.Expr
	}
	byKey := map[string]*monomial{}
	var order []string
	for _, t := range g.syms {
		exps, bases := map[string]int64{}, map[string]ast.Expr{}
		for _, s := range t.syms {
			base, k := s, int64(1)
			if pw, ok := s.(*ast.BinaryExpr); ok && pw.Op == ast.BinaryPow {
				if r, ok := evalNumericRationalConstant(pw.Right); ok && r.IsInt() && r.Num().IsInt64() {
					base, k = pw.Left, r.Num().Int64()
				}
			}
			key := formatExpr(base)
			exps[key] += k
			bases[key] = base
		}
		var parts []string
		for key, k := range exps {
			if k == 0 {
				delete(exps, key)
				continue
			}
			parts = append(parts, key+"^"+big.NewInt(k).String())
		}
		if len(parts) == 0 {
			out.rat.Add(out.rat, t.coef)
			continue
		}
		sort.Strings(parts)
		mk := strings.Join(parts, "*")
		if m := byKey[mk]; m != nil {
			m.coef.Add(m.coef, t.coef)
			continue
		}
		byKey[mk] = &monomial{coef: new(big.Rat).Set(t.coef), exps: exps, bases: bases}
		order = append(order, mk)
	}
	sort.Strings(order)
	for _, mk := range order {
		m := byKey[mk]
		if m.coef.Sign() == 0 {
			continue
		}
		keys := make([]string, 0, len(m.exps))
		for key := range m.exps {
			keys = append(keys, key)
		}
		sort.Strings(keys)
		syms := make([]ast.Expr, 0, len(keys))
		for _, key := range keys {
			syms = append(syms, rationalPowerExpr(cloneExprAST(m.bases[key]), big.NewRat(m.exps[key], 1)))
		}
		out.syms = append(out.syms, binomialTerm{coef: m.coef, syms: syms})
	}
	return out
}

// trinomialGroupIsZero reports the empty group of trinomialCanonicalGroup.
func trinomialGroupIsZero(g *binomialGroup) bool {
	return g == nil || (g.rat.Sign() == 0 && len(g.syms) == 0)
}

// trinomialPolyMul multiplies two polynomials given by exponent groups, merging like monomials and
// dropping the coefficients that cancel.
func trinomialPolyMul(p, q map[int64]*binomialGroup) map[int64]*binomialGroup {
	out := map[int64]*binomialGroup{}
	for i, g := range p {
		for j, h := range q {
			prod := trinomialGroupMul(g, h)
			if cur := out[i+j]; cur != nil {
				out[i+j] = trinomialGroupAdd(cur, prod)
			} else {
				out[i+j] = prod
			}
		}
	}
	for k, g := range out {
		if out[k] = trinomialCanonicalGroup(g); trinomialGroupIsZero(out[k]) {
			delete(out, k)
		}
	}
	return out
}

// trinomialPolyTerms counts the terms of a polynomial (the rational part of a group counts as one).
func trinomialPolyTerms(p map[int64]*binomialGroup) int {
	n := 0
	for _, g := range p {
		n += len(g.syms) + 1
	}
	return n
}

// trinomialPiece is one monomial piece coef * u^nu of the cofactor, u = L, the coefficient as
// (rational, numerator factors, denominator factors).
type trinomialPiece struct {
	nu         *big.Rat
	rat        *big.Rat
	nums, dens []ast.Expr
}

// pieces expands C * x^mu * P(x) into monomials in u = L. For L = d + e*x with K = deg P,
// x^k = ((u-d)/e)^k = sum_j binomial(k,j) (-d)^(k-j) e^(K-k) u^j / e^K, and dx = du/e adds one more
// 1/e: every piece carries the denominator e^(K+1).
func (in *trinomialIntegrand) pieces() []trinomialPiece {
	keys := make([]int64, 0, len(in.poly))
	for k := range in.poly {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	byU := map[int64]*binomialGroup{}
	var K int64
	if in.tri.shift {
		K = keys[len(keys)-1]
		for _, k := range keys {
			binom := big.NewInt(1)
			for j := int64(0); j <= k; j++ {
				if j > 0 {
					binom.Mul(binom, big.NewInt(k-j+1))
					binom.Quo(binom, big.NewInt(j))
				}
				// binom = binomial(k, j); the scalar binomial(k,j) * (-d)^(k-j) * e^(K-k).
				scalar := &binomialGroup{rat: new(big.Rat)}
				sign := new(big.Rat).SetInt(binom)
				if (k-j)%2 == 1 {
					sign.Neg(sign)
				}
				var syms []ast.Expr
				for _, pw := range []struct {
					base ast.Expr
					exp  int64
				}{{in.tri.d, k - j}, {in.tri.e, K - k}} {
					if pw.exp == 0 {
						continue
					}
					if r, ok := evalNumericRationalConstant(pw.base); ok {
						sign.Mul(sign, ratPowIntSigned(r, int(pw.exp)))
						continue
					}
					syms = append(syms, rationalPowerExpr(cloneExprAST(pw.base), big.NewRat(pw.exp, 1)))
				}
				if len(syms) == 0 {
					scalar.rat.Set(sign)
				} else {
					scalar.syms = []binomialTerm{{coef: sign, syms: syms}}
				}
				term := trinomialGroupMul(in.poly[k], scalar)
				if cur := byU[j]; cur != nil {
					byU[j] = trinomialGroupAdd(cur, term)
				} else {
					byU[j] = term
				}
			}
		}
	} else {
		for _, k := range keys {
			byU[k] = in.poly[k]
		}
	}
	uKeys := make([]int64, 0, len(byU))
	for k := range byU {
		uKeys = append(uKeys, k)
	}
	sort.Slice(uKeys, func(i, j int) bool { return uKeys[i] < uKeys[j] })
	var out []trinomialPiece
	for _, j := range uKeys {
		if byU[j] = trinomialCanonicalGroup(byU[j]); trinomialGroupIsZero(byU[j]) {
			continue // the coefficient cancelled to 0
		}
		expr, rat := binomialGroupExpr(byU[j])
		if expr == nil {
			continue
		}
		pc := trinomialPiece{nu: new(big.Rat).Add(in.mu, big.NewRat(j, 1)), rat: new(big.Rat).Set(in.cRat)}
		for _, c := range in.cAST {
			pc.nums = append(pc.nums, cloneExprAST(c))
		}
		switch g := byU[j]; {
		case rat != nil:
			pc.rat.Mul(pc.rat, rat)
		case g.rat.Sign() == 0 && len(g.syms) == 1:
			// One symbolic term coef * Pi syms: the rational coef joins the piece's coefficient.
			pc.rat.Mul(pc.rat, g.syms[0].coef)
			for _, s := range g.syms[0].syms {
				pc.nums = append(pc.nums, cloneExprAST(s))
			}
		default:
			pc.nums = append(pc.nums, expr)
		}
		if in.tri.shift {
			if er, ok := evalNumericRationalConstant(in.tri.e); ok {
				pc.rat.Quo(pc.rat, ratPowIntSigned(er, int(K+1)))
			} else {
				pc.dens = append(pc.dens, rationalPowerExpr(cloneExprAST(in.tri.e), big.NewRat(K+1, 1)))
			}
		}
		out = append(out, pc)
	}
	return out
}

// discriminant returns D = b^2 - 4*a*c.
func (tr *trinomialRadicand) discriminant() ast.Expr {
	two, four := ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewNumberLiteral(big.NewRat(4, 1))
	return lqFold(ast.NewSub(ast.NewPower(cloneExprAST(tr.b), two), tcMul(tcMul(four, cloneExprAST(tr.a)), cloneExprAST(tr.c))))
}

// atomPower returns L^n.
func (tr *trinomialRadicand) atomPower() ast.Expr {
	return rationalPowerExpr(cloneExprAST(tr.atom), big.NewRat(tr.n, 1))
}

// arg returns X_sigma = -2*c*L^n/(b - sigma*sqrt(D)), or 1 - X_sigma = 1 + 2*c*L^n/(b - sigma*sqrt(D))
// when onePlus. A rational constant ratio (D a rational square, rational a, b, c) is folded.
func (tr *trinomialRadicand) arg(sigma int, onePlus bool) ast.Expr {
	twoC := lqFold(tcMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(tr.c)))
	root := lqFold(ast.NewCall("sqrt", tr.discriminant()))
	var den ast.Expr
	if sigma > 0 {
		den = lqFold(ast.NewSub(cloneExprAST(tr.b), root))
	} else {
		den = lqFold(ast.NewAdd(cloneExprAST(tr.b), root))
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	if cr, ok := evalNumericRationalConstant(twoC); ok {
		if dr, ok := evalNumericRationalConstant(den); ok && dr.Sign() != 0 {
			k := new(big.Rat).Quo(cr, dr) // 1 - X = 1 + k*L^n
			if !onePlus {
				if k.Cmp(big.NewRat(1, 1)) == 0 {
					return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: tr.atomPower()}
				}
				return tcMul(ast.NewNumberLiteral(new(big.Rat).Neg(k)), tr.atomPower())
			}
			if k.Sign() < 0 {
				return ast.NewSub(one, tcMul(ast.NewNumberLiteral(new(big.Rat).Neg(k)), tr.atomPower()))
			}
			return ast.NewAdd(one, tcMul(ast.NewNumberLiteral(k), tr.atomPower()))
		}
	}
	if !onePlus {
		var negTwoC ast.Expr
		if cr, ok := evalNumericRationalConstant(twoC); ok {
			negTwoC = ast.NewNumberLiteral(new(big.Rat).Neg(cr))
		} else {
			negTwoC = tcMul(ast.NewNumberLiteral(big.NewRat(-2, 1)), cloneExprAST(tr.c))
		}
		return ast.NewDiv(tcMul(negTwoC, tr.atomPower()), den)
	}
	return ast.NewAdd(one, ast.NewDiv(tcMul(twoC, tr.atomPower()), den))
}

// nondegenerate is the numeric guard at the parameter bindings of verifyHypergeometricAnswerByComplexAD:
// a, b, c, D (and e for a shift) must each be nonzero at EVERY binding.
func (in *trinomialIntegrand) nondegenerate(expr ast.Expr, variable string) bool {
	_, sets, ok := hypergeometricFreeParams(variable, expr)
	if !ok {
		return false
	}
	checks := []ast.Expr{cloneExprAST(in.tri.a), cloneExprAST(in.tri.b), cloneExprAST(in.tri.c), in.tri.discriminant()}
	if in.tri.shift {
		checks = append(checks, cloneExprAST(in.tri.e))
	}
	const tiny = 1e-9
	for _, env := range sets {
		for _, ck := range checks {
			v, err := cdEval(ck, variable, env)
			if err != nil || cmplx.Abs(v.v) < tiny {
				return false
			}
		}
	}
	return true
}

// prefactor appends Lemma B's R = T^p / ((1-X_+)^p (1-X_-)^p) to the factor lists: kept whole for a
// symbolic p, and as a^k T^phi / ((1-X_+)^phi (1-X_-)^phi) with k = trunc(p) for a rational one.
func (in *trinomialIntegrand) prefactor(rat *big.Rat, nums, dens []ast.Expr) ([]ast.Expr, []ast.Expr, bool) {
	tr := in.tri
	onePlus := []ast.Expr{tr.arg(1, true), tr.arg(-1, true)}
	pc, isRat := in.p.constant()
	if !isRat {
		nums = append(nums, ast.NewPower(cloneExprAST(tr.base), in.p.expr()))
		for _, op := range onePlus {
			dens = append(dens, ast.NewPower(op, in.p.expr()))
		}
		return nums, dens, true
	}
	k := new(big.Rat).SetInt(new(big.Int).Quo(pc.Num(), pc.Denom())) // truncation toward zero
	phi := new(big.Rat).Sub(pc, k)
	aRat, _ := evalNumericRationalConstant(tr.a)
	r, num, den, ok := binomialIntegerPowerParts(tr.a, aRat, k)
	if !ok {
		return nil, nil, false
	}
	rat.Mul(rat, r)
	nums = append(nums, num...)
	dens = append(dens, den...)
	top, bottom := []ast.Expr{cloneExprAST(tr.base)}, onePlus
	if phi.Sign() < 0 {
		top, bottom = bottom, top
		phi.Neg(phi)
	}
	for _, f := range top {
		nums = append(nums, trinomialRadicalPower(f, phi))
	}
	for _, f := range bottom {
		dens = append(dens, trinomialRadicalPower(f, phi))
	}
	return nums, dens, true
}

// trinomialRadicalPower is base^phi, printed sqrt(base) for phi = 1/2 (the same principal power).
func trinomialRadicalPower(base ast.Expr, phi *big.Rat) ast.Expr {
	if phi.Cmp(big.NewRat(1, 2)) == 0 {
		return ast.NewCall("sqrt", base)
	}
	return rationalPowerExpr(base, phi)
}

// lemmaAPiece builds coef * L^(nu+1)/(nu+1) * F1(s; -p, -p; s+1; X_+, X_-) * R for one piece
// (s = (nu+1)/n, not a nonpositive integer). For L = x the units (c_j x)^(r_j) / x^(r_j) are kept as
// written; a single unit with an integer remainder k is printed (c x)^(r+k)/c^k, exact because
// (c x)^(r+k) = (c x)^r c^k x^k for an integer k.
func (in *trinomialIntegrand) lemmaAPiece(pc trinomialPiece, variable string) (ast.Expr, bool) {
	one := big.NewRat(1, 1)
	nuPlus1 := new(big.Rat).Add(pc.nu, one)
	s := new(big.Rat).Quo(nuPlus1, big.NewRat(in.tri.n, 1))
	if s.IsInt() && s.Sign() <= 0 {
		return nil, false
	}
	rat := new(big.Rat).Quo(pc.rat, nuPlus1)
	nums := append([]ast.Expr(nil), pc.nums...)
	dens := append([]ast.Expr(nil), pc.dens...)
	// signed appends base^r to the numerator, or base^(-r) to the denominator for r < 0 (z^(-r) =
	// 1/z^r for principal powers).
	signed := func(base ast.Expr, r *big.Rat) {
		if r.Sign() < 0 {
			dens = append(dens, trinomialRadicalPower(base, new(big.Rat).Neg(r)))
		} else {
			nums = append(nums, trinomialRadicalPower(base, r))
		}
	}
	if in.tri.shift {
		signed(cloneExprAST(in.tri.atom), nuPlus1)
	} else {
		xExp := new(big.Rat).Set(nuPlus1)
		for _, sp := range in.scaled {
			xExp.Sub(xExp, sp.r)
		}
		if len(in.scaled) == 1 && xExp.IsInt() && xExp.Sign() != 0 {
			coef, coefRat, r, _ := matchScaledVarPowerFactor(in.scaled[0].node, variable)
			base, _, _, _ := peelRadicalFactor(in.scaled[0].node, variable)
			signed(cloneExprAST(base), new(big.Rat).Add(r, xExp))
			cr, cn, cd, ok := binomialIntegerPowerParts(coef, coefRat, new(big.Rat).Neg(xExp))
			if !ok {
				return nil, false
			}
			rat.Mul(rat, cr)
			nums = append(nums, cn...)
			dens = append(dens, cd...)
		} else {
			for _, sp := range in.scaled {
				nums = append(nums, cloneExprAST(sp.node))
			}
			if xExp.Sign() != 0 {
				signed(ast.NewVariable(variable), xExp)
			}
		}
	}
	lit := func(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }
	negP := in.p.neg().expr()
	if pr, ok := in.p.constant(); ok {
		negP = lit(new(big.Rat).Neg(pr))
	}
	nums = append(nums, ast.NewCall("AppellF1", lit(s), negP, cloneExprAST(negP), lit(new(big.Rat).Add(s, one)),
		in.tri.arg(1, false), in.tri.arg(-1, false)))
	nums, dens, ok := in.prefactor(rat, nums, dens)
	if !ok {
		return nil, false
	}
	return trinomialRenderProduct(rat, nums, dens), true
}

// pulledBackPiece integrates an integer-s piece by w = L^n: coef * H(L^n)/n with H a primitive of
// w^(s-1) (a + b*w + c*w^2)^p from the full pipeline. ok=false when the inner integration gives no
// formula. Only a half-integer p is attempted (a genus-0 quadratic radical); units are not supported.
func (in *trinomialIntegrand) pulledBackPiece(pc trinomialPiece, parsed ast.Expr, variable string) (ast.Expr, bool) {
	pr, isRat := in.p.constant()
	if !isRat || pr.Denom().Cmp(big.NewInt(2)) != 0 || len(in.scaled) > 0 {
		return nil, false
	}
	nuPlus1 := new(big.Rat).Add(pc.nu, big.NewRat(1, 1))
	s := new(big.Rat).Quo(nuPlus1, big.NewRat(in.tri.n, 1))
	if !s.IsInt() {
		return nil, false
	}
	w := freshVariableName("w", parsed)
	wv := func() ast.Expr { return ast.NewVariable(w) }
	quad := ast.NewAdd(ast.NewAdd(cloneExprAST(in.tri.a), tcMul(cloneExprAST(in.tri.b), wv())),
		tcMul(cloneExprAST(in.tri.c), ast.NewPower(wv(), ast.NewNumberLiteral(big.NewRat(2, 1)))))
	var inner ast.Expr = ast.NewPower(quad, in.p.expr())
	if sm1 := new(big.Rat).Sub(s, big.NewRat(1, 1)); sm1.Sign() != 0 {
		inner = ast.NewMul(rationalPowerExpr(wv(), sm1), inner)
	}
	image := formatExpr(inner)
	outcome, err := integrateInnerOutcome(image, w, collectFreeParams(inner, w))
	if err != nil || outcome == nil {
		return nil, false
	}
	// Only inner evidence is used (route_inner_evidence.go, Ferratica-23vv): the inner outcome's
	// own record, or else a complex-AD certificate of the inner formula against its image. The core
	// reports a quadratic radical's sqrt/log answer as "unsupported" with its string check skipped, so
	// the second branch is the one that usually applies (as in derivativeDividesFallbackOutcome).
	hAns := strings.TrimSpace(outcome.Formatted)
	if ok, why := innerOutcomeEvidenceFor(image, w, outcome); !ok {
		if hAns == "" || isNonElementaryOutputString(hAns) {
			reportInnerEvidenceDecline("appell-f1-trinomial", why, image)
			return nil, false
		}
		if ver := verifyHypergeometricAnswerByComplexAD(image, hAns, w); !ver.Certifies() {
			reportInnerEvidenceDecline("appell-f1-trinomial", why+"; complex AD: "+ver.Details, image)
			return nil, false
		}
	}
	h, errs := parser.Parse(hAns)
	if len(errs) > 0 || h == nil {
		return nil, false
	}
	back := substituteSymbolAST(h, w, in.tri.atomPower())
	rat := new(big.Rat).Quo(pc.rat, big.NewRat(in.tri.n, 1))
	nums := append(append([]ast.Expr(nil), pc.nums...), back)
	return trinomialRenderProduct(rat, nums, append([]ast.Expr(nil), pc.dens...)), true
}

// trinomialPieceVanishes reports a piece whose coefficient evaluates to 0 at every parameter binding
// (a zero the monomial merge cannot see, such as sqrt(a)^2 - a).
func trinomialPieceVanishes(pc trinomialPiece, sets []map[string]complex128, variable string) bool {
	if pc.rat.Sign() == 0 {
		return true
	}
	coef := trinomialRenderProduct(pc.rat, append([]ast.Expr(nil), pc.nums...), append([]ast.Expr(nil), pc.dens...))
	const tiny = 1e-12
	for _, env := range sets {
		v, err := cdEval(coef, variable, env)
		if err != nil || cmplx.Abs(v.v) >= tiny {
			return false // nonzero, or not evaluable: keep it
		}
	}
	return true
}

// trinomialRenderProduct renders rat * Pi nums / Pi dens with the sign in front.
func trinomialRenderProduct(rat *big.Rat, nums, dens []ast.Expr) ast.Expr {
	one := big.NewRat(1, 1)
	nums, dens = cancelIdenticalFactors(nums, dens)
	abs := new(big.Rat).Abs(rat)
	if u := new(big.Rat).SetInt(abs.Num()); u.Cmp(one) != 0 || len(nums) == 0 {
		nums = append([]ast.Expr{ast.NewNumberLiteral(u)}, nums...)
	}
	if v := new(big.Rat).SetInt(abs.Denom()); v.Cmp(one) != 0 {
		dens = append([]ast.Expr{ast.NewNumberLiteral(v)}, dens...)
	}
	var out ast.Expr = buildMulFromFactors(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, buildMulFromFactors(dens))
	}
	if rat.Sign() < 0 {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out
}

// appellF1TrinomialCandidate is the F1 builder for C*x^m*P(x)*(a+b*L^n+c*L^(2n))^p with its
// certificate: the answer is returned only when the branch-aware complex-AD helper certifies it
// against the integrand as written. ok=false is "not handled" and never a verdict about elementarity.
func appellF1TrinomialCandidate(expr ast.Expr, variable string) (string, bool) {
	in, ok := matchTrinomialIntegrand(expr, variable)
	if !ok || !in.nondegenerate(expr, variable) {
		return "", false
	}
	_, sets, ok := hypergeometricFreeParams(variable, expr)
	if !ok {
		return "", false
	}
	sOf := func(pc trinomialPiece) *big.Rat {
		return new(big.Rat).Quo(new(big.Rat).Add(pc.nu, big.NewRat(1, 1)), big.NewRat(in.tri.n, 1))
	}
	// Pieces whose coefficient vanishes at every binding are dropped (a wrong drop only makes the
	// certificate below fail). The answer needs a Lemma A piece, i.e. a piece with s not an integer;
	// otherwise the integrand is elementary (every piece pulls back to a quadratic radical) and not this
	// route's, and no inner integration is spent on it.
	var pieces []trinomialPiece
	sawLemmaA := false
	for _, pc := range in.pieces() {
		if trinomialPieceVanishes(pc, sets, variable) {
			continue
		}
		pieces = append(pieces, pc)
		sawLemmaA = sawLemmaA || !sOf(pc).IsInt() || in.hasSymbolicXExponent()
	}
	if !sawLemmaA {
		return "", false
	}
	var total ast.Expr
	for _, pc := range pieces {
		s := sOf(pc)
		var term ast.Expr
		if in.hasSymbolicXExponent() {
			// s = (nu+1)/n carries a parameter: generic, never an integer (Lemma A is formal in nu).
			term, ok = in.lemmaAPieceSymbolic(pc, variable)
		} else if s.IsInt() {
			term, ok = in.pulledBackPiece(pc, expr, variable)
			if !ok && s.Sign() > 0 {
				term, ok = in.lemmaAPiece(pc, variable) // Lemma A holds for s >= 1 too
			}
		} else {
			term, ok = in.lemmaAPiece(pc, variable)
		}
		if !ok {
			return "", false
		}
		switch neg, isNeg := term.(*ast.UnaryExpr); {
		case total == nil:
			total = term
		case isNeg && neg.Op == ast.UnaryMinus:
			total = ast.NewSub(total, neg.Expr)
		default:
			total = ast.NewAdd(total, term)
		}
	}
	if total == nil {
		return "", false
	}
	answer := strings.TrimSpace(formatExpr(total))
	if ver := verifyHypergeometricAnswerByComplexAD(formatExpr(expr), answer, variable); !ver.Certifies() {
		return "", false
	}
	return answer, true
}
