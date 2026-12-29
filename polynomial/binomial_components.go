package polynomial

// Integration of a REDUCIBLE, or not-absolutely-irreducible, binomial radical y^n = R(x) by
// components (Ferratica-gc1u), stacked on the function-algebra-components machinery of
// Ferratica-8p61 (radical_components.go).
//
// Source: B. Trager, thesis Ch. 3 (repo `Trager/images/Chapter 3/`; the hyphenated image files are offset
// by one from the printed page: `page-258.png` = printed p.257 -- verified by opening the images;
// `page_261.png`, underscored, carries NO offset and is itself printed p.261). Printed p.257 defines
// the exact coefficient field K^0 of an algebraic curve (e.g. y^4 - 2*x^2 has y^2/x = sqrt(2), a genuine
// constant of the function field, so K^0 != K = Q). Theorem 3.4 (printed p.259): an irreducible f
// is ABSOLUTELY irreducible iff k is algebraically closed in k(x,y) -- y^4-2*x^2 is irreducible over
// Q(x) but fails this (K^0 = Q(sqrt 2)), so running Trager's algorithm over K = Q gives a wrong
// answer, not merely a slow one (measured: "IntegrateLogPart failed: constructed algebraic log term
// failed exact derivative verification"). Section 3.3 "Binomial Polynomials" (printed p.261,
// `page_261.png`) gives the fix: Theorem 3.6 is Capelli's theorem (= Lang, Algebra, GTM 211, Ch. VI
// Thm 9.1, `pdf/Algebra (Serge Lang) GMT211.pdf` p.313) and the algorithm --
//
//	square-free factor g(x) = c * prod g_i(x)^{e_i}   (c in K, g_i monic in K[x]),
//	d = gcd(n, e_1, e_2, ...),
//	d == 1  =>  y^n - g is absolutely irreducible (nothing for this file to do),
//	d  > 1  =>  with m = n/d, T = prod g_i^{e_i/d}, c as above: y^n - g = y^n - c*T^d factors
//	            (Lang, Algebra II, GTM 211, Cor 2.2, the Chinese Remainder Theorem) as
//	            K(x)[y]/(y^n - c*T^d) = prod_phi K(x)[y]/(T^{deg phi} * phi(y^m/T)),
//	            one factor per monic K-irreducible factor phi of Z^d - c.
//
// (y^4 - 4*x^2 = (y^2-2*x)*(y^2+2*x) is the d=2, two-LINEAR-factor case of Z^2-4 = (Z-2)(Z+2);
// y^4 - 2*x^2 is the d=2, one-IRREDUCIBLE-quadratic-factor case of Z^2-2.)
//
// On the component of phi: y^m = kappa*T with phi(kappa) = 0, i.e. kappa := y^m/T is a CONSTANT of
// the algebra and a root of phi. E. Schultz, "Trager's algorithm for integration of algebraic
// functions revisited" (repo `pdf/done/IntegrationOnCurves.md`), Section 7 Lemma 7.4: integrate the
// differential on each component and recombine with the CRT idempotents (constants: D(e_phi) = 0)
// -- e_phi(Z) in K[Z] is 1 mod phi and 0 mod every other factor of Z^d - c (a single factor needs no
// idempotent at all, e_phi = 1). This file is the binomial-radical instance of exactly that lemma;
// radical_components.go is the square-root/Kummer instance. Both exist because neither's
// factorization method (squarefree-Kummer square classes there, Capelli-binomial here) covers the
// other's defect.
//
// Component integration. deg phi = 1: kappa lies in K = Q(params) already (Theorem 3.6's own linear
// factors, e.g. kappa = +-2 above), so the component's own radical is the CONCRETE
// u = (kappa*T)^(1/m) (m = 2: sqrt(kappa*T)) and IntegrateExpr runs on it directly. deg phi >= 2:
// kappa is a genuine algebraic number (a root of an irreducible phi of degree >= 2, e.g. sqrt(2) for
// Z^2-2) that cannot be handed to IntegrateExpr as a value at all, so it is integrated instead with
// a FRESH PARAMETER SYMBOL k standing in for kappa (u = (k*T)^(1/m)) and the parametric answer is
// mapped back afterward by substituting k -> y^m/T (the ACTUAL algebraic value). This is sound
// exactly when the parametric identity D(F(x,k)) = f(x,k), true for k an indeterminate, continues to
// hold after specializing k to the concrete algebraic number kappa -- a routine specialization
// argument for a rational identity in k, but ONLY an ELEMENTARY parametric answer may ever be
// specialized this way: a "non-elementary" verdict computed at a GENERIC k says nothing about the
// specific field K(x)(u), so it is never trusted (the bead's own caution) -- and both branches are
// independently re-checked by the same final acceptance gate regardless (see below), so a
// mis-classified degree (Capelli's own decision procedure declining on a parametric c, see
// factorBinomialZPolynomial) can only cost a decline, never a wrong answer.
//
// Mapping back is exact, not a rewrite of convenience: on the component, u and y := R^(1/n) are both
// literally the value (kappa*T)^(1/m) -- the SAME field element -- because y^m = kappa*T is
// precisely the component's defining relation. So substituting u -> y (and, for deg phi >= 2, the
// auxiliary k -> y^m/T once u is gone) is the identity embedding of Bronstein, Symbolic Integration
// I, Thm 3.2.4(i) (printed p.85): D commutes with it, so the answer stays an antiderivative. Writing
// every atom R^(j/n) appearing in the original integrand as y^j is exact for the same reason
// principal branches always allow it: R^(j/n) = (R^(1/n))^j is an INTEGER outer power of a single
// root, never a different branch choice (used identically by radical_branch_transport.go).
//
// Scope limits (say so, per CLAAUDE.md Section 7, rather than silently mishandling): this file
// handles ONE shared radicand R with every algebraic atom of the integrand a rational power of R
// (also cbrt/root/nthroot/surd forms). An integrand mixing genuinely independent radicals (e.g.
// sqrt(x) next to a binomial cube root of something else) is out of scope here -- decline and leave
// it to the existing pipeline (or, for Kummer-DEPENDENT square roots specifically, to
// radical_components.go). n = 2 (a plain square root) is also out of scope: that is already fully
// served by radical_branch_transport.go and friends, and this file has nothing to add there.
import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// binomialZVar names the (purely internal, never printed) polynomial variable used for the
// univariate factorization of Z^d - c. It never appears in any parsed or printed expression --
// e_phi(Z) is evaluated at a concrete AST via polyOverFieldEvalAST, never via string substitution --
// so no clash with a user variable or parameter is possible.
const binomialZVar = "Z"

// binomialAtomOccurrence records one occurrence, in the integrand as parsed, of the shared radicand
// R raised to a rational power p/q in lowest terms (q >= 2): expr is the EXACT AST node as written,
// kept by identity so it can be located again during substitution.
type binomialAtomOccurrence struct {
	expr ast.Expr
	p, q int
}

// binomialAtomExponent recognizes one algebraic-power AST shape and returns its base and reduced
// exponent p/q (q >= 2): a BinaryPow with a non-integer rational literal exponent, sqrt(.), cbrt(.),
// or a two-argument root(.,k)/nthroot(.,k)/surd(.,k) with a positive integer literal index k.
func binomialAtomExponent(e ast.Expr) (base ast.Expr, p, q int, ok bool) {
	switch t := e.(type) {
	case *ast.BinaryExpr:
		if t.Op != ast.BinaryPow {
			return nil, 0, 0, false
		}
		pp, qq, okE := extractRationalLiteralExponent(t.Right)
		if !okE || qq == 1 {
			return nil, 0, 0, false
		}
		return t.Left, pp, qq, true
	case *ast.CallExpr:
		if t.Callee == nil {
			return nil, 0, 0, false
		}
		switch strings.ToLower(t.Callee.Name) {
		case "sqrt":
			if len(t.Args) != 1 {
				return nil, 0, 0, false
			}
			return t.Args[0], 1, 2, true
		case "cbrt":
			if len(t.Args) != 1 {
				return nil, 0, 0, false
			}
			return t.Args[0], 1, 3, true
		case "root", "nthroot", "surd":
			if len(t.Args) != 2 {
				return nil, 0, 0, false
			}
			idx, numeric := evalNumericRationalConstant(t.Args[1])
			if !numeric || idx == nil || !idx.IsInt() || !idx.Num().IsInt64() {
				return nil, 0, 0, false
			}
			q64 := idx.Num().Int64()
			if q64 < 2 || q64 > 1<<16 {
				return nil, 0, 0, false
			}
			return t.Args[0], 1, int(q64), true
		}
	}
	return nil, 0, 0, false
}

// collectBinomialAtoms walks e and returns every algebraic-power atom whose base depends on
// variable, requiring them all to share ONE radicand R (equal in F = Q(params)(x)) -- ok=false means
// either no such atom was found, some atom's base is not itself rational in F (a nested radical), or
// two atoms disagreed on the radicand (a mixed-radical integrand, out of scope here). Matched atoms
// are not walked into further: a nested radical inside R would already fail the "rational in F"
// build check on R itself, and re-descending would only risk mis-flagging R's own subterms as
// spurious further atoms.
func collectBinomialAtoms(e ast.Expr, variable string, params []string) (atoms []binomialAtomOccurrence, radicand ast.Expr, ok bool) {
	var radicandRF *RationalFunc
	failed := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || failed {
			return
		}
		if base, p, q, isAtom := binomialAtomExponent(n); isAtom && containsVariable(base, variable) {
			rf := sqrtRadicandRational(base, variable, params)
			if rf == nil {
				failed = true
				return
			}
			if radicand == nil {
				radicand = base
				radicandRF = rf
			} else if d := radicandRF.Sub(rf); d == nil || !d.Simplify().IsZero() {
				failed = true
				return
			}
			atoms = append(atoms, binomialAtomOccurrence{expr: n, p: p, q: q})
			return
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		}
	}
	walk(e)
	if failed || len(atoms) == 0 {
		return nil, nil, false
	}
	return atoms, radicand, true
}

// substituteBinomialAtoms replaces every occurrence in atoms (matched by AST identity) by u raised
// to the integer power j = p*(n/q) (n is the overall lcm of every atom's q, so n/q is always exact;
// j == 1 substitutes u itself, mirroring the same "R^(j/n) = y^j" identity used throughout this
// file's header).
func substituteBinomialAtoms(e ast.Expr, atoms []binomialAtomOccurrence, n int, uAST ast.Expr) ast.Expr {
	jFor := make(map[ast.Expr]int, len(atoms))
	for _, a := range atoms {
		jFor[a.expr] = a.p * (n / a.q)
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(x ast.Expr) ast.Expr {
		if x == nil {
			return nil
		}
		if j, found := jFor[x]; found {
			switch j {
			case 0:
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			case 1:
				return cloneExprAST(uAST)
			default:
				return ast.NewPower(cloneExprAST(uAST), ast.NewInteger(big.NewInt(int64(j))))
			}
		}
		switch t := x.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: walk(t.Left), Right: walk(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: walk(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		default:
			return x
		}
	}
	return walk(e)
}

// mapBinomialUAtoms is the map-back half of substituteBinomialAtoms: it replaces every
// algebraic-power atom in e whose base equals kappaTRF BY VALUE (in F extended with any live fresh
// parameter symbol) with y^k, k = p*(m/q) for the atom's own reduced exponent p/q (m%q == 0 is
// required for a legitimate power of the component's own generator; anything else is left
// untouched, which binomialAnswerHasResidualAtom below will then catch and decline on). Nodes that
// do not match are still walked into, so a u-atom nested inside e.g. a log or arctan argument is
// still found.
func mapBinomialUAtoms(e ast.Expr, variable string, params []string, kappaTRF *RationalFunc, m int, yAST ast.Expr) ast.Expr {
	var walk func(ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		if n == nil {
			return nil
		}
		if base, p, q, isAtom := binomialAtomExponent(n); isAtom && kappaTRF != nil && q > 0 && m%q == 0 {
			if baseRF := sqrtRadicandRational(base, variable, params); baseRF != nil {
				if d := kappaTRF.Sub(baseRF); d != nil && d.Simplify().IsZero() {
					k := p * (m / q)
					switch k {
					case 0:
						return ast.NewNumberLiteral(big.NewRat(1, 1))
					case 1:
						return cloneExprAST(yAST)
					default:
						return ast.NewPower(cloneExprAST(yAST), ast.NewInteger(big.NewInt(int64(k))))
					}
				}
			}
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: walk(t.Left), Right: walk(t.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: walk(t.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(t.Args))
			for i, a := range t.Args {
				args[i] = walk(a)
			}
			return &ast.CallExpr{Callee: t.Callee, Args: args}
		default:
			return n
		}
	}
	return walk(e)
}

// binomialAnswerHasResidualAtom reports whether e still contains an algebraic-power atom that
// DEPENDS ON variable and is NOT an integer power of the shared radicand R (radicandRF) -- i.e.
// whether mapBinomialUAtoms left behind some x-dependent radical it failed to account for. Per the
// spec: "if any u-atom cannot be matched, not handled" -- this is that check, made precise and
// general (it subsumes the sqrt-only case, since binomialAtomExponent recognizes sqrt() too). Two
// kinds of atom are NEVER flagged: atoms of R itself (exactly the desired final form
// mapBinomialUAtoms just built), and atoms that do not depend on variable at all -- a radical built
// purely from parameters/the fresh kappa symbol (e.g. sqrt(kap), a genuine constant of the algebra,
// same standing as the numeric sqrt(2) that already appears unremarked in defect 1's own answer) is
// always fine to leave exactly as printed; it is never itself "the" u-atom this check exists to
// catch. This is why the caller runs this check BEFORE eliminating the fresh parameter symbol: once
// kap is replaced by y^m/T, an innocuous sqrt(kap) becomes the syntactically x-dependent (but still
// mathematically constant, since y^m/T IS kappa identically on this component) sqrt(y^m/T), which
// this check has no way to recognize as safe -- checking first, while kap is still a bare symbol,
// avoids that false positive entirely.
func binomialAnswerHasResidualAtom(e ast.Expr, variable string, params []string, radicandRF *RationalFunc) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || found {
			return
		}
		if base, _, _, isAtom := binomialAtomExponent(n); isAtom {
			if !containsVariable(base, variable) {
				return // depends at most on parameters/the fresh kappa symbol: always fine
			}
			baseRF := sqrtRadicandRational(base, variable, params)
			if baseRF == nil || radicandRF == nil {
				found = true
				return
			}
			if d := radicandRF.Sub(baseRF); d == nil || !d.Simplify().IsZero() {
				found = true
				return
			}
			return // an atom of R itself: exactly the desired mapped form, not residual
		}
		switch t := n.(type) {
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return found
}

// --- Trager Section 3.3 decomposition: d, m, T, c --------------------------------------------

// binomialFactorBlock is one nonconstant multiplicity-k squarefree block of N or D, made MONIC (its
// own leading coefficient divided out and folded into the accumulated constant), with exp the SIGNED
// exponent it contributes to R = N/D (positive from N, negative from D).
type binomialFactorBlock struct {
	poly *PolyOverField
	exp  int
}

// binomialSquarefreeBlocks squarefree-factors poly (Trager Section 3.3, printed p.261; the repo's
// Yun's-algorithm univariate squarefree factorization over the coefficient field K = Q(params),
// Squarefree in squarefree.go) and returns each nonconstant block made monic, together with the
// accumulated constant (poly's own content times each removed leading coefficient raised to its
// block's multiplicity). sign is +1 for N, -1 for D, so the returned exponents combine directly with
// N's into one signed list.
func binomialSquarefreeBlocks(poly *PolyOverField, sign int) ([]binomialFactorBlock, *RationalFunc, bool) {
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() {
		return nil, nil, false
	}
	if poly.Degree() == 0 {
		c := poly.Const
		if c == nil {
			c = rationalZero
		}
		return nil, c, true
	}
	factors, err := Squarefree(poly)
	if err != nil || len(factors) == 0 {
		return nil, nil, false
	}
	var constant *RationalFunc
	if factors[0] != nil {
		constant = factors[0].Const
	}
	if constant == nil {
		constant = rationalOne
	}
	var blocks []binomialFactorBlock
	for k := 1; k < len(factors); k++ {
		f := factors[k]
		if f == nil || f.Degree() <= 0 {
			continue
		}
		lc := f.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			return nil, nil, false
		}
		monic, err := f.DivByCoeff(lc)
		if err != nil || monic == nil {
			return nil, nil, false
		}
		constant = constant.Mul(rationalFuncPow(lc, k))
		blocks = append(blocks, binomialFactorBlock{poly: monic, exp: sign * k})
	}
	return blocks, constant.Simplify(), true
}

// binomialDecomposition is the Trager Section 3.3 data for one shared radicand: n is the overall
// root index (lcm of every atom's denominator), d = gcd(n, e_1, e_2, ...), m = n/d, c and T as in the
// file header (R = c * T^d exactly -- checked below, never assumed).
type binomialDecomposition struct {
	n, d, m int
	c       *RationalFunc
	T       *RationalFunc
}

// computeBinomialDecomposition computes the Section 3.3 decomposition of radicandRF = R and
// verifies it EXACTLY (R == c*T^d in F) before returning -- per CLAUDE.md Section 4, the
// reconstruction is checked by direct computation, never assumed sound from the bookkeeping alone
// (the same discipline as exactSquareRootRF's squaring-back check).
func computeBinomialDecomposition(radicandRF *RationalFunc, variable string, n int) (binomialDecomposition, bool) {
	if radicandRF == nil || radicandRF.IsZero() || n < 2 {
		return binomialDecomposition{}, false
	}
	radicandRF = radicandRF.Simplify()
	Npoly, err := PolyMVToPolyOverFieldByVar(radicandRF.Num, variable)
	if err != nil || Npoly == nil {
		return binomialDecomposition{}, false
	}
	Dpoly, err := PolyMVToPolyOverFieldByVar(radicandRF.Den, variable)
	if err != nil || Dpoly == nil {
		return binomialDecomposition{}, false
	}
	nBlocks, cN, ok := binomialSquarefreeBlocks(Npoly, 1)
	if !ok || cN == nil || cN.IsZero() {
		return binomialDecomposition{}, false
	}
	dBlocks, cD, ok := binomialSquarefreeBlocks(Dpoly, -1)
	if !ok || cD == nil || cD.IsZero() {
		return binomialDecomposition{}, false
	}
	c := cN.Div(cD).Simplify()

	allBlocks := append(append([]binomialFactorBlock{}, nBlocks...), dBlocks...)
	if len(allBlocks) == 0 {
		// R is already a constant to the n-th-root business (no polynomial factor at all):
		// nothing for the binomial-components machinery to split.
		return binomialDecomposition{}, false
	}
	d := n
	for _, b := range allBlocks {
		d = gcdInt(d, b.exp)
	}
	if d <= 1 || n%d != 0 {
		// d == 1: Theorem 3.6 already makes y^n - R absolutely irreducible, nothing to do
		// here. d <= 0 or n%d != 0 cannot happen given d is a gcd that includes n itself, but
		// stay defensive rather than divide by a bad value.
		return binomialDecomposition{}, false
	}
	m := n / d

	T := NewRationalOne()
	for _, b := range allBlocks {
		if b.exp%d != 0 {
			return binomialDecomposition{}, false // cannot happen: d divides every exp by construction
		}
		gRF, err := polyOverFieldToRationalFuncMultivariate(b.poly)
		if err != nil || gRF == nil {
			return binomialDecomposition{}, false
		}
		T = T.Mul(rationalFuncPow(gRF, b.exp/d))
	}
	T = T.Simplify()

	// Mandatory soundness gate: R = c * T^d exactly, checked by direct computation.
	check := c.Mul(rationalFuncPow(T, d)).Sub(radicandRF)
	if check == nil || !check.Simplify().IsZero() {
		return binomialDecomposition{}, false
	}

	return binomialDecomposition{n: n, d: d, m: m, c: c, T: T}, true
}

// --- Factoring Z^d - c over K = Q(params) (Capelli / Trager Theorem 3.6) ----------------------

// exactPthRootRF is exactSquareRootRF's general-p analogue: an EXACT and COMPLETE test for whether
// r is a perfect p-th power in F = Q(params)(x) (p prime), by the same method -- squarefree-factor
// S := Num*Den^(p-1) (so Den^p is already a perfect p-th-power denominator), require every
// non-constant factor's multiplicity divisible by p, and require the residual rational constant to
// be an exact integer p-th power in both its numerator and denominator (intNthRootIfPerfectPower).
// The candidate is squared-back (raised to the p-th power) against r before being trusted, per
// CLAUDE.md Section 4: never assert a wrong root, only decline.
func exactPthRootRF(r *RationalFunc, p int) (*RationalFunc, bool) {
	if p == 2 {
		return exactSquareRootRF(r)
	}
	if p < 2 {
		return nil, false
	}
	if r == nil || r.IsZero() {
		return NewRationalZero(), true
	}
	S := r.Num.Mul(polyMVPow(r.Den, p-1))

	var T *PolyMV
	if S.IsConstant() {
		T = polyOne
	} else {
		factors, ok := squarefreeFactorsMV(S)
		if !ok {
			return nil, false
		}
		T = polyOne
		for j, f := range factors {
			if f == nil {
				continue
			}
			mult := j + 1
			if mult%p != 0 && !f.IsConstant() {
				return nil, false
			}
			for k := 0; k < mult/p; k++ {
				T = T.Mul(f)
			}
		}
	}

	TT := polyMVPow(T, p)
	c, err := PolyMVExactDiv(S, TT)
	if err != nil || c == nil || !c.IsConstant() || c.IsZero() {
		return nil, false
	}
	cVal := c.Const
	if cVal == nil {
		return nil, false
	}
	sign := cVal.Sign()
	if sign < 0 && p%2 == 0 {
		return nil, false
	}
	numAbs := new(big.Int).Abs(cVal.Num())
	denAbs := new(big.Int).Abs(cVal.Denom())
	numRoot := intNthRootIfPerfectPower(numAbs, p)
	denRoot := intNthRootIfPerfectPower(denAbs, p)
	if numRoot == nil || denRoot == nil {
		return nil, false
	}
	if sign < 0 {
		numRoot = new(big.Int).Neg(numRoot)
	}
	rootConst := new(big.Rat).SetFrac(numRoot, denRoot)

	root := NewRationalFunc(NewPolyConst(rootConst), polyOne).Mul(NewRationalFunc(T, polyOne)).Div(NewRationalFunc(r.Den, polyOne))
	root = root.Simplify()

	check := rationalFuncPow(root, p).Sub(r)
	if check == nil || !check.Simplify().IsZero() {
		return nil, false
	}
	return root, true
}

// factorBinomialZPolynomial factors Z^d - c over K = Q(params) into its monic K-irreducible factors,
// per Trager Theorem 3.6 (= Capelli, Lang VI Thm 9.1). Numeric c (no parameters at all) uses the
// repo's complete univariate factorization over Q, FactorUnivariateQ, and always succeeds with the
// exact factor list. Parametric c is decided by the Capelli criterion directly: irreducible (a
// SINGLE factor Z^d - c) when, for every prime p | d, c is not a p-th power in K (p = 2:
// exactSquareRootRF; other p: exactPthRootRF), and, if 4 | d, c is not in -4*K^4. A reducible
// parametric c is only handled for d == 2 with c itself a square b^2 in K (factors Z-b, Z+b); any
// other reducible parametric case declines (ok=false) -- Capelli's own decision procedure can also
// simply be unable to decide a prime, and a "not proven a p-th power" is conservatively read as
// "irreducible" there, but that can only make this function offer the WRONG factor SET, never an
// unverified answer: the caller re-derives kappa as a fresh parameter on any factor of degree >= 1
// exactly as it already must for a genuinely irreducible factor, and the whole route's final
// acceptance gate (radicalTransportVerifies against the ORIGINAL integrand) still has to pass.
func factorBinomialZPolynomial(d int, c *RationalFunc) ([]*PolyOverField, bool) {
	if d < 2 || c == nil || c.IsZero() {
		return nil, false
	}
	zPoly := NewPolyOverFieldMonomial(binomialZVar, rationalOne, d).Sub(NewPolyOverFieldConst(c))

	if cVal, numeric := ratValueIfConstant(c); numeric {
		numPoly := NewPolyOverFieldMonomial(binomialZVar, rationalOne, d).Sub(NewPolyOverFieldConst(NewRationalConst(cVal)))
		rawFactors, err := FactorUnivariateQ(numPoly)
		if err != nil || len(rawFactors) == 0 {
			return nil, false
		}
		var out []*PolyOverField
		for _, f := range rawFactors {
			if f == nil || f.Degree() <= 0 {
				continue
			}
			out = append(out, f)
		}
		if len(out) == 0 || !binomialFactorsReconstruct(out, numPoly) {
			return nil, false
		}
		return out, true
	}

	// Parametric c: Capelli's criterion.
	isPthPowerForSomePrime := false
	for p := 2; p <= d; p++ {
		if !isPrime(p) || d%p != 0 {
			continue
		}
		if _, found := exactPthRootRF(c, p); found {
			isPthPowerForSomePrime = true
		}
	}
	inNeg4K4 := false
	if d%4 == 0 {
		scaled := c.Mul(NewRationalConst(big.NewRat(-1, 4)))
		if _, found := exactPthRootRF(scaled, 4); found {
			inNeg4K4 = true
		}
	}
	if !isPthPowerForSomePrime && !inNeg4K4 {
		return []*PolyOverField{zPoly}, true
	}
	if d == 2 {
		if b, sq := exactSquareRootRF(c); sq {
			zMinusB := NewPolyOverFieldMonomial(binomialZVar, rationalOne, 1).Sub(NewPolyOverFieldConst(b))
			zPlusB := NewPolyOverFieldMonomial(binomialZVar, rationalOne, 1).Add(NewPolyOverFieldConst(b))
			if !binomialFactorsReconstruct([]*PolyOverField{zMinusB, zPlusB}, zPoly) {
				return nil, false
			}
			return []*PolyOverField{zMinusB, zPlusB}, true
		}
	}
	return nil, false
}

// binomialFactorsReconstruct verifies factors multiply back to exactly target -- the mandatory
// soundness gate (CLAUDE.md Section 4) on both factorBinomialZPolynomial branches.
func binomialFactorsReconstruct(factors []*PolyOverField, target *PolyOverField) bool {
	product := NewPolyOverFieldConst(rationalOne)
	for _, f := range factors {
		if f == nil {
			return false
		}
		product = product.Mul(f)
	}
	diff := product.Sub(target)
	return diff != nil && diff.IsZero()
}

// binomialLinearFactorRoot returns the root kappa = -B/A of a degree-1 factor A*Z + B.
func binomialLinearFactorRoot(phi *PolyOverField) (*RationalFunc, bool) {
	if phi == nil || phi.Degree() != 1 {
		return nil, false
	}
	A := phi.LeadingCoeff()
	B := phi.Const
	if B == nil {
		B = rationalZero
	}
	if A == nil || A.IsZero() {
		return nil, false
	}
	return B.Neg().Div(A).Simplify(), true
}

// --- CRT idempotents (Lang, Algebra II, GTM 211, Cor 2.2) ------------------------------------

// binomialCRTIdempotents returns, for the pairwise-coprime factors phis of Z^d - c, the CRT
// idempotents e_i in K[Z] with e_i = 1 mod phis[i] and e_i = 0 mod phis[j] for every j != i: for
// P_i := prod_{j!=i} phis[j], extended-gcd(phis[i], P_i) gives u*phis[i] + v*P_i = g with g a nonzero
// CONSTANT (pairwise coprimality), and e_i := (v/g)*P_i satisfies both congruences directly, with no
// reduction modulo Z^d-c needed (a single factor needs no idempotent at all: e = 1).
func binomialCRTIdempotents(phis []*PolyOverField) ([]*PolyOverField, bool) {
	r := len(phis)
	if r == 0 {
		return nil, false
	}
	if r == 1 {
		return []*PolyOverField{NewPolyOverFieldConst(rationalOne)}, true
	}
	idem := make([]*PolyOverField, r)
	for i := 0; i < r; i++ {
		Pi := NewPolyOverFieldConst(rationalOne)
		for j := 0; j < r; j++ {
			if j == i {
				continue
			}
			Pi = Pi.Mul(phis[j])
		}
		_, v, g, err := PolyExtendedGCDFast(phis[i], Pi)
		if err != nil || v == nil || g == nil || g.IsZero() || g.Degree() != 0 || g.Const == nil {
			return nil, false
		}
		vOverG, err := v.DivByCoeff(g.Const)
		if err != nil || vOverG == nil {
			return nil, false
		}
		idem[i] = Pi.Mul(vOverG)
	}
	return idem, true
}

// binomialIdempotentsSound is the mandatory soundness gate (CLAUDE.md Section 4) on
// binomialCRTIdempotents' output: e_i^2 = e_i mod (Z^d - c) for every i, and sum_i e_i = 1 mod
// (Z^d - c) -- exactly the unit-test identities named in the spec, checked here before any
// idempotent is trusted to build an answer.
func binomialIdempotentsSound(idem []*PolyOverField, modulus *PolyOverField) bool {
	if len(idem) == 0 || modulus == nil {
		return false
	}
	sum := NewPolyOverFieldConst(rationalZero)
	for _, e := range idem {
		if e == nil {
			return false
		}
		_, sq, err := PolyDivide(e.Mul(e), modulus)
		if err != nil {
			return false
		}
		_, diff, err := PolyDivide(sq.Sub(e), modulus)
		if err != nil || diff == nil || !diff.IsZero() {
			return false
		}
		sum = sum.Add(e)
	}
	_, sumRem, err := PolyDivide(sum, modulus)
	if err != nil || sumRem == nil {
		return false
	}
	return sumRem.Sub(NewPolyOverFieldConst(rationalOne)).IsZero()
}

// polyOverFieldEvalAST builds an ast.Expr for p evaluated at Z := zExpr: sum of coeff*zExpr^exp
// terms, each coefficient converted via its own String() form (the same RationalFunc -> ast.Expr
// idiom used throughout this package, e.g. radical_square_class.go's exactSquareRootRF callers).
func polyOverFieldEvalAST(p *PolyOverField, zExpr ast.Expr) (ast.Expr, bool) {
	if p == nil || p.IsZero() {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	var terms []ast.Expr
	addTerm := func(coeff *RationalFunc, exp int) bool {
		if coeff == nil || coeff.IsZero() {
			return true
		}
		var powExpr ast.Expr
		if exp == 1 {
			powExpr = cloneExprAST(zExpr)
		} else if exp > 1 {
			powExpr = ast.NewPower(cloneExprAST(zExpr), ast.NewInteger(big.NewInt(int64(exp))))
		}
		if powExpr == nil {
			cAST, ok := rationalFuncToAST(coeff)
			if !ok {
				return false
			}
			terms = append(terms, cAST)
			return true
		}
		if coeff.IsOne() {
			terms = append(terms, powExpr)
			return true
		}
		cAST, ok := rationalFuncToAST(coeff)
		if !ok {
			return false
		}
		terms = append(terms, ast.NewMul(cAST, powExpr))
		return true
	}
	if !addTerm(p.Const, 0) {
		return nil, false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !addTerm(t.Coeff, t.Exp) {
			return nil, false
		}
	}
	if len(terms) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	result := terms[0]
	for _, tm := range terms[1:] {
		result = ast.NewAdd(result, tm)
	}
	return result, true
}

// rationalFuncToAST parses r's own String() form -- the same pattern radical_square_class.go and
// radical_components.go already use to turn a computed RationalFunc back into an ast.Expr.
func rationalFuncToAST(r *RationalFunc) (ast.Expr, bool) {
	if r == nil {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	s := r.Simplify().String()
	if strings.TrimSpace(s) == "" {
		return nil, false
	}
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		return nil, false
	}
	return e, true
}

// --- wiring into IntegrateExpr ----------------------------------------------------------------

// integrateOverBinomialComponents integrates an integrand whose algebraic atoms are all rational
// powers of ONE shared radicand R, when R's defining binomial y^n - R is reducible, or irreducible
// but not ABSOLUTELY irreducible, over K = Q(params) (Trager Theorem 3.4 / 3.6, file header).
// handled=false means "run the existing pipeline instead": either this route has nothing to do (no
// qualifying shared-radicand atoms, n < 3, or Trager's own d == 1 meaning the curve is already
// absolutely irreducible), or a required step could not be completed to the exact standard
// CLAUDE.md Section 4 demands -- this function never returns a guessed or partially verified answer.
//
// A root of a perfect power, R = c*T^n, is left to integrateOverConstantRatios: the root is T times a locally constant
// n-th root of c, and the later routes integrate with that one constant, which is shorter than a sum over its values.
func integrateOverBinomialComponents(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	return integrateOverComponentsOfBinomial(expr, variable, opts, false, tracers...)
}

// integrateOverConstantRatios is integrateOverBinomialComponents for R = c*T^n, with one integral for each value of the
// constant R^(1/n)/T. It runs last: the route that integrates with the constant as a parameter
// (integrate_constant_ratio_inner_radical.go) finds no answer for log(1+(x^3/(x+1)^3)^(1/3)).
func integrateOverConstantRatios(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false // a summand must not answer before the outermost request reaches the shorter route
	}
	return integrateOverComponentsOfBinomial(expr, variable, opts, true, tracers...)
}

func integrateOverComponentsOfBinomial(expr, variable string, opts *IntegrateOptions, constantRatio bool, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if strings.TrimSpace(expr) == "" || variable == "" {
		return nil, false
	}
	if opts == nil {
		opts = DefaultIntegrateOptions()
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	params := radicalTransportParams(variable, parsed)

	atoms, radicandAST, ok := collectBinomialAtoms(parsed, variable, params)
	if !ok {
		return nil, false
	}

	// Scope check (file header): every OTHER algebraic construct must be accounted for by the
	// atoms just found. Opaque them out with a placeholder ordinary symbol and require the rest
	// to build with NO algebraic extension at all. This is defense in depth beyond
	// collectBinomialAtoms' own equality gate (which already declines on a second, DIFFERENT
	// radicand): it also catches any algebraic construct binomialAtomExponent does not itself
	// recognize as a "rational power" shape.
	placeholder := chooseFreshAuxVar(parsed, "bcY")
	withoutAtoms := substituteBinomialAtoms(parsed, atoms, 1, &ast.Symbol{Name: placeholder})
	probeParams := append(append([]string{}, params...), placeholder)
	probe := NewFieldBuilderWithParams(variable, probeParams)
	if _, err := probe.BuildNormalized(withoutAtoms); err != nil || len(probe.Field.Extensions) != 0 {
		return nil, false
	}

	n := 0
	for _, a := range atoms {
		if n == 0 {
			n = a.q
		} else {
			n = lcmInt(n, a.q)
		}
	}
	if n < 3 {
		// n == 2 is the plain square-root case: fully served elsewhere already (file header).
		return nil, false
	}

	fb := NewFieldBuilderWithParams(variable, params)
	radicandRF, err := fb.BuildNormalized(radicandAST)
	if err != nil || radicandRF == nil || radicandRF.IsZero() || len(fb.Field.Extensions) != 0 {
		return nil, false
	}
	radicandRF = radicandRF.Simplify()

	decomp, ok := computeBinomialDecomposition(radicandRF, variable, n)
	if !ok || (decomp.m == 1) != constantRatio {
		return nil, false
	}

	factors, ok := factorBinomialZPolynomial(decomp.d, decomp.c)
	if !ok || len(factors) == 0 {
		return nil, false
	}

	idempotents, ok := binomialCRTIdempotents(factors)
	if !ok {
		return nil, false
	}
	zdMinusC := NewPolyOverFieldMonomial(binomialZVar, rationalOne, decomp.d).Sub(NewPolyOverFieldConst(decomp.c))
	if !binomialIdempotentsSound(idempotents, zdMinusC) {
		return nil, false
	}

	TAST, ok := rationalFuncToAST(decomp.T)
	if !ok {
		return nil, false
	}
	yAST := ast.NewPower(cloneExprAST(radicandAST), ast.NewNumberLiteral(big.NewRat(1, int64(n))))
	freshK := chooseFreshAuxVar(parsed, "kap")

	type componentResult struct {
		mapped  ast.Expr
		idemAST ast.Expr
		exact   bool
		outcome *IntegrationOutcome
	}
	components := make([]componentResult, 0, len(factors))

	for i, phi := range factors {
		var kappaAST ast.Expr
		var componentParams []string
		isFreshParam := phi.Degree() >= 2
		if !isFreshParam {
			kappaRF, ok := binomialLinearFactorRoot(phi)
			if !ok {
				return nil, false
			}
			kAST, ok := rationalFuncToAST(kappaRF)
			if !ok {
				return nil, false
			}
			kappaAST = kAST
			componentParams = params
		} else {
			kappaAST = &ast.Symbol{Name: freshK}
			componentParams = append(append([]string{}, params...), freshK)
		}

		kappaTAST := ast.NewMul(cloneExprAST(kappaAST), cloneExprAST(TAST))
		kappaTRF := sqrtRadicandRational(kappaTAST, variable, componentParams)
		if kappaTRF == nil {
			return nil, false
		}

		var uAST ast.Expr
		switch decomp.m {
		case 2:
			uAST = ast.NewCall("sqrt", kappaTAST)
		case 3:
			uAST = ast.NewCall("cbrt", kappaTAST)
		default:
			uAST = ast.NewPower(kappaTAST, ast.NewNumberLiteral(big.NewRat(1, int64(decomp.m))))
		}

		componentIntegrandAST := substituteBinomialAtoms(parsed, atoms, n, uAST)
		componentIntegrandStr := strings.TrimSpace(formatExpr(componentIntegrandAST))
		if componentIntegrandStr == "" {
			return nil, false
		}

		outcome, err := IntegrateExpr(componentIntegrandStr, variable, opts, tracers...)
		if err != nil || outcome == nil {
			return nil, false
		}
		got := strings.TrimSpace(outcome.Formatted)
		if got == "" || isNonElementaryOutputString(got) || containsNonParserDisplayNotation(got) {
			// Per the file header: a non-elementary (or undecided) verdict computed at a
			// GENERIC fresh parameter proves nothing about the specific field this
			// component actually lives in, so it is never trusted here -- decline.
			return nil, false
		}
		gotAST, perr := parser.Parse(got)
		if len(perr) > 0 || gotAST == nil {
			return nil, false
		}
		exactComponent := radicalTransportCertifiesExactly(got, componentIntegrandStr, variable)
		if outcome.Status != IntegrationStatusSuccess {
			if !exactComponent && !radicalTransportVerifies(got, componentIntegrandStr, variable, radicalTransportBindings(componentParams)) {
				return nil, false
			}
		}

		mapped := mapBinomialUAtoms(gotAST, variable, componentParams, kappaTRF, decomp.m, yAST)
		// Check for an unmatched u-atom BEFORE eliminating the fresh kappa symbol (see
		// binomialAnswerHasResidualAtom's own doc comment for why the order matters): a bare
		// sqrt(kap) here is a genuine constant of the algebra, not a residual u-atom, and only
		// LOOKS x-dependent after kap is replaced by y^m/T.
		if binomialAnswerHasResidualAtom(mapped, variable, params, radicandRF) {
			return nil, false
		}
		if isFreshParam {
			kappaMapped := ast.NewDiv(ast.NewPower(cloneExprAST(yAST), ast.NewInteger(big.NewInt(int64(decomp.m)))), cloneExprAST(TAST))
			mapped = substituteSymbolAST(mapped, freshK, kappaMapped)
		}

		idemArg := ast.NewDiv(ast.NewPower(cloneExprAST(yAST), ast.NewInteger(big.NewInt(int64(decomp.m)))), cloneExprAST(TAST))
		idemAST, ok := polyOverFieldEvalAST(idempotents[i], idemArg)
		if !ok {
			return nil, false
		}

		components = append(components, componentResult{mapped: mapped, idemAST: idemAST, exact: exactComponent, outcome: outcome})
	}
	if len(components) == 0 {
		return nil, false
	}

	var answerAST ast.Expr
	if len(components) == 1 {
		answerAST = components[0].mapped
	} else {
		for _, c := range components {
			term := ast.NewMul(c.idemAST, c.mapped)
			if answerAST == nil {
				answerAST = term
			} else {
				answerAST = ast.NewAdd(answerAST, term)
			}
		}
	}
	answerAST = cancelSameRadicandFactors(answerAST, variable, params)
	answerStr := strings.TrimSpace(formatExpr(answerAST))
	if answerStr == "" {
		return nil, false
	}

	// Final acceptance gate (CLAUDE.md Section 4, defence in depth): principal-branch complex AD
	// against the ORIGINAL integrand, regardless of how each component was individually accepted.
	if !radicalTransportVerifies(answerStr, expr, variable, radicalTransportBindings(params)) {
		return nil, false
	}
	// A component's answer may divide by a constant that is 0 on another component. Its idempotent is 0 there, and
	// 0*(1/0) has no value: 1/(x-((x-20)^3)^(1/3)) has a term with 1/(kappa-1), and kappa = 1 for x > 20.
	if noValueOnRealInterval(answerStr, expr, parsed, variable, []ast.Expr{TAST}) {
		return nil, false
	}

	allExact := true
	var notExact []string
	for i, c := range components {
		if !c.exact {
			allExact = false
			notExact = append(notExact, fmt.Sprintf("phi_%d", i+1))
		}
	}

	base := components[0].outcome
	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		ExactResult:    base.ExactResult,
		Trace:          base.Trace,
		Assumptions:    base.Assumptions,
		Extensions:     base.Extensions,
		Residuals:      base.Residuals,
		UsedHeuristics: base.UsedHeuristics,
	}
	semantics := IntegrationSemanticProvedElementary
	rank := -1
	for _, c := range components {
		if r := semanticElementaryRank(c.outcome.Semantics); r > rank {
			rank = r
			semantics = c.outcome.Semantics
		}
	}
	outcome.Formatted = answerStr
	outcome.Status = IntegrationStatusSuccess
	outcome.Semantics = semantics
	// A component answer that shipped as pending review (Ferratica-6mvdk) makes the combination
	// pending review (see radical_components.go): accepted as before, labelled unverified.
	anyPending := false
	for _, c := range components {
		if outcomeIsPendingReview(c.outcome) {
			anyPending = true
			break
		}
	}

	reason := fmt.Sprintf(
		"binomial radical y^%d = R split into %d function-field component(s) (Trager thesis Ch.3 "+
			"Section 3.3 Theorem 3.6 = Capelli/Lang Algebra VI Thm 9.1; Theorem 3.4 detects the "+
			"non-absolute-irreducibility; Lang Algebra II Cor 2.2 gives the direct-product "+
			"decomposition; Schultz \"Trager's algorithm... revisited\" Section 7 Lemma 7.4 combines "+
			"the components with CRT idempotents): ", n, len(factors))
	if allExact {
		reason += "exact on every component"
	} else {
		reason += "exact field certificate unavailable on component(s) " + strings.Join(notExact, ", ") +
			"; accepted by the principal-branch complex-AD identity test"
	}
	binomialVerification := newVerified("verified by principal-branch complex AD against the original integrand (radicalTransportVerifies)")
	if anyPending {
		binomialVerification = pendingReviewRecord("combined from component answers of which at least one is pending review (unverified); " +
			"the combination passed the principal-branch complex AD identity test against the original integrand (radicalTransportVerifies)")
	}
	outcome.Certificate = &IntegrationCertificate{
		Engine:       "binomial-function-algebra-components",
		Method:       "binomial-function-algebra-components",
		Verified:     binomialVerification.Certifies(),
		Verification: binomialVerification,
		Reason:       reason,
	}
	return outcome, true
}
