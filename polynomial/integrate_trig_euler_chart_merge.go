package polynomial

// Euler chart: merging of radical factors and extraction of perfect powers (Ferratica-klwpd).
//
// RUBI 4.3.1.2 / 4.3.2.1 integrands such as
//
//	sqrt(e*cos(theta))*sqrt(a + i*a*tan(theta)),        (d*sec(theta))^(2/3)*(a + i*a*tan(theta))^(5/3),
//	sqrt(a + i*a*tan(theta))/sqrt(tan(theta)),           cot(theta)*sqrt(a + i*a*tan(theta))
//
// are products of SEVERAL radicals (or of one radical with a perfect square hidden in its radicand). With
// w = exp(i*theta) their Euler images (integrate_trig_euler_chart.go) are radicals of DIFFERENT rational
// functions of w, so the inner pipeline faces a radical compositum and declines, although the product
// collapses:  e cos(theta) * (a + i a tan(theta)) = e a w,   e sec(theta) * (a + i a tan(theta)) =
// 4 e a w^3/(w^2+1)^2,   tan(theta) * (a + i a tan(theta)) = -2 i a w^2 (w^2-1)/(w^2+1)^2;  and a single
// radical sqrt(2 a w^2/(w^2+1)) carries the perfect square w^2.
//
// THEOREM (merging and extraction). Let R_1, ..., R_k be radical factors of the integrand that are
// top-level multiplicative factors (so the integrand is F = rest * prod_{j in numerator} R_j / prod_{j in
// denominator} R_j), R_j = B_j^(p_j) with B_j containing x and p_j = +-s_j/t_j a non-integer rational
// literal (sqrt(B) is p = 1/2, cbrt(B) is p = 1/3). Let q be a common denominator of the p_j, put
// e_j = (signed exponent of R_j in F) * q, an INTEGER, and let M(w) be the rational function of w
//
//	M = prod_j B_j(w)^(e_j)        (B_j(w) the Euler image of the radicand B_j).
//
// (1) MERGING. With Rprod = prod_num R_j / prod_den R_j,   (Rprod)^q = prod_j B_j^(e_j) = M, because
// for principal powers (B^p)^q = exp(q p Log B) = B^(qp) when qp is an integer. Hence
//
//	kappa1 = Rprod / M^(1/q)   satisfies   kappa1^q = Rprod^q / M = 1,
//
// so kappa1 is algebraic over the constants, therefore a constant of the derivation (Bronstein, Symbolic
// Integration I, section 3.3, Lemma 3.3.2), and locally constant on the domain (a differentiable function
// with values among the q-th roots of unity has derivative 0; Corless-Jeffrey, The Unwinding Number,
// pp.28-31, fix WHICH branch a radical denotes and never alter the algebra). So
//
//	integral F dx = kappa1 * integral (rest * M^(1/q)) dx.
//
// (2) EXTRACTION. Write M = c * P^q * T with c FREE OF w (a rational number, a power of i and parameter-only
// factors) and P a rational function and T a POLYNOMIAL in w: P and T are read off the squarefree
// decomposition of the numerator and of the denominator of M. A numerator factor of squarefree multiplicity
// m moves floor(m/q) copies into P and keeps m mod q in T; a denominator factor g of multiplicity m has
// g^(-m) = (g^(-ceil(m/q)))^q * g^(q ceil(m/q) - m), so ceil(m/q) copies move into the denominator of P and
// g^(q ceil(m/q) - m) joins T (this rationalizes the radicand: (1/(w^2+1))^(1/3) becomes
// (w^2+1)^(2/3)/(w^2+1)). Every factor is first split into its content in w, a parameter polynomial that
// joins c, and its primitive part. Then (P^q T)^(1/q) = kappa2 * P * T^(1/q) with kappa2^q = 1, and
// (c*Y)^(1/q) = kappa3 * c^(1/q) * Y^(1/q) with kappa3^q = 1, all locally constant. The constant c is
// DROPPED from the radicand instead of being carried inside it: with
//
//	kappa = Rprod / ( P(w) * T(w)^(1/q) )     at w = exp(i*theta),         (kappa^q = c, an x-free constant)
//
// kappa is algebraic over the constants (it is a q-th root of c), hence a constant (Lemma 3.3.2), locally
// constant on the domain, and
//
//	integral F dx = kappa * H(exp(i*theta)),   H an antiderivative of   h(w) = rest(w) * P(w) * T(w)^(1/q) / (i*beta*w),
//
// by the chain rule of integrate_trig_euler_chart.go (D(w) = i*beta*w, Lemma 3.2.2): D(kappa H(w(x))) =
// kappa h(w) i beta w = kappa rest P T^(1/q) = F, because kappa P T^(1/q) = Rprod and F = rest*Rprod. When T
// does not involve w the radical T^(1/q) is dropped from the image (kappa^q = c still holds with T = 1).
// Keeping c out of the radicand matters in practice: a radicand such as 4*a^3*w/e sends the inner pipeline
// into a parametric quartic root sum that its log-part construction cannot finish, while sqrt(w) is routine.
//
// WHERE CHECKED. The radical factors are read off the sin/cos-normalized integrand (`working`), whose values
// equal the original's, and appear in kappa exactly as written there; M, c, P and T are checked against each
// other at complex points (oddParitySameValues, an exact identity of rational functions by construction).
// The polynomial work is done over Q(params) with the imaginary unit kept as an algebraic constant: a
// numerator or denominator is split only when it is REAL (free of i) or PURELY IMAGINARY (i times a real
// polynomial), because the squarefree decomposition of a polynomial with a mixed real/imaginary part cannot
// be read off with i as a polynomial variable (gcds over Q(i) are not gcds over Q(t), t transcendental);
// such a polynomial is left whole inside T (no extraction from it, but the merge is still exact). RUBI's
// parameter e is renamed to a fresh symbol for the polynomial work (the builder reads the symbol e as
// Euler's number) and renamed back in c, P and T.
//
// ACCEPTANCE is that of tryIntegrateTrigEulerChart: a merged attempt is answered only through the same
// final check of the FINAL answer against the ORIGINAL integrand. The merged image goes first and the plain
// image follows if it yields nothing, so no integrand the route answered before is lost. A decline is "not
// handled", never a verdict about the integral.

import (
	"math/big"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// trigEulerMergeMaxIndex bounds the common denominator q of the merged radicals; trigEulerMergeMaxExp
	// bounds the absolute value of every integer exponent e_j of M (a performance guard: M is built as a
	// rational function and its squarefree decomposition computed).
	trigEulerMergeMaxIndex = 12
	trigEulerMergeMaxExp   = 40
	// trigEulerMergeMaxNodes bounds the size of M before its rational-function normal form is computed.
	trigEulerMergeMaxNodes = 2400
)

// trigEulerRadical is a radical factor R = B^p of the (sin/cos-normalized) integrand.
type trigEulerRadical struct {
	leaf  ast.Expr // the factor as it stands in `working`
	inDen bool     // the factor sits in a denominator
	base  ast.Expr // B, the radicand in sin/cos form
	p     *big.Rat // the literal exponent of the factor
	baseW ast.Expr // B(w): the radicand's Euler image, canonical
	eff   *big.Rat // the signed exponent of the factor in the integrand: p, or -p in a denominator
	exp   int64    // eff * q, the integer exponent of B(w) in M
}

// trigEulerCollectRadicals appends the radical factors of e that are top-level multiplicative factors:
// it descends through unary +/-, products and quotients (a quotient flips inDen on its right side) and
// recognizes sqrt(B), cbrt(B) and B^p with p a non-integer rational literal and B containing the variable.
func trigEulerCollectRadicals(e ast.Expr, inDen bool, variable string, out *[]trigEulerRadical) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		trigEulerCollectRadicals(n.Expr, inDen, variable, out)
		return
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			trigEulerCollectRadicals(n.Left, inDen, variable, out)
			trigEulerCollectRadicals(n.Right, inDen, variable, out)
			return
		case ast.BinaryDiv:
			trigEulerCollectRadicals(n.Left, inDen, variable, out)
			trigEulerCollectRadicals(n.Right, !inDen, variable, out)
			return
		}
	}
	var base ast.Expr
	var p *big.Rat
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt":
				base, p = n.Args[0], big.NewRat(1, 2)
			case "cbrt":
				base, p = n.Args[0], big.NewRat(1, 3)
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && !containsVariable(n.Right, variable) {
			if lit, isLit := extractSimpleRationalLiteral(n.Right); isLit && lit != nil && !lit.IsInt() {
				base, p = n.Left, lit
			}
		}
	}
	if base == nil || p == nil || !containsVariable(base, variable) {
		return
	}
	eff := new(big.Rat).Set(p)
	if inDen {
		eff.Neg(eff)
	}
	*out = append(*out, trigEulerRadical{leaf: e, inDen: inDen, base: base, p: p, eff: eff})
}

// trigEulerDropLeaves returns e with every listed radical leaf replaced by the number 1 (the tree is
// rebuilt only along the unary / product / quotient spine the leaves were collected from).
func trigEulerDropLeaves(e ast.Expr, drop map[ast.Expr]bool) ast.Expr {
	if drop[e] {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: trigEulerDropLeaves(n.Expr, drop)}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return tcMul(trigEulerDropLeaves(n.Left, drop), trigEulerDropLeaves(n.Right, drop))
		case ast.BinaryDiv:
			return tcDiv(trigEulerDropLeaves(n.Left, drop), trigEulerDropLeaves(n.Right, drop))
		}
	}
	return e
}

// trigEulerMergePlan is the outcome of trigEulerMergedImage: the image h(w) and the locally constant
// factors (kappa, already written with w = exp(i*theta)) that multiply its antiderivative.
type trigEulerMergePlan struct {
	image    ast.Expr
	extras   []ast.Expr // kappa and the constant 1/(i*beta); the antiderivative of image times them is the answer
	radicals int        // how many radical factors were merged
	index    int        // q: the common denominator of their exponents (kappa^q is free of x)
	radicand ast.Expr   // T, the polynomial left under the root (nil when no radical remains)
}

// trigEulerMergedImage builds the merged image of the file comment from the sin/cos-normalized integrand.
// (nil, false) means "no merge applies" (fewer than two radicals and nothing to extract, a radicand that is
// not a rational function of w, an exponent out of range, ...) and leaves the route to the unmerged image.
func trigEulerMergedImage(working, theta ast.Expr, thetaStr, wVar, variable string, beta ast.Expr) (plan *trigEulerMergePlan, ok bool) {
	return trigChartMergedImage(working, theta, thetaStr, wVar, variable, beta, trigEulerMergeChart)
}

// trigMergeChart describes a chart for trigChartMergedImage: how sin/cos are substituted, the non-constant
// factor of D(w) the image is divided by, the back-substitution of w and the constant factor 1/(...) of the
// Jacobian, which multiplies the answer next to kappa. requireGenuine: a single radical with no q-th power
// to extract is left to the chart's unmerged image.
type trigMergeChart struct {
	substitute     func(e ast.Expr, thetaStr, wVar, variable string) (ast.Expr, bool)
	finish         func(g ast.Expr, wVar, variable string) (ast.Expr, bool)
	replacement    func(theta ast.Expr) ast.Expr
	jacobian       func(beta ast.Expr) ast.Expr
	requireGenuine bool
	// splitRoot writes T^(1/q) as the product of the per-factor powers f_k^(m_k/q) of T = prod f_k^(m_k)
	// (trigSplitRoot), so that the image is a binomial product the AppellF1 route reads. The ratio of the
	// two presentations is another q-th root of unity, so kappa (built from the same product) still has
	// kappa^q = c.
	splitRoot bool
	// rationalDen, when set, is the non-constant Jacobian factor that finish divides by: the rational part
	// rest * P / rationalDen is then put into canonical form first (when it is a rational function of w),
	// and only the image check of finish is applied.
	rationalDen func(wVar string) ast.Expr
}

// trigFactoredRational writes the rational function r of w as c * prod f_k^(n_k) with the squarefree factors
// f_k expanded in w (oddParityPolyToAST, the presentation trigSplitRoot gives the radicands), so that a power
// of a factor that also occurs under the root is spelled identically there. ok=false when the factorization
// fails or does not reproduce the values of r.
func trigFactoredRational(r ast.Expr, wVar string, splitters []ast.Expr) (ast.Expr, bool) {
	p, t, c, _, ok := trigEulerPowerSplitAt(r, 1, wVar)
	if !ok || p == nil || exprMentionsSymbol(t, wVar) {
		return nil, false
	}
	nums, dens, sign := collectMulFactors(cloneExprAST(p))
	expand := func(fs []ast.Expr) []ast.Expr {
		out := make([]ast.Expr, 0, len(fs))
		for _, f := range trigSplitFactorsByGCD(fs, splitters, wVar) {
			base, k := f, int64(1)
			if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
				if kk, isInt := oddParityIntLiteral(b.Right); isInt && kk > 0 {
					base, k = b.Left, int64(kk)
				}
			}
			if oddParityIsPolynomialTree(base) && !oddParityMentionsConstantSymbol(base) {
				if poly, polyOK := oddParityToPoly(base); polyOK {
					normalized, negated := oddParityNormalizeLeadingSign(poly, wVar)
					if expanded := oddParityPolyToAST(normalized, wVar); oddParitySameValues(crsrIntPower(base, 2), crsrIntPower(expanded, 2), wVar) {
						base = expanded
						if negated && k%2 != 0 {
							sign = -sign
						}
					}
				}
			}
			out = append(out, crsrIntPower(base, k))
		}
		return out
	}
	factored := crsrAssembleQuotient(append([]ast.Expr{cloneExprAST(c)}, expand(nums)...), expand(dens))
	if sign < 0 {
		factored = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: factored}
	}
	if !oddParitySameValues(r, factored, wVar) {
		return nil, false
	}
	return factored, true
}

// oddParityNormalizeLeadingSign puts p into a canonical sign: among the monomials of its highest degree in
// wVar, the one with the smallest key gets a positive coefficient (so 1 - t^2 becomes -1 + t^2, and the
// parametric a + b + (b - a) t^2 and -a - b + (a - b) t^2 both become the latter); negated reports whether p
// was negated.
func oddParityNormalizeLeadingSign(p oddParityPoly, wVar string) (oddParityPoly, bool) {
	top, found := 0, false
	for key := range p {
		if d := oddParityMonoFromKey(key)[wVar]; !found || d > top {
			top, found = d, true
		}
	}
	if !found || top == 0 {
		return p, false
	}
	leadKey, haveLead := "", false
	for key := range p {
		if oddParityMonoFromKey(key)[wVar] == top && (!haveLead || key < leadKey) {
			leadKey, haveLead = key, true
		}
	}
	if !haveLead || p[leadKey].Sign() >= 0 {
		return p, false
	}
	return oddParityPolyAdd(oddParityPoly{}, p, true), true
}

// trigSplitFactorsByGCD splits each factor base^k of fs by its gcd with each splitter polynomial (the root
// bases and the Jacobian factor): a squarefree decomposition merges coprime factors of equal multiplicity
// ((t^2-1)(t^2+1) = t^4-1), and the binomial-product recognizers need (t^2-1) spelled as it is under the root.
// The split is an exact factorization (PolyMVGCD and PolyMVExactDiv over Q(params)); a factor that cannot
// be read as a polynomial is kept whole.
func trigSplitFactorsByGCD(fs, splitters []ast.Expr, wVar string) []ast.Expr {
	if len(splitters) == 0 {
		return fs
	}
	used := map[string]bool{}
	for _, f := range fs {
		collectFreeSymbols(f, used)
	}
	for _, g := range splitters {
		collectFreeSymbols(g, used)
	}
	eName := "ezq"
	for k := 1; used[eName]; k++ {
		eName = "ezq" + strconv.Itoa(k)
	}
	toPoly := func(e ast.Expr) *PolyMV {
		work := substituteSymbolAST(cloneExprAST(e), "e", &ast.Symbol{Name: eName})
		builder := NewFieldBuilderWithParams(wVar, collectFreeParams(work, wVar))
		rf, err := builder.Build(work)
		if err != nil || rf == nil || rf.Den == nil || !rf.Den.IsConstant() || rf.Num == nil {
			return nil
		}
		if rf.Den.Const == nil || rf.Den.Const.Cmp(big.NewRat(1, 1)) != 0 {
			return nil
		}
		return rf.Num
	}
	fromPoly := func(p *PolyMV) (ast.Expr, bool) {
		e, ok := trigEulerPolyExpr(p)
		if !ok {
			return nil, false
		}
		return substituteSymbolAST(e, eName, &ast.Symbol{Name: "e"}), true
	}
	var splitPolys []*PolyMV
	for _, g := range splitters {
		if gp := toPoly(g); gp != nil && polyMVDegreeIn(gp, wVar) > 0 {
			splitPolys = append(splitPolys, gp)
		}
	}
	var out []ast.Expr
	for _, f := range fs {
		base, k := f, int64(1)
		if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
			if kk, isInt := oddParityIntLiteral(b.Right); isInt && kk > 0 {
				base, k = b.Left, int64(kk)
			}
		}
		fp := toPoly(base)
		if fp == nil || polyMVDegreeIn(fp, wVar) == 0 {
			out = append(out, f)
			continue
		}
		pieces := []*PolyMV{fp}
		for _, gp := range splitPolys {
			var next []*PolyMV
			for _, piece := range pieces {
				h := PolyMVGCD(piece, gp)
				if h == nil || polyMVDegreeIn(h, wVar) == 0 || polyMVDegreeIn(h, wVar) == polyMVDegreeIn(piece, wVar) {
					next = append(next, piece)
					continue
				}
				q, err := PolyMVExactDiv(piece, h)
				if err != nil || q == nil {
					next = append(next, piece)
					continue
				}
				next = append(next, h, q)
			}
			pieces = next
		}
		if len(pieces) == 1 {
			out = append(out, f)
			continue
		}
		converted := make([]ast.Expr, 0, len(pieces))
		good := true
		for _, piece := range pieces {
			e, ok := fromPoly(piece)
			if !ok {
				good = false
				break
			}
			converted = append(converted, crsrIntPower(e, k))
		}
		if !good || !oddParitySameValues(crsrIntPower(base, k), crsrAssembleQuotient(converted, nil), wVar) {
			out = append(out, f)
			continue
		}
		out = append(out, converted...)
	}
	return out
}

// trigChartCheckImage checks that an image is a function of w alone (the check of the finish functions,
// without a division).
func trigChartCheckImage(image ast.Expr, wVar, variable string) (ast.Expr, bool) {
	if text := strings.TrimSpace(formatExpr(image)); text == "" {
		return nil, false
	} else if parsed, perrs := parser.Parse(text); len(perrs) > 0 || parsed == nil || containsVariable(parsed, variable) {
		return nil, false
	}
	return image, true
}

// trigEulerMergeChart is the Euler chart w = exp(i*theta): D(w) = i*beta*w.
var trigEulerMergeChart = trigMergeChart{
	substitute: trigEulerSubstitute,
	finish:     trigEulerFinishImageNoJacobian,
	replacement: func(theta ast.Expr) ast.Expr {
		return ast.NewCall("exp", ast.NewMul(trigEulerImaginaryUnit(), cloneExprAST(theta)))
	},
	jacobian: func(beta ast.Expr) ast.Expr {
		return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewMul(trigEulerImaginaryUnit(), cloneExprAST(beta)))
	},
	requireGenuine: true,
}

// trigChartMergedImage is trigEulerMergedImage for the chart described by spec.
func trigChartMergedImage(working, theta ast.Expr, thetaStr, wVar, variable string, beta ast.Expr, spec trigMergeChart) (plan *trigEulerMergePlan, ok bool) {
	defer func() {
		// The merge is an optimization of the route, never a requirement: a panic anywhere in the
		// rational-function machinery leaves the route with its unmerged image.
		if recover() != nil {
			plan, ok = nil, false
		}
	}()
	var all []trigEulerRadical
	trigEulerCollectRadicals(working, false, variable, &all)
	if len(all) == 0 {
		return nil, false
	}

	// The Euler image of every radicand; only radicands that are rational functions of w can join M.
	var set []trigEulerRadical
	q := int64(1)
	for _, r := range all {
		bw, imgOK := spec.substitute(r.base, thetaStr, wVar, variable)
		if !imgOK {
			return nil, false
		}
		bw = trigEulerCanonicalRational(bw, wVar)
		if !trigEulerIsRationalTree(bw) || !exprMentionsSymbol(bw, wVar) || trigEulerMentionsPi(bw) {
			continue
		}
		r.baseW = bw
		den := r.eff.Denom()
		if !den.IsInt64() {
			continue
		}
		q = trigEulerLcm(q, den.Int64())
		if q > trigEulerMergeMaxIndex {
			return nil, false
		}
		set = append(set, r)
	}
	if len(set) == 0 || q < 2 {
		return nil, false
	}
	var numF, denF []ast.Expr
	for i := range set {
		ej := new(big.Rat).Mul(set[i].eff, big.NewRat(q, 1))
		if !ej.IsInt() || !ej.Num().IsInt64() {
			return nil, false
		}
		set[i].exp = ej.Num().Int64()
		if set[i].exp == 0 || set[i].exp > trigEulerMergeMaxExp || set[i].exp < -trigEulerMergeMaxExp {
			return nil, false
		}
		if set[i].exp > 0 {
			numF = append(numF, crsrIntPower(set[i].baseW, set[i].exp))
		} else {
			denF = append(denF, crsrIntPower(set[i].baseW, -set[i].exp))
		}
	}
	m := crsrAssembleQuotient(numF, denF)

	pExpr, tExpr, _, genuine, splitOK := trigEulerPowerSplit(m, int(q), wVar)
	if !splitOK {
		// No usable decomposition: merge only (P = 1, T = M, constant left inside the radicand).
		pExpr, tExpr, genuine = nil, trigEulerCanonicalRational(m, wVar), false
	}
	if spec.requireGenuine && len(set) < 2 && !genuine {
		return nil, false // a single radical with no q-th power to extract: the unmerged route is unchanged
	}

	// rest(w): the integrand without the merged radicals.
	drop := map[ast.Expr]bool{}
	for _, r := range set {
		drop[r.leaf] = true
	}
	restImg, restOK := spec.substitute(trigEulerDropLeaves(working, drop), thetaStr, wVar, variable)
	if !restOK {
		return nil, false
	}
	restImg = trigEulerNormalizeRadicands(restImg, wVar)

	hasRadical := exprMentionsSymbol(tExpr, wVar)
	var root ast.Expr
	if hasRadical {
		if spec.splitRoot {
			root = trigSplitRoot(tExpr, int(q), wVar)
		} else {
			root = trigEulerRoot(tExpr, int(q))
		}
	}
	g := restImg
	if pExpr != nil {
		g = tcMul(g, cloneExprAST(pExpr))
	}
	finish := spec.finish
	if spec.rationalDen != nil {
		// rest * P / den as ONE canonical rational function of w (a value-checked rewrite), so the image is
		// a rational function times the root: the binomial-product recognizers need that shape.
		withDen := ast.Expr(ast.NewDiv(g, spec.rationalDen(wVar)))
		splitters := []ast.Expr{spec.rationalDen(wVar)}
		if hasRadical {
			rootNums, _, _ := collectMulFactors(cloneExprAST(tExpr))
			for _, f := range rootNums {
				if b, isPow := f.(*ast.BinaryExpr); isPow && b.Op == ast.BinaryPow {
					f = b.Left
				}
				splitters = append(splitters, f)
			}
		}
		if factored, factoredOK := trigFactoredRational(withDen, wVar, splitters); factoredOK {
			g = factored
			finish = trigChartCheckImage
		} else if canonical := trigEulerCanonicalRational(withDen, wVar); canonical != withDen {
			g = canonical
			finish = trigChartCheckImage
		}
	}
	if hasRadical {
		g = tcMul(g, cloneExprAST(root))
	}
	// The constant 1/(i*beta) of the Jacobian is NOT put into the image: it multiplies the answer next to
	// kappa, so that the image carries no explicit imaginary unit when `rest` has none (the inner pipeline's
	// radical routes decline an integrand that mentions i although the same integrand without the constant
	// i is routine, e.g. (w^2+1)^(-1/3)/w).
	image, imgOK := finish(g, wVar, variable)
	if !imgOK {
		return nil, false
	}

	// kappa = Rprod / (P * T^(1/q)), with w = exp(i*theta).
	var kNum, kDen []ast.Expr
	for _, r := range set {
		if r.inDen {
			kDen = append(kDen, cloneExprAST(r.leaf))
		} else {
			kNum = append(kNum, cloneExprAST(r.leaf))
		}
	}
	if pExpr != nil {
		kDen = append(kDen, cloneExprAST(pExpr))
	}
	if hasRadical {
		kDen = append(kDen, cloneExprAST(root))
	}
	kappa := crsrAssembleQuotient(kNum, kDen)
	kappa = substituteSymbolAST(kappa, wVar, spec.replacement(theta))
	jacobian := spec.jacobian(beta)
	plan = &trigEulerMergePlan{image: image, extras: []ast.Expr{kappa, jacobian}, radicals: len(set), index: int(q)}
	if hasRadical {
		plan.radicand = tExpr
	}
	return plan, true
}

// trigSplitRoot is T^(1/q) written as prod f_k^(m_k/q) for the top-level factors f_k^(m_k) of the polynomial
// T (sqrt(f) for m_k/q = 1/2); a T with a single factor, a quotient or a sign is written trigEulerRoot(T, q).
// (prod f_k^(m_k/q))^q = prod f_k^(m_k) = T for principal powers (each m_k/q * q is an integer), so the two
// presentations differ by a q-th root of unity, which is locally constant (Bronstein Lemma 3.3.2).
func trigSplitRoot(t ast.Expr, q int, wVar string) ast.Expr {
	nums, dens, sign := collectMulFactors(cloneExprAST(t))
	if len(nums) < 1 || len(dens) > 0 || sign < 0 {
		return trigEulerRoot(t, q)
	}
	factors := make([]ast.Expr, 0, len(nums))
	for _, f := range nums {
		base, k := f, int64(1)
		if b, ok := f.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if kk, isInt := oddParityIntLiteral(b.Right); isInt && kk > 0 {
				base, k = b.Left, int64(kk)
			}
		}
		// Expand the base in the chart variable ((t^2-1)*a + (-t^2-1)*b becomes -a - b + (a-b)*t^2), the
		// standard form the binomial-product recognizers read; a value-checked polynomial identity.
		// A factor whose leading coefficient in w is a negative number is negated (1 - t^2 becomes
		// -1 + t^2): (-f)^(m/q) = (a q-th root of (-1)^m) * f^(m/q) for principal powers, and that root of
		// unity is absorbed by kappa, which is built from this same root (kappa^q stays free of x).
		if oddParityIsPolynomialTree(base) && !oddParityMentionsConstantSymbol(base) {
			if poly, ok := oddParityToPoly(base); ok {
				poly, _ = oddParityNormalizeLeadingSign(poly, wVar)
				if expanded := oddParityPolyToAST(poly, wVar); oddParitySameValues(crsrIntPower(base, 2), crsrIntPower(expanded, 2), wVar) {
					base = expanded
				}
			}
		}
		e := big.NewRat(k, int64(q))
		switch {
		case e.IsInt():
			factors = append(factors, crsrIntPower(base, e.Num().Int64()))
		case e.Cmp(big.NewRat(1, 2)) == 0:
			factors = append(factors, ast.NewCall("sqrt", cloneExprAST(base)))
		default:
			factors = append(factors, ast.NewPower(cloneExprAST(base), ast.NewDiv(
				ast.NewNumberLiteral(new(big.Rat).SetInt(e.Num())), ast.NewNumberLiteral(new(big.Rat).SetInt(e.Denom())))))
		}
	}
	return crsrAssembleQuotient(factors, nil)
}

// trigEulerRoot is T^(1/q): sqrt(T) for q = 2, the principal power T^(1/q) otherwise.
func trigEulerRoot(t ast.Expr, q int) ast.Expr {
	if q == 2 {
		return ast.NewCall("sqrt", cloneExprAST(t))
	}
	return ast.NewPower(cloneExprAST(t), ast.NewDiv(
		ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewNumberLiteral(big.NewRat(int64(q), 1))))
}

func trigEulerLcm(a, b int64) int64 {
	if a <= 0 || b <= 0 {
		return trigEulerMergeMaxIndex + 1
	}
	g, x := a, b
	for x != 0 {
		g, x = x, g%x
	}
	return a / g * b
}

func trigEulerMentionsPi(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "pi", "π":
			return true
		}
	case *ast.UnaryExpr:
		return trigEulerMentionsPi(n.Expr)
	case *ast.BinaryExpr:
		return trigEulerMentionsPi(n.Left) || trigEulerMentionsPi(n.Right)
	}
	return false
}

// trigEulerMentionsEuler reports whether e mentions the symbol e (Euler's number to the field builder).
func trigEulerMentionsEuler(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == "e"
	case *ast.UnaryExpr:
		return trigEulerMentionsEuler(n.Expr)
	case *ast.BinaryExpr:
		return trigEulerMentionsEuler(n.Left) || trigEulerMentionsEuler(n.Right)
	}
	return false
}

// trigEulerPolyExpr reads a polynomial back as an expression (through its printed form, exactly as
// trigEulerCanonicalRational does).
func trigEulerPolyExpr(p *PolyMV) (ast.Expr, bool) {
	if p == nil {
		return nil, false
	}
	parsed, err := parseStandaloneExpr(strings.TrimSpace(p.String()))
	if err != nil || parsed == nil {
		return nil, false
	}
	return parsed, true
}

// trigEulerSplitImaginary splits a polynomial in (w, params, i) of degree <= 1 in i into its REAL form
// (imag = false, x0 = p) or its PURELY IMAGINARY form (imag = true, p = i * x0). A polynomial with both a
// real and an imaginary part is reported as ok = false.
func trigEulerSplitImaginary(p *PolyMV, iVar string) (imag bool, x0 *PolyMV, ok bool) {
	if iVar == "" || polyMVDegreeIn(p, iVar) == 0 {
		return false, p, true
	}
	if polyMVDegreeIn(p, iVar) > 1 {
		return false, nil, false
	}
	b := partialDerivative(p, iVar)
	a := p.Sub(b.Mul(NewPolyVar(iVar)))
	if a == nil || !a.IsZero() || b == nil || b.IsZero() {
		return false, nil, false
	}
	return true, b, true
}

// trigEulerPowerPart is the decomposition of one polynomial X = cst * (i or 1) * prod cf * prod f_k^k.
type trigEulerPowerPart struct {
	cst  *big.Rat   // the rational constant
	imag bool       // a factor i
	pf   []ast.Expr // factors moving into P (already raised to their exponent in P)
	tf   []ast.Expr // factors involving w staying in the radicand T, always in its NUMERATOR
	cf   []ast.Expr // factors free of w (parameters): they stay in the constant c
	// genuine: some factor involving w has squarefree multiplicity >= q, i.e. a real q-th power was
	// extracted (as opposed to the mere rationalization of a denominator factor of small multiplicity).
	genuine bool
}

// trigEulerDecomposePower writes the polynomial X as a rational constant times (i or 1) times the
// product of its squarefree-decomposition factors f_k^k and splits the factors that involve w between P
// and the radicand T. For the NUMERATOR of M (inDen = false) a factor of multiplicity k moves floor(k/q)
// copies into P and keeps k mod q in T. For the DENOMINATOR (inDen = true) a factor g of multiplicity k
// satisfies g^(-k) = (g^(-m))^q * g^(m q - k) with m = ceil(k/q): m copies move into the DENOMINATOR of P
// and g^(m q - k), an exponent in 0..q-1, joins the NUMERATOR of T. That keeps the radicand T a polynomial
// in w (a radicand with a denominator, such as (1/(w^2+1))^(1/3), is rationalized to (w^2+1)^(2/3)/(w^2+1)
// by the same identity), which is the form the inner pipeline integrates. A factor free of w stays whole in
// the constant. A polynomial with a mixed real/imaginary part is left whole in T (or, in the denominator,
// moved whole into the denominator of P with its (q-1)-th power joining T).
func trigEulerDecomposePower(x *PolyMV, q int, wVar, iVar string, inDen bool) (trigEulerPowerPart, bool) {
	part := trigEulerPowerPart{cst: big.NewRat(1, 1)}
	imag, x0, ok := trigEulerSplitImaginary(x, iVar)
	if !ok {
		whole, wholeOK := trigEulerPolyExpr(x)
		if !wholeOK {
			return part, false
		}
		switch {
		case polyMVDegreeIn(x, wVar) == 0:
			part.cf = append(part.cf, whole)
		case inDen:
			part.pf = append(part.pf, whole)
			part.tf = append(part.tf, crsrIntPower(whole, int64(q-1)))
		default:
			part.tf = append(part.tf, whole)
		}
		return part, true
	}
	part.imag = imag
	if x0.IsConstant() {
		if x0.Const == nil {
			return part, false
		}
		part.cst = new(big.Rat).Set(x0.Const)
		return part, true
	}
	factors, sqfOK := squarefreeFactorsMV(x0)
	if !sqfOK {
		return part, false
	}
	prod := polyOne
	for k, f := range factors {
		if f == nil || f.IsZero() {
			return part, false
		}
		for j := 0; j < k+1; j++ {
			prod = prod.Mul(f)
		}
	}
	cst, err := PolyMVExactDiv(x0, prod)
	if err != nil || cst == nil || !cst.IsConstant() || cst.Const == nil {
		return part, false
	}
	part.cst = new(big.Rat).Set(cst.Const)
	for k, f := range factors {
		mult := k + 1
		if f.IsConstant() {
			if f.Const != nil {
				part.cst.Mul(part.cst, new(big.Rat).SetFrac(
					new(big.Int).Exp(f.Const.Num(), big.NewInt(int64(mult)), nil),
					new(big.Int).Exp(f.Const.Denom(), big.NewInt(int64(mult)), nil)))
			}
			continue
		}
		// f = content * primitive, the content being the gcd of the coefficients of f as a polynomial
		// in w (a parameter-only factor): f^mult = content^mult * primitive^mult, the content joins the
		// constant, and only the primitive part splits into P and T.
		content, prim := f, polyOne
		if polyMVDegreeIn(f, wVar) > 0 {
			var splitOK bool
			content, prim, splitOK = trigEulerSplitContentInW(f, wVar)
			if !splitOK {
				return part, false
			}
		}
		if content.IsConstant() {
			if content.Const != nil {
				part.cst.Mul(part.cst, new(big.Rat).SetFrac(
					new(big.Int).Exp(content.Const.Num(), big.NewInt(int64(mult)), nil),
					new(big.Int).Exp(content.Const.Denom(), big.NewInt(int64(mult)), nil)))
			}
		} else {
			ce, ceOK := trigEulerPolyExpr(content)
			if !ceOK {
				return part, false
			}
			part.cf = append(part.cf, crsrIntPower(ce, int64(mult)))
		}
		if prim.IsConstant() {
			if prim.Const != nil {
				part.cst.Mul(part.cst, new(big.Rat).SetFrac(
					new(big.Int).Exp(prim.Const.Num(), big.NewInt(int64(mult)), nil),
					new(big.Int).Exp(prim.Const.Denom(), big.NewInt(int64(mult)), nil)))
			}
			continue
		}
		pe, peOK := trigEulerPolyExpr(prim)
		if !peOK {
			return part, false
		}
		moved, kept := mult/q, mult%q
		if mult >= q {
			part.genuine = true
		}
		if inDen {
			moved = (mult + q - 1) / q
			kept = moved*q - mult
		}
		if moved > 0 {
			part.pf = append(part.pf, crsrIntPower(pe, int64(moved)))
		}
		if kept > 0 {
			part.tf = append(part.tf, crsrIntPower(pe, int64(kept)))
		}
	}
	return part, true
}

// trigEulerSplitContentInW writes f = content * primitive with content = the gcd of the coefficients of f
// as a polynomial in w (a polynomial in the parameters, numeric content included) and primitive the exact
// quotient.
func trigEulerSplitContentInW(f *PolyMV, wVar string) (content, prim *PolyMV, ok bool) {
	pT, err := polyMVToPolyOverFieldByVar(f, wVar)
	if err != nil || pT == nil {
		return nil, nil, false
	}
	cRF := pT.Content()
	if cRF == nil || cRF.IsZero() || cRF.Den == nil || !cRF.Den.IsOne() {
		return nil, nil, false
	}
	content = cRF.Num
	qT, divOK := polyOverFieldDivideByPolyMVExact(pT, content)
	if !divOK {
		return nil, nil, false
	}
	prim, primOK := qT.ToPolyMVOK()
	if !primOK || prim == nil || prim.IsZero() {
		return nil, nil, false
	}
	return content, prim, true
}

// trigEulerPowerSplit writes the rational function M of w as c * P^q * T with c free of w: T is the part
// that stays under the radical (a product of powers m mod q of squarefree factors involving w), P the
// extracted part and c the constant (a rational number, a power of i and the parameter-only factors).
// pExpr is nil when no factor had to move (a denominator factor always moves, by rationalization); genuine
// reports whether a real q-th power was extracted (some squarefree multiplicity >= q). The constant is
// returned separately because it is removed from the radicand (see trigEulerMergedImage). ok = false when M is not a rational tree of the
// supported kind, the rational-function machinery fails, or the result does not reproduce the values of M
// (oddParitySameValues).
func trigEulerPowerSplit(m ast.Expr, q int, wVar string) (pExpr, tExpr, cExpr ast.Expr, genuine, ok bool) {
	if q < 2 {
		return nil, nil, nil, false, false
	}
	return trigEulerPowerSplitAt(m, q, wVar)
}

// trigEulerPowerSplitAt is trigEulerPowerSplit for any q >= 1. With q = 1 every factor moves into P (T is
// 1), so c * P is M with its numerator and denominator FACTORED (squarefree factors with multiplicities).
func trigEulerPowerSplitAt(m ast.Expr, q int, wVar string) (pExpr, tExpr, cExpr ast.Expr, genuine, ok bool) {
	defer func() {
		if recover() != nil {
			pExpr, tExpr, cExpr, genuine, ok = nil, nil, nil, false, false
		}
	}()
	if q < 1 || m == nil || !trigEulerIsRationalTree(m) || !exprMentionsSymbol(m, wVar) ||
		trigEulerMentionsPi(m) || trigEulerNodeCount(m) > trigEulerMergeMaxNodes {
		return nil, nil, nil, false, false
	}
	// The builder reads the symbol e as Euler's number: rename RUBI's parameter for the polynomial work.
	work, eName := m, ""
	if trigEulerMentionsEuler(m) {
		used := map[string]bool{}
		collectFreeSymbols(m, used)
		eName = "ezq"
		for k := 1; used[eName]; k++ {
			eName = "ezq" + strconv.Itoa(k)
		}
		work = substituteSymbolAST(m, "e", &ast.Symbol{Name: eName})
	}
	builder := NewFieldBuilderWithParams(wVar, collectFreeParams(work, wVar))
	rf, err := builder.Build(work)
	if err != nil || rf == nil || rf.IsZero() {
		return nil, nil, nil, false, false
	}
	canonical, err := CanonicalizeRationalFuncInConstantField(rf.Simplify(), builder.Field)
	if err != nil || canonical == nil || canonical.IsZero() {
		return nil, nil, nil, false, false
	}
	canonical = canonical.Simplify()
	if canonical == nil || canonical.Num == nil || canonical.Den == nil {
		return nil, nil, nil, false, false
	}
	iVar := builder.imagVar
	numPart, ok1 := trigEulerDecomposePower(canonical.Num, q, wVar, iVar, false)
	denPart, ok2 := trigEulerDecomposePower(canonical.Den, q, wVar, iVar, true)
	if !ok1 || !ok2 {
		return nil, nil, nil, false, false
	}

	// P = prod pfN / prod pfD; T = prod tfN * prod tfD, a polynomial (the denominator's kept powers sit in
	// the numerator of T, see trigEulerDecomposePower).
	var p ast.Expr
	if len(numPart.pf) > 0 || len(denPart.pf) > 0 {
		p = crsrAssembleQuotient(numPart.pf, denPart.pf)
	}
	t := crsrAssembleQuotient(append(append([]ast.Expr(nil), numPart.tf...), denPart.tf...), nil)
	// c = cstN/cstD * i^(imagN) * (1/i)^(imagD) * prod cfN / prod cfD; 1/i = -i, so a purely imaginary
	// denominator contributes -i and i/i cancels.
	cst := new(big.Rat).Quo(numPart.cst, denPart.cst)
	if !numPart.imag && denPart.imag {
		cst.Neg(cst)
	}
	cNum := append([]ast.Expr(nil), numPart.cf...)
	if numPart.imag != denPart.imag {
		cNum = append([]ast.Expr{trigEulerImaginaryUnit()}, cNum...)
	}
	if cst.Cmp(big.NewRat(1, 1)) != 0 {
		cNum = append([]ast.Expr{ast.NewNumberLiteral(cst)}, cNum...)
	}
	c := crsrAssembleQuotient(cNum, denPart.cf)

	// The decomposition must reproduce M's values: M = c * P^q * T.
	check := ast.Expr(ast.NewMul(cloneExprAST(c), cloneExprAST(t)))
	if p != nil {
		check = ast.NewMul(crsrIntPower(p, int64(q)), check)
	}
	if !oddParitySameValues(work, check, wVar) {
		return nil, nil, nil, false, false
	}
	if eName != "" {
		e := &ast.Symbol{Name: "e"}
		t = substituteSymbolAST(t, eName, e)
		c = substituteSymbolAST(c, eName, e)
		if p != nil {
			p = substituteSymbolAST(p, eName, e)
		}
	}
	return p, t, c, numPart.genuine || denPart.genuine, true
}

// trigEulerCancelCommonFactors cancels the factors that occur, spelled identically, in the numerator and
// in the denominator of the top-level product of e (x/x = 1 wherever x is nonzero and finite: the root
// T(exp(i*theta))^(1/q) of kappa meets the same root inside the inner antiderivative). Only a presentation
// step: the value is unchanged off the zero set of the cancelled factor, and the finished answer is checked
// against the original integrand afterwards. e is returned unchanged when nothing cancels.
func trigEulerCancelCommonFactors(e ast.Expr) ast.Expr {
	nums, dens, sign := collectMulFactors(cloneExprAST(e))
	if len(dens) == 0 || len(nums) == 0 {
		return e
	}
	denText := make([]string, len(dens))
	for i, d := range dens {
		denText[i] = formatExpr(d)
	}
	used := make([]bool, len(dens))
	var keepNum []ast.Expr
	cancelled := false
	for _, n := range nums {
		t := formatExpr(n)
		hit := false
		if lit, isLit := tcLiteral(n); !isLit || lit.Cmp(big.NewRat(1, 1)) != 0 {
			for j := range dens {
				if !used[j] && denText[j] == t {
					used[j], hit, cancelled = true, true, true
					break
				}
			}
		}
		if !hit {
			keepNum = append(keepNum, n)
		}
	}
	if !cancelled {
		return e
	}
	var keepDen []ast.Expr
	for j, d := range dens {
		if !used[j] {
			keepDen = append(keepDen, d)
		}
	}
	out := crsrAssembleQuotient(keepNum, keepDen)
	if sign < 0 {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out
}
