package polynomial

// Radical merge of the tangent chart over Q(i) (Ferratica-klwpd).
//
// The tan chart u = tan(theta) maps an integrand with the imaginary unit, such as
// (a + i*a*tan)^(7/2) * (c - i*c*tan)^(5/2), to an image with one radical per factor:
// (a + i*a*u)^(7/2) * (c - i*c*u)^(5/2). The product of the radicands collapses over Q(i)
// ((1 + i*u)(1 - i*u) = 1 + u^2), but with the radicals kept apart the inner integration sees two
// conjugate linear radicals with parameters, and its two-affine rationalization over Q(i) ran for
// more than ten minutes (RUBI 4.3.3.1 rows 816, 817). mergeImaginaryRadicals replaces the radicals by
// one radical of a polynomial with its perfect powers extracted, times a locally constant factor.

import (
	"math/big"
	"math/bits"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
)

// mergeImaginaryRadicals merges the top-level radical factors R_j = B_j^(p_j) of an integrand with the
// imaginary unit into one radical when their product collapses over Q(i)(params): (a + i*a*tan)^(7/2) *
// (c - i*c*tan)^(7/2) has chart radicands a(1+i*u) and c(1-i*u) whose product is a*c*(1+u^2). With q the
// common denominator of the p_j and e_j = q * (signed exponent of R_j), M = prod B_j(u)^(e_j) is a rational
// function of u and (prod_num R_j / prod_den R_j)^q = M; tangentChartPowerSplitOverK writes M = c * P^q * T
// over Q(i)(params) (c free of u; the primitive parts of the radicands must have coefficients in Q(i)). Then kappa = Rprod / (P * T^(1/q)) satisfies kappa^q = c, so kappa is algebraic
// over the constants, hence a constant (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2), and
// int F dx = kappa * int rest * P * T^(1/q) dx. The radicals are replaced in the image by P * T^(1/q) (one
// leaf takes it, the others become 1); kappa is written with the integrand's own radicals and P, T at
// u = kept(theta). It applies only with two or more radicals of one common index q, every chart radicand a
// rational function of u (cot^(5/2) has radicand 1/u in the tan chart), and a genuine extraction (a q-th
// power found); otherwise nothing changes. Without it the image kept two
// radicals of conjugate linear radicands, and the two-affine rationalization over Q(i) with the parameters
// A, B, a, c ran for more than ten minutes (RUBI 4.3.3.1 rows 816, 817; Ferratica-klwpd).
func (b *tangentChartBuilder) mergeImaginaryRadicals(working, theta ast.Expr) []ast.Expr {
	if theta == nil {
		return nil
	}
	var all []trigEulerRadical
	trigEulerCollectRadicals(working, false, b.variable, &all)
	if len(all) < 2 {
		return nil
	}
	q := int64(1)
	for i := range all {
		f, ok := b.form(all[i].base)
		if !ok {
			return nil
		}
		radicand, ok := b.final(f)
		if !ok || !trigEulerIsRationalTree(radicand) {
			return nil
		}
		all[i].baseW = radicand
		// One common index only: radicals of different indices (tan^(4/3) * (a+i*a*tan)^(1/2)) have
		// coprime radicands that do not collapse, and merging them would trade a cube root and a square
		// root for a sixth root of their product (16 rows of RUBI 4.3.2 lost their answers that way).
		den := all[i].eff.Denom()
		if !den.IsInt64() || (i > 0 && den.Int64() != q) {
			return nil
		}
		q = den.Int64()
		if q > trigEulerMergeMaxIndex {
			return nil
		}
	}
	if q < 2 {
		return nil
	}
	var numF, denF []ast.Expr
	for i := range all {
		ej := new(big.Rat).Mul(all[i].eff, big.NewRat(q, 1))
		if !ej.IsInt() || !ej.Num().IsInt64() {
			return nil
		}
		e := ej.Num().Int64()
		if e == 0 || e > trigEulerMergeMaxExp || e < -trigEulerMergeMaxExp {
			return nil
		}
		if e > 0 {
			numF = append(numF, crsrIntPower(all[i].baseW, e))
		} else {
			denF = append(denF, crsrIntPower(all[i].baseW, -e))
		}
	}
	m := crsrAssembleQuotient(numF, denF)
	// The split is computed over K = Q(i) (tangentChartPowerSplitOverK), never with i free: the free-i
	// split of trigEulerPowerSplit keeps a polynomial with mixed real and imaginary parts whole, so it
	// misses (1+i*u)^7 (1-i*u)^5 = (1+u^2)^5 (1+i*u)^2, and for 1/(sqrt(c+d*tan)*(a+i*a*tan)^(3/2)) it
	// merged two linear radicals into the square root of a quintic (genus 2), on which the inner
	// integration ran for minutes. A parametric radicand is therefore left unmerged.
	pExpr, tExpr, genuine, ok, parts := tangentChartPowerSplitOverK(m, int(q), b.uVar)
	if !ok || !genuine {
		return nil
	}
	var merged ast.Expr = tcOne()
	if pExpr != nil {
		merged = cloneExprAST(pExpr)
	}
	hasRadical := tExpr != nil && exprMentionsSymbol(tExpr, b.uVar)
	if hasRadical {
		merged = tcMul(merged, trigEulerRoot(tExpr, int(q)))
	}
	// Which leaf carries the merged factor: a numerator leaf if there is one, else a denominator leaf
	// carrying its reciprocal.
	target := -1
	for i := range all {
		if !all[i].inDen {
			target = i
			break
		}
	}
	inDenTarget := target < 0
	targetForm := merged
	if inDenTarget {
		target = 0
		targetForm = tcDiv(tcOne(), merged)
	}
	// The real and imaginary parts of P, when the radicand is real: the leaf takes (re/norm)*T^(1/q)
	// in one image and (im/norm)*T^(1/q) in the other (tangentChartSplitImaginaryParts).
	if parts != nil {
		partForm := func(e ast.Expr) *tangentChartForm {
			if e == nil {
				return nil
			}
			f := tcDiv(cloneExprAST(e), cloneExprAST(parts.norm))
			if hasRadical {
				f = tcMul(f, trigEulerRoot(tExpr, int(q)))
			}
			if inDenTarget {
				f = tcDiv(tcOne(), f)
			}
			return &tangentChartForm{f, 0}
		}
		b.mergeParts = &tangentChartMergeParts{leaf: all[target].leaf, re: partForm(parts.re), im: partForm(parts.im)}
	}
	if b.override == nil {
		b.override = map[ast.Expr]tangentChartForm{}
	}
	var kNum, kDen []ast.Expr
	for i := range all {
		if i == target {
			b.override[all[i].leaf] = tangentChartForm{targetForm, 0}
		} else {
			b.override[all[i].leaf] = tangentChartForm{tcOne(), 0}
		}
		if all[i].inDen {
			kDen = append(kDen, cloneExprAST(all[i].leaf))
		} else {
			kNum = append(kNum, cloneExprAST(all[i].leaf))
		}
	}
	kept := b.keptName()
	atTheta := func(e ast.Expr) ast.Expr {
		return substituteSymbolAST(cloneExprAST(e), b.uVar, ast.NewCall(kept, cloneExprAST(theta)))
	}
	if pExpr != nil {
		kDen = append(kDen, atTheta(pExpr))
	}
	if hasRadical {
		kDen = append(kDen, atTheta(trigEulerRoot(tExpr, int(q))))
	}
	return []ast.Expr{crsrAssembleQuotient(kNum, kDen)}
}

// tangentChartPowerSplitOverK writes the rational function M of u as c * P^q * T over
// K = Q(i)(params), with c free of u and T a polynomial in u: the K-arithmetic counterpart of
// trigEulerPowerSplit, whose squarefree decomposition treats i as a free symbol and so keeps a
// polynomial with mixed real and imaginary parts whole.
//
// THE MATHEMATICS. Write M = N/D in lowest terms over K (divide out gcd_K(N, D), a gcd in K[u]
// modulo i^2+1), N = lc(N) * prod_k A_k^k and D = lc(D) * prod_k B_k^k (Yun's algorithm in K[u],
// Bronstein, Symbolic Integration I, p.32, kArith.squarefreeLayers). Then
//
//	A_k^k = (A_k^(floor(k/q)))^q * A_k^(k mod q),
//	B_k^(-k) = (B_k^(-m))^q * B_k^(m q - k) with m = ceil(k/q),
//
// so P = prod A_k^(floor(k/q)) / prod B_k^m, T = prod A_k^(k mod q) * prod B_k^(m q - k) and
// c = lc(N)/lc(D) give M = c * P^q * T exactly. genuine reports a multiplicity k >= q (a real q-th
// power found, not only a rationalized denominator). The identity is checked on values before it is
// returned (oddParitySameValues).
//
// SCOPE. The u-content of N and D (a polynomial in the parameters) joins c; the primitive parts must
// have coefficients in Q(i) (no parameter), which keeps every gcd a numeric one. A parametric
// primitive part, a constant field without i, or any arithmetic failure is ok = false ("not
// handled": the caller keeps the radicals apart).
func tangentChartPowerSplitOverK(m ast.Expr, q int, uVar string) (pExpr, tExpr ast.Expr, genuine, ok bool, parts *tangentChartImaginaryParts) {
	defer func() {
		if recover() != nil {
			pExpr, tExpr, genuine, ok, parts = nil, nil, false, false, nil
		}
	}()
	if q < 2 || m == nil || !trigEulerIsRationalTree(m) || !exprMentionsSymbol(m, uVar) ||
		trigEulerMentionsPi(m) || trigEulerNodeCount(m) > trigEulerMergeMaxNodes {
		return nil, nil, false, false, nil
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
	builder := NewFieldBuilderWithParams(uVar, collectFreeParams(work, uVar))
	rf, err := builder.Build(work)
	if err != nil || rf == nil || rf.IsZero() || builder.imagVar != "i" ||
		!constantFieldContainsImaginaryUnit(builder.Field) {
		return nil, nil, false, false, nil
	}
	canonical, err := CanonicalizeRationalFuncInConstantField(rf.Simplify(), builder.Field)
	if err != nil || canonical == nil || canonical.IsZero() {
		return nil, nil, false, false, nil
	}
	canonical = canonical.Simplify()
	if canonical == nil || canonical.Num == nil || canonical.Den == nil {
		return nil, nil, false, false, nil
	}
	// u-contents (parameter polynomials) join the constant; the primitive parts go to K[u].
	splitContent := func(x *PolyMV) (content, prim *PolyMV, ok bool) {
		if polyMVDegreeIn(x, uVar) == 0 {
			return x, polyOne, true
		}
		return trigEulerSplitContentInW(x, uVar)
	}
	numContent, numPrim, ok1 := splitContent(canonical.Num)
	denContent, denPrim, ok2 := splitContent(canonical.Den)
	if !ok1 || !ok2 {
		return nil, nil, false, false, nil
	}
	allowed := map[string]bool{uVar: true, "i": true}
	if !polyMVVarsSubset(numPrim, allowed) || !polyMVVarsSubset(denPrim, allowed) {
		return nil, nil, false, false, nil
	}
	k := newKArith(builder.Field, uVar)
	if k == nil {
		return nil, nil, false, false, nil
	}
	toK := func(x *PolyMV) (*PolyOverField, error) {
		pf, err := polyMVToPolyOverFieldByVar(x, uVar)
		if err != nil {
			return nil, err
		}
		return k.canon(pf)
	}
	nK, err := toK(numPrim)
	if err != nil || nK.IsZero() {
		return nil, nil, false, false, nil
	}
	dK, err := toK(denPrim)
	if err != nil || dK.IsZero() {
		return nil, nil, false, false, nil
	}
	if g, gerr := k.gcd(nK, dK); gerr != nil {
		return nil, nil, false, false, nil
	} else if g.Degree() > 0 {
		if nK, err = k.exactDiv(nK, g); err != nil {
			return nil, nil, false, false, nil
		}
		if dK, err = k.exactDiv(dK, g); err != nil {
			return nil, nil, false, false, nil
		}
	}
	one := NewPolyOverFieldConst(NewRationalOne())
	pNum, pDen, t := one, one, one
	var lcs [2]*RationalFunc
	for side, x := range []*PolyOverField{nK, dK} {
		if x.Degree() == 0 {
			lcs[side] = x.LeadingCoeff()
			continue
		}
		monic, lead, merr := k.monic(x)
		if merr != nil {
			return nil, nil, false, false, nil
		}
		lcs[side] = lead
		layers, lerr := k.squarefreeLayers(monic)
		if lerr != nil {
			return nil, nil, false, false, nil
		}
		for _, l := range layers {
			moved, kept := l.mult/q, l.mult%q
			if side == 1 {
				moved = (l.mult + q - 1) / q
				kept = moved*q - l.mult
			}
			if l.mult >= q {
				genuine = true
			}
			if moved > 0 {
				pw, perr := k.pow(l.base, moved)
				if perr != nil {
					return nil, nil, false, false, nil
				}
				if side == 0 {
					pNum, err = k.mul(pNum, pw)
				} else {
					pDen, err = k.mul(pDen, pw)
				}
				if err != nil {
					return nil, nil, false, false, nil
				}
			}
			if kept > 0 {
				pw, perr := k.pow(l.base, kept)
				if perr != nil {
					return nil, nil, false, false, nil
				}
				if t, err = k.mul(t, pw); err != nil {
					return nil, nil, false, false, nil
				}
			}
		}
	}
	if lcs[0] == nil || lcs[1] == nil || lcs[1].IsZero() {
		return nil, nil, false, false, nil
	}
	parse := func(s string) (ast.Expr, bool) {
		e, perr := parseStandaloneExpr(strings.TrimSpace(s))
		return e, perr == nil && e != nil
	}
	pNumE, okA := parse(pNum.String())
	pDenE, okB := parse(pDen.String())
	tE, okC := parse(t.String())
	lcNE, okD := parse(lcs[0].String())
	lcDE, okE := parse(lcs[1].String())
	cNumE, okF := trigEulerPolyExpr(numContent)
	cDenE, okG := trigEulerPolyExpr(denContent)
	if !okA || !okB || !okC || !okD || !okE || !okF || !okG {
		return nil, nil, false, false, nil
	}
	var pDens []ast.Expr
	if pDen.Degree() > 0 {
		pDens = []ast.Expr{pDenE}
	}
	p := crsrAssembleQuotient([]ast.Expr{pNumE}, pDens)
	c := crsrAssembleQuotient([]ast.Expr{cNumE, lcNE}, []ast.Expr{cDenE, lcDE})
	// The decomposition must reproduce M's values: M = c * P^q * T.
	check := ast.NewMul(crsrIntPower(p, int64(q)), ast.NewMul(c, cloneExprAST(tE)))
	if !oddParitySameValues(work, check, uVar) {
		return nil, nil, false, false, nil
	}
	parts = tangentChartSplitImaginaryParts(k, pNum, pDen, t, uVar)
	if eName != "" {
		e := &ast.Symbol{Name: "e"}
		p = substituteSymbolAST(p, eName, e)
		tE = substituteSymbolAST(tE, eName, e)
	}
	return p, tE, genuine, true, parts
}

// tangentChartMergeParts records, for a merge whose factor P splits into real and imaginary parts, the
// leaf that carries the merged factor and its form in the real-part image (re) and in the
// imaginary-part image (im); nil when that part is zero.
type tangentChartMergeParts struct {
	leaf   ast.Expr
	re, im *tangentChartForm
}

// tangentChartImaginaryParts writes the extracted factor P of a merge as (re + i*im)/norm with re, im
// and norm free of i (re or im nil when that part is zero).
type tangentChartImaginaryParts struct {
	re, im, norm ast.Expr
}

// tangentChartSplitImaginaryParts splits P = num/den, num and den in Q(i)[u], into its real and
// imaginary parts when P mentions i and the radicand T does not. With conj the automorphism i -> -i of
// Q(i)(u) (it fixes Q(u)), P = num*conj(den) / (den*conj(den)) and den*conj(den) is fixed by conj, so it
// lies in Q[u]; num*conj(den) reduced modulo i^2+1 is re + i*im with re, im in Q[u]. Since i is a
// constant, int rest*P*T^(1/q) = int rest*(re/norm)*T^(1/q) + i * int rest*(im/norm)*T^(1/q) (linearity),
// and both integrands are free of i whenever rest is. That matters for speed only: the integrand with
// complex coefficients outside a real radical, (A+B*u)*(u-i)^2/(u+i)^5*sqrt(u^2+1)/(1+u^2), took more than
// a minute, its two real parts a quarter of a second each (RUBI 4.3.3.1 row 812). nil when P is free of i,
// T mentions i, or any step fails.
func tangentChartSplitImaginaryParts(k *kArith, num, den, t *PolyOverField, uVar string) *tangentChartImaginaryParts {
	numMV, okN := num.ToPolyMVOK()
	denMV, okD := den.ToPolyMVOK()
	tMV, okT := t.ToPolyMVOK()
	if !okN || !okD || !okT || polyMVDegreeIn(tMV, "i") != 0 ||
		(polyMVDegreeIn(numMV, "i") == 0 && polyMVDegreeIn(denMV, "i") == 0) {
		return nil
	}
	conjDenPF, err := polyMVToPolyOverFieldByVar(substituteNegVarInPolyMV(denMV, "i"), uVar)
	if err != nil || conjDenPF == nil {
		return nil
	}
	conjDen, err := k.canon(conjDenPF)
	if err != nil {
		return nil
	}
	normPF, err := k.mul(den, conjDen)
	if err != nil {
		return nil
	}
	scaledPF, err := k.mul(num, conjDen)
	if err != nil {
		return nil
	}
	normMV, okNorm := normPF.ToPolyMVOK()
	scaledMV, okScaled := scaledPF.ToPolyMVOK()
	if !okNorm || !okScaled || normMV == nil || normMV.IsZero() || polyMVDegreeIn(normMV, "i") != 0 ||
		polyMVDegreeIn(scaledMV, "i") > 1 {
		return nil
	}
	imMV := partialDerivative(scaledMV, "i")
	reMV := scaledMV.Sub(imMV.Mul(NewPolyVar("i")))
	if reMV == nil || imMV == nil || polyMVDegreeIn(reMV, "i") != 0 || polyMVDegreeIn(imMV, "i") != 0 {
		return nil
	}
	out := &tangentChartImaginaryParts{}
	var okE bool
	if out.norm, okE = trigEulerPolyExpr(normMV); !okE {
		return nil
	}
	if !reMV.IsZero() {
		if out.re, okE = trigEulerPolyExpr(reMV); !okE {
			return nil
		}
	}
	if !imMV.IsZero() {
		if out.im, okE = trigEulerPolyExpr(imMV); !okE {
			return nil
		}
	}
	if out.re == nil && out.im == nil {
		return nil
	}
	return out
}

// parameterImageParts splits a tan-chart image whose coefficients still involve the imaginary unit by
// linearity in its parameters. Inner integration over K = Q(i)(params) spends its time in parametric gcds
// modulo i^2+1: the tan image of tan^(5/2)*(A+B*tan)/(a+i*a*tan)^(5/2), with the parameters A, B, d, ran
// for more than a minute, while its parameter-free pieces took a third of a second (RUBI 4.3.3.1 rows
// 189, 565). Two exact steps, both linearity of the integral over constants:
//   - the slope: image = image(beta = 1) / beta, so 1/beta joins the extra factors (a numeric beta stays);
//   - linear parameters: with S the parameters p for which the image is affine in p and
//     image = sum_{p in S} p * image|_{p = 1, other S-parameters = 0} holds (checked on values), each
//     piece is integrated separately and its antiderivative multiplied by p.
//
// Applied only when some part image mentions i; returns nil when nothing changes or a check fails.
func (b *tangentChartBuilder) parameterImageParts(working, beta, image ast.Expr, extras []ast.Expr, parts []tangentChartImagePart) []tangentChartImagePart {
	base := parts
	if base == nil {
		base = []tangentChartImagePart{{image: image, extra: extras}}
	}
	complexParts := false
	for _, part := range base {
		if astMentionsImaginaryUnit(part.image) {
			complexParts = true
			break
		}
	}
	if !complexParts {
		return nil
	}
	changed := false
	if _, numeric := extractNumericConstant(beta); !numeric && beta != nil {
		one := tcOne()
		image1, ok := b.image(working, one)
		if !ok || !oddParitySameValues(image, tcDiv(image1, cloneExprAST(beta)), b.uVar) {
			return nil
		}
		parts1 := b.imaginaryImageParts(working, one, image1, extras)
		if (parts1 == nil) != (parts == nil) {
			return nil
		}
		if parts1 == nil {
			parts1 = []tangentChartImagePart{{image: image1, extra: extras}}
		}
		inv := tcDiv(tcOne(), cloneExprAST(beta))
		base = make([]tangentChartImagePart, len(parts1))
		for j, part := range parts1 {
			base[j] = tangentChartImagePart{image: part.image, extra: append(append([]ast.Expr(nil), part.extra...), inv)}
		}
		changed = true
	}
	var out []tangentChartImagePart
	for _, part := range base {
		pieces, coeffs, ok := tangentChartLinearParameterSplit(part.image, b.uVar)
		if !ok || !astMentionsImaginaryUnit(part.image) {
			out = append(out, part)
			continue
		}
		changed = true
		for j := range pieces {
			out = append(out, tangentChartImagePart{image: pieces[j], extra: append(append([]ast.Expr(nil), part.extra...), coeffs[j])})
		}
	}
	if !changed {
		return nil
	}
	return out
}

// tangentChartLinearParameterSplit writes img = sum_j coeffs[j] * pieces[j] with coeffs[j] the
// parameters of a set S in which img is jointly linear (img equal to the sum of
// p * img|_{p = 1, other S-parameters = 0}, checked on values) and pieces[j] free of S. S is the largest
// such set among the parameters in which img is affine (each also checked on values): an overall factor
// such as the Mobius constant __Delta in (A + B*f(v))*__Delta is linear by itself but not jointly with A
// and B, and S = {A, B} is kept. Pieces that vanish are dropped. ok = false when no parameter qualifies.
func tangentChartLinearParameterSplit(img ast.Expr, uVar string) (pieces, coeffs []ast.Expr, ok bool) {
	params := collectFreeParams(img, uVar)
	sort.Strings(params)
	at := func(e ast.Expr, name string, v int64) ast.Expr {
		return substituteSymbolAST(cloneExprAST(e), name, ast.NewNumberLiteral(big.NewRat(v, 1)))
	}
	var lin []string
	for _, p := range params {
		i0, i1 := at(img, p, 0), at(img, p, 1)
		affine := ast.NewAdd(i0, tcMul(&ast.Symbol{Name: p}, ast.NewAdd(i1, tcNeg(cloneExprAST(i0)))))
		if oddParitySameValues(img, affine, uVar) {
			lin = append(lin, p)
		}
	}
	if len(lin) == 0 || len(lin) > tangentChartMaxLinearParameters {
		return nil, nil, false
	}
	zero := ast.NewNumberLiteral(new(big.Rat))
	// try reports the split for the subset of lin selected by mask, or ok = false.
	try := func(mask int) ([]ast.Expr, []ast.Expr, bool) {
		var set []string
		for j, p := range lin {
			if mask&(1<<j) != 0 {
				set = append(set, p)
			}
		}
		var ps, cs []ast.Expr
		var sum ast.Expr
		for _, p := range set {
			piece := cloneExprAST(img)
			for _, other := range set {
				v := int64(0)
				if other == p {
					v = 1
				}
				piece = at(piece, other, v)
			}
			if oddParitySameValues(piece, zero, uVar) {
				continue
			}
			term := tcMul(&ast.Symbol{Name: p}, piece)
			if sum == nil {
				sum = term
			} else {
				sum = ast.NewAdd(sum, term)
			}
			ps = append(ps, piece)
			cs = append(cs, &ast.Symbol{Name: p})
		}
		if len(ps) == 0 || !oddParitySameValues(img, sum, uVar) {
			return nil, nil, false
		}
		return ps, cs, true
	}
	// Largest subsets first; among subsets of one size, the first in mask order.
	for size := len(lin); size >= 1; size-- {
		for mask := 1; mask < 1<<len(lin); mask++ {
			if bits.OnesCount(uint(mask)) != size {
				continue
			}
			if ps, cs, found := try(mask); found {
				return ps, cs, true
			}
		}
	}
	return nil, nil, false
}

// tangentChartMaxLinearParameters bounds the subset search of tangentChartLinearParameterSplit (2^n - 1
// candidate sets, each a handful of numeric evaluations).
const tangentChartMaxLinearParameters = 6

// tcExtractConstantRadicals moves the top-level factors of a tan-chart image that are free of u and
// contain a radical (a sqrt or cbrt call, or a power with a non-integer or symbolic exponent) out of the
// image: image = rest * prod consts, the factors of the denominator entering consts as reciprocals. Such
// a factor is a constant, so int image du = (prod consts) * int rest du (linearity); inside the inner
// integrand it would be adjoined as an algebraic constant over Q(params) instead. The content (d^2)^(1/6)
// of (d*sec)^(1/3) = (d^2 (1+u^2))^(1/6) kept in the image of 1/((d*sec(e+f*x))^(1/3)*(a+b*tan(e+f*x)))
// made the inner integration run for more than ten minutes (RUBI 4.3.1.1 row 633). consts is nil (and
// rest the image) when there is no such factor.
func tcExtractConstantRadicals(image ast.Expr, uVar string) (ast.Expr, []ast.Expr) {
	nums, dens, sign := collectMulFactors(cloneExprAST(image))
	constRadical := func(f ast.Expr) bool {
		return !exprMentionsSymbol(f, uVar) && tcMentionsRadical(f)
	}
	var keepNum, keepDen, consts []ast.Expr
	for _, f := range nums {
		if constRadical(f) {
			consts = append(consts, f)
		} else {
			keepNum = append(keepNum, f)
		}
	}
	for _, f := range dens {
		if constRadical(f) {
			consts = append(consts, tcDiv(tcOne(), f))
		} else {
			keepDen = append(keepDen, f)
		}
	}
	if len(consts) == 0 {
		return image, nil
	}
	rest := crsrAssembleQuotient(keepNum, keepDen)
	if sign < 0 {
		rest = tcNeg(rest)
	}
	return rest, consts
}

// tcMentionsRadical reports whether e contains a sqrt or cbrt call or a power whose exponent is not an
// integer literal.
func tcMentionsRadical(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return n != nil && tcMentionsRadical(n.Expr)
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt":
				return true
			}
		}
		for _, a := range n.Args {
			if tcMentionsRadical(a) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow {
			if lit, isLit := extractSimpleRationalLiteral(n.Right); !isLit || lit == nil || !lit.IsInt() {
				return true
			}
		}
		return tcMentionsRadical(n.Left) || tcMentionsRadical(n.Right)
	}
	return false
}

// mergeRealRadicals is the real-coefficient counterpart of mergeImaginaryRadicals for radicals whose chart
// radicands are not rational in u ONE BY ONE but whose product is (RUBI 4.5.0, batch 13):
// (c*sec(theta))^(1/2) / (d*csc(theta))^(1/2) has the radicands c/cos and d/sin, each an odd power of cos
// in the chart ((c, -1) and (d/u, -1): (1+u^2)^(1/2) under a square root), while their quotient
// (c/d)*tan(theta) is the rational function (c/d)*u. With q the common denominator of the exponents and
// e_j = q * (signed exponent of R_j), M = prod B_j^(e_j) is formed in sin/cos and read through the chart as
// a whole (its total power of cos is even), M = c0 * P^q * T (trigEulerPowerSplit over Q(params)), and
// kappa = Rprod / (P * T^(1/q)) satisfies kappa^q = c0: algebraic over the constants, hence a constant
// (Bronstein, Symbolic Integration I, section 3.3, Lemma 3.3.2), locally constant on the domain, and
// int F dx = kappa * int rest * P * T^(1/q) dx. It applies only to an integrand without i, with two or more
// radicals of one common index, at least one of them odd in the chart (otherwise the unmerged image is
// unchanged), and an even total power of cos in M; otherwise nothing changes.
func (b *tangentChartBuilder) mergeRealRadicals(working, theta ast.Expr) []ast.Expr {
	if theta == nil {
		return nil
	}
	var all []trigEulerRadical
	trigEulerCollectRadicals(working, false, b.variable, &all)
	if len(all) < 2 {
		return nil
	}
	q := int64(1)
	anyOdd := false
	for i := range all {
		f, ok := b.form(all[i].base)
		if !ok {
			return nil
		}
		if f.k%2 != 0 {
			anyOdd = true
		}
		den := all[i].eff.Denom()
		if !den.IsInt64() || (i > 0 && den.Int64() != q) {
			return nil
		}
		q = den.Int64()
		if q > trigEulerMergeMaxIndex {
			return nil
		}
	}
	if q < 2 || !anyOdd {
		return nil
	}
	var numF, denF []ast.Expr
	for i := range all {
		ej := new(big.Rat).Mul(all[i].eff, big.NewRat(q, 1))
		if !ej.IsInt() || !ej.Num().IsInt64() {
			return nil
		}
		e := ej.Num().Int64()
		if e == 0 || e > trigEulerMergeMaxExp || e < -trigEulerMergeMaxExp {
			return nil
		}
		if e > 0 {
			numF = append(numF, crsrIntPower(cloneExprAST(all[i].base), e))
		} else {
			denF = append(denF, crsrIntPower(cloneExprAST(all[i].base), -e))
		}
	}
	fm, ok := b.form(crsrAssembleQuotient(numF, denF))
	if !ok {
		return nil
	}
	m, ok := b.final(fm)
	if !ok || !trigEulerIsRationalTree(m) || !exprMentionsSymbol(m, b.uVar) {
		return nil
	}
	pExpr, tExpr, _, _, splitOK := trigEulerPowerSplit(m, int(q), b.uVar)
	if !splitOK {
		pExpr, tExpr = nil, trigEulerCanonicalRational(m, b.uVar)
	}
	var merged ast.Expr = tcOne()
	if pExpr != nil {
		merged = cloneExprAST(pExpr)
	}
	hasRadical := tExpr != nil && exprMentionsSymbol(tExpr, b.uVar)
	if hasRadical {
		merged = tcMul(merged, trigEulerRoot(tExpr, int(q)))
	}
	target := -1
	for i := range all {
		if !all[i].inDen {
			target = i
			break
		}
	}
	targetForm := merged
	if target < 0 {
		target = 0
		targetForm = tcDiv(tcOne(), merged)
	}
	if b.override == nil {
		b.override = map[ast.Expr]tangentChartForm{}
	}
	var kNum, kDen []ast.Expr
	for i := range all {
		if i == target {
			b.override[all[i].leaf] = tangentChartForm{targetForm, 0}
		} else {
			b.override[all[i].leaf] = tangentChartForm{tcOne(), 0}
		}
		if all[i].inDen {
			kDen = append(kDen, cloneExprAST(all[i].leaf))
		} else {
			kNum = append(kNum, cloneExprAST(all[i].leaf))
		}
	}
	kept := b.keptName()
	atTheta := func(e ast.Expr) ast.Expr {
		return substituteSymbolAST(cloneExprAST(e), b.uVar, ast.NewCall(kept, cloneExprAST(theta)))
	}
	if pExpr != nil {
		kDen = append(kDen, atTheta(pExpr))
	}
	if hasRadical {
		kDen = append(kDen, atTheta(trigEulerRoot(tExpr, int(q))))
	}
	return []ast.Expr{crsrAssembleQuotient(kNum, kDen)}
}
