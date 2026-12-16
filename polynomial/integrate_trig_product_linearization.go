package polynomial

// Trig-product linearization (Ferratica-3pgle, RUBI batch 14: 4.7.1, 4.7.3, 4.7.7).
//
// Integrands R(x) * Prod_j T_j(theta_j)^(n_j), with T_j in {sin, cos, tan, cot, sec, csc}, every
// theta_j is rational in x and has a finite value at zero (symbolic parameters allowed),
// n_j integers and R(x) free of trig functions of x, such as
//
//	sin(a+b*x)*sin(c+d*x)^3,   cos(a+b*x)*sin(a+b*x)^2/(c+d*x)^3,   csc(x)*sin(3*x)/(c+d*x),
//
// were declined: the exact core builds one hypertangent per argument and stops, and the Si/Ci and
// Fresnel route (integrate_trig_special_sici_fresnel.go) reads a single trig power only. This route
// writes the trig product as a finite sum of sin/cos of integer combinations of the arguments and
// integrates the terms one by one through the full pipeline.
//
// THEOREM (linearization). Group the arguments into classes of COMMENSURATE ones: theta_j = m_j*phi
// with m_j an integer and phi = theta_r/D for a representative theta_r (theta_j/theta_r = q_j rational
// as functions of x, i.e. beta_j = q_j beta_r and alpha_j = q_j alpha_r; D the lcm of the
// denominators of the q_j). With w_c = exp(i*phi_c) for each class c, Euler's formula (NIST Handbook
// 4.14.1-4.14.2) gives sin(m phi) = (w^m - w^-m)/(2i), cos(m phi) = (w^m + w^-m)/2, so the trig
// product is a Laurent polynomial in the w_c with Gaussian-rational coefficients when every n_j >= 0.
// Negative powers (tan, cot, sec, csc, or a denominator) make it a quotient N/E; when all arguments
// lie in ONE class and E divides N exactly in Q(i)[w, 1/w], the quotient is again a Laurent
// polynomial (csc(x)*sin(3x) = w^2 + 1 + w^-2 = 1 + 2 cos(2x)); otherwise the route declines. The
// product is real for real x, so the coefficients satisfy c_{-k} = conj(c_k), and
//
//	c_k w^k + c_{-k} w^{-k} = 2 Re(c_k) cos(k.phi) - 2 Im(c_k) sin(k.phi),     k.phi = Sum_c k_c phi_c,
//
// the product-to-sum identities of NIST Handbook 4.21.15-4.21.17 applied all at once. A combination
// whose derivative Sum_c k_c beta_c vanishes identically is a CONSTANT and multiplies R(x) alone.
// The integral is the sum of the terms' integrals (linearity), each computed by the full pipeline
// (integrateInnerOutcome), and the assembled answer is certified against the ORIGINAL integrand: by
// branch-aware complex AD when it calls a special function (Si, Ci, FresnelC, ...), by the both-sign
// complex numeric check otherwise. Anything outside the shape is "not handled", never a verdict.
//
// It is a POST-FAILURE fallback (integrateExprPipeline): it runs only when the pipeline produced no
// formula, so no answer that ships today changes route.

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// trigLinMaxPower bounds |n_j| per factor and trigLinMaxTerms the expanded Laurent polynomial.
	trigLinMaxPower = 12
	trigLinMaxTerms = 400
	// trigLinMaxProductTerms bounds the distribution of trig sums over a product.
	trigLinMaxProductTerms = 32
)

// tlGauss is re + i*im with rational parts.
type tlGauss struct{ re, im *big.Rat }

func tlGaussOf(re, im *big.Rat) tlGauss {
	return tlGauss{re: new(big.Rat).Set(re), im: new(big.Rat).Set(im)}
}
func (g tlGauss) isZero() bool { return g.re.Sign() == 0 && g.im.Sign() == 0 }
func (g tlGauss) add(h tlGauss) tlGauss {
	return tlGauss{re: new(big.Rat).Add(g.re, h.re), im: new(big.Rat).Add(g.im, h.im)}
}
func (g tlGauss) sub(h tlGauss) tlGauss {
	return tlGauss{re: new(big.Rat).Sub(g.re, h.re), im: new(big.Rat).Sub(g.im, h.im)}
}
func (g tlGauss) mul(h tlGauss) tlGauss {
	re := new(big.Rat).Sub(new(big.Rat).Mul(g.re, h.re), new(big.Rat).Mul(g.im, h.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(g.re, h.im), new(big.Rat).Mul(g.im, h.re))
	return tlGauss{re: re, im: im}
}
func (g tlGauss) quo(h tlGauss) tlGauss {
	n := new(big.Rat).Add(new(big.Rat).Mul(h.re, h.re), new(big.Rat).Mul(h.im, h.im))
	conj := tlGauss{re: new(big.Rat).Quo(h.re, n), im: new(big.Rat).Neg(new(big.Rat).Quo(h.im, n))}
	return g.mul(conj)
}
func (g tlGauss) conj() tlGauss {
	return tlGauss{re: new(big.Rat).Set(g.re), im: new(big.Rat).Neg(g.im)}
}
func (g tlGauss) equal(h tlGauss) bool { return g.re.Cmp(h.re) == 0 && g.im.Cmp(h.im) == 0 }

// trigLaurent is a Laurent polynomial in the class variables w_1..w_r: exponent vector -> coefficient.
type trigLaurent struct {
	r     int
	terms map[string]tlGauss
	exps  map[string][]int
}

func newTrigLaurent(r int) *trigLaurent {
	return &trigLaurent{r: r, terms: map[string]tlGauss{}, exps: map[string][]int{}}
}

func trigLaurentKey(k []int) string {
	parts := make([]string, len(k))
	for i, v := range k {
		parts[i] = strconv.Itoa(v)
	}
	return strings.Join(parts, ",")
}

func (p *trigLaurent) addTerm(k []int, c tlGauss) {
	if c.isZero() {
		return
	}
	key := trigLaurentKey(k)
	if old, ok := p.terms[key]; ok {
		s := old.add(c)
		if s.isZero() {
			delete(p.terms, key)
			delete(p.exps, key)
			return
		}
		p.terms[key] = s
		return
	}
	p.terms[key] = c
	p.exps[key] = append([]int(nil), k...)
}

func trigLaurentConst(r int, c tlGauss) *trigLaurent {
	p := newTrigLaurent(r)
	p.addTerm(make([]int, r), c)
	return p
}

func (p *trigLaurent) mul(q *trigLaurent) (*trigLaurent, bool) {
	out := newTrigLaurent(p.r)
	for ka, ca := range p.terms {
		ea := p.exps[ka]
		for kb, cb := range q.terms {
			eb := q.exps[kb]
			k := make([]int, p.r)
			for i := range k {
				k[i] = ea[i] + eb[i]
			}
			out.addTerm(k, ca.mul(cb))
		}
	}
	if len(out.terms) > trigLinMaxTerms {
		return nil, false
	}
	return out, true
}

// trigLaurentOf returns the Laurent polynomial of sin(m*phi_c) or cos(m*phi_c).
func trigLaurentOf(r, class, m int, sine bool) *trigLaurent {
	p := newTrigLaurent(r)
	kp := make([]int, r)
	km := make([]int, r)
	kp[class], km[class] = m, -m
	half := big.NewRat(1, 2)
	zero := new(big.Rat)
	if sine {
		// (w^m - w^-m)/(2i) = -(i/2) w^m + (i/2) w^-m
		p.addTerm(kp, tlGaussOf(zero, new(big.Rat).Neg(half)))
		p.addTerm(km, tlGaussOf(zero, half))
	} else {
		p.addTerm(kp, tlGaussOf(half, zero))
		p.addTerm(km, tlGaussOf(half, zero))
	}
	return p
}

// trigLinFactor is one trig factor T(theta)^n of the integrand.
type trigLinFactor struct {
	name string
	arg  ast.Expr
	n    int
}

// trigLinClass is a class of commensurate arguments: phi = rep/den, with
// alpha=phi(0) and beta=D(phi). beta may be rational in x (quadratic phases,
// for example); only the ratios between derivatives must be rational constants.
type trigLinClass struct {
	rep      ast.Expr
	den      int64
	beta     *RationalFunc
	alphaAST ast.Expr
}

// trigLinTerm is one linearized term coef * T(phi), T = cos or sin; constant=true when the
// combination is free of x (phi is then the x-free combination of the alphas, nil for the k = 0 term).
type trigLinTerm struct {
	coef     *big.Rat
	sine     bool
	phi      ast.Expr
	constant bool
}

// trigLinPlan is the integrand coef * cofactor * (sum of terms).
type trigLinPlan struct {
	coef     *big.Rat
	cofactor []ast.Expr
	terms    []trigLinTerm
}

var errTrigLinDecline = errors.New("trig linearization: not handled")

// trigLinearizationPlan recognizes the integrand and linearizes its trig part. ok=false is "not
// handled".
// trigLinRationalPhase checks the expression before field normalization, so
// transcendental branch identities such as log(exp(x)) cannot erase a cut.
func trigLinRationalPhase(expr ast.Expr, variable string) bool {
	if !containsVariable(expr, variable) {
		return true
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return trigLinRationalPhase(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return trigLinRationalPhase(n.Left, variable) && trigLinRationalPhase(n.Right, variable)
		case ast.BinaryPow:
			exponent, ok := evalNumericRationalConstant(n.Right)
			return ok && exponent.IsInt() && trigLinRationalPhase(n.Left, variable)
		}
	}
	return false
}

func trigLinearizationPlan(expr ast.Expr, variable string, params []string) (*trigLinPlan, bool) {
	if expr == nil || variable == "" || !containsTrigCall(expr) {
		return nil, false
	}
	plan := &trigLinPlan{coef: big.NewRat(1, 1)}
	var trig []trigLinFactor
	if !trigLinCollect(expr, 1, variable, plan, &trig) || len(trig) == 0 {
		return nil, false
	}
	for _, c := range plan.cofactor {
		if trigLinHasTrigOfVariable(c, variable) {
			return nil, false
		}
	}
	// Nothing to linearize: a single first power of sin or cos.
	if len(trig) == 1 && trig[0].n == 1 && (trig[0].name == "sin" || trig[0].name == "cos") {
		return nil, false
	}
	xFree := func(e ast.Expr) (*RationalFunc, bool) {
		if e == nil || containsVariable(e, variable) {
			return nil, false
		}
		b := NewFieldBuilderWithParams(variable, params)
		rf, err := b.BuildNormalized(cloneExprAST(e))
		if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
			return nil, false
		}
		return rf.Simplify(), true
	}
	// alpha_j=theta_j(0), beta_j=D(theta_j). Euler's product identities
	// apply to nonlinear phases too. Equality of rational derivative ratios and
	// the values at zero proves theta_j=q*theta_rep on the common domain.
	type argInfo struct {
		alpha, beta *RationalFunc
		alphaAST    ast.Expr
	}
	infos := make([]argInfo, len(trig))
	for i, f := range trig {
		// Rational phases are single-valued, so a zero derivative and the
		// value at zero determine their difference globally. This implication
		// is invalid for principal logs: log((1+x)^2)/2 and log(1+x) have the
		// same derivative but differ on some components of their cut domains.
		if !trigLinRationalPhase(f.arg, variable) {
			return nil, false
		}
		builder := NewFieldBuilderWithParams(variable, params)
		phase, err := builder.BuildNormalized(f.arg)
		if err != nil || phase == nil || len(builder.Field.Extensions) != 0 {
			return nil, false
		}
		dText, err := DifferentiateString(strings.TrimSpace(formatExpr(f.arg)), variable)
		if err != nil {
			return nil, false
		}
		betaAST, err := parseStandaloneExpr(dText)
		if err != nil || betaAST == nil {
			return nil, false
		}
		beta, err := builder.BuildNormalized(betaAST)
		if err != nil || beta == nil || len(builder.Field.Extensions) != 0 || beta.IsZero() {
			return nil, false
		}
		alphaAST := substituteSymbolAST(cloneExprAST(f.arg), variable, ast.NewNumberLiteral(new(big.Rat)))
		alpha, ok := xFree(alphaAST)
		if !ok {
			return nil, false
		}
		infos[i] = argInfo{alpha: alpha, beta: beta, alphaAST: alphaAST}
	}
	// Classes: theta_j = q_j * theta_rep with q_j rational.
	type member struct {
		class int
		q     *big.Rat
	}
	members := make([]member, len(trig))
	var reps []int
	for i := range trig {
		found := false
		for ci, ri := range reps {
			q, ok := trigLinRationalConstant(infos[i].beta.Div(infos[ri].beta).Simplify())
			if !ok {
				continue
			}
			scaled := infos[ri].alpha.Mul(NewRationalFunc(NewPolyConst(q), polyOne))
			if !infos[i].alpha.Sub(scaled).Simplify().IsZero() {
				continue
			}
			members[i] = member{class: ci, q: q}
			found = true
			break
		}
		if !found {
			members[i] = member{class: len(reps), q: big.NewRat(1, 1)}
			reps = append(reps, i)
		}
	}
	r := len(reps)
	classes := make([]trigLinClass, r)
	for ci, ri := range reps {
		den := big.NewInt(1)
		for i := range trig {
			if members[i].class == ci {
				d := members[i].q.Denom()
				g := new(big.Int).GCD(nil, nil, den, d)
				den = new(big.Int).Div(new(big.Int).Mul(den, d), g)
			}
		}
		if !den.IsInt64() || den.Int64() > 64 {
			return nil, false
		}
		inv := new(big.Rat).SetFrac(big.NewInt(1), den)
		classes[ci] = trigLinClass{
			rep:      trig[ri].arg,
			den:      den.Int64(),
			beta:     infos[ri].beta.Mul(NewRationalFunc(NewPolyConst(inv), polyOne)).Simplify(),
			alphaAST: trigLinScale(infos[ri].alphaAST, inv),
		}
	}
	// Numerator and denominator Laurent polynomials.
	one := tlGaussOf(big.NewRat(1, 1), new(big.Rat))
	num := trigLaurentConst(r, one)
	den := trigLaurentConst(r, one)
	hasDen := false
	for i, f := range trig {
		cl := members[i].class
		mRat := new(big.Rat).Mul(members[i].q, big.NewRat(classes[cl].den, 1))
		if !mRat.IsInt() || !mRat.Num().IsInt64() {
			return nil, false
		}
		m := int(mRat.Num().Int64())
		sinP := trigLaurentOf(r, cl, m, true)
		cosP := trigLaurentOf(r, cl, m, false)
		var top, bottom *trigLaurent
		switch f.name {
		case "sin":
			top = sinP
		case "cos":
			top = cosP
		case "tan":
			top, bottom = sinP, cosP
		case "cot":
			top, bottom = cosP, sinP
		case "sec":
			bottom = cosP
		case "csc":
			bottom = sinP
		default:
			return nil, false
		}
		n := f.n
		if n < 0 {
			top, bottom = bottom, top
			n = -n
		}
		for k := 0; k < n; k++ {
			var ok bool
			if top != nil {
				if num, ok = num.mul(top); !ok {
					return nil, false
				}
			}
			if bottom != nil {
				hasDen = true
				if den, ok = den.mul(bottom); !ok {
					return nil, false
				}
			}
		}
	}
	if hasDen {
		if r != 1 {
			return nil, false
		}
		q, ok := trigLaurentDivide1(num, den)
		if !ok {
			return nil, false
		}
		num = q
	}
	// Real recombination and the x-coefficient test of every combination.
	keys := make([]string, 0, len(num.terms))
	for k := range num.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	constant := new(big.Rat)
	for _, key := range keys {
		k := num.exps[key]
		c := num.terms[key]
		neg := make([]int, len(k))
		for i := range k {
			neg[i] = -k[i]
		}
		sign := trigLinFirstNonzeroSign(k)
		if sign == 0 {
			if c.im.Sign() != 0 {
				return nil, false
			}
			constant.Add(constant, c.re)
			continue
		}
		mate, ok := num.terms[trigLaurentKey(neg)]
		if !ok || !mate.equal(c.conj()) {
			return nil, false // not real: cannot happen for real trig factors
		}
		if sign < 0 {
			continue // handled with its positive mate
		}
		slope := NewRationalFunc(polyZero, polyOne)
		for ci, kc := range k {
			if kc != 0 {
				slope = slope.Add(classes[ci].beta.Mul(NewRationalFunc(NewPolyConst(big.NewRat(int64(kc), 1)), polyOne)))
			}
		}
		isConst := slope.Simplify().IsZero()
		var phi ast.Expr
		for ci, kc := range k {
			if kc == 0 {
				continue
			}
			base := trigLinPhiAST(classes[ci])
			if isConst {
				base = cloneExprAST(classes[ci].alphaAST)
			}
			part := trigLinScale(base, big.NewRat(int64(kc), 1))
			if phi == nil {
				phi = part
			} else {
				phi = ast.NewAdd(phi, part)
			}
		}
		two := big.NewRat(2, 1)
		if c.re.Sign() != 0 {
			plan.terms = append(plan.terms, trigLinTerm{coef: new(big.Rat).Mul(two, c.re), phi: phi, constant: isConst})
		}
		if c.im.Sign() != 0 {
			plan.terms = append(plan.terms, trigLinTerm{coef: new(big.Rat).Neg(new(big.Rat).Mul(two, c.im)), sine: true, phi: cloneExprAST(phi), constant: isConst})
		}
	}
	if constant.Sign() != 0 {
		plan.terms = append(plan.terms, trigLinTerm{coef: constant, constant: true})
	}
	if len(plan.terms) == 0 {
		return nil, false
	}
	return plan, true
}

// trigLinPhiAST is the class variable phi = rep/den as an AST.
func trigLinPhiAST(c trigLinClass) ast.Expr {
	if c.den == 1 {
		return cloneExprAST(c.rep)
	}
	return ast.NewDiv(cloneExprAST(c.rep), ast.NewNumberLiteral(big.NewRat(c.den, 1)))
}

// trigLinScale multiplies an AST by a rational, dropping a factor 1.
func trigLinScale(e ast.Expr, q *big.Rat) ast.Expr {
	if q.Cmp(big.NewRat(1, 1)) == 0 {
		return cloneExprAST(e)
	}
	return ast.NewMul(ast.NewNumberLiteral(new(big.Rat).Set(q)), cloneExprAST(e))
}

func trigLinFirstNonzeroSign(k []int) int {
	for _, v := range k {
		if v > 0 {
			return 1
		}
		if v < 0 {
			return -1
		}
	}
	return 0
}

// trigLinRationalConstant reads a RationalFunc that is a nonzero rational constant.
func trigLinRationalConstant(rf *RationalFunc) (*big.Rat, bool) {
	if rf == nil || rf.Num == nil || rf.Den == nil || !rf.Num.IsConstant() || !rf.Den.IsConstant() {
		return nil, false
	}
	n := brownPolyMVConstValue(rf.Num)
	d := brownPolyMVConstValue(rf.Den)
	if n == nil || d == nil || d.Sign() == 0 || n.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(n, d), true
}

// trigLaurentDivide1 divides two Laurent polynomials in ONE class variable exactly (ok=false when the
// division leaves a remainder): both are shifted to polynomials in w and divided by long division
// over Q(i).
func trigLaurentDivide1(num, den *trigLaurent) (*trigLaurent, bool) {
	toPoly := func(p *trigLaurent) (map[int]tlGauss, int, int) {
		out := map[int]tlGauss{}
		lo, hi := 0, 0
		first := true
		for key, c := range p.terms {
			e := p.exps[key][0]
			out[e] = c
			if first || e < lo {
				lo = e
			}
			if first || e > hi {
				hi = e
			}
			first = false
		}
		return out, lo, hi
	}
	n, nlo, nhi := toPoly(num)
	d, dlo, dhi := toPoly(den)
	if len(d) == 0 || len(n) == 0 {
		return nil, false
	}
	rem := map[int]tlGauss{}
	for e, c := range n {
		rem[e-nlo] = c
	}
	dd := map[int]tlGauss{}
	for e, c := range d {
		dd[e-dlo] = c
	}
	degD := dhi - dlo
	lead := dd[degD]
	quot := map[int]tlGauss{}
	for deg := nhi - nlo; deg >= degD; deg-- {
		c, ok := rem[deg]
		if !ok || c.isZero() {
			continue
		}
		f := c.quo(lead)
		quot[deg-degD] = f
		for e, dc := range dd {
			idx := deg - degD + e
			v, ok := rem[idx]
			if !ok {
				v = tlGaussOf(new(big.Rat), new(big.Rat))
			}
			v = v.sub(f.mul(dc))
			if v.isZero() {
				delete(rem, idx)
			} else {
				rem[idx] = v
			}
		}
	}
	if len(rem) > 0 {
		return nil, false
	}
	out := newTrigLaurent(1)
	for e, c := range quot {
		out.addTerm([]int{e + nlo - dlo}, c)
	}
	return out, true
}

// trigLinCollect splits a product into its rational coefficient, cofactor factors and trig factors
// with integer exponents. sign is +1 for a numerator factor and -1 for a denominator factor.
func trigLinCollect(e ast.Expr, sign int, variable string, plan *trigLinPlan, trig *[]trigLinFactor) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return trigLinCollect(n.Left, sign, variable, plan, trig) && trigLinCollect(n.Right, sign, variable, plan, trig)
		case ast.BinaryDiv:
			return trigLinCollect(n.Left, sign, variable, plan, trig) && trigLinCollect(n.Right, -sign, variable, plan, trig)
		case ast.BinaryPow:
			if call, ok := n.Left.(*ast.CallExpr); ok && trigLinIsTrigCall(call, variable) {
				lit, isLit := extractSimpleRationalLiteral(n.Right)
				if !isLit || lit == nil || !lit.IsInt() || !lit.Num().IsInt64() {
					return false
				}
				p := lit.Num().Int64()
				if p == 0 {
					return true
				}
				if p > trigLinMaxPower || p < -trigLinMaxPower {
					return false
				}
				*trig = append(*trig, trigLinFactor{name: strings.ToLower(call.Callee.Name), arg: call.Args[0], n: sign * int(p)})
				return true
			}
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			plan.coef.Neg(plan.coef)
			return trigLinCollect(n.Expr, sign, variable, plan, trig)
		}
	case *ast.CallExpr:
		if trigLinIsTrigCall(n, variable) {
			*trig = append(*trig, trigLinFactor{name: strings.ToLower(n.Callee.Name), arg: n.Args[0], n: sign})
			return true
		}
	}
	if c, ok := extractNumericConstant(e); ok {
		if c.Sign() == 0 {
			return false
		}
		if sign > 0 {
			plan.coef.Mul(plan.coef, c)
		} else {
			plan.coef.Quo(plan.coef, c)
		}
		return true
	}
	if sign > 0 {
		plan.cofactor = append(plan.cofactor, cloneExprAST(e))
	} else {
		plan.cofactor = append(plan.cofactor, ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), cloneExprAST(e)))
	}
	return true
}

// trigLinIsTrigCall reports a call of a circular trig function whose argument depends on x.
func trigLinIsTrigCall(call *ast.CallExpr, variable string) bool {
	return call != nil && call.Callee != nil && len(call.Args) == 1 &&
		isCircularTrigName(strings.ToLower(call.Callee.Name)) && containsVariable(call.Args[0], variable)
}

// trigLinHasTrigOfVariable reports a trig call whose argument depends on x anywhere inside e.
func trigLinHasTrigOfVariable(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(x ast.Expr) {
		if found || x == nil {
			return
		}
		switch n := x.(type) {
		case *ast.CallExpr:
			if trigLinIsTrigCall(n, variable) {
				found = true
				return
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return found
}

// trigLinCofactorAST is the product of the cofactor factors (nil when there is none).
func trigLinCofactorAST(plan *trigLinPlan) ast.Expr {
	var out ast.Expr
	for _, c := range plan.cofactor {
		if out == nil {
			out = cloneExprAST(c)
		} else {
			out = ast.NewMul(out, cloneExprAST(c))
		}
	}
	return out
}

// trigLinInner integrates one term with the full pipeline and returns its parsed-checked answer text.
func trigLinInner(e ast.Expr, variable string, params []string) (string, error) {
	// A symbolic power of an affine function times one sinusoid is a pair of incomplete gamma functions
	// (integrate_symbolic_power_sinusoid.go); no other route reads it.
	if answer, ok := symbolicPowerSinusoidAnswer(e, variable); ok {
		return answer, nil
	}
	text := strings.TrimSpace(formatExpr(e))
	outcome, err := integrateInnerOutcome(text, variable, params)
	if err != nil || outcome == nil {
		return "", errTrigLinDecline
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) ||
		strings.Contains(strings.ToLower(formatted), "non-elementary") {
		return "", errTrigLinDecline
	}
	// A root sum (not parser syntax) in the same variable is carried as text and checked per root below.
	if parsed, perrs := parser.Parse(formatted); (len(perrs) > 0 || parsed == nil) && !strings.Contains(formatted, "Σ") {
		return "", errTrigLinDecline
	}
	return formatted, nil
}

// trigLinExpandProduct writes a product whose factors may be sums (or nonnegative integer powers of
// sums) containing trig calls of the variable as a list of product terms, distributing exactly; at
// most trigLinMaxProductTerms terms. A product without such a sum is returned as itself.
func trigLinExpandProduct(e ast.Expr, variable string) ([]ast.Expr, bool) {
	return expandProductOverSums(e, func(x ast.Expr) bool { return trigLinHasTrigOfVariable(x, variable) })
}

// expandProductOverSums distributes a product over its factors that are sums (or nonnegative integer
// powers of sums) for which carries holds; at most trigLinMaxProductTerms terms.
func expandProductOverSums(e ast.Expr, carries func(ast.Expr) bool) ([]ast.Expr, bool) {
	isTrigSum := func(x ast.Expr) bool {
		b, ok := x.(*ast.BinaryExpr)
		return ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) && carries(x)
	}
	var expand func(x ast.Expr) ([]ast.Expr, bool)
	expand = func(x ast.Expr) ([]ast.Expr, bool) {
		switch n := x.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				l, ok1 := expand(n.Left)
				r, ok2 := expand(n.Right)
				if !ok1 || !ok2 || len(l)*len(r) > trigLinMaxProductTerms {
					return nil, false
				}
				var out []ast.Expr
				for _, a := range l {
					for _, b := range r {
						out = append(out, ast.NewMul(cloneExprAST(a), cloneExprAST(b)))
					}
				}
				return out, true
			case ast.BinaryDiv:
				l, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				var out []ast.Expr
				for _, a := range l {
					out = append(out, ast.NewDiv(a, cloneExprAST(n.Right)))
				}
				return out, true
			case ast.BinaryAdd, ast.BinarySub:
				if !isTrigSum(x) {
					return []ast.Expr{cloneExprAST(x)}, true
				}
				l, ok1 := expand(n.Left)
				r, ok2 := expand(n.Right)
				if !ok1 || !ok2 || len(l)+len(r) > trigLinMaxProductTerms {
					return nil, false
				}
				out := append([]ast.Expr(nil), l...)
				for _, b := range r {
					if n.Op == ast.BinarySub {
						b = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: b}
					}
					out = append(out, b)
				}
				return out, true
			case ast.BinaryPow:
				if !isTrigSum(n.Left) {
					return []ast.Expr{cloneExprAST(x)}, true
				}
				lit, ok := extractSimpleRationalLiteral(n.Right)
				if !ok || lit == nil || !lit.IsInt() || lit.Sign() < 0 || !lit.Num().IsInt64() || lit.Num().Int64() > 6 {
					return []ast.Expr{cloneExprAST(x)}, true
				}
				out := []ast.Expr{ast.NewNumberLiteral(big.NewRat(1, 1))}
				base, ok := expand(n.Left)
				if !ok {
					return nil, false
				}
				for k := int64(0); k < lit.Num().Int64(); k++ {
					var next []ast.Expr
					for _, a := range out {
						for _, b := range base {
							next = append(next, ast.NewMul(cloneExprAST(a), cloneExprAST(b)))
						}
					}
					if len(next) > trigLinMaxProductTerms {
						return nil, false
					}
					out = next
				}
				return out, true
			}
		case *ast.UnaryExpr:
			if n.Op == ast.UnaryMinus {
				in, ok := expand(n.Expr)
				if !ok {
					return nil, false
				}
				out := make([]ast.Expr, len(in))
				for i, a := range in {
					out[i] = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}
				}
				return out, true
			}
		}
		return []ast.Expr{cloneExprAST(x)}, true
	}
	return expand(e)
}

// integrateTrigProductLinearization integrates every term of the plan with the full pipeline and
// returns the summed answer.
func integrateTrigProductLinearization(plan *trigLinPlan, variable string, params []string) (string, error) {
	cof := trigLinCofactorAST(plan)
	// Constant terms share the cofactor: (c0 + Sum c_k T(phi_k const)) * R(x).
	var constSum ast.Expr
	var answers []string
	for _, t := range plan.terms {
		coef := new(big.Rat).Mul(plan.coef, t.coef)
		var trigPart ast.Expr
		if t.phi != nil {
			name := "cos"
			if t.sine {
				name = "sin"
			}
			trigPart = ast.NewCall(name, cloneExprAST(t.phi))
		}
		if t.constant {
			v := ast.Expr(ast.NewNumberLiteral(coef))
			if trigPart != nil {
				v = ast.NewMul(v, trigPart)
			}
			if constSum == nil {
				constSum = v
			} else {
				constSum = ast.NewAdd(constSum, v)
			}
			continue
		}
		piece := ast.Expr(ast.NewMul(ast.NewNumberLiteral(coef), trigPart))
		if cof != nil {
			piece = ast.NewMul(piece, cloneExprAST(cof))
		}
		ans, err := trigLinInner(piece, variable, params)
		if err != nil {
			return "", err
		}
		answers = append(answers, "("+ans+")")
	}
	if constSum != nil {
		constText := strings.TrimSpace(formatExpr(constSum))
		if cof == nil {
			answers = append(answers, "("+constText+")*"+variable)
		} else {
			ans, err := trigLinInner(cof, variable, params)
			if err != nil {
				return "", err
			}
			answers = append(answers, "("+constText+")*("+ans+")")
		}
	}
	if len(answers) == 0 {
		return "", errTrigLinDecline
	}
	return strings.Join(answers, " + "), nil
}

// trigProductLinearizationFallbackOutcome is the post-failure route of integrateExprPipeline.
func trigProductLinearizationFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	// A product with trig sums ((1+sin(t))*cos(t)/x^2) is distributed into product terms first; each
	// term is linearized, or integrated as it stands when it has nothing to linearize.
	products, ok := trigLinExpandProduct(parsed, variable)
	if !ok || len(products) == 0 {
		return nil, false
	}
	// At least one product term must linearize; otherwise this is not the route's (a plain term-wise
	// split is the pipeline's own business, and each extra inner integration costs time on failures).
	anyPlan := false
	for _, prod := range products {
		if _, planOK := trigLinearizationPlan(prod, variable, params); planOK {
			anyPlan = true
			break
		}
	}
	if !anyPlan {
		return nil, false
	}
	var answers []string
	linearized, totalTerms := false, 0
	for _, prod := range products {
		plan, planOK := trigLinearizationPlan(prod, variable, params)
		if planOK {
			ans, err := integrateTrigProductLinearization(plan, variable, params)
			if err != nil || strings.TrimSpace(ans) == "" {
				return nil, false
			}
			answers = append(answers, "("+ans+")")
			linearized = true
			totalTerms += len(plan.terms)
			continue
		}
		if len(products) == 1 {
			return nil, false
		}
		ans, err := trigLinInner(prod, variable, params)
		if err != nil {
			return nil, false
		}
		answers = append(answers, "("+ans+")")
		totalTerms++
	}
	if !linearized {
		return nil, false
	}
	answer := strings.Join(answers, " + ")
	plan := &trigLinPlan{terms: make([]trigLinTerm, totalTerms)}
	var ver *VerificationResult
	if containsNamedSpecialFunction(answer) {
		ver = verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			return nil, false
		}
	} else if verifyRenderedAnswerNumeric(expr, answer, variable) != renderedMatch {
		return nil, false
	}
	reason := fmt.Sprintf("Trig-product linearization: the trig factors were written exactly as "+
		"%d sin/cos terms of integer combinations of the arguments (Euler's formula, NIST Handbook 4.14.1-4.14.2; "+
		"product-to-sum 4.21.15-4.21.17), each term was integrated by the full pipeline, and the sum was checked "+
		"against the original integrand.", len(plan.terms))
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	var structured *StructuredTracer
	if opts != nil && opts.CollectTrace {
		structured = NewStructuredTracer(variable)
	}
	tracePushBoth(structured, user, "Post-Failure Trig-Product Linearization")
	traceAddStepBoth(structured, user, "Method", "Linearized the trig product and integrated the terms.", "")
	traceAddStepBoth(structured, user, "Candidate", "Checked against the original integrand.", answer)
	if ver != nil {
		appendServiceVerificationTrace(structured, ver)
		if user != nil {
			appendServiceVerificationTrace(user, ver)
		}
	}
	tracePopBoth(structured, user)
	if ver == nil || !ver.Certifies() {
		// Reached only after a certificate or a both-sign complex Match against the original integrand.
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	outcome := &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Status:         IntegrationStatusSuccess,
		Formatted:      answer,
		UsedHeuristics: true,
		Certificate: &IntegrationCertificate{
			Engine:       "service-postcore-linearization",
			Method:       "trig-product-linearization",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Trace: structuredTraceEntries(structured),
	}
	outcome.Semantics = classifyIntegrationOutcomeSemantics(outcome)
	outcome.Certificate.TraceEntries = len(outcome.Trace)
	return outcome, true
}
