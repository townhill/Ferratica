package polynomial

// Rational functions times a half-integer power of ONE quadratic, with a pole at x = 0 and/or one quadratic
// pole P of any order (RUBI 1.2.1.5 rows 102-112, 1.2.1.6 rows 34, 87-124; Ferratica-pmphr).
// Post-failure route, outermost request only.
//
// CLASS. f = R(x) * Q^(h/2), h odd, Q = a + b*x + c*x^2 over K = Q(parameters), R in K(x) whose poles are
// at x = 0 and at the roots of one quadratic P. With y = sqrt(Q) and q = (h+1)/2,
//
//	f = S(x)/y,   S = R * Q^q in K(x),
//
// exactly (Q^(h/2) = Q^q * Q^(-1/2): one logarithm, no unwinding unit).
//
// MATHEMATICS. DERIVED HERE, not transcribed from a source page: it is the classical Hermite reduction
// for y^2 = Q (the topic of Trager, Integration of Algebraic Functions, Ch.4, and of Schultz, Trager's
// Algorithm Revisited, section 4; neither was consulted for the statement below, so those pages are
// pointers, not authorities for it). The reduction is written as a linear system, and nothing is
// accepted on the strength of the derivation: the assembled answer must pass the certificate.
// Let k, n, j be the orders of the poles of S at x = 0, at P and at Q, and V = x^(k-1) * P^(n-1) * Q^j
// (factors with exponent <= 0 omitted). Then there are U in K[x], deg U <= deg V + max(0, deg S - 1), and
// constants c0, c1, c2, c3 in K with
//
//	S/y = d/dx[(U/V)*y] + c3/y + c0/(x*y) + (c1 + c2*x)/(P*y).
//
// Why this shape: d/dx[y/Q^j] = (1/2 - j)*Q'/(Q^j*y), so y/Q^j lowers a pole of order j along Q all the
// way (in the local parameter t, x - r = t^2, dx/(Q^j*y) has no t^(-1) term, hence no residue), which is
// why V carries Q^j and not Q^(j-1); at x = 0 and at the roots of P one order is left, the simple poles
// c0/(x*y) and (c1+c2*x)/(P*y); c3/y is the simple pole at infinity. The degree bound on U compares the
// orders at infinity: (U/V)*y has order deg U - deg V + 1 and S/y has order deg S - 1. If the shape were
// wrong for some input the linear system would be inconsistent, which is a decline.
// Since d/dx[(x^i/V)*y] = [(x^i/V)'*Q + (x^i/V)*Q'/2]/y, the identity is LINEAR in the coefficients of U
// and the c's; multiplied by x^k*P^n*Q^j it is an identity of polynomials in x, solved exactly over K. An
// inconsistent system is a decline.
//
// The four remaining integrals, of 1/y, 1/(x*y), 1/(P*y) and x/(P*y), each have ONE simple pole class and
// are integrated by the pipeline as nested requests (the root presentation of a parametric quadratic
// pole, integrate_parametric_quadratic_pole_split.go, and the affine descents answer them); only those
// with a nonzero coefficient are requested. A decline of any of them is a decline here.
//
// ACCEPTANCE. Only the branch-aware complex-AD certificate of the assembled answer against the ORIGINAL
// integrand decides. A decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxSqrtQuadraticHermiteUnknowns bounds the size of the linear system (a cost guard, CLAUDE.md §7: the
// reduction is exact for every size; above the bound the route declines).
const maxSqrtQuadraticHermiteUnknowns = 24

const sqrtQuadraticHermiteReason = "Hermite reduction on y^2 = Q (derived in integrate_sqrt_quadratic_hermite_fallback.go) " +
	"written as a linear system over Q(parameters): S/y = d/dx[(U/V)*y] + c3/y + c0/(x*y) + (c1+c2*x)/(P*y) with " +
	"V = x^(k-1)*P^(n-1)*Q^j, solved exactly; the remaining integrals, each with one simple pole class, were integrated by the pipeline. " +
	"The assembled answer was checked against the original integrand by branch-aware complex-AD differentiation."

// sqrtQuadraticHermitePlan is the reading of the integrand. The reduction runs on the MONIC forms of Q and
// P whose coefficients that are not rational numbers are replaced by fresh constants (compression): the
// identity is one of rational functions in those coefficients, valid for generic values, so it holds at
// the actual ones wherever both sides are defined, and the certificate checks the result. The linear
// system then lives over the two to four constants that matter instead of all the parameters, which
// keeps its solution small.
type sqrtQuadraticHermitePlan struct {
	variable string
	q, p     *RationalFunc // monic compressed Q and P as polynomials in x
	qText    string        // Q and P as written
	pText    string
	s        *RationalFunc // S = R * Q^q with the compressed monic Q and P
	k, n, j  int           // pole orders of S at 0, P, Q
	// constant is the exact factor lc(Q)^q * lc(P)^(exponent of P) taken out of S; pLead and qLead are
	// lc(P) and lc(Q); all as text in the original parameters.
	constant, pLead, qLead string
	// symbols maps each fresh constant to its value, as text in the original parameters.
	symbols map[string]string
	params  []string // the original parameters and the fresh constants
	// pParametric: the monic pole has a coefficient that is not a rational number.
	pParametric bool
}

// restore writes the fresh constants of text back as their values.
func (plan *sqrtQuadraticHermitePlan) restore(text string) (string, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil || e == nil {
		return "", false
	}
	for name, value := range plan.symbols {
		v, verr := parseStandaloneExpr("(" + value + ")")
		if verr != nil || v == nil {
			return "", false
		}
		e = substituteSymbolAST(e, name, v)
	}
	return formatExpr(e), true
}

// sqrtQuadraticHermiteMonic returns x^2 + c1*x + c0 for the quadratic rf with every non-rational c_i
// replaced by a fresh constant (equal values share one), and the leading coefficient.
func (plan *sqrtQuadraticHermitePlan) monic(rf *RationalFunc, taken ast.Expr) (text string, lead *RationalFunc, parametric, ok bool) {
	polys, deg, okC := polyMVCoeffsByVar(rf.Num, plan.variable)
	if !okC || deg != 2 {
		return "", nil, false, false
	}
	lead = NewRationalFunc(polys[2], rf.Den).Simplify()
	text = plan.variable + "^2"
	for i := 1; i >= 0; i-- {
		c := NewRationalFunc(polys[i], rf.Den).Div(lead).Simplify()
		var coef string
		if r, isRat := rationalFuncAsRat(c); isRat {
			coef = "(" + r.RatString() + ")"
		} else {
			parametric = true
			value := c.String()
			for name, known := range plan.symbols {
				if known == value {
					coef = name
				}
			}
			if coef == "" {
				var mentioned ast.Expr = cloneExprAST(taken)
				for name := range plan.symbols {
					mentioned = ast.NewAdd(mentioned, ast.NewVariable(name))
				}
				coef = freshVariableName("hk", mentioned)
				plan.symbols[coef] = value
				plan.params = append(plan.params, coef)
			}
		}
		if i == 1 {
			text += " + " + coef + "*" + plan.variable
		} else {
			text += " + " + coef
		}
	}
	return text, lead, parametric, true
}

func sqrtQuadraticHermiteFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !b21Outermost(opts) || !strings.Contains(expr, "^") && !strings.Contains(expr, "sqrt") {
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
	if len(params) == 0 {
		return nil, false // numeric integrands are decided by the exact core
	}
	plan, ok := planSqrtQuadraticHermite(parsed, variable, params)
	if !ok {
		return nil, false
	}
	answer, ok := plan.solve(params)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	if opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	reason := sqrtQuadraticHermiteReason
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "sqrt-quadratic-hermite-linear-system", "Hermite Reduction on y^2 = Q", reason), true
}

// sqrtQuadraticHermitePoly reads e as a polynomial in x over K (x-free denominator): the rational
// function and its degree in x.
func sqrtQuadraticHermitePoly(e ast.Expr, variable string, params []string) (*RationalFunc, int, bool) {
	builder := NewFieldBuilderWithParams(variable, params)
	rf, err := builder.BuildNormalized(cloneExprAST(e))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 || polyHasVariable(rf.Den, variable) {
		return nil, 0, false
	}
	_, deg, ok := polyMVCoeffsByVar(rf.Num, variable)
	if !ok {
		return nil, 0, false
	}
	return rf, deg, true
}

// planSqrtQuadraticHermite recognizes the class. ok=false is "not this shape".
func planSqrtQuadraticHermite(parsed ast.Expr, variable string, params []string) (*sqrtQuadraticHermitePlan, bool) {
	plan := &sqrtQuadraticHermitePlan{variable: variable}
	half := new(big.Rat) // total exponent h/2 of Q
	var rational []ast.Expr
	poleExponent := map[ast.Expr]int64{} // the factors that are powers of P
	for _, f := range flattenMulFactors(cloneExprAST(parsed)) {
		if !containsVariable(f, variable) {
			rational = append(rational, f)
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok || expSym != nil || exp == nil {
			return nil, false
		}
		if !exp.IsInt() {
			if exp.Denom().Cmp(big.NewInt(2)) != 0 {
				return nil, false
			}
			rf, deg, ok := sqrtQuadraticHermitePoly(base, variable, params)
			if !ok || deg != 2 {
				return nil, false
			}
			if plan.q != nil && !plan.q.Sub(rf).Simplify().IsZero() {
				return nil, false // two different radicands
			}
			plan.q, plan.qText = rf, formatExpr(base)
			half.Add(half, exp)
			continue
		}
		if exp.Sign() < 0 {
			if isSymbolNamed(base, variable) {
				rational = append(rational, f)
				continue
			}
			rf, deg, ok := sqrtQuadraticHermitePoly(base, variable, params)
			if !ok || deg != 2 || plan.p != nil && !plan.p.Sub(rf).Simplify().IsZero() {
				return nil, false // a pole that is neither x nor the one quadratic P
			}
			if !exp.Num().IsInt64() {
				return nil, false
			}
			plan.p, plan.pText = rf, formatExpr(base)
			poleExponent[f] = exp.Num().Int64()
		}
		rational = append(rational, f)
	}
	if plan.q == nil || half.IsInt() || plan.p == nil {
		return nil, false
	}
	if plan.p.Sub(plan.q).Simplify().IsZero() {
		return nil, false
	}
	// q = (h+1)/2 = h/2 + 1/2.
	qExp := new(big.Rat).Add(half, big.NewRat(1, 2))
	if !qExp.IsInt() || !qExp.Num().IsInt64() {
		return nil, false
	}
	plan.symbols = map[string]string{}
	plan.params = append([]string(nil), params...)
	qMonic, qLead, _, okQ := plan.monic(plan.q, parsed)
	pMonic, pLead, pParametric, okP := plan.monic(plan.p, parsed)
	plan.pParametric = pParametric
	if !okQ || !okP {
		return nil, false
	}
	// S = (other factors) * P~^(eP) * Q~^q, with lc(Q)^q * lc(P)^eP taken out exactly (integer powers).
	var product ast.Expr = ast.NewNumberLiteral(big.NewRat(1, 1))
	eP := int64(0)
	for _, f := range rational {
		if poleExp, isPole := poleExponent[f]; isPole {
			eP += poleExp
			continue
		}
		product = ast.NewMul(product, f)
	}
	text := "(" + formatExpr(product) + ")*(" + pMonic + ")^(" + fmt.Sprint(eP) + ")*(" + qMonic + ")^(" + qExp.RatString() + ")"
	image, perr := parseStandaloneExpr(text)
	if perr != nil || image == nil {
		return nil, false
	}
	builder := NewFieldBuilderWithParams(variable, plan.params)
	sImage, err := builder.BuildNormalized(image)
	if err != nil || sImage == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	plan.s = sImage.Simplify()
	if plan.s == nil || plan.s.IsZero() {
		return nil, false
	}
	var okMonic bool
	if plan.q, _, okMonic = sqrtQuadraticHermitePoly(mustParseOrNil(qMonic), variable, plan.params); !okMonic {
		return nil, false
	}
	if plan.p, _, okMonic = sqrtQuadraticHermitePoly(mustParseOrNil(pMonic), variable, plan.params); !okMonic {
		return nil, false
	}
	plan.constant = "(" + rfIntPower(qLead, qExp.Num().Int64()).Mul(rfIntPower(pLead, eP)).Simplify().String() + ")"
	plan.pLead = "(" + pLead.String() + ")"
	plan.qLead = "(" + qLead.String() + ")"
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	plan.k = rfPoleOrder(plan.s, x, variable)
	plan.n = rfPoleOrder(plan.s, plan.p, variable)
	plan.j = rfPoleOrder(plan.s, plan.q, variable)
	if plan.n == 0 {
		return nil, false // the quadratic pole cancelled: not this class
	}
	// Every pole of S must be accounted for: S * x^k * P^n * Q^j is a polynomial.
	cleared := plan.s.Mul(rfIntPower(x, int64(plan.k))).Mul(rfIntPower(plan.p, int64(plan.n))).Mul(rfIntPower(plan.q, int64(plan.j))).Simplify()
	if cleared == nil || polyHasVariable(cleared.Den, variable) {
		return nil, false
	}
	return plan, true
}

// rfIntPower is f^e for an integer e of either sign.
func rfIntPower(f *RationalFunc, e int64) *RationalFunc {
	out := NewRationalFunc(polyOne, polyOne)
	if e < 0 {
		f = out.Div(f)
		e = -e
	}
	for i := int64(0); i < e; i++ {
		out = out.Mul(f)
	}
	return out.Simplify()
}

// rfPoleOrder is the largest m >= 0 (m <= 64) such that s*f^(m-1) still has f in its denominator, for a
// polynomial f: the order of the pole of s along f when f is squarefree and its roots are poles of the
// same order (x, and a quadratic over K).
func rfPoleOrder(s, f *RationalFunc, variable string) int {
	order := 0
	cur := s
	for order < 64 {
		// f divides the denominator iff cur*f has a denominator of smaller degree in x.
		_, degBefore, okB := polyMVCoeffsByVar(cur.Den, variable)
		next := cur.Mul(f).Simplify()
		_, degAfter, okA := polyMVCoeffsByVar(next.Den, variable)
		_, degF, okF := polyMVCoeffsByVar(f.Num, variable)
		if !okB || !okA || !okF || degBefore-degAfter != degF {
			break
		}
		order++
		cur = next
	}
	return order
}

// rfDerivativeOfPolynomial differentiates a polynomial in x over K (x-free denominator) in x.
func rfDerivativeOfPolynomial(f *RationalFunc, variable string) (*RationalFunc, bool) {
	coeffs, deg, ok := polyMVCoeffsByVar(f.Num, variable)
	if !ok || polyHasVariable(f.Den, variable) {
		return nil, false
	}
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	out := NewRationalFunc(polyZero, polyOne)
	power := NewRationalFunc(polyOne, polyOne)
	for i := 1; i <= deg; i++ {
		c := NewRationalFunc(coeffs[i], f.Den).Mul(NewRationalFunc(NewPolyConst(big.NewRat(int64(i), 1)), polyOne))
		out = out.Add(c.Mul(power))
		power = power.Mul(x)
	}
	return out.Simplify(), true
}

// solve sets up and solves the linear system and assembles the answer.
func (plan *sqrtQuadraticHermitePlan) solve(params []string) (string, bool) {
	variable := plan.variable
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	one := NewRationalFunc(polyOne, polyOne)
	half := NewRationalFunc(NewPolyConst(big.NewRat(1, 2)), polyOne)
	v := one
	if plan.k > 1 {
		v = v.Mul(rfIntPower(x, int64(plan.k-1)))
	}
	if plan.n > 1 {
		v = v.Mul(rfIntPower(plan.p, int64(plan.n-1)))
	}
	if plan.j > 0 {
		v = v.Mul(rfIntPower(plan.q, int64(plan.j)))
	}
	v = v.Simplify()
	dv, okV := rfDerivativeOfPolynomial(v, variable)
	dq, okQ := rfDerivativeOfPolynomial(plan.q, variable)
	if !okV || !okQ {
		return "", false
	}
	_, degV, _ := polyMVCoeffsByVar(v.Num, variable)
	_, degSNum, _ := polyMVCoeffsByVar(plan.s.Num, variable)
	_, degSDen, _ := polyMVCoeffsByVar(plan.s.Den, variable)
	degU := degV
	if extra := degSNum - degSDen - 1; extra > 0 {
		degU += extra
	}
	// Columns: U_0..U_degU, then c3 (1/y), c0 (1/(x*y)), c1 (1/(P*y)), c2 (x/(P*y)).
	clear := rfIntPower(x, int64(plan.k)).Mul(rfIntPower(plan.p, int64(plan.n))).Mul(rfIntPower(plan.q, int64(plan.j))).Simplify()
	var columns []*RationalFunc
	power := one
	for i := 0; i <= degU; i++ {
		// d/dx[(x^i/V)*y]*y = (x^i/V)'*Q + (x^i/V)*Q'/2, (x^i/V)' = (i*x^(i-1)*V - x^i*V')/V^2.
		var dPower *RationalFunc
		if i == 0 {
			dPower = NewRationalFunc(polyZero, polyOne)
		} else {
			dPower = rfIntPower(x, int64(i-1)).Mul(NewRationalFunc(NewPolyConst(big.NewRat(int64(i), 1)), polyOne))
		}
		quotientPrime := dPower.Mul(v).Sub(power.Mul(dv)).Div(v.Mul(v))
		columns = append(columns, quotientPrime.Mul(plan.q).Add(power.Div(v).Mul(dq).Mul(half)))
		power = power.Mul(x)
	}
	base := len(columns)
	columns = append(columns, one)
	hasX := plan.k > 0
	if hasX {
		columns = append(columns, one.Div(x))
	}
	columns = append(columns, one.Div(plan.p), x.Div(plan.p))
	if len(columns) > maxSqrtQuadraticHermiteUnknowns {
		return "", false
	}
	// Coefficient lists of every column and of the right-hand side after clearing denominators.
	coefficientsOf := func(f *RationalFunc) ([]*RationalFunc, bool) {
		g := f.Mul(clear).Simplify()
		if g == nil || polyHasVariable(g.Den, variable) {
			return nil, false
		}
		coeffs, deg, ok := polyMVCoeffsByVar(g.Num, variable)
		if !ok {
			return nil, false
		}
		out := make([]*RationalFunc, deg+1)
		for i := range out {
			out[i] = NewRationalFunc(coeffs[i], g.Den).Simplify()
		}
		return out, true
	}
	lists := make([][]*RationalFunc, 0, len(columns)+1)
	rows := 0
	for _, f := range append(append([]*RationalFunc(nil), columns...), plan.s) {
		list, ok := coefficientsOf(f)
		if !ok {
			return "", false
		}
		if len(list) > rows {
			rows = len(list)
		}
		lists = append(lists, list)
	}
	aug := NewRFMatrix(rows, len(columns)+1)
	for col, list := range lists {
		for row, c := range list {
			aug.Set(row, col, c)
		}
	}
	solution, err := SolveLinearSystemAugmented(aug)
	if err != nil || len(solution) != len(columns) {
		return "", false
	}
	// The solver returns a particular solution (free unknowns zero) or an error for an inconsistent system.
	// It is not re-multiplied here: the coefficients are large rational functions of the parameters, and
	// the complex-AD certificate of the assembled answer is the acceptance test.
	u := NewRationalFunc(polyZero, polyOne)
	power = one
	for i := 0; i <= degU; i++ {
		u = u.Add(solution[i].Mul(power))
		power = power.Mul(x)
	}
	var parts []string
	if algebraic := u.Div(v).Simplify(); !algebraic.IsZero() {
		text, ok := plan.restore(algebraic.String())
		if !ok {
			return "", false
		}
		// d/dx[G*y] = lc(Q)*(G'*Q~ + G*Q~'/2)/y for y = sqrt(Q), Q = lc(Q)*Q~: the system is written for
		// Q~, so the algebraic part carries 1/lc(Q).
		parts = append(parts, "("+text+")/"+plan.qLead+"*sqrt("+plan.qText+")")
	}
	y := "sqrt(" + plan.qText + ")"
	type remaining struct {
		integrand, scale string // 1/(P~*y) = lc(P)/(P*y)
	}
	integrals := []remaining{{"1/" + y, "1"}}
	if hasX {
		integrals = append(integrals, remaining{"1/(" + variable + "*" + y + ")", "1"})
	}
	integrals = append(integrals,
		remaining{"1/((" + plan.pText + ")*" + y + ")", plan.pLead},
		remaining{variable + "/((" + plan.pText + ")*" + y + ")", plan.pLead})
	for i, item := range integrals {
		c := solution[base+i].Simplify()
		if c.IsZero() {
			continue
		}
		coefficient, ok := plan.restore(c.String())
		if !ok {
			return "", false
		}
		inner, ok := postFailureFormula(integrateInnerOutcome(item.integrand, variable, params))
		if !ok {
			return "", false
		}
		parts = append(parts, "("+coefficient+")*"+item.scale+"*("+inner+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	return plan.constant + "*(" + strings.Join(parts, " + ") + ")", true
}

// sqrtQuadraticHermitePreCoreShape is the part of the class the route also takes BEFORE the exact core
// and the symbolic Euler chart: a quadratic pole with a parametric coefficient together with a repeated
// pole, a pole at x = 0 or a negative power of the radicand. Those are the shapes on which the Euler
// image's log part (rationalLogPartByPoleRoots) runs for minutes before declining, because the pole is
// irreducible over Q(parameters) (Ferratica-yy9f5 presented a first-power pole through one root
// and left exactly these out; Ferratica-pmphr). A first-power pole alone is NOT in this shape: it
// is one of the four integrals the reduction itself requests.
func sqrtQuadraticHermitePreCoreShape(parsed ast.Expr, variable string, params []string) bool {
	if len(params) == 0 {
		return false
	}
	plan, ok := planSqrtQuadraticHermite(parsed, variable, params)
	if !ok || !plan.pParametric {
		return false
	}
	return plan.n >= 2 || plan.k >= 1 || plan.j >= 1
}
