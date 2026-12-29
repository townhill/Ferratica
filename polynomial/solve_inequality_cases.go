package polynomial

import (
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// One inequality of degree up to 2 in a real unknown, with real symbols in its coefficients: a*x > 1.
//
// The comparison is c2*x^2 + c1*x + c0 compared with 0, the c polynomials in the symbols. The solution depends on
// the signs of the leading coefficient and of the discriminant d = c1^2 - 4*c2*c0 only:
//
//	c2 > 0: the parabola is positive outside of its zeros (-c1 -+ sqrt(d))/(2*c2), which are real for d >= 0;
//	c2 < 0: the same for -f, with the comparison turned around;
//	c2 = 0: c1*x + c0, by the sign of c1, and for c1 = 0 the constant c0.
//
// The cases are all combinations of these signs, so that they cover every value of the symbols, and no two of them
// hold together. A sign that the assumptions decide (assumptionsDecide, or an assumed comparison that is the
// condition up to a rational factor) removes its condition, or its case. The symbols are real numbers throughout.

// InequalityCase is the solution where Condition holds; "" is no condition. Solutions is empty for no solution, and
// "x real" for every number.
type InequalityCase struct {
	Condition string
	Solutions []string
}

var plainSymbolName = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

// InequalityHasSymbols reports conditions with a symbol beside the unknown, e, pi and i.
func InequalityHasSymbols(conditions []string, variable string) bool {
	for _, text := range conditions {
		condition, err := readInequality(text)
		if err != nil {
			continue
		}
		for _, name := range freeSymbols(condition) {
			if name != strings.TrimSpace(variable) {
				return true
			}
		}
	}
	return false
}

type caseCondition struct {
	p  *spPoly
	op string
}

type caseBranch struct {
	conditions []caseCondition
	solutions  []string
}

type caseSolver struct {
	x    string
	g    *spGens
	xGen int
}

var flippedComparison = map[string]string{
	ast.LessHead: ast.GreaterHead, ast.LessEqualHead: ast.GreaterEqualHead, ast.GreaterHead: ast.LessHead,
	ast.GreaterEqualHead: ast.LessEqualHead, ast.EqualHead: ast.EqualHead, ast.NotEqualHead: ast.NotEqualHead,
}

var negatedComparison = map[string]string{
	ast.LessHead: ast.GreaterEqualHead, ast.LessEqualHead: ast.GreaterHead, ast.GreaterHead: ast.LessEqualHead,
	ast.GreaterEqualHead: ast.LessHead, ast.EqualHead: ast.NotEqualHead, ast.NotEqualHead: ast.EqualHead,
}

// spRational is the value of a polynomial without generators.
func spRational(p *spPoly) (*big.Rat, bool) {
	switch {
	case p == nil || p.isZero():
		return new(big.Rat), true
	case len(p.terms) != 1 || p.terms[""] == nil:
		return nil, false
	}
	return new(big.Rat).SetFrac(p.terms[""], p.den), true
}

func signAllows(sign int, op string) bool {
	switch op {
	case ast.LessHead:
		return sign < 0
	case ast.LessEqualHead:
		return sign <= 0
	case ast.GreaterHead:
		return sign > 0
	case ast.GreaterEqualHead:
		return sign >= 0
	case ast.EqualHead:
		return sign == 0
	}
	return sign != 0
}

// primitive writes p op 0 with whole coprime coefficients and a positive first term.
func (s *caseSolver) primitive(c caseCondition) (caseCondition, string) {
	p := c.p.clone()
	scale := spPrimitiveScale(p.clone(), s.g)
	op := c.op
	if scale.Sign() < 0 {
		op = flippedComparison[op]
	}
	p.scaleBy(new(big.Rat).Inv(scale))
	text, _ := p.clone().format(s.g)
	return caseCondition{p, op}, text + " " + op + " 0"
}

// decide says whether the assumptions settle p op 0.
func (s *caseSolver) decide(c caseCondition) (holds, fails bool) {
	if q, ok := spRational(c.p); ok {
		holds = signAllows(q.Sign(), c.op)
		return holds, !holds
	}
	c, text := s.primitive(c)
	if holds, fails = assumptionsDecide(text); holds || fails {
		return holds, fails
	}
	// An assumed comparison whose difference is a rational multiple of p.
	for _, relation := range assumedRelations() {
		r, err := spFromAST(ast.NewSub(relation.left, relation.right), s.g, false)
		if err != nil || r.isZero() {
			continue
		}
		factor := (*big.Rat)(nil)
		for key, coefficient := range r.terms {
			if mine := c.p.terms[key]; mine != nil {
				factor = new(big.Rat).Mul(new(big.Rat).SetFrac(mine, c.p.den), new(big.Rat).SetFrac(r.den, coefficient))
			}
			break
		}
		if factor == nil || factor.Sign() == 0 {
			continue
		}
		scaled := r.clone()
		scaled.scaleBy(factor)
		if !c.p.add(scaled, -1).isZero() {
			continue
		}
		signs := assumptionSigns[relation.op] // of r; those of p = factor*r follow
		if factor.Sign() < 0 {
			mirrored := signs & dfNil
			if signs&dfPos != 0 {
				mirrored |= dfNeg
			}
			if signs&dfNeg != 0 {
				mirrored |= dfPos
			}
			signs = mirrored
		}
		allowed := assumptionSigns[c.op]
		if signs != 0 && signs&^allowed == 0 {
			return true, false
		}
		if signs != 0 && signs&allowed == 0 {
			return false, true
		}
	}
	return false, false
}

func (s *caseSolver) expr(p *spPoly) ast.Expr {
	e, err := lambertConstant(p, s.g)
	if err != nil {
		return lambertNumber(0)
	}
	return e
}

func (s *caseSolver) pieces(op string, bounds ...string) []string {
	x := s.x
	if len(bounds) == 1 {
		v := bounds[0]
		switch op {
		case ast.NotEqualHead:
			return []string{x + " < " + v, x + " > " + v}
		case ast.EqualHead:
			return []string{x + " = " + v}
		}
		return []string{x + " " + op + " " + v}
	}
	lo, hi := bounds[0], bounds[1]
	switch op {
	case ast.GreaterHead:
		return []string{x + " < " + lo, x + " > " + hi}
	case ast.GreaterEqualHead:
		return []string{x + " <= " + lo, x + " >= " + hi}
	case ast.LessHead:
		return []string{lo + " < " + x + " < " + hi}
	case ast.LessEqualHead:
		return []string{lo + " <= " + x + " <= " + hi}
	case ast.EqualHead:
		return []string{x + " = " + lo, x + " = " + hi}
	}
	return []string{x + " < " + lo, lo + " < " + x + " < " + hi, x + " > " + hi}
}

// constant are the cases of c0 op 0.
func (s *caseSolver) constant(c0 *spPoly, op string) []caseBranch {
	return []caseBranch{
		{[]caseCondition{{c0, op}}, []string{s.x + " real"}},
		{[]caseCondition{{c0, negatedComparison[op]}}, nil},
	}
}

// linear are the cases of c1*x + c0 op 0.
func (s *caseSolver) linear(c1, c0 *spPoly, op string) []caseBranch {
	root := lambertShow(ast.NewDiv(ast.NewMul(lambertNumber(-1), s.expr(c0)), s.expr(c1)))
	out := []caseBranch{
		{[]caseCondition{{c1, ast.GreaterHead}}, s.pieces(op, root)},
		{[]caseCondition{{c1, ast.LessHead}}, s.pieces(flippedComparison[op], root)},
	}
	for _, branch := range s.constant(c0, op) {
		branch.conditions = append([]caseCondition{{c1, ast.EqualHead}}, branch.conditions...)
		out = append(out, branch)
	}
	return out
}

// upward are the cases of an upward parabola compared by op with 0: its discriminant d, its vertex and its zeros.
func (s *caseSolver) upward(d *spPoly, op, vertex, lo, hi string) []caseBranch {
	all := []string{s.x + " real"}
	negative, zero, positive := caseCondition{d, ast.LessHead}, caseCondition{d, ast.EqualHead}, caseCondition{d, ast.GreaterHead}
	two := caseBranch{[]caseCondition{positive}, s.pieces(op, lo, hi)}
	switch op {
	case ast.GreaterEqualHead:
		return []caseBranch{{[]caseCondition{{d, ast.LessEqualHead}}, all}, two}
	case ast.LessHead:
		return []caseBranch{{[]caseCondition{{d, ast.LessEqualHead}}, nil}, two}
	case ast.GreaterHead, ast.NotEqualHead:
		return []caseBranch{{[]caseCondition{negative}, all}, {[]caseCondition{zero}, s.pieces(ast.NotEqualHead, vertex)}, two}
	}
	// <= and =
	return []caseBranch{{[]caseCondition{negative}, nil}, {[]caseCondition{zero}, s.pieces(ast.EqualHead, vertex)}, two}
}

// quadratic are the cases of c2*x^2 + c1*x + c0 op 0.
func (s *caseSolver) quadratic(c2, c1, c0 *spPoly, op string) ([]caseBranch, error) {
	square, err := c1.mul(c1)
	if err != nil {
		return nil, declineCommand("the discriminant was not computed: %v", err)
	}
	product, err := c2.mul(c0)
	if err != nil {
		return nil, declineCommand("the discriminant was not computed: %v", err)
	}
	product.scaleBy(big.NewRat(4, 1))
	d := square.add(product, -1)
	a, b := s.expr(c2), s.expr(c1)
	two := lambertNumber(2)
	vertex := lambertShow(ast.NewDiv(ast.NewMul(lambertNumber(-1), b), ast.NewMul(two, a)))
	// The zeros (-b -+ sqrt(d))/(2*a), written as vertex -+ sqrt(d/(4*a^2)) when a is a number.
	var minus, plus string
	if lead, ok := spRational(c2); ok {
		quarter := d.clone()
		quarter.scaleBy(new(big.Rat).Inv(new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(lead, lead))))
		root := ast.NewCall("sqrt", s.expr(quarter))
		centre := ast.NewDiv(ast.NewMul(lambertNumber(-1), b), ast.NewMul(two, a))
		minus, plus = lambertShow(ast.NewSub(centre, root)), lambertShow(ast.NewAdd(centre, root))
		// For a negative a the comparison turns around; vertex -+ root keep their order.
		if lead.Sign() < 0 {
			op = flippedComparison[op]
		}
		return s.upward(d, op, vertex, minus, plus), nil
	}
	root := ast.NewCall("sqrt", s.expr(d))
	denominator := lambertShow(ast.NewMul(two, a))
	if strings.ContainsAny(denominator, "+-*/ ") {
		denominator = "(" + denominator + ")"
	}
	minus = "(" + lambertShow(ast.NewSub(ast.NewMul(lambertNumber(-1), b), root)) + ")/" + denominator
	plus = "(" + lambertShow(ast.NewAdd(ast.NewMul(lambertNumber(-1), b), root)) + ")/" + denominator
	var out []caseBranch
	for _, branch := range s.upward(d, op, vertex, minus, plus) { // a > 0: minus < plus
		branch.conditions = append([]caseCondition{{c2, ast.GreaterHead}}, branch.conditions...)
		out = append(out, branch)
	}
	for _, branch := range s.upward(d, flippedComparison[op], vertex, plus, minus) { // a < 0: plus < minus
		branch.conditions = append([]caseCondition{{c2, ast.LessHead}}, branch.conditions...)
		out = append(out, branch)
	}
	for _, branch := range s.linear(c1, c0, op) {
		branch.conditions = append([]caseCondition{{c2, ast.EqualHead}}, branch.conditions...)
		out = append(out, branch)
	}
	return out, nil
}

// SolveInequalityCases solves one comparison in a real unknown whose coefficients hold real symbols, by cases on
// their signs. The cases cover all values of the symbols that the assumptions in force allow, and exclude each other.
func SolveInequalityCases(condition, variable string) ([]InequalityCase, error) {
	variable = strings.TrimSpace(variable)
	parsed, err := readInequality(condition)
	if err != nil {
		return nil, err
	}
	call, ok := parsed.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 2 || call.Callee.Name == ast.AndHead || call.Callee.Name == ast.OrHead {
		return nil, declineCommand("with symbols beside %s, one comparison is solved by cases, and %q is not one comparison", variable, condition)
	}
	op := call.Callee.Name
	if _, known := flippedComparison[op]; !known {
		return nil, declineCommand("%q is not a comparison", condition)
	}
	s := &caseSolver{x: variable, g: newSpGens(), xGen: -1}
	kernels := map[int]ast.Expr{}
	frac, err := spFractionFromAST(ast.NewSub(call.Args[0], call.Args[1]), solveLeaf(s.g, variable, kernels, &s.xGen))
	if err != nil || len(kernels) > 0 {
		return nil, declineCommand("with symbols beside %s, an inequality is solved by cases when it is a polynomial in %s, and %q is not one", variable, variable, condition)
	}
	for i, name := range s.g.names {
		if s.g.inverse[i] || !plainSymbolName.MatchString(name) || name == "i" {
			return nil, declineCommand("the coefficients of %q are not polynomials in real symbols (%s)", condition, name)
		}
	}
	scale, ok := spRational(frac.den)
	if !ok || scale.Sign() == 0 {
		return nil, declineCommand("the denominator of %q is not a number", condition)
	}
	if scale.Sign() < 0 {
		op = flippedComparison[op]
	}
	if s.xGen < 0 {
		return nil, declineCommand("%q does not contain %s", condition, variable)
	}
	coefficients, degree := spCoefficientsIn(frac.num, s.xGen)
	if degree > 2 {
		return nil, declineCommand("with symbols beside %s, an inequality is solved by cases up to degree 2 in %s, and %q has degree %d", variable, variable, condition, degree)
	}
	c := func(k int) *spPoly {
		if p := coefficients[k]; p != nil {
			return p
		}
		return spZero()
	}
	var branches []caseBranch
	switch degree {
	case 2:
		if branches, err = s.quadratic(c(2), c(1), c(0), op); err != nil {
			return nil, err
		}
	case 1:
		branches = s.linear(c(1), c(0), op)
	default:
		branches = s.constant(c(0), op)
	}
	var out []InequalityCase
next:
	for _, branch := range branches {
		// The signs that the conditions leave to each polynomial; none left is a case that never holds.
		var order []string
		signs := map[string]int{}
		for _, condition := range branch.conditions {
			holds, fails := s.decide(condition)
			switch {
			case fails:
				continue next
			case holds:
				continue
			}
			reduced, _ := s.primitive(condition)
			key, _ := reduced.p.clone().format(s.g)
			if _, seen := signs[key]; !seen {
				order, signs[key] = append(order, key), dfPos|dfNeg|dfNil
			}
			if signs[key] &= assumptionSigns[reduced.op]; signs[key] == 0 {
				continue next
			}
		}
		var needed []string
		for _, key := range order {
			for op, allowed := range assumptionSigns {
				if allowed == signs[key] {
					needed = append(needed, key+" "+op+" 0")
				}
			}
		}
		solutions := branch.solutions
		if solutions == nil {
			solutions = []string{}
		}
		out = append(out, InequalityCase{Condition: strings.Join(needed, " and "), Solutions: solutions})
	}
	if len(out) == 0 {
		return nil, declineCommand("the assumptions leave no case of %q", condition)
	}
	return out, nil
}
