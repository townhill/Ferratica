package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Two fallbacks of the limit, for what the rules decline.
//
// STEPS. floor, ceiling, round, trunc, frac and mod are constant, or an argument minus a constant,
// between their jumps. When the argument u tends to a finite number L from one side, the constant on
// that side follows from L, and at a jump from the side on which u approaches L. That side is read off
// the line cut at u = L (cutLine). The limit is then that of an expression without the function.
//
// NEGATIVE ARGUMENTS OF LOGARITHMS AND ROOTS. On a side where u < 0 the principal values are
// log(u) = log(-u) + i*pi and u^q = (-u)^q*exp(i*pi*q) (Corless, Jeffrey 1996, p. 28: the argument of a
// negative number is pi). The expression becomes a(x) + i*b(x) with a and b real, and has the limit
// A + i*B when both parts have finite limits. Of an unbounded part nothing is said.

// limitJumpNames are the functions with infinitely many jumps.
var limitJumpNames = []string{"floor", "ceiling", "round", "trunc", "frac", "mod"}

var errLimitSteps = fmt.Errorf("%w: the value of a step function next to the point is not decided", errLimitUndetermined)

func isJumpOf(c *ast.CallExpr, variable string) bool {
	return slices.Contains(limitJumpNames, stepFunctionName(c)) && containsVariable(c, variable)
}

// bySides is a limit from its one-sided ones: of is asked for "+", "-", or "" at infinity.
func bySides(kind limitPointKind, dir string, of func(dir string) (string, error)) (string, error) {
	if kind != limitPointFinite || dir != "" {
		return of(dir)
	}
	below, err := of("-")
	if err != nil {
		return "", err
	}
	above, err := of("+")
	if err != nil {
		return "", err
	}
	return agreeingLimits(below, above)
}

// limitOfJumps is the limit of an expression with one of limitJumpNames in the variable. handled is
// false when it has none.
func limitOfJumps(expr, variable, pointExpr, dir string, opts limitEvalOptions) (result string, handled bool, err error) {
	e, err := parseStandaloneExpr(expr)
	if err != nil || !holdsCall(e, func(c *ast.CallExpr) bool { return isJumpOf(c, variable) }) {
		return "", false, nil
	}
	kind, _, err := parseLimitPoint(pointExpr, variable)
	if err != nil {
		return "", true, err
	}
	limit := func(e ast.Expr, dir string) (string, error) {
		return limitStringInternalWithOptions(ast.Format(e), variable, pointExpr, nil, nil, opts, dir)
	}
	result, err = bySides(kind, dir, func(side string) (string, error) {
		// floor(u) itself follows u to infinity.
		if c, ok := e.(*ast.CallExpr); ok && isJumpOf(c, variable) && len(c.Args) == 1 && stepFunctionName(c) != "frac" {
			if value, err := limit(c.Args[0], side); err == nil && (value == limitPositiveInfinity || value == limitNegativeInfinity) {
				return value, nil
			}
		}
		var failed error
		rewritten := mapExprAST(e, func(n ast.Expr) ast.Expr {
			c, ok := n.(*ast.CallExpr)
			if !ok || failed != nil || !isJumpOf(c, variable) {
				return n
			}
			value, err := jumpBeside(c, variable, pointExpr, side, kind, limit)
			if err != nil {
				failed = err
				return n
			}
			return value
		})
		if failed != nil {
			return "", failed
		}
		return limit(rewritten, side)
	})
	return result, true, err
}

// jumpBeside is the call c without its function, on one side of the point.
func jumpBeside(c *ast.CallExpr, variable, pointExpr, side string, kind limitPointKind, limit func(ast.Expr, string) (string, error)) (ast.Expr, error) {
	number := func(n *big.Int) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).SetInt(n)) }
	u, scale := c.Args[0], ast.Expr(nil)
	name := stepFunctionName(c)
	if name == "mod" {
		if scale = c.Args[1]; containsVariable(scale, variable) {
			return nil, errLimitSteps
		}
		u = ast.NewDiv(u, scale)
	}
	text, err := limit(u, side)
	if err != nil {
		return nil, err
	}
	at, err := parseStandaloneExpr(text)
	if err != nil || text == limitDoesNotExist || text == limitPositiveInfinity || text == limitNegativeInfinity {
		return nil, errLimitSteps
	}
	// floorNear is floor(w) on the side, for w = sign*u + shift, whose limit is sign*L + shift.
	floorNear := func(sign int64, shift *big.Rat) (*big.Int, error) {
		w := ast.NewAdd(ast.NewMul(ast.NewNumberLiteral(big.NewRat(sign, 1)), u), ast.NewNumberLiteral(shift))
		v := newDfEnv()
		var n *big.Int
		jump := false
		if _, ok := dfTry(func() {
			L := v.add(v.mul(dfRatForm(big.NewRat(sign, 1)), v.fromAST(at)), dfRatForm(shift))
			if !L.isConstant() || !v.isReal(L) {
				v.fail("the limit of the argument is not a real number")
			}
			found := false
			if n, found = v.floorOf(L); !found {
				v.fail("the limit of the argument was not placed between two integers")
			}
			gap := v.sub(L, dfRatForm(new(big.Rat).SetInt(n)))
			if jump = gap.isZero(); !jump && v.sign(gap) == 0 {
				v.fail("the limit of the argument was not told from an integer")
			}
		}); !ok {
			return nil, errLimitSteps
		}
		if !jump {
			return n, nil
		}
		below, err := approachesFromBelow(w, number(n), variable, pointExpr, side, kind)
		if err != nil {
			return nil, err
		}
		if below {
			n = new(big.Int).Sub(n, big.NewInt(1))
		}
		return n, nil
	}
	ceilingNear := func() (*big.Int, error) {
		n, err := floorNear(-1, new(big.Rat))
		if err != nil {
			return nil, err
		}
		return n.Neg(n), nil
	}
	truncNear := func() (*big.Int, error) {
		v := newDfEnv()
		sign, known := 0, false
		dfTry(func() {
			L := v.fromAST(at)
			known = L.isZero()
			if !known && L.isConstant() && v.isReal(L) {
				sign = v.sign(L)
				known = sign != 0
			}
		})
		switch {
		case !known:
			return nil, errLimitSteps
		case sign > 0:
			return floorNear(1, new(big.Rat))
		case sign < 0:
			return ceilingNear()
		}
		return new(big.Int), nil // |u| < 1 there
	}
	switch name {
	case "floor", "mod":
		n, err := floorNear(1, new(big.Rat))
		if err != nil {
			return nil, err
		}
		if name == "mod" {
			return ast.NewSub(c.Args[0], ast.NewMul(scale, number(n))), nil
		}
		return number(n), nil
	case "ceiling":
		n, err := ceilingNear()
		if err != nil {
			return nil, err
		}
		return number(n), nil
	case "trunc", "frac":
		n, err := truncNear()
		if err != nil {
			return nil, err
		}
		if name == "frac" {
			return ast.NewSub(u, number(n)), nil
		}
		return number(n), nil
	}
	// round(u) is floor(u + 1/2) unless u is constantly a half integer.
	if constant, known := constantlyEqual(u, at, variable, pointExpr, side, kind); known && constant {
		if value, ok := newDfEnv().stepValue(&ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{at}}); ok {
			return value, nil
		}
		return nil, errLimitSteps
	}
	n, err := floorNear(1, big.NewRat(1, 2))
	if err != nil {
		return nil, err
	}
	return number(n), nil
}

// signBeside is the sign of u - L next to the point on one side.
func signBeside(u, L ast.Expr, variable, pointExpr, side string, kind limitPointKind) (int, error) {
	integer := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	signs := ast.NewPiecewise([]ast.Case{
		{Value: integer(-1), Condition: ast.NewCall(ast.LessHead, u, L)},
		{Value: integer(1), Condition: ast.NewCall(ast.GreaterHead, u, L)},
		{Value: integer(0), Condition: ast.NewCall(ast.EqualHead, u, L)},
	})
	value := valueBeside(signs, variable, pointExpr, side, kind)
	if value == nil {
		return 0, errLimitSteps
	}
	q, _, ok := evalGaussianConstant(value)
	if !ok {
		return 0, errLimitSteps
	}
	return q.re.Sign(), nil
}

// valueBeside is the value of the case that holds next to the point, on one side for a finite point, and
// nil when it has none or none was found.
func valueBeside(e ast.Expr, variable, pointExpr, side string, kind limitPointKind) (value ast.Expr) {
	withoutAssumptions([]string{variable}, func() {
		v := newPwEnv()
		var r dfRange
		if _, ok := dfTry(func() {
			switch kind {
			case limitPointPosInf:
				r.lo = dfRatForm(new(big.Rat))
				return
			case limitPointNegInf:
				r.hi = dfRatForm(new(big.Rat))
				return
			}
			p, read := v.readForm(pointExpr)
			if !read || p.isConstant() && !v.isReal(p) {
				v.fail("the point is not real")
			}
			one := dfRatForm(big.NewRat(1, 1))
			if side == "-" {
				r = dfRange{v.sub(p, one), p}
			} else {
				r = dfRange{p, v.add(p, one)}
			}
		}); !ok {
			return
		}
		line, _ := cutLine(v, e, variable, r)
		switch {
		case line == nil:
		case kind == limitPointPosInf || kind == limitPointFinite && side == "-":
			value = line.cells[len(line.cells)-1].value
		default:
			value = line.cells[0].value
		}
	})
	return value
}

func approachesFromBelow(u, L ast.Expr, variable, pointExpr, side string, kind limitPointKind) (bool, error) {
	s, err := signBeside(u, L, variable, pointExpr, side, kind)
	return s < 0, err
}

func constantlyEqual(u, L ast.Expr, variable, pointExpr, side string, kind limitPointKind) (equal, known bool) {
	s, err := signBeside(u, L, variable, pointExpr, side, kind)
	return s == 0, err == nil
}

// ---- negative arguments ----

var errNoRealParts = errors.New("the real and the imaginary part are not known")

// realParts is an expression a + i*b, with a and b real next to the point. A nil part is 0.
type realParts struct{ re, im ast.Expr }

// limitOfRealParts is the limit of an expression in which a logarithm or a root has a negative
// argument on one side of a finite real point.
func limitOfRealParts(expr, variable, pointExpr, dir string, opts limitEvalOptions) (string, error) {
	kind, point, err := parseLimitPoint(pointExpr, variable)
	if err != nil || kind != limitPointFinite {
		return "", errLimitUndetermined
	}
	e, err := parseStandaloneExpr(expr)
	if err != nil || !holdsCutFunction(e, variable) {
		return "", errLimitUndetermined
	}
	return bySides(kind, dir, func(side string) (string, error) {
		whole, wholeErr := limitStringWhole(expr, variable, pointExpr, nil, nil, opts, side)
		if wholeErr == nil {
			return whole, nil
		}
		s := partsBeside{variable: variable, point: pointExpr, side: side}
		p, err := s.of(e)
		if err != nil || !s.negative {
			return "", wholeErr
		}
		// The distance to the point is the variable, so that no argument keeps a sign to cancel.
		var step ast.Expr = ast.NewVariable(variable)
		if side == "-" {
			step = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: step}
		}
		if !isLiteralZero(point) {
			step = ast.NewAdd(point, step)
		}
		value := func(part ast.Expr) (string, error) {
			if part == nil {
				return "0", nil
			}
			text := ast.Format(substituteSymbolAST(cloneExprAST(part), variable, step))
			if simple, err := SimplifyExactString(text); err == nil {
				text = simple
			}
			got, err := limitStringWhole(text, variable, "0", nil, nil, opts, "+")
			if err == nil && (got == limitPositiveInfinity || got == limitNegativeInfinity || got == limitDoesNotExist) {
				return "", errLimitUndetermined
			}
			return got, err
		}
		re, err := value(p.re)
		if err != nil {
			return "", wholeErr
		}
		im, err := value(p.im)
		if err != nil {
			return "", wholeErr
		}
		out, err := SimplifyExactString("(" + re + ")+i*(" + im + ")")
		if err != nil {
			return "", wholeErr
		}
		return out, nil
	})
}

func isLiteralZero(e ast.Expr) bool {
	q, ok := evalNumericRationalConstant(e)
	return ok && q.Sign() == 0
}

// holdsCutFunction reports a logarithm of the variable.
func holdsCutFunction(e ast.Expr, variable string) bool {
	return holdsCall(e, func(c *ast.CallExpr) bool {
		name := strings.ToLower(c.Callee.Name)
		return (name == "log" || name == "ln") && containsVariable(c, variable)
	})
}

// partsBeside takes an expression apart next to the point on one side. negative is set when a
// logarithm or a root had a negative argument.
type partsBeside struct {
	variable, point, side string
	negative              bool
}

func (s *partsBeside) of(e ast.Expr) (realParts, error) {
	none := realParts{}
	if !containsVariable(e, s.variable) {
		return constantParts(e)
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return realParts{re: n}, nil
	case *ast.UnaryExpr:
		p, err := s.of(n.Expr)
		if err != nil || n.Op != ast.UnaryMinus {
			return p, err
		}
		return realParts{negExpr(p.re), negExpr(p.im)}, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			l, err := s.of(n.Left)
			if err != nil {
				return none, err
			}
			r, err := s.of(n.Right)
			if err != nil {
				return none, err
			}
			switch n.Op {
			case ast.BinaryAdd:
				return realParts{addParts(l.re, r.re), addParts(l.im, r.im)}, nil
			case ast.BinarySub:
				return realParts{addParts(l.re, negExpr(r.re)), addParts(l.im, negExpr(r.im))}, nil
			case ast.BinaryMul:
				return l.times(r), nil
			}
			return l.over(r)
		case ast.BinaryPow:
			q, ok := evalNumericRationalConstant(n.Right)
			if !ok {
				return none, errNoRealParts
			}
			base, err := s.of(n.Left)
			if err != nil {
				return none, err
			}
			if q.IsInt() {
				return base.power(q)
			}
			return s.root(base, q)
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return none, errNoRealParts
		}
		u, err := s.of(n.Args[0])
		if err != nil {
			return none, err
		}
		switch name := strings.ToLower(n.Callee.Name); name {
		case "sqrt":
			return s.root(u, big.NewRat(1, 2))
		case "log", "ln":
			sign, err := s.sign(u)
			if err != nil {
				return none, err
			}
			if sign > 0 {
				return realParts{re: ast.NewCall("log", u.re)}, nil
			}
			return realParts{re: ast.NewCall("log", negExpr(u.re)), im: ast.NewVariable("pi")}, nil
		case "exp", "sin", "cos", "sinh", "cosh", "tanh", "atan", "arctan", "erf", "abs":
			if u.im == nil && u.re != nil {
				return realParts{re: ast.NewCall(name, u.re)}, nil
			}
		}
	}
	return none, errNoRealParts
}

// root is u^q for a real u.
func (s *partsBeside) root(u realParts, q *big.Rat) (realParts, error) {
	sign, err := s.sign(u)
	if err != nil {
		return realParts{}, err
	}
	exponent := ast.NewNumberLiteral(q)
	if sign > 0 {
		return realParts{re: ast.NewPower(u.re, exponent)}, nil
	}
	size := ast.NewPower(negExpr(u.re), exponent)
	angle := ast.NewMul(ast.NewVariable("pi"), exponent)
	turned := func(name string) ast.Expr {
		c, err := SimplifyExactString(ast.Format(ast.NewCall(name, angle)))
		if err != nil {
			return ast.NewMul(ast.NewCall(name, angle), size)
		}
		if c == "0" {
			return nil
		}
		factor, _ := parseStandaloneExpr(c)
		return ast.NewMul(factor, size)
	}
	return realParts{turned("cos"), turned("sin")}, nil
}

func (s *partsBeside) sign(u realParts) (int, error) {
	if u.im != nil || u.re == nil {
		return 0, errNoRealParts
	}
	sign, err := signBeside(u.re, zeroExprAST(), s.variable, s.point, s.side, limitPointFinite)
	if err != nil || sign == 0 {
		return 0, errNoRealParts
	}
	s.negative = s.negative || sign < 0
	return sign, nil
}

func constantParts(e ast.Expr) (out realParts, err error) {
	err = errNoRealParts
	dfTry(func() {
		v := newPwEnv()
		u := v.fromAST(e)
		if v.isReal(u) {
			out, err = realParts{re: e}, nil
			return
		}
		if re, im, ok := v.parts(u); ok {
			out, err = realParts{}, nil
			if !re.isZero() {
				out.re = v.constantAST(re)
			}
			if !im.isZero() {
				out.im = v.constantAST(im)
			}
		}
	})
	return out, err
}

func negExpr(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

func addParts(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return ast.NewAdd(a, b)
}

func mulParts(a, b ast.Expr) ast.Expr {
	if a == nil || b == nil {
		return nil
	}
	return ast.NewMul(a, b)
}

func (p realParts) times(q realParts) realParts {
	return realParts{addParts(mulParts(p.re, q.re), negExpr(mulParts(p.im, q.im))), addParts(mulParts(p.re, q.im), mulParts(p.im, q.re))}
}

func (p realParts) over(q realParts) (realParts, error) {
	size := q.re
	switch {
	case q.re == nil && q.im == nil:
		return realParts{}, errNoRealParts
	case q.im != nil:
		size = addParts(mulParts(q.re, q.re), mulParts(q.im, q.im))
		p = p.times(realParts{q.re, negExpr(q.im)})
	}
	divide := func(e ast.Expr) ast.Expr {
		if e == nil {
			return nil
		}
		return ast.NewDiv(e, size)
	}
	return realParts{divide(p.re), divide(p.im)}, nil
}

func (p realParts) power(q *big.Rat) (realParts, error) {
	if p.im == nil && p.re != nil {
		return realParts{re: ast.NewPower(p.re, ast.NewNumberLiteral(q))}, nil
	}
	const most = 12
	n := q.Num()
	if !n.IsInt64() || n.Int64() > most || n.Int64() < -most {
		return realParts{}, errNoRealParts
	}
	one := realParts{re: ast.NewNumberLiteral(big.NewRat(1, 1))}
	out := one
	for range new(big.Int).Abs(n).Int64() {
		out = out.times(p)
	}
	if n.Sign() < 0 {
		return one.over(out)
	}
	return out, nil
}
