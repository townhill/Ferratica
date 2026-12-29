package polynomial

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Equations for a real unknown that are strictly monotone: 2^x + 3^x = 13.
//
// The equation is c + c1*x + sum of a_j*exp(r_j*x + m_j) = 0 with real constants. Its derivative is
// c1 + sum of a_j*r_j*exp(r_j*x + m_j), and exp is positive on the real line. When c1 and all a_j*r_j are proved to
// have one sign (by enclosures, solve_ball_signs.go), the left side is strictly monotone on the whole line and has at
// most one real zero. A rational number at which the equation as it was written holds exactly (solveProvedZero) is
// then the only real solution. The number is found by a bisection in floating point, which proves nothing: it only
// names the candidate. Without such a number the equation is declined; that it has no solution is never concluded.
//
// Over the complex numbers the equation has other solutions, and SolveEquationString keeps declining it.

// ErrNoRealMethod says that an equation has none of the forms that are solved for a real unknown only.
var ErrNoRealMethod = errors.New("no method for a real unknown")

// SolveRealEquationString solves an equation for a real unknown, where SolveEquationString declined it. The error is
// ErrNoRealMethod for an equation of another form.
func SolveRealEquationString(equation, variable string) (*SolveResult, error) {
	return solveMonotoneEquation(equation, variable)
}

// monotoneTerm is a*exp(rate*x + offset), or a*x for linear, as numbers of a search.
type monotoneTerm struct {
	a, rate, offset float64
	linear          bool
}

// solveLinearArgument reads arg = c*v + c0 with constants c and c0.
func solveLinearArgument(arg ast.Expr, g *spGens, v string, xGen int) (c, c0 ast.Expr, ok bool) {
	inner := map[int]ast.Expr{}
	argGen := -1
	frac, err := spFractionFromAST(arg, solveLeaf(g, v, inner, &argGen))
	if err != nil || len(inner) > 0 || argGen != xGen || spHasGenerator(frac.den, xGen) {
		return nil, nil, false
	}
	in, degree := spCoefficientsIn(frac.num, xGen)
	if degree != 1 {
		return nil, nil, false
	}
	divisor, err0 := lambertConstant(frac.den, g)
	c1, err1 := lambertConstant(in[1], g)
	rest, err2 := lambertConstant(in[0], g)
	if err0 != nil || err1 != nil || err2 != nil {
		return nil, nil, false
	}
	return ast.NewDiv(c1, divisor), ast.NewDiv(rest, divisor), true
}

func solveMonotoneEquation(equation, variable string) (*SolveResult, error) {
	lhs, rhs, err := splitEquation(equation)
	if err != nil {
		return nil, ErrNoRealMethod
	}
	left, errLeft := parseStandaloneExpr(lhs)
	right, errRight := parseStandaloneExpr(rhs)
	if errLeft != nil || errRight != nil {
		return nil, ErrNoRealMethod
	}
	f := ast.Expr(ast.NewSub(left, right))
	for _, name := range freeSymbols(f) {
		if name != variable {
			return nil, ErrNoRealMethod
		}
	}
	g := newSpGens()
	kernels := map[int]ast.Expr{}
	xGen := -1
	frac, err := spFractionFromAST(normalizeForSolve(f, variable), solveLeaf(g, variable, kernels, &xGen))
	if err != nil || len(kernels) == 0 {
		return nil, ErrNoRealMethod
	}
	if xGen < 0 { // the unknown is in the exponents only
		if xGen, err = g.intern(variable, false, true); err != nil {
			return nil, ErrNoRealMethod
		}
	}
	if spHasGenerator(frac.den, xGen) {
		return nil, ErrNoRealMethod
	}
	rates, offsets := map[int]ast.Expr{}, map[int]ast.Expr{}
	for gi, kernel := range kernels {
		call, ok := kernel.(*ast.CallExpr)
		if !ok || call.Callee.Name != "exp" || len(call.Args) != 1 || spHasGenerator(frac.den, gi) {
			return nil, ErrNoRealMethod
		}
		if rates[gi], offsets[gi], ok = solveLinearArgument(call.Args[0], g, variable, xGen); !ok {
			return nil, ErrNoRealMethod
		}
	}

	// The terms by their powers of the unknown and of the exponentials; what is left of each is its coefficient.
	type group struct {
		linear       bool
		rate, offset ast.Expr // nil for no exponential
		coefficient  *spPoly
	}
	groups := map[string]*group{}
	for key, c := range frac.num.terms {
		idx, exp := spKeyPairs(key)
		entry := &group{}
		var signature []string
		zero := ast.Expr(lambertNumber(0))
		rate, offset := zero, zero
		exponential := false
		for j, gi := range idx {
			switch {
			case gi == xGen:
				if exp[j] != 1 {
					return nil, ErrNoRealMethod
				}
				entry.linear = true
			case kernels[gi] != nil:
				exponential = true
				power := lambertNumber(int64(exp[j]))
				rate = ast.NewAdd(rate, ast.NewMul(power, rates[gi]))
				offset = ast.NewAdd(offset, ast.NewMul(power, offsets[gi]))
			default:
				continue
			}
			signature = append(signature, fmt.Sprintf("%d^%d", gi, exp[j]))
			exp[j] = 0
		}
		if exponential && entry.linear {
			return nil, ErrNoRealMethod // x*exp(x) is not monotone
		}
		if exponential {
			entry.rate, entry.offset = rate, offset
		}
		name := strings.Join(signature, " ")
		if groups[name] == nil {
			entry.coefficient = &spPoly{terms: map[string]*big.Int{}, den: new(big.Int).Set(frac.num.den)}
			groups[name] = entry
		}
		groups[name].coefficient.terms[spKey(idx, exp)] = new(big.Int).Set(c)
	}

	direction, exponentials := 0, 0
	var model []monotoneTerm
	constant := 0.0
	for _, entry := range groups {
		coefficient, err := lambertConstant(entry.coefficient, g)
		if err != nil || !provedRealConstant(coefficient) {
			return nil, ErrNoRealMethod
		}
		a, ok := solveBallFloat(coefficient)
		if !ok {
			return nil, ErrNoRealMethod
		}
		if entry.rate == nil && !entry.linear {
			constant += a
			continue
		}
		slope := coefficient // of the derivative, up to the positive exponential
		term := monotoneTerm{a: a, linear: entry.linear}
		if entry.rate != nil {
			if !provedRealConstant(entry.rate) || !provedRealConstant(entry.offset) {
				return nil, ErrNoRealMethod
			}
			slope = ast.NewMul(coefficient, entry.rate)
			rate, ok1 := solveBallFloat(entry.rate)
			offset, ok2 := solveBallFloat(entry.offset)
			if !ok1 || !ok2 {
				return nil, ErrNoRealMethod
			}
			term.rate, term.offset = rate, offset
			exponentials++
		}
		sign, verdict := solveBallSign(slope)
		if verdict != signProved || sign == 0 || direction != 0 && sign != direction {
			return nil, ErrNoRealMethod // the derivative is not proved to have one sign
		}
		direction = sign
		model = append(model, term)
	}
	if exponentials == 0 {
		return nil, ErrNoRealMethod
	}

	value := func(x float64) float64 {
		sum := constant
		for _, t := range model {
			if t.linear {
				sum += t.a * x
			} else {
				sum += t.a * math.Exp(t.rate*x+t.offset)
			}
		}
		return sum
	}
	none := fmt.Errorf("%w: the equation has at most one real solution, because its derivative has one sign, and that solution was not found as a rational number; nsolve gives its value", ErrSolveDeclined)
	lo, hi := -1.0, 1.0
	for i := 0; i < 12 && value(lo)*value(hi) > 0; i++ {
		lo, hi = 2*lo, 2*hi
	}
	if at := value(lo) * value(hi); math.IsNaN(at) || math.IsInf(at, 0) || at > 0 {
		return nil, none
	}
	for i := 0; i < 200 && hi-lo > 1e-15*(1+math.Abs(lo)); i++ {
		middle := (lo + hi) / 2
		if at := value(middle); at == 0 {
			lo, hi = middle, middle
		} else if (at > 0) == (value(hi) > 0) {
			hi = middle
		} else {
			lo = middle
		}
	}
	candidate := smallRationalNear((lo + hi) / 2)
	if candidate == nil {
		return nil, none
	}
	if !solveProvedZero(ast.Format(foldRationalRoots(substituteSymbolAST(f, variable, ast.NewNumberLiteral(candidate))))) {
		return nil, none
	}
	res := lambertResult([]string{formatRat(candidate)}, nil, nil)
	res.isReal = true
	return res, nil
}

// foldRationalRoots writes the powers of positive rational numbers that are rational as numbers: 4^(1/2) is 2.
func foldRationalRoots(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		power, ok := n.(*ast.BinaryExpr)
		if !ok || power.Op != ast.BinaryPow {
			return n
		}
		base, okBase := evalNumericRat(power.Left)
		exponent, okExponent := evalNumericRat(power.Right)
		if !okBase || !okExponent || base.Sign() <= 0 || exponent.IsInt() || !exponent.Denom().IsInt64() || exponent.Denom().Int64() > 64 {
			return n
		}
		root, ok := ratNthRootIfPerfectPower(base, int(exponent.Denom().Int64()))
		if !ok {
			return n
		}
		return ast.NewPower(ast.NewNumberLiteral(root), ast.NewNumberLiteral(new(big.Rat).SetInt(exponent.Num())))
	})
}
