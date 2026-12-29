package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// sumEvalMaxIndex bounds the integers the exact evaluator takes as an exponent, as the argument
// of a factorial or as the lower index of a binomial.
const sumEvalMaxIndex = 20000

// sumEvalExact is the value of e as an exact rational number, with the symbols bound by env.
// It knows the four operations, integer powers (0^0 = 1), factorial of an integer n >= 0 and
// binomial(x, j) for an integer j >= 0, read as the polynomial x(x-1)...(x-j+1)/j! in x, and 0 for a
// negative j unless x is a negative integer. Anything
// else, a division by zero included, is an error: the sum command uses the evaluator to check a
// closed form against the terms added one by one, and a point it cannot evaluate checks nothing.
func sumEvalExact(e ast.Expr, env map[string]*big.Rat) (*big.Rat, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, fmt.Errorf("empty number")
		}
		return new(big.Rat).Set(n.Value), nil
	case *ast.Symbol:
		v, ok := env[n.Name]
		if !ok {
			return nil, fmt.Errorf("no value for %s", n.Name)
		}
		return new(big.Rat).Set(v), nil
	case *ast.UnaryExpr:
		v, err := sumEvalExact(n.Expr, env)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			v.Neg(v)
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := sumEvalExact(n.Left, env)
		if err != nil {
			return nil, err
		}
		r, err := sumEvalExact(n.Right, env)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.Add(l, r), nil
		case ast.BinarySub:
			return l.Sub(l, r), nil
		case ast.BinaryMul:
			return l.Mul(l, r), nil
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			return l.Quo(l, r), nil
		case ast.BinaryPow:
			p, ok := sumSmallInt(r, sumEvalMaxIndex)
			if !ok {
				return nil, fmt.Errorf("the exponent %s is not a small integer", r.RatString())
			}
			return sumRatPow(l, p)
		}
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(strings.TrimSpace(n.Callee.Name))
		}
		args := make([]*big.Rat, len(n.Args))
		for i, a := range n.Args {
			v, err := sumEvalExact(a, env)
			if err != nil {
				return nil, err
			}
			args[i] = v
		}
		switch {
		case name == "factorial" && len(args) == 1:
			m, ok := sumSmallInt(args[0], sumEvalMaxIndex)
			if !ok || m < 0 {
				return nil, fmt.Errorf("factorial(%s) is not defined", args[0].RatString())
			}
			return new(big.Rat).SetInt(factorialBigInt(m)), nil
		case (name == "binomial" || name == "binom" || name == "choose") && len(args) == 2:
			j, ok := sumSmallInt(args[1], sumEvalMaxIndex)
			if ok && j < 0 && (!args[0].IsInt() || args[0].Sign() >= 0) {
				return new(big.Rat), nil // the limit of x!/(j!*(x-j)!): 1/j! vanishes
			}
			if !ok || j < 0 {
				return nil, fmt.Errorf("binomial with the lower index %s is not defined", args[1].RatString())
			}
			return sumBinomialRat(args[0], j), nil
		}
		return nil, fmt.Errorf("unsupported function %s", name)
	}
	return nil, fmt.Errorf("unsupported expression %s", ast.Format(e))
}

// sumBinomialRat is x(x-1)...(x-j+1)/j!.
func sumBinomialRat(x *big.Rat, j int) *big.Rat {
	out := big.NewRat(1, 1)
	for i := 0; i < j; i++ {
		out.Mul(out, new(big.Rat).Sub(x, big.NewRat(int64(i), 1)))
		out.Quo(out, big.NewRat(int64(i+1), 1))
	}
	return out
}

func sumRatPow(base *big.Rat, p int) (*big.Rat, error) {
	if p == 0 {
		return big.NewRat(1, 1), nil
	}
	if base.Sign() == 0 {
		if p < 0 {
			return nil, fmt.Errorf("division by zero")
		}
		return new(big.Rat), nil
	}
	n := p
	if n < 0 {
		n = -n
	}
	exp := big.NewInt(int64(n))
	num := new(big.Int).Exp(base.Num(), exp, nil)
	den := new(big.Int).Exp(base.Denom(), exp, nil)
	if p < 0 {
		num, den = den, num
	}
	return new(big.Rat).SetFrac(num, den), nil
}

// sumEvalString is sumEvalExact of a text.
func sumEvalString(text string, env map[string]*big.Rat) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, err
	}
	return sumEvalExact(parsed, env)
}

// sumSingularError reports a term of a sum that has no value.
type sumSingularError struct {
	k     string
	at    int64
	cause error
}

func (e *sumSingularError) Error() string {
	return fmt.Sprintf("the summand has no value at %s = %d: %v", e.k, e.at, e.cause)
}

// sumDirect adds term(k) for k = lo..hi exactly.
func sumDirect(term ast.Expr, k string, lo, hi int64, env map[string]*big.Rat) (*big.Rat, error) {
	local := make(map[string]*big.Rat, len(env)+1)
	for name, v := range env {
		local[name] = v
	}
	total := new(big.Rat)
	for j := lo; j <= hi; j++ {
		local[k] = big.NewRat(j, 1)
		v, err := sumEvalExact(term, local)
		if err != nil {
			return nil, &sumSingularError{k: k, at: j, cause: err}
		}
		total.Add(total, v)
	}
	return total, nil
}
