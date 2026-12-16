package polynomial

// A polynomial cofactor in the monomial-power-exponential route (Ferratica-tzqa3; RUBI 4.1.13 rows
// x^3*sin(a+b*(c+d*x)^n), x^2*(a+b*sin(c+d*(f+g*x)^n))^2 and their cos / sinh / cosh relatives).
//
// The affine change of variable t = c + d*x turns x^j*sin(a+b*(c+d*x)^n) into ((t-c)/d)^j*sin(a+b*t^n)/d, a
// POLYNOMIAL in t times a sum of exponentials of one power t^n. integrate_monomial_power_exponential.go reads a
// power-monomial P only, so it declined every j >= 2 (j = 1 was split by an earlier sum rule).
//
// MATHEMATICS. Integration is linear: with Q(t) = sum_j q_j t^j the product of the polynomial factors (expanded
// by the ring axioms; a power with a nonnegative integer literal exponent is a repeated product), the integrand
// Q*P*W is sum_j q_j * (t^j*P) * W and each t^j*P is again a power-monomial, with exponent sum mu + j. Each
// summand is answered by the theorem of integrate_monomial_power_exponential.go (NIST Handbook 8.8.13 for
// d/dz Gamma(a,z), 4.14.1-4.14.2 and 4.28.1-4.28.2 for sin, cos, sinh, cosh in exponentials, Corless-Jeffrey
// 1996 for the locally constant factor). Nothing is approximated or truncated; a coefficient that is the
// literal 0 is dropped.
//
// SCOPE. Polynomial factors in the numerator only. A decline of any summand is a decline of the whole ("not
// handled", never a verdict), and the caller certifies the sum against the ORIGINAL integrand.

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// mpePolynomialMaxDegree bounds the expanded degree: a hang guard on the expansion (CLAUDE.md §7), not a
// mathematical limit. Beyond it the route declines, which is "not handled".
const mpePolynomialMaxDegree = 32

// mpePolyCoeffs is the coefficient list (index = power of the variable) of a polynomial expression, with
// division by a variable-free expression and nonnegative integer powers of polynomials expanded.
func mpePolyCoeffs(e ast.Expr, variable string) ([]ast.Expr, bool) {
	if !containsVariable(e, variable) {
		return []ast.Expr{cloneExprAST(e)}, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return []ast.Expr{egNum(0), egNum(1)}, true
	case *ast.UnaryExpr:
		inner, ok := mpePolyCoeffs(n.Expr, variable)
		if !ok || n.Op == ast.UnaryPlus {
			return inner, ok
		}
		if n.Op != ast.UnaryMinus {
			return nil, false
		}
		return mulPolyCoeffs([]ast.Expr{egNum(-1)}, inner), true
	case *ast.BinaryExpr:
		return mpePolyCoeffsBinary(n, variable)
	}
	return nil, false
}

func mpePolyCoeffsBinary(n *ast.BinaryExpr, variable string) ([]ast.Expr, bool) {
	if n.Op == ast.BinaryPow {
		power, ok := sfbpSmallInteger(n.Right)
		base, okB := mpePolyCoeffs(n.Left, variable)
		if !ok || !okB || power < 0 || int64(len(base)-1)*power > mpePolynomialMaxDegree {
			return nil, false
		}
		out := []ast.Expr{egNum(1)}
		for i := int64(0); i < power; i++ {
			out = mulPolyCoeffs(out, base)
		}
		return out, true
	}
	left, okL := mpePolyCoeffs(n.Left, variable)
	if !okL {
		return nil, false
	}
	if n.Op == ast.BinaryDiv {
		if containsVariable(n.Right, variable) {
			return nil, false
		}
		return mulPolyCoeffs(left, []ast.Expr{egDiv(egNum(1), cloneExprAST(n.Right))}), true
	}
	right, okR := mpePolyCoeffs(n.Right, variable)
	if !okR {
		return nil, false
	}
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		return addPolyCoeffs(left, right, n.Op == ast.BinarySub), true
	case ast.BinaryMul:
		if len(left)+len(right)-2 > mpePolynomialMaxDegree {
			return nil, false
		}
		return mulPolyCoeffs(left, right), true
	}
	return nil, false
}

// mpePolynomialSplit separates e into the product Q of its polynomial numerator factors that are not
// power-monomials (as a coefficient list) and the product of every other factor. ok=false when there is no such
// factor: the plain route has then already seen the integrand.
func mpePolynomialSplit(e ast.Expr, variable string) (q []ast.Expr, rest ast.Expr, ok bool) {
	q, rest = []ast.Expr{egNum(1)}, egNum(1)
	found := false
	for _, f := range speFactors(e, false, nil) {
		monomial := false
		if base, _, isPow := spePowerOf(f, variable); isPow && mpeMonomialBase(base, variable) {
			monomial = true
		}
		if !f.inverse && !monomial && containsVariable(f.e, variable) {
			if coeffs, isPoly := mpePolyCoeffs(f.e, variable); isPoly {
				if len(q)+len(coeffs)-2 > mpePolynomialMaxDegree {
					return nil, nil, false
				}
				q, found = mulPolyCoeffs(q, coeffs), true
				continue
			}
		}
		if f.inverse {
			rest = egDiv(rest, cloneExprAST(f.e))
		} else {
			rest = egMul(rest, cloneExprAST(f.e))
		}
	}
	return q, rest, found
}

// monomialPowerExponentialPolynomialAnswer is the sum over the monomials of Q of the answers of
// monomialPowerExponentialAnswer; see the file comment.
func monomialPowerExponentialPolynomialAnswer(e ast.Expr, variable string) (string, bool) {
	q, rest, ok := mpePolynomialSplit(e, variable)
	if !ok || !containsVariable(rest, variable) {
		return "", false
	}
	var parts []string
	for j, coeff := range q {
		if coeff == nil {
			continue
		}
		coeff = rewriteNeutralElements(cloneExprAST(coeff))
		if egIsNum(coeff, 0) {
			continue
		}
		term := cloneExprAST(rest)
		if j > 0 {
			term = egMul(ast.NewPower(ast.NewVar(variable), egNum(int64(j))), term)
		}
		text, okT := monomialPowerExponentialAnswer(term, variable)
		if !okT {
			return "", false
		}
		parts = append(parts, "("+strings.TrimSpace(formatExpr(coeff))+")*("+text+")")
	}
	if len(parts) == 0 {
		return "", false
	}
	answer := strings.Join(parts, " + ")
	if parsed, errs := parser.Parse(answer); len(errs) > 0 || parsed == nil {
		return "", false
	}
	return answer, true
}
