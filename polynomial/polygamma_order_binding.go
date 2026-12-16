package polynomial

// Integer orders of psi^(n) for the complex-AD check (Ferratica-at9jm.3, RUBI batch 18, 8.6).
//
// psi^(n)(z) has an integer order: for n >= 1 it is the n-th derivative of psi = Gamma'/Gamma (NIST 5.2.2,
// 5.15), psi^(-1) = lnGamma, and psi^(-m), m >= 2, is the m-th iterated primitive of lnGamma with zero
// constants at the origin (cmplxPolyGammaNegative); cdEvalPolyGamma declines any other order. RUBI's
// answers in a symbolic order, Psi(-1+n, a+b*x), are formal in an integer n. The generic real values of
// the parameter tables (hypergeometricVerifyParamSets: n = 1.3, -0.9, ...) are no instantiation of such
// an answer at all: every sample is undefined, so a pair with a symbolic order could never be certified.
//
// BINDING RULE. The rule binds only where the integrand's own domain is the integers of ONE parameter: every
// order of a Psi or PolyGamma call of the INTEGRAND (the first expression of the pair) must be an integer or
// p + k for one parameter p and an integer k (afLinearOf: p with coefficient 1, an integer constant). Then
// the integrand is defined exactly at the integers p, and p is bound, in each parameter set, to an integer at
// which EVERY Psi/PolyGamma order of the pair (integrand and answer) is an integer in
// [polyGammaMinBoundOrder, polyGammaMaxBoundOrder]: the evaluator's range (cmplxPolyGammaNegative from -20,
// cmplxPolyGamma up to 30) less one at the top, because cdEvalPolyGamma evaluates psi^(n+1) for the derivative
// too. The search starts at polyGammaOrderStarts[set] (2 and 5, so that the two sets certify at different
// orders: n = 2 puts the orders n-1, ..., n-4 of a cubic cofactor across psi^(0), lnGamma and the primitives
// below it) and takes the nearest value that keeps every order in range.
//
// NOT BOUND, so left inconclusive (the evaluator declines a non-integer order and nothing is certified):
//   - a parameter in an order of the answer alone: the integrand is defined at every real value of it, so a
//     check at integers only would sample less than its domain ((-1)^n*x^(n+1)/(n+1) + 0*Psi(n, x) for
//     cos(pi*n)*x^n is wrong off the integers);
//   - a composite order of the integrand (n + m, 2*n): only the order need be an integer, not each parameter,
//     so integer parameters again sample less than the domain ((1 - cos(pi*n)^2)*Psi(n + m, x + 10) is
//     nonzero at m = n = 1/2 but vanishes at every integer n);
//   - two or more order parameters: finitely many bound sets always lie on some relation among them (two
//     points on a line, three on a plane: Psi(m-1,x) + Psi(n-1,x) + Psi((5*m-1)/3,x) passed three
//     non-collinear sets for Psi(m,x) + Psi(n,x) + Psi(p,x) because 3p - 5m - 2 vanished on all three);
//   - a set where no value within polyGammaOrderSearch keeps every order in range (n and n+50 never both fit
//     in a range of width 49).
// (Two independent reviews of Ferratica-at9jm.3, and Codex on PR #385, found each of these.)
//
// SOUNDNESS. Before the binding, every pair with an order parameter in its integrand evaluated as undefined at
// every sample, so no certificate that existed changes. With one order parameter p whose orders are p + k, the
// integrand's domain is the integers p, and a bound set is a sample of D(answer) = integrand at a point of that
// domain where both sides are defined; the certificate still needs agreement to 1e-8 at five sample points of
// each of the two sets, in p and in the other (generic) parameters, as for every other parameter: an answer with
// psi^(n) in place of psi^(n-1) is refuted at the bound n as it would be at any other.

import (
	"math"
	"strings"

	"ferratica/ast"
)

const (
	polyGammaMinBoundOrder = -20
	polyGammaMaxBoundOrder = 29
	polyGammaOrderSearch   = 24 // values tried on each side of the start
	polyGammaOrderTol      = 1e-9
)

// polyGammaOrderStarts are the first values tried, one per parameter set.
var polyGammaOrderStarts = []int{2, 5}

// polyGammaOrders lists the orders of the two-argument Psi/PolyGamma calls of exprs that are free of the
// variable (an order in the variable is no order: cdEvalPolyGamma declines it).
func polyGammaOrders(variable string, exprs ...ast.Expr) []ast.Expr {
	var out []ast.Expr
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil && len(v.Args) == 2 {
				name := strings.ToLower(strings.TrimSpace(v.Callee.Name))
				if (name == "psi" || name == "polygamma") && !containsVariable(v.Args[0], variable) {
					out = append(out, v.Args[0])
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	for _, e := range exprs {
		if e != nil {
			walk(e)
		}
	}
	return out
}

// polyGammaOrdersInRange reports every order an integer in the bound range under env.
func polyGammaOrdersInRange(orders []ast.Expr, variable string, env map[string]complex128) bool {
	for _, o := range orders {
		v, err := cdEval(o, variable, env)
		if err != nil || math.Abs(imag(v.v)) > polyGammaOrderTol {
			return false
		}
		r := real(v.v)
		k := math.Round(r)
		if math.Abs(r-k) > polyGammaOrderTol || k < polyGammaMinBoundOrder || k > polyGammaMaxBoundOrder {
			return false
		}
	}
	return true
}

// polyGammaSingleOrderParam returns the one parameter p when every order of the integrand is an integer or
// p + k (k an integer), the domain the binding samples; ok=false for no order parameter, a composite order or
// two parameters (the file comment).
func polyGammaSingleOrderParam(variable string, integrandOrders []ast.Expr) (string, bool) {
	param := ""
	for _, o := range integrandOrders {
		// The order as a linear form (afLinearOf; the variable may not occur), then base + k with k its
		// constant part, which must be an integer; no bound on k here, the range check bounds the orders.
		order, ok := afLinearOf(o, func(name string) bool { return name == variable })
		if !ok || !order.constantPart().IsInt() {
			return "", false
		}
		base := order.sub(afLinearConstant(order.constantPart()))
		if base.isZero() {
			continue // an integer order
		}
		names := base.names()
		if len(names) != 1 || !base.equal(afLinearSymbol(names[0])) {
			return "", false // n + m, 2*n, n/2: composite
		}
		if param != "" && param != names[0] {
			return "", false // two order parameters
		}
		param = names[0]
	}
	return param, param != ""
}

// bindPolyGammaOrdersToIntegers returns the parameter sets with the order parameter of the integrand (exprs[0])
// bound by the rule of the file comment. The sets are not modified; a set with no admissible value, and every set
// of a pair the rule does not bind, is returned as it was.
func bindPolyGammaOrdersToIntegers(variable string, exprs []ast.Expr, sets []map[string]complex128) []map[string]complex128 {
	if len(exprs) == 0 || exprs[0] == nil {
		return sets
	}
	param, ok := polyGammaSingleOrderParam(variable, polyGammaOrders(variable, exprs[0]))
	if !ok {
		return sets
	}
	orders := polyGammaOrders(variable, exprs...)
	out := make([]map[string]complex128, len(sets))
	for k, set := range sets {
		out[k] = set
		start := polyGammaOrderStarts[k%len(polyGammaOrderStarts)]
		for step := 0; step <= 2*polyGammaOrderSearch; step++ {
			offset := (step + 1) / 2 // 0, +1, -1, +2, -2, ...
			if step%2 == 0 {
				offset = -offset
			}
			trial := make(map[string]complex128, len(set)+1)
			for name, value := range set {
				trial[name] = value
			}
			trial[param] = complex(float64(start+offset), 0)
			if polyGammaOrdersInRange(orders, variable, trial) {
				out[k] = trial
				break
			}
		}
	}
	return out
}
