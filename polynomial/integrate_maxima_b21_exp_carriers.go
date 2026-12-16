package polynomial

// Several exponential carriers that are integer powers of one exponential (RUBI batch 21, Maxima 2.2):
//
//	x*f^x/(a+b*f^(2*x)),   x/(1+2*e^x+e^(2*x)),   x^2/(a+b*f^(-c-d*x)+c*f^(c+d*x)).
//
// Every carrier is a function exp(L_k(x)) with L_k affine in x (f^w is exp(w*log f), the same reading
// carrierLambda uses). When some carrier E = exp(L_0) satisfies L_k = m_k*L_0 identically, with m_k a
// nonzero integer, then carrier_k = E^m_k as an identity of VALUES (exp(m L) = exp(L)^m, NIST Handbook
// 4.2.7 for integer m), so the integrand is a rational function of the single exponential E times a
// polynomial in x and the existing partial-fraction/polylogarithm ladder of integrate_exp_polylog.go
// applies unchanged (NIST 25.12.1, 25.12.2). Nothing here changes behaviour for integrands with one
// carrier: for them chooseBaseCarrier picks that carrier with multiplier 1, as before.

import (
	"sort"

	"ferratica/ast"
)

const epMaxCarrierMultiple = 8

// carrierArg returns the slope and intercept of L with carrier = exp(L(x)).
func (r *epReader) carrierArg(e ast.Expr) (epK, epK) {
	if name, c := epCallName(e); name == "exp" && len(c.Args) == 1 {
		s, b, ok := r.affine(c.Args[0])
		if !ok {
			epFail("carrier argument not affine")
		}
		return s, b
	}
	bn, ok := e.(*ast.BinaryExpr)
	if !ok || bn.Op != ast.BinaryPow {
		epFail("carrier shape")
	}
	if r.free(bn.Left) {
		s, b, okA := r.affine(bn.Right)
		if !okA {
			epFail("carrier exponent not affine")
		}
		lg := r.ctx.fromAST(ast.NewLog(cloneExprAST(bn.Left)))
		return r.ctx.epMul(s, lg), r.ctx.epMul(b, lg)
	}
	k := r.ctx.fromAST(bn.Right)
	s, b := r.carrierArg(bn.Left)
	return r.ctx.epMul(k, s), r.ctx.epMul(k, b)
}

// carrierM reports the multiplier m of a registered carrier node (carrier = E^m).
func (r *epReader) carrierM(e ast.Expr) (int, bool) {
	if r.mode != "exp" || r.carrierMult == nil {
		return 0, false
	}
	m, ok := r.carrierMult[sfbpKey(e)]
	return m, ok
}

func (r *epReader) isCarrierNode(e ast.Expr) bool {
	_, ok := r.carrierM(e)
	return ok
}

// chooseBaseCarrier fixes E and the multiplier of every carrier, or declines.
func (r *epReader) chooseBaseCarrier(carriers map[string]ast.Expr) {
	keys := make([]string, 0, len(carriers))
	for k := range carriers {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	type arg struct{ s, b epK }
	args := map[string]arg{}
	for _, k := range keys {
		s, b := r.carrierArg(carriers[k])
		if epIsZero(s) {
			epFail("constant exponent")
		}
		args[k] = arg{s, b}
	}
	bestKey, bestCost := "", -1
	var bestMult map[string]int
	for _, cand := range keys {
		mult, cost, ok := map[string]int{}, 0, true
		for _, k := range keys {
			q := r.ctx.epDiv(args[k].s, args[cand].s)
			rq, okq := epRatConst(q)
			if !okq || !rq.IsInt() || rq.Sign() == 0 || !rq.Num().IsInt64() {
				ok = false
				break
			}
			m := int(rq.Num().Int64())
			if m > epMaxCarrierMultiple || m < -epMaxCarrierMultiple || !epEqual(args[k].b, r.ctx.epMul(epIntK(int64(m)), args[cand].b)) {
				ok = false
				break
			}
			mult[k] = m
			if m < 0 {
				cost += -m + 1
			} else {
				cost += m
			}
		}
		if ok && (bestCost < 0 || cost < bestCost) {
			bestKey, bestCost, bestMult = cand, cost, mult
		}
	}
	if bestCost < 0 {
		epFail("exponential carriers are not integer powers of one exponential")
	}
	r.carrierKey = bestKey
	r.carrierMult = bestMult
	r.eAST = cloneExprAST(carriers[bestKey])
	r.lamX = args[bestKey].s
}
