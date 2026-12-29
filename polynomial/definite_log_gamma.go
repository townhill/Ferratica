package polynomial

import (
	"math/big"

	"ferratica/ast"
)

// The integral of log(Gamma) over an interval of unit length (Raabe's formula):
//
//	int_c^(c+1) log(Gamma(u)) du = log(2*pi)/2 + c*log(c) - c,   c > 0,
//
// and log(2*pi)/2 for c = 0, the limit. It follows from (5.17.4) of the NIST Handbook,
//
//	log G(z+1) = z*log(2*pi)/2 - z*(z+1)/2 + z*log Gamma(z+1) - int_0^z log Gamma(t+1) dt,
//
// taken at z = c and z = c - 1 and subtracted, with G(z+1) = Gamma(z)*G(z) (5.17.1) and
// Gamma(c+1) = c*Gamma(c) (5.5.1). An interval of n unit lengths is the sum of n such integrals, and a
// linear argument k*x + m is the substitution u = k*x + m. For u > 0 the Gamma function is positive, so
// log(Gamma(u)) is real and is the function loggamma(u). At u = 0 the integrand is like -log(u), which is
// integrable.

// dtLogGammaMaxIntervals bounds the number of unit intervals that are added.
const dtLogGammaMaxIntervals = 64

// dtLogGammaArgument is u in log(gamma(u)) or loggamma(u).
func dtLogGammaArgument(e ast.Expr) (ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	switch ast.FunctionKey(call.Callee.Name, 1) {
	case "loggamma":
		return call.Args[0], true
	case "log":
		inner, ok := call.Args[0].(*ast.CallExpr)
		if ok && inner != nil && inner.Callee != nil && len(inner.Args) == 1 && ast.FunctionKey(inner.Callee.Name, 1) == "gamma" {
			return inner.Args[0], true
		}
	}
	return nil, false
}

func (r *dtReader) logGamma() *dtAnswer {
	v := r.v
	p := r.product(r.parsed)
	if !p.power.isZero() || len(p.rest) != 1 || !p.rest[0].exp.isOne() {
		return nil
	}
	argument, ok := dtLogGammaArgument(p.rest[0].base)
	if !ok {
		return nil
	}
	lo, hi, ok := r.finite()
	if !ok {
		return nil
	}
	coefficients, ok := v.polynomialIn(v.fromAST(argument), r.variable)
	if !ok || len(coefficients) != 2 {
		return nil
	}
	slope, shift := coefficients[1], coefficients[0]
	r.needReal(slope)
	r.needReal(shift)
	from := v.add(v.mul2(slope, lo), shift)
	to := v.add(v.mul2(slope, hi), shift)
	length, numeric := v.sub(to, from).rat()
	if !numeric || !length.IsInt() || length.Sign() == 0 || new(big.Rat).Abs(length).Cmp(big.NewRat(dtLogGammaMaxIntervals, 1)) > 0 {
		return nil
	}
	start := from
	if length.Sign() < 0 {
		start = to
	}
	count := new(big.Int).Abs(length.Num()).Int64()
	half := v.scale(v.logAtom(v.scale(dfPiForm, big.NewRat(2, 1))), dfHalfRat) // log(2*pi)/2
	sum := dfZeroForm
	improper := false
	for j := int64(0); j < count; j++ {
		sum = v.add(sum, half)
		u := v.add(start, dfIntForm(j))
		if j == 0 {
			if u.isZero() {
				improper = true
				continue
			}
			v.requirePositive(u) // and so every later u
		}
		sum = v.add(sum, v.mul2(u, v.log(u)), v.neg(u))
	}
	value := v.div(v.mul2(p.coefficient, sum), slope)
	if length.Sign() < 0 {
		value = v.neg(value)
	}
	return &dtAnswer{
		value: value, improper: improper, first: true, absolute: true,
		formula: "Raabe's formula, int_c^(c+1) log(Gamma(u)) du = log(2*pi)/2 + c*log(c) - c for c >= 0 (NIST Handbook 5.17.4 with 5.17.1), on each unit interval of u.",
	}
}
