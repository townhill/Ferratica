package f64eval

import "math"

// unitRoundoff is the largest relative error of one rounding to float64.
const unitRoundoff = 0x1p-53

// Relative errors taken for a kernel at an exact argument: that of Go's elementary functions, and that of
// the special functions, above the largest entry of the table in accuracy.go.
const (
	elementaryKernelError = 4 * unitRoundoff
	specialKernelError    = 1e-12
)

// elementaryKernels are the functions of realFunctions with the error elementaryKernelError.
var elementaryKernels = map[string]bool{
	"sqrt": true, "exp": true, "log": true, "ln": true, "sin": true, "cos": true, "tan": true, "sec": true,
	"csc": true, "cot": true, "sinh": true, "cosh": true, "tanh": true, "sech": true, "csch": true, "coth": true,
	"asin": true, "arcsin": true, "acos": true, "arccos": true, "atan": true, "arctan": true, "asinh": true,
	"arcsinh": true, "acosh": true, "arccosh": true, "atanh": true, "arctanh": true, "acoth": true,
	"arccoth": true, "asech": true, "arcsech": true, "acsch": true, "arccsch": true, "cbrt": true, "acot": true,
	"arccot": true, "asec": true, "arcsec": true, "acsc": true, "arccsc": true, "erf": true, "erfc": true,
	"abs": true, "modulus": true, "sign": true, "sgn": true, "floor": true, "ceil": true, "ceiling": true,
	"heaviside": true, "round": true, "trunc": true, "frac": true,
}

// EvalWithError is Eval together with a bound of its rounding error, by a running error analysis: each
// instruction adds the error of its own rounding to what the errors of its operands become. errs holds a
// bound of the error of each argument, 0 for an exact one.
//
// The bound is to first order in the rounding errors, and the change of a function over the error of its
// argument is measured at one neighbouring argument. It is an estimate meant to be on the safe side, not an
// enclosure. The bound is +Inf where the errors reach a singular point, and which case of a function
// by cases applies is taken as decided.
func (p *Program) EvalWithError(args, errs []float64) (value, bound float64) {
	type entry struct{ v, e float64 }
	st := make([]entry, 0, len(p.stack))
	pop := func() entry {
		top := st[len(st)-1]
		st = st[:len(st)-1]
		return top
	}
	for i := range p.code {
		in := &p.code[i]
		switch in.op {
		case opConst:
			e := 0.0
			if in.k != math.Trunc(in.k) || math.Abs(in.k) > 1<<53 {
				e = 2 * unitRoundoff * math.Abs(in.k)
			}
			st = append(st, entry{in.k, e})
		case opVar:
			st = append(st, entry{args[in.arg], errs[in.arg]})
		case opNeg:
			st[len(st)-1].v = -st[len(st)-1].v
		case opCall:
			a := pop()
			v := p.funcs[in.arg](a.v)
			e := p.funcErrors[in.arg] * math.Abs(v)
			if a.e > 0 {
				e += changeOver(v, p.funcs[in.arg](a.v+a.e), p.funcs[in.arg](a.v-a.e))
			}
			st = append(st, entry{v, e})
		case opCallN:
			call := p.calls[in.arg]
			at := len(st) - call.arity
			values := make([]float64, call.arity)
			for j, a := range st[at:] {
				values[j] = a.v
			}
			v := call.value(values)
			e := math.Max(specialKernelError*math.Abs(v), call.absoluteError)
			for j, a := range st[at:] {
				if a.e > 0 {
					values[j] = a.v + a.e
					up := call.value(values)
					e += changeOver(v, up, up)
					values[j] = a.v
				}
			}
			st = append(st[:at], entry{v, e})
		case opSelect:
			rest, condition, first := pop(), pop(), pop()
			out := entry{selectCase(first.v, condition.v, rest.v), first.e}
			if condition.v == 0 {
				out.e = rest.e
			}
			st = append(st, out)
		default:
			b, a := pop(), pop()
			v := applyBinary(in.op, a.v, b.v)
			st = append(st, entry{v, binaryError(in.op, a.v, a.e, b.v, b.e, v)})
		}
	}
	return st[0].v, st[0].e
}

// changeOver is the larger change from v to one of two neighbouring values, of which one may not exist.
func changeOver(v, up, down float64) float64 {
	switch {
	case math.IsNaN(up) && math.IsNaN(down):
		return math.Inf(1)
	case math.IsNaN(up):
		return math.Abs(down - v)
	case math.IsNaN(down):
		return math.Abs(up - v)
	}
	return math.Max(math.Abs(up-v), math.Abs(down-v))
}

// binaryError bounds the error of v = a op b for operands with the errors ea and eb.
func binaryError(op opcode, a, ea, b, eb, v float64) float64 {
	rounding := unitRoundoff * math.Abs(v)
	switch op {
	case opAdd, opSub:
		return ea + eb + rounding
	case opMul:
		return math.Abs(a)*eb + math.Abs(b)*ea + ea*eb + rounding
	case opDiv:
		if eb >= math.Abs(b) {
			return math.Inf(1)
		}
		return (ea+math.Abs(v)*eb)/(math.Abs(b)-eb) + rounding
	case opPow:
		e := 4 * rounding
		if a == 0 {
			if ea == 0 {
				return e
			}
			return e + realPow(ea, b)
		}
		e += math.Abs(v*b/a) * ea
		if eb > 0 {
			e += math.Abs(v*realLog(math.Abs(a))) * eb
		}
		return e
	case opMax, opMin:
		return math.Max(ea, eb)
	}
	return 0 // a truth value
}

// CallsOfSeveralArguments counts the calls of functions of several arguments, which are the slow ones.
func (p *Program) CallsOfSeveralArguments() int { return len(p.calls) }
