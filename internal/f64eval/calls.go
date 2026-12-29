package f64eval

import (
	"fmt"
	"math"
	"strings"

	"ferratica/ast"
)

// multiKernel is a kernel of several arguments. elsewhere evaluates the same call through evalf.
type multiKernel func(args []float64, elsewhere evaluator) float64

func modKernel(args []float64, _ evaluator) float64 { return realMod(args[0], args[1]) }

// multiFunctions are the functions of several arguments, by lower-case name, each with the number of
// arguments and the kernel, nil for a function that only evalf's evaluator has. The names, the order of the arguments and the conventions are those of
// evalf: the elliptic integrals take the parameter m = k^2, and gammainc(s, z) is the upper incomplete
// gamma function.
var multiFunctions = map[string]struct {
	arity  int
	kernel multiKernel
}{
	"mod":               {2, modKernel},
	"ei":                {2, expIntegral}, // Ei(n, z) = E_n(z)
	"gamma":             {2, incompleteGamma},
	"gammainc":          {2, incompleteGamma},
	"psi":               {2, polygamma},
	"polygamma":         {2, polygamma},
	"zeta":              {2, hurwitzZeta},
	"polylog":           {2, polylog},
	"polylogarithm":     {2, polylog},
	"elliptic_f":        {2, ellipticF},
	"ellipticf":         {2, ellipticF},
	"elliptic_e":        {2, ellipticE},
	"elliptice":         {2, ellipticE},
	"omega":             {2, omegaRoot},
	"elliptic_pi":       {3, nil},
	"ellipticpi":        {3, nil},
	"hypergeometric1f1": {3, kummerM},
	"hyp1f1":            {3, kummerM},
	"kummerm":           {3, kummerM},
	"hypergeometric2f1": {4, gauss2F1},
	"hyp2f1":            {4, gauss2F1},
	"incompletebeta":    {3, incompleteBeta},
	"betainc":           {3, incompleteBeta},
	"beta_inc":          {3, incompleteBeta},
	"appellf1":          {6, appellF1},
	"besselj":           {2, besselJKernel},
	"bessel_j":          {2, besselJKernel},
	"bessely":           {2, besselYKernel},
	"bessel_y":          {2, besselYKernel},
	"besseli":           {2, besselIKernel},
	"bessel_i":          {2, besselIKernel},
	"besselk":           {2, besselKKernel},
	"bessel_k":          {2, besselKKernel},
}

// listFunctions take two lists of parameters and an argument: hypergeometric([a, ...], [b, ...], z).
var listFunctions = map[string]bool{"hypergeometricpfq": true, "hypergeometric": true}

// callN is one call of several arguments in a program.
type callN struct {
	arity     int
	kernel    multiKernel
	elsewhere evaluator
	// absoluteError is the error of a value next to a zero of the function, for rounding.go.
	absoluteError float64
}

// absoluteErrors are those of the functions that oscillate: their values next to a zero have no relative accuracy.
// It is above a tenth of the largest entry for J and Y of the table in accuracy.go.
var absoluteErrors = map[string]float64{"besselj": 2e-15, "bessel_j": 2e-15, "bessely": 2e-15, "bessel_y": 2e-15}

// value is NaN when an argument is not finite: a kernel only sees finite ones.
func (c *callN) value(args []float64) float64 {
	for _, a := range args {
		if !finite(a) {
			return math.NaN()
		}
	}
	return c.kernel(args, c.elsewhere)
}

// multiCall compiles a call of a function of several arguments. known is false when the name is none.
func (c *compiler) multiCall(n *ast.CallExpr) (known bool, err error) {
	name := n.Callee.Name
	lower := strings.ToLower(name)
	if zeroFunctions[lower] != nil {
		return true, c.besselZero(n, zeroFunctions[lower])
	}
	if listFunctions[lower] {
		return true, c.listCall(n)
	}
	fn, ok := multiFunctions[lower]
	if !ok {
		return false, nil
	}
	if len(n.Args) != fn.arity {
		return true, &UnsupportedError{fmt.Sprintf("%s takes %s here, got %d", name, arityText(lower, fn.arity), len(n.Args))}
	}
	// Gamma(s, z) and GAMMA(s, z) are the upper incomplete gamma function. The integrator reads
	// gamma(s, z) as the lower one, and evalf has no value for it.
	if lower == "gamma" && name != "Gamma" && name != "GAMMA" {
		return true, &UnsupportedError{fmt.Sprintf("%s(s, z) has no float64 evaluation: write GammaInc(s, z) for the upper incomplete gamma function", name)}
	}
	kernel := fn.kernel
	if kernel == nil {
		if !c.target.hasElsewhere() {
			return true, &UnsupportedError{fmt.Sprintf("the function %s has no float64 kernel", name)}
		}
		kernel = func(args []float64, elsewhere evaluator) float64 { return elsewhere(args) }
	}
	return true, c.emitCall(name, "", kernel, n.Args)
}

func arityText(lower string, arity int) string {
	if _, unary := realFunctions[lower]; unary {
		return fmt.Sprintf("one argument or %d", arity)
	}
	return fmt.Sprintf("%d arguments", arity)
}

// listCall compiles a generalized hypergeometric function: its parameters, upper and lower, and then its
// argument are the arguments of the call.
func (c *compiler) listCall(n *ast.CallExpr) error {
	name := n.Callee.Name
	var lists [2]*ast.CallExpr
	if len(n.Args) == 3 {
		for i := range lists {
			if l, ok := n.Args[i].(*ast.CallExpr); ok && ast.IsListCall(l) {
				lists[i] = l
			}
		}
	}
	if lists[0] == nil || lists[1] == nil {
		return &UnsupportedError{name + " takes two lists and an argument: " + name + "([a, ...], [b, ...], z)"}
	}
	args := append(append(append([]ast.Expr{}, lists[0].Args...), lists[1].Args...), n.Args[2])
	texts := make([]string, len(args))
	for i := range texts {
		texts[i] = fmt.Sprintf("q%d", i+1)
	}
	p := len(lists[0].Args)
	layout := fmt.Sprintf("[%s],[%s],%s", strings.Join(texts[:p], ","), strings.Join(texts[p:len(args)-1], ","), texts[len(args)-1])
	return c.emitCall(name, layout, generalizedPFQ(p), args)
}

// emitCall emits the arguments and the call.
func (c *compiler) emitCall(name, layout string, kernel multiKernel, args []ast.Expr) error {
	for _, a := range args {
		if err := c.compile(a); err != nil {
			return err
		}
	}
	c.target.callN(name, layout, kernel, len(args))
	return nil
}

func (c *realTarget) hasElsewhere() bool { return c.elsewhere != nil }

// callN emits the call, or folds it when the arguments are all constants.
func (c *realTarget) callN(name, layout string, kernel multiKernel, n int) {
	call := &callN{arity: n, kernel: kernel, elsewhere: elsewhereCall(c.elsewhere, name, layout, n),
		absoluteError: absoluteErrors[strings.ToLower(name)]}
	if values, ok := c.constants(n); ok {
		c.replace(n, call.value(values))
		return
	}
	c.depth -= n - 1
	c.p.code = append(c.p.code, instr{op: opCallN, arg: int32(len(c.p.calls))})
	c.p.calls = append(c.p.calls, call)
}

func (c *realTarget) constants(n int) ([]float64, bool) {
	if !c.constTail(n) {
		return nil, false
	}
	values := make([]float64, n)
	for i, in := range c.p.code[len(c.p.code)-n:] {
		values[i] = in.k
	}
	return values, true
}

func (c *realTarget) replace(n int, v float64) {
	c.depth -= n - 1
	c.p.code = append(c.p.code[:len(c.p.code)-n], instr{op: opConst, k: v})
}
