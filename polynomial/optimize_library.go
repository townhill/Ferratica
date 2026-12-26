package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
	"ferratica/internal/interval"
)

// intervalLibrary gives the interval arithmetic of the numeric search (internal/interval) the special functions: the
// enclosures of package ball, by the table and with the conventions of the digits evaluator (answer_digits_calls.go), and the
// derivatives of the engine.
type intervalLibrary struct {
	constants map[string]interval.Interval
	slopes    map[string]ast.Expr
	points    map[string]libraryValue
}

type libraryValue struct {
	v    interval.Interval
	real bool
	ok   bool
}

func newIntervalLibrary() *intervalLibrary {
	return &intervalLibrary{map[string]interval.Interval{}, map[string]ast.Expr{}, map[string]libraryValue{}}
}

const (
	libraryPrecision = 80
	libraryWork      = 2000000
	libraryPoints    = 1 << 16 // the values that are kept
)

// flatFunction is the entry of the table for a call, nil when there is none.
func flatFunction(call *ast.CallExpr) digitsFunction {
	name := strings.ToLower(call.Callee.Name)
	if name == "gamma" && len(call.Args) == 2 && isUpperGammaSpelling(call.Callee.Name) {
		return ofTwo(ball.Ctx.GammaUpper)
	}
	if name == "hypergeometric" || name == "hypergeometricpfq" {
		if len(call.Args) != 3 {
			return nil
		}
		upper, isList := call.Args[0].(*ast.CallExpr)
		if !isList || !ast.IsListCall(upper) {
			return nil
		}
		p := len(upper.Args)
		return func(c ball.Ctx, a []ball.Complex) ball.Complex {
			return c.Hypergeometric(a[:p], a[p:len(a)-1], a[len(a)-1])
		}
	}
	if len(call.Args) < len(digitsFunctions) {
		return digitsFunctions[len(call.Args)][name]
	}
	return nil
}

// flatArguments are the arguments of a call, with the elements of a list in its place.
func flatArguments(call *ast.CallExpr) []ast.Expr {
	var out []ast.Expr
	for _, a := range call.Args {
		if l, ok := a.(*ast.CallExpr); ok && ast.IsListCall(l) {
			out = append(out, l.Args...)
			continue
		}
		out = append(out, a)
	}
	return out
}

// textFunctions have values at points only, from the digits evaluator.
var textFunctions = map[string]bool{
	"elliptic_f": true, "ellipticf": true, "elliptic_e": true, "elliptice": true, "elliptic_pi": true, "ellipticpi": true,
	"appellf1": true, "binomial": true, "atan2": true, "omega": true,
}

func (l *intervalLibrary) Knows(call *ast.CallExpr) bool {
	if _, _, inner, ok := cauchyCall(call); ok {
		call = inner
	}
	return flatFunction(call) != nil || textFunctions[strings.ToLower(call.Callee.Name)]
}

func (l *intervalLibrary) Values(call *ast.CallExpr, args []interval.Interval) (v interval.Interval, everywhere, ok bool) {
	key := ast.Format(call)
	wide := false
	for _, a := range args {
		if !a.Finite() {
			return interval.Whole, false, false
		}
		wide = wide || !a.IsPoint()
		key += "|" + big.NewFloat(a.Lo).Text('p', 0) + "," + big.NewFloat(a.Hi).Text('p', 0)
	}
	if known, seen := l.points[key]; seen {
		return known.v, known.real, known.ok
	}
	if len(l.points) >= libraryPoints {
		clear(l.points)
	}
	if order, i, inner, cauchy := cauchyCall(call); cauchy {
		v, ok = l.cauchyValues(inner, args, order, i)
		everywhere = ok
	} else if f := flatFunction(call); f != nil {
		v, everywhere, ok = l.ballValues(f, call, args)
	} else if !wide {
		v, everywhere, ok = textValues(call, args)
	} else {
		v, everywhere, ok = l.cornerValues(call, args)
	}
	if limits, known := boundedFunction(call); known && !(ok && v.IsEmpty()) {
		if ok {
			limits = interval.Meet(limits, v)
		}
		v, everywhere, ok = limits, true, true
	}
	l.points[key] = libraryValue{v, everywhere, ok}
	return v, everywhere, ok
}

func (l *intervalLibrary) ballValues(f digitsFunction, call *ast.CallExpr, args []interval.Interval) (v interval.Interval, everywhere, ok bool) {
	c := ball.NewCtx(libraryPrecision, libraryWork)
	balls := make([]ball.Complex, len(args))
	for i, a := range args {
		balls[i] = ball.FromReal(ball.Between(a.Lo, a.Hi))
	}
	value, ok := l.ballAt(c, f, call, balls)
	if !ok {
		return interval.Whole, false, false
	}
	if !value.IsReal() {
		if !value.Im.HasZero() {
			return interval.Empty, false, true
		}
		return interval.Whole, false, false
	}
	v, ok = realEnds(value.Re)
	return v, ok, ok
}

// ballAt evaluates a call with the given values for the symbols in it.
func (l *intervalLibrary) ballAt(c ball.Ctx, f digitsFunction, call *ast.CallExpr, moving []ball.Complex) (value ball.Complex, ok bool) {
	var balls []ball.Complex
	next := 0
	for _, a := range flatArguments(call) {
		if s, isSymbol := a.(*ast.Symbol); isSymbol && next < len(moving) && s.Name == interval.ArgumentName(next) {
			balls = append(balls, moving[next])
			next++
			continue
		}
		if q, rational := rationalConstant(a); rational {
			balls = append(balls, ball.FromReal(c.Rat(q)))
			continue
		}
		k, known := l.Constant(ast.Format(a))
		if !known {
			return value, false
		}
		balls = append(balls, ball.FromReal(ball.Between(k.Lo, k.Hi)))
	}
	stopped := ball.Catch(func() { value = f(c, balls) })
	return value, stopped == nil
}

func realEnds(a ball.Real) (interval.Interval, bool) {
	lo, hi, bounded := a.Ends()
	if !bounded {
		return interval.Whole, false
	}
	x, _ := lo.Float64()
	y, _ := hi.Float64()
	return interval.Interval{Lo: math.Nextafter(x, math.Inf(-1)), Hi: math.Nextafter(y, math.Inf(1))}, true
}

// ---- derivatives without a formula ----

// A derivative of order 1 or 2 by an argument for which there is no formula, such as that of zeta(s), is written as a call of
// "cauchy<order>_<argument>_<function>" with the arguments of the function.
//
// THE ENCLOSURE. Let |f| <= M on the disc of radius R + r around m, where [m - R, m + R] is the interval. By Cauchy's estimate
// |f^(k)| <= k! M/r^k on the interval. So the central differences with the step h
//
//	f'(m)  = (f(m+h) - f(m-h))/(2h)          within h^2 M/r^3,
//	f''(m) = (f(m+h) - 2 f(m) + f(m-h))/h^2  within 2 h^2 M/r^4
//
// (for h <= r/2 the constants are those of Taylor's formula with the disc of radius r around the points between), and on the
// interval the first and the second derivative differ from these by at most 2 R M/r^2 and 6 R M/r^3. An evaluation over a ball of complex numbers that
// does not stop at a branch cut or a pole is one of an analytic function.
const cauchyPrefix = "cauchy"

func cauchyCall(call *ast.CallExpr) (order, argument int, inner *ast.CallExpr, ok bool) {
	rest, ok := strings.CutPrefix(call.Callee.Name, cauchyPrefix)
	if !ok {
		return 0, 0, nil, false
	}
	parts := strings.SplitN(rest, "_", 3)
	if len(parts) != 3 {
		return 0, 0, nil, false
	}
	order, err1 := strconv.Atoi(parts[0])
	argument, err2 := strconv.Atoi(parts[1])
	return order, argument, &ast.CallExpr{Callee: &ast.Symbol{Name: parts[2]}, Args: call.Args}, err1 == nil && err2 == nil
}

func newCauchyCall(call *ast.CallExpr, order, argument int) (ast.Expr, bool) {
	name := strings.ToLower(call.Callee.Name)
	if flatFunction(call) == nil || strings.HasPrefix(name, cauchyPrefix) {
		return nil, false
	}
	return &ast.CallExpr{Callee: &ast.Symbol{Name: fmt.Sprintf("%s%d_%d_%s", cauchyPrefix, order, argument, call.Callee.Name)}, Args: call.Args}, true
}

func (l *intervalLibrary) cauchyValues(call *ast.CallExpr, args []interval.Interval, order, i int) (interval.Interval, bool) {
	const precision, step = 192, 40
	f := flatFunction(call)
	c := ball.NewCtx(precision, 4*libraryWork)
	at := func(x ball.Complex) (ball.Complex, bool) {
		balls := make([]ball.Complex, len(args))
		for j, a := range args {
			balls[j] = ball.FromReal(ball.Between(a.Lo, a.Hi))
		}
		balls[i] = x
		return l.ballAt(c, f, call, balls)
	}
	m := args[i].Mid()
	width := math.Max(args[i].Hi-m, m-args[i].Lo)
	for radius := math.Max(0.25, 2*width); radius > 1e-6 && radius > width/64; radius /= 4 {
		size := ball.Between(-(width+radius)*1.01, (width+radius)*1.01)
		around := ball.Complex{Re: ball.Between(m-(width+radius)*1.01, m+(width+radius)*1.01), Im: size}
		disc, ok := at(around)
		if !ok {
			continue
		}
		most, ok := realEnds(c.Abs(disc))
		if !ok {
			continue
		}
		bound := most.Hi
		h := math.Ldexp(1, -step)
		hBall := ball.FromReal(ball.Float(h))
		mBall := ball.FromReal(ball.Float(m))
		up, ok1 := at(c.Add(mBall, hBall))
		down, ok2 := at(c.Sub(mBall, hBall))
		middle, ok3 := at(mBall)
		if !ok1 || !ok2 || !ok3 || !up.IsReal() || !down.IsReal() || !middle.IsReal() {
			return interval.Whole, false
		}
		var difference ball.Complex
		var slack float64
		if order == 1 {
			difference = c.Div(c.Sub(up, down), c.Mul(ball.FromInt(2), hBall))
			slack = bound * (h*h/(radius*radius*radius) + 2*width/(radius*radius))
		} else {
			difference = c.Div(c.Sub(c.Add(up, down), c.Mul(ball.FromInt(2), middle)), c.Mul(hBall, hBall))
			slack = bound * (2*h*h/(radius*radius*radius*radius) + 6*width/(radius*radius*radius))
		}
		v, ok := realEnds(difference.Re)
		if !ok || math.IsNaN(slack) || math.IsInf(slack, 0) {
			continue
		}
		slack *= 1 + 0x1p-40
		return interval.Add(v, interval.Interval{Lo: -slack, Hi: slack}), true
	}
	return interval.Whole, false
}

// ---- monotone functions of several arguments ----

// cornerValues encloses a function that is monotone in each argument by its values at two corners of the box.
//
// For the elliptic integrals and an amplitude phi >= 0 the integrands (1 - n sin^2)^(-1) (1 - m sin^2)^(-1/2) of F and Pi increase
// with m and n, and that of E, (1 - m sin^2)^(1/2), decreases with m; they are odd in phi. AppellF1(a, b, c, a+1, x, y) is
// a times the integral of t^(a-1) (1 - x t)^(-b) (1 - y t)^(-c) over 0 < t < 1 (NIST Handbook 16.15.1): for a > 0 and x, y < 1
// it is monotone in x with the sign of b, and in y with that of c.
func (l *intervalLibrary) cornerValues(call *ast.CallExpr, args []interval.Interval) (v interval.Interval, everywhere, ok bool) {
	values := make([]interval.Interval, 0, len(call.Args))
	place := make([]int, len(call.Args)) // the moving argument that an argument is, or -1
	next := 0
	for i, a := range flatArguments(call) {
		if i >= len(place) {
			return interval.Whole, false, false
		}
		place[i] = -1
		if s, isSymbol := a.(*ast.Symbol); isSymbol && next < len(args) && s.Name == interval.ArgumentName(next) {
			values, place[i] = append(values, args[next]), next
			next++
			continue
		}
		k, known := l.Constant(ast.Format(a))
		if !known {
			return interval.Whole, false, false
		}
		values = append(values, k)
	}
	corner := func(upper []bool) (interval.Interval, bool) {
		point := make([]interval.Interval, len(args))
		for i, k := range place {
			if k < 0 {
				continue
			}
			x := values[i].Lo
			if upper[i] {
				x = values[i].Hi
			}
			point[k] = interval.Point(x)
		}
		w, everywhere, ok := textValues(call, point)
		return w, everywhere && ok
	}
	between := func(low, high []bool) (interval.Interval, bool, bool) {
		a, ok1 := corner(low)
		b, ok2 := corner(high)
		if !ok1 || !ok2 {
			return interval.Whole, false, false
		}
		return interval.Interval{Lo: a.Lo, Hi: b.Hi}, true, true
	}
	name := strings.ReplaceAll(strings.ToLower(call.Callee.Name), "_", "")
	switch {
	case (name == "ellipticf" || name == "elliptice") && len(values) == 2 || name == "ellipticpi" && len(values) == 3:
		phi := values[len(values)-2]
		// The integrands are real and finite when they are at the largest parameters and amplitude.
		largest := values[len(values)-1].Hi
		if name == "ellipticpi" {
			largest = math.Max(largest, values[0].Hi)
		}
		if largest >= 1 {
			size := math.Max(math.Abs(phi.Lo), math.Abs(phi.Hi))
			if size >= math.Pi/2 {
				return interval.Whole, false, false
			}
			if s := math.Sin(size); largest*s*s > 1-1e-9 {
				return interval.Whole, false, false
			}
		}
		grows := name != "elliptice" // with the parameters, for phi > 0
		low, high := make([]bool, len(values)), make([]bool, len(values))
		for i := range values {
			if i == len(values)-2 {
				high[i] = true
				continue
			}
			low[i] = (phi.Lo >= 0) != grows
			high[i] = (phi.Hi >= 0) == grows
		}
		return between(low, high)
	case name == "appellf1" && len(values) == 6:
		if place[0] >= 0 || place[1] >= 0 || place[2] >= 0 || place[3] >= 0 || values[0].Lo <= 0 || values[4].Hi >= 1 || values[5].Hi >= 1 {
			break
		}
		low, high := make([]bool, 6), make([]bool, 6)
		for i := 4; i < 6; i++ {
			b := values[i-3]
			if b.Lo < 0 && b.Hi > 0 {
				return interval.Whole, false, false
			}
			low[i], high[i] = b.Hi <= 0, b.Lo >= 0
		}
		return between(low, high)
	}
	return interval.Whole, false, false
}

// boundedFunction gives limits for a function that is real for every real argument and bounded.
//
// |J_n(x)| <= 1 for real x and a whole number n (NIST Handbook 10.14.1, with J_(-n) = (-1)^n*J_n, 10.4.1). Si, S and C are integrals
// from 0 of a function whose waves have falling areas, so that they are largest at the end of the first wave: Si(pi) =
// 1.8519..., S(sqrt(2)) = 0.7139..., C(1) = 0.7798....
func boundedFunction(call *ast.CallExpr) (interval.Interval, bool) {
	name := strings.ToLower(call.Callee.Name)
	switch {
	case name == "besselj" && len(call.Args) == 2:
		order, rational := rationalConstant(call.Args[0])
		return interval.Interval{Lo: -1, Hi: 1}, rational && order.IsInt()
	case (name == "fresnels" || name == "fresnelc") && len(call.Args) == 1:
		return interval.Interval{Lo: -1, Hi: 1}, true
	case name == "si" && len(call.Args) == 1:
		return interval.Interval{Lo: -1.86, Hi: 1.86}, true
	}
	return interval.Whole, false
}

// textValues is the value at a point.
func textValues(call *ast.CallExpr, args []interval.Interval) (v interval.Interval, everywhere, ok bool) {
	var e ast.Expr = call
	for i, a := range args {
		q := new(big.Rat).SetFloat64(a.Lo)
		if q == nil {
			return interval.Whole, false, false
		}
		e = substituteSymbolAST(e, interval.ArgumentName(i), ast.NewNumberLiteral(q))
	}
	ev, err := NewDigitsEvaluator(ast.Format(e), "")
	if err != nil {
		return interval.Whole, false, false
	}
	const digits = 20
	value := ev.Eval(nil, digits)
	if value.Kind != ValueFound || value.Digits < 17 && value.Re != "0.0" {
		return interval.Whole, false, false
	}
	if im := strings.TrimLeft(value.Im, "+-0."); im != "" {
		return interval.Empty, false, true
	}
	f, _, err := big.ParseFloat(value.Re, 10, 100, big.ToNearestEven)
	if err != nil {
		return interval.Whole, false, false
	}
	x, _ := f.Float64()
	slack := math.Abs(x)*0x1p-50 + math.SmallestNonzeroFloat64
	return interval.Interval{Lo: x - slack, Hi: x + slack}, true, true
}

// Derivative is that of a call by its argument i.
func (l *intervalLibrary) Derivative(call *ast.CallExpr, i int) (ast.Expr, bool) {
	return l.slope("1", call, interval.ArgumentName(i), func() (ast.Expr, bool) { return newCauchyCall(call, 1, i) })
}

func (l *intervalLibrary) SecondDerivative(call *ast.CallExpr, i, j int) (ast.Expr, bool) {
	first, ok := l.Derivative(call, i)
	if !ok {
		return nil, false
	}
	return l.slope("2"+interval.ArgumentName(i)+ast.Format(call), first, interval.ArgumentName(j), func() (ast.Expr, bool) {
		if i != j {
			return nil, false
		}
		return newCauchyCall(call, 2, i)
	})
}

// slope differentiates e by a symbol, with otherwise where there is no formula.
func (l *intervalLibrary) slope(tag string, e ast.Expr, name string, otherwise func() (ast.Expr, bool)) (ast.Expr, bool) {
	key := tag + name + "|" + ast.Format(e)
	if d, seen := l.slopes[key]; seen {
		return d, d != nil
	}
	text := ""
	if call, ok := e.(*ast.CallExpr); ok {
		text = librarySlope(call, name)
	}
	if text == "" {
		text, _ = DiffExprString(ast.Format(e), name)
	}
	var out ast.Expr
	if text != "" {
		if d, err := parseStandaloneExpr(text); err == nil && l.readable(d) {
			out = d
		}
	}
	if out == nil {
		out, _ = otherwise()
	}
	l.slopes[key] = out
	return out, out != nil
}

// readable reports that the numeric search can evaluate e in the symbols of a call.
func (l *intervalLibrary) readable(e ast.Expr) bool {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	var vars []string
	for name := range names {
		if strings.HasPrefix(name, "t") {
			vars = append(vars, name)
		}
	}
	_, err := interval.Compile([]ast.Expr{e}, vars, nameCheck{l})
	return err == nil
}

// nameCheck is the library without derivatives.
type nameCheck struct{ *intervalLibrary }

func (nameCheck) Derivative(*ast.CallExpr, int) (ast.Expr, bool)            { return nil, false }
func (nameCheck) SecondDerivative(*ast.CallExpr, int, int) (ast.Expr, bool) { return nil, false }

// librarySlope is the derivative of a call by an argument that is the symbol name, for functions that DiffExprString declines:
// "" when there is none here. The formulas are those of the DLMF: 5.2.2 (log Gamma), 25.12.2 (Li_2), 4.13.4 (Lambert W),
// 8.19.13 (E_n), 25.11.17 (zeta(s, a)), 16.3.1 (pFq), 19.4.5-6 (F and E by the parameter m = k^2).
func librarySlope(call *ast.CallExpr, name string) string {
	function := strings.ToLower(call.Callee.Name)
	args := flatArguments(call)
	texts := make([]string, len(args))
	last := true // the symbol is the last argument, and stands nowhere else
	for i, a := range args {
		texts[i] = "(" + ast.Format(a) + ")"
		last = last && (i == len(args)-1) == containsVariable(a, name)
	}
	if !last || !slices.Contains(texts, "("+name+")") {
		return ""
	}
	x := texts[len(texts)-1]
	switch {
	case len(args) == 1:
		switch function {
		case "loggamma", "lngamma":
			return "digamma(" + x + ")"
		case "dilog", "li2", "li_2", "dilogarithm":
			return "-log(1-" + x + ")/" + x
		case "lambertw", "lambert_w", "productlog":
			w := "LambertW(" + x + ")"
			return "exp(-" + w + ")/(1+" + w + ")"
		}
	case function == "ei":
		return "-Ei(" + texts[0] + "-1," + x + ")"
	case function == "zeta":
		return "-" + texts[0] + "*zeta(" + texts[0] + "+1," + x + ")"
	case function == "elliptic_f" || function == "ellipticf":
		phi, m := texts[0], x
		return fmt.Sprintf("EllipticE(%[1]s,%[2]s)/(2*%[2]s*(1-%[2]s))-EllipticF(%[1]s,%[2]s)/(2*%[2]s)-sin(2*%[1]s)/(4*(1-%[2]s)*sqrt(1-%[2]s*sin(%[1]s)^2))", phi, m)
	case function == "elliptic_e" || function == "elliptice":
		return fmt.Sprintf("(EllipticE(%[1]s,%[2]s)-EllipticF(%[1]s,%[2]s))/(2*%[2]s)", texts[0], x)
	case (function == "hypergeometric" || function == "hypergeometricpfq") && len(call.Args) == 3:
		upper, isList := call.Args[0].(*ast.CallExpr)
		if !isList {
			return ""
		}
		p := len(upper.Args)
		factor, raised := "1", make([]string, len(texts)-1)
		for i, t := range texts[:len(texts)-1] {
			raised[i] = t + "+1"
			if i < p {
				factor += "*" + t
			} else {
				factor += "/" + t
			}
		}
		return fmt.Sprintf("%s*%s([%s],[%s],%s)", factor, call.Callee.Name, strings.Join(raised[:p], ","), strings.Join(raised[p:], ","), x)
	}
	return ""
}

// Constant is the value of a constant expression.
func (l *intervalLibrary) Constant(name string) (interval.Interval, bool) {
	if v, seen := l.constants[name]; seen {
		return v, !v.IsEmpty()
	}
	l.constants[name] = interval.Empty
	if parsed, err := parseStandaloneExpr(name); err != nil || standaloneExprHasFreeSymbols(parsed) {
		return interval.Empty, false
	}
	x, ok := optimizeNumber(name)
	if !ok || math.IsInf(x, 0) {
		return interval.Empty, false
	}
	slack := math.Abs(x) * 0x1p-50
	l.constants[name] = interval.Interval{Lo: x - slack, Hi: x + slack}
	return l.constants[name], true
}
