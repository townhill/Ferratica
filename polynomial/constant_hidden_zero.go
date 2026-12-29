package polynomial

// Numeric constants that are 0 only by an identity (Ferratica-k0sqv): log(2)-log(4)/2, sqrt(3+2*sqrt(2))-1-sqrt(2),
// atan(1)-pi/4. dependent_numeric_constants.go relates the logarithms and square roots of an integrand; this file reads
// what that leaves, in the poles a route is about to separate (constantIsDistinctFromZero) and in the denominators of an
// answer (answerDividesByHiddenZero).

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

const (
	// constantZeroBits: a constant counts as 0 when it lies this many bits below its smallest term, of the 256 the
	// evaluator carries (its rounding is near 2^-250).
	constantZeroBits = 200
	// constantMaxCancellationBits bounds how small the difference of two unequal constants may become by the size of its
	// own numbers and arguments (cancellationBits): 1-tanh(100) is 2^-288 and sin(10^(-50))-10^(-50) is 2^-334 of its
	// terms, and neither is 0. Above the bound a small value says nothing.
	constantMaxCancellationBits = 128
	// floatZeroShare of the rounding scale is 0 for a difference that only float64 can evaluate.
	floatZeroShare = 1e-12
)

// readsAsConstant reports the symbols pi, e, i and I, which FieldBuilder.buildSymbol reads as numbers.
func readsAsConstant(name string) bool {
	switch name {
	case "pi", "e", "i", "I":
		return true
	}
	return false
}

// independentSymbols renames E, Pi and PI, which are free symbols for FieldBuilder.buildSymbol. The evaluators look names up
// in lower case and would read them as Euler's number and pi. The new names contain a NUL, so no request can contain them.
func independentSymbols(e ast.Expr) ast.Expr {
	names := map[string]bool{}
	collectFreeSymbols(e, names)
	for name := range names {
		if renamed, ok := builderFreeSymbolName(name); ok {
			e = substituteSymbolAST(e, name, &ast.Symbol{Name: renamed})
		}
	}
	return e
}

// builderFreeSymbolName is the name independentSymbols gives name, when name is a spelling of pi or e (E, Pi, PI) that
// FieldBuilder.buildSymbol reads as a free symbol and the evaluators would read as the constant.
func builderFreeSymbolName(name string) (string, bool) {
	if lower := strings.ToLower(name); readsAsConstant(lower) && !readsAsConstant(name) {
		return fmt.Sprintf("\x00%x", name), true
	}
	return "", false
}

// exactConstants binds pi, e and i, unless they are parameters, at the precision of the 256-bit evaluator, which of
// itself knows pi and e to float64 precision and i not at all.
func exactConstants(params []string) map[string]rsBigDual {
	imaginaryUnit := rsBigDualConst(rsBigComplex{rsBFloat(), rsBFloat().SetInt64(1)})
	out := map[string]rsBigDual{"pi": rsBigDualConst(rsBigAdd(rsBigHalfPi(), rsBigHalfPi())), "i": imaginaryUnit}
	if euler, ok := new(rsBigEnv).bigExp(rsBigOne()); ok {
		out["e"] = rsBigDualConst(euler)
	}
	for _, p := range params {
		if readsAsConstant(p) {
			delete(out, strings.ToLower(p))
		}
	}
	out[imaginaryUnitSymbol] = imaginaryUnit
	return out
}

// constantZeroVerdict decides whether e, with its free symbols generic, is 0. Zero is numerical evidence at 200 of 256
// bits, never a certificate: it makes a route decline or withholds an answer. Undecided is no evidence either way.
func constantZeroVerdict(e ast.Expr, params []string) afZeroVerdict {
	e = evaluableConstantForm(independentSymbols(e))
	if afNodeCount(e) > afMaxScaleNodes {
		return afUndecided
	}
	constants := exactConstants(params)
	names := collectFreeParams(e, "\x00")
	for _, p := range params { // a parameter called e or i, which collectFreeParams leaves out
		if _, constant := constants[strings.ToLower(p)]; !constant && exprContainsSymbol(e, p) && !containsString(names, p) {
			names = append(names, p)
		}
	}
	return zeroVerdictAt(e, afGenericPoints(names), params)
}

// zeroVerdictAt is constantZeroVerdict at the given points, for an e in evaluableConstantForm.
func zeroVerdictAt(e ast.Expr, points []map[string]complex128, params []string) afZeroVerdict {
	constants := exactConstants(params)
	zeros, nonzeros := 0, 0
	for _, point := range points {
		newEnv := func() (*rsBigEnv, bool) {
			env, ok := newRsBigEnv(point)
			if ok {
				for name, value := range constants {
					env.syms[name] = value
				}
			}
			return env, ok
		}
		verdict := afSampleIn(e, newEnv)
		if verdict == afSampleZero {
			verdict = fullPrecisionSample(e, newEnv)
		}
		switch verdict {
		case afSampleNonzero:
			nonzeros++
		case afSampleZero:
			zeros++
		}
	}
	switch {
	case zeros >= afMinUsableSamples && nonzeros == 0:
		return afZero
	case nonzeros >= afMinUsableSamples && zeros == 0:
		return afNonzero
	}
	return afUndecided
}

// fullPrecisionSample resolves a value that afSampleIn calls 0 at 120 bits. It is 0 when it lies constantZeroBits below
// its smallest term and the numbers in e are too small to explain that, and nonzero above that line. A value lifted from
// float64 decides nothing: 1-erf(10) is exactly 0 there.
func fullPrecisionSample(e ast.Expr, newEnv func() (*rsBigEnv, bool)) (verdict afSampleVerdict) {
	defer func() {
		if r := recover(); r != nil { // big.Float panics on Inf - Inf and 0*Inf
			verdict = afSampleUnknown
		}
	}()
	env, ok := newEnv()
	if !ok {
		return afSampleUnknown
	}
	env.extended = true
	value, ok := env.evalTop(e)
	if !ok || env.liftSeq > 0 {
		return afSampleUnknown
	}
	scale, ok := afScaleOf(env, e)
	if !ok {
		return afSampleUnknown
	}
	if scale.low != nil && rsBigAbs(value.v).Cmp(rsBFloat().SetMantExp(scale.low, -constantZeroBits)) > 0 {
		return afSampleNonzero
	}
	if bits, ok := cancellationBits(env, e); ok && bits <= constantMaxCancellationBits {
		return afSampleZero
	}
	return afSampleUnknown
}

// cancellationBits bounds, in bits and generously, what the sizes in e can contribute to a small difference: the height of
// every number and the magnitude of every base, times the exponent it is raised to (sin(pi^(-100))-pi^(-100)); the
// magnitude of the argument of a function; and 3 bits for every unit of the argument of a transcendental one (1-tanh(u)
// is about exp(-2u)).
func cancellationBits(env *rsBigEnv, e ast.Expr) (float64, bool) {
	size := func(e ast.Expr) (value, magnitude float64, ok bool) {
		v, ok := env.eval(e)
		if !ok {
			return 0, 0, false
		}
		c, ok := v.v.c128()
		return math.Hypot(real(c), imag(c)), math.Abs(binaryLogarithm(rsBigAbs(v.v))), ok
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 0, false
		}
		return binaryLogarithm(rsBFloat().SetInt(new(big.Int).Abs(n.Value.Num()))) + binaryLogarithm(rsBFloat().SetInt(n.Value.Denom())), true
	case *ast.Symbol:
		return 0, true
	case *ast.UnaryExpr:
		return cancellationBits(env, n.Expr)
	case *ast.BinaryExpr:
		left, okL := cancellationBits(env, n.Left)
		right, okR := cancellationBits(env, n.Right)
		if n.Op != ast.BinaryPow || !okL || !okR {
			return left + right, okL && okR
		}
		power, _, okP := size(n.Right)
		_, magnitude, okM := size(n.Left)
		if _, literal := extractSimpleRationalLiteral(n.Right); !literal {
			right += 3 * power
		}
		return math.Max(left, magnitude)*math.Max(power, 1) + right, okP && okM
	case *ast.CallExpr:
		total := 0.0
		algebraic := false
		if n.Callee != nil {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt", "log", "ln", "abs":
				algebraic = true
			}
		}
		for _, a := range n.Args {
			bits, ok := cancellationBits(env, a)
			argument, magnitude, okA := size(a)
			if !ok || !okA {
				return 0, false
			}
			total += bits + magnitude
			if !algebraic {
				total += 3 * argument
			}
		}
		return total, true
	}
	return 0, false
}

// binaryLogarithm is log2 of v > 0, and 0 for v = 0, whose size says nothing.
func binaryLogarithm(v *big.Float) float64 {
	if v.Sign() <= 0 || v.IsInf() {
		return 0
	}
	mantissa := new(big.Float)
	exponent := v.MantExp(mantissa)
	m, _ := mantissa.Float64()
	return math.Log2(m) + float64(exponent)
}

// imaginaryUnitSymbol is i in evaluableConstantForm, a name no request can contain.
const imaginaryUnitSymbol = "\x00i"

// evaluableConstantForm writes what the 256-bit zero test cannot read otherwise: a complex literal as a+b*i;
// atan(u) = (log(1+i*u)-log(1-i*u))/(2*i) instead of lifting it from float64, which is (i/2)*ln((i+u)/(i-u)) (NIST Handbook
// 4.23.26, the principal value on the cut plane) with the logarithm of the quotient split: off the real axis 0, 1+i*u and
// 2 are the corners of a triangle, and the two arguments are its angles at 0 and 2, whose sum is below pi; and the values
// of asin and acos at 1 and -1, where their derivative is infinite.
func evaluableConstantForm(e ast.Expr) ast.Expr {
	unit := &ast.Symbol{Name: imaginaryUnitSymbol}
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		if n.Real == nil || n.Imag == nil || n.Real.IsInf() || n.Imag.IsInf() {
			return e
		}
		re, _ := n.Real.Rat(nil)
		im, _ := n.Imag.Rat(nil)
		turned := ast.Expr(unit)
		if im.Cmp(big.NewRat(1, 1)) != 0 {
			turned = ast.NewMul(ast.NewNumberLiteral(im), unit)
		}
		if re.Sign() == 0 {
			return turned
		}
		return ast.NewAdd(ast.NewNumberLiteral(re), turned)
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: evaluableConstantForm(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: evaluableConstantForm(n.Left), Right: evaluableConstantForm(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = evaluableConstantForm(a)
		}
		if n.Callee == nil || len(args) != 1 {
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		number := func(v int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(v, 1)) }
		quarterTurns := func(v int64) ast.Expr {
			return ast.NewMul(ast.NewNumberLiteral(big.NewRat(v, 2)), &ast.Symbol{Name: "pi"})
		}
		switch strings.ToLower(n.Callee.Name) {
		case "atan", "arctan":
			turned := ast.NewMul(unit, args[0])
			return ast.NewDiv(ast.NewSub(ast.NewCall("log", ast.NewAdd(number(1), turned)), ast.NewCall("log", ast.NewSub(number(1), turned))),
				ast.NewMul(number(2), unit))
		case "asin", "arcsin":
			if q, ok := modestRationalConstant(args[0]); ok && q.IsInt() && q.Num().CmpAbs(big.NewInt(1)) == 0 {
				return quarterTurns(int64(q.Sign()))
			}
		case "acos", "arccos":
			if q, ok := modestRationalConstant(args[0]); ok && q.IsInt() && q.Num().CmpAbs(big.NewInt(1)) == 0 {
				return quarterTurns(int64(1 - q.Sign()))
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// constantIsDistinctFromZero reports whether the difference e of two poles, written differently, counts as nonzero: the
// 256-bit verdict, else float64 for a function the former cannot evaluate, else the exact zero test, which comes last
// because it reads sqrt(8) and sqrt(2) as independent. Two constants that nothing can evaluate, f(1) and f(2), are
// distinct unless that test proves them equal.
func constantIsDistinctFromZero(e ast.Expr, params []string) bool {
	switch constantZeroVerdict(e, params) {
	case afNonzero:
		return true
	case afZero:
		return false
	}
	near, away := 0, 0
	sampled := independentSymbols(e)
	for _, point := range afGenericPoints(collectFreeParams(sampled, "\x00")) {
		v, okV := constantNumericValue(sampled, point)
		scale, okS := constantErrorScale(sampled, point)
		switch {
		case !okV || !okS:
		case cmplx.Abs(v) <= floatZeroShare*scale:
			near++
		default:
			away++
		}
	}
	if near+away >= afMinUsableSamples {
		return away > 0
	}
	status, _ := certifyConstantDifference(e, ast.NewNumberLiteral(new(big.Rat)))
	return status != ZeroInFieldZero
}

const (
	// hiddenZeroMaxNodes bounds a denominator the zero test reads, and hiddenZeroTotalNodes all of those of one answer.
	// They decide which denominators get the check, never a verdict: an unexamined one is unaffected.
	hiddenZeroMaxNodes   = 400
	hiddenZeroTotalNodes = 4000
)

// answerDividesByHiddenZero reports a denominator, a base of a negative power or a log argument of e that contains a
// numeric constant and vanishes at 256 bits at every generic point (constantZeroVerdict): log(2)-log(4)/2,
// sqrt(3+2*sqrt(2))-1-sqrt(2), (2*log(2)-log(4))*a. Such an answer is undefined everywhere. "" if none.
func answerDividesByHiddenZero(e ast.Expr, params []string) string {
	seen := map[string]bool{}
	budget := hiddenZeroTotalNodes
	why := ""
	examine := func(d ast.Expr) {
		if why != "" || !isSumWithNumericConstant(d) {
			return
		}
		nodes := afNodeCount(d)
		if nodes > hiddenZeroMaxNodes || nodes > budget {
			return
		}
		text := formatExpr(d)
		if seen[text] {
			return
		}
		seen[text] = true
		budget -= nodes
		if constantZeroVerdict(d, params) == afZero {
			why = "it divides by, or takes the logarithm of, " + text + ", which vanishes at 256 bits"
		}
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if why != "" {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				examine(n.Right)
			case ast.BinaryPow:
				if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && r.Sign() < 0 {
					examine(n.Left)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && (strings.EqualFold(n.Callee.Name, "log") || strings.EqualFold(n.Callee.Name, "ln")) {
				examine(n.Args[0])
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return why
}

// rootSumDividesByHiddenZero is answerDividesByHiddenZero for an answer with root sums: it reads the terms outside them,
// their coefficients and arguments, and the leading coefficient of each root polynomial. Where that one is 0, the sum runs
// over fewer roots than the formula it was computed with.
func rootSumDividesByHiddenZero(answer string, params []string) string {
	body, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		return ""
	}
	// Each part is read for a numeric hidden zero and for a divisor that is identically 0 as a rational
	// function of its symbols (identical_zero_divisor.go, Ferratica-occw3); the root variable is
	// one of those symbols, so such a divisor vanishes at every root.
	if why := answerDividesByHiddenZero(body, params); why != "" {
		return why
	}
	if why := answerDividesByIdenticalZero(body); why != "" {
		return why
	}
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.coeff, b.arg} {
			if why := answerDividesByHiddenZero(part, params); why != "" {
				return why
			}
			if why := answerDividesByIdenticalZero(part); why != "" {
				return why
			}
		}
		// The block's argument is itself the argument of its logarithm.
		if b.arg != nil && afNodeCount(b.arg) <= hiddenZeroMaxNodes && isIdenticallyZeroRational(b.arg) {
			return "it takes the logarithm of " + formatExpr(b.arg) + ", which is identically 0 as a rational function of its symbols"
		}
		// The leading coefficient is read only for a numeric hidden zero, as before. An identically 0
		// leading coefficient is a degree written too high (the top terms cancel), not an undefined sum:
		// the sum over the roots of the lower-degree polynomial is defined, so it is no proof.
		degree, leading, ok := leadingCoefficientIn(b.rootPoly, b.zVar)
		if !ok || degree < 1 || !isSumWithNumericConstant(leading) || afNodeCount(leading) > hiddenZeroMaxNodes {
			continue
		}
		if constantZeroVerdict(leading, params) == afZero {
			return "it sums over the roots of " + formatExpr(b.rootPoly) + ", whose leading coefficient " + formatExpr(leading) +
				" vanishes at 256 bits"
		}
	}
	return ""
}

// leadingCoefficientIn is the degree in name that p is written with and the coefficient of that power, ok = false when p is
// not written as a polynomial in name.
func leadingCoefficientIn(p ast.Expr, name string) (degree int64, leading ast.Expr, ok bool) {
	if !exprMentionsSymbol(p, name) {
		return 0, p, true
	}
	switch n := p.(type) {
	case *ast.Symbol:
		return 1, ast.NewNumberLiteral(big.NewRat(1, 1)), true
	case *ast.UnaryExpr:
		degree, leading, ok = leadingCoefficientIn(n.Expr, name)
		return degree, &ast.UnaryExpr{Op: n.Op, Expr: leading}, ok
	case *ast.BinaryExpr:
		degree, leading, ok = leadingCoefficientIn(n.Left, name)
		if n.Op == ast.BinaryPow {
			power, isInteger := sfbpSmallInteger(n.Right)
			return degree * power, &ast.BinaryExpr{Op: n.Op, Left: leading, Right: n.Right}, ok && isInteger && power > 0
		}
		other, right, okR := leadingCoefficientIn(n.Right, name)
		ok = ok && okR
		combined := &ast.BinaryExpr{Op: n.Op, Left: leading, Right: right}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			switch {
			case degree > other:
				return degree, leading, ok
			case degree < other:
				return other, right, ok // its sign does not matter here
			}
			return degree, combined, ok
		case ast.BinaryMul:
			return degree + other, combined, ok
		case ast.BinaryDiv:
			return degree, combined, ok && other == 0
		}
	}
	return 0, nil, false
}

// isSumWithNumericConstant reports a sum or a difference in e, and a call or a non-integer power of numbers alone.
// Without both, e cannot vanish by an identity between numeric constants.
func isSumWithNumericConstant(e ast.Expr) bool {
	sum, constant := false, false
	var walk func(e ast.Expr) (numeric bool)
	walk = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.NumberLiteral, *ast.ComplexLiteral:
			return true
		case *ast.Symbol:
			return n != nil && readsAsConstant(n.Name)
		case *ast.UnaryExpr:
			return walk(n.Expr)
		case *ast.BinaryExpr:
			left, right := walk(n.Left), walk(n.Right)
			sum = sum || n.Op == ast.BinaryAdd || n.Op == ast.BinarySub
			if n.Op == ast.BinaryPow && left && right {
				if r, ok := extractSimpleRationalLiteral(n.Right); !ok || r == nil || !r.IsInt() {
					constant = true
				}
			}
			return left && right
		case *ast.CallExpr:
			numeric := true
			for _, a := range n.Args {
				numeric = walk(a) && numeric
			}
			constant = constant || numeric
			return numeric
		}
		return false
	}
	walk(e)
	return sum && constant
}
