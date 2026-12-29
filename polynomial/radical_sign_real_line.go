package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strconv"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// The real line between the real roots of Q, for a radical (c*Q^q)^(1/q) (Ferratica-g9bqr). The radical is a locally
// constant multiple of Q whose value changes at those roots only, so one interval between two of them can hold a wrong answer
// that every other interval accepts. The fixed samples of the older real-axis checks end near 10.

const (
	// realRootSeparation: two roots nearer than this share of their size count as one. The computed copies of a multiple
	// root lie that far apart, and close to one the floating-point derivative of a right answer is unreliable.
	realRootSeparation = 2e-2
)

// realLineSamples returns, interval by interval, sample points between the real roots of the factors and beyond the outermost
// ones, with the parameters at binding. Q has a fixed sign on each interval, hence R^(1/q)/Q one value. A factor whose roots
// cannot be computed contributes none.
func realLineSamples(factors []ast.Expr, variable string, binding map[string]complex128) [][]float64 {
	var roots []float64
	for _, factor := range factors {
		roots = append(roots, realRootsOf(factor, variable, binding)...)
	}
	return samplesBetween(roots, realRootSeparation)
}

// realRootsOf approximates the real zeros and poles of the rational function e of the variable at which a factor of it
// changes its sign, the parameters at binding, nil when e is not one or has non-real coefficients. The factors of a spelled
// product are read one by one and without their integer exponents, since rounding loses the roots of an expanded high power.
func realRootsOf(e ast.Expr, variable string, binding map[string]complex128) []float64 {
	return realRootsUpToDegree(e, variable, binding, math.MaxInt)
}

// realRootsUpToDegree is realRootsOf without the zeros of the polynomials above maxDegree: the search takes time cubic in
// the degree.
func realRootsUpToDegree(e ast.Expr, variable string, binding map[string]complex128, maxDegree int) (roots []float64) {
	if e == nil {
		return nil
	}
	leaves, _ := flattenProductChain(e)
	for _, leaf := range leaves {
		if power, ok := leaf.expr.(*ast.BinaryExpr); ok && power.Op == ast.BinaryPow {
			if _, isInteger := afIntegerExponent(power.Right); isInteger {
				roots = append(roots, realRootsUpToDegree(power.Left, variable, binding, maxDegree)...)
				continue
			}
		}
		roots = append(roots, signChangesOf(leaf.expr, variable, binding, maxDegree)...)
	}
	return roots
}

// signChangesOf is realRootsUpToDegree for an expression that is no product and no power.
func signChangesOf(e ast.Expr, variable string, binding map[string]complex128, maxDegree int) (roots []float64) {
	defer func() {
		if r := recover(); r != nil { // the builder panics on some inputs it cannot represent
			roots = nil
		}
	}()
	taken := map[string]bool{variable: true}
	collectSymbolNames(e, taken)
	image, radicals := replaceNumericRadicals(e, taken) // to the builder a numeric radical may be a function
	values := make(map[string]complex128, len(binding)+len(radicals))
	for name, value := range binding {
		values[name] = value
	}
	for name, radical := range radicals {
		value, ok := constantNumericValue(radical, nil)
		if !ok {
			return nil
		}
		values[name] = value
	}
	fb := NewFieldBuilder(variable)
	built, err := fb.BuildNormalized(image)
	if err != nil || built == nil || len(fb.Field.Extensions) > 0 {
		return nil
	}
	for _, part := range []*PolyMV{built.Num, built.Den} {
		polynomial, err := polyMVToPolyOverFieldInVar(part, variable)
		if err != nil || polynomial == nil || polynomial.Degree() < 1 || polynomial.Degree() > maxDegree {
			continue
		}
		coefficients := make([]float64, polynomial.Degree()+1) // the constant one first
		store := func(exponent int, c *RationalFunc) bool {
			value, ok := numericCoefficient(c, fb, values)
			coefficients[exponent] = value
			return ok
		}
		ok := store(0, polynomial.Const)
		for term := polynomial.Head; term != nil && ok; term = term.Next {
			ok = store(term.Exp, term.Coeff)
		}
		if !ok {
			return nil
		}
		roots = append(roots, realSignChanges(coefficients)...)
	}
	return roots
}

// realSignChanges returns the real points at which the polynomial changes its sign, in increasing order; the constant
// coefficient comes first. Between two neighbouring sign changes of the derivative the polynomial is monotone (Rolle), so one
// bisection finds its only sign change there. No tolerance is involved: an iteration that asks for a small residual fails on
// rounded coefficients.
func realSignChanges(coefficients []float64) []float64 {
	for len(coefficients) > 0 && coefficients[len(coefficients)-1] == 0 {
		coefficients = coefficients[:len(coefficients)-1]
	}
	degree := len(coefficients) - 1
	if degree < 1 {
		return nil
	}
	derivative := make([]float64, degree)
	for i := 1; i <= degree; i++ {
		derivative[i-1] = float64(i) * coefficients[i]
	}
	bound := rootSizeBound(coefficients)
	if math.IsNaN(bound) || math.IsInf(bound, 0) {
		return nil
	}
	negative := func(x float64) bool {
		value := 0.0
		for i := degree; i >= 0; i-- {
			value = value*x + coefficients[i]
		}
		return value < 0
	}
	return signChangesBetween(negative, append(realSignChanges(derivative), bound), -bound)
}

// rootSizeBound is a bound for the size of every root: 1 + max |c_i/c_n|, the constant coefficient first.
func rootSizeBound(coefficients []float64) float64 {
	bound, leading := 0.0, coefficients[len(coefficients)-1]
	for _, c := range coefficients[:len(coefficients)-1] {
		bound = math.Max(bound, math.Abs(c/leading))
	}
	return bound + 1
}

// signChangesBetween finds the points at which negative changes, one at most between two neighbouring numbers of low, points.
func signChangesBetween(negative func(float64) bool, points []float64, low float64) (roots []float64) {
	for _, high := range points {
		if high > low && negative(low) != negative(high) {
			roots = append(roots, bisectSignChange(negative, low, high))
		}
		low = math.Max(low, high)
	}
	return roots
}

// bisectSignChange narrows an interval at whose ends negative differs until no floating-point number lies inside.
func bisectSignChange(negative func(float64) bool, low, high float64) float64 {
	atLow := negative(low)
	for {
		middle := low + (high-low)/2
		if middle <= low || middle >= high {
			return middle
		}
		if negative(middle) == atLow {
			low = middle
		} else {
			high = middle
		}
	}
}

func numericCoefficient(c *RationalFunc, fb *FieldBuilder, binding map[string]complex128) (float64, bool) {
	if c == nil || c.IsZero() {
		return 0, true
	}
	parsed, errs := parser.Parse(fb.FormatWithSubstitution(c.String()))
	if len(errs) > 0 || parsed == nil {
		return 0, false
	}
	v, ok := constantNumericValue(parsed, binding)
	if !ok || math.Abs(imag(v)) > 1e-9*(1+math.Abs(real(v))) {
		return 0, false
	}
	return real(v), true
}

// shortestRationalInside is the decimal with the fewest digits near the middle point of an interval of realLineSamples that
// stays between the outer two: the exact zero tests decide less about long numbers.
func shortestRationalInside(interval []float64) (*big.Rat, bool) {
	low, high := math.Min(interval[0], interval[2]), math.Max(interval[0], interval[2])
	for digits := 1; digits <= 17; digits++ {
		r, ok := new(big.Rat).SetString(strconv.FormatFloat(interval[1], 'g', digits, 64))
		if !ok {
			return nil, false
		}
		if v, _ := r.Float64(); low < v && v < high {
			return r, true
		}
	}
	return nil, false
}

// signBlindOnTheRealLine is refutedBetweenRealRoots for an integrand that contains a radical of c*Q^q with numeric radicals
// in Q, and the roots of those Q. The fixed samples of the other real-axis checks end near 10, and Q may change its sign
// beyond. The other radicands with a repeated factor are left to the refuter that every gate and the final veto ask
// (radicand_kink_refuter.go): a refuted answer can still be repaired there, and a guard would only withhold it.
func signBlindOnTheRealLine(answer, integrand string, parsed ast.Expr, variable string, params []string) string {
	if !containsNumericRadical(parsed) {
		return ""
	}
	_, ratios, ok := substituteInnerConstantRatios(parsed, variable, params)
	if !ok {
		return ""
	}
	var factors []ast.Expr
	for _, r := range ratios {
		if r.factor != nil && containsNumericRadical(r.factor) {
			factors = append(factors, r.factor)
		}
	}
	return refutedBetweenRealRoots(answer, integrand, parsed, variable, factors)
}

// refutedBetweenRealRoots reports an interval between two neighbouring real roots of the factors, or beyond the outermost
// one, on which the answer is no antiderivative of the integrand, "" if there is none. On it every sample that evaluates
// disagrees, two at least, or the answer has no value at any sample although the integrand has one and the answer has values
// on another interval. parsed is the integrand; its parameters are bound to numbers of both signs.
func refutedBetweenRealRoots(answer, integrand string, parsed ast.Expr, variable string, factors []ast.Expr) string {
	for _, binding := range radicalTransportBindings(radicalTransportParams(variable, parsed)) {
		undefined, defined := "", false
		for _, interval := range realLineSamples(factors, variable, binding) {
			place := fmt.Sprintf("near %s = %.4g", variable, interval[1])
			switch answerOnInterval(answer, integrand, parsed, variable, binding, interval) {
			case answerRefuted:
				return "the derivative of the answer differs from the integrand " + place
			case answerWithoutValue:
				undefined = "the answer is undefined at every sample " + place + ", where the integrand is defined"
			case answerWithValue:
				defined = true
			}
		}
		if undefined != "" && defined {
			return undefined
		}
	}
	return ""
}

// noValueOnRealInterval is the second half of refutedBetweenRealRoots for an answer that is known to have values off the
// real line: one interval without a value is enough. The real line is looked at even when no factor has a real root. A
// wrong value is left to the final veto, which confirms it at 256 bits.
func noValueOnRealInterval(answer, integrand string, parsed ast.Expr, variable string, factors []ast.Expr) bool {
	factors = append([]ast.Expr{ast.NewVariable(variable)}, factors...)
	for _, binding := range radicalTransportBindings(radicalTransportParams(variable, parsed)) {
		for _, interval := range realLineSamples(factors, variable, binding) {
			if answerOnInterval(answer, integrand, parsed, variable, binding, interval) == answerWithoutValue {
				return true
			}
		}
	}
	return false
}

type intervalVerdict int

const (
	answerNotRead intervalVerdict = iota
	answerWithValue
	answerWithoutValue // at no sample, although the integrand has one
	answerRefuted
)

// answerOnInterval compares the derivative of the answer with the integrand at the samples of one interval. A value that
// floating point gives is read again exactly: rounding makes a divisor that is 0 on the whole interval a small number.
func answerOnInterval(answer, integrand string, parsed ast.Expr, variable string, binding map[string]complex128, interval []float64) intervalVerdict {
	verdict := answerOnIntervalAtFloat64(answer, integrand, parsed, variable, binding, interval)
	if verdict == answerWithValue && dividesByZeroOnInterval(answer, integrand, variable, binding, interval) {
		return answerWithoutValue
	}
	return verdict
}

// dividesByZeroOnInterval reports that the answer divides by 0, or takes the logarithm of 0, at three rational points of the
// interval at which the integrand does not. The zero tests are those of constant_hidden_zero.go. ((x-20)^3)^(1/3)/(x-20) is 1
// for x > 20, and at 22.73 its float64 value is 1-2^-53. One point is not enough: 1/log(x) has no value at x = 1 only.
func dividesByZeroOnInterval(answer, integrand, variable string, binding map[string]complex128, interval []float64) bool {
	values := map[string]string{}
	for name, value := range binding {
		r, ok := new(big.Rat).SetString(strconv.FormatFloat(real(value), 'g', -1, 64))
		if !ok || imag(value) != 0 {
			return false
		}
		values[name] = "(" + r.RatString() + ")"
	}
	dividesAt := func(text string, x *big.Rat) bool {
		for name, value := range values {
			text = replaceFreshStandaloneIdentifier(text, name, value)
		}
		return textDividesByZeroConstant(replaceFreshStandaloneIdentifier(text, variable, "("+x.RatString()+")")) != ""
	}
	third := (interval[2] - interval[0]) / 3
	for i := 0; i < 3; i++ {
		low := interval[0] + float64(i)*third
		x, ok := shortestRationalInside([]float64{low, low + third/2, low + third})
		if !ok || !dividesAt(answer, x) || dividesAt(integrand, x) {
			return false
		}
	}
	return true
}

func answerOnIntervalAtFloat64(answer, integrand string, parsed ast.Expr, variable string, binding map[string]complex128, interval []float64) intervalVerdict {
	if answerHasRootSum(answer) {
		hasValue, refuted := rootSumOn(answer, parsed, variable, binding, interval)
		switch {
		case refuted:
			return answerRefuted
		case hasValue:
			return answerWithValue
		case integrandDefinedOn(parsed, variable, binding, interval):
			return answerWithoutValue
		}
		return answerNotRead
	}
	checked, wrong, missing := 0, 0, 0
	for _, x := range interval {
		v, err := verifyByComplexADAtRealAxis(answer, integrand, variable, binding, []complex128{complex(x, 0)})
		switch {
		case err != nil:
		case v.checked > 0:
			checked++
			if v.worst > realLineDisagreement {
				wrong++
			}
		case v.answerUndefined > 0 && v.integrandDefined > 0:
			missing++
		}
	}
	switch {
	case wrong >= 2 && wrong == checked:
		return answerRefuted
	case missing == len(interval):
		return answerWithoutValue
	case checked > 0:
		return answerWithValue
	}
	return answerNotRead
}

// rootSumOn is the test of refutedBetweenRealRoots for an answer with a root sum: whether it has a value on the interval, and
// whether the 256-bit evaluation of rsAgreementOn confirms a disagreement with no agreement before it. A real sample on a
// branch cut decides nothing, so points just above the interval are read when no real one is usable.
func rootSumOn(answer string, integrand ast.Expr, variable string, binding map[string]complex128, interval []float64) (hasValue, refuted bool) {
	answerExpr, blocks, err := rsBuildEnvExpr(answer)
	if err != nil {
		return false, false
	}
	// rsAgreementOn skips a sample at which the integrand is tiny or huge, and far out most are. It compares derivatives, so a
	// constant factor on both sides moves the integrand into its range.
	scaledAnswer, scaledIntegrand := answerExpr, integrand
	if v, ok := valueAtRealPoint(integrand, variable, binding, interval[1]); ok && v != 0 {
		if scale := math.Ldexp(1, -math.Ilogb(cmplx.Abs(v))); scale > 0 && !math.IsInf(scale, 1) {
			factor := ast.NewNumberLiteral(new(big.Rat).SetFloat64(scale))
			scaledAnswer, scaledIntegrand = ast.NewMul(factor, answerExpr), ast.NewMul(factor, integrand)
		}
	}
	var samples []complex128
	for _, height := range []float64{0, realLineHeight * math.Abs(interval[2]-interval[0])} {
		row := make([]complex128, len(interval))
		for i, x := range interval {
			row[i] = complex(x, height)
		}
		results, err := rsAgreementOn(scaledIntegrand, scaledAnswer, blocks, variable, []map[string]complex128{binding}, row)
		if err == nil && len(results) == 1 && results[0].usable > 0 {
			return true, results[0].mismatch && results[0].agree == 0
		}
		samples = append(samples, row...)
	}
	return rootSumHasValue(answerExpr, blocks, variable, binding, samples), false
}

// rootSumHasValue reports that the answer evaluates at one of the samples. rsAgreementOn also skips samples at which it does,
// for example where the terms of the sum cancel.
func rootSumHasValue(answer ast.Expr, blocks []numericRootSumBlock, variable string, binding map[string]complex128, samples []complex128) (hasValue bool) {
	defer func() {
		if r := recover(); r != nil { // rsAgreementOn guards its evaluations in the same way
			hasValue = false
		}
	}()
	answer, _, blocks = rsPrincipalCubeRootsOf(answer, answer, blocks)
	static := make([]rsBlockRoots, len(blocks))
	for i, b := range blocks {
		if exprMentionsSymbol(b.rootPoly, variable) {
			continue
		}
		r64, r256, ok := rsRecoverRoots(b, binding, variable)
		if !ok {
			return false
		}
		static[i] = rsBlockRoots{r64: r64, r256: r256}
	}
	for _, x := range samples {
		frozen, roots, ok := rsFreezeBlocksAt(blocks, static, binding, variable, x)
		if !ok {
			continue
		}
		r64 := make([][]complex128, len(roots))
		for i := range roots {
			r64[i] = roots[i].r64
		}
		env := newRsEnv(frozen, r64, variable)
		for name, value := range binding {
			env.syms[name] = rsConst(value)
		}
		env.syms[variable] = rsDual{x, 1}
		if v, ok := env.rsEval(answer); ok && rsFinite(v) {
			return true
		}
	}
	return false
}

// valueAtRealPoint evaluates e at the real point x of the variable.
func valueAtRealPoint(e ast.Expr, variable string, binding map[string]complex128, x float64) (complex128, bool) {
	at := substituteSymbolAST(cloneExprAST(e), variable, ast.NewNumberLiteral(new(big.Rat).SetFloat64(x)))
	v, ok := constantNumericValue(at, binding)
	return v, ok && !cmplx.IsNaN(v) && !cmplx.IsInf(v)
}

// integrandDefinedOn reports that the integrand has a value at every sample of the interval.
func integrandDefinedOn(integrand ast.Expr, variable string, binding map[string]complex128, interval []float64) bool {
	for _, x := range interval {
		if _, ok := valueAtRealPoint(integrand, variable, binding, x); !ok {
			return false
		}
	}
	return true
}

const (
	// realLineDisagreement is the relative error from which a real sample counts as wrong, the bar of realAxisRefutes.
	realLineDisagreement = 1e-6
	// realLineHeight: the points above an interval lie this share of its sampled length above the real axis.
	realLineHeight = 1e-2
)

// guardSignBlindAnswer withholds an answer that signBlindOnTheRealLine refutes: guardBranchBlindAnswer does the same for
// radicands in Q(params)(x). It makes the integral undecided, never a verdict.
func guardSignBlindAnswer(expr, variable string, opts *IntegrateOptions, outcome *IntegrationOutcome, err error) *IntegrationOutcome {
	if err != nil || outcome == nil {
		return outcome
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || formatted == UndecidedIntegralText || containsNonParserDisplayNotation(formatted) {
		return outcome
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return outcome
	}
	var params []string
	if opts != nil {
		params = opts.Params
	}
	why := signBlindOnTheRealLine(formatted, expr, parsed, variable, params)
	if why == "" {
		return outcome
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: UndecidedIntegralText,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Certificate: &IntegrationCertificate{
			Engine:       "refutation-veto",
			Method:       "refuted-between-real-roots",
			Verification: newRefuted(fmt.Errorf("D(answer) != integrand on the real line"), "refuted on the real line: "+why),
			Reason: "the answer " + formatted + " drops the locally constant sign of a root of c*Q^q: " + why +
				" (Ferratica-g9bqr)",
		},
	}
}
