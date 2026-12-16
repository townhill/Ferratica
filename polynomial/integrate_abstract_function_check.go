package polynomial

// The check of an answer in unspecified functions (RUBI 8.1, batch 18).
//
// An unspecified function and its derivatives are differential indeterminates: an integrand I in them has
// the primitive P exactly when D(P) - I is zero with F^(n)(u), for each F, n and u, an independent symbol
// and D the total derivative of afEngine.totalDerivative. Values at distinct points of a generic F are
// independent, so that identity is what "for every F" means. No concrete function can stand in for it:
// each one satisfies some differential equation, and an answer built from that equation is true of it and
// false of F (exp(a*z) + c*exp(b*z) satisfies f'' = (a+b)*f' - a*b*f, which makes (f' - (a+b)*f)/(-a*b) a
// "primitive" of f).
//
// So an answer is accepted only when that identity is established (abstractFunctionJetCheck) and the numeric
// checks of the concrete routes agree with every function instantiated (abstractFunctionInstanceCheck). The
// second is there because the first differentiates with computeDerivative and the second with complex AD, two
// independent differentiators. An undecided identity is refused. A root sum has no AST to differentiate, so an
// answer holding one has only the numeric check, with its tolerance.

import (
	"fmt"
	"hash/fnv"
	"math"
	"math/big"
	"strings"

	"ferratica/ast"
)

// afZeroVerdict is what a zero test can say. Undecided is never read as either answer.
type afZeroVerdict int

const (
	afUndecided afZeroVerdict = iota
	afZero
	afNonzero
)

const (
	// afExactSeeds is the number of generic points in the exact test.
	afExactSeeds = 3
	// afMinUsableSamples is the number of 256-bit samples a verdict needs.
	afMinUsableSamples = 3
	// afVisibleBits: a sum counts as zero at a point when it lies this many bits below its smallest term.
	afVisibleBits = 120
	// afResolvableBits is the widest range of term sizes a 256-bit sample can speak for: rounding is near 2^-250
	// of the largest term, which must stay below afVisibleBits under the smallest.
	afResolvableBits = 130
	// afMaxScaleNodes bounds the expression afTermScale walks, once per node at 256 bits.
	afMaxScaleNodes = 4000
	// afMaxInstanceOrder bounds the derivative order the concrete instances are built for.
	afMaxInstanceOrder = 32
	// afMaxInstanceText bounds an instantiated text: an argument repeats once per term of the instance.
	afMaxInstanceText = 1 << 20
)

// afPrime is 2^127 - 1.
var afPrime = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))

// afExactVerdict evaluates e modulo afPrime at generic points. A nonzero residue proves the value nonzero
// whatever its size, and arithmetic modulo a prime costs the same for (x^100)^100 as for x. A call or a
// fractional power gets a generic value of its own (opaque), so a zero is still a zero, but a nonzero value
// may only mean that a relation such as sqrt(u)^2 = u was not used, and that is undecided here.
func afExactVerdict(e ast.Expr) afZeroVerdict {
	opaque := false
	zeros, nonzeros := 0, 0
	for seed := 0; seed < afExactSeeds; seed++ {
		value, ok := afResidue(e, seed, &opaque)
		if !ok {
			continue
		}
		if value.Sign() == 0 {
			zeros++
		} else {
			nonzeros++
		}
	}
	switch {
	case nonzeros > 0 && !opaque:
		return afNonzero
	case nonzeros == 0 && zeros > 0:
		return afZero
	}
	return afUndecided
}

// afZeroTest tests e, in which every atom is a plain symbol: exactly when it can, else from 256-bit values.
func afZeroTest(e ast.Expr) afZeroVerdict {
	if verdict := afExactVerdict(e); verdict != afUndecided {
		return verdict
	}
	return afHighPrecisionVerdict(e)
}

func afGenericResidue(key string, seed int) *big.Int {
	h := fnv.New128a()
	fmt.Fprintf(h, "%d|%s", seed, key)
	value := new(big.Int).SetBytes(h.Sum(nil))
	value.Mod(value, afPrime)
	return value.Add(value, big.NewInt(1))
}

// afResidue is the value of e modulo afPrime at the seed's generic point; ok=false on a division by zero or a
// node it cannot read. opaque is set when a value did not come from the rational structure alone.
func afResidue(e ast.Expr, seed int, opaque *bool) (*big.Int, bool) {
	opaqueValue := func(key string) (*big.Int, bool) {
		*opaque = true
		return afGenericResidue(key, seed), true
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		inverse := new(big.Int).ModInverse(n.Value.Denom(), afPrime)
		if inverse == nil {
			return nil, false
		}
		out := new(big.Int).Mul(n.Value.Num(), inverse)
		return out.Mod(out, afPrime), true
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "e", "i", "pi":
			return opaqueValue("constant|" + n.Name)
		}
		return afGenericResidue("symbol|"+n.Name, seed), true
	case *ast.CallExpr:
		// A function of equal arguments is equal, however they are spelled, and sqrt(u) is u^(1/2).
		key := "call|" + n.Callee.Name
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			key = "power|1/2"
		}
		for _, arg := range n.Args {
			residue, ok := afResidue(arg, seed, opaque)
			if !ok {
				return nil, false
			}
			key += "|" + residue.String()
		}
		return opaqueValue(key)
	case *ast.UnaryExpr:
		inner, ok := afResidue(n.Expr, seed, opaque)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, true
		case ast.UnaryMinus:
			out := new(big.Int).Neg(inner)
			return out.Mod(out, afPrime), true
		}
		return opaqueValue(sfbpKey(n))
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			base, ok := afResidue(n.Left, seed, opaque)
			if !ok {
				return nil, false
			}
			power, isInteger := afIntegerExponent(n.Right)
			if !isInteger {
				if rational, isRational := evalNumericRationalConstant(n.Right); isRational {
					return opaqueValue("power|" + rational.RatString() + "|" + base.String())
				}
				exponent, okE := afResidue(n.Right, seed, opaque)
				if !okE {
					return nil, false
				}
				return opaqueValue("power|" + exponent.String() + "|" + base.String())
			}
			if power < 0 {
				base = new(big.Int).ModInverse(base, afPrime)
				if base == nil {
					return nil, false
				}
				power = -power
			}
			return new(big.Int).Exp(base, big.NewInt(power), afPrime), true
		}
		left, ok1 := afResidue(n.Left, seed, opaque)
		right, ok2 := afResidue(n.Right, seed, opaque)
		if !ok1 || !ok2 {
			return nil, false
		}
		out := new(big.Int)
		switch n.Op {
		case ast.BinaryAdd:
			out.Add(left, right)
		case ast.BinarySub:
			out.Sub(left, right)
		case ast.BinaryMul:
			out.Mul(left, right)
		case ast.BinaryDiv:
			inverse := new(big.Int).ModInverse(right, afPrime)
			if inverse == nil {
				return nil, false
			}
			out.Mul(left, inverse)
		default:
			return opaqueValue(sfbpKey(n))
		}
		return out.Mod(out, afPrime), true
	}
	return nil, false
}

// afIntegerExponent reads a literal integer exponent, signed. An exponent spelled any other way is treated as
// opaque, which never makes a false zero.
func afIntegerExponent(e ast.Expr) (int64, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n != nil && n.Value != nil && n.Value.IsInt() && n.Value.Num().IsInt64() {
			return n.Value.Num().Int64(), true
		}
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			if k, ok := afIntegerExponent(n.Expr); ok {
				return -k, true
			}
		}
	}
	return 0, false
}

// afTermScale is the size of the terms of e at a point, without expanding e. low is about the smallest term
// of e, or the smallest first-order effect of one inside a denominator, a power or a call; high is about the
// largest. A nil low means e has no term: only a literal 0 is that. Any other value of 0 is no evidence, because
// the 256-bit exp lifts its value from complex128 past |z| = 1e4 (rsBigTransMax), so exp(-20000) comes back as
// exactly 0.
type afTermScale struct {
	low, high *big.Float
}

func afMinFloat(a, b *big.Float) *big.Float {
	if a == nil || (b != nil && b.Cmp(a) < 0) {
		return b
	}
	return a
}

func afMaxFloat(a, b *big.Float) *big.Float {
	if a == nil || (b != nil && b.Cmp(a) > 0) {
		return b
	}
	return a
}

func afAbsAt(env *rsBigEnv, e ast.Expr) (*big.Float, bool) {
	value, ok := env.evalTop(e)
	if !ok {
		return nil, false
	}
	return rsBigAbs(value.v), true
}

func afScaleOf(env *rsBigEnv, e ast.Expr) (afTermScale, bool) {
	leaf := func(size *big.Float) (afTermScale, bool) {
		if size.Sign() == 0 {
			return afTermScale{}, true
		}
		return afTermScale{low: size, high: size}, true
	}
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		size, ok := afAbsAt(env, e)
		if !ok {
			return afTermScale{}, false
		}
		return leaf(size)
	case *ast.UnaryExpr:
		return afScaleOf(env, n.Expr)
	case *ast.CallExpr:
		size, ok := afAbsAt(env, e)
		if !ok || size.Sign() == 0 {
			return afTermScale{}, false
		}
		out, _ := leaf(size)
		for _, arg := range n.Args {
			inner, okA := afScaleOf(env, arg)
			if !okA {
				return afTermScale{}, false
			}
			out.low = afMinFloat(out.low, inner.low)
		}
		return out, true
	case *ast.BinaryExpr:
		left, ok1 := afScaleOf(env, n.Left)
		right, ok2 := afScaleOf(env, n.Right)
		if !ok1 || !ok2 {
			return afTermScale{}, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return afTermScale{low: afMinFloat(left.low, right.low), high: afMaxFloat(left.high, right.high)}, true
		case ast.BinaryMul:
			if left.low == nil || right.low == nil {
				return afTermScale{}, true
			}
			return afTermScale{low: rsBFloat().Mul(left.low, right.low), high: rsBFloat().Mul(left.high, right.high)}, true
		case ast.BinaryDiv:
			if left.low == nil {
				return afTermScale{}, true
			}
			numerator, okN := afAbsAt(env, n.Left)
			denominator, okD := afAbsAt(env, n.Right)
			if !okN || !okD || denominator.Sign() == 0 || right.low == nil {
				return afTermScale{}, false
			}
			low := rsBFloat().Quo(left.low, denominator)
			// A term t of the denominator moves the quotient by |numerator|*t/|denominator|^2, and not at all when
			// the numerator vanishes.
			if numerator.Cmp(rsBFloat().SetMantExp(left.low, -afVisibleBits)) > 0 {
				low = afMinFloat(low, rsBFloat().Quo(rsBFloat().Mul(numerator, right.low), rsBFloat().Mul(denominator, denominator)))
			}
			return afTermScale{low: low, high: rsBFloat().Quo(left.high, denominator)}, true
		case ast.BinaryPow:
			total, okT := afAbsAt(env, e)
			base, okB := afAbsAt(env, n.Left)
			if !okT || !okB {
				return afTermScale{}, false
			}
			if left.low == nil {
				return afTermScale{}, true
			}
			if total.Sign() == 0 || base.Sign() == 0 {
				return afTermScale{}, false
			}
			power, isInteger := afIntegerExponent(n.Right)
			if !isInteger {
				return afTermScale{low: afMinFloat(afMinFloat(total, left.low), right.low), high: total}, true
			}
			if power == 0 {
				return leaf(total)
			}
			if power < 0 {
				power = -power
			}
			// d(u^k) = k*u^(k-1)*du, so a term t of u moves u^k by k*|u^k|*t/|u|.
			effect := rsBFloat().Quo(rsBFloat().Mul(rsBFloat().SetInt64(power), total), base)
			return afTermScale{low: afMinFloat(total, rsBFloat().Mul(effect, left.low)), high: afMaxFloat(total, rsBFloat().Mul(effect, left.high))}, true
		}
	}
	return afTermScale{}, false
}

// afGenericPoints spreads the symbols over the plane: every quadrant and moduli on both sides of 1, so that a
// term small at one point (exp(-500*x), x^3600) is large at another and a branch identity (sqrt(x^2) = x,
// log(exp(x)) = x) fails at one.
func afGenericPoints(names []string) []map[string]complex128 {
	moduli := []float64{0.6, 1.6, 0.9, 2.3, 4.1}
	points := make([]map[string]complex128, len(moduli))
	for s, modulus := range moduli {
		point := map[string]complex128{}
		for i, name := range names {
			angle := 0.7 + 2.399963*(float64(s)+0.37*float64(i))
			r := modulus * (1 + 0.13*float64(i%7))
			point[name] = complex(r*math.Cos(angle), r*math.Sin(angle))
		}
		points[s] = point
	}
	return points
}

type afSampleVerdict int

const (
	afSampleUnknown afSampleVerdict = iota
	afSampleZero
	afSampleNonzero
)

// afSample is the verdict at one point. A sum is zero there when it lies far below its smallest term, which
// is relative to the term that would make it nonzero: no size of a term can pass for zero. A point where the
// terms span more than the working precision says nothing, since the smallest is absorbed in an addition (y -
// (y + exp(-1000)) is exactly 0 at 256 bits), and neither does a sum that the rounding of a lifted transcendental
// value (complex128 only, see rsBigLiftSensitivity) could explain.
func afSample(e ast.Expr, point map[string]complex128) afSampleVerdict {
	return afSampleIn(e, func() (*rsBigEnv, bool) { return newRsBigEnv(point) })
}

// afSampleIn is afSample at the point that newEnv binds, a new environment at every call.
func afSampleIn(e ast.Expr, newEnv func() (*rsBigEnv, bool)) (verdict afSampleVerdict) {
	defer func() {
		if r := recover(); r != nil { // big.Float panics on Inf - Inf and 0*Inf
			verdict = afSampleUnknown
		}
	}()
	env, ok := newEnv()
	if !ok {
		return afSampleUnknown
	}
	env.extended, env.hyp2f1 = true, true
	value, ok := env.evalTop(e)
	if !ok {
		return afSampleUnknown
	}
	sum := rsBigAbs(value.v)
	scale, ok := afScaleOf(env, e)
	if !ok {
		return afSampleUnknown
	}
	if scale.low == nil {
		return afSampleZero
	}
	if scale.low.Cmp(rsBFloat().SetMantExp(scale.high, -afResolvableBits)) < 0 {
		return afSampleUnknown
	}
	if sum.Cmp(rsBFloat().SetMantExp(scale.low, -afVisibleBits)) <= 0 {
		return afSampleZero
	}
	noise := rsBFloat()
	for _, pattern := range []int{1, 2} {
		jittered, okJ := newEnv()
		if !okJ {
			return afSampleUnknown
		}
		jittered.extended, jittered.hyp2f1 = true, true
		jittered.jitter, jittered.jitterPattern = rsLiftJitter, pattern
		perturbed, okP := jittered.evalTop(e)
		if !okP {
			return afSampleUnknown
		}
		noise = afMaxFloat(noise, rsBigAbs(rsBigSub(perturbed.v, value.v)))
	}
	// noise*rsLiftErrBound/rsLiftJitter is the rounding of the lifted values, and 10 is a margin on it.
	if sum.Cmp(rsBFloat().Mul(noise, rsBFloat().SetFloat64(10*rsLiftErrBound/rsLiftJitter))) <= 0 {
		return afSampleUnknown
	}
	return afSampleNonzero
}

func afNodeCount(e ast.Expr) int {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return 1 + afNodeCount(n.Expr)
	case *ast.BinaryExpr:
		return 1 + afNodeCount(n.Left) + afNodeCount(n.Right)
	case *ast.CallExpr:
		total := 1
		for _, arg := range n.Args {
			total += afNodeCount(arg)
		}
		return total
	}
	return 1
}

// afHighPrecisionVerdict needs the samples that can speak to agree: points that disagree are a region of a
// branch, not a verdict.
func afHighPrecisionVerdict(e ast.Expr) afZeroVerdict {
	if afNodeCount(e) > afMaxScaleNodes {
		return afUndecided
	}
	zeros, nonzeros := 0, 0
	for _, point := range afGenericPoints(collectFreeParams(e, "\x00")) {
		switch afSample(e, point) {
		case afSampleZero:
			zeros++
		case afSampleNonzero:
			nonzeros++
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

// abstractFunctionCheck decides an answer in unspecified functions against the integrand.
func abstractFunctionCheck(integrand, answer, variable string) bool {
	if !answerHasRootSum(answer) && abstractFunctionJetCheck(integrand, answer, variable) != afZero {
		return false
	}
	return abstractFunctionInstanceCheck(integrand, answer, variable)
}

// abstractFunctionJetCheck tests D(answer) - integrand with the atoms as independent symbols.
func abstractFunctionJetCheck(integrand, answer, variable string) afZeroVerdict {
	parsedIntegrand, ok1 := sfbpParse(integrand)
	parsedAnswer, ok2 := sfbpParse(answer)
	if !ok1 || !ok2 {
		return afUndecided
	}
	s := newAfEngine(variable, nil)
	abstractIntegrand, ok1 := s.abstract(parsedIntegrand)
	abstractAnswer, ok2 := s.abstract(parsedAnswer)
	if !ok1 || !ok2 {
		return afUndecided
	}
	derivative, ok := s.totalDerivative(abstractAnswer)
	if !ok {
		return afUndecided
	}
	return afZeroTest(ast.NewSub(derivative, abstractIntegrand))
}

// afInstanceFamily picks the concrete functions of one numeric check: a sum of terms exponentials.
type afInstanceFamily struct {
	terms, seed int64
}

// afInstanceRate is alpha_j of the name's function in a family. It depends on the whole name, because two
// names that shared a function could not be told apart in a numeric check. It stays small so that F stays near
// 1 at the check's sample points: sin(f(x)^2*g(x)^3) of a large F overflows and proves nothing.
func afInstanceRate(name string, j, seed int64) *big.Rat {
	h := int64(name[0])
	alpha := big.NewRat(11+(h*(j+1))%37+3*j+2*seed, 59+2*j+3*seed+h%11)
	if j%2 == 1 {
		alpha.Neg(alpha)
	}
	return alpha
}

// abstractFunctionInstance is F^(order)(arg) for the family's F(z) = sum_j gamma_j*exp(alpha_j*z), whose
// derivatives of every integer order have the closed form sum_j gamma_j*alpha_j^n*exp(alpha_j*z). With m
// distinct alpha_j, F satisfies a linear equation with constant coefficients of order m and none below.
func abstractFunctionInstance(name string, order int64, arg string, family afInstanceFamily) string {
	h := int64(name[0])
	pow := func(r *big.Rat, n int64) *big.Rat {
		out := big.NewRat(1, 1)
		base := new(big.Rat).Set(r)
		if n < 0 {
			base.Inv(base)
			n = -n
		}
		for i := int64(0); i < n; i++ {
			out.Mul(out, base)
		}
		return out
	}
	terms := make([]string, family.terms)
	for j := int64(0); j < family.terms; j++ {
		alpha := afInstanceRate(name, j, family.seed)
		gamma := big.NewRat(5+h%3+2*j+family.seed, (4+j)*family.terms)
		terms[j] = fmt.Sprintf("(%s)*exp((%s)*(%s))", new(big.Rat).Mul(gamma, pow(alpha, order)).RatString(), alpha.RatString(), arg)
	}
	return "(" + strings.Join(terms, "+") + ")"
}

// abstractFunctionInstanceOfOrder is F^(base+order)(arg) for the same F. For a symbolic base B it is
// sum_j gamma_j*alpha_j^order*exp(B*ln(alpha_j))*exp(alpha_j*z), with the principal logarithm: since
// exp(ln(alpha_j)) = alpha_j (NIST 4.8.10), d/dz of the order B+k is the order B+k+1 for every B, as the formal
// chain requires, and an integer B gives the closed form above.
func abstractFunctionInstanceOfOrder(name string, base afLinear, order int64, arg string, family afInstanceFamily) string {
	if base.isZero() {
		return abstractFunctionInstance(name, order, arg, family)
	}
	h := int64(name[0])
	terms := make([]string, family.terms)
	for j := int64(0); j < family.terms; j++ {
		alpha := afInstanceRate(name, j, family.seed)
		gamma := big.NewRat(5+h%3+2*j+family.seed, (4+j)*family.terms)
		power := big.NewRat(1, 1)
		for i := int64(0); i < order; i++ {
			power.Mul(power, alpha)
		}
		for i := order; i < 0; i++ {
			power.Quo(power, alpha)
		}
		terms[j] = fmt.Sprintf("(%s)*exp((%s)*log(%s))*exp((%s)*(%s))", new(big.Rat).Mul(gamma, power).RatString(),
			base.text(), alpha.RatString(), alpha.RatString(), arg)
	}
	return "(" + strings.Join(terms, "+") + ")"
}

// afDerivativeOrders lists the orders of the Derivative(order)(F)(u) calls in text; ok=false on one it cannot
// read.
func afDerivativeOrders(text string) ([]afLinear, []int64, bool) {
	var bases []afLinear
	var offsets []int64
	for i := 0; i < len(text); i++ {
		if !strings.HasPrefix(text[i:], "Derivative(") || (i > 0 && isIdentifierByte(text[i-1])) {
			continue
		}
		open := i + len("Derivative")
		end := matchParenText(text, open)
		if end < 0 {
			return nil, nil, false
		}
		base, offset, ok := afReadOrderText(text[open+1:end-1], "")
		if !ok {
			return nil, nil, false
		}
		bases = append(bases, base)
		offsets = append(offsets, offset)
	}
	return bases, offsets, true
}

// afInstanceTerms is the number of exponentials that keeps every order in the texts, and the one above it
// that a total derivative adds, below the family's own equation. ok=false above afMaxInstanceOrder. The orders of a
// symbolic chain are B+k_min .. B+k_max+1, whose instances are independent with k_max-k_min+2 terms or more.
func afInstanceTerms(texts ...string) (int64, bool) {
	highest := int64(0)
	low, high := map[string]int64{}, map[string]int64{}
	for _, text := range texts {
		bases, offsets, ok := afDerivativeOrders(text)
		if !ok {
			return 0, false
		}
		for i, order := range offsets {
			if !bases[i].isZero() {
				key := bases[i].text()
				if k, seen := low[key]; !seen || order < k {
					low[key] = order
				}
				if k, seen := high[key]; !seen || order > k {
					high[key] = order
				}
			}
			if order < 0 {
				order = -order
			}
			if order > highest {
				highest = order
			}
		}
	}
	if highest > afMaxInstanceOrder {
		return 0, false
	}
	terms := highest + 3
	for key, k := range high {
		if spread := k - low[key] + 2; spread > terms {
			terms = spread
		}
	}
	return terms, true
}

// abstractFunctionInstanceCheck runs the numeric checks of the concrete routes with every unspecified
// function instantiated, for two unrelated families. It is as blind as those checks are to a term below
// their tolerance, which is why it never accepts on its own what abstractFunctionJetCheck left undecided.
func abstractFunctionInstanceCheck(integrand, answer, variable string) bool {
	terms, ok := afInstanceTerms(integrand, answer)
	if !ok {
		return false
	}
	for _, seed := range []int64{0, 1} {
		family := afInstanceFamily{terms: terms, seed: seed}
		concreteIntegrand, ok1 := instantiateAbstractFunctions(integrand, family)
		concreteAnswer, ok2 := instantiateAbstractFunctions(answer, family)
		if !ok1 || !ok2 {
			return false
		}
		if _, accepted := inverseTrigSubstitutionCheck(concreteIntegrand, concreteAnswer, variable); !accepted {
			return false
		}
	}
	return true
}
