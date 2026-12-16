package polynomial

import (
	"math"
	"math/big"
	"math/rand"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// wrapAdditiveLogTermsInAbs returns a copy of the CANDIDATE e in which the logs that are additive terms
// c*log(g) have their argument wrapped in abs(), so the (real) evaluator can read them as c*log|g| on a
// sign-changing argument. Ferratica-vxfvl.
//
// THE IDENTITY. On principal branches log g = log|g| + i*pi on g < 0, so for a term c*log(g)
//
//	D(c*log g) - D(c*log|g|) = c' * (log g - log|g|) = i*pi*c'   wherever g < 0
//
// (D log g = D log|g| = g'/g). The real-arithmetic computation with log|g| therefore measures the same
// derivative as the principal-branch one exactly when c' = 0, and to within a tolerance eps when
// pi*|c'| <= eps. The standard antiderivative convention writes log(f) where the real form is log|f|
// for a constant c (a per-pole term); for x*log(g) the two functions differ by i*pi in the derivative,
// so rewriting it changes the function being compared. The integrand is NEVER rewritten: log(-1) must
// not become log(1) = 0, and "log(-x)" must not be matched against a primitive of "log(x)".
//
// WHICH LOGS. A log is a candidate for the rewrite when it is reached from the root through binary +/-,
// unary +/-, and the factors and divisors of products and quotients that contain no other log (the term
// is then c*log(g) with c the product of those factors over the divisors, accumulated in coeff): log(g),
// c*log(g), log(g)*c, log(g)/c, c*(log(g) + h), and nestings of those. Calls, powers and quotients with
// the log in the denominator are not descended into, so a log inside an exp or an exponent stays as
// written (the Timofeev primitive sec(x) - cos(x) of (1/e^log(cos(x)) + e^log(cos(x)))*tan(x), where
// exp(log f) = f does not survive log|f|). The input is not mutated.
//
// WHEN IT IS WRAPPED. Always when c is free of the variable symbol (c' = 0: parameters and constants).
// Otherwise coefficientIsLocallyConstant(c) decides, and a nil callback means "no": the oracle passes a
// per-sample numeric test of pi*|c'(x0)| against its own tolerance (coefficientLocallyConstantAt), which
// is how a disguised constant -- sqrt(f^2)/f, which is +-1 on each interval where f != 0, or a long
// expression that simplifies to a number -- keeps its log|.| reading, while x*log(g) with g < 0 is left
// as written and the sample is skipped as a domain error.
func wrapAdditiveLogTermsInAbs(e ast.Expr, variable string, coefficientIsLocallyConstant func(c ast.Expr) bool) ast.Expr {
	return wrapLogTermsWithCoefficient(e, nil, variable, coefficientIsLocallyConstant)
}

func wrapLogTermsWithCoefficient(e, coeff ast.Expr, variable string, locallyConstant func(c ast.Expr) bool) ast.Expr {
	recurse := func(sub, subCoeff ast.Expr) ast.Expr {
		return wrapLogTermsWithCoefficient(sub, subCoeff, variable, locallyConstant)
	}
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return &ast.BinaryExpr{Op: n.Op, Left: recurse(n.Left, coeff), Right: recurse(n.Right, coeff)}
		case ast.BinaryMul:
			switch logFactorSide(n.Left, n.Right, variable) {
			case 1:
				return &ast.BinaryExpr{Op: n.Op, Left: recurse(n.Left, productCoefficient(coeff, n.Right)), Right: n.Right}
			case 2:
				return &ast.BinaryExpr{Op: n.Op, Left: n.Left, Right: recurse(n.Right, productCoefficient(coeff, n.Left))}
			}
		case ast.BinaryDiv:
			// T/c with no log in c; c/T (a log in a denominator) is not a log term.
			if v, a := reachableLogCounts(n.Right, variable); v+a == 0 {
				return &ast.BinaryExpr{Op: n.Op, Left: recurse(n.Left, quotientCoefficient(coeff, n.Right)), Right: n.Right}
			}
		}
		return e
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: recurse(n.Expr, coeff)}
	case *ast.CallExpr:
		if !isUnaryLogCall(n) {
			return e
		}
		if coeff == nil || !exprMentionsSymbol(coeff, variable) || (locallyConstant != nil && locallyConstant(coeff)) {
			return &ast.CallExpr{Callee: n.Callee, Args: []ast.Expr{ast.NewCall("abs", n.Args[0])}}
		}
		return e
	default:
		return e
	}
}

// isUnaryLogCall reports a one-argument log/ln call.
func isUnaryLogCall(n *ast.CallExpr) bool {
	return n != nil && n.Callee != nil && (n.Callee.Name == "log" || n.Callee.Name == "ln") && len(n.Args) == 1
}

// reachableLogCounts counts the log/ln calls reachable from e through the traversal of
// wrapLogTermsWithCoefficient (sums, products, numerators, unary signs): varDependent of them take an
// argument that mentions the variable and others count the rest.
func reachableLogCounts(e ast.Expr, variable string) (varDependent, others int) {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			lv, lo := reachableLogCounts(n.Left, variable)
			rv, ro := reachableLogCounts(n.Right, variable)
			return lv + rv, lo + ro
		case ast.BinaryDiv:
			dv, do := reachableLogCounts(n.Right, variable)
			if dv+do > 0 {
				// a log in the denominator is not an additive log term; it makes the whole quotient
				// ambiguous, counted as a log of its own so that no side claims it
				return 1, 1
			}
			return reachableLogCounts(n.Left, variable)
		}
	case *ast.UnaryExpr:
		return reachableLogCounts(n.Expr, variable)
	case *ast.CallExpr:
		if isUnaryLogCall(n) {
			if exprMentionsSymbol(n.Args[0], variable) {
				return 1, 0
			}
			return 0, 1
		}
	}
	return 0, 0
}

// logFactorSide says which factor of a product holds the log term: 1 for the left, 2 for the right, 0
// when neither does or both do (log(x)*log(x) is not c*log(g)). A variable-dependent log decides first,
// so that log(2)*log(x) reads as the constant log(2) times log(x).
func logFactorSide(left, right ast.Expr, variable string) int {
	lv, lo := reachableLogCounts(left, variable)
	rv, ro := reachableLogCounts(right, variable)
	switch {
	case lv > 0 && rv > 0:
		return 0
	case lv > 0:
		return 1
	case rv > 0:
		return 2
	case lo > 0 && ro > 0:
		return 0
	case lo > 0:
		return 1
	case ro > 0:
		return 2
	}
	return 0
}

func productCoefficient(coeff, factor ast.Expr) ast.Expr {
	if coeff == nil {
		return factor
	}
	return ast.NewMul(coeff, factor)
}

func quotientCoefficient(coeff, divisor ast.Expr) ast.Expr {
	if coeff == nil {
		return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), divisor)
	}
	return ast.NewDiv(coeff, divisor)
}

// coefficientLocallyConstantAt reports whether the coefficient c of a log term is constant at the sample
// x0 to the accuracy that matters: pi*|c'(x0)| <= threshold, c' read off the central difference of the
// same step h as the comparison it serves. Where g < 0 the principal-branch derivative of c*log(g)
// exceeds the real-arithmetic one of c*log|g| by i*pi*c' (wrapAdditiveLogTermsInAbs), so for
// threshold = a tenth of the comparison tolerance the wrapped computation decides the comparison exactly
// as the principal-branch one would. c must evaluate at x0-h, x0 and x0+h; otherwise nothing is claimed.
func coefficientLocallyConstantAt(c ast.Expr, base map[string]float64, varKey string, x0, h, threshold float64) bool {
	value := func(xv float64) (float64, bool) {
		b := map[string]float64{varKey: xv}
		for k, v := range base {
			b[k] = v
		}
		val, err := evalNumericExprFloat64(c, b)
		if err != nil || math.IsNaN(val) || math.IsInf(val, 0) {
			return 0, false
		}
		return val, true
	}
	cm, ok1 := value(x0 - h)
	_, ok2 := value(x0)
	cp, ok3 := value(x0 + h)
	if !ok1 || !ok2 || !ok3 {
		return false
	}
	return math.Pi*math.Abs(cp-cm)/(2*h) <= threshold
}

// verifyAntiderivativeNumeric checks d/dx(answer) = integrand by central finite
// differences: it evaluates `answer` at x−h, x, x+h (and random values for any
// symbolic parameters) and compares (answer(x+h)−answer(x−h))/(2h) against
// integrand(x). This is a bounded safety/regression check for closed forms the
// symbolic verifier (VerifyByDifferentiation) cannot confirm — notably arcsin/log
// forms with nested radicals — and it avoids symbolic differentiation entirely
// (which can hang or mis-simplify on these expressions). It is not the proof of a
// generated primitive; exact theorem routes must still be certified by their exact
// substitution/integration chain.
//
// Branch cuts/poles of log/arcsin make `answer` non-smooth at isolated points; such
// points are detected by a large second difference and SKIPPED, so they never cause a
// false rejection. A passing numeric check is supporting evidence only; callers must
// not upgrade an otherwise uncertified primitive to a mathematical proof solely from
// this predicate.
func verifyAntiderivativeNumeric(integrand, answer, variable string, params []string) bool {
	return verifyAntiderivativeNumericVerdict(integrand, answer, variable, params) == numericDerivativePass
}

// numericDerivativeVerdict distinguishes a DECISIVE numeric disagreement from mere
// inability to sample. Callers holding an exact transformed-field certificate may
// accept on Abstain (no real samples exist, e.g. formally complex radicands) but must
// never ship a candidate the gate decisively rejects: an image-space certificate
// cannot see a global sign lost while CONSTRUCTING the image presentation
// (Ferratica-cwlz: sqrt(cot(2x)/cot(x)) shipped exactly negated through the
// certified tangent carrier).
type numericDerivativeVerdict uint8

const (
	numericDerivativeAbstain numericDerivativeVerdict = iota
	numericDerivativePass
	numericDerivativeFail
)

func verifyAntiderivativeNumericVerdict(integrand, answer, variable string, params []string) numericDerivativeVerdict {
	return verifyAntiderivativeNumericVerdictSampled(integrand, answer, variable, params, 0, 10, 800)
}

// verifyAntiderivativeNumericVerdictDense is the same real-sample check with four times the agreeing
// samples and its own sample sequence. verifyAntiderivativeNumericVerdict stops after 10 agreeing
// samples whose positions depend only on the string lengths, so a sign-carrier answer that is wrong on
// part of the real domain can pass when no sample lands there: the trig-carrier route shipped
// sqrt(sin(x)^2*cos(x)^2)/sin(x) for cos(x) in the primitive of 1/(csc(x)-sin(x))^(7/2), wrong on
// (pi/2, pi) (RUBI 4.7.7, Ferratica-3pgle). A route confirms a Pass with this check before
// accepting; any converged disagreement is a Fail, as in the base check.
func verifyAntiderivativeNumericVerdictDense(integrand, answer, variable string, params []string) numericDerivativeVerdict {
	return verifyAntiderivativeNumericVerdictSampled(integrand, answer, variable, params, 0x3c6ef372, 40, 2400)
}

func verifyAntiderivativeNumericVerdictSampled(integrand, answer, variable string, params []string, salt int64, want, maxTries int) numericDerivativeVerdict {
	integrandAST, e1 := parser.Parse(integrand)
	if len(e1) > 0 || integrandAST == nil {
		return numericDerivativeAbstain
	}
	// Root-sum answers (Sigma_{z: P = 0} c(z)*log(v)) are not parser syntax. Evaluating them via
	// evalRootSumAnswerReal keeps this gate DECISIVE on them instead of abstaining, which
	// previously made a correct answer read as "failed numeric derivative check".
	rootSumAnswer := answerHasRootSum(answer)
	var answerAST, originalAnswerAST ast.Expr
	answerNeedsPerSampleWrap := false
	if !rootSumAnswer {
		var e2 []parser.ParseError
		answerAST, e2 = parser.Parse(answer)
		if len(e2) > 0 || answerAST == nil {
			return numericDerivativeAbstain
		}
		originalAnswerAST = answerAST
		// Evaluate the log of an additive term c*log(g) of the CANDIDATE as c*log|g| where that does
		// not change the derivative: log(g) and log|g| have the same derivative g'/g, but log(negative)
		// is a real-domain error that would skip otherwise-valid sample points (the standard
		// antiderivative convention writes log(f) where the real form is log|f|). Without this,
		// answers with sign-changing log arguments (every per-pole C3 term) fail to verify.
		//
		// NOTHING ELSE IS REWRITTEN (Ferratica-vxfvl). The identity D(c*log g) - D(c*log|g|) =
		// i*pi*c' on g < 0 licenses the swap where c' = 0, or is negligible against the comparison
		// tolerance at the sample (decided per sample below). The integrand is never rewritten --
		// log(-1) must not become log(1) = 0 -- and a sample where it is a real-domain error is
		// skipped below, like any other undefined sample.
		answerAST = wrapAdditiveLogTermsInAbs(answerAST, variable, nil)
		sampleDependentCoefficients := false
		wrapAdditiveLogTermsInAbs(originalAnswerAST, variable, func(ast.Expr) bool {
			sampleDependentCoefficients = true
			return false
		})
		answerNeedsPerSampleWrap = sampleDependentCoefficients
	}

	rng := rand.New(rand.NewSource(0x5713 ^ int64(len(integrand)*131+len(answer)) ^ salt))
	// want agreeing, smooth, well-defined samples; maxTries is the budget across domain/branch-cut
	// rejections.
	const h = 1e-5
	// evalNumericExprFloat64 lowercases symbol names for lookup, so bind lowercased keys.
	varKey := strings.ToLower(variable)
	matched := 0
	for tries := 0; tries < maxTries && matched < want; tries++ {
		x0 := -2.0 + 4.0*rng.Float64()
		base := map[string]float64{}
		for _, p := range params {
			base[strings.ToLower(p)] = 0.5 + 2.0*rng.Float64() // positive parameter values
		}
		ib := map[string]float64{varKey: x0}
		for k, v := range base {
			ib[k] = v
		}
		iv, ierr := evalNumericExprFloat64(integrandAST, ib)
		if ierr != nil || math.IsNaN(iv) || math.IsInf(iv, 0) {
			continue
		}
		// The candidate as read at this sample. A log term whose coefficient depends on the variable is
		// read as c*log|g| only where pi*|c'(x0)| is a tenth of the comparison tolerance below
		// (wrapAdditiveLogTermsInAbs: the two readings then differ by less than the tolerance).
		sampleAnswerAST := answerAST
		if answerNeedsPerSampleWrap {
			threshold := 0.1 * 1e-4 * (1.0 + math.Abs(iv))
			sampleAnswerAST = wrapAdditiveLogTermsInAbs(originalAnswerAST, variable, func(c ast.Expr) bool {
				return coefficientLocallyConstantAt(c, base, varKey, x0, h, threshold)
			})
		}
		at := func(xv float64) (float64, bool) {
			b := map[string]float64{varKey: xv}
			for k, v := range base {
				b[k] = v
			}
			if rootSumAnswer {
				return evalRootSumAnswerReal(answer, variable, b)
			}
			val, err := evalNumericExprFloat64(sampleAnswerAST, b)
			if err != nil || math.IsNaN(val) || math.IsInf(val, 0) {
				return 0, false
			}
			return val, true
		}
		fm, ok1 := at(x0 - h)
		f0, ok2 := at(x0)
		fp, ok3 := at(x0 + h)
		if !ok1 || !ok2 || !ok3 {
			continue
		}
		// Skip non-smooth points (branch cut / nearby pole): a jump makes the second
		// difference O(1) instead of O(h^2).
		//
		// This threshold stays ABSOLUTE deliberately. Relaxing it to 1e-3*(1+|f0|) admits steep
		// samples it was correctly rejecting, and on
		// (-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2)) -- whose primitive carries
		// sqrt(tan(x)^2/4 - 1/16) and so has branch points inside the sample range -- those
		// admitted samples disagree and turn a previously verified answer into a rejection.
		// The false FAIL this function was fixed for is handled by the convergence check
		// below, which is the right instrument: it measures the error rather than widening the
		// gate that keeps unreliable samples out.
		if math.Abs(fp-2*f0+fm) > 1e-3 {
			continue
		}
		d1 := (fp - fm) / (2 * h)
		if math.Abs(iv) > 1e6 || math.Abs(d1) > 1e6 {
			continue
		}
		tol := 1e-4 * (1.0 + math.Abs(iv))
		if math.Abs(d1-iv) > tol {
			// A DISAGREEMENT IS ONLY EVIDENCE IF THE DIFFERENCE QUOTIENT IS RELIABLE HERE.
			// Near a pole of the integrand the central difference carries a truncation error
			// of order h^2 times the third derivative, which can exceed tol while the point is
			// still perfectly smooth: for INT dx/(x*sqrt(1+x^8)) the primitive behaves like
			// 8*log|x|, and at x ~ 1e-3 that error is ~0.27 against a tolerance of ~0.1 -- so a
			// CORRECT answer was reported as failed (Ferratica-45td).
			//
			// Richardson comparison MEASURES that error instead of guessing at it: for smooth
			// F the quotient at step 2h carries four times the truncation error, so a large gap
			// between the two means the derivative estimate is wrong, not the answer.
			fp2, ok4 := at(x0 + 2*h)
			fm2, ok5 := at(x0 - 2*h)
			if !ok4 || !ok5 {
				continue
			}
			d1Coarse := (fp2 - fm2) / (4 * h)
			if math.Abs(d1-d1Coarse) > tol {
				continue // unreliable sample: abstain on it rather than condemn the answer
			}
			// The estimate is CONVERGED and still disagrees: that is a genuine failure.
			//
			// Deliberately no "require a second disagreement" softening here. Several routes
			// select a candidate on "!= numericDerivativeFail", so making FAIL rarer does not
			// merely relax a report -- it changes which primitive is returned. Measured: with
			// that softening, (-3+cos(2*x))/(cos(x)^4*sqrt(4-cot(x)^2)) switched to a different
			// 711-character candidate that then failed verification, where the 935-character
			// one it had been selecting verifies.
			return numericDerivativeFail
		}
		matched++
	}
	if matched >= want {
		return numericDerivativePass
	}
	return numericDerivativeAbstain
}
