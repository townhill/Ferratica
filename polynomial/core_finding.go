package polynomial

// core_finding.go (Ferratica-zm7jq).
//
// What the exact core found, for the string pipeline that integrates the request again after it. An
// obstruction or an answer applies to this integrand and its nonzero constant multiples only: a
// summand or another subproblem starts from coreOpen.

type coreFinding uint8

const (
	// coreOpen: the core decided nothing the pipeline may rely on.
	coreOpen coreFinding = iota
	// coreObstructed: the core proved that no elementary antiderivative exists.
	coreObstructed
	// coreAnswered: the core holds an antiderivative it certified and that prints in the request's
	// own symbols (certifiedCoreAnswerFor).
	coreAnswered
)

// After the core has certified an answer, parallel integration is a matter of presentation only: it often
// finds a shorter form, ((1/4)*x^2-1/4)*2*arctanh(x) + x/2 for x*arctanh(x). It then runs where it is quick:
//   - on small integrands: at most parallelFormMaxGenerators generators, and at most parallelFormMaxTerms
//     terms in the numerator and the denominator together;
//   - on integrands of any size in one generator alone, without x. These are the rational functions of
//     sin(x) and cos(x), or of exp(x), and its form is the one to print: (1/3)*sin(x)*cos(x)^2 + ... for
//     cos(x)^3*(1+i*tan(x)) in place of a quotient of polynomials in tan(x/2).
//
// On other integrands it used to run into the request's time limit with the answer already in hand. The
// bounds are counts and not a time, so that the same request prints the same answer on every machine.
const (
	parallelFormMaxGenerators = 2
	parallelFormMaxTerms      = 12
)

// leavesSearchOpen reports whether parallel integration may still run on the integrand rf of field.
//
// Parallel integration (Bronstein, Ch. 10) guesses the denominator, the degree and the logarithms of an
// elementary antiderivative and solves for the constants. "It is in fact heuristic rather than
// algorithmic, as it can fail both in theory and practice to compute elementary antiderivatives"
// (p. 297). The core runs the recursive algorithm of Ch. 5 to 9. When that has proved that no elementary
// antiderivative exists, no guess can succeed. When it has certified one by differentiation, a guess can
// only find another spelling.
//
// On d/dx (log(tan(x)+2)/(1+log(log(x+1)+2))) the core had its answer in 0.1 s and the search then took
// over a minute.
func (f coreFinding) leavesSearchOpen(rf *RationalFunc, field *DifferentialField) bool {
	switch f {
	case coreObstructed:
		return false
	case coreAnswered:
		if len(field.Extensions) == 1 && !polyMVDependsOnVar(rf.Num, field.BaseVar) && !polyMVDependsOnVar(rf.Den, field.BaseVar) {
			return true
		}
		return len(field.Extensions) <= parallelFormMaxGenerators && rationalFuncTermCount(rf) <= parallelFormMaxTerms
	}
	return true
}

// knownFinding hands a finding to the request for another spelling of the same integrand. It names that
// spelling: options are copied for images and pieces of many kinds, and a finding about f says nothing
// about them.
type knownFinding struct {
	expr, variable string
	finding        coreFinding
}

func (k *knownFinding) about(expr, variable string) coreFinding {
	if k == nil || k.expr != expr || k.variable != variable {
		return coreOpen
	}
	return k.finding
}

// carryObstruction is the adjustment (integrateInnerOutcomeWith) for an inner request that integrates
// text, a function equal to the integrand of failed up to a constant factor and the choice of branches.
// An elementary antiderivative of one would be an elementary antiderivative of the other, so an
// obstruction the core proved for failed holds for text. Only the obstruction is carried. The inner
// request still runs its core and the special-function routes, which is what it was made for.
func carryObstruction(failed *IntegrationOutcome, text, variable string) func(*IntegrateOptions) {
	if failed == nil || failed.finding != coreObstructed {
		return nil
	}
	return func(inner *IntegrateOptions) {
		inner.known = &knownFinding{expr: text, variable: variable, finding: coreObstructed}
	}
}

// sameFunctionAs returns the options for the request (to, toVar), whose integrand has an elementary
// antiderivative exactly when that of (from, fromVar) has one. A finding about the first is restated for
// the second; without one the options are returned as they are.
func (o *IntegrateOptions) sameFunctionAs(from, fromVar, to, toVar string) *IntegrateOptions {
	finding := o.known.about(from, fromVar)
	if finding == coreOpen {
		return o
	}
	image := *o
	image.known = &knownFinding{expr: to, variable: toVar, finding: finding}
	return &image
}
