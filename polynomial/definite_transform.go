package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
)

// Definite integrals by a theorem that gives the value without an antiderivative: the Beta integrals
// (definite_beta.go), the integral of log(Gamma) over unit intervals (definite_log_gamma.go), the
// Mellin and Laplace transforms of the Bessel functions (definite_bessel_mellin.go) and Legendre's form
// of the elliptic integral of the first kind (definite_legendre.go).
//
// Every family reads the integrand as a product coefficient * x^m * (other factors) by identities of
// the principal values (dtReader.product), takes its parameters into the normal form of definite_form.go
// and proves each hypothesis of its theorem from the facts about the symbols, or states it as a
// condition of the answer (dfEnv.requirePositive). A hypothesis that the facts exclude ends the family:
// no value is given to a divergent integral. Nothing here matches an integrand by its text.

// dtFactor is base^exp for a base that holds the variable of integration and a real exponent that does
// not.
type dtFactor struct {
	base ast.Expr
	exp  *dfForm
}

// dtProduct is coefficient * x^power * (the factors in rest).
type dtProduct struct {
	coefficient *dfForm
	power       *dfForm
	rest        []dtFactor
}

// dtAnswer is the value a family found.
type dtAnswer struct {
	value *dfForm
	// improper: a bound is infinite or the integrand is not bounded on the interval.
	improper bool
	// first: no antiderivative is worth looking for, and the answer is given before the other routes.
	first bool
	// absolute: the integral converges absolutely, so that a quadrature may be compared with the value.
	absolute bool
	// formula names the theorem, for the trace.
	formula string
}

// dtReader holds one integral for the families. Its facts are those given about the symbols; what a
// family assumes is added to them.
type dtReader struct {
	v            *dfEnv
	variable     string
	parsed       ast.Expr
	lower, upper string
}

func newDtReader(parsed ast.Expr, variable, lower, upper string, given []dfFact) *dtReader {
	v := newDfEnv()
	v.knowAssumedIntegers()
	v.facts.set(append([]dfFact(nil), given...))
	return &dtReader{v: v, variable: variable, parsed: parsed, lower: lower, upper: upper}
}

// real reads an expression without the variable that must be real for real symbols.
func (r *dtReader) real(e ast.Expr) *dfForm {
	u := r.v.fromAST(e)
	r.needReal(u)
	return u
}

func (r *dtReader) needReal(u *dfForm) {
	if u.hasSymbol(r.variable) || !r.v.isReal(u) {
		r.v.fail("a parameter of the integrand is not known to be real")
	}
}

// product reads e as a product. The rules are identities of the principal values on x > 0:
//
//   - (u*w)^n = u^n*w^n and (u^r)^n = u^(r*n) for an integer n;
//   - (x^r)^s = x^(r*s) for real r and s, because x^r is positive;
//   - sqrt(u)^s = u^(s/2): the logarithm of the principal square root is half the principal logarithm.
//
// Any other factor with the variable is kept as it is, with its exponent.
func (r *dtReader) product(e ast.Expr) *dtProduct {
	p := &dtProduct{coefficient: dfOneForm, power: dfZeroForm}
	r.take(p, e, dfOneForm)
	return p
}

func (r *dtReader) take(p *dtProduct, e ast.Expr, exp *dfForm) {
	v := r.v
	v.tick(1)
	if !containsSymbolName(e, r.variable) {
		p.coefficient = v.mul2(p.coefficient, v.power(v.fromAST(e), exp))
		return
	}
	q, whole := exp.rat()
	whole = whole && q.IsInt()
	switch n := e.(type) {
	case *ast.Symbol:
		p.power = v.add(p.power, exp)
		return
	case *ast.UnaryExpr:
		if whole && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) {
			if n.Op == ast.UnaryMinus && q.Num().Bit(0) == 1 {
				p.coefficient = v.neg(p.coefficient)
			}
			r.take(p, n.Expr, exp)
			return
		}
	case *ast.BinaryExpr:
		switch {
		case n.Op == ast.BinaryMul && whole:
			r.take(p, n.Left, exp)
			r.take(p, n.Right, exp)
			return
		case n.Op == ast.BinaryDiv && whole:
			r.take(p, n.Left, exp)
			r.take(p, n.Right, v.neg(exp))
			return
		case n.Op == ast.BinaryPow && !containsSymbolName(n.Right, r.variable) && (whole || isSymbol(n.Left, r.variable)):
			r.take(p, n.Left, v.mul2(r.real(n.Right), exp))
			return
		}
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 && ast.FunctionKey(n.Callee.Name, 1) == "sqrt" {
			r.take(p, n.Args[0], v.scale(exp, dfHalfRat))
			return
		}
	}
	p.rest = append(p.rest, dtFactor{e, exp})
}

// halfLine reports the bounds 0 and +oo.
func (r *dtReader) halfLine() bool {
	return isZeroBound(r.lower) && isInfiniteBound(r.upper) && !strings.HasPrefix(strings.TrimSpace(r.upper), "-")
}

// finite reads two finite bounds, which are real and do not hold the variable.
func (r *dtReader) finite() (lo, hi *dfForm, ok bool) {
	if isInfiniteBound(r.lower) || isInfiniteBound(r.upper) {
		return nil, nil, false
	}
	lo, okLo := r.v.readForm(r.lower)
	hi, okHi := r.v.readForm(r.upper)
	if !okLo || !okHi {
		return nil, nil, false
	}
	r.needReal(lo)
	r.needReal(hi)
	return lo, hi, true
}

// same reports u = w.
func (r *dtReader) same(u, w *dfForm) bool { return r.v.sub(u, w).isZero() }

const dtGammaShiftLimit = 64

// gamma is Gamma(u). At a negative rational that is no integer it is written with a value at a positive
// argument, Gamma(u) = Gamma(u + 1)/u (NIST Handbook 5.5.1); at a pole the computation ends.
func (r *dtReader) gamma(u *dfForm) *dfForm {
	v := r.v
	q, numeric := u.rat()
	if !numeric {
		return v.call("Gamma", []*dfForm{u})
	}
	if q.IsInt() && q.Sign() <= 0 {
		v.fail("the Gamma function has a pole at a parameter of the formula")
	}
	if q.Cmp(big.NewRat(-dtGammaShiftLimit, 1)) < 0 {
		return v.call("Gamma", []*dfForm{u})
	}
	divisor := big.NewRat(1, 1)
	q = new(big.Rat).Set(q)
	for q.Sign() < 0 {
		divisor.Mul(divisor, q)
		q.Add(q, dfOneRat)
	}
	return v.scale(v.call("Gamma", []*dfForm{dfRatForm(q)}), new(big.Rat).Inv(divisor))
}

// reciprocalGamma is 1/Gamma(u), an entire function: 0 at the poles of Gamma.
func (r *dtReader) reciprocalGamma(u *dfForm) *dfForm {
	if q, numeric := u.rat(); numeric && q.IsInt() && q.Sign() <= 0 {
		return dfZeroForm
	}
	return r.v.inv(r.gamma(u))
}

// betaValue is B(p, q) = Gamma(p)*Gamma(q)/Gamma(p + q) for positive p and q (NIST Handbook 5.12.1).
// When p + q is a positive integer n, Gamma(q) = (n-1-p)*...*(1-p)*Gamma(1-p) (5.5.1) and
// Gamma(p)*Gamma(1-p) = pi/sin(pi*p) (5.5.3) give a value without Gamma. That form is used for a rational
// p whose Gamma value is not elementary, and for a symbolic p when n = 1: then 0 < p < 1 by the
// hypotheses and the sine is not 0.
func (r *dtReader) betaValue(p, q *dfForm) *dfForm {
	v := r.v
	sum := v.add(p, q)
	if n, whole := sum.rat(); whole && n.IsInt() && n.Sign() > 0 && n.Cmp(big.NewRat(dtGammaShiftLimit, 1)) <= 0 {
		rational, numeric := p.rat()
		if numeric && rational.Denom().Cmp(big.NewInt(2)) > 0 || !numeric && n.Cmp(dfOneRat) == 0 {
			out := v.div(dfPiForm, v.call("sin", []*dfForm{v.mul2(dfPiForm, p)}))
			count := n.Num().Int64()
			for j := int64(1); j < count; j++ {
				out = v.mul2(out, v.sub(dfIntForm(j), p))
			}
			return v.scale(out, new(big.Rat).SetFrac(big.NewInt(1), factorialBigInt(int(count-1))))
		}
	}
	return v.mul(r.gamma(p), r.gamma(q), v.inv(r.gamma(sum)))
}

// refuted compares the value with a double-exponential quadrature of the integrand at sample values of
// the symbols that satisfy the facts and the conditions. It can only reject: where the evaluator lacks
// a function or the quadrature does not settle, nothing is concluded.
func (r *dtReader) refuted(a *dtAnswer) bool {
	v := r.v
	lo, hi, bounded := r.finiteOrHalfLine()
	if !bounded {
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(r.parsed, names)
	a.value.symbols(names)
	for _, u := range []*dfForm{lo, hi} {
		if u != nil {
			u.symbols(names)
		}
	}
	for _, known := range []string{r.variable, "pi", "π", "e", "E", "i", "I"} {
		delete(names, known)
	}
	value := v.sumAST(a.value)
	for _, point := range v.samplePoints(dfSortedNames(names), 3) {
		exact, ok := dfNumeric(value, point)
		if !ok {
			continue
		}
		from, to := 0.0, math.Inf(1)
		if hi != nil {
			start, okStart := dfNumeric(v.sumAST(lo), point)
			end, okEnd := dfNumeric(v.sumAST(hi), point)
			if !okStart || !okEnd || imag(start) != 0 || imag(end) != 0 || real(start) >= real(end) {
				continue
			}
			from, to = real(start), real(end)
		}
		at := map[string]float64{}
		for name, x := range point {
			at[name] = x
		}
		integrand := func(x float64) (complex128, bool) {
			at[r.variable] = x
			out, ok := dfNumericDual(r.parsed, r.variable, at)
			return out.v, ok
		}
		approx, estimate, ok := dfDoubleExponential(integrand, from, to)
		if ok && cmplx.Abs(approx-exact) > 1e-6*(1+cmplx.Abs(approx))+100*estimate {
			return true
		}
	}
	return false
}

// finiteOrHalfLine gives the bounds as forms, nil and nil for the half-line from 0.
func (r *dtReader) finiteOrHalfLine() (lo, hi *dfForm, ok bool) {
	if r.halfLine() {
		return nil, nil, true
	}
	if _, done := dfTry(func() { lo, hi, ok = r.finite() }); !done {
		return nil, nil, false
	}
	return lo, hi, ok
}

// dtFamilies are the families, each a method that returns nil for an integrand of another shape and
// aborts (dfAbort) when a hypothesis fails.
var dtFamilies = []func(*dtReader) *dtAnswer{
	(*dtReader).logGamma,
	(*dtReader).beta,
	(*dtReader).besselMellin,
}

// definiteByDirectFormula answers an integral by one of the families. With first set it answers only
// where a family says that the other routes should not be tried before it, and never an integrand of
// the curated exact library, whose answers stay as they are.
func definiteByDirectFormula(expr, variable, lower, upper string, given []dfFact, tracer Tracer, first bool) (*DefiniteIntegralReport, bool) {
	return definiteByFamilies(dtFamilies, expr, variable, lower, upper, given, tracer, first)
}

func definiteByFamilies(families []func(*dtReader) *dtAnswer, expr, variable, lower, upper string, given []dfFact, tracer Tracer, first bool) (*DefiniteIntegralReport, bool) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil || astHasRootOfCall(parsed) || !containsSymbolName(parsed, variable) {
		return nil, false
	}
	for _, family := range families {
		r := newDtReader(parsed, variable, lower, upper, given)
		var answer *dtAnswer
		if _, ok := dfTry(func() { answer = family(r) }); !ok || answer == nil || first && !answer.first {
			continue
		}
		if first && definiteCuratedLibraryMatches(parsed, variable, lower, upper) {
			return nil, false
		}
		var report *DefiniteIntegralReport
		if _, ok := dfTry(func() {
			needs, relations := r.v.conditions()
			report = &DefiniteIntegralReport{Value: r.v.format(answer.value), Method: DefiniteMethodCuratedFamily, Conditions: relations, needs: needs}
		}); !ok {
			continue
		}
		if answer.absolute {
			rejected := false
			if _, ok := dfTry(func() { rejected = r.refuted(answer) }); !ok || rejected {
				continue
			}
		}
		if answer.improper {
			report.Convergence = DefiniteConvergent
		}
		tracer.PushSection("Direct Formula")
		tracer.AddStep("Theorem", answer.formula, report.Value)
		if len(report.Conditions) > 0 {
			tracer.AddStep("Conditions", "The hypotheses of the theorem that the facts about the symbols do not settle.", strings.Join(report.Conditions, ", "))
		}
		tracer.PopSection()
		return report, true
	}
	return nil, false
}

// definiteCuratedLibraryMatches reports whether the curated exact library answers the integral.
func definiteCuratedLibraryMatches(parsed ast.Expr, variable, lower, upper string) bool {
	upperExpr, err := parseStandaloneExpr(upper)
	if err != nil {
		return false
	}
	_, ok, err := definiteIntegrateSpecialCasesStringParsed(normalizeDefiniteIntegrand(parsed), variable, lower, upper, upperExpr)
	return ok && err == nil
}
