package polynomial

// h(x)*P^(k/2) with deg(P) <= 2 and three or more poles that have parameters of their own (Ferratica-qxosg):
// 1/((c+d*x)*(e+f*x)*(g+h*x)*sqrt(a+b*x^2)).
//
// With y = sqrt(P) - sqrt(p2)*x (Euler; y = sqrt(P) when p2 = 0) every element of K(x, sqrt(P)) is a rational function of
// y, and "rational functions always have elementary integrals" (Bronstein, Symbolic Integration I, Chapter 2, p.35).
// Integrating the summands of the partial fraction of h one by one therefore loses nothing
// (integrate_nested_radical_odd_part.go), and each of them carries the parameters of one pole and of P only. The undivided
// integrand carries all of them: with five or more parameters in the poles neither the Euler image over K(sqrt(p2)) nor the
// exact core finished on it, and with fewer they took up to minutes for a root sum or an Appell function. So this route runs
// before them. With one or two such poles they keep their answers.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	symbolicPoleMethod = "symbolic-pole-partial-fractions"
	symbolicPoleReason = "R(x)*sqrt(P), deg(P) <= 2, with three or more poles that contain different parameters: the partial fraction of R is integrated term by term (every term is elementary, Bronstein Ch.2 p.35, through Euler's substitution), and the sum is verified by complex AD against the integrand."
	// symbolicPoleMinParts is the number of coprime factors with different parameters from which on the route runs.
	symbolicPoleMinParts = 3
)

func symbolicPolePartialFractionOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || !strings.Contains(expr, "^") && !strings.Contains(expr, "sqrt") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	integrand, ok := readRationalTimesQuadraticRoot(parsed, variable)
	if !ok {
		return nil, false
	}
	parts, ok := symbolicPoleParts(integrand, variable)
	if !ok {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	// The displayed factors come first, each split by its parameters: x*(1+x) is one part and two poles, and a displayed
	// product may be expanded.
	var factors []*PolyOverField
	for _, f := range nrbDisplayedFactors(parsed, variable) {
		if finer, ok := splitByParameterContent(f, variable); ok {
			factors = append(factors, finer...)
		} else {
			factors = append(factors, f)
		}
	}
	tower := &nrbTower{variable: variable}
	answer, ok := tower.integrateOddPart(integrand, append(factors, parts...), params, opts)
	if !ok {
		return nil, false
	}
	text := sfbpKey(answer)
	if containsNamedSpecialFunction(text) { // every term is elementary: an answer in other functions comes from a detour
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, text, variable)
	if !ver.Certifies() {
		return nil, false
	}
	if bppfRefutedOnRealAxis(symbolicPoleMethod, expr, text, variable, opts, parsed) || !certifiesWithEulerRestored(expr, text, variable, opts.eulerAlias) {
		return nil, false
	}
	out := sfbpOutcome(expr, variable, opts, user, text, ver, symbolicPoleMethod, "Partial Fractions over the Symbolic Poles", symbolicPoleReason)
	out.Certificate.Engine = "service-preexact-candidate" // the route runs before the exact core
	return out, true
}

// symbolicPoleParts is splitByParameterContent of the denominator without the factors it shares with the radicand, which
// bring no parameters of their own; ok = false for fewer than symbolicPoleMinParts parts.
func symbolicPoleParts(integrand nrbOdd, variable string) ([]*PolyOverField, bool) {
	den, err := PolyMVToPolyOverFieldSafe(integrand.cofactor.Den, variable)
	radicand, errP := rationalToPolyOverFieldExact(integrand.radicand, variable)
	if err != nil || errP != nil {
		return nil, false
	}
	for den.Degree() >= symbolicPoleMinParts {
		shared, err := PolyGCD(den, radicand)
		if err != nil || shared == nil {
			return nil, false
		}
		if shared = normalizePolyOverFieldInput(shared); shared.Degree() <= 0 {
			break
		}
		quotient, rem, err := PolyDivide(den, shared)
		if err != nil || !rem.IsZero() {
			return nil, false
		}
		den = normalizePolyOverFieldInput(quotient)
	}
	if den.Degree() < symbolicPoleMinParts {
		return nil, false
	}
	parts, ok := splitByParameterContent(den, variable)
	return parts, ok && len(parts) >= symbolicPoleMinParts
}

// readRationalTimesQuadraticRoot reads a product of rational factors and half-integer powers of ONE polynomial P of degree
// 1 or 2 as cofactor*sqrt(P) or cofactor/sqrt(P). P^(k/2) = P^((k-+1)/2)*P^(+-1/2) holds on every branch.
func readRationalTimesQuadraticRoot(e ast.Expr, variable string) (nrbOdd, bool) {
	cofactor, halves := NewRationalOne(), int64(0)
	var radicand *RationalFunc
	var read func(e ast.Expr, sign int64) bool
	read = func(e ast.Expr, sign int64) bool {
		if b, ok := e.(*ast.BinaryExpr); ok {
			switch b.Op {
			case ast.BinaryMul:
				return read(b.Left, sign) && read(b.Right, sign)
			case ast.BinaryDiv:
				return read(b.Left, sign) && read(b.Right, -sign)
			}
		}
		if base, power, ok := splitRadicalFactor(e); ok && containsVariable(base, variable) {
			p, ok := pwcRationalFunc(base)
			if !ok || power.Denom().Cmp(big.NewInt(2)) != 0 || !power.Num().IsInt64() || radicand != nil && !radicand.Sub(p).IsZero() {
				return false
			}
			radicand, halves = p, halves+sign*power.Num().Int64()
			return true
		}
		c, ok := pwcRationalFunc(e)
		if !ok || c.IsZero() {
			return false
		}
		if sign < 0 {
			c = c.Inv()
		}
		cofactor = cofactor.Mul(c)
		return true
	}
	if !read(e, 1) || radicand == nil || halves%2 == 0 {
		return nrbOdd{}, false
	}
	p, err := rationalToPolyOverFieldExact(radicand, variable)
	if err != nil || p.Degree() < 1 || p.Degree() > 2 {
		return nrbOdd{}, false
	}
	over := halves < 0
	if over {
		halves++
	} else {
		halves--
	}
	return nrbOdd{cofactor.Mul(rfIntPower(radicand, halves/2)).Simplify(), radicand, over}, true
}
