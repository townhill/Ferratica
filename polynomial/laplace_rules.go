package polynomial

import (
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// Laplace transforms beyond the tables of laplace_transform.go, by rules and by the integral itself:
//
//	L{t^p}             = Gamma(p+1)/s^(p+1), p > -1
//	L{exp(a*t)*f(t)}   = F(s - a)
//	L{t^n*f(t)}        = (-1)^n*F^(n)(s)
//	L{f(t)/t}          = the integral of F from s to oo, when f(t)/t is integrable at 0
//	L{besselj(n,a*t)}  = (r-s)^n/(a^n*r), r = sqrt(s^2+a^2), n = 0, 1, ...   (Debnath-Bhatta Table B-4)
//	L{besseli(n,a*t)}  = (s-r)^n/(a^n*r), r = sqrt(s^2-a^2), s > abs(a)
//
// and otherwise the definite integral of exp(-s*t)*f(t) over t > 0 for s > 0. Every answer comes with its
// region for real s, which stands for the real part of a complex s, and is compared with a quadrature.

// LaplaceWithConditions is LaplaceString, with the conditions of an answer that the rules of this file found.
func LaplaceWithConditions(expr, timeVar, transformVar string) (TransformResult, error) {
	out, err := laplaceTables(expr, timeVar, transformVar)
	if err == nil {
		return TransformResult{Result: out}, nil
	}
	timeVar = normalizeStandaloneVariable(timeVar, "t")
	transformVar, nameErr := transformOutputVariable("laplace", "transform variable", transformVar, "s", timeVar, expr)
	parsed, parseErr := parseStandaloneExpr(expr)
	if nameErr != nil || parseErr != nil {
		return TransformResult{}, err
	}
	if holdsCases(parsed) {
		return TransformResult{}, declineCommand("%s", err.Error())
	}
	r := laplaceRules{t: timeVar, s: transformVar}
	res, ok := r.transform(parsed, 0)
	if !ok {
		return TransformResult{}, declineCommand("%s", err.Error())
	}
	res.Conditions = txMergeConditions(transformVar, res.Conditions)
	res.Result = strings.ReplaceAll(res.Result, "(0+1i)", "i")
	if res.Conditions, err = OpenConditions(res.Conditions); err != nil {
		return TransformResult{}, err
	}
	return res, nil
}

type laplaceRules struct{ t, s string }

const laplaceRulesMaxDepth = 6

// transform is the transform of e with its conditions, which include the region of s.
func (r laplaceRules) transform(e ast.Expr, depth int) (TransformResult, bool) {
	if depth > laplaceRulesMaxDepth {
		return TransformResult{}, false
	}
	p := readTxProduct(e, r.t)
	res, ok := r.product(p, depth)
	if !ok {
		terms := dsolveAdditiveTermsAST(e)
		if len(terms) < 2 {
			return TransformResult{}, false
		}
		var parts []string
		var conditions []string
		for _, term := range terms {
			one, found := r.known(term, depth+1)
			if !found {
				return TransformResult{}, false
			}
			parts = append(parts, one.Result)
			conditions = append(conditions, one.Conditions...)
		}
		return TransformResult{Result: txSum(parts), Conditions: conditions}, true
	}
	if r.refuted(txText(e), res) {
		return TransformResult{}, false
	}
	return res, true
}

// known is the transform by the tables, for a function whose growth is known, or by the rules.
func (r laplaceRules) known(e ast.Expr, depth int) (TransformResult, bool) {
	if rates, ok := exponentialRates(e, r.t); ok {
		if out, err := laplaceTables(txText(e), r.t, r.s); err == nil {
			return TransformResult{Result: out, Conditions: r.region(rates...)}, true
		}
	}
	return r.transform(e, depth)
}

// region is s > rate for each of the rates.
func (r laplaceRules) region(rates ...string) []string {
	out := make([]string, len(rates))
	for i, rate := range rates {
		out[i] = r.s + " > " + txTidy(rate)
	}
	return out
}

func (r laplaceRules) refuted(function string, res TransformResult) bool {
	point, ok := txPoint([]string{res.Result, function}, res.Conditions, r.t)
	return ok && txRefuted("exp(-"+r.s+"*"+r.t+")*("+function+")", res.Result, r.t, "0", "oo", point)
}

func (r laplaceRules) product(p *txProduct, depth int) (TransformResult, bool) {
	coefficient, power, slope := p.coef(), p.pow(), p.rate()
	shifted := slope != "0"
	finish := func(res TransformResult) (TransformResult, bool) {
		if shifted { // F(s - a), and s - a in the region
			res.Result = txSub(res.Result, r.s, txTidy(r.s+"-("+slope+")"))
			for i, c := range res.Conditions {
				if bound, own := strings.CutPrefix(c, r.s+" > "); own {
					res.Conditions[i] = r.region("(" + bound + ")+(" + slope + ")")[0]
				}
			}
		}
		if coefficient != "1" {
			res.Result = "(" + coefficient + ")*(" + res.Result + ")"
		}
		if coefficient != "1" || shifted {
			res.Result = txTidy(res.Result, r.s+"-("+slope+")")
		}
		return res, true
	}
	if len(p.rest) == 0 {
		return r.powerOfTime(coefficient, power, slope)
	}
	rest := txParse(p.restText())
	if rest == nil {
		return TransformResult{}, false
	}
	exponent, numeric := evalNumericRatMust(power)
	if power == "0" {
		if out, ok := r.bessel(rest); ok {
			return finish(out)
		}
	}
	if numeric && exponent.IsInt() && exponent.Sign() < 0 {
		quotient := rest
		if exponent.Cmp(big.NewRat(-1, 1)) != 0 {
			quotient = txParse(p.restText() + "*" + r.t + "^(" + formatRat(new(big.Rat).Add(exponent, big.NewRat(1, 1))) + ")")
		}
		if out, ok := r.quotientByTime(quotient, depth); ok {
			return finish(out)
		}
	}
	if report, ok := txIntegral("exp(-"+r.s+"*"+r.t+")*"+p.wholeText(), r.t, "0", "oo", r.s); ok {
		return finish(TransformResult{Result: txErfc(txTidy(report.Value, r.s)),
			Conditions: append(slices.Clone(report.Conditions), r.s+" > 0")})
	}
	if numeric && exponent.IsInt() && exponent.Sign() > 0 && exponent.Num().IsInt64() && exponent.Num().Int64() < 20 {
		if out, ok := r.known(rest, depth+1); ok {
			n := int(exponent.Num().Int64())
			if d, ok := txDiff(out.Result, r.s, n); ok {
				if n%2 == 1 {
					d = "-(" + d + ")"
				}
				return finish(TransformResult{Result: txTidy(d, r.s), Conditions: out.Conditions})
			}
		}
	}
	if shifted || coefficient != "1" || power != "0" {
		if out, ok := r.sumOf(rest, power, depth); ok {
			return finish(out)
		}
	}
	return TransformResult{}, false
}

// sumOf is the transform of t^power*rest for a rest that is a sum.
func (r laplaceRules) sumOf(rest ast.Expr, power string, depth int) (TransformResult, bool) {
	terms := dsolveAdditiveTermsAST(rest)
	if len(terms) < 2 {
		return TransformResult{}, false
	}
	parts := make([]string, len(terms))
	for i, term := range terms {
		parts[i] = r.t + "^(" + power + ")*(" + txText(term) + ")"
	}
	return r.transform(txParse(strings.Join(parts, "+")), depth+1)
}

// powerOfTime is the transform of coefficient*t^power*exp(slope*t).
func (r laplaceRules) powerOfTime(coefficient, power, slope string) (TransformResult, bool) {
	next := txTidy("(" + power + ")+1")
	condition, holds := txPositive(next)
	if !holds {
		return TransformResult{}, false // not integrable at 0
	}
	var conditions []string
	if condition != "" {
		conditions = append(conditions, condition)
	}
	numerator, base := txGamma(next), r.s
	if coefficient != "1" {
		numerator = txTidy("(" + coefficient + ")*" + numerator)
	}
	if slope != "0" {
		base = "(" + txTidy(r.s+"-("+slope+")") + ")"
	}
	return TransformResult{Result: TidyDisplayString("(" + numerator + ")/" + base + "^(" + next + ")"),
		Conditions: append(conditions, r.region(slope)...)}, true
}

// txGamma is Gamma(text), as a number for a positive integer and with sqrt(pi) for half of an odd one (DLMF 5.4.1, 5.4.6).
func txGamma(text string) string {
	q, ok := evalNumericRatMust(text)
	if !ok || q.Sign() <= 0 || q.Cmp(big.NewRat(40, 1)) > 0 {
		return "gamma(" + text + ")"
	}
	value, half := big.NewRat(1, 1), big.NewRat(1, 2)
	one := big.NewRat(1, 1)
	at := new(big.Rat).Set(q)
	for at.Cmp(one) > 0 {
		at.Sub(at, one)
		value.Mul(value, at)
	}
	switch {
	case at.Cmp(one) == 0:
		return formatRat(value)
	case at.Cmp(half) == 0:
		return "(" + formatRat(value) + ")*sqrt(pi)"
	}
	return "gamma(" + text + ")"
}

func (r laplaceRules) bessel(e ast.Expr) (TransformResult, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 2 {
		return TransformResult{}, false
	}
	name := strings.ToLower(call.Callee.Name)
	order, numeric := evalNumericRat(call.Args[0])
	a, b, linear := affineExpr(call.Args[1], r.t)
	if name != "besselj" && name != "besseli" || !numeric || !order.IsInt() || order.Sign() < 0 || !linear || !affineExprIsZero(b, r.t) {
		return TransformResult{}, false
	}
	n, rate := formatRat(order), txTidy(txText(a))
	sign, first, second := "+", "R-"+r.s, []string{r.s + " > 0"}
	if name == "besseli" {
		sign, first, second = "-", r.s+"-R", r.region("abs("+rate+")")
	}
	root := "sqrt(" + r.s + "^2" + sign + "(" + txTidy("("+rate+")^2") + "))"
	text := "1/R"
	switch {
	case n == "1":
		text = "(" + first + ")/((" + rate + ")*R)"
	case n != "0":
		text = "(" + first + ")^" + n + "/((" + rate + ")^" + n + "*R)"
	}
	text = strings.ReplaceAll(text, "R", root)
	return TransformResult{Result: TidyDisplayString(strings.ReplaceAll(text, "("+rate+")^"+n, "("+txTidy("("+rate+")^"+n)+")")), Conditions: second}, true
}

// quotientByTime is the transform of f(t)/t for f with a known transform F: the integral of F from s to oo.
// By Fubini's theorem it needs f(t)/t to be integrable at 0; here f(t)/t has a finite limit there.
func (r laplaceRules) quotientByTime(f ast.Expr, depth int) (TransformResult, bool) {
	rates, ok := exponentialRates(f, r.t)
	if !ok {
		return TransformResult{}, false
	}
	at0, err := LimitString("("+txText(f)+")/"+r.t, r.t, "0", "+")
	if err != nil || txInfinite(at0) {
		return TransformResult{}, false
	}
	if _, finite := txValue(at0, nil); !finite {
		if point, ok := txPoint([]string{at0}, nil); !ok {
			return TransformResult{}, false
		} else if _, finite = txValue(at0, point); !finite {
			return TransformResult{}, false
		}
	}
	F, ok := r.known(f, depth+1)
	if !ok {
		return TransformResult{}, false
	}
	G, ok := dsolveAntiderivative(F.Result, r.s)
	if !ok {
		return TransformResult{}, false
	}
	top, err := LimitString(G, r.s, "oo")
	if err != nil || txInfinite(top) {
		return TransformResult{}, false
	}
	conditions := append(F.Conditions, r.region(rates...)...)
	return TransformResult{Result: txTidy("("+top+")-("+G+")", r.s), Conditions: conditions}, true
}

// txInfinite reports a limit that is no number.
func txInfinite(limit string) bool {
	lower := strings.ToLower(limit)
	return strings.Contains(lower, "oo") || strings.Contains(lower, "inf") || strings.Contains(lower, "undefined")
}

// exponentialRates are numbers a_i such that e is bounded by a power of t times the sum of exp(a_i*t) for large t, and
// is integrable on every finite interval beyond 0 as far as its factors show. ok is false when they are not known.
func exponentialRates(e ast.Expr, t string) (list []string, ok bool) {
	if terms := dsolveAdditiveTermsAST(e); len(terms) > 1 {
		for _, term := range terms {
			own, known := exponentialRates(term, t)
			if !known {
				return nil, false
			}
			for _, rate := range own {
				list = largerRates(list, rate)
			}
		}
		return list, true
	}
	rate, ok := exponentialRate(e, t)
	return []string{rate}, ok
}

// largerRates adds a rate to a list, which keeps only those that no other is known to reach.
func largerRates(list []string, rate string) []string {
	sign := func(a, b string) int {
		d := txTidy("(" + a + ")-(" + b + ")")
		if r, rational := evalNumericRatMust(d); rational {
			return r.Sign()
		}
		return txSign(d)
	}
	for _, old := range list {
		if old == rate || sign(rate, old) < 0 {
			return list
		}
	}
	return append(slices.DeleteFunc(list, func(old string) bool { return sign(rate, old) > 0 }), rate)
}

// exponentialRate is the only rate of a product.
func exponentialRate(e ast.Expr, t string) (rate string, ok bool) {
	p := readTxProduct(e, t)
	rates := slices.Clone(p.slope)
	for _, f := range p.rest {
		if f.power != "" {
			n, whole := evalNumericRatMust(f.power)
			if !whole || !n.IsInt() || n.Sign() < 0 {
				return "", false
			}
		}
		call, isCall := f.base.(*ast.CallExpr)
		if !isCall {
			if len(dsolveAdditiveTermsAST(f.base)) < 2 {
				return "", false
			}
			all, known := exponentialRates(f.base, t)
			if !known || len(all) != 1 {
				return "", false
			}
			own := all[0]
			if f.power != "" {
				own = "(" + own + ")*(" + f.power + ")"
			}
			rates = append(rates, own)
			continue
		}
		if call.Callee == nil || len(call.Args) == 0 {
			return "", false
		}
		a, b, linear := affineExpr(call.Args[len(call.Args)-1], t)
		if !linear || !affineExprIsZero(b, t) && call.Callee.Name != "sin" && call.Callee.Name != "cos" {
			return "", false
		}
		switch strings.ToLower(call.Callee.Name) {
		case "sin", "cos", "erf", "erfc", "besselj", "log", "ln", "si", "arctan", "atan":
			if txSign(txText(a)) == 0 {
				if _, rational := evalNumericRat(a); !rational && len(call.Args) == 1 && strings.Contains(txText(a), "i") {
					return "", false
				}
			}
		case "sinh", "cosh":
			own := "abs(" + txText(a) + ")"
			if f.power != "" {
				own += "*(" + f.power + ")"
			}
			rates = append(rates, own)
		default:
			return "", false
		}
	}
	return txJoin(rates, "+", "0"), true
}
