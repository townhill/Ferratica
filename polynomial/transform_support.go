package polynomial

import (
	"context"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"slices"
	"strings"
	"time"

	"ferratica/ast"
)

// Shared parts of the integral transforms that are found by rules or by a definite integral
// (laplace_rules.go, laplace_inverse_rules.go, fourier_rules.go, mellin_transform.go).

// TransformResult is a transform with what it needs.
type TransformResult struct {
	Result string
	// Conditions are the relations under which the result holds: those between the parameters, and the
	// region or the strip of the transform variable ("s > -2", for the real part of a complex s).
	Conditions []string
	// Note says in which sense the transform holds when that is not absolute convergence.
	Note string
}

// txIntegralLimit bounds one definite integral that a transform asks for.
const txIntegralLimit = 10 * time.Second

// txIntegral is the definite integral of integrand, with the facts in positive ("s", "s - 1") known to be
// positive besides the assumptions in force. It is declined after txIntegralLimit and for a divergent integral.
func txIntegral(integrand, variable, lower, upper string, positive ...string) (*DefiniteIntegralReport, bool) {
	v := newDfEnv()
	dfTry(v.knowAssumptions)
	for _, p := range positive {
		if u, ok := v.readForm(p); ok {
			v.know(u, dfPos)
		}
	}
	given := v.facts.list
	done := make(chan *DefiniteIntegralReport, 1)
	go func() {
		defer func() {
			if recover() != nil {
				done <- nil
			}
		}()
		report, err := definiteIntegrateGiven(integrand, variable, lower, upper, given, NoOpTracer{})
		if err != nil || report == nil || report.Convergence == DefiniteDivergent {
			report = nil
		}
		done <- report
	}()
	timer := time.NewTimer(txIntegralLimit)
	defer timer.Stop()
	select {
	case report := <-done:
		return report, report != nil
	case <-timer.C:
		return nil, false
	}
}

// txTidy is text in the normal form of definite_form.go, or as it is when the form cannot read it. The
// facts in positive are known to be positive.
func txTidy(text string, positive ...string) string {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return text
	}
	parsed = mapExprAST(parsed, func(e ast.Expr) ast.Expr {
		if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil && len(c.Args) == 1 && strings.EqualFold(c.Callee.Name, "digamma") {
			if r, rational := evalNumericRat(c.Args[0]); rational && r.Cmp(big.NewRat(1, 1)) == 0 {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: &ast.Symbol{Name: "EulerGamma"}} // DLMF 5.4.12
			}
		}
		return e
	})
	out := ast.Format(parsed)
	dfTry(func() {
		v := newDfEnv()
		v.knowAssumptions()
		for _, p := range positive {
			if u, ok := v.readForm(p); ok {
				v.know(u, dfPos)
			}
		}
		out = v.format(v.fromAST(parsed))
	})
	return out
}

// txSign is the sign of text when the assumptions in force decide it, and 0 otherwise.
func txSign(text string) (sign int) {
	dfTry(func() {
		v := newDfEnv()
		v.knowAssumptions()
		if u, ok := v.readForm(text); ok {
			sign = v.sign(u)
		}
	})
	return sign
}

func txIsZero(text string) bool {
	zero := false
	if _, ok := dfTry(func() {
		v := newDfEnv()
		if u, read := v.readForm(text); read {
			zero = u.isZero()
		}
	}); ok && zero {
		return true
	}
	return symbolicIsZero(text)
}

func txDiff(text, variable string, order int) (string, bool) {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return "", false
	}
	for range order {
		if e, err = (standaloneRealDiff{generalPower: true}).diff(e, variable); err != nil {
			return "", false
		}
		if e, err = parseStandaloneExpr(txTidy(ast.Format(e))); err != nil {
			return "", false
		}
	}
	return ast.Format(e), true
}

func txSub(text, symbol, value string) string {
	out, err := dsolveSubstituteSymbolRawString(text, symbol, "("+value+")")
	if err != nil {
		return text
	}
	return out
}

func txText(e ast.Expr) string { return ast.Format(e) }

func txParse(text string) ast.Expr {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return nil
	}
	return e
}

// txFactor is base^power, with power "" for 1.
type txFactor struct {
	base  ast.Expr
	power string
}

func (f txFactor) text() string {
	if f.power == "" {
		return "(" + txText(f.base) + ")"
	}
	return "(" + txText(f.base) + ")^(" + f.power + ")"
}

// txProduct is a function of variable read as coefficient * variable^power * exp(slope*variable) * rest.
type txProduct struct {
	variable    string
	coefficient []string
	power       []string
	slope       []string
	rest        []txFactor
}

func readTxProduct(e ast.Expr, variable string) *txProduct {
	p := &txProduct{variable: variable}
	p.take(e, "1")
	return p
}

func txJoin(parts []string, op, empty string) string {
	if len(parts) == 0 {
		return empty
	}
	return txTidy("(" + strings.Join(parts, ")"+op+"(") + ")")
}

func (p *txProduct) coef() string { return txJoin(p.coefficient, "*", "1") }
func (p *txProduct) pow() string  { return txJoin(p.power, "+", "0") }
func (p *txProduct) rate() string { return txJoin(p.slope, "+", "0") }

// wholeText is variable^power*rest.
func (p *txProduct) wholeText() string {
	power := p.pow()
	switch {
	case power == "0":
		return p.restText()
	case len(p.rest) == 0:
		return p.variable + "^(" + power + ")"
	}
	return p.variable + "^(" + power + ")*" + p.restText()
}

func (p *txProduct) restText() string {
	parts := make([]string, len(p.rest))
	for i, f := range p.rest {
		parts[i] = f.text()
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

// take multiplies the product by e^power for a real exponent that does not hold the variable. Factors are only split
// where the identity holds for principal values on variable > 0: integer powers of products, and positive
// numbers taken out of a root.
func (p *txProduct) take(e ast.Expr, power string) {
	v := p.variable
	raised := func(base string) string {
		if power == "1" {
			return base
		}
		return "(" + base + ")^(" + power + ")"
	}
	if !containsVariable(e, v) {
		p.coefficient = append(p.coefficient, raised(txText(e)))
		return
	}
	exponent, numeric := evalNumericRatMust(power)
	integer := numeric && exponent.IsInt()
	times := func(q string) string { return txTidy("(" + power + ")*(" + q + ")") }
	switch n := e.(type) {
	case *ast.Symbol:
		p.power = append(p.power, power)
		return
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus && integer {
			p.coefficient = append(p.coefficient, raised("-1"))
			p.take(n.Expr, power)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			right := power
			if n.Op == ast.BinaryDiv {
				right = times("-1")
			}
			positive := func(side ast.Expr) bool { r, ok := evalNumericRat(side); return ok && r.Sign() > 0 }
			if integer || positive(n.Left) || positive(n.Right) {
				p.take(n.Left, power)
				p.take(n.Right, right)
				return
			}
		case ast.BinaryPow:
			if isEulerSymbolExpr(n.Left) {
				p.take(ast.NewCall("exp", n.Right), power)
				return
			}
			_, onVariable := n.Left.(*ast.Symbol)
			if !containsVariable(n.Right, v) && (integer || onVariable) { // t > 0
				p.take(n.Left, times(txText(n.Right)))
				return
			}
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			break
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			if _, onVariable := n.Args[0].(*ast.Symbol); integer || onVariable {
				p.take(n.Args[0], times("1/2"))
				return
			}
			if c := readTxProduct(n.Args[0], v); len(c.rest) == 0 && c.rate() == "0" && c.pow() != "0" {
				if r, ok := evalNumericRatMust(c.coef()); ok && r.Sign() > 0 {
					p.coefficient = append(p.coefficient, "("+c.coef()+")^("+times("1/2")+")")
					p.power = append(p.power, times("("+c.pow()+")/2"))
					return
				}
			}
		case "exp":
			if a, b, ok := affineExpr(n.Args[0], v); ok && integer {
				p.slope = append(p.slope, times(txText(a)))
				if !affineExprIsZero(b, v) {
					p.coefficient = append(p.coefficient, "exp("+times(txText(b))+")")
				}
				return
			}
			if integer && power != "1" {
				p.rest = append(p.rest, txFactor{base: ast.NewCall("exp", txParse(times(txText(n.Args[0]))))})
				return
			}
		}
	}
	if power == "1" {
		power = ""
	}
	p.rest = append(p.rest, txFactor{base: e, power: power})
}

// txMergeConditions joins lists of conditions, without repeats, and keeps the strongest of the numerical bounds on
// variable from each side.
func txMergeConditions(variable string, lists ...[]string) []string {
	var out []string
	bound := map[string]*big.Rat{}
	for _, list := range lists {
		for _, c := range list {
			fields := strings.Fields(c)
			if len(fields) == 3 && fields[0] == variable && (fields[1] == ">" || fields[1] == "<") {
				if r, ok := evalNumericRatMust(fields[2]); ok {
					old := bound[fields[1]]
					if old == nil || fields[1] == ">" && r.Cmp(old) > 0 || fields[1] == "<" && r.Cmp(old) < 0 {
						bound[fields[1]] = r
					}
					continue
				}
			}
			if !slices.Contains(out, c) {
				out = append(out, c)
			}
		}
	}
	for _, op := range []string{">", "<"} {
		if r := bound[op]; r != nil {
			out = append(out, variable+" "+op+" "+formatRat(r))
		}
	}
	return out
}

// txCondition is "text > 0" with the symbols on one side and a number on the other where that is possible.
// holds is true when nothing has to be stated, and false together with an empty text when it is false.
func txPositive(text string) (condition string, holds bool) {
	text = txTidy(text)
	if r, ok := evalNumericRatMust(text); ok {
		return "", r.Sign() > 0
	}
	switch txSign(text) {
	case 1:
		return "", true
	case -1:
		return "", false
	}
	condition = text + " > 0"
	dfTry(func() {
		v := newDfEnv()
		u, ok := v.readForm(text)
		if !ok {
			return
		}
		v.assume(u, dfPos)
		if _, relations := v.conditions(); len(relations) == 1 {
			condition = relations[0]
		}
	})
	return condition, true
}

// txPoint gives the symbols of the texts, other than those in skip, values under which the conditions hold.
func txPoint(texts, conditions []string, skip ...string) (map[string]string, bool) {
	var names []string
	for _, text := range append(slices.Clone(texts), conditions...) {
		for _, side := range strings.FieldsFunc(text, func(r rune) bool { return strings.ContainsRune("<>=!", r) }) {
			symbols, _, err := ExprSymbolsString(side)
			if err != nil {
				return nil, false
			}
			for _, s := range symbols {
				if _, constant := IsBuiltinConstantName(s); !constant && s != "EulerGamma" && !slices.Contains(names, s) && !slices.Contains(skip, s) {
					names = append(names, s)
				}
			}
		}
	}
	values := []string{"13/10", "7/10", "19/10", "3/10", "-3/5", "29/10", "-17/10", "41/10"}
	for shift := range len(values) * len(values) {
		point := map[string]string{}
		for i, n := range names {
			k := shift + i
			if i > 0 {
				k = shift/len(values) + i
			}
			point[n] = values[k%len(values)]
		}
		if slices.ContainsFunc(conditions, func(c string) bool { return !txHolds(c, point, skip) }) {
			continue
		}
		return point, true
	}
	return nil, false
}

// txHolds evaluates a relation between real numbers. One about a skipped variable is not looked at.
func txHolds(condition string, point map[string]string, skip []string) bool {
	for _, op := range []string{">=", "<=", "!=", ">", "<"} {
		left, right, found := strings.Cut(condition, op)
		if !found {
			continue
		}
		symbols, _, err := ExprSymbolsString(left + "+(" + right + ")")
		if err != nil {
			return false
		}
		if slices.ContainsFunc(symbols, func(s string) bool { return slices.Contains(skip, s) && point[s] == "" }) {
			return true
		}
		d, ok := txValue("("+left+")-("+right+")", point)
		if !ok {
			return false
		}
		switch op {
		case ">", ">=":
			return real(d) > 0
		case "<", "<=":
			return real(d) < 0
		}
		return cmplx.Abs(d) > 1e-12
	}
	return false
}

func txValue(text string, point map[string]string) (complex128, bool) {
	for name, value := range point {
		text = txSub(text, name, value)
	}
	number := func(text string) (complex128, bool) {
		value, ok := dsolveNumericValue(text, "", map[string]complex128{})
		return value, ok && !cmplx.IsNaN(value) && !cmplx.IsInf(value)
	}
	e := txParse(text)
	if e == nil {
		return 0, false
	}
	// abs, sign and heaviside of a number are read here: dsolveNumericValue has the functions of an ODE only.
	known := true
	e = mapExprAST(e, func(n ast.Expr) ast.Expr {
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || len(c.Args) != 1 {
			return n
		}
		absolute, step := c.Callee.Name == "abs", laplaceStepCallName(c.Callee.Name)
		if !absolute && !step && !isSignCallName(c.Callee.Name) {
			return n
		}
		inside, ok := number(txText(c.Args[0]))
		if !ok || imag(inside) != 0 || real(inside) == 0 {
			known = false
			return n
		}
		positive := real(inside) > 0
		switch {
		case absolute && positive:
			return c.Args[0]
		case absolute:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: c.Args[0]}
		case positive:
			return oneExprAST()
		case step:
			return txParse("0")
		}
		return txParse("-1")
	})
	if !known {
		return 0, false
	}
	text = strings.ReplaceAll(txText(e), "(0+1i)", "i")
	if value, ok := number(text); ok {
		return value, true
	}
	return number(txTidy(text)) // 0/sqrt(-1) and the like
}

// txCheckLimit bounds one quadrature of a check.
const txCheckLimit = 1500 * time.Millisecond

// txQuadrature is the integral of a real integrand at a point, by quadrature.
func txQuadrature(integrand, variable, lower, upper string, point map[string]string) (float64, bool) {
	for name, value := range point {
		integrand = txSub(integrand, name, value)
	}
	integrand = txSub(integrand, "EulerGamma", "0.57721566490153286")
	ctx, cancel := context.WithTimeout(context.Background(), txCheckLimit)
	defer cancel()
	res, err := NIntegrateRanges(ctx, integrand, []IntegrationRange{{variable, lower, upper}})
	if err != nil || res.Rough || res.ErrorEstimate > 1e-6*(1+math.Abs(res.Value)) {
		return 0, false
	}
	return res.Value, true
}

// txRefuted reports that a quadrature of the real integrand contradicts value at a point: a second line of defence
// against a wrong branch. It is false when either cannot be computed.
func txRefuted(integrand, value, variable, lower, upper string, point map[string]string) bool {
	want, ok := txQuadrature(integrand, variable, lower, upper, point)
	if !ok {
		return false
	}
	got, ok := txValue(value, point)
	return ok && cmplx.Abs(got-complex(want, 0)) > 1e-5*(1+math.Abs(want))
}

func txDeclined(what string) error {
	return declineCommand("%s", fmt.Sprintf("no rule was found for this %s, and the integral that defines it was not found either", what))
}

// txErfc writes 1 - erf(u) as erfc(u) where that makes text shorter.
func txErfc(text string) string {
	e := txParse(text)
	if e == nil {
		return text
	}
	const place = "erfcvalue"
	var arguments []string
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && c.Callee.Name == "erf" && len(c.Args) == 1 {
			if u := txText(c.Args[0]); !slices.Contains(arguments, u) {
				arguments = append(arguments, u)
			}
		}
		return n
	})
	for _, u := range arguments {
		replaced := mapExprAST(txParse(text), func(n ast.Expr) ast.Expr {
			if c, ok := n.(*ast.CallExpr); ok && c.Callee != nil && c.Callee.Name == "erf" && len(c.Args) == 1 && txText(c.Args[0]) == u {
				return ast.NewSub(oneExprAST(), ast.NewVariable(place))
			}
			return n
		})
		candidate := strings.ReplaceAll(txTidy(txText(replaced)), place, "erfc("+u+")")
		if len(candidate) < len(text) {
			text = candidate
		}
	}
	return text
}

// txSum adds the parts: in the normal form when that is shorter than the parts one after the other.
func txSum(parts []string) string {
	var b strings.Builder
	for i, part := range parts {
		switch {
		case i == 0:
			b.WriteString(part)
		case strings.HasPrefix(part, "-") && len(dsolveAdditiveTerms(part)) == 1:
			b.WriteString(" - " + part[1:])
		default:
			b.WriteString(" + " + part)
		}
	}
	plain := TidyDisplayString(b.String())
	if tidy := txTidy(plain); len(tidy) < len(plain) {
		return tidy
	}
	return plain
}
