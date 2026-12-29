package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// dependentLogSpecializationMaxAnswerLen bounds the answers rebuilt by
// dependentLogSpecializationDefect. A dependent-log constant only arises from two logarithms of
// related arguments, which keeps such answers short; longer ones (RootSum and large algebraic
// answers) are left to the other acceptance checks rather than rebuilt here. This is a cost bound
// on WHICH answers get the extra check, never a verdict: an unchecked answer is unaffected.
const dependentLogSpecializationMaxAnswerLen = 4000

// distinctVariableLogArguments counts the distinct arguments depending on variable among the log
// calls of e. Fewer than two means no dependent-log constant can arise when e is rebuilt.
func distinctVariableLogArguments(e ast.Expr, variable string) int {
	seen := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.CallExpr:
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "log") && len(n.Args) == 1 && exprDependsOnVariable(n.Args[0], variable) {
				seen[ast.Format(n.Args[0])] = true
			}
			for _, a := range n.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		}
	}
	walk(e)
	return len(seen)
}

// integrandHasDependentLogConstants reports whether building the integrand creates a dependent-log
// constant. Only then can the integration have treated such a constant c as generic, which is the
// sole source of the defect dependentLogSpecializationDefect looks for; without it the answer's
// field is never built here. Building an arbitrary ANSWER string is not bounded (its dependent-log
// certification runs IsConstantInField GCDs): on a trig-carrier image of the RUBI corpus that build
// ran for over an hour inside the final-outcome veto (TestTrigCarrierRubiCorpusEndToEnd), while the
// integrand has already been built once by the integration itself (Ferratica-0y53q.1).
func integrandHasDependentLogConstants(expr, variable string, params []string) bool {
	expr = strings.TrimSpace(expr)
	if expr == "" || !strings.Contains(expr, "log(") && !strings.Contains(expr, "ln(") {
		return false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	fb := NewFieldBuilderWithParams(variable, params)
	if _, err := fb.Build(parsed); err != nil {
		return false
	}
	return len(fb.dependentLogConstants) > 0
}

// dependentLogSpecializationDefect reports whether a rendered antiderivative is undefined on a
// region where one of the locally constant terms c = log(a) − Σ r_i·log(a_i) it involves takes
// one of its admissible values (Ferratica-0y53q.1).
//
// The builder writes a dependent logarithm as Σ r_i t_i + c with c a constant symbol (Bronstein
// printed p.285: c = t − v ∈ Const). Integration then runs over Q(c) with c generic, so the answer
// is an identity in Q(c)(x, t, …) and stays valid at a value c₀ exactly when no denominator (and
// no log argument) of the answer vanishes at c₀. On principal branches c is NOT generic: by
// dependentLogConstantClass it is 0 or transcendental when K = 1, and always transcendental when
// K is another rational. A nonzero polynomial with algebraic coefficients in ONE such c can vanish
// only at c = 0, so the test is exact: substitute c = 0 for each K = 1 constant and require every
// denominator and log argument of the rebuilt answer to stay nonzero. Denominators that mix several
// locally constant terms (or one with another transcendental constant such as π or log 2), or that
// involve a constant whose class is unknown, are not decided and count as defects, so the answer
// is withheld rather than shipped unchecked.
//
// Example: ∫ dx/(x·log(x)·log(x²)) comes out as (log(log x) − log(log x + c/2))/c with
// c = log(x²) − 2·log(x), which is 0/0 for Re x > 0 although the integrand is defined there.
func dependentLogSpecializationDefect(answer, variable string, params []string) (string, bool) {
	answer = strings.TrimSpace(answer)
	if answer == "" || strings.Count(answer, "log(") < 2 || isNonElementaryOutputString(answer) {
		return "", false
	}
	if len(answer) > dependentLogSpecializationMaxAnswerLen || strings.Contains(answer, "RootSum") || strings.Contains(answer, "Σ") {
		return "", false
	}
	// An answer with a polylogarithm is not rebuilt. Until the builder learned the polylog tower
	// (Ferratica-xd4pd) Build failed on such an answer and this check ended there; since
	// then it builds one primitive extension per dilogarithm, each with a dependency solve over
	// the parametric constant field, and on a four-dilogarithm answer with two parameter radicals
	// that solve does not return (RUBI 3.3 row 94, log(g*(a+b*x+c*x^2)^n)/(d+e*x+f*x^2)). Like the
	// length bound above this is a cost bound on WHICH answers get the extra check, never a
	// verdict: the answer stays subject to the other acceptance checks.
	// Both spellings, polylog(2, z) and PolyLog(2, z): the second went past this guard, and RUBI 3 row 615,
	// (h*x)^(1/2)*(a+b*log(c*(d+e*x^2)^p))/(f+g*x), took between 9 s and more than 150 s (Ferratica-2j83o).
	if strings.Contains(strings.ToLower(answer), "polylog(") {
		return "", false
	}
	parsed, errs := parser.Parse(answer)
	if len(errs) > 0 || parsed == nil || distinctVariableLogArguments(parsed, variable) < 2 {
		return "", false
	}
	fb := NewFieldBuilderWithParams(variable, params)
	built, err := fb.Build(parsed)
	if err != nil || built == nil || len(fb.dependentLogConstants) == 0 {
		return "", false
	}
	if defect, bad := fb.dependentLogDenominatorDefect(built.Den, "a denominator"); bad {
		return defect, true
	}
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionLog || ext.Operand == nil {
			continue
		}
		what := "the log argument " + fb.FormatWithSubstitution(ext.Operand.String())
		if defect, bad := fb.dependentLogDenominatorDefect(ext.Operand.Num, what); bad {
			return defect, true
		}
		if defect, bad := fb.dependentLogDenominatorDefect(ext.Operand.Den, "a denominator of "+what); bad {
			return defect, true
		}
	}
	return "", false
}

// dependentLogDenominatorDefect decides whether p, which must not vanish, can vanish at an
// admissible value of the dependent-log constants it contains.
func (fb *FieldBuilder) dependentLogDenominatorDefect(p *PolyMV, what string) (string, bool) {
	if p == nil || p.IsZero() {
		return "", false
	}
	var dependent []string
	var otherTranscendental []string
	for _, v := range collectPolyVariables(p) {
		if _, ok := fb.dependentLogConstants[v]; ok {
			dependent = append(dependent, v)
			continue
		}
		if fb.Field.DerivOp == nil || !fb.Field.DerivOp.ConstantVars[v] || fb.Parameters[v] {
			continue
		}
		if fb.Field.GetAlgebraicConstant(v) != nil {
			continue
		}
		if _, builderConstant := fb.VarToExpr[v]; builderConstant {
			otherTranscendental = append(otherTranscendental, v)
		}
	}
	if len(dependent) == 0 {
		return "", false
	}
	if fb.hasParameterOnlyCoefficient(p) {
		return "", false
	}
	display := func(v string) string { return fb.FormatWithSubstitution(v) }
	if len(dependent) > 1 || len(otherTranscendental) > 0 {
		return fmt.Sprintf("%s of the answer involves the locally constant term %s together with other transcendental constants, so whether it vanishes on some region is not decided", what, display(dependent[0])), true
	}
	c := dependent[0]
	switch fb.dependentLogConstants[c] {
	case dependentLogConstantTranscendental:
		return "", false
	case dependentLogConstantMayVanish:
		atZero := substituteVarInPolyMV(p, c, rationalZero)
		if atZero == nil || IsZeroInField(atZero.Simplify(), fb.Field) {
			return fmt.Sprintf("%s of the answer vanishes identically where the locally constant term %s is 0, so the answer is undefined on that region", what, display(c)), true
		}
		return "", false
	default:
		return fmt.Sprintf("%s of the answer involves the locally constant term %s, whose values are not determined", what, display(c)), true
	}
}

// hasParameterOnlyCoefficient reports whether p, read as a polynomial in the non-constant variables of the field
// (x, log x, ...), has a coefficient that is a nonzero polynomial in the declared parameters alone. Such a p cannot
// vanish on a region whatever values the locally constant terms take: the non-constant variables are algebraically
// independent over the constants, so p = 0 on an open set forces every coefficient to 0, and that coefficient is
// nonzero for generic parameters. Example: d + e*log(f*x^m) = d + e*(m*t + c) with t = log x and c dependent has
// the coefficient e*m of t (RUBI 3.1.5, Ferratica-qbjtu).
func (fb *FieldBuilder) hasParameterOnlyCoefficient(p *PolyMV) bool {
	if p == nil || p.IsZero() || fb.Field == nil || fb.Field.DerivOp == nil {
		return false
	}
	type mono struct {
		exps map[string]int
		coef *big.Rat
	}
	var monos []mono
	var flatten func(q *PolyMV, exps map[string]int)
	flatten = func(q *PolyMV, exps map[string]int) {
		if q == nil || q.IsZero() {
			return
		}
		if q.IsConstant() {
			if q.Const == nil || q.Const.Sign() == 0 {
				return
			}
			cp := make(map[string]int, len(exps))
			for k, v := range exps {
				cp[k] = v
			}
			monos = append(monos, mono{exps: cp, coef: new(big.Rat).Set(q.Const)})
			return
		}
		for t := q.Head; t != nil; t = t.Next {
			next := make(map[string]int, len(exps)+1)
			for k, v := range exps {
				next[k] = v
			}
			if t.Exp != 0 {
				next[q.Var] += t.Exp
			}
			flatten(t.Coeff, next)
		}
	}
	flatten(p, map[string]int{})
	key := func(exps map[string]int, keep func(string) bool) string {
		names := make([]string, 0, len(exps))
		for v, e := range exps {
			if e != 0 && keep(v) {
				names = append(names, fmt.Sprintf("%s^%d", v, e))
			}
		}
		sort.Strings(names)
		return strings.Join(names, "*")
	}
	nonConstant := func(v string) bool { return !fb.Field.DerivOp.ConstantVars[v] }
	full := map[string]*big.Rat{}
	group := map[string]string{}
	clean := map[string]bool{}
	for _, m := range monos {
		k := key(m.exps, func(string) bool { return true })
		if full[k] == nil {
			full[k] = new(big.Rat)
			g := key(m.exps, nonConstant)
			group[k] = g
			if _, seen := clean[g]; !seen {
				clean[g] = true
			}
			for v, e := range m.exps {
				if e != 0 && !nonConstant(v) && !fb.Parameters[v] {
					clean[g] = false
				}
			}
		}
		full[k].Add(full[k], m.coef)
	}
	nonzero := map[string]bool{}
	for k, c := range full {
		if c.Sign() != 0 {
			nonzero[group[k]] = true
		}
	}
	for g, ok := range clean {
		if ok && nonzero[g] {
			return true
		}
	}
	return false
}
