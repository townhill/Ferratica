package polynomial

// Integration by parts over arctan and arccot when the cofactor carries a non-integer power (RUBI 5.3.4,
// 5.3.3, 5.4, batch 25):
//
//	x^m*(c+a^2*c*x^2)^3*arctan(a*x),   (e+f*x)^m*(a+b*arctan(c+d*x)).
//
// The theta substitution (integrate_inverse_trig_substitution.go) turns x^m into tan(theta)^m, which no
// route reads; the log-polylog reduction (inverse_hyperbolic_log_polylog.go) needs a rational cofactor.
// By parts needs neither (Bronstein, Symbolic Integration I, the product rule):
//
//	int G*w^j dx = V*w^j - j*int V*D(w)*w^(j-1) dx,   V = int G dx,
//
// with D arctan(u) = D u/(1+u^2) and D arccot(u) = -D u/(1+u^2) (NIST Handbook 4.24.7, 4.24.9), so each
// step lowers the power of w and the last remainder is free of w: x^(m+k)/(1+a^2*x^2) is a binomial,
// answered in 2F1 by the pipeline (integrate_binomial_hypergeometric.go). The reduction is the one of the
// special-function engine (integrate_special_function_by_parts.go), which reads arctan and arccot as atoms
// only under the internal spellings icbpArctanName and icbpArccotName: this route renames the user's calls,
// runs the engine, and renames the answer back. Nothing is rewritten in between, so no branch is chosen.
//
// ACCEPTANCE. The answer is checked against the ORIGINAL integrand (inverseTrigSubstitutionCheck:
// branch-aware complex AD for special functions, the both-sign rendered match otherwise). A decline is
// "not handled", never a verdict. Post-failure only, after the theta substitution and the log-polylog
// reduction, and only for an integrand with a power of non-integer exponent, where those decline.

import (
	"fmt"
	"math/big"
	"os"
	"regexp"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// The internal spellings of arctan and arccot read by the special-function engine (sfbpAtomOf). Lower
// case: sfbpAtomOf compares lower-cased names.
const (
	icbpArctanName = "icbparctan"
	icbpArccotName = "icbparccot"
	icbpAsinhName  = "icbpasinh"
	icbpAcoshName  = "icbpacosh"
	icbpAtanhName  = "icbpatanh"
	icbpAcothName  = "icbpacoth"
)

var icbpInternalName = regexp.MustCompile(`\b(icbparctan|icbparccot|icbpasinh|icbpacosh|icbpatanh|icbpacoth)\(`)

// icbpCircularName maps the spellings of arctan, arccot, asinh and acosh to their internal names, or "".
// asinh and acosh have the algebraic derivatives D u/sqrt(1+u^2) and D u/(sqrt(u-1)*sqrt(u+1)) (NIST
// Handbook 4.37.1-4.37.2 on the principal branches; RUBI 7.1, 7.2: x^m*(d+c^2*d*x^2)^k*(a+b*asinh(c*x))).
func icbpCircularName(name string) string {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "arctan", "atan":
		return icbpArctanName
	case "arccot", "acot":
		return icbpArccotName
	case "asinh", "arcsinh", "arsinh":
		return icbpAsinhName
	case "acosh", "arccosh", "arcosh":
		return icbpAcoshName
	case "atanh", "arctanh", "artanh":
		return icbpAtanhName
	case "acoth", "arccoth", "arcoth":
		return icbpAcothName
	}
	return ""
}

// icbpPublicName is the user's spelling written back for an internal name.
var icbpPublicName = map[string]string{icbpArctanName: "arctan", icbpArccotName: "arccot", icbpAsinhName: "asinh",
	icbpAcoshName: "acosh", icbpAtanhName: "atanh", icbpAcothName: "acoth"}

// icbpRename returns e with every arctan/arccot call of the variable under its internal spelling, and the
// number of calls renamed. A call whose argument is not a rational function of the variable is refused.
func icbpRename(e ast.Expr, variable string) (ast.Expr, int, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && containsVariable(n, variable) {
			if internal := icbpCircularName(n.Callee.Name); internal != "" {
				// A rational argument, or a monomial c*x^n with a symbolic n (x^m*asinh(a*x^n), RUBI 7.1.2: the
				// remainder x^(m+n)/sqrt(1+a^2*x^(2n)) is a binomial in x^(2n)).
				if len(n.Args) != 1 || !(lpRationalInX(n.Args[0], variable) || icbpMonomialArgument(n.Args[0], variable)) {
					return nil, 0, false
				}
				return ast.NewCall(internal, cloneExprAST(n.Args[0])), 1, true
			}
		}
		args := make([]ast.Expr, len(n.Args))
		count := 0
		for i, a := range n.Args {
			r, c, ok := icbpRename(a, variable)
			if !ok {
				return nil, 0, false
			}
			args[i], count = r, count+c
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, count, true
	case *ast.BinaryExpr:
		l, cl, okL := icbpRename(n.Left, variable)
		r, cr, okR := icbpRename(n.Right, variable)
		if !okL || !okR {
			return nil, 0, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, cl + cr, true
	case *ast.UnaryExpr:
		inner, c, ok := icbpRename(n.Expr, variable)
		if !ok {
			return nil, 0, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, c, true
	}
	return cloneExprAST(e), 0, true
}

// icbpHasNonIntegerPower reports a power of an x-dependent base whose exponent is not an integer literal:
// a symbolic exponent (x^m) or a fractional one.
func icbpHasNonIntegerPower(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) && !containsVariable(n.Right, variable) {
			if r, ok := extractSimpleRationalLiteral(n.Right); !ok || r == nil || !r.IsInt() {
				return true
			}
		}
		return icbpHasNonIntegerPower(n.Left, variable) || icbpHasNonIntegerPower(n.Right, variable)
	case *ast.UnaryExpr:
		return icbpHasNonIntegerPower(n.Expr, variable)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && containsVariable(n, variable) {
			return true
		}
		for _, a := range n.Args {
			if icbpHasNonIntegerPower(a, variable) {
				return true
			}
		}
	}
	return false
}

// icbpRestore writes the internal spellings back as arctan and arccot.
func icbpRestore(text string) string {
	return icbpInternalName.ReplaceAllStringFunc(text, func(m string) string {
		return icbpPublicName[strings.TrimSuffix(m, "(")] + "("
	})
}

// inverseTangentByPartsFallbackOutcome is the post-failure route of integrateExprPipeline (arctan/arccot; the
// arcsin/arccos route of batch 24 is inverseCircularByPartsFallbackOutcome).
func inverseTangentByPartsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	// A last resort for the request itself, never for another route's sub-integral. A sub-integral that
	// re-enters through the string API (the constant-radical rewrite) arrives with fresh options, so
	// nestedWork does not see it: the by-parts remainder of (a+b*atanh(sqrt(1-c*x)/sqrt(1+c*x)))/(1-c^2*x^2)
	// reached this route three requests deep and ground on a parametric compositum integral for minutes,
	// where the atanh route answers in seconds once the remainder is declined (RUBI 7.3.5 line 32,
	// Ferratica-15dkt).
	if routeFramesOnStack(innerOutcomeFuncName) > 0 {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !icbpHasNonIntegerPower(parsed, variable) {
		return nil, false
	}
	// The batch-15 Appell by-parts route owns its exact case (m+1) + n*(p+1) = 0 (integrate_appell_by_parts.go):
	// decline it here, so the chain reaches that route as before.
	if _, _, ver, ok := appellByPartsAnswer(parsed, variable); ok && ver != nil && ver.Certifies() {
		return nil, false
	}
	// k*T^m*(a + b*w) with T affine and m symbolic: the closed 2F1 of the atanh/acoth/arctan by-parts route
	// (ihbpAffinePower, inverse_hyperbolic_algebraic_by_parts.go) is the simpler answer, and that route runs
	// only as a last resort further down the chain; try it here first.
	if icbpAffinePowerShape(parsed, variable) {
		if out, okA := inverseHyperbolicAlgebraicByPartsFallbackOutcome(expr, variable, failed, opts, user); okA {
			return out, true
		}
	}
	renamed, count, ok := icbpRename(parsed, variable)
	if !ok || count == 0 {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	internal, ok := sfbpRunWith(renamed, variable, params, true)
	if !ok || strings.TrimSpace(internal) == "" {
		return nil, false
	}
	answer := icbpRestore(internal)
	if icbpInternalName.MatchString(answer) || strings.Contains(answer, "icbp") {
		return nil, false
	}
	ver, accepted := inverseTrigSubstitutionCheck(expr, answer, variable)
	if !accepted {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "inverse-circular-by-parts refuted on %q: %s\n", expr, answer)
		}
		return nil, false
	}
	if ver == nil || !ver.Certifies() {
		ver = newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)")
	}
	reason := "By parts over arctan/arccot with D arctan(u) = D u/(1+u^2), D arccot(u) = -D u/(1+u^2) (NIST Handbook " +
		"4.24.7, 4.24.9), the remainders integrated by the pipeline; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "inverse-circular-by-parts", "Inverse Circular Integration by Parts", reason), true
}

// sfbpExpLogsToPowers writes exp(c1*log(u1) + ... + ck*log(uk)), every c free of the variable, as the
// product u1^c1*...*uk^ck. Exact on every branch: exp(a + b) = exp(a)*exp(b), and exp(c*log(u)) is the
// principal power u^c by definition. The pipeline prints x^(-5-2*p)*(d+e*x^2)^(p+1)-type primitives in
// that exp/log spelling, which the by-parts step refused as a V carrying log(x) (RUBI 5.3.4 lines
// 1242-1244, batch 25). An exponent with any other term is left alone.
func sfbpExpLogsToPowers(e ast.Expr, variable string) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: sfbpExpLogsToPowers(n.Left, variable), Right: sfbpExpLogsToPowers(n.Right, variable)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: sfbpExpLogsToPowers(n.Expr, variable)}
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 && containsVariable(n.Args[0], variable) {
			var out ast.Expr
			for _, term := range sfbpDistribute(n.Args[0]) {
				base, power, ok := bppfExpOfLog(term, variable)
				if !ok {
					return e
				}
				pw := ast.Expr(ast.NewPower(cloneExprAST(base), power))
				if out == nil {
					out = pw
				} else {
					out = ast.NewMul(out, pw)
				}
			}
			if out != nil {
				return out
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = sfbpExpLogsToPowers(a, variable)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// sfbpSymbolicBinomialSpecial answers a by-parts remainder C*x^m*(A+B*x^n)^p (one or two binomials) whose
// exponents are SYMBOLIC by the 2F1 builder and the Appell F1 fallback of integrate_binomial_hypergeometric.go
// directly, each candidate certified against the remainder by complex AD there. The nested pipeline request runs those
// builders only in the post-failure chain of an outermost request, so x^(m+1)/sqrt(1+(a*x)^2), the remainder
// of x^m*asinh(a*x), was declined inside the by-parts engine (RUBI 7.1, batch 25). A symbolic exponent keeps
// the integral non-elementary for generic parameters, so no elementary answer is displaced.
func sfbpSymbolicBinomialSpecial(e ast.Expr, variable string) (string, bool) {
	if !sfbpHasSymbolicExponent(e, variable) {
		return "", false
	}
	// A polynomial numerator times the carrier ((t^3 - t)*(t*f/c)^m/(sqrt(1+t)*sqrt(t-1)), the remainder of
	// (f*x)^m*(d-c^2*d*x^2)*acosh(c*x) after t = c*x): each additive term is one binomial product.
	terms := sfbpDistribute(e)
	if len(terms) <= 1 || len(terms) > sfbpMaxTerms {
		terms = []ast.Expr{e}
	}
	if ans, ok := sfbpSymbolicBinomialSpecialSum(terms, variable); ok {
		return ans, true
	}
	// One quotient over an expanded x^k*(A + B*x^n): split by the numerator's monomials
	// (integrate_symbolic_binomial_rational_split.go).
	if split, ok := sfbpRationalCofactorTerms(e, variable); ok {
		if ans, okS := sfbpSymbolicBinomialSpecialSum(split, variable); okS {
			return ans, true
		}
	}
	// A linear factor proportional to the base of a symbolic power, (c*d+t*e)*((d*c+t*e)/c)^m/sqrt(1+t^2) (the
	// remainder of (d+e*x)^m*asinh(c*x) in t = c*x): merged into that power, exactly, as ONE product term
	// (integrate_affine_power_merge.go). Last, so that every earlier answer stays as it was.
	if merged, ok := sfbpMergeAffinePowers(e, variable); ok {
		return sfbpSymbolicBinomialSpecialTerm(merged, variable)
	}
	return "", false
}

// sfbpSymbolicBinomialSpecialSum answers every term, or none.
func sfbpSymbolicBinomialSpecialSum(terms []ast.Expr, variable string) (string, bool) {
	if len(terms) == 1 {
		return sfbpSymbolicBinomialSpecialTerm(terms[0], variable)
	}
	var parts []string
	for _, term := range terms {
		ans, ok := sfbpSymbolicBinomialSpecialTerm(term, variable)
		if !ok {
			return "", false
		}
		parts = append(parts, "("+ans+")")
	}
	return strings.Join(parts, "+"), true
}

// sfbpSymbolicBinomialSpecialTerm is sfbpSymbolicBinomialSpecial for one product term.
func sfbpSymbolicBinomialSpecialTerm(e ast.Expr, variable string) (string, bool) {
	if !containsVariable(e, variable) {
		return sfbpKey(ast.NewMul(cloneExprAST(e), ast.NewVar(variable))), true
	}
	// (a*x)^2 -> a^2*x^2 (integer powers of products, exact): the binomial reader takes monomials only.
	e = icbpFlattenIntegerPowers(itsDistributePowers(e))
	// (k*x)^p with p symbolic is U*x^p with U = (k*x)^p/x^p LOCALLY CONSTANT (its derivative is 0; Corless-Jeffrey
	// 1996, Thm 5): U is carried as a constant and written back. The caller checks the assembled answer.
	e, units := sfbpScaledPowerUnits(e, variable)
	e = sfbpMergeVariablePowers(e, variable)
	restore := func(ans string) (string, bool) {
		if len(units) == 0 {
			return ans, true
		}
		parsed, ok := sfbpParse(ans)
		if !ok {
			return "", false
		}
		for name, val := range units {
			parsed = substituteSymbolAST(parsed, name, val)
		}
		return sfbpKey(parsed), true
	}
	if ans, _, ok := symbolicBinomial2F1Candidate(e, variable); ok && strings.TrimSpace(ans) != "" {
		return restore(ans)
	}
	// The whole candidate sequence of the Appell F1 fallback (two binomials, the quadratic and linear-quadratic
	// splits, three linear factors), every candidate certified there: x^(m+1)/sqrt(1+a^2*x^2) is answered by the
	// linear-quadratic split, not by the plain product.
	if outcome, ok := appellF1FallbackOutcome(sfbpKey(e), variable, nil, nil, nil); ok && outcome != nil &&
		outcome.Status == IntegrationStatusSuccess && strings.TrimSpace(outcome.Formatted) != "" {
		return restore(strings.TrimSpace(outcome.Formatted))
	}
	return "", false
}

// sfbpScaledPowerUnits replaces every factor (k*x)^p, k free of x and p non-numeric, by U*x^p with U a fresh
// symbol, returning the values U = (k*x)^p*x^(-p).
func sfbpScaledPowerUnits(e ast.Expr, variable string) (ast.Expr, map[string]ast.Expr) {
	units := map[string]ast.Expr{}
	var walk func(n ast.Expr) ast.Expr
	walk = func(n ast.Expr) ast.Expr {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && !containsVariable(v.Right, variable) {
				if _, numeric := evalNumericRationalConstant(v.Right); !numeric {
					if m, ok := bppfReadMono(v.Left, variable); ok && !sfbpIsZero(m.e) {
						if _, isSym := v.Left.(*ast.Symbol); !isSym {
							name := freshVariableName(fmt.Sprintf("Uk%d", len(units)+1), e)
							xp := ast.NewPower(ast.NewVar(variable), ast.NewMul(cloneExprAST(m.e), cloneExprAST(v.Right)))
							units[name] = ast.NewDiv(cloneExprAST(v), cloneExprAST(xp))
							return ast.NewMul(ast.NewVar(name), xp)
						}
					}
				}
			}
			return &ast.BinaryExpr{Op: v.Op, Left: walk(v.Left), Right: walk(v.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: v.Op, Expr: walk(v.Expr)}
		}
		return n
	}
	return walk(e), units
}

// sfbpHasSymbolicExponent reports a power of an x-dependent base whose exponent holds a parameter.
func sfbpHasSymbolicExponent(e ast.Expr, variable string) bool {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow && containsVariable(n.Left, variable) && !containsVariable(n.Right, variable) {
			if _, numeric := evalNumericRationalConstant(n.Right); !numeric {
				return true
			}
		}
		return sfbpHasSymbolicExponent(n.Left, variable) || sfbpHasSymbolicExponent(n.Right, variable)
	case *ast.UnaryExpr:
		return sfbpHasSymbolicExponent(n.Expr, variable)
	case *ast.CallExpr:
		for _, a := range n.Args {
			if sfbpHasSymbolicExponent(a, variable) {
				return true
			}
		}
	}
	return false
}

// sfbpMergeVariablePowers merges the factors x^a, x^b, x of a product into x^(a+b+1): exact for principal
// powers, x^a*x^b = exp((a+b)*log(x)) (by-parts remainders carry t^(m+1)*t^(-m), which the binomial reader,
// taking ONE symbolic power of the variable, refused; RUBI 7.1.2, batch 25). Other factors are kept as they are.
func sfbpMergeVariablePowers(e ast.Expr, variable string) ast.Expr {
	nums, dens, sign := collectMulFactors(e)
	var exp ast.Expr
	count := 0
	keep := func(list []ast.Expr, neg bool) []ast.Expr {
		var out []ast.Expr
		for _, f := range list {
			var k ast.Expr
			switch n := f.(type) {
			case *ast.Symbol:
				if n.Name == variable {
					k = sfbpOne()
				}
			case *ast.BinaryExpr:
				if s, ok := n.Left.(*ast.Symbol); ok && n.Op == ast.BinaryPow && s.Name == variable && !containsVariable(n.Right, variable) {
					k = cloneExprAST(n.Right)
				}
			}
			if k == nil {
				out = append(out, f)
				continue
			}
			if neg {
				k = sfbpNegate(k)
			}
			exp = sfbpAdd(exp, k)
			count++
		}
		return out
	}
	restNum, restDen := keep(nums, false), keep(dens, true)
	if count < 2 {
		return e
	}
	merged := ast.Expr(ast.NewPower(ast.NewVar(variable), sfbpCanonicalOrder(exp)))
	for _, f := range restNum {
		merged = ast.NewMul(merged, cloneExprAST(f))
	}
	if len(restDen) > 0 {
		merged = ast.NewDiv(merged, multiplyExprs(restDen))
	}
	if sign < 0 {
		merged = sfbpNegate(merged)
	}
	return merged
}

// icbpMonomialArgument reports c*x^n with c free of x and n a non-zero exponent free of x.
func icbpMonomialArgument(e ast.Expr, variable string) bool {
	m, ok := bppfReadMono(e, variable)
	return ok && !sfbpIsZero(m.e) && containsVariable(e, variable)
}

// icbpFlattenIntegerPowers writes (b^p)^k with an INTEGER k as b^(p*k): exact for principal powers,
// (exp(p*log b))^k = exp(k*p*log b) for integer k. The binomial reader takes x^(2*n), not (x^n)^2.
func icbpFlattenIntegerPowers(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		l, r := icbpFlattenIntegerPowers(n.Left), icbpFlattenIntegerPowers(n.Right)
		if n.Op == ast.BinaryPow {
			if inner, ok := l.(*ast.BinaryExpr); ok && inner.Op == ast.BinaryPow {
				if k, isInt := sfbpSmallInteger(r); isInt {
					return ast.NewPower(cloneExprAST(inner.Left), sfbpCanonicalOrder(ast.NewMul(cloneExprAST(inner.Right), ast.NewInteger(big.NewInt(int64(k))))))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: icbpFlattenIntegerPowers(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = icbpFlattenIntegerPowers(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// icbpAffinePowerShape reports P0 + P1*w for one atanh/acoth/arctan/arccot call w (ihepCalls) with P1 = k*T^m,
// T affine in the variable and m not a number.
func icbpAffinePowerShape(parsed ast.Expr, variable string) bool {
	calls := ihepCalls(parsed, variable)
	if len(calls) != 1 {
		return false
	}
	image := sfbpReplaceSubexpr(cloneExprAST(parsed), sfbpKey(calls[0]), ast.NewVar(ihepSymbol))
	// ihepLinear declines by panicking (epFail): it runs under epRun's recover, as in ihbpAnswer.
	p1, ok := epRun(func() (ast.Expr, bool) {
		_, p1 := ihepLinear(image, ihepSymbol)
		return p1, p1 != nil
	})
	if !ok || p1 == nil {
		return false
	}
	var num, den []ast.Expr
	epFlattenMul(p1, &num, &den)
	for _, f := range den {
		if containsVariable(f, variable) {
			return false
		}
	}
	powers := 0
	for _, f := range num {
		if !containsVariable(f, variable) {
			continue
		}
		pw, isPow := f.(*ast.BinaryExpr)
		if !isPow || pw.Op != ast.BinaryPow || containsVariable(pw.Right, variable) {
			return false
		}
		if _, numeric := evalNumericRationalConstant(pw.Right); numeric {
			return false
		}
		if _, _, affine := invTrigAffine(pw.Left, variable); !affine {
			return false
		}
		powers++
	}
	return powers == 1
}
