package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Genus-0 reparametrization of a MIXED tower whose only algebraic generator is a radical of a
// linear radicand (Ferratica-cgs9b).
//
// Bronstein's integration algorithm needs the integrand in a tower C(t_1, ..., t_n) with every
// t_i a monomial over the field below it (§5.2 p.134; Definition 3.4.1 p.91: transcendental,
// Dt in k[t]); p.135 says that requirement "eliminates expressions containing algebraic
// functions", and the Risch differential equation of Ch.6 is stated only for k(t) with t a
// monomial over k (p.181). Trager's thesis integrates elements of K(x,y) and gives no RDE over
// K(x,y); its Appendix A handles one unnested radical over a monomial tower only when the
// radicand depends on the top monomial (p.290: "y^n is not in F"). So an integrand such as
//
//	(a+b/x^2)^p (c+d/x^2)^q / sqrt(e x)          (RUBI 1.1.3.4 line 998)
//
// whose radical sqrt(e x) sits BELOW the hyperexponential generators is outside both sources as
// written. It is inside them after a change of variable, because K(x, y) with y^n = alpha x +
// beta is the rational function field K(y): x = (y^n - beta)/alpha. With the derivation
// normalized to Dy = 1 the integrand becomes f(x(y)) dx/dy with dx/dy = n y^(n-1)/alpha, a
// purely transcendental tower over K(y) where Ch.5 and Ch.6 apply verbatim, the §6.6
// coefficient recursion lands in K(y) (the base case), and
//
//	d/dx G(y(x)) = G'(y) dy/dx = f(x(y)) (dx/dy)(dy/dx) = f(x)
//
// wherever y(x) = (alpha x + beta)^(1/n) is analytic (off its branch cut), so an antiderivative
// of the image pulled back by y -> (alpha x + beta)^(1/n) is an antiderivative of the original.
// Elementarity is preserved in both directions: the fields are the same and multiplying a
// derivation by the unit dx/dy keeps every log and exp relation (Dθ = Du/u iff (uD)θ = (uD)u/u,
// likewise for Dθ/θ = Du). A non-elementary image verdict would therefore transport, but the
// route declines in that case so the original form still reaches the exact core (kept sound on
// this tower by rde_algebraic_coefficient_guard.go) and the post-core special-function routes.
//
// The gate is narrow on purpose. For an integrand that is NOT purely algebraic (a transcendental
// call or a symbolic power of a variable-dependent base): exactly one radicand, linear in the
// variable. A purely algebraic integrand with a SINGLE level of radicals (sqrt(1+x), 1/sqrt(a+b*x),
// sqrt(x)/(1+x)) declines and keeps its existing routes and output forms (CLAUDE.md §4, and the
// radical-rational-subfield-descent route already does this descent for it).
//
// NESTED purely algebraic integrands (Ferratica-4lhz4). When some radical contains another
// radical of the variable and every INNERMOST radical shares one affine radicand L = alpha*x + beta,
// for example 1/(b*x^(1/2)+a*x)^(1/2), sqrt(a+b*sqrt(x))/x or sqrt(x+sqrt(x)), the same change of
// variable removes the innermost level: y = L^(1/n), n the lcm of the innermost indices, makes every
// innermost radical L^(k/n) equal to y^k EXACTLY (Log y = (Log L)/n because |arg y| <= pi/n;
// Corless-Jeffrey, The Unwinding Number, Thm 1 with K = 0 and Thm 5 p.31 for integer outer
// exponents), and every OUTER radical B(x, L^(1/n))^r becomes B(x(y), y)^r with the identical
// principal value. The image f(x(y)) dx/dy is a ONE-LEVEL radical tower over the rational function
// field K(y), which is Trager's setting (thesis Ch.1 printed p.237: integrands in K(x, y), K the
// constants). Left alone, such an integrand reaches the exact core as the tower
// Q(x)(y1)(y2), y1^2 = x, y2^2 = a*x + b*y1 with baseVar = y1 (integrateAlgebraicWrapper): the
// algebraic step "1d" rewrites x -> y1^2 in the INTEGRAND but never in y2's minimal polynomial, and
// D(y1) = 1/(2*y1) lies outside the Bronstein/Trager setting (no dx/dbase rescaling exists), so
// x is left in the residue polynomial R(z) as if it were a constant. The log part then either
// declines (printed as "Non-elementary integral" by the string API, 138 RUBI rows) or never
// terminates (1/(b*x^(1/2)+a*x)^(1/2): Bareiss over Q(a,b,x)). The pullback must therefore happen
// BEFORE the core. The nested variant is stricter than the transcendental one: it ships only when
// the image answer carries evidence (nestedImageAnswerEvidence) and the pushed-forward answer is not
// refuted against the ORIGINAL integrand (preExactIndependentRefutation, and a numeric root-sum
// check for a rendered root sum); it declines when the image is itself still nested (no recursion).
// The safety net for any other route that hands the algebraic core such a tower is
// residuePolynomialNonConstantVar (algebraic/log_part.go), which now also flags x when baseVar is an
// algebraic generator.

// maxLinearRadicalReparametrizationIndex bounds the root index n of the substitution.
const maxLinearRadicalReparametrizationIndex = 12

// linearRadicandRadicals describes the radicals of one linear radicand found in an integrand.
type linearRadicandRadicals struct {
	radicand ast.Expr // L = slope*x + offset, as written
	slope    ast.Expr // alpha (never nil)
	offset   ast.Expr // beta, or nil when L has no x-free part
	n        int64    // lcm of the root indices: y^n = L
	display  ast.Expr // L^(1/n) in the input's own spelling, used to push the answer forward
}

// radicalOfVariable returns (radicand, numerator, denominator, spelling) for sqrt(R), cbrt(R)
// and R^(k/m) with m > 1 and R depending on the variable.
func radicalOfVariable(e ast.Expr, variable string) (rad ast.Expr, num, den int64, spelling string, ok bool) {
	switch t := e.(type) {
	case *ast.CallExpr:
		if t.Callee == nil || len(t.Args) != 1 || !containsVariable(t.Args[0], variable) {
			return nil, 0, 0, "", false
		}
		switch strings.ToLower(t.Callee.Name) {
		case "sqrt":
			return t.Args[0], 1, 2, "sqrt", true
		case "cbrt":
			return t.Args[0], 1, 3, "cbrt", true
		}
	case *ast.BinaryExpr:
		if t.Op != ast.BinaryPow || !containsVariable(t.Left, variable) {
			return nil, 0, 0, "", false
		}
		q, ok := evalNumericRationalConstant(t.Right)
		if !ok || q == nil || q.IsInt() || !q.Num().IsInt64() || !q.Denom().IsInt64() {
			return nil, 0, 0, "", false
		}
		return t.Left, q.Num().Int64(), q.Denom().Int64(), "pow", true
	}
	return nil, 0, 0, "", false
}

func gcdInt64(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// collectLinearRadicandRadicals finds every radical of the variable in e and accepts the
// integrand only when all of them share one radicand that is linear in the variable.
func collectLinearRadicandRadicals(e ast.Expr, variable string) (*linearRadicandRadicals, bool) {
	var radicands []ast.Expr
	var indices []int64
	spellings := map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		if rad, _, den, spelling, ok := radicalOfVariable(n, variable); ok {
			radicands = append(radicands, rad)
			indices = append(indices, den)
			spellings[spelling] = true
			walk(rad) // a nested radical inside the radicand makes the radicands differ, which declines below
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	if len(radicands) == 0 {
		return nil, false
	}
	key := formatExpr(radicands[0])
	for _, r := range radicands[1:] {
		if formatExpr(r) != key {
			return nil, false
		}
	}
	return newLinearRadicandRadicals(radicands[0], variable, indices, spellings)
}

// newLinearRadicandRadicals validates the shared radicand (affine in the variable with a slope that
// is not the numeric zero), takes n = lcm of the root indices (bounded by
// maxLinearRadicalReparametrizationIndex) and builds the display L^(1/n) in the input's own
// spelling. Shared by the single-level collector above and the nested collector below.
func newLinearRadicandRadicals(radicand ast.Expr, variable string, indices []int64, spellings map[string]bool) (*linearRadicandRadicals, bool) {
	offset, slope, ok := affineLinearCoeffs(radicand, variable)
	if !ok || slope == nil {
		return nil, false
	}
	if s, isRat := evalNumericRationalConstant(slope); isRat && s.Sign() == 0 {
		return nil, false
	}
	n := int64(1)
	for _, m := range indices {
		n = n / gcdInt64(n, m) * m
		if n > maxLinearRadicalReparametrizationIndex {
			return nil, false
		}
	}
	info := &linearRadicandRadicals{radicand: radicand, slope: slope, offset: offset, n: n}
	info.display = radicandRootDisplay(radicand, n, spellings)
	return info, true
}

// radicandRootDisplay renders L^(1/n) in the input's own spelling: sqrt(L) for n = 2 and cbrt(L) for
// n = 3 when the input used that spelling, and L^(1/n) otherwise. Shared by the linear and the
// Mobius (integrate_mobius_radical_reparametrization.go) reparametrizations.
func radicandRootDisplay(radicand ast.Expr, n int64, spellings map[string]bool) ast.Expr {
	switch {
	case n == 2 && spellings["sqrt"]:
		return ast.NewCall("sqrt", cloneExprAST(radicand))
	case n == 3 && spellings["cbrt"]:
		return ast.NewCall("cbrt", cloneExprAST(radicand))
	default:
		return ast.NewPower(cloneExprAST(radicand), ast.NewNumberLiteral(big.NewRat(1, n)))
	}
}

// containsRadicalOfVariable reports whether e contains a radical (radicalOfVariable) anywhere.
func containsRadicalOfVariable(e ast.Expr, variable string) bool {
	if e == nil {
		return false
	}
	if _, _, _, _, ok := radicalOfVariable(e, variable); ok {
		return true
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		for _, a := range t.Args {
			if containsRadicalOfVariable(a, variable) {
				return true
			}
		}
	case *ast.BinaryExpr:
		return containsRadicalOfVariable(t.Left, variable) || containsRadicalOfVariable(t.Right, variable)
	case *ast.UnaryExpr:
		return containsRadicalOfVariable(t.Expr, variable)
	}
	return false
}

// collectInnermostLinearRadicals is the NESTED variant of collectLinearRadicandRadicals
// (Ferratica-4lhz4). A radical is OUTER when its radicand contains another radical of the
// variable (it sets nested and the walk descends into the radicand) and INNERMOST otherwise. It
// accepts the integrand only when there is at least one innermost radical, at least one outer one
// (nested), and every innermost radical shares ONE radicand that is affine in the variable with a
// slope that is not the numeric zero. Outer radicals may have any radicand: after the pullback
// x = (y^n - beta)/alpha they become single radicals of a rational function of y with the SAME
// principal value (Corless-Jeffrey, The Unwinding Number: every innermost L^(k/n) is y^k exactly,
// Thm 1 with K = 0 and Thm 5 for integer outer exponents), i.e. a one-level radical tower over
// K(y), the setting of Trager's thesis Ch.1 (printed p.237).
func collectInnermostLinearRadicals(e ast.Expr, variable string) (info *linearRadicandRadicals, nested bool, ok bool) {
	inner, indices, spellings, nested := collectInnermostRadicals(e, variable)
	if len(inner) == 0 || !nested {
		return nil, false, false
	}
	key := formatExpr(inner[0])
	for _, r := range inner[1:] {
		if formatExpr(r) != key {
			return nil, false, false
		}
	}
	info, ok = newLinearRadicandRadicals(inner[0], variable, indices, spellings)
	if !ok {
		return nil, false, false
	}
	return info, true, true
}

// collectInnermostRadicals walks e as collectInnermostLinearRadicals describes: it returns the
// radicand, root index and spelling of every INNERMOST radical of the variable, and nested = true when
// some radical's radicand contains another radical of the variable.
func collectInnermostRadicals(e ast.Expr, variable string) (inner []ast.Expr, indices []int64, spellings map[string]bool, nested bool) {
	spellings = map[string]bool{}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil {
			return
		}
		if rad, _, den, spelling, isRad := radicalOfVariable(n, variable); isRad {
			if containsRadicalOfVariable(rad, variable) {
				nested = true
				walk(rad)
				return
			}
			inner = append(inner, rad)
			indices = append(indices, den)
			spellings[spelling] = true
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return inner, indices, spellings, nested
}

// collectInnermostMobiusRadicals is the Mobius variant of collectInnermostLinearRadicals
// (Ferratica-pykai): the integrand is nested and every innermost radical shares ONE radicand
// written as a quotient P/Q of parts that are affine in the variable or free of it, with
// det = alpha*delta - beta*gamma not provably zero (newMobiusRadicalReparam), e.g. sqrt(d/x) in
// sqrt(a+c/x+b*sqrt(d/x)). y = (P/Q)^(1/n) generates K(x) exactly as in the Mobius route
// (integrate_mobius_radical_reparametrization.go: x = (delta*y^n - beta)/(alpha - gamma*y^n), genus 0
// by Stichtenoth Cor 3.7.4 p.123), and every innermost (P/Q)^(k/m) is y^(kn/m) EXACTLY (Corless-Jeffrey,
// The Unwinding Number, Thm 5(c) p.31: the outer exponent kn/m is an integer).
func collectInnermostMobiusRadicals(e ast.Expr, variable string) (*linearRadicandRadicals, *mobiusRadicalReparam, bool) {
	inner, indices, spellings, nested := collectInnermostRadicals(e, variable)
	if len(inner) == 0 || !nested {
		return nil, nil, false
	}
	key := formatExpr(inner[0])
	for _, r := range inner[1:] {
		if formatExpr(r) != key {
			return nil, nil, false
		}
	}
	quotient, ok := inner[0].(*ast.BinaryExpr)
	if !ok || quotient.Op != ast.BinaryDiv {
		return nil, nil, false
	}
	n := int64(1)
	for _, m := range indices {
		n = n / gcdInt64(n, m) * m
		if n > maxLinearRadicalReparametrizationIndex {
			return nil, nil, false
		}
	}
	mob, ok := newMobiusRadicalReparam(quotient.Left, quotient.Right, variable, n)
	if !ok {
		return nil, nil, false
	}
	display := radicandRootDisplay(inner[0], n, spellings)
	mob.quotient = cloneExprAST(inner[0])
	mob.display = display
	info := &linearRadicandRadicals{radicand: inner[0], n: n, display: display}
	mob.single = info
	return info, mob, true
}

// integrandHasTranscendentalPart reports a call other than sqrt/cbrt, or a power of a
// variable-dependent base with a non-rational exponent (exp(p*log(base)) in the tower).
func integrandHasTranscendentalPart(e ast.Expr, variable string) bool {
	if exprHasNonAlgebraicCall(e) {
		return true
	}
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if n == nil || found {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow && containsVariable(t.Left, variable) {
				if _, ok := evalNumericRationalConstant(t.Right); !ok {
					found = true
					return
				}
			}
			walk(t.Left)
			walk(t.Right)
		case *ast.UnaryExpr:
			walk(t.Expr)
		}
	}
	walk(e)
	return found
}

// pullBackToRadicalVariable rewrites e in terms of y with y^n = L: every radical L^(k/m)
// becomes y^(k n/m) and every other occurrence of the variable becomes (y^n - beta)/alpha.
func pullBackToRadicalVariable(e ast.Expr, variable string, info *linearRadicandRadicals, y string, xOfY ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	if rad, num, den, _, ok := radicalOfVariable(e, variable); ok && formatExpr(rad) == formatExpr(info.radicand) {
		exp := num * (info.n / den)
		switch {
		case exp == 1:
			return ast.NewVariable(y)
		default:
			return ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(exp, 1)))
		}
	}
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == variable {
			return cloneExprAST(xOfY)
		}
		return t
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = pullBackToRadicalVariable(a, variable, info, y, xOfY)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{
			Op:    t.Op,
			Left:  pullBackToRadicalVariable(t.Left, variable, info, y, xOfY),
			Right: pullBackToRadicalVariable(t.Right, variable, info, y, xOfY),
		}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: pullBackToRadicalVariable(t.Expr, variable, info, y, xOfY)}
	}
	return e
}

// pushForwardRadicalVariable substitutes y -> L^(1/n) into an answer in y. Integer powers y^m
// are mapped to L^(m/n) directly: (L^(1/n))^m = L^(m/n) exactly for an integer m
// (Corless-Jeffrey, The Unwinding Number, Thm 5, integer outer exponent), which keeps y^n as L
// and y^2 as x rather than as sqrt(x)^2.
func pushForwardRadicalVariable(e ast.Expr, y string, info *linearRadicandRadicals) ast.Expr {
	if e == nil {
		return nil
	}
	switch t := e.(type) {
	case *ast.Symbol:
		if t.Name == y {
			return cloneExprAST(info.display)
		}
		return t
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if base, ok := t.Left.(*ast.Symbol); ok && base.Name == y {
				if m, ok := evalNumericRationalConstant(t.Right); ok && m.IsInt() && m.Num().IsInt64() {
					return radicalPowerExpr(info, m.Num().Int64())
				}
			}
		}
		return &ast.BinaryExpr{
			Op:    t.Op,
			Left:  pushForwardRadicalVariable(t.Left, y, info),
			Right: pushForwardRadicalVariable(t.Right, y, info),
		}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = pushForwardRadicalVariable(a, y, info)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: pushForwardRadicalVariable(t.Expr, y, info)}
	}
	return e
}

// radicalPowerExpr renders L^(m/n) in the input's spelling: y itself for m = 1, L^k for m = kn,
// sqrt(L)/cbrt(L) when the reduced exponent is 1/2 or 1/3 and the input used that spelling, and
// L^(m/n) otherwise.
func radicalPowerExpr(info *linearRadicandRadicals, m int64) ast.Expr {
	if m == 1 {
		return cloneExprAST(info.display)
	}
	q := big.NewRat(m, info.n)
	if q.IsInt() {
		return rationalPowerExpr(cloneExprAST(info.radicand), q)
	}
	if call, ok := info.display.(*ast.CallExpr); ok && call.Callee != nil {
		if (q.Cmp(big.NewRat(1, 2)) == 0 && call.Callee.Name == "sqrt") || (q.Cmp(big.NewRat(1, 3)) == 0 && call.Callee.Name == "cbrt") {
			return cloneExprAST(info.display)
		}
	}
	return rationalPowerExpr(cloneExprAST(info.radicand), q)
}

// integrateByLinearRadicalReparametrization integrates a mixed-tower integrand whose only
// algebraic generator is a radical of a linear radicand by pulling it back to the rational
// function field K(y), y^n = alpha x + beta. It reports false whenever the gate does not apply,
// the image integration errors, or the image is non-elementary, so the caller's normal path is
// untouched in every one of those cases; only an antiderivative of the image is pushed forward.
func integrateByLinearRadicalReparametrization(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var info *linearRadicandRadicals
	var mob *mobiusRadicalReparam // set for a Mobius innermost radicand (nested branch only)
	nestedVariant := false
	if integrandHasTranscendentalPart(parsed, variable) {
		var ok bool
		info, ok = collectLinearRadicandRadicals(parsed, variable)
		if !ok {
			return nil, false
		}
	} else {
		// Purely algebraic: ONLY the nested shape (an outer radical over a radicand containing the
		// linear innermost radical, Ferratica-4lhz4). A non-nested purely algebraic integrand
		// keeps its existing routes and output forms.
		var nested, ok bool
		info, nested, ok = collectInnermostLinearRadicals(parsed, variable)
		if !ok {
			// A single Mobius innermost radicand, e.g. sqrt(d/x) (Ferratica-pykai).
			info, mob, ok = collectInnermostMobiusRadicals(parsed, variable)
			nested = ok
		}
		if !ok || !nested {
			return nil, false
		}
		nestedVariant = true
	}
	// The image keeps the integration variable's NAME: after the rewrite the original variable is
	// gone, every route then sees the familiar symbol, and the push-forward below maps it back.
	// The certificate text uses the letter u for readability.
	y := variable
	var xOfY, dxdy ast.Expr
	if mob != nil {
		// x = (delta*y^n - beta)/(alpha - gamma*y^n), dx/dy = n*y^(n-1)*det/(alpha - gamma*y^n)^2.
		xOfY, dxdy, _ = mob.substitution(y)
	} else {
		xOfY, dxdy = linearRadicalSubstitution(info, y)
	}
	image := ast.NewMul(pullBackToRadicalVariable(parsed, variable, info, y, xOfY), dxdy)
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return nil, false
	}
	if nestedVariant {
		// Still nested after the pullback (sqrt(1+sqrt(1+sqrt(1+sqrt(x)))), RUBI 1.3.2): the image's
		// innermost radicand is again affine, so the image request takes this route once more. The
		// recursion terminates because every pass removes one level of nesting: it is admitted only
		// when the image's nesting depth is strictly smaller than the integrand's (batch 09).
		_, nestedAgain, okAgain := collectInnermostLinearRadicals(image, y)
		if !okAgain {
			_, _, okAgain = collectInnermostMobiusRadicals(image, y)
			nestedAgain = okAgain
		}
		if okAgain && nestedAgain && radicalNestingDepth(image, y) >= radicalNestingDepth(parsed, variable) {
			return nil, false
		}
	} else if _, still := collectLinearRadicandRadicals(image, y); still {
		return nil, false // a radical survived the rewrite: not the one-radicand shape after all
	}
	// f = g(y(x))*y'(x) with x rational in y: f has an elementary antiderivative exactly when g has.
	sub, ok := integrateRadicalImage(imageText, y, opts.sameFunctionAs(expr, variable, imageText, y), tracers)
	if !ok {
		return nil, false
	}
	inU := func(e ast.Expr) string { return formatExpr(substituteSymbolAST(e, y, ast.NewVariable("u"))) }
	substitution := fmt.Sprintf("u = %s, %s = %s, d%s = (%s) du",
		formatExpr(info.display), variable, inU(xOfY), variable, inU(dxdy))
	reason := fmt.Sprintf("the only radical of %s is %s with the linear radicand %s, so K(%s, %s) is the rational function field K(u) (genus 0; %s); "+
		"the integrand was pulled back to the purely transcendental tower over K(u), where Bronstein's algorithm applies "+
		"(§5.2 p.134 requires every generator to be a monomial, p.135 excludes algebraic generators, Ch.6 p.181 states the Risch DE for k(t) with t a monomial over k), "+
		"and the image integral %s du was pushed forward by u = %s, which is exact wherever that radical is analytic (chain rule). Image certificate: %s",
		variable, formatExpr(info.display), formatExpr(info.radicand), variable, formatExpr(info.display), substitution,
		inU(image), formatExpr(info.display), describeImageCertificate(sub))
	if nestedVariant {
		formatted, evidence, evidencePending, adCertificate, ok := acceptAlgebraicRadicalImage(expr, variable, imageText, y, sub, info, opts)
		if !ok {
			return nil, false
		}
		if answerHasSpecialFunction(formatted) {
			if mob != nil {
				// The Mobius variant (Ferratica-pykai) ships an elementary label only.
				return nil, false
			}
			// Ferratica-e852d: a special-function image answer (the Hypergeometric2F1 of the
			// non-elementary Chebyshev binomial (a+b/x^(3/2))^(4/3)) ships with its own label, never
			// as proved_elementary.
			return nestedLinearRadicalSpecialFunctionOutcome(expr, variable, formatted, info, substitution, adCertificate, sub)
		}
		return nestedLinearRadicalOutcome(expr, variable, formatted, info, mob, substitution, evidence, evidencePending, sub), true
	}
	got, ok := acceptedRadicalImageAnswer(sub)
	if !ok {
		return nil, false
	}
	answer, perrs := parser.Parse(got)
	if len(perrs) > 0 || answer == nil {
		return nil, false
	}
	formatted := normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(simplifyOutputAST(pushForwardRadicalVariable(answer, y, info), variable))))
	if formatted == "" || containsExposedInternalVar(formatted, variable) {
		return nil, false
	}
	return transcendentalPullbackOutcome(expr, variable, formatted, "genus-zero-linear-radical-reparametrization", substitution, reason, sub), true
}

// acceptAlgebraicRadicalImage accepts the image answer of a PURELY ALGEBRAIC pullback (the nested
// branch above and the post-decline affine pullback, integrate_affine_radical_pullback.go) and pushes
// it forward by y -> info.display. Such an integrand reaches the exact core as a half-rewritten or
// unconfirmable tower, so the pullback decides it and must not ship an unchecked image answer: it
// returns the shipped string, the evidence for the image answer, whether that evidence is a
// pending-review acceptance, the complex-AD certificate of the shipped string when the evidence is
// that certificate (nil otherwise), and ok = false on any failed check.
func acceptAlgebraicRadicalImage(expr, variable, imageText, y string, sub *IntegrationOutcome, info *linearRadicandRadicals, opts *IntegrateOptions) (formatted, evidence string, pending bool, adCertificate *VerificationResult, ok bool) {
	push := func(answer ast.Expr) ast.Expr { return pushForwardRadicalVariable(answer, y, info) }
	// The image answer may be unparseable (the root-sum display, memory: rootsum-output-is-
	// unparseable): it is then pushed forward lexically, y -> (L^(1/n)) on standalone identifiers
	// only, as the Euler back-substitution does (integrate_rational_sqrt_quadratic.go).
	lexical := func(got string) string {
		return replaceFreshStandaloneIdentifier(got, y, "("+formatExpr(info.display)+")")
	}
	return acceptAlgebraicImage(expr, variable, imageText, y, sub, opts, push, lexical)
}

// acceptAlgebraicImage is acceptAlgebraicRadicalImage for any exact change of presentation: push
// maps a parsed image answer to the integrand's variables and lexical does the same to an
// unparseable one (Ferratica-kgz98 substitutes a locally constant parameter back with it).
func acceptAlgebraicImage(expr, variable, imageText, imageVar string, sub *IntegrationOutcome, opts *IntegrateOptions,
	push func(ast.Expr) ast.Expr, lexical func(string) string) (formatted, evidence string, pending bool, adCertificate *VerificationResult, ok bool) {
	got, ok := acceptedRadicalImageAnswer(sub)
	if !ok {
		return "", "", false, nil, false
	}
	evidence, pending = nestedImageAnswerEvidenceClassified(imageText, imageVar, got, sub)
	if answer, perrs := parser.Parse(got); len(perrs) == 0 && answer != nil {
		formatted = normalizeRedundantSymbolParens(strings.TrimSpace(formatExpr(simplifyOutputAST(push(answer), variable))))
	} else {
		formatted = normalizeRedundantSymbolParens(strings.TrimSpace(lexical(got)))
	}
	if formatted == "" || containsExposedInternalVar(formatted, variable) {
		return "", "", false, nil, false
	}
	if evidence == "" {
		// The image outcome carried no evidence of its own: the exact core skips the in-field
		// verification of a sqrt/log display form and reports it Unsupported (memory: core sqrt/log
		// answers report unsupported), which is what the image of sqrt(1+x+sqrt(x)),
		// 2*u*sqrt(1+u+u^2), comes back as, and every row of that RUBI 1.3.2 family read undecided.
		// The evidence is then taken on the string that ships, against the ORIGINAL integrand: the
		// branch-aware complex-AD certificate with every parameter at both signs. Only a certificate
		// counts; anything else is a decline (batch 09).
		ver := verifyHypergeometricAnswerByComplexAD(expr, formatted, variable)
		if ver == nil || !ver.Certifies() {
			return "", "", false, nil, false
		}
		evidence = "the pushed-forward answer is certified against the original integrand by branch-aware complex AD (" + strings.TrimSpace(ver.Details) + ")"
		adCertificate = ver
	}
	// Final check on the string that would ship, against the ORIGINAL integrand: the pushed-forward
	// answer must not be refuted, and a rendered root sum must not be a numeric mismatch. This is
	// refutation-only (a decline is never a verdict), so an undecided check does not block.
	if refuted, _ := preExactIndependentRefutation(expr, formatted, variable, opts.Params); refuted {
		return "", "", false, nil, false
	}
	if answerHasRootSum(formatted) && verifyRenderedRootSumNumeric(expr, formatted, variable) == renderedMismatch {
		return "", "", false, nil, false
	}
	return formatted, evidence, pending, adCertificate, true
}

// linearRadicalSubstitution returns x(y) = (y^n - beta)/alpha and dx/dy = n*y^(n-1)/alpha for
// y^n = alpha*x + beta.
func linearRadicalSubstitution(info *linearRadicandRadicals, y string) (xOfY, dxdy ast.Expr) {
	one := big.NewRat(1, 1)
	yn := ast.Expr(ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(info.n, 1))))
	xOfY = yn
	if info.offset != nil {
		xOfY = ast.NewSub(yn, cloneExprAST(info.offset))
	}
	slopeIsOne := false
	if s, isRat := evalNumericRationalConstant(info.slope); isRat && s.Cmp(one) == 0 {
		slopeIsOne = true
	}
	if !slopeIsOne {
		xOfY = ast.NewDiv(xOfY, cloneExprAST(info.slope))
	}
	dxdy = ast.NewNumberLiteral(big.NewRat(info.n, 1))
	if info.n-1 == 1 {
		dxdy = ast.NewMul(dxdy, ast.NewVariable(y))
	} else if info.n-1 > 1 {
		dxdy = ast.NewMul(dxdy, ast.NewPower(ast.NewVariable(y), ast.NewNumberLiteral(big.NewRat(info.n-1, 1))))
	}
	if !slopeIsOne {
		dxdy = ast.NewDiv(dxdy, cloneExprAST(info.slope))
	}
	return xOfY, dxdy
}

// integrateRadicalImage integrates the image of a radical pullback (an integrand in the variable y,
// which keeps the integration variable's name) with the options of the parent request. It reports
// false on an error or a nil outcome. Shared by the linear and the Mobius reparametrizations.
//
// The image of a NESTED request is itself nested (Ferratica-sjhqh): the parent's nestedWork
// is carried over, so the post-failure rescues that honour the flag stay off inside the image as
// they are off in the parent. With fresh options the flag was dropped, and the image of a
// log-power by-parts remainder such as (f+g*x)^(3/2)*(a+b*log(c*(d+e*x)^n))/(d+e*x) (RUBI 3.3) was
// a full request again: it took the inverse-trig quadratic split and the exponential-polylogarithm
// partial fractions, and three RUBI rows integrated for minutes where they now take seconds. Only
// the pre-core linear route reaches this helper with the flag set; the four post-decline callers
// (Mobius, affine pullback, symbolic Chebyshev, constant-ratio inner radical) decline a nested
// request at their entry, so for them the flag is false here as before. The deadline and the
// structural work state are NOT inherited (inheritRequestLimits): the image keeps its own, as before.
func integrateRadicalImage(imageText, y string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	sub, err := IntegrateExpr(imageText, y, &IntegrateOptions{
		Params:          append([]string(nil), opts.Params...),
		AllowSplit:      opts.AllowSplit,
		AllowHeuristics: opts.AllowHeuristics,
		Verify:          opts.Verify,
		DisplayMode:     opts.DisplayMode,
		TimeLimit:       opts.TimeLimit,
		nestedWork:      opts.nestedWork,
		known:           opts.known,
	}, tracers...)
	if err != nil || sub == nil {
		return nil, false
	}
	return sub, true
}

// acceptedRadicalImageAnswer returns the printed answer of an image outcome, or false when the
// pullback must decline it: a non-elementary verdict, an empty answer, a partial or timed-out
// outcome, or residual terms.
func acceptedRadicalImageAnswer(sub *IntegrationOutcome) (string, bool) {
	got := strings.TrimSpace(sub.Formatted)
	// The exp/incomplete-gamma route (integrate_exp_gamma.go) answers the image; the x-form reaches the same route
	// by itself, last of the post-failure chain, and the earlier x-form routes (the GammaInc candidates for
	// exp(-x)*x^(-2/3)) keep their answers.
	if sub.Certificate != nil && sub.Certificate.Method == "exp-gamma" {
		return "", false
	}
	if sub.Status == IntegrationStatusNonElementary || isNonElementaryOutputString(got) {
		// The verdict would transport (elementarity is invariant under the change of variable),
		// but returning it here would pre-empt every later route of the ORIGINAL form: the exact
		// core, which the guard in rde_algebraic_coefficient_guard.go now keeps sound on this
		// tower, and the post-core special-function candidates (incomplete gamma for
		// exp(-x)*x^(-2/3), Appell F1 for the RUBI family) that match the x-form and not the
		// image. Decline instead; the caller's normal path reaches its own verdict.
		return "", false
	}
	if got == "" || sub.Status == IntegrationStatusPartial || sub.Status == IntegrationStatusTimeout || len(sub.Residuals) > 0 {
		return "", false
	}
	return got, true
}

// transcendentalPullbackOutcome builds the outcome of an accepted pullback of a transcendental
// integrand: the verification record follows the image outcome (verified, pending review or
// neither), and the status and semantics are the image's.
func transcendentalPullbackOutcome(expr, variable, formatted, method, substitution, reason string, sub *IntegrationOutcome) *IntegrationOutcome {
	verified := sub.Certificate != nil && sub.Certificate.Verified
	// A pending-review image answer (Ferratica-6mvdk) has Verified=false, but the pullback is
	// accepted exactly as when it was labelled verified, with a Valid record so that outer routes take
	// it as before; the record and the Semantics say pending review, and Verified stays false.
	subPending := !verified && outcomeIsPendingReview(sub)
	var verification *VerificationResult
	if verified {
		verification = newVerified("✓ exact pullback of a verified image antiderivative (" + substitution + "); image check: " + describeImageCertificate(sub))
	} else if subPending {
		verification = pendingReviewRecord(sanitizePreExactText(
			"pullback of a pending-review image antiderivative (" + substitution + "), itself unverified; image check: " + describeImageCertificate(sub)))
	}
	status := sub.Status
	if status == "" {
		status = IntegrationStatusSuccess
	}
	semantics := sub.Semantics
	if semantics == "" {
		semantics = IntegrationSemanticProvedElementary
	}
	if subPending {
		semantics = pendingReviewSemanticsFor(formatted)
	}
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: sub.UsedHeuristics,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "linear-radical-reparametrization",
			Method:       method,
			Verified:     verified,
			Verification: verification,
			Reason:       reason,
		},
		Status:    status,
		Semantics: semantics,
	}
}

// nestedImageAnswerEvidence returns the evidence that the image answer got (the printed answer of
// sub for imageText, in the variable y) is an antiderivative of the image, or "" when there is none
// (including when sub is a special-function, residual or non-elementary outcome). In order: the image outcome's own verified certificate; the strict inner-outcome evidence of
// route_inner_evidence.go (a valid, non-skipped record, or an exact field certificate of the pair);
// for a rendered root sum, which no record covers, a numeric match of the rendered answer
// (verifyRenderedRootSumNumeric, as integrate_parametric_linear_radical_image.go does).
func nestedImageAnswerEvidence(imageText, y, got string, sub *IntegrationOutcome) string {
	evidence, _ := nestedImageAnswerEvidenceClassified(imageText, y, got, sub)
	return evidence
}

// nestedImageAnswerEvidenceClassified is nestedImageAnswerEvidence plus whether the evidence is
// itself a pending-review acceptance (Ferratica-6mvdk): the image outcome shipped on an
// unreviewed route's theorem text, so the pullback of its answer is pending review too. It is false
// whenever a genuine verification or an exact field certificate of the pair decided the image answer.
func nestedImageAnswerEvidenceClassified(imageText, y, got string, sub *IntegrationOutcome) (evidence string, pending bool) {
	if sub == nil {
		return "", false
	}
	// The shipped outcome claims Success/ProvedElementary, so a special-function, Abelian-integral,
	// residual or non-elementary image outcome is never relabelled elementary by the pullback. The
	// statuses Success and Unsupported are both admitted: the exact core classifies a root-sum
	// answer whose in-field verification it skipped as Unsupported although it prints a formula
	// (memory: non-success status can carry an answer), and such an answer is exactly the one the
	// numeric root-sum evidence below decides.
	switch sub.Status {
	case IntegrationStatusSuccess, IntegrationStatusUnsupported:
	default:
		return "", false
	}
	// A pending-review image outcome (Ferratica-6mvdk) was labelled verified and so admitted
	// before the label split; it is admitted still, and reported as pending so the pullback is too.
	switch sub.Semantics {
	case "", IntegrationSemanticProvedElementary, IntegrationSemanticElementaryPendingReview, IntegrationSemanticSpecialFunctionPendingReview, IntegrationSemanticUnsupported:
	default:
		return "", false
	}
	if sub.Certificate != nil && sub.Certificate.Verified {
		return "the image outcome is verified (" + describeImageCertificate(sub) + ")", false
	}
	// A pending-review image outcome was Verified=true before the label split and was accepted by the
	// branch above, so it is accepted here, with the pullback reported as pending too. No exact
	// certificate is attempted to upgrade it: that would add work to a route that never paid it.
	if outcomeIsPendingReview(sub) {
		return "the image outcome is accepted pending review (" + describeImageCertificate(sub) + ")", true
	}
	if ok, why := innerOutcomeEvidenceFor(imageText, y, sub); ok {
		return why, false
	}
	if answerHasRootSum(got) && verifyRenderedRootSumNumeric(imageText, got, y) == renderedMatch {
		return "the rendered root-sum image answer matches its integrand numerically (verifyRenderedRootSumNumeric)", false
	}
	return "", false
}

// nestedLinearRadicalOutcome builds the outcome of an accepted nested purely algebraic integrand
// (Ferratica-4lhz4). Success and ProvedElementary are justified by an ELEMENTARY image
// antiderivative that carried evidence (which one is in evidence) and was not refuted after the
// push-forward; the reason cites Trager's setting, not Bronstein p.134 (a transcendental-tower
// statement).
func nestedLinearRadicalOutcome(expr, variable, formatted string, info *linearRadicandRadicals, mob *mobiusRadicalReparam, substitution, evidence string, evidencePending bool, sub *IntegrationOutcome) *IntegrationOutcome {
	kind, method, genus := "the affine radicand", "nested-linear-radical-reparametrization", "genus 0"
	if mob != nil {
		// Ferratica-pykai: a Mobius quotient P/Q with det = alpha*delta - beta*gamma not zero.
		kind, method = "the Mobius radicand", "nested-mobius-radical-reparametrization"
		genus = "genus 0, Stichtenoth Cor 3.7.4 p.123: one simple zero and one simple pole of P/Q on the projective line, det = " + formatExpr(mob.det)
	}
	reason := fmt.Sprintf("the innermost radicals of the integrand all equal %s^(k/%d) for "+kind+" %s, so K(%s, %s) is the rational function field K(u) ("+genus+"; %s) "+
		"and the outer radicals become ordinary single radicals of a rational function of u with the same principal value "+
		"(Corless-Jeffrey, The Unwinding Number, Thm 1 with K = 0 and Thm 5 p.31); the integrand was pulled back to a one-level radical tower over K(u), "+
		"the setting of Trager's thesis Ch.1 (printed p.237: integrands in K(x,y) with K the constants) and Ch.5, "+
		"an antiderivative of the image was found, and it was pushed forward by u = %s, which is exact wherever that radical is analytic (chain rule). "+
		"Evidence for the image answer: %s. Image certificate: %s. Ferratica-4lhz4",
		formatExpr(info.display), info.n, formatExpr(info.radicand), variable, formatExpr(info.display), substitution,
		formatExpr(info.display), evidence, describeImageCertificate(sub))
	verification := newVerified("✓ pullback of an image antiderivative with evidence (" + evidence + "); substitution " + substitution + "; the pushed-forward answer was not refuted against the original integrand")
	if evidencePending {
		// The only evidence for the image answer is itself a pending-review acceptance
		// (Ferratica-6mvdk): the pullback ships as before, labelled pending review, not verified.
		verification = pendingReviewRecord(sanitizePreExactText(
			"pullback of a pending-review image antiderivative (" + evidence + "); substitution " + substitution + "; the pushed-forward answer was not refuted against the original integrand"))
	}
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: sub.UsedHeuristics,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "linear-radical-reparametrization",
			Method:       method,
			Verified:     verification.Certifies(),
			Verification: verification,
			Reason:       reason,
		},
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(verification),
	}
}

// answerHasSpecialFunction reports a special-function call in a rendered answer under either
// spelling list: crsrTextHasSpecialFunction (case-insensitive, the guard the other algebraic
// pullbacks use) or containsNamedSpecialFunction (the service's own classification list, which also
// names erfc, GammaInc, IncompleteBeta, Li_2, the Bessel and Whittaker functions).
func answerHasSpecialFunction(text string) bool {
	return crsrTextHasSpecialFunction(text) || containsNamedSpecialFunction(text)
}

// nestedLinearRadicalSpecialFunctionOutcome builds the outcome of a nested purely algebraic integrand
// whose image answer is a SPECIAL-FUNCTION antiderivative (Ferratica-e852d), e.g. the
// Hypergeometric2F1 of (a+b/x^(3/2))^(4/3), a Chebyshev differential binomial with m = 0, n = -3/2,
// p = 4/3 and none of p, (m+1)/n, (m+1)/n + p an integer, so non-elementary (Boyadzhiev, Special
// Techniques for Solving Integrals §1.4 p.13). It is labelled the way the other special-function
// routes label theirs (appellF1FallbackOutcome, the parameter-affine descent of
// Ferratica-uzrxh): certified_special_function, with a reason that says it is NOT a proof that
// no elementary antiderivative exists. The label needs a certificate of the string that ships: the
// branch-aware complex-AD certificate acceptAlgebraicImage took (adCertificate), or, when that
// acceptance rested on other evidence, the same check run here. Anything short of a certificate
// declines, and the caller's normal path runs as for any declined pullback.
func nestedLinearRadicalSpecialFunctionOutcome(expr, variable, formatted string, info *linearRadicandRadicals, substitution string, adCertificate *VerificationResult, sub *IntegrationOutcome) (*IntegrationOutcome, bool) {
	ver := adCertificate
	if ver == nil {
		ver = verifyHypergeometricAnswerByComplexAD(expr, formatted, variable)
	}
	if !ver.Certifies() {
		return nil, false
	}
	reason := fmt.Sprintf("Special-function antiderivative (NOT a proof that no elementary antiderivative exists): "+
		"the innermost radicals of the integrand all equal %s^(k/%d) for the affine radicand %s, so K(%s, %s) is the rational function field K(u) (genus 0; %s) "+
		"and the outer radicals become ordinary single radicals of a rational function of u with the same principal value "+
		"(Corless-Jeffrey, The Unwinding Number, Thm 1 with K = 0 and Thm 5 p.31); the image integral was answered by a special-function antiderivative "+
		"(image certificate: %s), and it was pushed forward by u = %s, which is exact wherever that radical is analytic (chain rule). "+
		"The pushed-forward answer is certified against the original integrand by branch-aware complex AD (%s). Ferratica-e852d",
		formatExpr(info.display), info.n, formatExpr(info.radicand), variable, formatExpr(info.display), substitution,
		describeImageCertificate(sub), formatExpr(info.display), strings.TrimSpace(ver.Details))
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: true,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "linear-radical-reparametrization",
			Method:       "nested-linear-radical-reparametrization",
			Verified:     ver.Certifies(),
			Verification: ver,
			Reason:       reason,
		},
		Status:    IntegrationStatusSuccess,
		Semantics: IntegrationSemanticCertifiedSpecialFunction,
	}, true
}

// describeImageCertificate summarizes the image outcome's certificate for the reason text.
func describeImageCertificate(sub *IntegrationOutcome) string {
	if sub == nil || sub.Certificate == nil {
		return "none"
	}
	c := sub.Certificate
	s := fmt.Sprintf("engine %s, method %s, verified=%v", c.Engine, c.Method, c.Verified)
	if c.Verification != nil && strings.TrimSpace(c.Verification.Details) != "" {
		s += " (" + strings.TrimSpace(c.Verification.Details) + ")"
	} else if strings.TrimSpace(c.Reason) != "" {
		s += " (" + strings.TrimSpace(c.Reason) + ")"
	}
	return s
}

// radicalNestingDepth is the depth of the deepest chain of radicals of the variable inside radicals of
// the variable: 1 for sqrt(x), 2 for sqrt(1+sqrt(x)), 0 for no radical.
func radicalNestingDepth(e ast.Expr, variable string) int {
	var depth func(ast.Expr) int
	depth = func(n ast.Expr) int {
		if n == nil {
			return 0
		}
		best := 0
		if rad, _, _, _, isRad := radicalOfVariable(n, variable); isRad {
			return 1 + depth(rad)
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			for _, a := range t.Args {
				if d := depth(a); d > best {
					best = d
				}
			}
		case *ast.BinaryExpr:
			if d := depth(t.Left); d > best {
				best = d
			}
			if d := depth(t.Right); d > best {
				best = d
			}
		case *ast.UnaryExpr:
			best = depth(t.Expr)
		}
		return best
	}
	return depth(e)
}
