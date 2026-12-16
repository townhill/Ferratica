package polynomial

import (
	"math/big"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Folding a rational power of an exponential into its exponent.
//
//	sqrt(b^u) = b^(u/2),   (b^u)^(p/q) = b^(u*p/q)     for b > 0
//
// The identity needs b > 0 to pick a single real branch, which expBaseIsPositive enforces.
//
// Why it matters: without the fold, a fractional power of an exponential builds an ALGEBRAIC
// extension layered over the exponential generator (y^2 = e^x), and integrands in that tower
// blow up. ∫cos(x/3)^3/sqrt(e^x) dx hung for >10 minutes, while the mathematically identical
// ∫cos(x/3)^3/e^(x/2) dx integrates in under a second — the only difference being whether the
// exponent was folded. Normalizing here makes the two spellings take the same route by
// construction rather than by luck (RUBI Timofeev parametric).
//
// Integer exponents are deliberately left alone: (e^x)^2 already builds no radical, and the
// ordinary power machinery handles it.

// foldExponentialRationalPowers normalizes every sqrt(b^u) / (b^u)^(p/q) with a positive,
// integration-variable-free base b in exprStr. It returns the original string unchanged (and
// false) when nothing matched or the expression does not parse.
func foldExponentialRationalPowers(exprStr, variable string) (string, bool) {
	parsed, errs := parser.Parse(exprStr)
	if len(errs) > 0 || parsed == nil {
		return exprStr, false
	}
	out, changed := foldExpPowersAST(parsed, variable)
	if !changed || out == nil {
		return exprStr, false
	}
	folded := strings.TrimSpace(formatExpr(out))
	if folded == "" {
		return exprStr, false
	}
	return folded, true
}

func foldExpPowersAST(e ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, ch := foldExpPowersAST(n.Expr, variable)
		if !ch {
			return e, false
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, true
	case *ast.BinaryExpr:
		l, chL := foldExpPowersAST(n.Left, variable)
		r, chR := foldExpPowersAST(n.Right, variable)
		cur := e
		if chL || chR {
			cur = &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
		}
		if folded, ok := foldOneExponentialPower(cur, variable); ok {
			return folded, true
		}
		return cur, chL || chR
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		ch := false
		for i, a := range n.Args {
			na, c := foldExpPowersAST(a, variable)
			args[i] = na
			ch = ch || c
		}
		cur := ast.Expr(n)
		if ch {
			cur = &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		if folded, ok := foldOneExponentialPower(cur, variable); ok {
			return folded, true
		}
		return cur, ch
	}
	return e, false
}

// foldOneExponentialPower rewrites this node if it is sqrt(b^u) or (b^u)^(non-integer).
func foldOneExponentialPower(e ast.Expr, variable string) (ast.Expr, bool) {
	var inner ast.Expr
	var exponent *big.Rat
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			inner, exponent = n.Args[0], big.NewRat(1, 2)
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			// Only fractional exponents create the radical tower this fold exists to avoid.
			if q, ok := evalNumericRationalConstant(n.Right); ok && q != nil && !q.IsInt() {
				inner, exponent = n.Left, q
			}
		}
	}
	if inner == nil || exponent == nil {
		return nil, false
	}
	base, baseExponent, isExpCall, ok := exponentialBaseAndExponent(inner, variable)
	if !ok {
		return nil, false
	}
	scaled := ast.Expr(&ast.BinaryExpr{
		Op:    ast.BinaryMul,
		Left:  cloneExprAST(baseExponent),
		Right: ast.NewNumberLiteral(new(big.Rat).Set(exponent)),
	})
	if isExpCall {
		// Keep the exp(...) idiom the caller wrote.
		return &ast.CallExpr{Callee: &ast.Symbol{Name: "exp"}, Args: []ast.Expr{scaled}}, true
	}
	return &ast.BinaryExpr{Op: ast.BinaryPow, Left: cloneExprAST(base), Right: scaled}, true
}

// exponentialBaseAndExponent decomposes exp(u) or b^u (b positive and free of the integration
// variable, u involving it) into its base and exponent. isExpCall records which spelling was
// matched so the rewrite can preserve it.
func exponentialBaseAndExponent(e ast.Expr, variable string) (base, exponent ast.Expr, isExpCall, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 &&
			exprContainsSymbol(n.Args[0], variable) {
			return &ast.Symbol{Name: "e"}, n.Args[0], true, true
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow &&
			!exprContainsSymbol(n.Left, variable) &&
			exprContainsSymbol(n.Right, variable) &&
			expBaseIsPositive(n.Left) {
			return n.Left, n.Right, false, true
		}
	}
	return nil, nil, false, false
}

// expBaseIsPositive reports whether an exponential base is provably positive, so that
// (b^u)^r = b^(u*r) selects a single real branch. Accepts Euler's number (the symbol e, which
// this package treats as a constant alongside pi) and positive rational literals. A symbolic
// parameter of unknown sign is rejected — folding it could silently pick a branch.
func expBaseIsPositive(base ast.Expr) bool {
	switch b := base.(type) {
	case *ast.Symbol:
		return b != nil && strings.EqualFold(b.Name, "e")
	case *ast.NumberLiteral:
		return b != nil && b.Value != nil && b.Value.Sign() > 0
	}
	return false
}

// hyperbolicExpFallbackTimeLimit bounds the exact-core hyperbolic→exponential retry. The
// expansion is exact, but some integrands that fail FAST in the hyperbolic tower grind in the
// exponential one; the bound keeps those at their existing quick failure.
const hyperbolicExpFallbackTimeLimit = 12 * time.Second

// containsHyperbolicCall reports whether expr contains any hyperbolic function call.
func containsHyperbolicCall(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil {
				switch strings.ToLower(t.Callee.Name) {
				case "sinh", "cosh", "tanh", "coth", "sech", "csch":
					found = true
					return
				}
			}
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
	return found
}

// isHyperbolicPolynomial reports whether e is a POLYNOMIAL in hyperbolic calls: sums,
// differences, products and non-negative integer powers of sinh/cosh/tanh/... with numeric or
// variable leaves, and no division or fractional power anywhere.
//
// Expanding such an expression to exponentials yields a finite Laurent polynomial in exp,
// which integrates termwise. Quotient or radical hyperbolic integrands instead expand to
// exponential RATIONAL functions whose reduction can grind, so they are excluded — the gate
// exists to admit only the family the expansion provably simplifies.
func isHyperbolicPolynomial(e ast.Expr) bool {
	if e == nil || !containsHyperbolicCall(e) {
		return false
	}
	var ok func(ast.Expr) bool
	ok = func(n ast.Expr) bool {
		switch t := n.(type) {
		case nil:
			return false
		case *ast.NumberLiteral, *ast.Symbol:
			return true
		case *ast.UnaryExpr:
			return ok(t.Expr)
		case *ast.CallExpr:
			if t.Callee == nil {
				return false
			}
			switch strings.ToLower(t.Callee.Name) {
			case "sinh", "cosh", "tanh", "coth", "sech", "csch":
				// The argument must be an ordinary (division-free) expression too.
				return len(t.Args) == 1 && ok(t.Args[0])
			}
			return false
		case *ast.BinaryExpr:
			switch t.Op {
			case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
				return ok(t.Left) && ok(t.Right)
			case ast.BinaryPow:
				q, isNum := evalNumericRationalConstant(t.Right)
				if !isNum || q == nil || !q.IsInt() || q.Sign() < 0 {
					return false
				}
				return ok(t.Left)
			case ast.BinaryDiv:
				// Division by a nonzero NUMERIC constant is just scaling and keeps the
				// expression polynomial — it is how a rational frequency is spelled, e.g. the
				// 3/2 in cosh(3/2*x). Division by anything else makes a genuine rational
				// function, which is the case this gate must exclude.
				if q, isNum := evalNumericRationalConstant(t.Right); isNum && q != nil && q.Sign() != 0 {
					return ok(t.Left)
				}
				return false
			}
			return false
		}
		return false
	}
	return ok(e)
}

// foldExponentialRationalPowersInMixedTower applies foldExponentialRationalPowers only when
// exprStr also contains a trigonometric or hyperbolic call.
//
// A radical over an exponential generator is fine by itself — exp(x)/(1+sqrt(exp(x)))
// integrates cleanly and its primitive is legitimately written with sqrt(exp(x)). The blow-up
// needs the radical-over-exp tower to coexist with a trig tower. Restricting the rewrite to
// that mixed case keeps the rescue without changing how any pure-exponential answer is spelled.
func foldExponentialRationalPowersInMixedTower(exprStr, variable string) (string, bool) {
	parsed, errs := parser.Parse(exprStr)
	if len(errs) > 0 || parsed == nil {
		return exprStr, false
	}
	if !containsTrigCall(parsed) && !containsHyperbolicCall(parsed) {
		return exprStr, false
	}
	return foldExponentialRationalPowers(exprStr, variable)
}

// integrateByStrippingAlgebraicConstantFactor integrates c*f by integrating f and scaling by
// the constant c, when c is an ALGEBRAIC CONSTANT (a radical of a number, e.g. sqrt(2)) and the
// integrand also mentions a symbolic parameter.
//
// Both conditions are required. An algebraic constant on its own is handled fine by the
// existing routes, and so is a symbolic-parameter radical; it is their compositum — a constant
// field Q(param)(sqrt 2) beneath a sqrt(param + x^2) tower — that makes the exact core grind
// without returning. Restricting to the conjunction leaves every other integrand's route and
// answer presentation exactly as before.
//
// Recursion terminates: the remainder carries no constant factor, so the gate cannot fire on it.
func integrateByStrippingAlgebraicConstantFactor(expr, variable string, opts *IntegrateOptions, tracers ...Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || expr == "" {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	if !containsAlgebraicNumericRadical(parsed, variable) || !mentionsSymbolicParameter(parsed, variable) {
		return nil, false
	}
	paramSet := make(map[string]bool, len(opts.Params))
	for _, p := range opts.Params {
		paramSet[p] = true
	}
	constStr, remaining, ok := extractConstantFactor(parsed, variable, paramSet)
	if !ok || remaining == nil || strings.TrimSpace(constStr) == "" {
		return nil, false
	}
	remainingStr := strings.TrimSpace(formatExpr(remaining))
	if remainingStr == "" || remainingStr == strings.TrimSpace(formatExpr(parsed)) {
		return nil, false
	}
	sub, err := IntegrateExpr(remainingStr, variable, &IntegrateOptions{
		AllowSplit:      opts.AllowSplit,
		AllowHeuristics: opts.AllowHeuristics,
		Verify:          opts.Verify,
		DisplayMode:     opts.DisplayMode,
		Params:          opts.Params,
		TimeLimit:       opts.TimeLimit,
	}, tracers...)
	if err != nil || sub == nil {
		return nil, false
	}
	inner := strings.TrimSpace(sub.Formatted)
	if inner == "" || isNonElementaryOutputString(inner) || containsExposedInternalVar(inner, variable) {
		return nil, false
	}
	formatted := "(" + constStr + ")*(" + inner + ")"
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: normalizeRedundantSymbolParens(formatted),
		// A pending-review sub-answer (Ferratica-6mvdk) has Verified=false, so this one is not
		// Verified either, and Semantics below inherits elementary_pending_review from it. The answer is
		// accepted exactly as before; only the label changes.
		Certificate: &IntegrationCertificate{
			Engine:   "constant-factor-strip",
			Method:   "algebraic-constant-times-parametric-integrand",
			Verified: sub.Certificate != nil && sub.Certificate.Verified,
			Reason:   "int c*f dx = c*int f dx for a constant c; the algebraic constant was factored out so the exact core integrates f without building the Q(param)(sqrt c) compositum",
		},
		Status:    IntegrationStatusSuccess,
		Semantics: sub.Semantics,
	}, true
}

// containsAlgebraicNumericRadical reports whether expr contains a radical of a pure NUMBER
// (sqrt(2), 3^(1/3), ...), i.e. an algebraic constant that enlarges the constant field.
func containsAlgebraicNumericRadical(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.CallExpr:
			if t.Callee != nil && strings.EqualFold(t.Callee.Name, "sqrt") && len(t.Args) == 1 {
				if _, isNum := evalNumericRationalConstant(t.Args[0]); isNum {
					found = true
					return
				}
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if t.Op == ast.BinaryPow {
				if q, isNum := evalNumericRationalConstant(t.Right); isNum && q != nil && !q.IsInt() {
					if _, baseNum := evalNumericRationalConstant(t.Left); baseNum {
						found = true
						return
					}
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

// mentionsSymbolicParameter reports whether expr carries something that enlarges the constant
// field beyond the rationals: a symbol other than the integration variable and the recognised
// constants pi and e, OR the imaginary unit.
//
// The imaginary unit must be checked separately because it is NOT an *ast.Symbol — the parser
// produces an *ast.ComplexLiteral, so collectSymbolNames never sees it (measured: for
// 1/((1+x)^2*sqrt(2)*sqrt(-i+x^2)) the collected symbol set is just {x}). It nonetheless
// extends the constant field to Q(i) exactly as a parameter does — algebraic_toolkits.go maps
// i to the minimal polynomial x^2+1 — so together with an algebraic constant such as sqrt(2)
// it produces the same degree-4 constant field under a radical tower that this gate exists to
// avoid (Ferratica-1rli).
func mentionsSymbolicParameter(e ast.Expr, variable string) bool {
	names := map[string]bool{}
	collectSymbolNames(e, names)
	for n := range names {
		low := strings.ToLower(n)
		if low == strings.ToLower(variable) || low == "pi" || low == "e" {
			continue
		}
		return true
	}
	return containsImaginaryUnit(e)
}

// containsImaginaryUnit reports whether expr contains a complex literal with a nonzero
// imaginary part.
func containsImaginaryUnit(e ast.Expr) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		if found || n == nil {
			return
		}
		switch t := n.(type) {
		case *ast.ComplexLiteral:
			if t.Imag != nil && t.Imag.Sign() != 0 {
				found = true
			}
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
	return found
}
