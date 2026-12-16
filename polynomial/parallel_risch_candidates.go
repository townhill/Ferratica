package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

type Candidate struct {
	Key  string
	Expr ast.Expr
}

type CandidateOptions struct {
	MaxPolyDegree          int
	MaxKernelPower         int
	MaxKernelProduct       int
	MaxCandidates          int
	IncludeDenominatorLogs bool
}

func defaultCandidateOptions() CandidateOptions {
	return CandidateOptions{
		MaxPolyDegree:          4,
		MaxKernelPower:         2,
		MaxKernelProduct:       2,
		MaxCandidates:          250,
		IncludeDenominatorLogs: false,
	}
}

// GenerateCandidatesForParallelRisch is a broader Step B candidate generator intended for the
// Step C pipeline pass. It widens the default limits for small expressions and adds a few
// log(...) candidates derived from simple denominator factors (e.g. 1/x -> log(x),
// 1/(x*log(x)) -> log(log(x))).
func GenerateCandidatesForParallelRisch(expr ast.Expr, baseVar string) []Candidate {
	opts := defaultCandidateOptions()
	opts.MaxPolyDegree = 6
	opts.MaxKernelPower = 3
	opts.MaxKernelProduct = 3
	opts.MaxCandidates = 600
	opts.IncludeDenominatorLogs = true

	// Keep optional passes cheap on very large inputs.
	n := astNodeCount(expr)
	if n > 80 {
		opts.MaxPolyDegree = 4
		opts.MaxKernelPower = 2
		opts.MaxKernelProduct = 2
		opts.MaxCandidates = 300
	}
	if n > 160 {
		opts.MaxPolyDegree = 3
		opts.MaxKernelPower = 2
		opts.MaxKernelProduct = 1
		opts.MaxCandidates = 200
	}

	return GenerateCandidatesWithOptions(expr, baseVar, opts)
}

// GenerateCandidates implements Step B from para.md: build a conservative list of
// candidate terms φᵢ from the harvested kernels and simple denominator heuristics.
//
// This operates at the AST level and is intentionally conservative to avoid
// candidate explosion. Later phases can map these candidates into the tower
// representation and expand/close them under the derivation.
func GenerateCandidates(expr ast.Expr, baseVar string) []Candidate {
	return GenerateCandidatesWithOptions(expr, baseVar, defaultCandidateOptions())
}

func GenerateCandidatesWithOptions(expr ast.Expr, baseVar string, opts CandidateOptions) []Candidate {
	if expr == nil {
		return nil
	}
	if opts.MaxCandidates <= 0 {
		return nil
	}

	seen := make(map[string]ast.Expr, 64)
	score := make(map[string]int, 64)
	addScored := func(e ast.Expr, s int) {
		if e == nil {
			return
		}
		key := ast.FormatS(e)
		if _, ok := seen[key]; ok {
			// Keep the best (lowest) score.
			if old, ok := score[key]; ok && s < old {
				score[key] = s
			}
			return
		}
		if len(seen) >= opts.MaxCandidates {
			return
		}
		seen[key] = e
		score[key] = s
	}

	// Harvest kernels (Step A).
	kernels := HarvestKernels(expr, baseVar)
	// Per-kernel power bound: for algebraic/n-th-root kernels we want a small basis
	// {1, θ, ..., θ^{n-1}} when n is small, so candidate generation has a chance to
	// represent algebraic tower elements. This is capped to avoid explosion.
	kernelMaxPow := make(map[string]int, len(kernels))

	// Degree of the ansatz in the base variable. The base variable is a primitive
	// monomial (Dx = 1 lies in the constants), so Bronstein (2005a) Lemma 5.1.2 gives
	// deg(Dp) = deg(p) - 1 whenever D(lc(p)) = 0: an integral can be one degree HIGHER
	// in x than its integrand (x -> x^2/2, x*log(x) -> x^2*log(x)/2 - x^2/4). For an
	// integrand f = a/d this is Bronstein (2005a) bound (10.4) for a monomial with
	// delta(t) = 0, deg_x(b) <= 1 + max(deg_x(a), deg_x(d)), where b is the numerator
	// of the rational part b/(s*prod d_j^(j-1)) of Theorem 10.2.1; it bounds both the
	// polynomial part and the numerators the Hermite candidates below put over
	// D^(m-1). It is the bound phi(x) = x + 1 w.r.t. the weight (1,0,...,0) which
	// Du & Raab, JSC 130 (2025) 102432, Example 40 cites; their Example 5 (the
	// integral of x*cos(x)^2) is a worked instance with deg_x(integral) =
	// deg_x(integrand) + 1.
	//
	// opts.MaxPolyDegree caps max(deg_x(a), deg_x(d)) this optional pass accepts;
	// the +1 is applied after the cap so an integrand at the cap still gets its
	// full (10.4) bound. When the integrand is not rational in x at the AST level
	// (a non-integer power of an x-dependent base) there are no degrees to bound
	// from, and the ansatz keeps its heuristic degree 2.
	deg := 2
	if degA, degD, ok := rationalDegreesInVar(expr, baseVar); ok {
		deg = degA
		if degD > deg {
			deg = degD
		}
		if deg > opts.MaxPolyDegree {
			deg = opts.MaxPolyDegree
		}
		deg++
	}

	// Base polynomial powers {1, x, x^2, ... }.
	polyPows := make([]ast.Expr, 0, deg+1)
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	addScored(one, 0)
	polyPows = append(polyPows, one)
	x := ast.NewVariable(baseVar)
	for i := 1; i <= deg; i++ {
		p := powSymbol(x, i)
		addScored(p, 1+i)
		polyPows = append(polyPows, p)
	}

	// Kernel terms and simple closure.
	var kernelTerms []ast.Expr
	for _, k := range kernels {
		switch k.Kind {
		case KernelBaseVar:
			// already handled in polyPows
		case KernelCall:
			addScored(k.Expr, 10)
			kernelTerms = append(kernelTerms, k.Expr)
			kernelMaxPow[ast.FormatS(k.Expr)] = opts.MaxKernelPower
			// Minimal closure for trig kernels: add the pair (sin/cos) on same argument.
			if c, ok := k.Expr.(*ast.CallExpr); ok && c != nil && c.Callee != nil && len(c.Args) == 1 {
				name := lowerASCII(c.Callee.Name)
				arg := c.Args[0]
				switch name {
				case "sin":
					addScored(ast.NewCall("cos", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("cos", arg))
				case "cos":
					addScored(ast.NewCall("sin", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("sin", arg))
				// Minimal closure for common hyperbolic kernels.
				// This is only meant to catch simple derivative pairs like:
				//   D(tanh(u)) = sech(u)^2 · D(u)
				//   D(sinh(u)) = cosh(u) · D(u)
				case "sinh":
					addScored(ast.NewCall("cosh", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("cosh", arg))
				case "cosh":
					addScored(ast.NewCall("sinh", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("sinh", arg))
				case "tanh":
					addScored(ast.NewCall("sech", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("sech", arg))
					// D(log(cosh(arg))) = arg'*tanh(arg). The coefficient
					// solver supplies the constant arg' factor.
					addScored(ast.NewCall("log", ast.NewCall("cosh", cloneExprAST(arg))), 12)
				case "sech":
					addScored(ast.NewCall("tanh", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("tanh", arg))
				case "coth":
					addScored(ast.NewCall("csch", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("csch", arg))
					// D(log(sinh(arg))) = arg'*coth(arg).
					addScored(ast.NewCall("log", ast.NewCall("sinh", cloneExprAST(arg))), 12)
				case "csch":
					addScored(ast.NewCall("coth", arg), 10)
					kernelTerms = append(kernelTerms, ast.NewCall("coth", arg))
				case "log":
					// Common in results for 1/(x*log(x)) etc.
					addScored(ast.NewCall("log", k.Expr), 25)
				}
			}
		case KernelNonIntegerPower:
			addScored(k.Expr, 30)
			kernelTerms = append(kernelTerms, k.Expr)
			key := ast.FormatS(k.Expr)
			maxPow := opts.MaxKernelPower
			if den, ok := nonIntegerPowerExponentDenom(k.Expr); ok {
				need := den - 1
				// Cap: higher-degree algebraic bases explode quickly.
				if need > 6 {
					need = 6
				}
				if need > maxPow {
					maxPow = need
				}
			}
			kernelMaxPow[key] = maxPow

			// Also add a canonicalized literal-rational exponent form when possible.
			// The parser may represent 1/6 as "(/ 1 6)"; using a NumberLiteral makes
			// downstream formatting/deduplication more consistent.
			if pow, ok := k.Expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow {
				if r, ok := evalNumericRat(pow.Right); ok && r != nil && !r.IsInt() {
					canon := ast.NewPower(pow.Left, ast.NewNumberLiteral(r))
					addScored(canon, 30)
					kernelTerms = append(kernelTerms, canon)
					canonKey := ast.FormatS(canon)
					if _, ok := kernelMaxPow[canonKey]; !ok || kernelMaxPow[canonKey] < maxPow {
						kernelMaxPow[canonKey] = maxPow
					}
				}
			}
		}
	}

	// Kernel powers θ^2, θ^3, ... (bounded).
	// Keep these around so we can also form mixed products like x^i*θ^p and θ^p*ψ.
	var kernelPowers []ast.Expr
	if opts.MaxKernelPower >= 2 {
		for _, kt := range kernelTerms {
			maxPow := opts.MaxKernelPower
			if mp, ok := kernelMaxPow[ast.FormatS(kt)]; ok && mp > maxPow {
				maxPow = mp
			}
			for p := 2; p <= maxPow; p++ {
				pow := powExprByInt(kt, p)
				addScored(pow, 40+p)
				kernelPowers = append(kernelPowers, pow)
			}
		}
	}

	// Products with base polynomial powers: x^i * θ
	for _, pp := range polyPows {
		for _, kt := range kernelTerms {
			addScored(ast.NewMul(pp, kt), 20)
		}
	}

	// Products with base polynomial powers and kernel powers: x^i * θ^p
	// This is important for common integration-by-parts families like x*log(x)^2,
	// as well as exp(x)*sin(x)^2-style terms.
	for _, pp := range polyPows {
		for _, kp := range kernelPowers {
			addScored(ast.NewMul(pp, kp), 28)
		}
	}

	// Products of kernels (e.g. exp(x)*sin(x)).
	if opts.MaxKernelProduct >= 2 {
		for i := 0; i < len(kernelTerms); i++ {
			for j := i + 1; j < len(kernelTerms); j++ {
				addScored(ast.NewMul(kernelTerms[i], kernelTerms[j]), 30)
			}
		}
	}

	// Products mixing powers with other kernels: θ^p * ψ
	if opts.MaxKernelProduct >= 2 && len(kernelPowers) > 0 {
		for _, kp := range kernelPowers {
			for _, kt := range kernelTerms {
				addScored(ast.NewMul(kp, kt), 34)
			}
		}
	}

	// Denominator quotient heuristics for simple powers: 1/x^n -> include 1/x^(n-1).
	// This is a minimal, AST-local subset of the "squarefree factor" idea in para.md.
	// Walk all division nodes, not only a top-level quotient, so additive expressions
	// such as F(x)+c/x still propose log(x) for the derivative-combination solve.
	addDenominatorCandidatesFromDivisions(expr, baseVar, opts, func(e ast.Expr, score int) {
		addScored(e, score)
	})
	addDifferentialFieldReductionCandidates(expr, baseVar, polyPows, kernelTerms, kernelPowers, func(e ast.Expr, score int) {
		addScored(e, score)
	})

	out := make([]Candidate, 0, len(seen))
	for k, e := range seen {
		out = append(out, Candidate{Key: k, Expr: e})
	}
	sort.Slice(out, func(i, j int) bool {
		si := score[out[i].Key]
		sj := score[out[j].Key]
		if si != sj {
			return si < sj
		}
		return out[i].Key < out[j].Key
	})
	return out
}

// addDifferentialFieldReductionCandidates adds the finite ansatz spaces dictated by
// Hermite reduction and primitive-polynomial reduction. For a repeated denominator
// D^m, the rational part of a primitive has principal part P/D^(m-1). For a monomial
// x^r in the denominator, integrating in the primitive extension generated by log(x)
// requires x^(1-r) times the bounded polynomial basis in log(x). The later Step-C
// solver determines all coefficients and accepts only exact in-field identities.
func addDifferentialFieldReductionCandidates(
	expr ast.Expr,
	baseVar string,
	polyPows, kernelTerms, kernelPowers []ast.Expr,
	add func(ast.Expr, int),
) {
	if expr == nil || baseVar == "" || add == nil {
		return
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv {
				addReductionCandidatesForDenominator(n.Right, baseVar, polyPows, kernelTerms, kernelPowers, add)
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
}

func addReductionCandidatesForDenominator(
	den ast.Expr,
	baseVar string,
	polyPows, kernelTerms, kernelPowers []ast.Expr,
	add func(ast.Expr, int),
) {
	pow, ok := den.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return
	}
	exponent, ok := evalNumericRationalConstant(pow.Right)
	if !ok || exponent == nil || exponent.Sign() <= 0 {
		return
	}

	// Hermite's repeated-denominator ansatz P/D^(m-1), kept deliberately
	// bounded because this is an optional candidate pass.
	if exponent.IsInt() && exponent.Num().IsInt64() && exponent.Num().Int64() >= 2 && astNodeCount(pow.Left) <= 20 {
		m := exponent.Num().Int64()
		principalDen := cloneExprAST(pow.Left)
		if m > 2 {
			principalDen = ast.NewPower(principalDen, ast.NewNumberLiteral(big.NewRat(m-1, 1)))
		}
		principal := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), principalDen)
		add(principal, 4)
		for _, p := range polyPows {
			add(ast.NewMul(cloneExprAST(p), cloneExprAST(principal)), 5)
		}
		for _, k := range kernelTerms {
			add(ast.NewMul(cloneExprAST(k), cloneExprAST(principal)), 6)
			for _, p := range polyPows {
				add(ast.NewMul(ast.NewMul(cloneExprAST(p), cloneExprAST(k)), cloneExprAST(principal)), 7)
			}
		}
		for _, k := range kernelPowers {
			add(ast.NewMul(cloneExprAST(k), cloneExprAST(principal)), 8)
		}
	}

	// Power-rule basis for x^(-r)*P(log(x)). This is the finite recurrence
	// I_n(r)=x^(1-r)log(x)^n/(1-r)-n*I_(n-1)(r)/(1-r).
	if isSymbolNamed(pow.Left, baseVar) && exponent.Cmp(big.NewRat(1, 1)) != 0 {
		power := new(big.Rat).Sub(big.NewRat(1, 1), exponent)
		carrier := ast.NewPower(ast.NewVariable(baseVar), ast.NewNumberLiteral(power))
		add(carrier, 4)
		for _, k := range kernelTerms {
			add(ast.NewMul(cloneExprAST(carrier), cloneExprAST(k)), 5)
		}
		for _, k := range kernelPowers {
			add(ast.NewMul(cloneExprAST(carrier), cloneExprAST(k)), 6)
		}
	}
}

func addDenominatorCandidatesFromDivisions(expr ast.Expr, baseVar string, opts CandidateOptions, add func(ast.Expr, int)) {
	if expr == nil || add == nil {
		return
	}
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryDiv && n.Right != nil {
				addDenominatorQuotients(func(candidate ast.Expr) { add(candidate, 5) }, n.Right, baseVar)
				if opts.IncludeDenominatorLogs {
					addDenominatorLogs(func(candidate ast.Expr) { add(candidate, 12) }, n.Right, baseVar)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, arg := range n.Args {
				walk(arg)
			}
		}
	}
	walk(expr)
}

func addDenominatorQuotients(add func(ast.Expr), den ast.Expr, baseVar string) {
	var factors []ast.Expr
	collectMulFactorsSimple(den, &factors)
	if len(factors) == 0 {
		factors = []ast.Expr{den}
	}
	for _, f := range factors {
		base, exp, ok := matchSymbolPowInt(f, baseVar)
		if ok {
			if exp >= 2 {
				add(ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(exp-1), 1)))))
			}
			continue
		}

		// (x ± c)^n -> include 1/(x ± c)^(n-1) (useful for rational families).
		if base, exp, ok := matchAffinePowInt(f, baseVar); ok && exp >= 2 {
			add(ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(exp-1), 1)))))
		}
	}
}

func matchAffinePowInt(e ast.Expr, baseVar string) (ast.Expr, int, bool) {
	// (x ± c)^n where c is numeric.
	bin, ok := e.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return nil, 0, false
	}
	n, ok := bin.Right.(*ast.NumberLiteral)
	if !ok || n == nil || n.Value == nil || !n.Value.IsInt() {
		return nil, 0, false
	}
	if !isSimpleAffineInVar(bin.Left, baseVar) {
		return nil, 0, false
	}
	return bin.Left, int(n.Value.Num().Int64()), true
}

func addDenominatorLogs(add func(ast.Expr), den ast.Expr, baseVar string) {
	if den == nil || baseVar == "" {
		return
	}
	// Only add log(...) candidates for reasonably small expressions.
	if astNodeCount(den) > 20 {
		return
	}

	// Always try log(den) itself when small.
	add(ast.NewCall("log", den))

	// If den is a product, add log of individual factors (useful for 1/(x*log(x))).
	var factors []ast.Expr
	collectMulFactorsSimple(den, &factors)
	if len(factors) == 0 {
		factors = []ast.Expr{den}
	}

	for _, f := range factors {
		if f == nil {
			continue
		}
		// x -> log(x) (captures 1/x).
		if s, ok := f.(*ast.Symbol); ok && s != nil && s.Name == baseVar {
			add(ast.NewCall("log", s))
			continue
		}

		// (x + c) / (x - c) -> log(x±c) (captures 1/(x±c)).
		if isSimpleAffineInVar(f, baseVar) {
			add(ast.NewCall("log", f))
			continue
		}

		// For simple factors f (including f = log(x)), add log(f).
		if astNodeCount(f) <= 10 {
			add(ast.NewCall("log", f))
		}
	}
}

func matchSymbolPowInt(e ast.Expr, baseVar string) (ast.Expr, int, bool) {
	// x
	if s, ok := e.(*ast.Symbol); ok && s != nil && s.Name == baseVar {
		return s, 1, true
	}
	// x^n
	bin, ok := e.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return nil, 0, false
	}
	s, ok := bin.Left.(*ast.Symbol)
	if !ok || s == nil || s.Name != baseVar {
		return nil, 0, false
	}
	n, ok := bin.Right.(*ast.NumberLiteral)
	if !ok || n == nil || n.Value == nil || !n.Value.IsInt() {
		return nil, 0, false
	}
	return s, int(n.Value.Num().Int64()), true
}

func isSimpleAffineInVar(e ast.Expr, baseVar string) bool {
	bin, ok := e.(*ast.BinaryExpr)
	if !ok || bin == nil {
		return false
	}
	if bin.Op != ast.BinaryAdd && bin.Op != ast.BinarySub {
		return false
	}
	// x ± c or c ± x
	isVar := func(x ast.Expr) bool {
		s, ok := x.(*ast.Symbol)
		return ok && s != nil && s.Name == baseVar
	}
	isConst := func(x ast.Expr) bool {
		n, ok := x.(*ast.NumberLiteral)
		return ok && n != nil && n.Value != nil
	}
	if (isVar(bin.Left) && isConst(bin.Right)) || (isConst(bin.Left) && isVar(bin.Right)) {
		return true
	}
	return false
}

func powSymbol(sym *ast.Symbol, exp int) ast.Expr {
	if exp <= 1 {
		return sym
	}
	return ast.NewPower(sym, ast.NewNumberLiteral(big.NewRat(int64(exp), 1)))
}

// nonIntegerPowerExponentDenom extracts the denominator q of a literal rational exponent p/q
// from a non-integer power kernel expression base^(p/q). Returns (q, true) when available.
func nonIntegerPowerExponentDenom(kernel ast.Expr) (int, bool) {
	bin, ok := kernel.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryPow {
		return 0, false
	}
	r, ok := evalNumericRat(bin.Right)
	if !ok || r == nil {
		return 0, false
	}
	if r.IsInt() {
		return 0, false
	}
	den := r.Denom()
	if den == nil || !den.IsInt64() {
		return 0, false
	}
	q := den.Int64()
	if q <= 1 || q > 12 {
		return 0, false
	}
	return int(q), true
}

// powExprByInt raises e to a positive integer power k, trying to keep simple rational-power
// kernels in canonical form: (base^(p/q))^k becomes base^(k*p/q) when possible.
func powExprByInt(e ast.Expr, k int) ast.Expr {
	if e == nil || k < 0 {
		return nil
	}
	if k == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if k == 1 {
		return e
	}
	if bin, ok := e.(*ast.BinaryExpr); ok && bin != nil && bin.Op == ast.BinaryPow {
		if r, ok := evalNumericRat(bin.Right); ok && r != nil {
			rk := new(big.Rat).Mul(r, big.NewRat(int64(k), 1))
			if rk.Sign() == 0 {
				return ast.NewNumberLiteral(big.NewRat(1, 1))
			}
			return ast.NewPower(bin.Left, ast.NewNumberLiteral(rk))
		}
	}
	return ast.NewPower(e, ast.NewNumberLiteral(bigRatFromInt(k)))
}

// evalNumericRat evaluates a purely-numeric AST expression to an exact rational.
// It supports number literals and numeric +,-,*,/ compositions.
func evalNumericRat(e ast.Expr) (*big.Rat, bool) {
	if e == nil {
		return nil, false
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		if n == nil {
			return nil, false
		}
		r, ok := evalNumericRat(n.Expr)
		if !ok || r == nil {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return r, true
		case ast.UnaryMinus:
			return r.Neg(r), true
		default:
			return nil, false
		}
	case *ast.BinaryExpr:
		if n == nil {
			return nil, false
		}
		a, okA := evalNumericRat(n.Left)
		b, okB := evalNumericRat(n.Right)
		if !okA || !okB || a == nil || b == nil {
			return nil, false
		}
		out := new(big.Rat)
		switch n.Op {
		case ast.BinaryAdd:
			return out.Add(a, b), true
		case ast.BinarySub:
			return out.Sub(a, b), true
		case ast.BinaryMul:
			return out.Mul(a, b), true
		case ast.BinaryDiv:
			if b.Sign() == 0 {
				return nil, false
			}
			return out.Quo(a, b), true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func bigRatFromInt(n int) *big.Rat {
	return big.NewRat(int64(n), 1)
}

func lowerASCII(s string) string {
	b := []byte(s)
	for i := range b {
		if b[i] >= 'A' && b[i] <= 'Z' {
			b[i] = b[i] - 'A' + 'a'
		}
	}
	return string(b)
}

func astNodeCount(expr ast.Expr) int {
	if expr == nil {
		return 0
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return 1
	case *ast.UnaryExpr:
		if n == nil {
			return 1
		}
		return 1 + astNodeCount(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return 1
		}
		return 1 + astNodeCount(n.Left) + astNodeCount(n.Right)
	case *ast.CallExpr:
		if n == nil {
			return 1
		}
		sum := 1
		for _, a := range n.Args {
			sum += astNodeCount(a)
		}
		return sum
	default:
		return 1
	}
}

// rationalDegreesInVar returns upper bounds on deg_x(a) and deg_x(d) for expr read as
// a rational function a/d of x = baseVar whose coefficients are the x-free
// subexpressions and the call kernels (treated as constants w.r.t. x). It reports false when expr is not rational in x at the AST level:
// a non-integer or symbolic exponent on an x-dependent base, or an unknown node.
func rationalDegreesInVar(expr ast.Expr, baseVar string) (int, int, bool) {
	// Degrees past this are far beyond any ansatz cap; stop before int overflow.
	const maxDeg = 1 << 20
	if expr == nil {
		return 0, 0, true
	}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return 0, 0, true
	case *ast.Symbol:
		if n != nil && n.Name == baseVar {
			return 1, 0, true
		}
		return 0, 0, true
	case *ast.CallExpr:
		return 0, 0, true
	case *ast.UnaryExpr:
		if n == nil {
			return 0, 0, true
		}
		return rationalDegreesInVar(n.Expr, baseVar)
	case *ast.BinaryExpr:
		if n == nil {
			return 0, 0, true
		}
		if n.Op == ast.BinaryPow {
			a, d, ok := rationalDegreesInVar(n.Left, baseVar)
			if !ok {
				return 0, 0, false
			}
			r, ok := evalNumericRat(n.Right)
			if !ok || r == nil || !r.IsInt() || !r.Num().IsInt64() {
				return 0, 0, false
			}
			e := r.Num().Int64()
			if e == 0 {
				// review 2026-10-29: x^0 is the constant 1; the guard below divides by e.
				return 0, 0, true
			}
			if e < 0 {
				a, d, e = d, a, -e
			}
			if e > maxDeg || (a > 0 && a > maxDeg/int(e)) || (d > 0 && d > maxDeg/int(e)) {
				return 0, 0, false
			}
			return a * int(e), d * int(e), true
		}
		a1, d1, ok1 := rationalDegreesInVar(n.Left, baseVar)
		a2, d2, ok2 := rationalDegreesInVar(n.Right, baseVar)
		if !ok1 || !ok2 {
			return 0, 0, false
		}
		var a, d int
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			// a1/d1 +- a2/d2 = (a1*d2 +- a2*d1)/(d1*d2)
			a, d = a1+d2, d1+d2
			if a2+d1 > a {
				a = a2 + d1
			}
		case ast.BinaryMul:
			a, d = a1+a2, d1+d2
		case ast.BinaryDiv:
			a, d = a1+d2, d1+a2
		default:
			return 0, 0, false
		}
		if a > maxDeg || d > maxDeg {
			return 0, 0, false
		}
		return a, d, true
	default:
		return 0, 0, false
	}
}
