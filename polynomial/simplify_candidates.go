package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"slices"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/internal/ball"
)

// Candidates for a simpler form that the field simplifier does not find.
//
// Nothing here has to be right: every candidate is compared with its input by simplifyCertified before it is used, and is dropped
// when it is not certified or not shorter. Three sources make them:
//
//   - constants: the largest parts without symbols are guessed as rational combinations of 1, square roots, pi and logarithms
//     of primes from their numerical value (LLL), and written exactly when their minimal polynomial has degree 1 or 2;
//   - kernels: the quotient of polynomials in the kernels of the certificate, where the functional equations of gamma and the
//     parity of the odd functions are used, factored and expanded;
//   - angles: a rational function of the exponentials exp(i*u) as a quotient of sums of sines and cosines of multiples of u.

const (
	simplifyCandidateRounds = 4
	// simplifyCandidateMaxNodes bounds the expressions the candidates are made for. A longer one stays as it is.
	simplifyCandidateMaxNodes = 200
	constantGuessPrimes       = 4
	// gammaFormAllowance is how much longer a form with fewer gamma functions, factorials and binomials may be:
	// (1/2)*n*(n - 1) for binomial(n, 2).
	gammaFormAllowance = 2
	// kernelFactorMaxImage bounds the degree of the polynomial in one variable that the factorization of a candidate goes through
	// (spKroneckerImage). It grows with the product of the degrees: the Laplace transform of a function by cases with sin(1) and
	// cos(1) reached 483, and more than an hour. A larger quotient is written without factors, which loses only a candidate.
	kernelFactorMaxImage = 128
)

// simplifyFurther is the shortest certified form of e among the candidates, or e.
func simplifyFurther(e ast.Expr) ast.Expr {
	for range simplifyCandidateRounds {
		if exprSize(e) > simplifyCandidateMaxNodes {
			return e
		}
		next := simplerConstants(e)
		for _, source := range []func(ast.Expr) []string{kernelCandidates, angleCandidates} {
			limit := displayLength(next)
			if gammaCalls(next) > 0 {
				limit += gammaFormAllowance
			}
			candidates := source(next)
			if holdsCircularPower(next) {
				// Of two forms with one length the one without a power of a sine or cosine: 2*cos(2*x) + 1, not 4*cos(x)^2 - 1.
				limit++
				candidates = slices.DeleteFunc(candidates, func(text string) bool {
					parsed, err := parseStandaloneExpr(text)
					return err != nil || holdsCircularPower(parsed) && displayLength(parsed) >= limit-1
				})
			}
			next = shortestCertified(next, candidates, limit)
		}
		if sameExprAST(next, e) {
			return e
		}
		e = next
	}
	return e
}

// displayLength is the length of e as it is shown.
func displayLength(e ast.Expr) int { return len(TidyDisplayString(ast.Format(e))) }

// shortestCertified is the shortest of the candidates that is shorter than limit and certified to equal e, or e.
func shortestCertified(e ast.Expr, candidates []string, limit int) ast.Expr {
	type form struct {
		e    ast.Expr
		size int
	}
	var forms []form
	for _, text := range candidates {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			continue
		}
		if size := displayLength(parsed); size < limit {
			forms = append(forms, form{parsed, size})
		}
	}
	sort.SliceStable(forms, func(i, j int) bool { return forms[i].size < forms[j].size })
	for i, f := range forms {
		if i > 0 && sameExprAST(f.e, forms[i-1].e) {
			continue
		}
		if simplifyCertified(e, f.e) {
			return f.e
		}
	}
	return e
}

// ---- constants ----

// simplerConstants replaces the largest parts of e that are constants.
func simplerConstants(e ast.Expr) ast.Expr {
	if ast.IsRootNumber(e) {
		return canonicalRootNumber(e)
	}
	if isPlainConstant(e) {
		if out := simplerConstant(e); !sameExprAST(out, e) {
			return out
		}
	}
	return mapChildrenAST(e, simplerConstants)
}

// mapChildrenAST applies f to the operands of e.
func mapChildrenAST(e ast.Expr, f func(ast.Expr) ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: f(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: f(n.Left), Right: f(n.Right)}
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return n
		}
		out := *n
		out.Args = make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			out.Args[i] = f(a)
		}
		return &out
	}
	return e
}

func canonicalRootNumber(e ast.Expr) ast.Expr {
	name, _, _, ok := ast.RootNumberParts(e)
	if !ok {
		return e
	}
	r, err := readRootNumber(e)
	if err != nil {
		return e
	}
	return r.expr(name)
}

// isPlainConstant reports an expression in numbers, pi, e, i, RootOf(P, k) and elementary functions, without other symbols.
func isPlainConstant(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		return true
	case *ast.Symbol:
		return n.Name == "pi" || n.Name == "e" || isUnitName(n.Name)
	case *ast.UnaryExpr:
		return isPlainConstant(n.Expr)
	case *ast.BinaryExpr:
		return isPlainConstant(n.Left) && isPlainConstant(n.Right)
	case *ast.CallExpr:
		if ast.IsRootNumber(n) {
			return true
		}
		if n.Callee == nil || len(n.Args) != 1 || !isPlainConstant(n.Args[0]) {
			return false
		}
		switch name := certificateName(n); name {
		case "sqrt", "cbrt", "exp", "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
			return true
		default:
			return constantInverses[name]
		}
	}
	return false
}

// constantValueBall encloses an expression without free symbols.
func constantValueBall(c ball.Ctx, e ast.Expr) ball.Complex {
	run := &digitsRun{digits: 17, work: digitsWork, round: 1, ballsOnly: true, zeros: map[string]bool{}, reals: map[string]bool{}, shared: map[digitsKey]*digitsNode{}}
	run.c = c
	return run.value(run.build(e)).b
}

// simplerConstant is a shorter form of a constant, or e.
func simplerConstant(e ast.Expr) ast.Expr {
	constants := newAlgebraicConstants()
	algebraic := constants.scan(e)
	inverse := holdsInverseConstant(constants, e)
	if constants.irrational == 0 && !inverse || constants.irrational == 1 && !inverse && !constants.nested && !holdsRootNumber(e) && linearInRoot(e) {
		return e
	}
	var candidates []string
	var primes []int64
	var minimal []*big.Rat
	if algebraic {
		k, v, err := algebraicConstantField(e)
		if err != nil {
			return e
		}
		minimal = k.minimalPolynomial(v)
		switch len(minimal) {
		case 2:
			return ratLiteralAST(new(big.Rat).Neg(minimal[0]))
		case 3:
			candidates = append(candidates, quadraticNumberText(k, v, minimal)...)
		}
		if k.root != nil {
			candidates = append(candidates, rootPolynomialText(k, v)...)
		}
		degree := len(minimal) - 1
		if degree&(degree-1) != 0 {
			// A sum of square roots has a degree that is a power of 2 (Lang, Algebra, Ch. VI Thm 8.1).
			return shortestCertified(e, candidates, displayLength(e))
		}
		if degree <= 1<<constantGuessPrimes {
			primes = discriminantPrimes(minimal)
		}
	}
	if !algebraic || len(minimal) > 3 {
		candidates = append(candidates, guessedConstants(e, algebraic, primes)...)
	}
	limit := displayLength(e)
	return shortestCertified(e, candidates, limit)
}

// linearInRoot reports a constant with one root that is written as it stays: the root is in no divisor and in no power, and no two
// parts with it are multiplied. 1/(1+sqrt(2)) and cbrt(2)^3 are not.
func linearInRoot(e ast.Expr) bool {
	holds := func(e ast.Expr) bool {
		constants := newAlgebraicConstants()
		constants.scan(e)
		return constants.irrational > 0
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return linearInRoot(n.Expr)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryPow:
			return !holds(n.Left)
		case ast.BinaryDiv:
			return linearInRoot(n.Left) && !holds(n.Right)
		case ast.BinaryMul:
			if holds(n.Left) && holds(n.Right) {
				return false
			}
		}
		return linearInRoot(n.Left) && linearInRoot(n.Right)
	}
	return true
}

// quadraticNumberText writes a root of z^2 + b*z + c as -b/2 ± sqrt(b^2/4 - c).
func quadraticNumberText(k *constantField, v, minimal []*big.Rat) []string {
	b, c := minimal[1], minimal[0]
	half := new(big.Rat).Quo(b, big.NewRat(-2, 1))
	square := new(big.Rat).Mul(half, half)
	square.Sub(square, c)
	unit := ""
	if square.Sign() < 0 {
		square.Neg(square)
		unit = "*i"
	}
	text, _ := dsSqrtRat(square)
	sign := 0
	if ballDecide(func(ctx ball.Ctx) {
		z := k.branchValue(ctx, v)
		part := ctx.Sub(z, ball.FromReal(ctx.Rat(half)))
		s, known := part.Re.Sign()
		if unit != "" {
			s, known = part.Im.Sign()
		}
		if !known {
			ball.Fail(ball.Precision, "the sign of a square root is not decided")
		}
		sign = s
	}) != nil {
		return nil
	}
	root := "(" + text + ")" + unit
	whole := formatRat(half)
	switch {
	case half.Sign() == 0 && sign > 0:
		return []string{TidyDisplayString(root)}
	case half.Sign() == 0:
		return []string{TidyDisplayString("-" + root)}
	case sign > 0:
		return tidied([]string{whole + "+" + root, root + "-(" + formatRat(new(big.Rat).Neg(half)) + ")"})
	}
	return tidied([]string{whole + "-" + root})
}

func tidied(texts []string) []string {
	out := make([]string, len(texts))
	for i, t := range texts {
		out[i] = TidyDisplayString(t)
	}
	return out
}

// rootPolynomialText writes an element of Q(r) as a polynomial in the algebraic number r.
func rootPolynomialText(k *constantField, v []*big.Rat) []string {
	root := ast.Format(k.root.expr("x"))
	var terms []string
	for i := len(v) - 1; i >= 0; i-- {
		if v[i].Sign() == 0 {
			continue
		}
		text := formatRat(v[i]) // with its sign: -1/3*r^2
		switch {
		case i == 1:
			text += "*" + root
		case i > 1:
			text += fmt.Sprintf("*%s^%d", root, i)
		}
		terms = append(terms, text)
	}
	return tidied([]string{strings.ReplaceAll(strings.Join(terms, "+"), "+-", "-")})
}

// discriminantPrimes are the smallest primes that divide the discriminant of a polynomial or a denominator of it: every square root in the
// field of a root has its primes among those of the discriminant, 2 included (Lang, Algebra, Ch. VI §8, for the square roots).
func discriminantPrimes(p []*big.Rat) []int64 {
	r := ratResultant(p, dsRPDeriv(p))
	numbers := []*big.Int{r.Num(), r.Denom()}
	for _, c := range p {
		numbers = append(numbers, c.Denom())
	}
	return smallPrimesOf(numbers)
}

func smallPrimesOf(numbers []*big.Int) []int64 {
	var out []int64
	rest := new(big.Int)
	for p := int64(2); p < 1000 && len(out) < constantGuessPrimes; p++ {
		if !big.NewInt(p).ProbablyPrime(0) {
			continue
		}
		for _, n := range numbers {
			if n.Sign() != 0 && rest.Rem(n, big.NewInt(p)).Sign() == 0 {
				out = append(out, p)
				break
			}
		}
	}
	return out
}

// numeralsOf are the integers written in e, exponents left out.
func numeralsOf(e ast.Expr) []*big.Int {
	var out []*big.Int
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			if n.Value != nil {
				out = append(out, n.Value.Num(), n.Value.Denom())
			}
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			walk(n.Left)
			if n.Op != ast.BinaryPow {
				walk(n.Right)
			}
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}

// guessedConstants are rational combinations of a few numbers that agree with e to many digits.
func guessedConstants(e ast.Expr, algebraic bool, primes []int64) []string {
	type number struct {
		text  string
		value func(c ball.Ctx) ball.Complex
	}
	numeral := func(n int64) func(ball.Ctx) ball.Complex {
		return func(ball.Ctx) ball.Complex { return ball.FromInt(n) }
	}
	pi := number{"pi", func(c ball.Ctx) ball.Complex { return ball.FromReal(c.Pi()) }}
	basis := []number{{"1", numeral(1)}}
	if algebraic {
		products := []int64{1}
		for _, p := range primes {
			for _, d := range slices.Clone(products) {
				products = append(products, d*p)
			}
		}
		slices.Sort(products)
		for _, d := range products[1:] {
			basis = append(basis, number{fmt.Sprintf("sqrt(%d)", d), func(c ball.Ctx) ball.Complex { return c.Sqrt(ball.FromInt(d)) }})
		}
	} else {
		basis = append(basis, pi)
		for _, p := range smallPrimesOf(numeralsOf(e)) {
			basis = append(basis, number{fmt.Sprintf("log(%d)", p), func(c ball.Ctx) ball.Complex { return c.Log(ball.FromInt(p)) }})
		}
	}
	real := true
	if ballDecide(func(c ball.Ctx) {
		v := constantValueBall(c, e)
		if real = v.IsReal(); !real && v.Im.HasZero() && c.Prec < 1024 {
			ball.Fail(ball.Precision, "whether a constant is real is not decided")
		}
		real = real || v.Im.HasZero()
	}) != nil {
		return nil
	}
	if !real {
		for _, b := range slices.Clone(basis) {
			value := b.value
			basis = append(basis, number{b.text + "*i", func(c ball.Ctx) ball.Complex { return c.Mul(ball.I(), value(c)) }})
		}
	}
	values := []func(ball.Ctx) ball.Complex{func(c ball.Ctx) ball.Complex { return constantValueBall(c, e) }}
	for _, b := range basis {
		values = append(values, b.value)
	}
	var out []string
	for _, n := range integerRelations(values) {
		if n[0] == 0 {
			continue
		}
		var terms []string
		for j, b := range basis {
			if q := big.NewRat(-n[j+1], n[0]); q.Sign() != 0 {
				terms = append(terms, "("+formatRat(q)+")*"+b.text)
			}
		}
		if len(terms) == 0 {
			return []string{"0"}
		}
		// A term with a plus sign first saves a character: sqrt(2) - 1.
		slices.SortStableFunc(terms, func(a, b string) int {
			return signOrder(a) - signOrder(b)
		})
		out = append(out, tidied([]string{strings.Join(terms, "+"), combinedFraction(terms)})...)
		break
	}
	return out
}

// signOrder puts the terms (q)*text with q > 0 first.
func signOrder(term string) int {
	if strings.HasPrefix(term, "(-") {
		return 1
	}
	return 0
}

// combinedFraction writes the terms (q)*text over their common denominator.
func combinedFraction(terms []string) string {
	common := big.NewInt(1)
	type part struct {
		q    *big.Rat
		text string
	}
	var parts []part
	for _, t := range terms {
		end := strings.Index(t, ")*")
		q, ok := new(big.Rat).SetString(t[1:end])
		if !ok {
			return strings.Join(terms, "+")
		}
		parts = append(parts, part{q, t[end+2:]})
		common.Mul(common, new(big.Int).Quo(q.Denom(), new(big.Int).GCD(nil, nil, common, q.Denom())))
	}
	texts := make([]string, len(parts))
	for i, p := range parts {
		texts[i] = "(" + formatRat(new(big.Rat).Mul(p.q, new(big.Rat).SetInt(common))) + ")*" + p.text
	}
	return "(" + strings.Join(texts, "+") + ")/" + common.String()
}

// ---- kernels ----

var gammaFamily = map[string]bool{"Gamma": true, "gamma": true, "factorial": true, "binomial": true, "beta": true}

// countCalls counts the calls of e for which is holds.
func countCalls(e ast.Expr, is func(name string) bool) int {
	n := 0
	if c, ok := e.(*ast.CallExpr); ok && c.Callee != nil && is(certificateName(c)) {
		n = 1
	}
	mapChildrenAST(e, func(child ast.Expr) ast.Expr {
		n += countCalls(child, is)
		return child
	})
	return n
}

func gammaCalls(e ast.Expr) int {
	return countCalls(e, func(name string) bool { return gammaFamily[name] })
}

// rootOfPi is the square root of pi as the certificate writes it.
var rootOfPi = regexp.MustCompile(`\bpi\^\(1/2\)|\(pi\)\^\(1/2\)`)

// kernelCandidates writes e as a quotient of polynomials in the kernels of the certificate, with circular functions as kernels.
func kernelCandidates(e ast.Expr) []string {
	gammas := gammaCalls(e)
	odd := countCalls(e, func(name string) bool {
		return certificateOdd[name] || name == "arccos" || name == "erfc" || name == "abs"
	})
	logs := countCalls(e, func(name string) bool { return name == "exp" })
	if gammas == 0 && odd < 2 && logs == 0 {
		return nil
	}
	c := newSimplifyCertifier()
	c.plain = true
	c.factorials = gammas > 0 && countCalls(e, func(name string) bool { return name == "Gamma" || name == "beta" }) == 0
	if _, err := c.fraction(e); err != nil {
		return nil
	}
	f, err := c.fraction(e)
	if err != nil || !c.denominatorNotZero(f) || len(f.num.terms) > 400 || len(f.den.terms) > 400 {
		return nil
	}
	num, ok := c.reduce(f.num)
	if !ok {
		return nil
	}
	f = &spFraction{num, f.den}
	var out []string
	if factored, err := factorSmallFraction(f, c.g); err == nil {
		out = append(out, factored.Text, TidyDisplayString(factored.Text))
		if flat, _, err := ExpandFlatString(factored.Text); err == nil {
			out = append(out, flat)
		}
	} else {
		out = append(out, c.text(f))
	}
	if gammas == 0 {
		if odd >= 2 {
			return out
		}
		// Exponentials alone: (exp(s)-1)^2/exp(s)^2 is no simplification of 1-2*exp(-s)+exp(-2*s). One of them has to go.
		return slices.DeleteFunc(out, func(text string) bool {
			parsed, err := parseStandaloneExpr(text)
			return err != nil || countCalls(parsed, func(name string) bool { return name == "exp" }) >= logs
		})
	}
	for i, text := range out {
		out[i] = rootOfPi.ReplaceAllString(text, "sqrt(pi)") // gamma(1/2)
	}
	// gamma(n+1) = n*gamma(n) alone is no simplification.
	return slices.DeleteFunc(out, func(text string) bool {
		parsed, err := parseStandaloneExpr(text)
		return err != nil || gammaCalls(parsed) >= gammas
	})
}

// factorSmallFraction is factorFraction for polynomials whose factorization is quick.
func factorSmallFraction(f *spFraction, g *spGens) (*FactorResult, error) {
	for _, p := range []*spPoly{f.num, f.den} {
		// The common power of each kernel is taken out first and costs nothing: quotients of gamma functions have many.
		common := map[int]int{}
		first := true
		for k := range p.terms {
			held := map[int]int{}
			indices, exponents := spKeyPairs(k)
			for j, gi := range indices {
				if least, ok := common[gi]; first || ok {
					if !ok {
						least = exponents[j]
					}
					held[gi] = min(least, exponents[j])
				}
			}
			common, first = held, false
		}
		size := 1
		variables, degrees := spVarDegrees(p)
		for j, d := range degrees {
			if size *= d - common[variables[j]] + 1; size > kernelFactorMaxImage {
				return nil, ErrFactorDeclined
			}
		}
	}
	return factorFraction(f, g)
}

// ---- angles ----

// angleCandidates writes a rational function of circular functions as a quotient of trigonometric sums.
func angleCandidates(e ast.Expr) []string {
	circular := countCalls(e, func(name string) bool { return constantCirculars[name] })
	if circular < 2 && !holdsCircularPower(e) {
		return nil
	}
	c := newSimplifyCertifier()
	if _, err := c.fraction(e); err != nil {
		return nil
	}
	f, err := c.fraction(e)
	if err != nil || !c.denominatorNotZero(f) || len(f.num.terms) > 400 || len(f.den.terms) > 400 {
		return nil
	}
	gi, ok := c.g.index["i"]
	if !ok {
		return nil
	}
	// The kernels are exp(i*u) and i; everything else is a coefficient.
	turns := map[int]string{}
	for g, name := range c.g.names {
		if angle, isTurn := imaginaryExponent(name); isTurn && !c.g.inverse[g] {
			turns[g] = angle
		}
	}
	if len(turns) == 0 {
		return nil
	}
	num, den := f.num, f.den
	if len(turns) == 1 {
		for g, angle := range turns {
			if n, d, ok := cancelTurns(num, den, g, gi); ok {
				return turnQuotient(n, d, angle)
			}
		}
	}
	if len(den.terms) != 1 {
		return nil
	}
	if text, ok := wavesOverMonomial(num, den, turns, gi, c.g); ok {
		return []string{text, TidyDisplayString(text)}
	}
	return nil
}

func holdsCircularPower(e ast.Expr) bool {
	found := false
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		if b, ok := n.(*ast.BinaryExpr); ok && b.Op == ast.BinaryPow {
			if call, isCall := b.Left.(*ast.CallExpr); isCall && constantCirculars[certificateName(call)] {
				found = true
			}
		}
		return n
	})
	return found
}

// imaginaryExponent reads u from the kernel name exp(i*u).
func imaginaryExponent(name string) (string, bool) {
	inner, ok := strings.CutPrefix(name, "exp(")
	if !ok {
		return "", false
	}
	inner = strings.TrimSuffix(inner, ")")
	e, err := parseStandaloneExpr(inner)
	if err != nil {
		return "", false
	}
	found := 0
	var strip func(e ast.Expr) ast.Expr
	strip = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.Symbol:
			if isUnitName(n.Name) {
				found++
				return ast.NewInteger(big.NewInt(1))
			}
		case *ast.ComplexLiteral:
			if z, _, ok := evalGaussianConstant(n); ok && z.re.Sign() == 0 {
				found++
				return ratLiteralAST(z.im)
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
				return &ast.BinaryExpr{Op: n.Op, Left: strip(n.Left), Right: strip(n.Right)}
			}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: strip(n.Expr)}
		}
		return e
	}
	u := strip(e)
	if found != 1 || exprContainsSymbol(u, "i") {
		return "", false
	}
	return TidyDisplayString(ast.Format(u)), true
}

// gaussianPolynomial reads p as a polynomial in the generator g over Q(i).
func gaussianPolynomial(p *spPoly, g, gi int) ([][]*big.Rat, bool) {
	var out [][]*big.Rat
	for key, n := range p.terms {
		idx, exp := spKeyPairs(key)
		power, unit := 0, 0
		for j, at := range idx {
			switch at {
			case g:
				power = exp[j]
			case gi:
				unit = exp[j]
			default:
				return nil, false
			}
		}
		if unit > 1 || power > 200 {
			return nil, false
		}
		for len(out) <= power {
			out = append(out, nil)
		}
		out[power] = dsRPTrim(dsRPAdd(out[power], dsRPMonomial(new(big.Rat).SetFrac(n, p.den), unit)))
	}
	return out, true
}

func gaussianField() *constantField {
	k := newConstantField()
	k.min, k.near = []*big.Rat{big.NewRat(1, 1), new(big.Rat), big.NewRat(1, 1)}, ball.I()
	return k
}

// cancelTurns divides numerator and denominator by their greatest common divisor over Q(i).
func cancelTurns(num, den *spPoly, g, gi int) (n, d [][]*big.Rat, ok bool) {
	n, okN := gaussianPolynomial(num, g, gi)
	d, okD := gaussianPolynomial(den, g, gi)
	if !okN || !okD || len(n) == 0 {
		return nil, nil, false
	}
	k := gaussianField()
	common, err := k.gcd(n, d)
	if err != nil {
		return nil, nil, false
	}
	quotient := func(a [][]*big.Rat) [][]*big.Rat {
		a = k.trim(slices.Clone(a))
		out := make([][]*big.Rat, len(a)-len(common)+1)
		for len(a) >= len(common) {
			lead, shift := a[len(a)-1], len(a)-len(common)
			out[shift] = lead
			for i := range common {
				a[i+shift] = k.sub(a[i+shift], k.mul(lead, common[i]))
			}
			a = k.trim(a[:len(a)-1])
		}
		return out
	}
	return quotient(n), quotient(d), true
}

// waves are the coefficients of a sum of cos(m*u) and sin(m*u); m counts half turns.
type waves struct{ cos, sin map[int][]*big.Rat }

func (w waves) size() int { return len(w.cos) + len(w.sin) }

// centred reads z^(-centre2/2)*p(z) as a trigonometric sum, z = exp(i*u).
func centred(k *constantField, p [][]*big.Rat, centre2 int) waves {
	w := waves{map[int][]*big.Rat{}, map[int][]*big.Rat{}}
	unit := []*big.Rat{new(big.Rat), big.NewRat(1, 1)}
	put := func(m map[int][]*big.Rat, at int, v []*big.Rat) {
		if v = dsRPTrim(dsRPAdd(m[at], v)); len(v) == 0 {
			delete(m, at)
		} else {
			m[at] = v
		}
	}
	for j, c := range p {
		if len(c) == 0 {
			continue
		}
		at := 2*j - centre2 // z^(at/2) = cos + i*sin
		size, sign := at, int64(1)
		if at < 0 {
			size, sign = -at, -1
		}
		put(w.cos, size, c)
		if at != 0 {
			put(w.sin, size, k.mul(c, dsRPMul(dsRPInt(sign), unit)))
		}
	}
	return w
}

// scaled divides all coefficients by v and reports whether they are rational then.
func (w waves) scaled(k *constantField, v []*big.Rat) (waves, bool) {
	inverse, err := k.inverse(v)
	if err != nil {
		return w, false
	}
	out := waves{map[int][]*big.Rat{}, map[int][]*big.Rat{}}
	rational := true
	for m, c := range w.cos {
		out.cos[m] = k.mul(c, inverse)
		rational = rational && len(out.cos[m]) == 1
	}
	for m, c := range w.sin {
		out.sin[m] = k.mul(c, inverse)
		rational = rational && len(out.sin[m]) == 1
	}
	return out, rational
}

func (w waves) first() []*big.Rat {
	best, at := []*big.Rat(nil), -1
	for _, m := range []map[int][]*big.Rat{w.cos, w.sin} {
		for size, c := range m {
			if size > at {
				best, at = c, size
			}
		}
	}
	return best
}

// text writes a sum with rational coefficients; angle is u.
func (w waves) text(angle string) string {
	type wave struct {
		size int
		name string
		c    *big.Rat
	}
	var list []wave
	for m, c := range w.cos {
		list = append(list, wave{m, "cos", c[0]})
	}
	for m, c := range w.sin {
		list = append(list, wave{m, "sin", c[0]})
	}
	sort.Slice(list, func(i, j int) bool {
		if list[i].size != list[j].size {
			return list[i].size > list[j].size
		}
		return list[i].name < list[j].name
	})
	var terms []string
	for _, t := range list {
		factor := "(" + formatRat(t.c) + ")"
		if t.size > 0 {
			factor += "*" + t.name + "(" + waveAngle(t.size, angle) + ")"
		}
		terms = append(terms, factor)
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, "+")
}

// waveAngle is (m/2)*u.
func waveAngle(m int, angle string) string {
	return TidyDisplayString("(" + formatRat(big.NewRat(int64(m), 2)) + ")*(" + angle + ")")
}

func turnQuotient(n, d [][]*big.Rat, angle string) []string {
	k := gaussianField()
	low := func(p [][]*big.Rat) int { return slices.IndexFunc(p, func(c []*big.Rat) bool { return len(c) > 0 }) }
	centre := low(d) + len(d) - 1
	below := centred(k, d, centre)
	above := centred(k, n, centre)
	var out []string
	if lead := below.first(); lead != nil {
		b, okB := below.scaled(k, lead)
		a, okA := above.scaled(k, lead)
		if !okA || !okB {
			return nil
		}
		text := "(" + a.text(angle) + ")/(" + b.text(angle) + ")"
		if b.size() == 1 && b.cos[0] != nil {
			text = a.text(angle)
		}
		out = append(out, TidyDisplayString(text))
		if a.size() == 1 && b.size() == 1 {
			if text, ok := singleWaveQuotient(a, b, angle); ok {
				out = append(out, TidyDisplayString(text))
			}
		}
	}
	return out
}

// singleWaveQuotient writes sin/cos as tan, cos/sin as cot, 1/cos as sec and 1/sin as csc.
func singleWaveQuotient(a, b waves, angle string) (string, bool) {
	one := func(w waves) (size int, sine bool, c *big.Rat) {
		for m, v := range w.cos {
			return m, false, v[0]
		}
		for m, v := range w.sin {
			return m, true, v[0]
		}
		return 0, false, nil
	}
	m, sineAbove, p := one(a)
	n, sineBelow, q := one(b)
	name := ""
	switch {
	case n == 0:
		return "", false
	case m == n && sineAbove && !sineBelow:
		name = "tan"
	case m == n && !sineAbove && sineBelow:
		name = "cot"
	default:
		return "", false
	}
	return "(" + formatRat(new(big.Rat).Quo(p, q)) + ")*" + name + "(" + waveAngle(n, angle) + ")", true
}

// wavesOverMonomial writes num/den, den a monomial, as a sum of sines and cosines with coefficients in the other generators.
func wavesOverMonomial(num, den *spPoly, turns map[int]string, gi int, g *spGens) (string, bool) {
	shift := map[int]int{}
	outside := spConst(big.NewRat(1, 1))
	for key, n := range den.terms {
		idx, exp := spKeyPairs(key)
		outside = spConst(new(big.Rat).SetFrac(n, den.den))
		for j, at := range idx {
			if at == gi {
				return "", false
			}
			if _, isTurn := turns[at]; isTurn {
				shift[at] = exp[j]
				continue
			}
			power, err := spGen(at).pow(exp[j])
			if err != nil {
				return "", false
			}
			if outside, err = outside.mul(power); err != nil {
				return "", false
			}
		}
	}
	order := make([]int, 0, len(turns))
	for at := range turns {
		order = append(order, at)
	}
	slices.Sort(order)
	type wave struct {
		powers   []int
		cos, sin *spPoly
	}
	list := map[string]*wave{}
	for key, n := range num.terms {
		idx, exp := spKeyPairs(key)
		powers := make([]int, len(order))
		for j, at := range order {
			powers[j] = -shift[at]
		}
		coefficient := spConst(new(big.Rat).SetFrac(n, num.den))
		imaginary := false
		for j, at := range idx {
			if at == gi {
				imaginary = exp[j]%2 == 1
				if exp[j]%4 >= 2 {
					coefficient = coefficient.neg()
				}
				continue
			}
			if k := slices.Index(order, at); k >= 0 {
				powers[k] += exp[j]
				continue
			}
			power, err := spGen(at).pow(exp[j])
			if err != nil {
				return "", false
			}
			if coefficient, err = coefficient.mul(power); err != nil {
				return "", false
			}
		}
		sign := 1
		for _, p := range powers {
			if p != 0 {
				if p < 0 {
					sign = -1
				}
				break
			}
		}
		for j := range powers {
			powers[j] *= sign
		}
		id := fmt.Sprint(powers)
		w := list[id]
		if w == nil {
			w = &wave{powers: powers, cos: spZero(), sin: spZero()}
			list[id] = w
		}
		// c*z^p = c*cos + c*i*sin; a real sum has c real for cos and imaginary for sin.
		if imaginary {
			w.sin = w.sin.add(coefficient, -sign)
		} else {
			w.cos = w.cos.add(coefficient, 1)
		}
	}
	ids := make([]string, 0, len(list))
	for id := range list {
		ids = append(ids, id)
	}
	sort.Sort(sort.Reverse(sort.StringSlice(ids)))
	var terms []string
	for _, id := range ids {
		w := list[id]
		w.cos.normalize()
		w.sin.normalize()
		var angle []string
		for j, p := range w.powers {
			if p != 0 {
				angle = append(angle, fmt.Sprintf("(%d)*(%s)", p, turns[order[j]]))
			}
		}
		if !w.cos.isZero() {
			text, _ := w.cos.format(g)
			term := "(" + text + ")"
			if len(angle) > 0 {
				term += "*cos(" + strings.Join(angle, "+") + ")"
			}
			terms = append(terms, term)
		}
		if !w.sin.isZero() {
			if len(angle) == 0 {
				return "", false
			}
			text, _ := w.sin.format(g)
			terms = append(terms, "("+text+")*sin("+strings.Join(angle, "+")+")")
		}
	}
	if len(terms) == 0 {
		return "0", true
	}
	text, _ := outside.format(g)
	return "(" + strings.Join(terms, "+") + ")/(" + text + ")", true
}

// TrigSimplifyShortString is TrigSimplifyString, or the answer of SimplifyExactString where that is shorter.
func TrigSimplifyShortString(expr, variable string) (string, error) {
	out, err := TrigSimplifyString(expr, variable)
	if err != nil {
		return out, err
	}
	if other, errOther := SimplifyExactString(expr); errOther == nil && len(other) < len(out) {
		return other, nil
	}
	return out, nil
}
