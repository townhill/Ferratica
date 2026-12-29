package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"
	"sync"
	"time"

	"ferratica/ast"
)

// Exact constants in results: the inverse trigonometric functions at the arguments where their
// principal value is a rational multiple of pi, and roots of rational numbers with what can be
// taken out of the root taken out (arcsin(1) = pi/2, sqrt(9/2) = 3*sqrt(2)/2).
//
// The commands simplify and defint use them. SimplifyAutoString itself is left as it is, because
// solve, dsolve, sum and the matrix commands read its text.

const (
	// exactRootMaxBits bounds the numerator and the denominator under a root that is reduced.
	exactRootMaxBits = 2048
	// exactRootFactorBits is the size up to which a cofactor without small primes is factored in
	// full; a larger one is only tested for being a perfect power.
	exactRootFactorBits = 96
	// exactRootMaxIndex bounds the index of a root that is reduced.
	exactRootMaxIndex = 64
	// exactConstantRounds bounds how often a result is simplified again after constants in it were
	// replaced.
	exactConstantRounds = 3
)

// exactInverses holds the functions, by their name in dfEnv.call, that have the table values. The
// hyperbolic ones have only their zero: arcsinh(0), arccosh(1), arctanh(0).
var exactInverses = map[string]bool{
	"arcsin": true, "arccos": true, "arctan": true, "arccot": true, "arcsec": true, "arccsc": true,
	"arcsinh": true, "arccosh": true, "arctanh": true,
}

// SimplifyExactString is SimplifyAutoString with exact constants: the values of the inverse
// trigonometric functions at the table arguments and the reduced roots of rational numbers. A
// result that holds neither is the text of SimplifyAutoString, unchanged. abs, sign, max, min,
// floor, ceiling and heaviside of numbers and exact constants have their values (foldStepValues), and
// a function by cases is simplified case by case (simplifyCases).
func SimplifyExactString(expr string) (string, error) { return simplifyExact(expr, nil) }

// SimplifyExactWithin is SimplifyExactString, stopped after limit (0: never). A simplification that is
// stopped gives the shortest form certified until then, or expr itself, and its calculation goes on until the
// process ends.
func SimplifyExactWithin(expr string, limit time.Duration) (result string, stopped bool, err error) {
	if limit <= 0 {
		result, err = SimplifyExactString(expr)
		return result, false, err
	}
	var mu sync.Mutex
	best := ""
	type answer struct {
		text string
		err  error
	}
	done := make(chan answer, 1)
	go func() {
		defer func() {
			if r := recover(); r != nil {
				done <- answer{err: fmt.Errorf("internal error: %v", r)}
			}
		}()
		text, err := simplifyExact(expr, func(form string) {
			mu.Lock()
			defer mu.Unlock()
			best = form
		})
		done <- answer{text, err}
	}()
	timer := time.NewTimer(limit)
	defer timer.Stop()
	select {
	case a := <-done:
		return a.text, false, a.err
	case <-timer.C:
	}
	mu.Lock()
	defer mu.Unlock()
	if best == "" {
		return TidyDisplayString(expr), true, nil
	}
	return complexLiteralPublicNotation(best), true, nil
}

// factorOne is a factor 1 in front of a product, which the field simplifier leaves in arguments.
var factorOne = regexp.MustCompile(`(^|[(,+\- ])1\*`)

// simplifyExact is simplifyExactForms with the candidates of simplify_candidates.go after it.
func simplifyExact(expr string, found func(string)) (string, error) {
	result, err := simplifyExactForms(expr, found)
	if err != nil {
		return result, err
	}
	parsed, errParse := parseStandaloneExpr(result)
	if errParse != nil {
		return result, nil
	}
	if found != nil {
		found(result)
	}
	if factorOne.MatchString(result) {
		result = TidyDisplayString(result) // cos(1*x)
	}
	further := simplifyFurther(parsed)
	if sameExprAST(further, parsed) {
		// The roots of rationals in the input itself: sqrt(1/2) is sqrt(2)/2, not 1/sqrt(2).
		if input, err := parseStandaloneExpr(expr); err == nil {
			if folded, changed := foldExactConstants(input); changed {
				if constant, ok := exactConstantText(folded); ok && len(constant) < len(result) {
					return constant, nil
				}
			}
		}
		return result, nil
	}
	text := complexLiteralPublicNotation(TidyDisplayString(ast.Format(further)))
	if constant, ok := exactConstantText(further); ok && len(constant) <= len(text) {
		return constant, nil
	}
	return text, nil
}

func simplifyExactForms(expr string, found func(string)) (string, error) {
	if parsed, ok := readCases(expr); ok {
		return simplifyCases(parsed)
	}
	result, err := simplifyAutoReporting(expr, found)
	for round := 0; err == nil && round < exactConstantRounds; round++ {
		parsed, errParse := parseStandaloneExpr(result)
		if errParse != nil {
			return result, nil // a display form that is not read back (a root sum) stays as it is
		}
		// Folding comes after simplifying: arcsin(x/x) is arcsin(1).
		folded, changed := foldExactConstants(parsed)
		if valued := foldCircularValues(folded); !sameExprAST(valued, folded) {
			folded, changed = valued, true
		}
		if stepped := foldStepValues(folded); !sameExprAST(stepped, folded) {
			folded, changed = stepped, true
		}
		if !changed {
			return result, nil
		}
		if constant, ok := exactConstantText(folded); ok {
			return constant, nil
		}
		// The constants can combine with the rest (arcsin(1)*2 is pi), so the result is simplified
		// again, unless that only makes it longer.
		plain := TidyDisplayString(ast.Format(folded))
		if found != nil {
			found(plain)
		}
		again, errAgain := simplifyAutoReporting(plain, found)
		if errAgain != nil || len(again) > len(plain) {
			return plain, nil
		}
		result = again
	}
	return result, err
}

func simplifyAutoReporting(expr string, found func(string)) (string, error) {
	text, _, err := simplifyAuto(expr, found)
	return text, err
}

// foldExactConstants replaces the inverse trigonometric functions at table arguments and the
// reducible roots of rational numbers in e, and reports whether it replaced anything.
func foldExactConstants(e ast.Expr) (ast.Expr, bool) {
	changed := false
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		value, ok := exactRootValue(n)
		if !ok {
			value, ok = exactInverseTrigValue(n)
		}
		if !ok {
			return n
		}
		changed = true
		return value
	})
	if !changed {
		return e, false
	}
	return out, true
}

// exactInverseTrigValue is the value of an inverse trigonometric function whose argument is a
// constant of the tables of definite_form_calls.go, as a rational multiple of pi.
func exactInverseTrigValue(e ast.Expr) (ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if name, _ := dfCallName(call.Callee.Name, 1); !exactInverses[name] {
		return nil, false
	}
	v := newDfEnv()
	var value *dfForm
	if _, ok := dfTry(func() {
		if arg := v.fromAST(call.Args[0]); arg.isConstant() {
			value = v.fromAST(ast.NewCall(call.Callee.Name, v.sumAST(arg)))
		}
	}); !ok || value == nil {
		return nil, false
	}
	if _, isRational := v.scaleOfPi(value); !isRational {
		return nil, false
	}
	return v.constantAST(value), true
}

// scaleOfPi is q for u = q*pi with a rational q.
func (v *dfEnv) scaleOfPi(u *dfForm) (*big.Rat, bool) {
	if u.isZero() {
		return new(big.Rat), true
	}
	if len(u.terms) != 1 || len(u.terms[0].f) != 1 {
		return nil, false
	}
	f := u.terms[0].f[0]
	return u.terms[0].c, f.a.key == dfPiAtom.key && f.e.Cmp(dfOneRat) == 0
}

// exactRootValue is a root of a rational number, sqrt(q), cbrt(q) or q^r, with its perfect powers
// taken out and its denominator rational. ok is false when there is nothing to take out: sqrt(2),
// 2^(2/3) and 1/sqrt(2) stay as they are written. For q < 0 only square roots are reduced, by
// sqrt(-q) = i*sqrt(q) for the principal root.
func exactRootValue(e ast.Expr) (ast.Expr, bool) {
	base, exponent, ok := rationalRoot(e)
	if !ok {
		return nil, false
	}
	if base.Sign() == 0 {
		return ast.NewNumberLiteral(new(big.Rat)), exponent.Sign() > 0
	}
	index := exponent.Denom()
	negative := base.Sign() < 0
	if negative && index.Cmp(big.NewInt(2)) != 0 {
		return nil, false
	}
	size := new(big.Rat).Abs(base)
	if !index.IsInt64() || index.Int64() > exactRootMaxIndex ||
		size.Num().BitLen() > exactRootMaxBits || size.Denom().BitLen() > exactRootMaxBits {
		return nil, false
	}
	v := newDfEnv()
	var value *dfForm
	reducible := false
	if _, ok := dfTry(func() {
		value, reducible = v.reducedRoot(size, exponent)
		if negative {
			value = v.mul2(value, v.minusOnePower(exponent))
		}
	}); !ok || !reducible {
		return nil, false
	}
	return v.constantAST(value), true
}

// rationalRoot reads sqrt(q), cbrt(q) with q >= 0, or q^r with a fraction r, for a rational q.
func rationalRoot(e ast.Expr) (base, exponent *big.Rat, ok bool) {
	var radicand ast.Expr
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return nil, nil, false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			exponent = big.NewRat(1, 2)
		case "cbrt":
			exponent = big.NewRat(1, 3)
		default:
			return nil, nil, false
		}
		radicand = n.Args[0]
	case *ast.BinaryExpr:
		if n.Op != ast.BinaryPow {
			return nil, nil, false
		}
		r, _, okR := evalGaussianConstant(n.Right)
		if !okR || r.im.Sign() != 0 || r.re.IsInt() {
			return nil, nil, false
		}
		exponent, radicand = r.re, n.Left
	default:
		return nil, nil, false
	}
	q, _, okQ := evalGaussianConstant(radicand)
	if !okQ || q.im.Sign() != 0 {
		return nil, nil, false
	}
	return q.re, exponent, true
}

// reducedRoot is q^r for q > 0, and whether that form is simpler than the root as written: q is not
// an integer, a perfect power comes out, or the index goes down (4^(1/4) = sqrt(2)).
func (v *dfEnv) reducedRoot(q, r *big.Rat) (*dfForm, bool) {
	size := new(big.Rat).Abs(r)
	out := dfTerm{c: big.NewRat(1, 1)}
	lower := true
	power := func(n *big.Int, r *big.Rat) *dfForm {
		product := dfOneForm
		for _, pf := range v.rootFactors(n) {
			e := new(big.Rat).Mul(big.NewRat(pf.k, 1), r)
			c, rest := v.settleConstantPower(newDfAtom(dfPrime, "", pf.p), e)
			product = v.mul2(product, v.scale(dfAtomForm(newDfAtom(dfPrime, "", pf.p), rest), c))
			if rest.Denom().Cmp(size.Denom()) == 0 {
				lower = false
			}
		}
		return product
	}
	root := power(q.Num(), size)
	if len(root.terms) == 1 {
		out.c.Set(root.terms[0].c)
	}
	reducible := !q.IsInt() || out.c.Cmp(dfOneRat) != 0 || lower
	return v.mul2(power(q.Num(), r), power(q.Denom(), new(big.Rat).Neg(r))), reducible
}

// rootFactors is factorInteger with the cofactor that has no small prime factored as well: in full
// up to exactRootFactorBits, and as a perfect power beyond.
func (v *dfEnv) rootFactors(n *big.Int) []dfPrimePower {
	var out []dfPrimePower
	for _, pf := range v.factorInteger(n) {
		if pf.p.BitLen() <= 32 { // no factor below 2^16: a prime
			out = append(out, pf)
			continue
		}
		if pf.p.BitLen() <= exactRootFactorBits {
			if factors, err := FactorIntMCA(pf.p); err == nil {
				for _, f := range factors {
					out = append(out, dfPrimePower{f.Prime, pf.k * int64(f.Exp)})
				}
				continue
			}
		}
		base, k := largestPerfectPower(pf.p)
		out = append(out, dfPrimePower{base, pf.k * k})
	}
	return out
}

// largestPerfectPower writes n, which has no prime factor below 2^16, as b^k with the largest k.
func largestPerfectPower(n *big.Int) (*big.Int, int64) {
	for k := n.BitLen() / 16; k > 1; k-- {
		b := cvIntRootFloor(n, k)
		if new(big.Int).Exp(b, big.NewInt(int64(k)), nil).Cmp(n) == 0 {
			return b, int64(k)
		}
	}
	return n, 1
}

// exactConstantText prints a constant built from rational numbers, roots of them, i and pi as
// 3*sqrt(2)/2, -pi/6, 81*pi/32. ok is false for any other expression.
func exactConstantText(e ast.Expr) (string, bool) {
	v := newDfEnv()
	var value *dfForm
	if _, ok := dfTry(func() { value = v.fromAST(e) }); !ok {
		return "", false
	}
	for _, t := range value.terms {
		for _, f := range t.f {
			if f.a.kind != dfPrime && f.a.kind != dfMinusOne && f.a.key != dfPiAtom.key {
				return "", false
			}
		}
	}
	return ast.Format(v.constantAST(value)), true
}

// constantAST writes a constant with the sign of each term in front: -pi/6, sqrt(2) - pi/2.
func (v *dfEnv) constantAST(u *dfForm) ast.Expr {
	if u.isZero() {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	var out ast.Expr
	for _, t := range u.terms {
		size := v.termAST(dfTerm{c: new(big.Rat).Abs(t.c), f: t.f})
		switch negative := t.c.Sign() < 0; {
		case out == nil && negative:
			out = negateLeadingFactor(size)
		case out == nil:
			out = size
		case negative:
			out = ast.NewSub(out, size)
		default:
			out = ast.NewAdd(out, size)
		}
	}
	return out
}

// negateLeadingFactor is -e with the sign on the first factor, so that it prints as -2*sqrt(3) and
// -pi/6 and not as -(pi/6).
func negateLeadingFactor(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			return &ast.BinaryExpr{Op: n.Op, Left: negateLeadingFactor(n.Left), Right: n.Right}
		}
	case *ast.NumberLiteral:
		return ast.NewNumberLiteral(new(big.Rat).Neg(n.Value))
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: e}
}

// foldExactConstants writes the exact constants of the value of an integral. A value without any
// is left as it is.
func (r *DefiniteIntegralReport) foldExactConstants() {
	parsed, err := parseStandaloneExpr(r.Value)
	if err != nil {
		return
	}
	folded, changed := foldExactConstants(parsed)
	if without, dropped := dropZeroAmplitudes(folded); dropped {
		folded, changed = without, true
	}
	named := false
	folded = mapExprAST(folded, func(n ast.Expr) ast.Expr { // Ti_2(1) is Catalan's constant (NIST Handbook 25.11.40)
		c, ok := n.(*ast.CallExpr)
		if !ok || c.Callee == nil || c.Callee.Name != dfTi2 || len(c.Args) != 1 || ast.Format(c.Args[0]) != "1" {
			return n
		}
		named = true
		return ast.NewVariable(ast.CatalanName)
	})
	if !changed && !named {
		return
	}
	text := ast.Format(folded)
	v := newDfEnv()
	if u, ok := v.readForm(text); ok && v.sameValues(u, text) {
		// A new name alone does not expand the products of the value.
		if normal := v.format(u); changed || len(normal) <= len(text) {
			text = normal
		}
	}
	r.Value = text
}

// SubsArithmeticString is SubsExprString followed by the arithmetic on numbers: x^2*y at x = 1,
// y = 2 is 2. An operation with a symbol in it is left as it is written, and so is one without a
// value (1/0, 0^0) or with a value too large to print. The functions with a step have their values
// at numbers, and the cases of a function by cases that cannot apply are dropped. The result is
// "undefined" where no case applies.
func SubsArithmeticString(expr string, bindings map[string]string) (string, error) {
	substituted, err := substituteBindings(expr, bindings)
	if err != nil {
		return "", err
	}
	if holdsCases(substituted) {
		return substituteIntoCases(substituted)
	}
	return ast.Format(foldNumbersAndSteps(substituted)), nil
}

// foldNumbers evaluates the operations of e whose operands are all numbers, from the inside out,
// and returns the value when e is a number itself.
func foldNumbers(e ast.Expr) (ast.Expr, *gaussianRat) {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.ComplexLiteral:
		if z, _, ok := evalGaussianConstant(n); ok {
			return e, &z
		}
	case *ast.UnaryExpr:
		inner, z := foldNumbers(n.Expr)
		out := &ast.UnaryExpr{Op: n.Op, Expr: inner}
		if z == nil || (n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus) {
			return out, nil
		}
		if n.Op == ast.UnaryPlus {
			return inner, z
		}
		neg := gaussianRat{new(big.Rat).Neg(z.re), new(big.Rat).Neg(z.im)}
		return numberAST(neg), &neg
	case *ast.BinaryExpr:
		left, l := foldNumbers(n.Left)
		right, r := foldNumbers(n.Right)
		out := &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
		if l == nil || r == nil {
			return out, nil
		}
		if z, ok := numberOperation(n.Op, *l, *r); ok {
			return numberAST(z), &z
		}
		return out, nil
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		var last *gaussianRat
		for i, a := range n.Args {
			args[i], last = foldNumbers(a)
		}
		if len(args) == 1 && last != nil && last.im.Sign() == 0 && n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") {
			if root, ok := ratSqrtIfPerfectSquare(last.re); ok {
				z := gaussianRat{root, new(big.Rat)}
				return numberAST(z), &z
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	return e, nil
}

// numberOperation is l op r when it is a number of printable size: a sum, a product, a quotient, an
// integer power, or a power with a fraction as exponent that is rational.
func numberOperation(op ast.BinaryOp, l, r gaussianRat) (gaussianRat, bool) {
	if op == ast.BinaryPow {
		if r.im.Sign() != 0 || (l.isZero() && r.re.Sign() <= 0) {
			return gaussianRat{}, false
		}
		if !r.re.IsInt() {
			value, ok := rationalPowerOfRational(l, r.re)
			return gaussianRat{value, new(big.Rat)}, ok
		}
		bits := 0
		for _, part := range []*big.Int{l.re.Num(), l.re.Denom(), l.im.Num(), l.im.Denom()} {
			bits = max(bits, part.BitLen())
		}
		if !r.re.Num().IsInt64() || new(big.Int).Mul(new(big.Int).Abs(r.re.Num()), big.NewInt(int64(bits))).Cmp(big.NewInt(tidyMaxNumericBits)) > 0 {
			return gaussianRat{}, false
		}
	}
	return gaussianOperation(op, l, r)
}

// rationalPowerOfRational is l^r for a rational l >= 0 and a fraction r, when it is rational.
func rationalPowerOfRational(l gaussianRat, r *big.Rat) (*big.Rat, bool) {
	if l.im.Sign() != 0 || l.re.Sign() < 0 || !r.Denom().IsInt64() || r.Denom().Int64() > exactRootMaxIndex ||
		!r.Num().IsInt64() || l.re.Num().BitLen() > exactRootMaxBits || l.re.Denom().BitLen() > exactRootMaxBits {
		return nil, false
	}
	index := int(r.Denom().Int64())
	num, den := cvIntRootFloor(l.re.Num(), index), cvIntRootFloor(l.re.Denom(), index)
	root := new(big.Rat).SetFrac(num, den)
	if dfRatPowInt(root, int64(index)).Cmp(l.re) != 0 {
		return nil, false
	}
	z, ok := numberOperation(ast.BinaryPow, gaussianRat{root, new(big.Rat)}, gaussianRat{new(big.Rat).SetInt(r.Num()), new(big.Rat)})
	return z.re, ok
}

// numberAST writes a number as the parser reads it: a negative one with the sign in front, and the
// imaginary unit as i.
func numberAST(z gaussianRat) ast.Expr {
	if z.im.Sign() == 0 && z.re.Sign() < 0 {
		// The sign goes on the numerator: a/(-2/3) printed from -(2/3) would lose its parentheses and
		// read back as (a/(-2))/3.
		num := &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewInteger(new(big.Int).Neg(z.re.Num()))}
		if z.re.IsInt() {
			return num
		}
		return ast.NewDiv(num, ast.NewInteger(new(big.Int).Set(z.re.Denom())))
	}
	return mapExprAST(gaussianAST(z), func(e ast.Expr) ast.Expr {
		if _, isUnit := e.(*ast.ComplexLiteral); isUnit {
			return ast.NewVariable("i")
		}
		return e
	})
}
