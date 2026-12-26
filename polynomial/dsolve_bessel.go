package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Homogeneous linear equations of the second order that Bessel functions solve,
//
//	x^2*y'' + (1 - 2*a)*x*y' + (s*l^2*q^2*x^(2*q) + a^2 - nu^2*q^2)*y = 0,     s = 1 or -1,
//
// and their multiples by a function of x: y = x^a*F(l*x^q), where F solves Bessel's equation (10.2.1 of the NIST Handbook of
// Mathematical Functions) for s = 1 and the modified one (10.25.1) for s = -1. This is (10.13.5) there, and sec. 10.36 for s = -1. With a = 0, q = 1 it is
// Bessel's equation in l*x.
//
// {J, Y} and {I, K} of every order are independent (10.5.2, 10.28.2), so that for l != 0 the two functions are a basis for
// x > 0. For nu^2 < 0, where the order is imaginary, the equation is not solved here. The caller checks every printed
// solution against the equation as it was entered.
func dsolveSolveBessel(ctx dsolveContext, part dsolveLinearComponent, classifyOnly bool) (out string, ok bool) {
	defer func() {
		if p := recover(); p != nil {
			if p != errBesselShape {
				panic(p)
			}
			out, ok = "", false
		}
	}()
	x := ctx.Variable
	lead := part.coeffs[2]
	if lead == nil || part.coeffs[0] == nil || part.free != nil && !symbolicIsZero(dsolveFreeText(part, x)) {
		return "", false
	}
	r := &besselReader{g: newSpGens(), variable: x, factors: map[string]*besselFactor{}}
	// The terms of a_k*x^(2-k)/a_2 as powers of x.
	terms := func(k int) []besselTerm {
		if part.coeffs[k] == nil {
			return nil
		}
		quotient := ast.NewDiv(ast.NewMul(cloneExprAST(part.coeffs[k]), &ast.BinaryExpr{Op: ast.BinaryPow, Left: &ast.Symbol{Name: x}, Right: integerAST(int64(2 - k))}), cloneExprAST(lead))
		parsed, err := parseStandaloneExpr(simplifyStandaloneFormattedExpr(quotient, x))
		if err != nil {
			panic(errBesselShape)
		}
		return r.read(parsed)
	}
	one := besselInteger(1)
	first := spZero()
	for _, t := range terms(1) {
		if power, numeric := spRationalConstant(t.power); !numeric || power.Sign() != 0 || len(t.factors) > 0 {
			return "", false
		}
		first = t.coef
	}
	a := spScaled(one.add(first, -1), halfRat)
	constant, square := spZero(), spZero()
	var q *big.Rat
	for _, t := range terms(0) {
		power, numeric := spRationalConstant(t.power)
		switch {
		case !numeric || len(t.factors) > 0:
			return "", false
		case power.Sign() == 0:
			constant = t.coef
		case q != nil:
			return "", false
		default:
			q, square = new(big.Rat).Mul(power, halfRat), t.coef
		}
	}
	if q == nil {
		return "", false
	}
	overQ := new(big.Rat).Inv(new(big.Rat).Abs(q))
	names := [2]string{"besselj", "bessely"}
	if besselMinus(square) {
		names, square = [2]string{"besseli", "besselk"}, square.neg()
	}
	order := r.mul(a, a).add(constant, -1)
	if besselMinus(order) {
		return "", false
	}
	scale, order := spScaled(r.root(square), overQ), spScaled(r.root(order), overQ)
	fields := []string{"type = bessel_linear", "order = 2", "linear = true", "bessel_order = " + r.text(order)}
	if classifyOnly {
		return formatBlumFields(append(fields, "solution = not_requested")...), true
	}
	basis := make([]string, 2)
	for i, name := range names {
		basis[i] = name + "(" + r.text(order) + ", " + r.monomial(scale, spConst(q)) + ")"
		if !a.isZero() {
			basis[i] = r.quotient(one, a, basis[i])
		}
	}
	hom := dsolveCCLinearCombination(basis)
	where := x + " > 0"
	if _, numeric := spRationalConstant(scale); !numeric {
		nonzero := r.text(r.root(square))
		if strings.Contains(nonzero, "sqrt") {
			nonzero = r.text(square)
		}
		where += " and " + nonzero + " != 0"
	}
	// f1*f2' - f1'*f2 for the basis: x^(2*a) times (10.5.2) or (10.28.2) at z = l*x^q, times dz/dx.
	wronskian := r.quotient(spConst(new(big.Rat).Add(q, q)), a.add(a, 1).add(one, -1), "1") + "/pi"
	if names[0] == "besseli" {
		wronskian = r.quotient(spConst(new(big.Rat).Neg(q)), a.add(a, 1).add(one, -1), "1")
	}
	return formatBlumFields(append(fields,
		"wronskian = "+wronskian,
		"homogeneous_basis = "+formatStringList(basis),
		"homogeneous_solution = "+hom,
		"valid_where = "+where,
		"general_solution = "+ctx.DepName+" = "+hom,
	)...), true
}

// besselMinus reports a coefficient whose terms all have a negative number in front: -4, -k^2, -a-b.
func besselMinus(p *spPoly) bool {
	for _, c := range p.terms {
		if c.Sign() > 0 {
			return false
		}
	}
	return !p.isZero()
}

// root is a square root of p, whichever: J_nu(-z) and J_(-nu)(z) solve the same equations as J_nu(z). It is written without a
// radical where p is the square of a product.
func (r *besselReader) root(p *spPoly) *spPoly {
	if p.isZero() {
		return p
	}
	if len(p.terms) == 1 {
		for key, c := range p.terms {
			number, exact := ratSqrtIfPerfectSquare(new(big.Rat).SetFrac(c, p.den))
			if !exact {
				break
			}
			out := spConst(number)
			idx, exp := spKeyPairs(key)
			for j, gi := range idx {
				if exact = exact && exp[j]%2 == 0; !exact {
					break
				}
				for n := exp[j] / 2; n > 0; n-- {
					out = r.mul(out, spGen(gi))
				}
			}
			if exact {
				return out
			}
		}
	}
	parsed, err := parseStandaloneExpr("sqrt(" + r.text(p) + ")")
	if err != nil {
		panic(errBesselShape)
	}
	return r.constant(parsed)
}

// dsolveBesselInitialValues applies y(p) = y0 and y'(p) = y1 to C1*f1 + C2*f2 by Cramer's rule with the Wronskian W in closed
// form: C1 = (y0*f2'(p) - y1*f2(p))/W(p) and C2 = (y1*f1(p) - y0*f1'(p))/W(p). ok is false for other conditions.
func dsolveBesselInitialValues(general, wronskian, variable string, conditions []ODECondition) (solution string, ok bool) {
	if len(conditions) != 2 || wronskian == "" || conditions[0].Order+conditions[1].Order != 1 || !symbolicIsZero("("+conditions[0].Point+")-("+conditions[1].Point+")") {
		return "", false
	}
	value, slope := conditions[0], conditions[1]
	if value.Order == 1 {
		value, slope = slope, value
	}
	parsed, err := parseStandaloneExpr(general)
	if err != nil {
		return "", false
	}
	point, err := parseStandaloneExpr(value.Point)
	if err != nil {
		return "", false
	}
	member := func(c1, c2 int64) ast.Expr {
		e := substituteSymbolAST(substituteSymbolAST(parsed, "C1", integerAST(c1)), "C2", integerAST(c2))
		return dsolveFoldConstants(e)
	}
	f := [2]ast.Expr{member(1, 0), member(0, 1)}
	divisor, overPi := strings.CutSuffix(wronskian, "/pi")
	factor := "1"
	if overPi {
		factor = "pi"
	}
	var constants [2]string
	for i, g := range []ast.Expr{f[1], f[0]} {
		derivative, err := DiffExprString(ast.Format(g), variable)
		if err != nil {
			return "", false
		}
		text := fmt.Sprintf("((%s)*(%s)-(%s)*(%s))*%s/(%s)", value.Value, besselLowerCase(derivative), slope.Value, ast.Format(g), factor, divisor)
		if i == 1 {
			text = "-" + text
		}
		e, err := parseStandaloneExpr(text)
		if err != nil {
			return "", false
		}
		e, _ = besselFoldAll(dsolveFoldConstants(mapExprAST(substituteSymbolAST(e, variable, point), foldHalfPower)))
		constants[i] = besselLowerCase(ast.Format(e))
		gens := newSpGens()
		if p, err := spFromAST(e, gens, true); err == nil { // as a sum of products
			constants[i], _ = cancelInverses(p, gens).format(gens)
			constants[i] = besselLowerCase(constants[i])
		}
	}
	return dsolveCCLinearCombinationWith(constants[:], []string{dsolveWrapSumOnly(ast.Format(f[0])), dsolveWrapSumOnly(ast.Format(f[1]))}), true
}

// besselLowerCase spells the functions as the solver does.
func besselLowerCase(text string) string {
	return strings.NewReplacer("BesselJ(", "besselj(", "BesselY(", "bessely(", "BesselI(", "besseli(", "BesselK(", "besselk(").Replace(text)
}

// dsolveCCLinearCombinationWith is the sum of the products of constants and functions.
func dsolveCCLinearCombinationWith(constants, functions []string) string {
	var b strings.Builder
	for i, c := range constants {
		c = strings.TrimSpace(c)
		if c == "0" {
			continue
		}
		sum := false // a sum needs parentheses
		if e, err := parseStandaloneExpr(c); err == nil {
			if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryAdd || n.Op == ast.BinarySub) {
				sum = true
			}
		}
		sign := " + "
		if sum {
			c = "(" + c + ")"
		} else if strings.HasPrefix(c, "-") {
			sign, c = " - ", c[1:]
		}
		if c = c + "*" + functions[i]; strings.HasPrefix(c, "1*") {
			c = functions[i]
		}
		switch {
		case b.Len() > 0:
			b.WriteString(sign)
		case sign == " - ":
			b.WriteString("-")
		}
		b.WriteString(c)
	}
	if b.Len() == 0 {
		return "0"
	}
	return b.String()
}

// foldHalfPower is the value of a half-integer power of the square of a rational number, as 1^(3/2) and sqrt(4).
func foldHalfPower(e ast.Expr) ast.Expr {
	var base, exponent ast.Expr
	switch n := e.(type) {
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			base, exponent = n.Left, n.Right
		}
	case *ast.CallExpr:
		if n.Callee != nil && n.Callee.Name == "sqrt" && len(n.Args) == 1 {
			base, exponent = n.Args[0], ratLiteralAST(halfRat)
		}
	}
	if base == nil {
		return e
	}
	b, ok := evalNumericRat(base)
	p, ok2 := evalNumericRat(exponent)
	if !ok || !ok2 || b.Sign() <= 0 || p.Denom().Cmp(big.NewInt(2)) != 0 || p.Num().CmpAbs(big.NewInt(64)) > 0 {
		return e
	}
	root, exact := ratSqrtIfPerfectSquare(b)
	if !exact {
		return e
	}
	n := int(p.Num().Int64())
	if n < 0 {
		root, n = new(big.Rat).Inv(root), -n
	}
	out := big.NewRat(1, 1)
	for ; n > 0; n-- {
		out.Mul(out, root)
	}
	return ratLiteralAST(out)
}
