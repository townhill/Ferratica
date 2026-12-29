package polynomial

import (
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// The Sturm-Liouville problem with constant coefficients, -k*y'' + q*y = lambda*w*y on [a, b], k > 0 and w > 0, with y = 0 (dirichlet) or
// y' = 0 (neumann) at each end. With mu^2 = (lambda*w - q)/k it is y'' = -mu^2*y. A solution with y(a) = 0 is a multiple of
// sin(mu*(x - a)), and one with y'(a) = 0 of cos(mu*(x - a)); a negative mu^2 gives sinh and cosh, which do not meet the condition
// at b. That condition gives mu for L = b - a:
//
//	dirichlet, dirichlet   sin(mu*L) = 0   mu = n*pi/L, n = 1, 2, ...
//	neumann, neumann       sin(mu*L) = 0   mu = n*pi/L, n = 0, 1, ...
//	dirichlet, neumann     cos(mu*L) = 0   mu = (2*n-1)*pi/(2*L), n = 1, 2, ...
//	neumann, dirichlet     cos(mu*L) = 0   the same
//
// The integral of the square over the interval is L/2, and L for the constant function, times w.

// constantSturmLiouville is the data of the problem as text; the coefficients do not hold the variable.
type constantSturmLiouville struct {
	k, q, weight, variable string
	lower, upper           ast.Expr
	left, right            string // the conditions
}

// lines are those of the reply that follow the description of the problem.
func (p constantSturmLiouville) lines() ([]string, error) {
	for _, end := range []string{p.left, p.right} {
		if !isDirichletBoundaryCondition(end) && end != "neumann" {
			return nil, declineCommand("-k*y'' = lambda*w*y is solved with the conditions dirichlet (y = 0) and neumann (y' = 0), not with %q", end)
		}
	}
	for _, end := range []ast.Expr{p.lower, p.upper} {
		if symbols := freeSymbols(end); slices.ContainsFunc(symbols, isInfiniteBound) || isInfiniteBound(ast.Format(end)) {
			return nil, declineCommand("the interval must be finite: -k*y'' = lambda*w*y has no eigenfunctions with a finite integral of the square on an infinite one")
		}
	}
	length := p.text(ast.NewSub(p.upper, p.lower))
	lengthPositive := length + " > 0"
	if !isZeroStandaloneExpr(p.lower) {
		lengthPositive = ast.Format(p.upper) + " > " + ast.Format(p.lower)
	}
	var conditions []string
	for _, c := range []struct{ value, condition, reason string }{
		{p.k, p.k + " > 0", "the operator must be -k*y'' + q*y with k > 0"},
		{p.weight, p.weight + " > 0", "the weight must be positive"},
		{length, lengthPositive, "the left endpoint must be less than the right one"},
	} {
		value, err := parseStandaloneExpr(c.value)
		if err != nil {
			return nil, declineCommand("%s, and the sign of %s is not known", c.reason, c.value)
		}
		switch signs := assumptionDifferenceSigns(value, zeroExprAST()); {
		case signs == dfPos:
		case signs != 0 && signs&dfPos == 0, len(freeSymbols(value)) == 0:
			return nil, declineCommand("%s, and %s is not positive", c.reason, c.value)
		default:
			if !containsString(conditions, c.condition) {
				conditions = append(conditions, c.condition)
			}
		}
	}

	fromSine, sameEnds := isDirichletBoundaryCondition(p.left), isDirichletBoundaryCondition(p.left) == isDirichletBoundaryCondition(p.right)
	name, family, start, indices := "cos", "Fourier cosine", "0", "0, 1, 2, ..."
	if fromSine {
		name, family = "sin", "Fourier sine"
	}
	if fromSine || !sameEnds {
		start, indices = "1", "1, 2, 3, ..."
	}
	if !sameEnds {
		family = "quarter-wave " + family
	}
	shifted := p.variable
	if !isZeroStandaloneExpr(p.lower) {
		if text := p.text(ast.NewSub(ast.NewVariable(p.variable), p.lower)); text != p.variable {
			shifted = "(" + text + ")"
		}
	}
	function := func(index string) string { return name + "(" + p.frequency(length, index, shifted, !sameEnds) + ")" }
	integral := func(integrand string) string {
		if p.weight != "1" {
			integrand = standaloneFactorText(p.weight) + "*" + integrand
		}
		return "int(" + integrand + ", " + p.variable + ", " + ast.Format(p.lower) + ", " + ast.Format(p.upper) + ")"
	}

	mu := p.frequency(length, "n", "", !sameEnds)
	eigenvalues := mu + "^2"
	if mu != "n" && !(strings.HasPrefix(mu, "(") && strings.HasSuffix(mu, ")") && strings.Count(mu, "(") == 1) {
		eigenvalues = "(" + mu + ")^2"
	}
	scale := p.quotient(p.k, p.weight)
	if scale != "1" {
		eigenvalues = productText(scale) + "*" + eigenvalues
	}
	if p.q != "0" {
		if q, negative := strings.CutPrefix(p.quotient(p.q, p.weight), "-"); negative && standaloneTermText(q) == q {
			eigenvalues += " - " + q
		} else {
			eigenvalues += " + " + standaloneTermText(p.quotient(p.q, p.weight))
		}
	}

	whole := p.text(ast.NewMul(p.parse(p.weight), p.parse(length)))
	norm := p.half(whole)
	// c_n is the integral of f times the eigenfunction over that of its square, in both of which the weight cancels.
	coefficient := productText(p.quotient("2", length)) + "*"
	if square := p.half(length); square == "1" {
		coefficient = ""
	} else if !strings.HasSuffix(square, "/2") {
		coefficient = productText(p.quotient("1", square)) + "*"
	}
	expansion := "sum(c_n*" + function("n") + ", n, " + start + ", oo), c_n = " + coefficient + "int(f*" + function("n") + ", " + p.variable + ", " +
		ast.Format(p.lower) + ", " + ast.Format(p.upper) + ")"
	if start == "0" {
		norm += " for n >= 1, and " + whole + " for n = 0"
		expansion += " for n >= 1, and half of that for n = 0"
	}
	out := []string{
		"family = " + family,
		"eigenvalue_parameter = lambda",
		"eigenvalues = " + eigenvalues + ", n = " + indices,
		"eigenfunctions = " + function("n"),
		"orthogonality = " + integral(function("m")+"*"+function("n")) + " = 0 for m != n",
		"normalization = " + integral(function("n")+"^2") + " = " + norm,
		"suggested_expansion = " + expansion,
	}
	if len(conditions) > 0 {
		out = append(out, "conditions = "+strings.Join(conditions, ", "))
	}
	return out, nil
}

// frequency is n*pi*x/L, or (2*n-1)*pi*x/(2*L) for a quarter wave, with the given names for n and x; x is "" for the factor alone.
func (p constantSturmLiouville) frequency(length, index, x string, quarter bool) string {
	divisor := p.parse(length)
	if quarter {
		index = "(2*" + index + "-1)"
		divisor = ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), divisor)
	}
	factors := []string{index}
	number, isNumber := (*big.Rat)(nil), false
	if number, isNumber = evalNumericRationalConstant(p.parse(p.text(divisor))); isNumber {
		factors = append(factors, "pi")
	} else if number, isNumber = evalNumericRationalConstant(p.parse(p.text(ast.NewDiv(divisor, &ast.Symbol{Name: "pi"})))); !isNumber {
		factors = append(factors, "pi")
	}
	below := ""
	switch {
	case !isNumber:
		below = "/" + standaloneFactorText(p.text(divisor))
	default:
		if n := number.Denom(); n.Cmp(big.NewInt(1)) != 0 {
			factors = append([]string{n.String()}, factors...)
		}
		if n := number.Num(); n.Cmp(big.NewInt(1)) != 0 {
			below = "/" + n.String()
		}
	}
	if x != "" {
		factors = append(factors, x)
	}
	return strings.Join(factors, "*") + below
}

func (p constantSturmLiouville) parse(text string) ast.Expr {
	e, err := parseStandaloneExpr(text)
	if err != nil {
		return &ast.Symbol{Name: text}
	}
	return e
}

func (p constantSturmLiouville) text(e ast.Expr) string {
	return simplifyStandaloneFormattedExpr(e, p.variable)
}

// quotient is a/b in lowest terms.
func (p constantSturmLiouville) quotient(a, b string) string {
	if b == "1" {
		return a
	}
	x, okX := evalNumericRationalConstant(p.parse(a))
	y, okY := evalNumericRationalConstant(p.parse(b))
	if okX && okY && y.Sign() != 0 {
		return new(big.Rat).Quo(x, y).RatString()
	}
	if a == b {
		return "1"
	}
	return standaloneTermText(a) + "/" + standaloneFactorText(b)
}

// half is u/2.
func (p constantSturmLiouville) half(u string) string {
	if q, ok := evalNumericRationalConstant(p.parse(u)); ok {
		return new(big.Rat).Quo(q, big.NewRat(2, 1)).RatString()
	}
	if text := p.text(ast.NewDiv(p.parse(u), ast.NewNumberLiteral(big.NewRat(2, 1)))); !strings.Contains(text, "/") {
		return text
	}
	return standaloneTermText(u) + "/2"
}

// standaloneTermText puts a sum and a negative number in parentheses, and leaves a product as it is.
func standaloneTermText(text string) string {
	if e, err := parseStandaloneExpr(text); err == nil {
		if n, ok := e.(*ast.BinaryExpr); ok && (n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv || n.Op == ast.BinaryPow) {
			return text
		}
	}
	return standaloneFactorText(text)
}

// productText is a factor in front of others: 3/2, or (2/p) for a quotient that is not a number.
func productText(text string) string {
	if _, ok := new(big.Rat).SetString(text); ok {
		return text
	}
	return standaloneFactorText(text)
}
