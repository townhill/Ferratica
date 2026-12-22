package polynomial

// conservative_field (Ferratica-1wfuy).
//
// A C^1 field with zero curl is a gradient on a SIMPLY CONNECTED domain. On the punctured plane it
// need not be: [-y/(x^2+y^2), x/(x^2+y^2)] has curl 0 and circulation 2*pi round the origin. So the
// zero curl certifies the field only when the domain, read off the expressions, is all of R^n, or R^3
// without the origin, which is simply connected too. Any other domain is reported as undecided.

import (
	"fmt"
	"math"
	"math/big"
	"slices"
	"strings"

	"ferratica/ast"
)

// fieldDomain is where an expression is certified smooth, from best to worst.
type fieldDomain int

const (
	domainWholeSpace fieldDomain = iota
	domainWithoutOrigin
	domainUnknown
)

func worseDomain(a, b fieldDomain) fieldDomain {
	if a > b {
		return a
	}
	return b
}

// ConservativeFieldString decides whether a vector field in two or three variables is conservative
// on its natural domain: true, false or undecided.
func ConservativeFieldString(vectorRaw, varsRaw string) (string, error) {
	curl, err := CurlString(vectorRaw, varsRaw)
	if err != nil {
		return "", err
	}
	field, vars, err := parseVectorFieldAndVars(vectorRaw, varsRaw, "conservative-field")
	if err != nil {
		return "", err
	}
	parts := []string{curl}
	if len(vars) == 3 {
		if parts, err = parseMultivariateExprList(curl, "curl vector"); err != nil {
			return "", err
		}
	}
	report := func(verdict, why string) string {
		return fmt.Sprintf("conservative = %s; curl = %s; %s", verdict, curl, why)
	}
	for _, part := range parts {
		if multivariateExprIsZero(part, vars[0]) {
			continue
		}
		if nonzeroAtSomeSample(part) {
			return report("false", "certificate = the curl of a gradient is zero"), nil
		}
		return report("undecided", "reason = the curl was not decided to be zero or nonzero"), nil
	}
	domain := domainWholeSpace
	for _, component := range field {
		parsed, err := parseStandaloneExpr(component)
		if err != nil {
			return "", err
		}
		domain = worseDomain(domain, smoothDomain(parsed, vars))
	}
	switch {
	case domain == domainWholeSpace:
		return report("true", fmt.Sprintf("certificate = curl vanishes and the field is smooth on all of R^%d, a simply connected domain", len(vars))), nil
	case domain == domainWithoutOrigin && len(vars) == 3:
		return report("true", "certificate = curl vanishes and the field is smooth on R^3 without the origin, a simply connected domain"), nil
	}
	return report("undecided", "reason = the curl vanishes, but the domain of the field was not certified simply connected, and round a hole of the domain the circulation can be nonzero"), nil
}

// nonzeroAtSomeSample evaluates expr at a few points. It proves nothing about zero.
func nonzeroAtSomeSample(expr string) bool {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return false
	}
	ev, err := NewAnswerEvaluator(expr, "")
	if err != nil {
		return false
	}
	names := map[string]bool{}
	collectSymbolNames(parsed, names)
	for sample := 0; sample < 4; sample++ {
		point, k := map[string]complex128{}, 0
		for _, name := range sortedKeys(names) {
			if name != "e" && name != "pi" && name != "i" {
				k++
				point[name] = complex(math.Mod(0.7381*float64(k)+0.4127*float64(sample), 1.9)+0.21, 0)
			}
		}
		if v := ev.Eval(point); v.Err == "" {
			re, _ := v.Re.Float64()
			im, _ := v.Im.Float64()
			if size := math.Hypot(re, im); size > 1e-9 && !math.IsNaN(size) {
				return true
			}
		}
	}
	return false
}

// smoothDomain is the domain on which expr is certified C^1 in vars.
func smoothDomain(expr ast.Expr, vars []string) fieldDomain {
	if !containsAnyVariable(expr, vars...) {
		return domainWholeSpace
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		return domainWholeSpace
	case *ast.UnaryExpr:
		return smoothDomain(n.Expr, vars)
	case *ast.BinaryExpr:
		left, right := smoothDomain(n.Left, vars), smoothDomain(n.Right, vars)
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return worseDomain(left, right)
		case ast.BinaryDiv:
			return worseDomain(worseDomain(left, right), nonzeroDomain(n.Right, vars))
		case ast.BinaryPow:
			exponent, ok := evalNumericRat(n.Right)
			switch {
			case !ok || exponent == nil:
				if isEulerSymbolExpr(n.Left) {
					return right
				}
				return domainUnknown
			case exponent.IsInt() && exponent.Sign() >= 0:
				return left
			case exponent.IsInt():
				return worseDomain(left, nonzeroDomain(n.Left, vars))
			}
			return worseDomain(left, positiveDomain(n.Left, vars))
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return domainUnknown
		}
		arg := smoothDomain(n.Args[0], vars)
		switch strings.ToLower(n.Callee.Name) {
		case "exp", "sin", "cos", "sinh", "cosh", "erf", "erfc":
			return arg // entire
		case "tanh", "sech", "atan", "arctan", "asinh", "arcsinh":
			if !certifiedRealValued(n.Args[0], vars) {
				return domainUnknown // atan(i*x) has poles at x = 1, -1
			}
			return arg
		case "sqrt", "log", "ln":
			return worseDomain(arg, positiveDomain(n.Args[0], vars))
		}
	}
	return domainUnknown
}

// nonzeroDomain is the domain on which expr is certified nonzero.
func nonzeroDomain(expr ast.Expr, vars []string) fieldDomain {
	if !containsAnyVariable(expr, vars...) {
		if constantCertifiedNonzero(expr) {
			return domainWholeSpace
		}
		return domainUnknown
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return nonzeroDomain(n.Expr, vars)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			return worseDomain(nonzeroDomain(n.Left, vars), nonzeroDomain(n.Right, vars))
		}
		if exponent, ok := evalNumericRat(n.Right); n.Op == ast.BinaryPow && ok && exponent != nil && exponent.IsInt() {
			return nonzeroDomain(n.Left, vars)
		}
	}
	return positiveDomain(expr, vars)
}

// positiveDomain is the domain on which expr is certified positive, for real values of its symbols.
func positiveDomain(expr ast.Expr, vars []string) fieldDomain {
	switch n := expr.(type) {
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "exp", "cosh":
				if !certifiedRealValued(n.Args[0], vars) {
					return domainUnknown // cosh(x+i*pi) = -cosh(x)
				}
				return smoothDomain(n.Args[0], vars)
			case "sqrt":
				return positiveDomain(n.Args[0], vars)
			}
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryMul || n.Op == ast.BinaryDiv {
			if d := worseDomain(positiveDomain(n.Left, vars), positiveDomain(n.Right, vars)); d != domainUnknown {
				return d
			}
		}
		if _, ok := evalNumericRat(n.Right); n.Op == ast.BinaryPow && ok {
			if d := positiveDomain(n.Left, vars); d != domainUnknown {
				return d
			}
		}
	}
	return positiveEvenPolynomialDomain(expr, vars)
}

// positiveEvenPolynomialDomain recognises a polynomial over Q in vars whose monomials all have
// positive coefficients and even exponents. It vanishes nowhere when it has a constant term, and only
// at the origin when it has a pure power of every variable.
func positiveEvenPolynomialDomain(expr ast.Expr, vars []string) fieldDomain {
	g := newSpGens()
	p, err := spFromAST(expr, g, false)
	if err != nil || p.isZero() {
		return domainUnknown
	}
	pure, constant := map[string]bool{}, false
	for key, c := range p.terms {
		if c.Cmp(new(big.Int)) <= 0 {
			return domainUnknown
		}
		idx, exp := spKeyPairs(key)
		for i, gi := range idx {
			if exp[i]%2 != 0 || g.inverse[gi] || !slices.Contains(vars, g.names[gi]) {
				return domainUnknown
			}
		}
		switch len(idx) {
		case 0:
			constant = true
		case 1:
			pure[g.names[idx[0]]] = true
		}
	}
	switch {
	case constant:
		return domainWholeSpace
	case len(pure) == len(vars):
		return domainWithoutOrigin
	}
	return domainUnknown
}
