package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// The half-angle form in results.
//
// SimplifyString works in a differential field whose generator for the circular functions of u is
// tan(u/2), or sin(u)/(1 + cos(u)) when u is constant there. In that form an expression is zero
// exactly when its numerator is, which is why the zero tests use it. As an answer it is usually
// longer than the input, and it has no value at u = pi, where sin(u) and cos(u) do. So a result is
// given back in half angles only when it is the shortest form: preferPlainAngles compares it with the
// input and with forms that keep the circular functions as they were written.

const (
	// halfAngleRingMultiple is the multiple from which sines and cosines of multiples of one angle are
	// combined in the ring of exponential polynomials instead of the field: the field expands
	// sin(20*t) in tan(t/2), a quotient of degree 40.
	halfAngleRingMultiple = 10
	// halfAngleFieldMultiple is the multiple from which the field is not tried at all.
	halfAngleFieldMultiple = 24
)

// circularNames are the circular functions.
var circularNames = map[string]bool{"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true}

// circularCall is the name and the argument of a circular function call.
func circularCall(e ast.Expr) (string, ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	return name, call.Args[0], circularNames[name]
}

// introducesHalfAngles reports whether result has a circular function of half an angle of input,
// tan(u/2) or sin(u)/(1 + cos(u)), that input does not have.
func introducesHalfAngles(input, result ast.Expr) bool {
	half, quotients := halfAnglesBroughtIn(input, result)
	return quotients || len(half) > 0
}

// halfAnglesBroughtIn returns the arguments of tan and cot in result that are half an angle of input,
// and whether result has a quotient sin(u)/(1 + cos(u)) that input does not have.
func halfAnglesBroughtIn(input, result ast.Expr) (map[string]bool, bool) {
	half := map[string]bool{}
	var angles []ast.Expr         // the arguments in input
	tangents := map[string]bool{} // the arguments of tan and cot in input
	mapExprAST(input, func(n ast.Expr) ast.Expr {
		if name, u, ok := circularCall(n); ok {
			angles = append(angles, u)
			if name == "tan" || name == "cot" {
				tangents[ast.Format(dsolveCollectTerms(u, ""))] = true
			}
		}
		return n
	})
	if len(angles) == 0 {
		return half, false
	}
	quotients := map[string]bool{}
	halfAngleQuotients(input, quotients)
	inResult := map[string]bool{}
	halfAngleQuotients(result, inResult)
	foundQuotient := false
	for u := range inResult {
		foundQuotient = foundQuotient || !quotients[u]
	}
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	mapExprAST(result, func(n ast.Expr) ast.Expr {
		name, u, ok := circularCall(n)
		if !ok || half[ast.Format(u)] || name != "tan" && name != "cot" || tangents[ast.Format(dsolveCollectTerms(u, ""))] {
			return n
		}
		for _, angle := range angles {
			for _, difference := range []ast.Expr{ast.NewSub(ast.NewMul(two, u), angle), ast.NewAdd(ast.NewMul(two, u), angle)} {
				if zero, isNumber := dsolveCollectTerms(difference, "").(*ast.NumberLiteral); isNumber && zero.Value.Sign() == 0 {
					half[ast.Format(u)] = true
				}
			}
		}
		return n
	})
	return half, foundQuotient
}

// fullAngleForm writes the tangents and cotangents of the half angles in e by the sine and cosine of
// the whole angle, tan(u/2) = sin(u)/(1 + cos(u)), and reduces with sin(u)^2 = 1 - cos(u)^2:
// 2*tan(u/2)/(tan(u/2)^2 + 1) is sin(u). The tangent has no value where the quotient has none.
func fullAngleForm(e ast.Expr, half map[string]bool) (string, error) {
	one, two := ast.NewNumberLiteral(big.NewRat(1, 1)), ast.NewNumberLiteral(big.NewRat(2, 1))
	whole := mapExprAST(e, func(n ast.Expr) ast.Expr {
		name, w, ok := circularCall(n)
		if !ok || !half[ast.Format(w)] {
			return n
		}
		u := dsolveCollectTerms(ast.NewMul(two, w), "")
		sine, cosine := ast.NewCall("sin", u), ast.NewAdd(one, ast.NewCall("cos", u))
		if name == "cot" {
			return ast.NewDiv(cosine, sine)
		}
		return ast.NewDiv(sine, cosine)
	})
	text, err := simplifyCircularAsUnknowns(whole)
	if err != nil {
		return "", err
	}
	plain, err := parseStandaloneExpr(text)
	if err != nil {
		return "", err
	}
	if replaced, changed := replaceCircularSquares(plain, "sin"); changed {
		return simplifyCircularAsUnknowns(replaced)
	}
	return text, nil
}

// halfAngleQuotients collects the angles u of the quotients sin(u)/(1 + cos(u)) in e, with other
// factors beside them or not.
func halfAngleQuotients(e ast.Expr, into map[string]bool) {
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		quotient, ok := n.(*ast.BinaryExpr)
		if !ok || quotient.Op != ast.BinaryDiv {
			return n
		}
		sines := map[string]bool{}
		for _, f := range dsolveMulFactors(quotient.Left) {
			if name, u, ok := circularCall(f); ok && name == "sin" {
				sines[ast.Format(u)] = true
			}
		}
		for _, f := range dsolveMulFactors(quotient.Right) {
			sum, ok := f.(*ast.BinaryExpr)
			if !ok || sum.Op != ast.BinaryAdd {
				continue
			}
			for _, side := range [][2]ast.Expr{{sum.Left, sum.Right}, {sum.Right, sum.Left}} {
				one, isNumber := side[0].(*ast.NumberLiteral)
				name, u, isCall := circularCall(side[1])
				if isNumber && one.Value.Cmp(big.NewRat(1, 1)) == 0 && isCall && name == "cos" && sines[ast.Format(u)] {
					into[ast.Format(u)] = true
				}
			}
		}
		return n
	})
}

// preferPlainAngles returns result unless it brought in half angles; then it returns the shortest of
// result, the input, and the forms of plainAngleForms that accept admits. Between equally short ones
// a form without half angles wins.
func preferPlainAngles(input ast.Expr, result string, accept func(ast.Expr) bool) string {
	if !strings.Contains(result, "tan(") && !strings.Contains(result, "cot(") && !strings.Contains(result, "cos(") {
		return result
	}
	parsed, err := parseStandaloneExpr(result)
	if err != nil {
		return result
	}
	half, quotients := halfAnglesBroughtIn(input, parsed)
	if len(half) == 0 && !quotients {
		return result
	}
	best := ast.Format(rewriteNeutralElements(input))
	if strings.Contains(best, "*-") || strings.Contains(best, "+-") || strings.Contains(best, "--") {
		best = TidyDisplayString(best) // sin(x)*-sin(y) is -sin(x)*sin(y)
	}
	forms := plainAngleForms(input)
	if whole, err := fullAngleForm(parsed, half); err == nil {
		forms = append(forms, whole)
	}
	for _, form := range forms {
		if len(form) >= len(best) {
			continue
		}
		if candidate, err := parseStandaloneExpr(form); err == nil && !introducesHalfAngles(input, candidate) && accept(candidate) {
			best = form
		}
	}
	if len(result) < len(best) {
		return result
	}
	return best
}

// plainAngleForms simplifies e without half angles: with every circular function call as an
// unknown of its own, by the identities of trigsimp, and by both in turn. Each step is an identity
// of functions, so the forms equal e wherever e is defined.
func plainAngleForms(e ast.Expr) []string {
	var forms []string
	add := func(text string, err error) {
		if err == nil && strings.TrimSpace(text) != "" && !containsString(forms, text) {
			forms = append(forms, text)
		}
	}
	opaque, err := simplifyCircularAsUnknowns(e)
	add(opaque, err)
	add(TrigSimplifyString(ast.Format(e), simplifyVariable(e)))
	if err != nil {
		return forms
	}
	add(TrigSimplifyString(opaque, simplifyVariable(e)))
	// x*sin(u)^2 + x*cos(u)^2 + y*sin(u) is x + y*sin(u) once cos(u)^2 is 1 - sin(u)^2.
	if plain, err := parseStandaloneExpr(opaque); err == nil {
		for _, square := range []string{"cos", "sin"} {
			if replaced, changed := replaceCircularSquares(plain, square); changed {
				text, err := simplifyCircularAsUnknowns(replaced)
				add(text, err)
				if err == nil {
					add(TrigSimplifyString(text, simplifyVariable(e)))
				}
			}
		}
	}
	return forms
}

// replaceCircularSquares writes the even part of the powers of name(u), cos or sin, by the other
// function: cos(u)^5 is (1 - sin(u)^2)^2*cos(u).
func replaceCircularSquares(e ast.Expr, name string) (ast.Expr, bool) {
	other := map[string]string{"cos": "sin", "sin": "cos"}[name]
	changed := false
	number := func(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }
	out := mapExprAST(e, func(n ast.Expr) ast.Expr {
		power, ok := n.(*ast.BinaryExpr)
		if !ok || power.Op != ast.BinaryPow {
			return n
		}
		called, u, ok := circularCall(power.Left)
		k, isInt := dsolveIntegerLiteral(power.Right)
		if !ok || called != name || !isInt || k < 2 || k > 64 {
			return n
		}
		changed = true
		var product ast.Expr = ast.NewPower(ast.NewSub(number(1), ast.NewPower(ast.NewCall(other, u), number(2))), number(k/2))
		if k%2 == 1 {
			product = ast.NewMul(product, power.Left)
		}
		return product
	})
	return out, changed
}

// simplifyCircularAsUnknowns simplifies e as a rational function in which every circular function
// call is an unknown: sin(x)*2*cos(y)*x/x is 2*sin(x)*cos(y).
func simplifyCircularAsUnknowns(e ast.Expr) (string, error) {
	base := "_circ"
	for strings.Contains(ast.Format(e), base) {
		base += "_"
	}
	calls := map[string]ast.Expr{} // unknown -> call
	names := map[string]string{}   // text of the call -> unknown
	var replace func(ast.Expr) ast.Expr
	replace = func(n ast.Expr) ast.Expr {
		if _, _, ok := circularCall(n); ok {
			key := ast.Format(n)
			if names[key] == "" {
				names[key] = base + string(rune('a'+len(names)%26)) + strings.Repeat("z", len(names)/26)
				calls[names[key]] = n
			}
			return ast.NewVariable(names[key])
		}
		switch n := n.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: replace(n.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: replace(n.Left), Right: replace(n.Right)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = replace(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		}
		return n
	}
	text, err := SimplifyString(ast.Format(replace(e)), "_mv")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return "", err
	}
	return ast.Format(mapExprAST(parsed, func(n ast.Expr) ast.Expr {
		if sym, ok := n.(*ast.Symbol); ok && calls[sym.Name] != nil {
			return calls[sym.Name]
		}
		return n
	})), nil
}

// circularMultiple is the largest m such that e has a circular function of m times an angle c*v, all
// the arguments with v in them being whole multiples of c*v plus something without v.
func circularMultiple(e ast.Expr, v string) int64 {
	common, largest := new(big.Rat), new(big.Rat)
	mapExprAST(e, func(n ast.Expr) ast.Expr {
		_, u, ok := circularCall(n)
		if !ok || !containsVariable(u, v) {
			return n
		}
		slope, _, ok := affineInSymbol(u, v)
		if !ok {
			return n
		}
		c, ok := evalNumericRat(slope)
		if !ok || c == nil || c.Sign() == 0 {
			return n
		}
		c = new(big.Rat).Abs(c)
		if largest.Cmp(c) < 0 {
			largest.Set(c)
		}
		if common.Sign() == 0 {
			common.Set(c)
			return n
		}
		// gcd(a/b, c/d) = gcd(a*d, c*b)/(b*d)
		common.SetFrac(new(big.Int).GCD(nil, nil,
			new(big.Int).Mul(common.Num(), c.Denom()), new(big.Int).Mul(c.Num(), common.Denom())),
			new(big.Int).Mul(common.Denom(), c.Denom()))
		return n
	})
	if common.Sign() == 0 {
		return 0
	}
	m := new(big.Rat).Quo(largest, common)
	if !m.Num().IsInt64() {
		return 1 << 62
	}
	return m.Num().Int64()
}

// exactCircularValue is the value of a circular function at a multiple of pi/6 or pi/4:
// tan(pi/6) = sqrt(3)/3. The values at the other multiples of pi/12 are sums of roots, longer than the
// call, and are left as they are written.
func exactCircularValue(e ast.Expr) (ast.Expr, bool) {
	name, u, ok := circularCall(e)
	if !ok {
		return nil, false
	}
	r, ok := limitPiMultiple(u)
	if !ok {
		return nil, false
	}
	if d := r.Denom(); !d.IsInt64() || 12%d.Int64() != 0 || d.Int64() == 12 {
		return nil, false
	}
	return exactTrigAtPiMultiple(name, r)
}

// foldCircularValues replaces the circular functions at multiples of pi/6 and pi/4 by their values.
func foldCircularValues(e ast.Expr) ast.Expr {
	return mapExprAST(e, func(n ast.Expr) ast.Expr {
		if value, ok := exactCircularValue(n); ok {
			return value
		}
		return n
	})
}

// plainDerivativeString is DifferentiateString without half angles that expr does not have: the
// derivative of sin(x)*y is cos(x)*y and not (1 - tan(x/2)^2)*y/(1 + tan(x/2)^2).
func plainDerivativeString(expr, variable string) (string, error) {
	out, err := DifferentiateString(expr, variable)
	if err != nil {
		return "", err
	}
	parsed, errParse := parseStandaloneExpr(expr)
	derived, errDerived := parseStandaloneExpr(out)
	if errParse != nil || errDerived != nil || !introducesHalfAngles(parsed, derived) {
		return out, nil
	}
	written, err := DiffExprString(expr, variable)
	if err != nil {
		return out, nil
	}
	if parsed, err = parseStandaloneExpr(written); err != nil {
		return out, nil
	}
	return preferPlainAngles(parsed, out, func(ast.Expr) bool { return true }), nil
}

// simplifyPlainExpr is simplifyStandaloneFormattedExpr without half angles that expr does not have.
func simplifyPlainExpr(expr ast.Expr, variable string) string {
	out := simplifyStandaloneFormattedExpr(expr, variable)
	if expr == nil {
		return out
	}
	return preferPlainAngles(expr, out, func(ast.Expr) bool { return true })
}
