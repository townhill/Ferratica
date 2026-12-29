package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// Derivatives of special functions with respect to each of their arguments, as a table (derivativeOfCall).
//
// A rule is the text of the partial derivative. In it #1 is the text of the first argument, for a place between commas,
// $1 the same as an operand, in parentheses where it needs them; <1 and >1 are the first argument less and plus one; and
// @ is the name of the function as it is written, so that an answer keeps the spelling of the question.
//
// An empty rule says that no function of this program expresses the partial derivative: the degree of a polynomial, the
// index of a branch, the parameter of a function of Jacobi. An expression that depends on the variable through such an
// argument has no derivative here.

// ellipticSquare is 1 - m*sin(phi)^2 for F(phi, m) and E(phi, m).
const ellipticSquare = "(1-$2*sin(#1)^2)"

// derivativeRules hold the partial derivatives by the key of ast/functions.go. The equation numbers are those of the NIST
// Handbook, whose elliptic integrals and functions are written in the modulus k; here the parameter is m = k^2.
var derivativeRules = map[string][]string{
	"cbrt":  {"1/(3*cbrt(#1)^2)"},
	"atan2": {"$2/($1^2+$2^2)", "-$1/($1^2+$2^2)"},

	// 7.17.2 differentiated, 5.2.2, 5.4.14, 25.12.1, 4.13.4
	"erfinv":   {"sqrt(pi)/2*exp(@(#1)^2)"},
	"erfcinv":  {"-sqrt(pi)/2*exp(@(#1)^2)"},
	"loggamma": {"digamma(#1)"},
	"harmonic": {"PolyGamma(1,#1+1)"},
	"binomial": {"@(#1,#2)*(digamma(#1+1)-digamma(#1-$2+1))", "@(#1,#2)*(digamma(#1-$2+1)-digamma(#2+1))"},
	"dilog":    {"-log(1-$1)/$1"},
	"ti2":      {"arctan(#1)/$1"},
	"clausen2": {"-log(2*abs(sin($1/2)))"}, // 25.12.7: the real part of -log(1 - exp(i*x))

	// 9.2.1
	"airyai":      {"airy_ai_prime(#1)"},
	"airybi":      {"airy_bi_prime(#1)"},
	"airyaiprime": {"$1*airy_ai(#1)"},
	"airybiprime": {"$1*airy_bi(#1)"},

	// 10.6.1, 10.29.1
	"besselj": {"", "(@(<1,#2)-@(>1,#2))/2"},
	"bessely": {"", "(@(<1,#2)-@(>1,#2))/2"},
	"besseli": {"", "(@(<1,#2)+@(>1,#2))/2"},
	"besselk": {"", "-(@(<1,#2)+@(>1,#2))/2"},

	"hypergeometric1f1": {"", "", "$1/$2*@(>1,>2,#3)"}, // 13.3.15
	"hypergeometricu":   {"", "", "-$1*@(>1,>2,#3)"},   // 13.3.22

	// 19.4.1-19.4.3
	"elliptick":         {"(EllipticE(#1)-(1-$1)*EllipticK(#1))/(2*$1*(1-$1))"},
	"completeelliptice": {"(EllipticE(#1)-EllipticK(#1))/(2*$1)"},
	// 19.2.4, 19.2.5; 19.4.5, 19.4.6
	"ellipticf": {"1/sqrt" + ellipticSquare,
		"EllipticE(#1,#2)/(2*$2*(1-$2))-EllipticF(#1,#2)/(2*$2)-sin(2*$1)/(4*(1-$2)*sqrt" + ellipticSquare + ")"},
	"elliptice": {"sqrt" + ellipticSquare, "(EllipticE(#1,#2)-EllipticF(#1,#2))/(2*$2)"},
	// 19.2.7; 19.4.7, and the derivative in the characteristic from the definition by the reduction of
	// sin(t)^2/((1 - n*sin(t)^2)^2*sqrt(1 - m*sin(t)^2))
	"ellipticpi": {
		"(EllipticE(#2,#3)+($3-$1)/$1*EllipticF(#2,#3)+($1^2-$3)/$1*EllipticPi(#1,#2,#3)" +
			"-$1*sqrt(1-$3*sin(#2)^2)*sin(2*$2)/(2*(1-$1*sin(#2)^2)))/(2*($3-$1)*($1-1))",
		"1/((1-$1*sin(#2)^2)*sqrt(1-$3*sin(#2)^2))",
		"(EllipticE(#2,#3)/($3-1)+EllipticPi(#1,#2,#3)-$3*sin(2*$2)/(2*($3-1)*sqrt(1-$3*sin(#2)^2)))/(2*($1-$3))",
	},
	// 22.13.1-22.13.3
	"jacobisn": {"JacobiCN(#1,#2)*JacobiDN(#1,#2)", ""},
	"jacobicn": {"(-JacobiSN(#1,#2)*JacobiDN(#1,#2))", ""},
	"jacobidn": {"(-$2*JacobiSN(#1,#2)*JacobiCN(#1,#2))", ""},
}

// lambertDerivative is 1/(exp(W)*(1 + W)) (4.13.4), which has a value at 0 on the principal branch, unlike W/(z*(1 + W)).
func lambertDerivative(call string) string { return "1/(exp(" + call + ")*(1+" + call + "))" }

// derivativeRule is the rule of a function for its argument at index i. known is false for one without an entry.
func derivativeRule(e *ast.CallExpr, key string, i int) (rule string, known bool) {
	switch key {
	case "lambertw":
		if len(e.Args) == 1 {
			return lambertDerivative("@(#1)"), true
		}
		return []string{"", lambertDerivative("@(#1,#2)")}[i], true
	case "besselj", "bessely", "besseli", "besselk":
		// the orders -1 and 1 are one function up to the sign at an integer (10.4.1, 10.27.1, 10.27.3)
		if nu, ok := evalNumericRationalConstant(e.Args[0]); ok && nu != nil && nu.Sign() == 0 && len(e.Args) == 2 && i == 1 {
			if key == "besseli" {
				return "@(1,#2)", true
			}
			return "-@(1,#2)", true
		}
	case "hypergeometricpfq":
		return hypergeometricRule(e, i)
	}
	rules := derivativeRules[key]
	if len(rules) != len(e.Args) {
		return "", false
	}
	return rules[i], true
}

// hypergeometricRule is the derivative of pFq([a...], [b...], z) in z, the product of the a over that of the b times the
// function with every parameter raised by one (16.3.1).
func hypergeometricRule(e *ast.CallExpr, i int) (string, bool) {
	if len(e.Args) != 3 {
		return "", false
	}
	if i < 2 {
		return "", true
	}
	var lists, products [2]string
	for k := range lists {
		list, ok := e.Args[k].(*ast.CallExpr)
		if !ok || !ast.IsListCall(list) {
			return "", false
		}
		products[k] = "1"
		var raised []string
		for _, a := range list.Args {
			products[k] += "*" + derivOperandText(a)
			raised = append(raised, shiftedArgText(a, 1))
		}
		lists[k] = "[" + strings.Join(raised, ",") + "]"
	}
	return "(" + products[0] + ")/(" + products[1] + ")*@(" + lists[0] + "," + lists[1] + ",#3)", true
}

// shiftedArgText is the text of e + delta.
func shiftedArgText(e ast.Expr, delta int64) string {
	step := big.NewRat(delta, 1)
	if q, ok := evalNumericRationalConstant(e); ok && q != nil {
		return formatRational(new(big.Rat).Add(q, step))
	}
	if delta < 0 {
		return derivArgText(e) + "-" + formatRational(step.Neg(step))
	}
	return derivArgText(e) + "+" + formatRational(step)
}

// derivativeByTable differentiates a call by derivativeRules and the chain rule. ok is false for a function that is not in
// the table; the text is empty where the derivative is not expressed.
func derivativeByTable(e *ast.CallExpr, key, variable string) (text string, ok bool) {
	var terms []string
	for i, a := range e.Args {
		rule, known := derivativeRule(e, key, i)
		if !known {
			return "", false
		}
		inner := "0"
		if !isConstantWrtVar(a, variable) {
			inner = computeDerivative(a, variable)
		}
		switch {
		case inner == "0":
			continue
		case inner == "" || rule == "":
			return "", true
		}
		partial := expandDerivativeRule(rule, e)
		if inner != "1" || len(terms) > 0 {
			partial = "(" + inner + ")*(" + partial + ")"
		}
		terms = append(terms, partial)
	}
	if len(terms) == 0 {
		return "0", true
	}
	return strings.Join(terms, "+"), true
}

func expandDerivativeRule(rule string, e *ast.CallExpr) string {
	var out strings.Builder
	for i := 0; i < len(rule); i++ {
		c := rule[i]
		if c == '@' {
			out.WriteString(e.Callee.Name)
			continue
		}
		if !strings.ContainsRune("#$<>", rune(c)) {
			out.WriteByte(c)
			continue
		}
		i++
		arg := e.Args[rule[i]-'1']
		switch c {
		case '#':
			out.WriteString(derivArgText(arg))
		case '$':
			out.WriteString(derivOperandText(arg))
		case '<':
			out.WriteString(shiftedArgText(arg, -1))
		case '>':
			out.WriteString(shiftedArgText(arg, 1))
		}
	}
	return out.String()
}
