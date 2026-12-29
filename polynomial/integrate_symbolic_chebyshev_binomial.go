package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Last-resort Chebyshev substitution for a differential binomial c*x^m*(a+b*x^n)^p whose
// coefficients a, b are SYMBOLIC (Ferratica-wo3yb).
//
// Source: K. N. Boyadzhiev, Special Techniques for Solving Integrals, §1.4 "The Differential
// Binomial and Chebyshev's Theorem", printed pp.12-16 (Khristo/Khristo-027..031.png). With m, n, p
// rational the integral of x^m*(a+b*x^n)^p is elementary when p, (m+1)/n or (m+1)/n + p is an
// integer (p.13; Chebyshev 1852 proved the converse). Case 2, (m+1)/n an integer: t = a+b*x^n
// reduces it to Case 1 (p.13). Case 3, (m+1)/n + p an integer: "factor out" x^n,
// x^m*(a+b*x^n)^p = x^(m+n*p)*(a*x^(-n)+b)^p, a Case-2 binomial in x^(-n) (p.15). The book takes
// x > 0 for that step (p.16), and a, b as "arbitrary coefficients" (p.12).
//
// The numeric route (integrate_string_chebyshev.go) matches a, b as big.Rat, so a RUBI 1.1.3.2 row
// such as (a+b/x^(3/2))^(2/3) (m = 0, n = -3/2, p = 2/3: (m+1)/n + p = 0) reaches nobody: its nested
// linear pullback y = sqrt(x) gives the image 2*y*(a+b/y^3)^(2/3), and the exact core declines that
// symbolic radical model. This hook substitutes directly, for every real x, with no x > 0
// assumption. Write p = r/q (q >= 2), R for the radicand AS WRITTEN, and w = R^(1/q) principal.
// Every identity below is an identity of principal values:
//
//   - R^(r/q) = w^r, since both are exp(r*Log(R)/q) (Corless-Jeffrey, The Unwinding Number, Thm 5(c)
//     p.31: an integer outer exponent).
//   - Principal powers of the one variable x multiply by adding exponents (x^e = exp(e*Log x)), and
//     (x^e)^k = x^(e*k) for an integer k. The matcher accepts only such monomials, never (x^3)^(1/2),
//     which is not x^(3/2) for x < 0.
//   - R equals a + b*x^n as a function: the matcher only regroups the terms of R as written
//     ((a*x^3+b)/x^3 = a + b*x^(-3)). It never takes a monomial out of a fractional power.
//
// Case 2, s = (m+1)/n in Z: u = w, so u^q = a + b*x^n, q*u^(q-1) du = n*b*x^(n-1) dx, and
// x^(m+1-n) = (x^n)^(s-1) = ((u^q-a)/b)^(s-1). Hence
//
//	x^m*R^p dx = (q/n) * b^(-s) * u^(r+q-1) * (u^q - a)^(s-1) du.
//
// Case 3, k = s + p in Z: u = w * x^(-n/q), so u^q = R*x^(-n) = a*x^(-n) + b,
// q*u^(q-1) du = -n*a*x^(-n-1) dx, x^m*R^p = x^m*w^r = u^r*x^(m+n*r/q), and
// x^(m+n*p+n+1) = x^(n*(k+1)) = (x^(-n))^(-(k+1)) = ((u^q-b)/a)^(-(k+1)). Hence
//
//	x^m*R^p dx = (-q/n) * a^k * u^(r+q-1) * (u^q - b)^(-k-1) du.
//
// Neither case needs n to be an integer. The image is a rational function of u over Q(params),
// decided by the exact rational integrator (Bronstein Ch.2), and G(u(x)) differentiates to the
// integrand wherever u(x) is analytic (chain rule). Along a real interval on which R or x lies on
// its cut, u(x) is the boundary value taken from above, which is still smooth in x, so the chain
// rule holds there too.
//
// Like the other post-decline hooks it runs only in the OUTERMOST request, after every other route
// produced no antiderivative, so it never changes an answer they give. It accepts the image answer
// through acceptAlgebraicImage: evidence for the image answer, no refutation of the pushed-forward
// answer against the ORIGINAL integrand, no numeric mismatch of a rendered root sum. Declining is
// never a verdict, and Case 1 (p an integer) and the non-elementary case are left to other routes.

// Bounds on the shape the hook takes. They keep the rational image small and are not mathematical
// restrictions (CLAUDE.md §7): q is the root index and the others are the exponents of the image.
const (
	maxSymbolicChebyshevRootIndex     = 12
	maxSymbolicChebyshevImageExponent = 16
	maxSymbolicChebyshevUPower        = 64
)

// symbolicChebyshevBinomial is c*x^m*R^p with R = a + b*x^n as written in the integrand.
type symbolicChebyshevBinomial struct {
	c        ast.Expr // x-free cofactor, nil for 1
	m        *big.Rat
	radicand ast.Expr // R as written
	a, b     ast.Expr // R = a + b*x^n, both rational in the symbols
	n        *big.Rat
	p        *big.Rat
}

// integrateSymbolicChebyshevBinomialAfterCoreDecline is the post-decline hook described above.
func integrateSymbolicChebyshevBinomialAfterCoreDecline(expr, variable string, opts *IntegrateOptions, tracers []Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || strings.TrimSpace(expr) == "" || opts.integrationDeadlineExpired() {
		return nil, false
	}
	if opts.nestedWork || routeFramesOnStack(integrateExprPipelineFuncName) > 1 {
		return nil, false // only the outermost request: see mobiusOutermostRequestOnly
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	in, ok := matchSymbolicChebyshevBinomial(parsed, variable)
	if !ok {
		return nil, false
	}
	image, uBack, chebCase, ok := symbolicChebyshevImage(in, variable)
	if !ok {
		return nil, false
	}
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return nil, false
	}
	// The image keeps the integration variable's NAME (as the radical pullbacks do), so the push-forward
	// below replaces that one symbol by u(x).
	sub, ok := integrateRadicalImage(imageText, variable, opts, tracers)
	if !ok {
		return nil, false
	}
	scale := func(e ast.Expr) ast.Expr {
		if in.c == nil {
			return e
		}
		return ast.NewMul(cloneExprAST(in.c), e)
	}
	push := func(answer ast.Expr) ast.Expr {
		return scale(substituteSymbolAST(answer, variable, cloneExprAST(uBack)))
	}
	lexical := func(got string) string {
		pushed := replaceFreshStandaloneIdentifier(got, variable, "("+formatExpr(uBack)+")")
		if in.c == nil {
			return pushed
		}
		return "(" + formatExpr(in.c) + ")*(" + pushed + ")"
	}
	formatted, evidence, pending, _, ok := acceptAlgebraicImage(expr, variable, imageText, variable, sub, opts, push, lexical)
	if !ok || crsrTextHasSpecialFunction(formatted) {
		return nil, false // the outcome is labelled elementary: a special-function image answer is not shipped
	}
	return symbolicChebyshevOutcome(expr, variable, formatted, in, chebCase, uBack, image, evidence, pending, sub), true
}

// outcomeIsUnverifiedAnswer reports an antiderivative that ships with no accepting record: status unsupported,
// as an answer of the exact core with a sqrt/log display form is when its string re-verification is skipped.
// An answer the radical transport accepted by complex AD is not one (the root sums of sqrt(a+b/x) and its
// family, TestTransportRootSumWithDeclaredParameters).
func outcomeIsUnverifiedAnswer(outcome *IntegrationOutcome) bool {
	return outcome != nil && outcome.Status == IntegrationStatusUnsupported && !outcomeHasNoAntiderivative(outcome) &&
		(outcome.Certificate == nil || !outcome.Certificate.Verified) && !outcomeCarriesRadicalTransportAcceptance(outcome)
}

// matchSymbolicChebyshevBinomial matches c*x^m*R^p exactly as written: c free of the variable, x^m a
// product of principal powers of the variable, and ONE factor R^p with p rational and not an integer
// and R = a + b*x^n (exactBinomialRadicand). Any other factor is a decline.
func matchSymbolicChebyshevBinomial(expr ast.Expr, variable string) (*symbolicChebyshevBinomial, bool) {
	in := &symbolicChebyshevBinomial{m: new(big.Rat)}
	for _, f := range flattenMulFactors(expr) {
		if !containsVariable(f, variable) {
			in.c = mulExpr(in.c, f)
			continue
		}
		if e, ok := principalMonomialExponent(f, variable); ok {
			in.m.Add(in.m, e)
			continue
		}
		if in.radicand != nil {
			return nil, false // a second non-monomial factor
		}
		rad, p, ok := binomialRadicalFactor(f, variable)
		if !ok {
			return nil, false
		}
		a, b, n, ok := exactBinomialRadicand(rad, variable)
		if !ok {
			return nil, false
		}
		in.radicand, in.p, in.a, in.b, in.n = rad, p, a, b, n
	}
	if in.radicand == nil || in.p.IsInt() {
		return nil, false
	}
	return in, true
}

// principalMonomialExponent returns e when expr equals x^e as a principal value for every x: x,
// sqrt(x), cbrt(x), x^r (r rational), an INTEGER power of such a monomial, and products and quotients
// of them. sqrt(x^3) and (x^3)^(1/2) are not monomials here: for x < 0 they are not x^(3/2).
func principalMonomialExponent(expr ast.Expr, variable string) (*big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e != nil && e.Name == variable {
			return big.NewRat(1, 1), true
		}
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 || !isSymbolNamed(e.Args[0], variable) {
			return nil, false
		}
		switch e.Callee.Name {
		case "sqrt":
			return big.NewRat(1, 2), true
		case "cbrt":
			return big.NewRat(1, 3), true
		}
	case *ast.BinaryExpr:
		if e == nil {
			return nil, false
		}
		switch e.Op {
		case ast.BinaryPow:
			k, ok := evalNumericRationalConstant(e.Right)
			if !ok {
				return nil, false
			}
			if isSymbolNamed(e.Left, variable) {
				return new(big.Rat).Set(k), true
			}
			if !k.IsInt() {
				return nil, false
			}
			base, ok := principalMonomialExponent(e.Left, variable)
			if !ok {
				return nil, false
			}
			return new(big.Rat).Mul(base, k), true
		case ast.BinaryMul, ast.BinaryDiv:
			l, ok := principalMonomialExponent(e.Left, variable)
			if !ok {
				return nil, false
			}
			r, ok := principalMonomialExponent(e.Right, variable)
			if !ok {
				return nil, false
			}
			if e.Op == ast.BinaryDiv {
				return new(big.Rat).Sub(l, r), true
			}
			return new(big.Rat).Add(l, r), true
		}
	}
	return nil, false
}

// binomialRadicalFactor returns (R, p) when f equals R^p as a principal value: sqrt(R), cbrt(R),
// R^p, and an INTEGER power of one of those ((R^(1/3))^2 = R^(2/3)). A fractional power of a power,
// (R^2)^(1/3), is returned with the radicand R^2, which exactBinomialRadicand then rejects.
func binomialRadicalFactor(f ast.Expr, variable string) (ast.Expr, *big.Rat, bool) {
	switch e := f.(type) {
	case *ast.CallExpr:
		if e == nil || e.Callee == nil || len(e.Args) != 1 || !containsVariable(e.Args[0], variable) {
			return nil, nil, false
		}
		switch e.Callee.Name {
		case "sqrt":
			return e.Args[0], big.NewRat(1, 2), true
		case "cbrt":
			return e.Args[0], big.NewRat(1, 3), true
		}
	case *ast.BinaryExpr:
		if e == nil || e.Op != ast.BinaryPow || !containsVariable(e.Left, variable) {
			return nil, nil, false
		}
		k, ok := evalNumericRationalConstant(e.Right)
		if !ok {
			return nil, nil, false
		}
		if k.IsInt() {
			if rad, p, ok := binomialRadicalFactor(e.Left, variable); ok {
				return rad, new(big.Rat).Mul(p, k), true
			}
		}
		return e.Left, new(big.Rat).Set(k), true
	}
	return nil, nil, false
}

// chebyshevTerm is coeff*x^exp, coeff free of the variable.
type chebyshevTerm struct {
	coeff ast.Expr
	exp   *big.Rat
}

// exactBinomialRadicand matches R = a + b*x^n with n != 0: the terms of R as written, regrouped
// without expansion (a sum, a difference, a product or quotient of a sum by ONE term), must be one
// x-free term a and one term b*x^n, with a and b rational in the symbols and not the numeric zero.
func exactBinomialRadicand(r ast.Expr, variable string) (a, b ast.Expr, n *big.Rat, ok bool) {
	terms, ok := chebyshevTermsOf(r, variable)
	if !ok || len(terms) != 2 {
		return nil, nil, nil, false
	}
	if terms[0].exp.Sign() != 0 {
		terms[0], terms[1] = terms[1], terms[0]
	}
	if terms[0].exp.Sign() != 0 || terms[1].exp.Sign() == 0 {
		return nil, nil, nil, false
	}
	for _, t := range terms {
		if !symbolicChebyshevCoefficientOK(t.coeff, variable) {
			return nil, nil, nil, false
		}
		if v, isNum := evalNumericRationalConstant(t.coeff); isNum && v.Sign() == 0 {
			return nil, nil, nil, false
		}
	}
	return terms[0].coeff, terms[1].coeff, terms[1].exp, true
}

// chebyshevTermsOf lists the terms of e as written. A product or quotient distributes only a SINGLE
// term over a sum, and an x-free factor or a principal monomial is a single term.
func chebyshevTermsOf(e ast.Expr, variable string) ([]chebyshevTerm, bool) {
	if !containsVariable(e, variable) {
		return []chebyshevTerm{{coeff: e, exp: new(big.Rat)}}, true
	}
	if x, ok := principalMonomialExponent(e, variable); ok {
		return []chebyshevTerm{{coeff: ast.NewNumberLiteral(big.NewRat(1, 1)), exp: x}}, true
	}
	switch t := e.(type) {
	case *ast.UnaryExpr:
		if t == nil || t.Op != ast.UnaryMinus {
			return nil, false
		}
		inner, ok := chebyshevTermsOf(t.Expr, variable)
		if !ok {
			return nil, false
		}
		out := make([]chebyshevTerm, len(inner))
		for i, term := range inner {
			out[i] = chebyshevTerm{coeff: negateCoefficient(term.coeff), exp: term.exp}
		}
		return out, true
	case *ast.BinaryExpr:
		if t == nil {
			return nil, false
		}
		left, ok := chebyshevTermsOf(t.Left, variable)
		if !ok {
			return nil, false
		}
		right, ok := chebyshevTermsOf(t.Right, variable)
		if !ok {
			return nil, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return append(append([]chebyshevTerm(nil), left...), right...), true
		case ast.BinarySub:
			out := append([]chebyshevTerm(nil), left...)
			for _, term := range right {
				out = append(out, chebyshevTerm{coeff: negateCoefficient(term.coeff), exp: term.exp})
			}
			return out, true
		case ast.BinaryMul:
			if len(left) == 1 {
				return scaleChebyshevTerms(right, left[0], false), true
			}
			if len(right) == 1 {
				return scaleChebyshevTerms(left, right[0], false), true
			}
		case ast.BinaryDiv:
			if len(right) == 1 {
				return scaleChebyshevTerms(left, right[0], true), true
			}
		}
	}
	return nil, false
}

// scaleChebyshevTerms multiplies (or divides) each term by one term.
func scaleChebyshevTerms(terms []chebyshevTerm, by chebyshevTerm, divide bool) []chebyshevTerm {
	out := make([]chebyshevTerm, len(terms))
	for i, term := range terms {
		if divide {
			out[i] = chebyshevTerm{coeff: combineCoefficients(term.coeff, by.coeff, true), exp: new(big.Rat).Sub(term.exp, by.exp)}
		} else {
			out[i] = chebyshevTerm{coeff: combineCoefficients(term.coeff, by.coeff, false), exp: new(big.Rat).Add(term.exp, by.exp)}
		}
	}
	return out
}

// combineCoefficients is c*d (or c/d), folding numbers and dropping a numeric factor 1.
func combineCoefficients(c, d ast.Expr, divide bool) ast.Expr {
	cv, cNum := evalNumericRationalConstant(c)
	dv, dNum := evalNumericRationalConstant(d)
	switch {
	case cNum && dNum && (!divide || dv.Sign() != 0):
		if divide {
			return ast.NewNumberLiteral(new(big.Rat).Quo(cv, dv))
		}
		return ast.NewNumberLiteral(new(big.Rat).Mul(cv, dv))
	case dNum && dv.Cmp(big.NewRat(1, 1)) == 0:
		return c
	case !divide && cNum && cv.Cmp(big.NewRat(1, 1)) == 0:
		return cloneExprAST(d)
	case divide:
		return ast.NewDiv(c, cloneExprAST(d))
	}
	return ast.NewMul(c, cloneExprAST(d))
}

func negateCoefficient(c ast.Expr) ast.Expr {
	if v, ok := evalNumericRationalConstant(c); ok {
		return ast.NewNumberLiteral(new(big.Rat).Neg(v))
	}
	return ast.NewMul(ast.NewNumberLiteral(big.NewRat(-1, 1)), c)
}

// symbolicChebyshevCoefficientOK accepts an expression rational in the symbols: numbers, symbols other
// than the variable, + - * /, and integer powers. The image must lie in Q(params)(u), so radicals and
// function calls of the parameters are declined.
func symbolicChebyshevCoefficientOK(e ast.Expr, variable string) bool {
	switch t := e.(type) {
	case *ast.NumberLiteral:
		return t != nil
	case *ast.Symbol:
		return t != nil && t.Name != variable
	case *ast.UnaryExpr:
		return t != nil && symbolicChebyshevCoefficientOK(t.Expr, variable)
	case *ast.BinaryExpr:
		if t == nil {
			return false
		}
		if t.Op == ast.BinaryPow {
			k, ok := evalNumericRationalConstant(t.Right)
			return ok && k.IsInt() && symbolicChebyshevCoefficientOK(t.Left, variable)
		}
		return symbolicChebyshevCoefficientOK(t.Left, variable) && symbolicChebyshevCoefficientOK(t.Right, variable)
	}
	return false
}

// symbolicChebyshevImage builds the rational image (in the variable's own name, standing for u) and
// the back-substitution u(x) of Case 2 or Case 3, without the cofactor c. It returns the case number,
// and false for Case 1, the non-elementary case, or a shape beyond the bounds.
func symbolicChebyshevImage(in *symbolicChebyshevBinomial, variable string) (image, uBack ast.Expr, chebCase int, ok bool) {
	if in == nil || in.n == nil || in.n.Sign() == 0 || in.p == nil || in.p.IsInt() {
		return nil, nil, 0, false
	}
	if !in.p.Num().IsInt64() || !in.p.Denom().IsInt64() || in.p.Denom().Int64() > maxSymbolicChebyshevRootIndex {
		return nil, nil, 0, false
	}
	q, r := in.p.Denom().Int64(), in.p.Num().Int64()
	s := new(big.Rat).Quo(new(big.Rat).Add(in.m, big.NewRat(1, 1)), in.n)
	k := new(big.Rat).Add(s, in.p)
	uPower := r + q - 1
	if uPower > maxSymbolicChebyshevUPower || uPower < -maxSymbolicChebyshevUPower {
		return nil, nil, 0, false
	}
	u := ast.NewVariable(variable)
	rootR := ast.NewPower(cloneExprAST(in.radicand), ast.NewNumberLiteral(big.NewRat(1, q)))
	var (
		pref     *big.Rat // q/n (Case 2) or -q/n (Case 3)
		coeffPow ast.Expr // b^(-s) or a^k
		shift    ast.Expr // a (Case 2) or b (Case 3) in u^q - shift
		exponent int64    // s-1 or -k-1
	)
	if sInt, sv := ratAsInt64IfInteger(s); sInt {
		chebCase = 2
		pref = new(big.Rat).Quo(big.NewRat(q, 1), in.n)
		coeffPow, shift, exponent = powExpr(cloneExprAST(in.b), -sv), in.a, sv-1
		uBack = rootR
	} else if kInt, kv := ratAsInt64IfInteger(k); kInt {
		chebCase = 3
		pref = new(big.Rat).Quo(big.NewRat(-q, 1), in.n)
		coeffPow, shift, exponent = powExpr(cloneExprAST(in.a), kv), in.b, -kv-1
		xPow := new(big.Rat).Quo(new(big.Rat).Neg(in.n), big.NewRat(q, 1)) // u = R^(1/q) * x^(-n/q)
		uBack = mulExpr(rootR, principalPowerOfVariable(variable, xPow))
	} else {
		return nil, nil, 0, false
	}
	if exponent > maxSymbolicChebyshevImageExponent || exponent < -maxSymbolicChebyshevImageExponent {
		return nil, nil, 0, false
	}
	inner := ast.NewSub(ast.NewPower(u, ast.NewNumberLiteral(big.NewRat(q, 1))), cloneExprAST(shift))
	var num, den ast.Expr
	num = combineCoefficients(ast.NewNumberLiteral(pref), coeffPow, false)
	if uPower > 0 {
		num = combineCoefficients(num, powExpr(u, uPower), false)
	} else if uPower < 0 {
		den = mulExpr(den, powExpr(u, -uPower))
	}
	if exponent > 0 {
		num = combineCoefficients(num, powExpr(inner, exponent), false)
	} else if exponent < 0 {
		den = mulExpr(den, powExpr(inner, -exponent))
	}
	image = num
	if den != nil {
		image = ast.NewDiv(num, den)
	}
	return image, uBack, chebCase, true
}

// principalPowerOfVariable is x^e (x for e = 1, 1/x^(-e) for e < 0), as a principal value; nil for e = 0.
func principalPowerOfVariable(variable string, e *big.Rat) ast.Expr {
	x := ast.NewVariable(variable)
	switch {
	case e.Sign() == 0:
		return nil
	case e.Cmp(big.NewRat(1, 1)) == 0:
		return x
	case e.Sign() < 0:
		return ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), principalPowerOfVariable(variable, new(big.Rat).Neg(e)))
	}
	return ast.NewPower(x, ast.NewNumberLiteral(new(big.Rat).Set(e)))
}

// symbolicChebyshevOutcome builds the outcome of an accepted post-decline Chebyshev substitution.
func symbolicChebyshevOutcome(expr, variable, formatted string, in *symbolicChebyshevBinomial, chebCase int, uBack, image ast.Expr,
	evidence string, pending bool, sub *IntegrationOutcome) *IntegrationOutcome {
	inU := func(e ast.Expr) string { return formatExpr(substituteSymbolAST(e, variable, ast.NewVariable("u"))) }
	s := new(big.Rat).Quo(new(big.Rat).Add(in.m, big.NewRat(1, 1)), in.n)
	condition := fmt.Sprintf("(m+1)/n = %s is an integer (Case 2, p.13)", s.RatString())
	if chebCase == 3 {
		condition = fmt.Sprintf("(m+1)/n + p = %s is an integer (Case 3, p.15)", new(big.Rat).Add(s, in.p).RatString())
	}
	reason := fmt.Sprintf("the integrand is a differential binomial c*x^m*(a+b*x^n)^p with m = %s, n = %s, p = %s, a = %s, b = %s "+
		"(Boyadzhiev, Special Techniques for Solving Integrals, §1.4 pp.12-16), and %s; the substitution u = %s holds for every x as an identity of "+
		"principal values (R^(r/q) = (R^(1/q))^r and x^e*x^f = x^(e+f): Corless-Jeffrey, The Unwinding Number, Thm 5(c) p.31), so the integrand dx is "+
		"%s du, a rational function of u (Bronstein Ch.2); an antiderivative of it was found and pushed forward by u = %s, which is exact wherever that "+
		"function is analytic (chain rule). Evidence for the image answer: %s. Image certificate: %s. Ferratica-wo3yb",
		in.m.RatString(), in.n.RatString(), in.p.RatString(), formatExpr(in.a), formatExpr(in.b), condition, formatExpr(uBack),
		inU(image), formatExpr(uBack), evidence, describeImageCertificate(sub))
	substitution := "u = " + formatExpr(uBack)
	verification := newVerified("✓ Chebyshev substitution " + substitution + " of an image antiderivative with evidence (" + evidence + "); the pushed-forward answer was not refuted against the original integrand")
	if pending {
		verification = pendingReviewRecord(sanitizePreExactText(
			"Chebyshev substitution " + substitution + " of a pending-review image antiderivative (" + evidence + "); the pushed-forward answer was not refuted against the original integrand"))
	}
	return &IntegrationOutcome{
		Expr:           expr,
		Variable:       variable,
		Formatted:      formatted,
		UsedHeuristics: sub.UsedHeuristics,
		Assumptions:    sub.Assumptions,
		Certificate: &IntegrationCertificate{
			Engine:       "chebyshev-binomial-substitution",
			Method:       "symbolic-chebyshev-binomial-after-decline",
			Verified:     verification.Certifies(),
			Verification: verification,
			Reason:       reason,
		},
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(verification),
	}
}
