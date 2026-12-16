package polynomial

// Reciprocal powers of A + B*tan(theta) with B = +-i*A: linearization to complex exponentials
// (Ferratica-klwpd).
//
// The RUBI 4.3.10 rows
//
//	1/((c+d*x)^m * (a+i*a*tan(e+f*x))^n),    m, n positive integers,
//
// carry a pole 1/(c+d*x)^m times a negative power of a tangent whose slope is the imaginary unit. They
// are NOT elementary: the answer is in terms of the sine and cosine integrals Si and Ci. The exact core
// reaches them through the hyperexponential monomial exp(2i*theta) of Bronstein section 5.10 (the
// hypertangent change of monomial over a field containing sqrt(-1), integrate_hypertan_imaginary.go),
// where the obstruction is an exponential-integral term it cannot express; that outcome is UNDECIDED,
// not a proof (a decline is never a verdict), so the integrand printed "Non-elementary integral". This
// route removes the tangent altogether, which turns the integrand into a finite sum of
// cos(2k theta) and sin(2k theta) times the non-trig cofactor: exactly the "trig power times a power
// cofactor" family that the Si/Ci route (integrate_trig_special_sici_fresnel.go) closes.
//
// THEOREM (value identities, integer powers only; no branch is involved). Let A != 0 and B be constants
// (free of x) with B = sigma*i*A, sigma = +1 or -1 and i = sqrt(-1), and let theta be a function of x.
// Wherever cos(theta) != 0,
//
//	A + B*tan(theta) = A*(cos theta + sigma*i*sin theta)/cos theta = A*e^(sigma*i*theta)/cos theta
//
// (Euler's formula e^(sigma i theta) = cos theta + sigma i sin theta), hence
//
//	1/(A + B*tan theta) = cos(theta)*e^(-sigma*i*theta)/A = (e^(i theta) + e^(-i theta))*e^(-sigma i theta)/(2A)
//	                    = (1 + e^(-2*sigma*i*theta))/(2A)
//	                    = (1 + cos(2 theta) - sigma*i*sin(2 theta))/(2A),
//
// the last two forms being equal by Euler's formula again. The right side is entire, and at a pole of
// tan (cos theta = 0, where e^(-2 sigma i theta) = -1) it is 0, the continuous extension of the left
// side (the denominator is infinite there): so the identity holds at every point at which the integrand
// is defined, by continuity. Raising it to the integer power n >= 1 and using the binomial theorem and
// de Moivre's formula (e^(-2 sigma i theta))^k = e^(-2 k sigma i theta) = cos(2k theta) - sigma*i*sin(2k theta)
// for the INTEGER k,
//
//	(A + B*tan theta)^(-n) = (2A)^(-n) * (1 + e^(-2 sigma i theta))^n
//	                       = (2A)^(-n) * Sum_{k=0..n} C(n,k) * (cos(2k theta) - sigma*i*sin(2k theta)),
//
// where the k = 0 term is 1 (this is the binomial expansion of (1 + cos 2theta - sigma i sin 2theta)^n with
// the products of cos/sin(2 theta) already linearized, exactly). Every other factor of the integrand is
// left alone, so with the cofactor R(x) (free of trig functions)
//
//	INT R * (A + B*tan theta)^(-n) dx = (2A)^(-n) * Sum_k C(n,k) * ( INT R cos(2k theta) dx
//	                                                                 - sigma*i * INT R sin(2k theta) dx ),
//
// by linearity of the integral with constant coefficients (the constant factor (2A)^(-n) and the binomial
// coefficients come out). This is the same change of monomial that Bronstein, Symbolic Integration I,
// section 5.10 (printed p.166) states for a hypertangent over a field containing sqrt(-1): tan is rational
// in the hyperexponential exp(2 i theta), here applied to the integrand's own reciprocal, where it needs
// no parity hypothesis. Ferratica-klwpd implemented it for the tower dispatcher in
// integrate_hypertan_imaginary.go; this file applies it before the tower is built.
//
// COTANGENT (RUBI 4.4.10, batch 13: 1/((c+d*x)^m * (a+i*a*cot(e+f*x))^n)). With B = sigma*i*A,
// wherever sin(theta) != 0,
//
//	A + B*cot(theta) = A*(sin theta + sigma*i*cos theta)/sin theta = sigma*i*A*e^(-sigma*i*theta)/sin theta,
//	1/(A + B*cot theta) = sin(theta)*e^(sigma*i*theta)/(sigma*i*A) = (1 - e^(2*sigma*i*theta))/(2A),
//
// (sin theta = (e^(i theta) - e^(-i theta))/(2i)), entire, and 0 at a pole of cot (sin theta = 0, where
// e^(2 sigma i theta) = 1), the continuous extension of the left side. By the binomial theorem and de Moivre,
//
//	(A + B*cot theta)^(-n) = (2A)^(-n) * Sum_{k=0..n} (-1)^k C(n,k) * (cos(2k theta) + sigma*i*sin(2k theta)).
//
// HYPOTHESES AND WHERE CHECKED.
//   - The integrand mentions i (astMentionsImaginaryUnit): a real integrand never gets a complex answer.
//   - Its multiplicative skeleton (ittFlatten: products, quotients, integer powers) has exactly ONE factor
//     that contains a trig call, the base A + B*tan(theta) with a NEGATIVE net integer power -n, and every
//     other factor is trig-free (the cofactor R). A, B are x-free, theta is affine in x, i.e. d theta/dx is a nonzero
//     expression free of x (ittIsAffine, ittMatchLinearTan).
//   - B = sigma*i*A is decided EXACTLY, never by the textual shape: the constants A and B are put into the
//     field builder (FieldBuilder: i is the algebraic constant with minimal polynomial i^2+1,
//     ensureImaginaryUnit) and B - sigma*i*A is tested for zero by CertifyZeroInField, which reduces modulo
//     i^2+1 over Q(params). A is certified NONZERO the same way. An undecided test declines.
//   - Cost/shape guard: the cofactor R must not be a polynomial in x. A polynomial (times a trig polynomial
//     in theta, i.e. e^(i k theta) with k an integer) has an elementary antiderivative that the exact core
//     already finds; this route exists for the poles (and radicals) that bring Si, Ci or the Fresnel
//     integrals in, and it accepts only an answer that contains one of them.
//
// BRANCH-SENSITIVE STEPS. None: the identities above are identities of values (entire functions and integer
// powers); the inner antiderivatives are those the Si/Ci route builds, whose only branch (the principal
// logarithm inside Ci) is invisible to D.
//
// ACCEPTANCE. Every piece INT R*cos(2k theta) and INT R*sin(2k theta) is integrated by the full pipeline
// (integrateInnerOutcome); the assembled answer is certified AGAINST THE ORIGINAL INTEGRAND by the
// branch-aware complex-AD certificate (verifyHypergeometricAnswerByComplexAD; cdEval evaluates Si, Ci, the
// Fresnel integrals, tan and i, with every parameter bound to several values). The route returns an answer
// only when that certificate Certifies(), and reports *exactProof = true only when, in addition, every
// inner piece carries certified inner evidence (innerOutcomeEvidenceFor). A decline is "not handled":
// nothing here proves non-elementarity.

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

// ittMaxPower bounds the exponent n of (A + B tan theta)^(-n) (it also bounds the number of inner
// integrations, 2n+1, a cost guard only).
const ittMaxPower = 8

// ittSpecialFunctionCall matches the special functions this route is for.
var ittSpecialFunctionCall = regexp.MustCompile(`\b(Si|Ci|FresnelS|FresnelC)\(`)

// ittFactor is a factor base with its signed integer exponent (negative = denominator).
type ittFactor struct {
	base ast.Expr
	mult int
}

// ittSignedTerm is an additive term with its sign.
type ittSignedTerm struct {
	e    ast.Expr
	sign int
}

// ittFloatToRat reads a ComplexLiteral component as the exact decimal rational it prints as.
func ittFloatToRat(f *big.Float) *big.Rat {
	if f == nil {
		return new(big.Rat)
	}
	r, ok := new(big.Rat).SetString(formatFloatForDisplay(f))
	if !ok {
		return nil
	}
	return r
}

// ittExplicitComplex rewrites every ComplexLiteral that is not the bare imaginary unit into an explicit
// tree of numbers and the imaginary unit (re + im*i). The expression printer (formatExpr) writes a
// two-term complex literal WITHOUT parentheses even as an operand (2*(1+i) prints as "2*1 + i"), which
// would change the value of every integrand text this route builds; trees print correctly. A literal
// whose components are not exact decimals is left alone.
func ittExplicitComplex(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		if n == nil {
			return e
		}
		re, im := ittFloatToRat(n.Real), ittFloatToRat(n.Imag)
		if re == nil || im == nil {
			return e
		}
		if im.Sign() == 0 {
			return ast.NewNumberLiteral(re)
		}
		abs := new(big.Rat).Abs(im)
		var imagTerm ast.Expr = trigEulerImaginaryUnit()
		if abs.Cmp(big.NewRat(1, 1)) != 0 {
			imagTerm = ast.NewMul(ast.NewNumberLiteral(abs), imagTerm)
		}
		switch {
		case re.Sign() == 0 && im.Sign() > 0:
			return imagTerm
		case re.Sign() == 0:
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: imagTerm}
		case im.Sign() > 0:
			return ast.NewAdd(ast.NewNumberLiteral(re), imagTerm)
		default:
			return ast.NewSub(ast.NewNumberLiteral(re), imagTerm)
		}
	case *ast.UnaryExpr:
		if n == nil {
			return e
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: ittExplicitComplex(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return e
		}
		return &ast.BinaryExpr{Op: n.Op, Left: ittExplicitComplex(n.Left), Right: ittExplicitComplex(n.Right)}
	case *ast.CallExpr:
		if n == nil {
			return e
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = ittExplicitComplex(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// ittSmallInt reads a nonzero integer literal exponent of absolute value at most 64 off e.
func ittSmallInt(e ast.Expr) (int, bool) {
	r, ok := extractSimpleRationalLiteral(e)
	if !ok || r == nil || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	v := r.Num().Int64()
	if v == 0 || v > 64 || v < -64 {
		return 0, false
	}
	return int(v), true
}

// ittFlatten flattens the multiplicative skeleton of e raised to the integer power mult into factors
// (base, exponent). Products, quotients, unary minus and integer powers are opened; everything else is a
// leaf. negate records the overall sign.
func ittFlatten(e ast.Expr, mult int, negate *bool, out *[]ittFactor) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			if mult%2 != 0 {
				*negate = !*negate
			}
			ittFlatten(n.Expr, mult, negate, out)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			ittFlatten(n.Left, mult, negate, out)
			ittFlatten(n.Right, mult, negate, out)
			return
		case ast.BinaryDiv:
			ittFlatten(n.Left, mult, negate, out)
			ittFlatten(n.Right, -mult, negate, out)
			return
		case ast.BinaryPow:
			if k, ok := ittSmallInt(n.Right); ok {
				ittFlatten(n.Left, mult*k, negate, out)
				return
			}
		}
	}
	*out = append(*out, ittFactor{base: e, mult: mult})
}

// ittAdditiveTerms flattens the additive skeleton of e into signed terms.
func ittAdditiveTerms(e ast.Expr, sign int, out *[]ittSignedTerm) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		if n.Op == ast.UnaryMinus {
			ittAdditiveTerms(n.Expr, -sign, out)
			return
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			ittAdditiveTerms(n.Left, sign, out)
			ittAdditiveTerms(n.Right, sign, out)
			return
		case ast.BinarySub:
			ittAdditiveTerms(n.Left, sign, out)
			ittAdditiveTerms(n.Right, -sign, out)
			return
		}
	}
	*out = append(*out, ittSignedTerm{e: e, sign: sign})
}

// ittSumOf adds signed terms into one expression (nil for none).
func ittSumOf(terms []ittSignedTerm) ast.Expr {
	var acc ast.Expr
	for _, t := range terms {
		switch {
		case acc == nil && t.sign >= 0:
			acc = cloneExprAST(t.e)
		case acc == nil:
			acc = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(t.e)}
		case t.sign >= 0:
			acc = ast.NewAdd(acc, cloneExprAST(t.e))
		default:
			acc = ast.NewSub(acc, cloneExprAST(t.e))
		}
	}
	return acc
}

// ittProductParts multiplies the factors with a positive exponent (numerator) and those with a negative
// exponent (denominator), each base raised to the magnitude of its exponent; either is nil when empty.
func ittProductParts(factors []ittFactor) (num, den ast.Expr) {
	pow := func(f ittFactor) ast.Expr {
		m := f.mult
		if m < 0 {
			m = -m
		}
		if m == 1 {
			return cloneExprAST(f.base)
		}
		return ast.NewPower(cloneExprAST(f.base), ast.NewNumberLiteral(big.NewRat(int64(m), 1)))
	}
	for _, f := range factors {
		switch {
		case f.mult > 0:
			if num == nil {
				num = pow(f)
			} else {
				num = ast.NewMul(num, pow(f))
			}
		case f.mult < 0:
			if den == nil {
				den = pow(f)
			} else {
				den = ast.NewMul(den, pow(f))
			}
		}
	}
	return num, den
}

// ittProduct is the quotient of ittProductParts; an empty numerator is 1.
func ittProduct(factors []ittFactor) ast.Expr {
	num, den := ittProductParts(factors)
	if num == nil {
		num = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if den == nil {
		return num
	}
	return ast.NewDiv(num, den)
}

// ittIsAffine reports whether theta depends on the variable and has a derivative that is a nonzero
// expression free of it (theta = beta*x + alpha with beta != 0, alpha free of x, on a connected domain).
func ittIsAffine(theta ast.Expr, variable string) bool {
	if theta == nil || !containsVariable(theta, variable) {
		return false
	}
	text, err := DifferentiateString(strings.TrimSpace(formatExpr(theta)), variable)
	if err != nil {
		return false
	}
	beta, err := parseStandaloneExpr(text)
	if err != nil || beta == nil || containsVariable(beta, variable) {
		return false
	}
	if c, isConst := extractNumericConstant(beta); isConst && c.Sign() == 0 {
		return false
	}
	return true
}

// ittMatchLinearTanOrCot reads base as A + B*T(theta), T = tan or cot (returned as fn), with A and B free
// of the variable and theta affine in it: every additive term is either free of the variable (part of A)
// or a product c*T(theta) with c free of the variable (part of B), all with the same function T and the
// same argument theta. A must be present.
func ittMatchLinearTanOrCot(base ast.Expr, variable string) (A, B, theta ast.Expr, fn string, ok bool) {
	var terms []ittSignedTerm
	ittAdditiveTerms(base, 1, &terms)
	var aTerms, bTerms []ittSignedTerm
	thetaText := ""
	for _, t := range terms {
		if !containsVariable(t.e, variable) {
			aTerms = append(aTerms, t)
			continue
		}
		var fs []ittFactor
		negate := false
		ittFlatten(t.e, 1, &negate, &fs)
		var coeff []ittFactor
		tanCount := 0
		for _, f := range fs {
			if call, isCall := f.base.(*ast.CallExpr); isCall && call.Callee != nil && len(call.Args) == 1 &&
				(strings.EqualFold(call.Callee.Name, "tan") || strings.EqualFold(call.Callee.Name, "cot")) {
				if f.mult != 1 {
					return nil, nil, nil, "", false
				}
				name := strings.ToLower(call.Callee.Name)
				if fn == "" {
					fn = name
				} else if fn != name {
					return nil, nil, nil, "", false
				}
				tanCount++
				arg := strings.TrimSpace(formatExpr(call.Args[0]))
				if thetaText == "" {
					thetaText = arg
					theta = cloneExprAST(call.Args[0])
				} else if arg != thetaText {
					return nil, nil, nil, "", false
				}
				continue
			}
			if containsVariable(f.base, variable) {
				return nil, nil, nil, "", false
			}
			coeff = append(coeff, f)
		}
		if tanCount != 1 {
			return nil, nil, nil, "", false
		}
		sign := t.sign
		if negate {
			sign = -sign
		}
		bTerms = append(bTerms, ittSignedTerm{e: ittProduct(coeff), sign: sign})
	}
	if len(aTerms) == 0 || len(bTerms) == 0 || theta == nil || !ittIsAffine(theta, variable) ||
		!containsVariable(theta, variable) {
		return nil, nil, nil, "", false
	}
	return ittSumOf(aTerms), ittSumOf(bTerms), theta, fn, true
}

// ittIsPolynomialInVar reports whether e is a polynomial in the variable with coefficients free of it
// (numbers, other symbols, the imaginary unit, + - * and nonnegative integer powers).
func ittIsPolynomialInVar(e ast.Expr, variable string) bool {
	if !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return n.Name == variable
	case *ast.UnaryExpr:
		return ittIsPolynomialInVar(n.Expr, variable)
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return ittIsPolynomialInVar(n.Left, variable) && ittIsPolynomialInVar(n.Right, variable)
		case ast.BinaryPow:
			k, ok := extractSimpleRationalLiteral(n.Right)
			return ok && k != nil && k.IsInt() && k.Sign() >= 0 && ittIsPolynomialInVar(n.Left, variable)
		}
	}
	return false
}

// ittCofactorIsPolynomial reports whether the cofactor factors multiply to a polynomial in the variable
// (every factor has a positive exponent and a polynomial base).
func ittCofactorIsPolynomial(factors []ittFactor, variable string) bool {
	for _, f := range factors {
		if !containsVariable(f.base, variable) {
			continue // a constant factor or divisor
		}
		if f.mult < 0 || !ittIsPolynomialInVar(f.base, variable) {
			return false
		}
	}
	return true
}

// ittImaginarySlope decides EXACTLY whether B = sigma*i*A for sigma = +1 or -1 (A, B constants free of
// the variable, over Q(params) with i the algebraic constant of minimal polynomial i^2+1), and that A is
// nonzero. ok is false when neither sign is certified, when A is not certified nonzero, or when the
// field machinery cannot decide.
func ittImaginarySlope(A, B ast.Expr, params []string, variable string) (sigma int, ok bool) {
	if !trigEulerIsRationalTree(A) || !trigEulerIsRationalTree(B) {
		return 0, false
	}
	zero := func(e ast.Expr) (isZero, decided bool) {
		builder := NewFieldBuilderWithParams(variable, params)
		rf, err := builder.Build(e)
		if err != nil || rf == nil {
			return false, false
		}
		cert := CertifyZeroInField(rf, builder.Field)
		switch cert.Status {
		case ZeroInFieldZero:
			return true, true
		case ZeroInFieldNonZero:
			return false, true
		}
		return false, false
	}
	if isZero, decided := zero(cloneExprAST(A)); !decided || isZero {
		return 0, false
	}
	imag := trigEulerImaginaryUnit
	// B - i*A and B + i*A.
	minus := ast.NewSub(cloneExprAST(B), ast.NewMul(imag(), cloneExprAST(A)))
	if isZero, decided := zero(minus); decided && isZero {
		return 1, true
	}
	plus := ast.NewAdd(cloneExprAST(B), ast.NewMul(imag(), cloneExprAST(A)))
	if isZero, decided := zero(plus); decided && isZero {
		return -1, true
	}
	return 0, false
}

// ittBinomial returns C(n, k).
func ittBinomial(n, k int) *big.Int {
	return new(big.Int).Binomial(int64(n), int64(k))
}

// ittTrigPiece builds R*T(2k*theta) for T = cos or sin as an AST: the cofactor R is the product of its
// numerator factors over the product of its denominator factors, and the trig call is multiplied into the
// numerator (so the text reads cos(2*e+2*f*x)/(c+d*x)^2 rather than a nested quotient).
func ittTrigPiece(cofactor []ittFactor, fn string, k int, theta ast.Expr) ast.Expr {
	call := ast.NewCall(fn, ast.NewMul(ast.NewNumberLiteral(big.NewRat(int64(2*k), 1)), cloneExprAST(theta)))
	num, den := ittProductParts(cofactor)
	if num == nil {
		num = call
	} else {
		num = ast.NewMul(num, call)
	}
	if den == nil {
		return num
	}
	return ast.NewDiv(num, den)
}

// tryIntegrateImaginaryTangentReciprocal integrates R(x) * (A + B*tan(theta))^(-n) with B = +-i*A by the
// linearization of the file comment, closing the pieces R*cos(2k theta), R*sin(2k theta) in terms of Si,
// Ci or the Fresnel integrals. (_, false) means "not handled", never a verdict about the integral.
func tryIntegrateImaginaryTangentReciprocal(expr ast.Expr, variable string, exactProof *bool) (string, bool) {
	if exactProof != nil {
		*exactProof = false
	}
	if expr == nil || variable == "" || !astMentionsImaginaryUnit(expr) || !containsTrigCall(expr) {
		return "", false
	}

	// Complex literals become explicit trees first, so that every text built below prints with the value
	// the integrand has (see ittExplicitComplex).
	expr = ittExplicitComplex(expr)

	// 1. Multiplicative skeleton: exactly one trig-bearing factor, with a negative integer power.
	var factors []ittFactor
	negate := false
	ittFlatten(expr, 1, &negate, &factors)
	tanIdx := -1
	for i, f := range factors {
		if containsTrigCall(f.base) {
			if tanIdx >= 0 {
				return "", false
			}
			tanIdx = i
		}
	}
	if tanIdx < 0 || factors[tanIdx].mult >= 0 {
		return "", false
	}
	n := -factors[tanIdx].mult
	if n > ittMaxPower {
		return "", false
	}
	var cofactor []ittFactor
	for i, f := range factors {
		if i != tanIdx {
			cofactor = append(cofactor, f)
		}
	}
	if ittCofactorIsPolynomial(cofactor, variable) {
		return "", false // elementary: the exact core's family (see the file comment)
	}

	// 2. The base is A + B*tan(theta) with B = sigma*i*A, decided exactly.
	A, B, theta, fn, ok := ittMatchLinearTanOrCot(factors[tanIdx].base, variable)
	if !ok {
		return "", false
	}
	isCot := fn == "cot"
	params := collectFreeParams(expr, variable)
	sigma, ok := ittImaginarySlope(A, B, params, variable)
	if !ok {
		return "", false
	}

	// 3. Integrate the pieces R*cos(2k theta), R*sin(2k theta), k = 0..n, with the full pipeline.
	inner := func(piece ast.Expr) (ast.Expr, bool, bool) {
		text := strings.TrimSpace(formatExpr(piece))
		outcome, err := integrateInnerOutcome(text, variable, params)
		if err != nil || outcome == nil || outcome.Status != IntegrationStatusSuccess {
			reportInnerEvidenceDecline("imaginary-tangent-reciprocal", "inner integration did not succeed", text)
			return nil, false, false
		}
		formatted := strings.TrimSpace(outcome.Formatted)
		if formatted == "" || isNonElementaryOutputString(formatted) || containsNonParserDisplayNotation(formatted) {
			reportInnerEvidenceDecline("imaginary-tangent-reciprocal", "inner integration produced no readable formula", text)
			return nil, false, false
		}
		parsed, perr := parseStandaloneExpr(formatted)
		if perr != nil || parsed == nil {
			reportInnerEvidenceDecline("imaginary-tangent-reciprocal", "inner answer did not parse", text)
			return nil, false, false
		}
		certified, _ := innerOutcomeEvidenceFor(text, variable, outcome)
		return parsed, certified, true
	}

	allCertified := true
	imagUnit := trigEulerImaginaryUnit
	// k = 0: the cofactor alone.
	var total ast.Expr
	{
		piece := ittProduct(cofactor)
		anti, certified, ok := inner(piece)
		if !ok {
			return "", false
		}
		allCertified = allCertified && certified
		total = anti
	}
	for k := 1; k <= n; k++ {
		cosAnti, c1, ok := inner(ittTrigPiece(cofactor, "cos", k, theta))
		if !ok {
			return "", false
		}
		sinAnti, c2, ok := inner(ittTrigPiece(cofactor, "sin", k, theta))
		if !ok {
			return "", false
		}
		allCertified = allCertified && c1 && c2
		// tan: C(n,k) * (cos piece - sigma*i*sin piece);
		// cot: (-1)^k * C(n,k) * (cos piece + sigma*i*sin piece) (see COTANGENT in the file comment).
		combo := ast.Expr(nil)
		if (sigma > 0) != isCot {
			combo = ast.NewSub(cosAnti, ast.NewMul(imagUnit(), sinAnti))
		} else {
			combo = ast.NewAdd(cosAnti, ast.NewMul(imagUnit(), sinAnti))
		}
		coefficient := new(big.Rat).SetInt(ittBinomial(n, k))
		if isCot && k%2 != 0 {
			coefficient.Neg(coefficient)
		}
		if coefficient.Cmp(big.NewRat(1, 1)) != 0 {
			combo = ast.NewMul(ast.NewNumberLiteral(coefficient), combo)
		}
		total = ast.NewAdd(total, combo)
	}

	// 4. Divide by (2A)^n (and restore the overall sign of the skeleton). A numeric A is folded.
	var denominator ast.Expr
	if c, isNumber := extractNumericConstant(A); isNumber && c.Sign() != 0 {
		twoA := new(big.Rat).Mul(big.NewRat(2, 1), c)
		denominator = ast.NewNumberLiteral(powRat(twoA, big.NewInt(int64(n))))
	} else {
		denominator = ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(A))
		if n != 1 {
			denominator = ast.NewPower(denominator, ast.NewNumberLiteral(big.NewRat(int64(n), 1)))
		}
	}
	result := ast.Expr(ast.NewDiv(total, denominator))
	if negate {
		result = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: result}
	}
	answer := strings.TrimSpace(formatExpr(result))
	if answer == "" || !ittSpecialFunctionCall.MatchString(answer) {
		reportInnerEvidenceDecline("imaginary-tangent-reciprocal", "assembled answer has no Si/Ci/Fresnel term", answer)
		return "", false
	}

	// 5. The final answer must be certified against the ORIGINAL integrand.
	integrand := strings.TrimSpace(formatExpr(expr))
	ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, variable)
	if !ver.Certifies() {
		reportInnerEvidenceDecline("imaginary-tangent-reciprocal",
			fmt.Sprintf("complex-AD verification of the final answer did not certify (%s)", describeVerificationState(ver)), answer)
		return "", false
	}
	if exactProof != nil {
		*exactProof = allCertified
	}
	return answer, true
}
