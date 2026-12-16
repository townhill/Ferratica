package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// In a relative algebraic extension P(u(x),y)=0 a differential which
// descends to H(u,y) du can be integrated on the ordinary curve P(u,y).
// Check the descent with y an indeterminate (no choice of branch). The
// image uses the normal RootOf validation and exact derivative check.
// A selector in x cannot be carried unchanged to u. General relative
// curves which still need x in their coefficients remain unsupported.
func rootOfPullback(input ast.Expr, variable string, opts *IntegrateOptions) (string, *VerificationResult) {
	var root *ast.CallExpr
	valid := true
	walkRootOfAST(input, func(c *ast.CallExpr) {
		if len(c.Args) != 2 || (root != nil && formatExpr(c) != formatExpr(root)) {
			valid = false
		}
		root = c
	})
	bound, ok := rootOfBoundSymbol(root)
	if !ok || !valid || bound == variable || !containsVariable(root.Args[0], variable) {
		return "", nil
	}
	u := chooseFreshAuxVar(input, "pullback")
	y := chooseFreshAuxVar(input, "branchvalue")
	abstract := ddReplace(input, formatExpr(root), &ast.Symbol{Name: y})
	if astHasRootOfCall(abstract) {
		return "", nil
	}
	for _, candidate := range rootOfCoordinates(root, variable, bound, u) {
		call, imageRoot := candidate.coordinate, candidate.image
		project := func(e ast.Expr) ast.Expr {
			e = ddReplace(e, formatExpr(root), imageRoot)
			return ddReplace(e, formatExpr(call), &ast.Symbol{Name: u})
		}
		if containsVariable(imageRoot, variable) || !rootOfDivisorsDefined(input, project, u, variable) {
			continue
		}
		if _, err := parseRootOfGenerator(imageRoot, u); err != nil {
			continue
		}

		// Cancel the differential factor in the original field, before
		// adjoining the curve. No use of an inverse log or exp is needed.
		builder := NewFieldBuilderWithParams(variable, append(append([]string{}, opts.Params...), y))
		builder.SetBranchSafeRadicals(true)
		coord, err := builder.Build(cloneExprAST(call))
		if err != nil {
			continue
		}
		top := builder.Field.GetTopExtension()
		if top == nil || (top.Type != ExtensionLog && top.Type != ExtensionExp) {
			continue
		}
		f, err := builder.Build(cloneExprAST(abstract))
		if err != nil || builder.Field.HasAlgebraicConstants() || fieldHasAlgebraicExtension(builder.Field) {
			continue
		}
		du := builder.Field.DerivOp.DerivRationalFunc(coord)
		if du == nil || du.IsZero() {
			continue
		}
		h := rootOfDescendQuotient(f.Div(du).Simplify(), coord, top.Var, u, y)
		if h == nil {
			continue
		}
		lifted, err := substituteInRational(h, map[string]*RationalFunc{u: coord})
		if err != nil || !lifted.Mul(du).Sub(f).Simplify().IsZero() {
			continue
		}
		raw, errs := parser.Parse(h.String())
		if len(errs) > 0 || raw == nil {
			continue
		}
		// Confirm the printed quotient before replacing its generators.
		read, err := NewFieldBuilderWithParams(u, []string{y}).Build(cloneExprAST(raw))
		if err != nil || !read.Sub(h).Simplify().IsZero() {
			continue
		}
		// Check the printed quotient again without identifying different
		// principal logarithms, even if the tower rewrote their arguments.
		if !rootOfPullbackIdentity(abstract, call, raw, variable, u, y, opts.Params) {
			continue
		}
		image := substituteSymbolAST(raw, y, imageRoot)
		if !astHasRootOfCall(image) {
			continue
		}
		inner := *opts
		inner.steps = nil
		out, err, handled := integrateRootOfRequest(formatExpr(image), u, &inner)
		if !handled || err != nil || out == nil || out.Semantics != IntegrationSemanticProvedElementary {
			continue
		}
		primitive, errs := parser.Parse(out.Formatted)
		if len(errs) != 0 || primitive == nil {
			continue
		}
		// Keep the user’s defining equation when the image solver
		// prints this generator, even for a distributed coefficient.
		primitive = ddReplace(primitive, formatExpr(imageRoot), root)
		answer := formatExpr(substituteSymbolAST(primitive, u, call))
		back, errs := parser.Parse(answer)
		if len(errs) != 0 || back == nil {
			continue
		}
		back = project(back)
		if containsVariable(back, variable) || !verifyRootOfAnswerExactly(image, formatExpr(back), u, opts.Params).Certifies() {
			continue
		}
		return answer, newVerified("Exact pullback: f = Du times the image in the original field, and the printed primitive differentiates to the image in the RootOf field for u = " + formatExpr(call))
	}
	return relativeRootOfPullback(abstract, root, variable, bound, u, y, opts)
}

// A rational identity in a free branch variable may cancel a denominator
// which vanishes on the curve. Check every original branch-dependent
// divisor in the image before cancellation, including bases of powers.
func rootOfDivisorsDefined(input ast.Expr, project func(ast.Expr) ast.Expr, u, variable string) bool {
	switch n := input.(type) {
	case *ast.BinaryExpr:
		if !rootOfDivisorsDefined(n.Left, project, u, variable) || !rootOfDivisorsDefined(n.Right, project, u, variable) {
			return false
		}
		var divisor ast.Expr
		switch n.Op {
		case ast.BinaryDiv:
			divisor = n.Right
		case ast.BinaryPow:
			divisor = n.Left
		}
		if divisor != nil && astHasRootOfCall(divisor) {
			image := project(divisor)
			if containsVariable(image, variable) {
				return false
			}
			b := NewFieldBuilderWithParams(u, nil)
			b.SetBranchSafeRadicals(true)
			r, err := b.Build(image)
			if err != nil || b.rootOfAlgebraicIsolationError() != nil {
				return false
			}
			r, err = ReduceRationalFuncModuloField(r, b.Field)
			return err == nil && r != nil && !r.Simplify().IsZero()
		}
	case *ast.UnaryExpr:
		return rootOfDivisorsDefined(n.Expr, project, u, variable)
	case *ast.CallExpr:
		if !isRootOfCall(n) {
			for _, arg := range n.Args {
				if !rootOfDivisorsDefined(arg, project, u, variable) {
					return false
				}
			}
		}
	}
	return true
}

type rootOfCoordinate struct {
	coordinate ast.Expr
	image      *ast.CallExpr
}

// A coefficient can be written either as a subtree or as several
// signed terms, e.g. P(y)-x-log(x). Gather all the latter before
// selecting the coordinate. The image polynomial is checked separately.
func rootOfCoordinates(root *ast.CallExpr, variable, bound, u string) []rootOfCoordinate {
	var out []rootOfCoordinate
	symbol := &ast.Symbol{Name: u}
	for _, c := range ddCandidates(root, variable) {
		if containsVariable(c, bound) {
			continue
		}
		im := ddReplace(root, formatExpr(c), symbol).(*ast.CallExpr)
		if !containsVariable(im, variable) {
			out = append(out, rootOfCoordinate{c, im})
		}
	}
	var coeff, rest []ast.Expr
	for _, term := range flattenSignedAddTerms(root.Args[0]) {
		if containsVariable(term, variable) {
			if containsVariable(term, bound) {
				return out
			}
			coeff = append(coeff, negateExprAST(term))
		} else {
			rest = append(rest, term)
		}
	}
	if len(coeff) > 1 {
		im := &ast.CallExpr{Callee: root.Callee, Args: []ast.Expr{ast.NewSub(sumTerms(rest), symbol), root.Args[1]}}
		out = append(out, rootOfCoordinate{sumTerms(coeff), im})
	}
	return out
}

// Write the coordinate as A(t)/B(t) over the lower tower. In the
// quotient by A(t)-u B(t), h=N/D belongs to Q(u,y) only if the
// remainders of N and D are proportional over Q(u,y). Recover that
// ratio and let the caller verify it by substitution in the source.
func rootOfDescendQuotient(h, coord *RationalFunc, t, u, y string) *RationalFunc {
	relation := coord.Num.Sub(NewPolyVar(u).Mul(coord.Den))
	p, err := PolyMVToPolyOverFieldSafe(relation, t)
	if err != nil || p == nil || p.Degree() < 1 {
		return nil
	}
	rem := func(f *PolyMV) *PolyOverField {
		v, err := PolyMVToPolyOverFieldSafe(f, t)
		if err != nil || v == nil {
			return nil
		}
		_, r, err := PolyDivide(v, p)
		if err != nil {
			return nil
		}
		return r
	}
	a, b := rem(h.Num), rem(h.Den)
	if a == nil || b == nil || a.IsZero() || b.IsZero() || a.Degree() != b.Degree() {
		return nil
	}
	q := a.LeadingCoeff().Div(b.LeadingCoeff()).Simplify()
	for _, v := range append(collectPolyVariables(q.Num), collectPolyVariables(q.Den)...) {
		if v != u && v != y {
			return nil
		}
	}
	return q
}

func rootOfPullbackIdentity(f, coord, q ast.Expr, variable, u, y string, params []string) bool {
	du, ok := signCarrierDerivative(coord, variable)
	if !ok || !signCarrierRadicalFree(f) || !signCarrierRadicalFree(coord) {
		return false
	}
	diff := ast.NewSub(f, ast.NewMul(du, substituteSymbolAST(q, u, coord)))
	opaque := newSignCarrierOpaque()
	raw := opaque.abstract(diff)
	names := append(append([]string{}, params...), y)
	for _, name := range opaque.params() {
		if containsVariable(diff, name) {
			return false
		}
		names = append(names, name)
	}
	builder := NewFieldBuilderWithParams(variable, names)
	builder.SetBranchSafeRadicals(true)
	r, err := builder.Build(raw)
	return err == nil && r != nil && r.Simplify().IsZero()
}

// relativeRootOfPullback handles a rational presentation of a relative
// curve P=A(x,y)+t B(x,y), with t a logarithmic or exponential monomial.
// Coprimality in Q(x)[y] makes the linear polynomial primitive in t,
// hence irreducible over Q(x,t) as a polynomial in y when deg_y P>0.
// Thus Q(x,t)[y]/P = Q(x,y) via t=R=-A/B, with y transcendental over
// Q(x). This change of generator preserves the derivation if
//
//	Dy = (Dt - ∂R/∂x)/(∂R/∂y).
//
// The rational integrator handles the image when f/Dy ∈ Q(y).
// The unselected branch is never replaced by a choice of algebraic root.
func relativeRootOfPullback(abstract ast.Expr, root *ast.CallExpr, x, bound, t, y string, opts *IntegrateOptions) (string, *VerificationResult) {
	calls := collectNonSqrtCalls(root.Args[0])
	if len(calls) == 0 || rootOfReservedBoundNames[bound] {
		return "", nil
	}
	call := calls[0]
	if call.Callee == nil || len(call.Args) != 1 {
		return "", nil
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "log" && name != "exp" {
		return "", nil
	}
	variable := func(v string) *RationalFunc { return NewRationalFunc(NewPolyVar(v), polyOne) }
	env := map[string]*RationalFunc{x: variable(x)}
	arg := relativeRootRat(call.Args[0], env, false)
	if arg == nil || arg.IsZero() {
		return "", nil
	}
	dt := formalDerivativeRationalFuncInVar(arg, x)
	if dt.IsZero() {
		return "", nil
	}
	// A log or exp of a nonconstant rational function is transcendental
	// over Q(x). Retain the call as a free symbol, without rewriting logs.
	replace := func(e ast.Expr) ast.Expr { return ddReplace(e, formatExpr(call), ast.NewVariable(t)) }
	env[t], env[bound] = variable(t), variable(y)
	poly := relativeRootRat(replace(root.Args[0]), env, true)
	if poly == nil {
		return "", nil
	}
	poly = poly.Simplify()
	if !poly.Den.IsOne() {
		return "", nil
	}
	P, err := PolyMVToPolyOverFieldSafe(poly.Num, t)
	if err != nil || P == nil || P.Degree() != 1 || P.Const == nil || P.Const.IsZero() {
		return "", nil
	}
	a, b := P.Const, P.LeadingCoeff()
	A, ea := PolyMVToPolyOverFieldSafe(a.Num, y)
	B, eb := PolyMVToPolyOverFieldSafe(b.Num, y)
	if ea != nil || eb != nil || A == nil || B == nil {
		return "", nil
	}
	gcd, err := PolyGCD(A, B)
	if err != nil || gcd == nil || gcd.IsZero() || gcd.Degree() != 0 {
		return "", nil
	}
	R := a.Neg().Div(b).Simplify()
	ry := formalDerivativeRationalFuncInVar(R, y)
	if ry.IsZero() {
		return "", nil
	}
	if name == "log" {
		dt = dt.Div(arg)
	} else {
		dt = dt.Mul(R)
	}
	dy := dt.Sub(formalDerivativeRationalFuncInVar(R, x)).Div(ry).Simplify()
	if dy.IsZero() {
		return "", nil
	}
	// Evaluate every original divisor on the graph before cancellation.
	delete(env, bound) // the binding is local to RootOf
	env[t], env[y] = R, variable(y)
	f := relativeRootRat(replace(abstract), env, false)
	if f == nil || f.IsZero() {
		return "", nil
	}
	q := f.Div(dy).Simplify()
	for _, v := range RationalFuncVariableNames(q) {
		if v != y {
			return "", nil
		}
	}
	if !q.Mul(dy).Sub(f).Simplify().IsZero() {
		return "", nil
	}
	num, en := PolyMVToPolyOverFieldSafe(q.Num, y)
	den, ed := PolyMVToPolyOverFieldSafe(q.Den, y)
	if en != nil || ed != nil || num == nil || den == nil {
		return "", nil
	}
	result, err := Integrate(num, den, NewDifferentialField(y), NoOpTracer{})
	if err != nil || result == nil || !result.IsElementary {
		return "", nil
	}
	image, errs := parser.Parse(FormatIntegrationResultWithMode(result, y, opts.DisplayMode))
	if len(errs) != 0 || image == nil || !containsVariable(image, y) {
		return "", nil
	}
	answer := formatExpr(substituteSymbolAST(image, y, root))
	read, errs := parser.Parse(answer)
	if len(errs) != 0 || read == nil {
		return "", nil
	}
	back := ddReplace(read, formatExpr(root), ast.NewVariable(y))
	if containsVariable(back, x) || astHasRootOfCall(back) {
		return "", nil
	}
	// Prove the derivative of the actual printed primitive on the graph.
	derivative, ok := signCarrierDerivative(back, y)
	if !ok {
		return "", nil
	}
	dq := relativeRootRat(derivative, map[string]*RationalFunc{y: variable(y)}, false)
	if dq == nil || !dq.Mul(dy).Sub(f).Simplify().IsZero() {
		return "", nil
	}
	return answer, newVerified("Exact relative RootOf pullback. Eliminated " + formatExpr(call) + " from the irreducible linear relation and checked the printed derivative by implicit differentiation.")
}

// Evaluate the rational syntax directly. In the defining polynomial
// only nonnegative powers and division by rational constants are legal.
// For the integrand a zero divisor is rejected even inside a product
// that would otherwise simplify to zero.
func relativeRootRat(e ast.Expr, env map[string]*RationalFunc, polynomialOnly bool) *RationalFunc {
	switch v := e.(type) {
	case *ast.NumberLiteral:
		return NewRationalConst(v.Value)
	case *ast.Symbol:
		return env[v.Name]
	case *ast.UnaryExpr:
		a := relativeRootRat(v.Expr, env, polynomialOnly)
		if a == nil {
			return nil
		}
		switch v.Op {
		case ast.UnaryMinus:
			return a.Neg()
		case ast.UnaryPlus:
			return a
		}
	case *ast.BinaryExpr:
		a := relativeRootRat(v.Left, env, polynomialOnly)
		if a == nil {
			return nil
		}
		if v.Op == ast.BinaryPow {
			exponent, sign := stripLeadingSign(v.Right)
			k, err := (rootOfPolyReader{}).readExponent(exponent)
			if err != nil || (sign < 0 && (polynomialOnly || a.IsZero())) {
				return nil
			}
			return rationalFuncPow(a, k*sign)
		}
		b := relativeRootRat(v.Right, env, polynomialOnly)
		if b == nil {
			return nil
		}
		switch v.Op {
		case ast.BinaryAdd:
			return a.Add(b)
		case ast.BinarySub:
			return a.Sub(b)
		case ast.BinaryMul:
			return a.Mul(b)
		case ast.BinaryDiv:
			if b.IsZero() || (polynomialOnly && !IsConstantRational(b)) {
				return nil
			}
			return a.Div(b)
		}
	}
	return nil
}
