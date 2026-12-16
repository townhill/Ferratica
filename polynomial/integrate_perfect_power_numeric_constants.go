package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxPerfectPowerRadicandDegree bounds the radicands perfectPowerOverNumericConstants reads. It is a cost guard
// (CLAUDE.md Sec 7) on arithmetic in K, which grows with the degree; a larger radicand is "not handled", never a verdict.
const maxPerfectPowerRadicandDegree = 24

// perfectPowerOverNumericConstants decides whether the polynomial r in the variable is c*Q^q over the field K of its
// numeric radical constants, and returns the monic Q: x^2+2*sqrt(2)*x+2 = (x+sqrt(2))^2 (Ferratica-g9bqr).
// constantTimesPerfectPower reads the same shape from the spelling alone, and the routes over Q(params)(x) treat sqrt(2)
// as an independent symbol, for which the radicand is no square.
//
// Q is unique: with R = c*(x^(q*m) + r_1*x^(q*m-1) + ...) and Q = x^m + q_1*x^(m-1) + ..., the coefficient of x^(q*m-k) in
// Q^q is q*q_k plus a polynomial in q_1, ..., q_{k-1}, and q != 0 in characteristic 0. So q_1, ..., q_m are read off in
// turn, and R is c*Q^q exactly when the remaining coefficients agree too, which is checked in K[x].
func perfectPowerOverNumericConstants(r ast.Expr, variable string, params []string, q int64) (ast.Expr, bool) {
	_, root, ok := perfectPowerWithScale(r, variable, params, q)
	return root, ok
}

// perfectPowerWithScale is perfectPowerOverNumericConstants with the constant c, the leading coefficient of r.
func perfectPowerWithScale(r ast.Expr, variable string, params []string, q int64) (scale, root ast.Expr, ok bool) {
	// The degree is read off the spelling, before any arithmetic in K.
	degree, ok := polynomialDegreeASTInVariable(withConstantsAsOne(r, variable), variable)
	if !ok || degree < 1 || degree > maxPerfectPowerRadicandDegree || q < 2 || q > int64(degree) {
		return nil, nil, false
	}
	for _, p := range params {
		if strings.EqualFold(p, "i") && containsImaginaryUnit(r) {
			return nil, nil, false // the parser and the builder read i as sqrt(-1), here it is a parameter
		}
	}
	fb := NewFieldBuilder(variable)
	fb.SetPromoteNumericRadicalsToConstantField(true)
	built, err := fb.Build(r)
	if err != nil || built == nil || len(fb.Field.Extensions) > 0 || !fb.Field.HasAlgebraicConstants() {
		return nil, nil, false
	}
	original := map[string]bool{variable: true}
	collectSymbolNames(r, original)
	for name := range original {
		if _, taken := fb.VarToExpr[name]; taken {
			return nil, nil, false // a symbol c1 of r, which the builder gave to a constant of r as well
		}
	}
	leading, monic, ok := monicPolynomialOverConstants(built, variable, fb.Field)
	if !ok || monic.Degree()%int(q) != 0 {
		return nil, nil, false
	}
	rootPolynomial, ok := monicPolynomialRoot(monic, int(q), fb.Field)
	if !ok {
		return nil, nil, false
	}
	printed := func(text string) ast.Expr {
		parsed, errs := parser.Parse(fb.FormatWithSubstitution(text))
		if len(errs) > 0 || parsed == nil {
			return nil
		}
		// A name the builder could not print back as a constant would be a free symbol of the image.
		names := map[string]bool{}
		collectSymbolNames(parsed, names)
		for name := range names {
			if !original[name] {
				return nil
			}
		}
		return parsed
	}
	if scale, root = printed(leading.String()), printed(rootPolynomial.String()); scale == nil || root == nil {
		return nil, nil, false
	}
	return scale, root, true
}

// withConstantsAsOne replaces the factors, terms and divisors of e that are free of the variable by 1, so that
// polynomialDegreeASTInVariable bounds the degree of x^2/sqrt(2)+x/3 too.
func withConstantsAsOne(e ast.Expr, variable string) ast.Expr {
	if !exprContainsSymbol(e, variable) {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: withConstantsAsOne(n.Expr, variable)}
	case *ast.BinaryExpr:
		switch {
		case n.Op == ast.BinaryPow:
			return &ast.BinaryExpr{Op: n.Op, Left: withConstantsAsOne(n.Left, variable), Right: n.Right}
		case n.Op == ast.BinaryDiv && !exprContainsSymbol(n.Right, variable):
			return withConstantsAsOne(n.Left, variable)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: withConstantsAsOne(n.Left, variable), Right: withConstantsAsOne(n.Right, variable)}
	}
	return e
}

// monicPolynomialOverConstants returns the leading coefficient of r, and r divided by it, when r is a nonconstant polynomial
// in the variable, its coefficients reduced modulo the constants of field.
func monicPolynomialOverConstants(r *RationalFunc, variable string, field *DifferentialField) (*RationalFunc, *PolyOverField, bool) {
	r, err := CancelRationalFuncModuloField(r, variable, field)
	if err != nil || r == nil || polyMVDependsOnVar(r.Den, variable) {
		return nil, nil, false
	}
	num, err := polyMVToPolyOverFieldInVar(r.Num, variable)
	if err != nil || num == nil {
		return nil, nil, false
	}
	if num, err = CanonicalizePolyOverFieldInConstantField(num, field); err != nil || num.Degree() < 1 {
		return nil, nil, false
	}
	inverse, err := num.LeadingCoeff().InvSafe()
	if err != nil {
		return nil, nil, false
	}
	leading, err := ReduceRationalFuncModuloField(num.LeadingCoeff().Div(NewRationalFunc(r.Den, polyOne)), field)
	if err != nil || leading == nil {
		return nil, nil, false
	}
	monic, err := CanonicalizePolyOverFieldInConstantField(num.Mul(NewPolyOverFieldConst(inverse)), field)
	return leading, monic, err == nil && monic != nil
}

// monicPolynomialRoot returns the monic Q with p = Q^q in K[x], p monic of a degree divisible by q.
func monicPolynomialRoot(p *PolyOverField, q int, field *DifferentialField) (*PolyOverField, bool) {
	m := p.Degree() / q
	root := NewPolyOverFieldMonomial(p.Var, NewRationalOne(), m)
	for k := 1; k <= m+1; k++ {
		power, err := polyPowerOverConstants(root, q, field)
		if err != nil {
			return nil, false
		}
		rest, err := CanonicalizePolyOverFieldInConstantField(p.Sub(power), field)
		if err != nil {
			return nil, false
		}
		if rest.IsZero() {
			return root, true
		}
		// The rest has degree q*m-k at most; q_k is its coefficient there divided by q.
		step := rest.Degree() - (q-1)*m
		if step < 0 || rest.Degree() > q*m-k {
			return nil, false
		}
		coefficient := rest.LeadingCoeff().Mul(NewRationalConst(big.NewRat(1, int64(q))))
		root = root.Add(NewPolyOverFieldMonomial(p.Var, coefficient, step))
	}
	return nil, false
}

// polyPowerOverConstants is p^n with the coefficients reduced modulo the constants of field after every product.
func polyPowerOverConstants(p *PolyOverField, n int, field *DifferentialField) (*PolyOverField, error) {
	power := p
	for i := 1; i < n; i++ {
		var err error
		if power, err = CanonicalizePolyOverFieldInConstantField(power.Mul(p), field); err != nil {
			return nil, err
		}
	}
	return power, nil
}
