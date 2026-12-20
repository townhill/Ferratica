package polynomial

// Certificates that a reduced element of the builder's constant field is a nonzero number
// (Ferratica-pidcf). See laurent_exact_constants_pidcf.go.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// laurentConstantModel classifies the generators that occur in one element.
type laurentConstantModel struct {
	// quadratic lists the rational d of the generators sqrt(d) (d = -1 for i).
	quadratic []*big.Rat
	// radicalIndex, radicand: one generator y with y^n = a, n > 2.
	radicalIndex int
	radicand     *big.Rat
	// transcendental counts the generators that are known transcendental numbers.
	transcendental int
	// parametric counts the generators that are transcendental or quadratic FUNCTIONS of the free
	// symbols: exp(a), log(a), tan(a/2), sqrt(a).
	parametric int
}

// laurentCertifiedNonzero reports whether the formally nonzero element r, reduced over the
// builder's field, is certainly a nonzero number for generic values of the free symbols. It is
// certified when r lies in Q(parameters)(t)(alpha_1, ..., alpha_k) with
//
//   - at most one transcendental number t: pi, e, or exp, log, sin, cos, tan of a rational where
//     Lindemann's theorem applies (two such numbers need not be independent), and either
//   - square roots alpha_j = sqrt(d_j) of rationals (i is sqrt(-1)) whose d_j are independent in
//     Q*/Q*^2. By Kummer theory (Lang, Algebra, VI Thm 8.1, with m = 2 and mu_2 in Q) the field
//     then has degree 2^k, so the reduced monomials are a basis; or
//   - one radical alpha with alpha^n = a, a rational, and X^n - a irreducible (Lang VI Thm 9.1).
//
// Adjoining transcendentals to Q does not change either degree. Besides these, r may contain one
// generator that is a function of the free symbols and is not algebraic over the others: exp, log,
// sin, cos or tan of a non-constant rational function of them, or sqrt(R) with R a rational
// function of odd degree in some symbol (so that c*R is a square for no constant c).
//
// Anything else is uncertified, which is not a claim that r vanishes.
func laurentCertifiedNonzero(r *RationalFunc, builder *FieldBuilder) bool {
	if r == nil || r.IsZero() {
		return false
	}
	if q, ok := rationalFuncAsRat(r); ok {
		return q.Sign() != 0
	}
	return laurentPolyCertifiedNonzero(r.Num, builder) && laurentPolyCertifiedNonzero(r.Den, builder)
}

func laurentPolyCertifiedNonzero(p *PolyMV, builder *FieldBuilder) bool {
	if p == nil || p.IsZero() {
		return false
	}
	model := &laurentConstantModel{}
	for _, name := range collectPolyVariables(p) {
		if !model.addGenerator(p, name, builder) {
			return false
		}
	}
	if model.transcendental > 1 || model.parametric > 1 {
		return false
	}
	if model.radicalIndex > 0 {
		return len(model.quadratic) == 0 && pureRadicalIsIrreducible(model.radicalIndex, model.radicand)
	}
	return squareClassesIndependent(model.quadratic)
}

// addGenerator classifies the generator name of p. It fails on a generator whose relation to the
// others is not known, and on an algebraic generator in which p is not reduced.
func (m *laurentConstantModel) addGenerator(p *PolyMV, name string, builder *FieldBuilder) bool {
	if builder == nil || builder.Field == nil {
		return false
	}
	if name == builder.baseVar {
		return false
	}
	if name == builder.imagVar {
		m.quadratic = append(m.quadratic, big.NewRat(-1, 1))
		return polyReducedInGenerator(p, name, 2)
	}
	for _, ext := range builder.Field.Extensions {
		if ext == nil || ext.Var != name || ext.Type != ExtensionAlgebraic {
			continue // a transcendental generator is classified by its expression below
		}
		if parametricSquareRoot(ext, builder) && polyReducedInGenerator(p, name, 2) {
			m.parametric++
			return true
		}
		n, a, ok := pureRadicalRelation(ext)
		if !ok || !polyReducedInGenerator(p, name, n) {
			return false
		}
		if n == 2 {
			m.quadratic = append(m.quadratic, a)
			return true
		}
		if m.radicalIndex > 0 {
			return false
		}
		m.radicalIndex, m.radicand = n, a
		return true
	}
	info, known := builder.VarToExpr[name]
	if !known {
		// Otherwise a free symbol of the request, unless the field holds it as a generator.
		return !builder.Field.Contains(name) && !fieldHasAlgebraicConstantNamed(builder.Field, name)
	}
	if knownTranscendentalConstant(info) {
		m.transcendental++
		return true
	}
	if transcendentalFunctionOfSymbols(info, builder) {
		m.parametric++
		return true
	}
	return false
}

// isFreeSymbolOfBuilder reports whether name is a symbol of the request that the builder holds as
// an indeterminate: not the variable, not a generator, not pi, e or i.
func isFreeSymbolOfBuilder(name string, builder *FieldBuilder) bool {
	if name == "" || name == builder.baseVar || name == builder.imagVar || readsAsConstant(name) {
		return false
	}
	if _, generator := builder.VarToExpr[name]; generator {
		return false
	}
	return !builder.Field.Contains(name) && !fieldHasAlgebraicConstantNamed(builder.Field, name)
}

// transcendentalFunctionOfSymbols recognises exp, log, sin, cos and tan of a rational function
// that contains a free symbol: such a function is transcendental over the field of rational
// functions of the symbols.
func transcendentalFunctionOfSymbols(info ExtensionInfo, builder *FieldBuilder) bool {
	switch strings.ToLower(strings.TrimSpace(info.FuncName)) {
	case "exp", "log", "ln", "sin", "cos", "tan":
	default:
		return false
	}
	parsed, err := parseStandaloneExpr(strings.TrimSpace(info.ArgStr))
	if err != nil {
		return false
	}
	rational, hasFree := true, false
	mapExprAST(parsed, func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.CallExpr:
			rational = false
		case *ast.Symbol:
			if n != nil && isFreeSymbolOfBuilder(n.Name, builder) {
				hasFree = true
			}
		}
		return x
	})
	return rational && hasFree
}

// parametricSquareRoot recognises an extension y^2 = R with R a rational function of the free
// symbols that has odd degree in one of them, in its numerator or in its denominator.
func parametricSquareRoot(ext *Extension, builder *FieldBuilder) bool {
	if ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return false
	}
	coeffs, degree := seriesPolyCoeffMap(ext.MinimalPoly)
	if degree != 2 || len(coeffs) != 2 {
		return false
	}
	lead, okLead := rationalFuncAsRat(seriesCoeffAt(coeffs, 2))
	radicand := seriesCoeffAt(coeffs, 0).Simplify()
	if !okLead || lead.Sign() == 0 || radicand.IsZero() {
		return false
	}
	odd := false
	for _, part := range []*PolyMV{radicand.Num, radicand.Den} {
		for _, name := range collectPolyVariables(part) {
			if !isFreeSymbolOfBuilder(name, builder) {
				return false
			}
			if asPoly, err := polyMVToPolyOverFieldByVar(part, name); err == nil && asPoly != nil && asPoly.Degree()%2 == 1 {
				odd = true
			}
		}
	}
	return odd
}

// polyReducedInGenerator reports whether p has degree below n in the generator.
func polyReducedInGenerator(p *PolyMV, name string, n int) bool {
	asPoly, err := polyMVToPolyOverFieldByVar(p, name)
	return err == nil && asPoly != nil && asPoly.Degree() < n
}

// pureRadicalRelation reads the minimal polynomial y^n - a (a a nonzero rational) of an algebraic
// extension.
func pureRadicalRelation(ext *Extension) (int, *big.Rat, bool) {
	if ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return 0, nil, false
	}
	coeffs, degree := seriesPolyCoeffMap(ext.MinimalPoly)
	if degree < 2 || len(coeffs) != 2 {
		return 0, nil, false
	}
	lead, okLead := rationalFuncAsRat(seriesCoeffAt(coeffs, degree))
	constant, okConst := rationalFuncAsRat(seriesCoeffAt(coeffs, 0))
	if !okLead || !okConst || lead.Sign() == 0 || constant.Sign() == 0 {
		return 0, nil, false
	}
	a := new(big.Rat).Quo(constant, lead)
	return degree, a.Neg(a), true
}

// knownTranscendentalConstant recognises pi, e, and exp(q), log(q), sin(q), cos(q), tan(q) at a
// rational q where the value is transcendental by Lindemann's theorem (q != 0; for log, q > 0 and
// q != 1).
func knownTranscendentalConstant(info ExtensionInfo) bool {
	name := strings.ToLower(strings.TrimSpace(info.FuncName))
	arg := strings.TrimSpace(info.ArgStr)
	if name == "const" {
		return arg == "pi" || arg == "e"
	}
	parsed, err := parseStandaloneExpr(arg)
	if err != nil {
		return false
	}
	q, ok := evalNumericRationalConstant(parsed)
	if !ok || q.Sign() == 0 {
		return false
	}
	switch name {
	case "exp", "sin", "cos", "tan":
		return true
	case "log", "ln":
		return q.Sign() > 0 && q.Cmp(big.NewRat(1, 1)) != 0
	}
	return false
}

// squareClassesIndependent reports whether the nonzero rationals ds are independent in Q*/Q*^2,
// that is, whether no product of a nonempty subset is a square. Each class is the vector of its
// sign and of the primes dividing it to an odd power; the test is the rank over F_2.
func squareClassesIndependent(ds []*big.Rat) bool {
	var basis []squareClassRow
	for _, d := range ds {
		vector, ok := squareClassVector(d)
		if !ok {
			return false
		}
		for _, row := range basis {
			if vector[row.pivot] {
				squareClassXor(vector, row.vector)
			}
		}
		if len(vector) == 0 {
			return false
		}
		// Keep the basis reduced: the new pivot occurs in no other row.
		pivot := squareClassPivot(vector)
		for _, row := range basis {
			if row.vector[pivot] {
				squareClassXor(row.vector, vector)
			}
		}
		basis = append(basis, squareClassRow{pivot: pivot, vector: vector})
	}
	return true
}

// squareClassRow is a row of the reduced echelon basis; its pivot occurs in no other row.
type squareClassRow struct {
	pivot  string
	vector map[string]bool
}

const squareClassSignKey = "-1"

// squareClassVector is the class of d in Q*/Q*^2: its sign and the primes dividing it to an odd
// power.
func squareClassVector(d *big.Rat) (map[string]bool, bool) {
	if d == nil || d.Sign() == 0 {
		return nil, false
	}
	product := new(big.Int).Mul(new(big.Int).Abs(d.Num()), d.Denom())
	_, primes, ok := squarefreeSplit(product)
	if !ok {
		return nil, false
	}
	vector := map[string]bool{}
	if d.Sign() < 0 {
		vector[squareClassSignKey] = true
	}
	for _, p := range primes {
		vector[p.String()] = true
	}
	return vector, true
}

// squareClassXor adds src to dst over F_2.
func squareClassXor(dst, src map[string]bool) {
	for key := range src {
		if dst[key] {
			delete(dst, key)
		} else {
			dst[key] = true
		}
	}
}

func squareClassPivot(v map[string]bool) string {
	pivot, first := "", true
	for key := range v {
		if first || key < pivot {
			pivot, first = key, false
		}
	}
	return pivot
}

// pureRadicalIsIrreducible is Capelli's criterion (Lang, Algebra, VI Thm 9.1): X^n - a is
// irreducible over Q when a is not a p-th power for any prime p dividing n and, if 4 divides n,
// a is not -4 times a fourth power.
func pureRadicalIsIrreducible(n int, a *big.Rat) bool {
	if n < 2 || a == nil || a.Sign() == 0 {
		return false
	}
	rest := n
	for p := 2; p <= rest; p++ {
		if rest%p != 0 {
			continue
		}
		for rest%p == 0 {
			rest /= p
		}
		if _, isPower := rationalExactRoot(a, p); isPower {
			return false
		}
	}
	if n%4 == 0 {
		quarter := new(big.Rat).Quo(new(big.Rat).Neg(a), big.NewRat(4, 1))
		if _, isPower := rationalExactRoot(quarter, 4); isPower {
			return false
		}
	}
	return true
}

// rationalExactRoot returns a rational r with r^p = a when one exists.
func rationalExactRoot(a *big.Rat, p int) (*big.Rat, bool) {
	if a.Sign() < 0 && p%2 == 0 {
		return nil, false
	}
	num, okNum := integerExactRoot(new(big.Int).Abs(a.Num()), p)
	den, okDen := integerExactRoot(a.Denom(), p)
	if !okNum || !okDen {
		return nil, false
	}
	root := new(big.Rat).SetFrac(num, den)
	if a.Sign() < 0 {
		root.Neg(root)
	}
	return root, true
}

// integerExactRoot returns the p-th root of n >= 0 when n is a perfect p-th power, by bisection.
func integerExactRoot(n *big.Int, p int) (*big.Int, bool) {
	if n.Sign() == 0 {
		return new(big.Int), true
	}
	exponent := big.NewInt(int64(p))
	low := big.NewInt(1)
	high := new(big.Int).Lsh(big.NewInt(1), uint(n.BitLen()/p+1))
	for low.Cmp(high) <= 0 {
		mid := new(big.Int).Rsh(new(big.Int).Add(low, high), 1)
		switch new(big.Int).Exp(mid, exponent, nil).Cmp(n) {
		case 0:
			return mid, true
		case -1:
			low = mid.Add(mid, big.NewInt(1))
		default:
			high = mid.Sub(mid, big.NewInt(1))
		}
	}
	return nil, false
}

func fieldHasAlgebraicConstantNamed(field *DifferentialField, name string) bool {
	if field == nil || field.ConstField == nil {
		return false
	}
	for _, ac := range field.ConstField.AlgebraicConstants {
		if ac != nil && algebraicConstantVariable(ac) == name {
			return true
		}
	}
	return false
}
