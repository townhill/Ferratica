package polynomial

// Radicals of elements of the numeric constant field, such as sqrt(2+sqrt(2)) (Ferratica-g9bqr).
//
// The "algebraic numbers" of an integrand belong to the coefficient field K over which the residues are computed (Trager
// Ch. 5, printed p.276), and sqrt(2+sqrt(2)) is one. The builder adjoined roots of rational numbers to K and left a root of
// any other element of K in the function-field tower, where a constant generator is read as a function: the residues of
// 1/((x-sqrt(2+sqrt(2)))*(x-1)) then looked non-constant.
//
// K must stay a field, so the positive real root r^(1/q) of a positive r in K is adjoined as c with c^q = r only when
// Y^q - r is PROVED irreducible over K. K is real and r > 0, so r is not in -4*K^4, and by Capelli's theorem (Lang, Algebra,
// Ch. VI Sec. 9 Thm 9.1, p.297) Y^q - r is irreducible unless r is a p-th power in K for a prime p dividing q. Such a root
// s = r^(1/p) is taken out first: r^(1/q) = s^(1/(q/p)) for positive real numbers (2^(1/4) = sqrt(c) beside c = sqrt(2)).
//
// For a prime p, f(Y) = Y^p - r is irreducible over K or has a root in K (same theorem), and the norm decides which.
// N = N_{K/Q} is multiplicative and transitive in towers (Ch. VI Sec. 5 Thm 5.1, p.285), so a factorization f = g*h over K
// gives N(f) = N(g)*N(h) over Q, and an irreducible N(f(Y - theta)), theta in K, proves f irreducible. A root found in K
// (sqrt(3+2*sqrt(2)) = 1+sqrt(2)) is checked exactly, s^p = r in K. Anything else declines and keeps the old behaviour.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

const (
	// maxNumericRadicalNormDegree bounds deg N(f) = q*[K:Q]. Cost guard (CLAUDE.md Sec. 7 override): above it the radical
	// stays in the function-field tower as before. A complete version has no bound.
	maxNumericRadicalNormDegree = 32
	// numericRadicalShifts bounds the shifts theta that are tried. Each f has only finitely many for which N(f(Y - theta))
	// is not squarefree; running out of them is a decline.
	numericRadicalShifts = 9
	// numericSignBits: a real number has a certain sign when it exceeds 2^-numericSignBits times its largest term, a margin
	// far above the 256-bit rounding error. A radicand that cancels further, such as (665857-470832*sqrt(2))^2 written out,
	// keeps the old behaviour.
	numericSignBits = 40
	// numericRadicalVar is the variable Y of f.
	numericRadicalVar = "numradY"
)

// numericConstant is a real algebraic constant c with its monic minimal polynomial over Q and the constants before it.
type numericConstant struct {
	name    string
	minPoly *PolyOverField
}

// numericConstantTower lists the algebraic constants of the field without the imaginary unit, and [K:Q]. ok is false when
// one of them is not real, or is not given by a polynomial over Q and the constants before it, because it contains a
// parameter or i.
//
// Leaving i out is sound: for K real and r > 0 in K, a p-th power in K(i) is one in K. If r = s^p, then t = s*conj(s) > 0 is
// in K and r^2 = t^p. For p = 2 that gives r = t, and s^2 = r > 0 makes s real. For p = 2*m+1 it gives r = (r/t^m)^p. An
// element -4*k^4 = (2*i*k^2)^2 of K(i) is a square, so it adds no case.
func (fb *FieldBuilder) numericConstantTower() (tower []numericConstant, degree int, ok bool) {
	degree = 1
	if fb.Field == nil || fb.Field.ConstField == nil {
		return nil, degree, true
	}
	known := map[string]bool{}
	for _, ac := range fb.Field.ConstField.AlgebraicConstants {
		name := algebraicConstantVariable(ac)
		if name == "" {
			return nil, 0, false
		}
		if name == fb.imagVar {
			continue
		}
		for _, v := range collectPolyVariables(ac.MinimalPoly) {
			if v != name && !known[v] {
				return nil, 0, false
			}
		}
		minPoly, err := polyMVToPolyOverFieldByVar(ac.MinimalPoly, name)
		if err != nil || minPoly.Degree() < 1 || minPoly.LeadingCoeff() == nil || !minPoly.LeadingCoeff().IsOne() {
			return nil, 0, false
		}
		if fb.numericConstantSign(NewRationalFunc(NewPolyVar(name), polyOne)) == 0 {
			return nil, 0, false
		}
		known[name] = true
		tower = append(tower, numericConstant{name, minPoly})
		degree *= minPoly.Degree()
		if degree > maxNumericRadicalNormDegree {
			return nil, 0, false
		}
	}
	return tower, degree, true
}

// numericRadicalPower is base^(p/q) for a positive base in the numeric constant field, as a power of one root.
func (fb *FieldBuilder) numericRadicalPower(base *RationalFunc, p, q int) (*RationalFunc, bool, error) {
	root, ok, err := fb.numericRadicalConstant(base, q)
	if err != nil || !ok {
		return nil, false, err
	}
	power, err := rationalFuncPowInt(root, p)
	if err != nil {
		return nil, false, fmt.Errorf("numeric radical power: %w", err)
	}
	if power, err = reduceRationalFuncModuloConstants(power, fb.Field); err != nil {
		return nil, false, fmt.Errorf("numeric radical power: %w", err)
	}
	return power, true, nil
}

// numericRadicalConstant is the positive real root r^(1/q) of a positive element r of the numeric constant field. ok is
// false when r is not one, when nothing is proved, and when the older code adjoins the root correctly: the first root of K,
// a root it has adjoined before, and a square root of a rational number over a K generated by such square roots.
func (fb *FieldBuilder) numericRadicalConstant(radicand *RationalFunc, q int) (*RationalFunc, bool, error) {
	if !fb.promoteNumericRadicalsToConstantField || q < 2 || radicand == nil || radicand.IsZero() {
		return nil, false, nil
	}
	tower, degree, ok := fb.numericConstantTower()
	if !ok || !numericTowerContains(tower, radicand) || fb.olderCodeAdjoinsRoot(radicand, q, tower) {
		return nil, false, nil
	}
	radicand, err := CanonicalizeRationalFuncInConstantField(radicand, fb.Field)
	if err != nil || radicand == nil || !radicand.Den.IsConstant() {
		return nil, false, nil // an inversion that fails leaves the radical where it was
	}
	key := fb.semanticFuncKey(fmt.Sprintf("numericroot%d", q), radicand)
	if cached, ok := fb.getCachedExprResult(key); ok {
		return cached, true, nil
	}
	if fb.numericConstantSign(radicand) <= 0 {
		return nil, false, nil
	}
	inner, rest, ok := fb.extractNumericRoots(radicand, q, tower, degree)
	if !ok {
		return nil, false, nil
	}
	root := inner
	if rest > 1 {
		if root, err = fb.adjoinNumericRadical(inner, rest, tower); err != nil {
			return nil, false, err
		}
	}
	fb.setCachedExprResult(key, root)
	return root, true, nil
}

// extractNumericRoots writes r^(1/q) = inner^(1/rest), inner positive in K, with Y^rest - inner irreducible over K.
func (fb *FieldBuilder) extractNumericRoots(r *RationalFunc, q int, tower []numericConstant, degree int) (inner *RationalFunc, rest int, ok bool) {
	inner, rest = r, q
	for p := 2; p <= rest; p++ {
		for rest%p == 0 {
			if p*degree > maxNumericRadicalNormDegree {
				return nil, 0, false
			}
			root, irreducible := fb.numericRadicalRootInField(inner, p, tower, degree)
			if root == nil && !irreducible {
				return nil, 0, false
			}
			if irreducible {
				break
			}
			inner, rest = root, rest/p
		}
	}
	return inner, rest, true
}

// olderCodeAdjoinsRoot reports whether ensureSqrtOfRational and promoteNumericRootConstant keep K a field for r^(1/q).
func (fb *FieldBuilder) olderCodeAdjoinsRoot(r *RationalFunc, q int, tower []numericConstant) bool {
	value, rational := rationalFuncAsRat(r)
	if !rational {
		return false
	}
	if _, found := fb.findNumericRootConstant(value, q); found {
		return true
	}
	return q == 2 && numericTowerHasSquareRootsOnly(tower) || len(tower) == 0 && big.NewInt(int64(q)).ProbablyPrime(0)
}

func numericTowerContains(tower []numericConstant, r *RationalFunc) bool {
	names := make(map[string]bool, len(tower))
	for _, c := range tower {
		names[c.name] = true
	}
	for _, v := range collectRationalFuncVariables(r) {
		if v != "" && !names[v] {
			return false
		}
	}
	return true
}

// numericTowerHasSquareRootsOnly reports whether every constant is c^2 = rational.
func numericTowerHasSquareRootsOnly(tower []numericConstant) bool {
	for _, c := range tower {
		if c.minPoly.Degree() != 2 || c.minPoly.Head == nil || c.minPoly.Head.Next != nil {
			return false
		}
		if _, rational := rationalFuncAsRat(c.minPoly.Const); !rational {
			return false
		}
	}
	return true
}

// numericConstantSign is the sign of a nonzero real element of the numeric constant field at 256 bits, and 0 when the value
// is too small against its terms to have a certain one.
func (fb *FieldBuilder) numericConstantSign(r *RationalFunc) (sign int) {
	defer func() {
		if recover() != nil { // big.Float panics on Inf - Inf and 0*Inf
			sign = 0
		}
	}()
	expr, ok := fb.rationalFuncAST(r)
	if !ok {
		return 0
	}
	env, ok := newRsBigEnv(nil)
	if !ok {
		return 0
	}
	env.extended = true
	value, ok := env.evalTop(expr)
	if !ok {
		return 0
	}
	scale, ok := afScaleOf(env, expr)
	if !ok || scale.high == nil {
		return 0
	}
	margin := rsBFloat().SetMantExp(scale.high, -numericSignBits)
	if rsBFloat().Abs(value.v.im).Cmp(margin) > 0 || rsBFloat().Abs(value.v.re).Cmp(margin) <= 0 {
		return 0
	}
	return value.v.re.Sign()
}

// numericRadicalRootInField decides f = Y^q - r over K, q prime: irreducible, or the positive root of f in K, or not decided
// (nil, false).
func (fb *FieldBuilder) numericRadicalRootInField(r *RationalFunc, q int, tower []numericConstant, degree int) (root *RationalFunc, irreducible bool) {
	for try := 0; try < numericRadicalShifts; try++ {
		shift := numericRadicalShift(tower, int64((try+1)/2)*int64(1-2*(try%2)))
		y := NewRationalFunc(NewPolyVar(numericRadicalVar), polyOne)
		f, err := rationalFuncPowInt(y.Sub(shift), q)
		if err != nil {
			return nil, false
		}
		f = f.Sub(r)
		norm, ok := numericTowerNorm(f, tower)
		if !ok || norm.Degree() != q*degree || !isSquarefreeOverQ(norm) {
			continue
		}
		factors, certified, err := FactorUnivariateQCertified(norm)
		if err != nil || !certified {
			continue
		}
		if factorsAreOneOfFullDegree(factors, norm.Degree()) {
			return nil, true
		}
		return fb.numericRadicalRootFromFactors(f, r, shift, q, degree, factors), false
	}
	return nil, false
}

// numericRadicalShift is theta = sum of s^i*c_i.
func numericRadicalShift(tower []numericConstant, s int64) *RationalFunc {
	theta, weight := NewRationalZero(), big.NewRat(1, 1)
	for _, c := range tower {
		weight = new(big.Rat).Mul(weight, big.NewRat(s, 1))
		theta = theta.Add(NewRationalConst(weight).Mul(NewRationalFunc(NewPolyVar(c.name), polyOne)))
	}
	return theta
}

// numericTowerNorm is the norm to Q[Y] of a polynomial in Y over K, one resultant per constant from the top of the tower.
func numericTowerNorm(f *RationalFunc, tower []numericConstant) (*PolyOverField, bool) {
	norm := f
	for i := len(tower) - 1; i >= 0; i-- {
		c := tower[i]
		if !norm.Den.IsConstant() {
			return nil, false
		}
		inC, err := polyMVToPolyOverFieldByVar(norm.Num, c.name)
		if err != nil {
			return nil, false
		}
		if inC.Degree() <= 0 {
			if norm, err = rationalFuncPowInt(norm, c.minPoly.Degree()); err != nil {
				return nil, false
			}
			continue
		}
		res, err := Resultant(c.minPoly, inC)
		if err != nil || res == nil || res.Degree() > 0 || res.Const == nil {
			return nil, false
		}
		norm = res.Const
	}
	if !norm.Den.IsConstant() {
		return nil, false
	}
	out, err := polyMVToPolyOverFieldByVar(norm.Num, numericRadicalVar)
	return out, err == nil && !out.IsZero()
}

// numericRadicalRootFromFactors looks for the positive root of Y^q = r among the linear factors of the shifted f over K. A
// linear factor of f has a norm of degree [K:Q], so only such factors of the norm can give one.
func (fb *FieldBuilder) numericRadicalRootFromFactors(f, r, shift *RationalFunc, q, degree int, factors []*PolyOverField) *RationalFunc {
	shifted, err := polyMVToPolyOverFieldByVar(f.Num, numericRadicalVar)
	if err != nil {
		return nil
	}
	for _, g := range factors {
		if g == nil || g.Degree() != degree {
			continue
		}
		linear, err := PolyGCDModuloField(shifted, g, fb.Field)
		if err != nil || linear == nil || linear.Degree() != 1 {
			continue
		}
		constant := linear.Const
		if constant == nil {
			constant = NewRationalZero()
		}
		root := constant.Div(linear.LeadingCoeff()).Neg().Sub(shift)
		if root, err = CanonicalizeRationalFuncInConstantField(root, fb.Field); err != nil || root == nil || root.IsZero() {
			continue
		}
		power, err := rationalFuncPowInt(root, q)
		if err != nil || !IsZeroInField(power.Sub(r), fb.Field) {
			continue
		}
		switch sign := fb.numericConstantSign(root); {
		case sign > 0:
			return root
		case sign < 0 && q%2 == 0:
			return root.Neg()
		}
	}
	return nil
}

// adjoinNumericRadical adds c with c^q = r to the constant field. The caller has proved Y^q - r irreducible over it.
func (fb *FieldBuilder) adjoinNumericRadical(r *RationalFunc, q int, tower []numericConstant) (*RationalFunc, error) {
	if value, rational := rationalFuncAsRat(r); rational {
		if q == 2 && numericTowerHasSquareRootsOnly(tower) {
			return fb.ensureSqrtOfRational(r, "")
		}
		if q > 2 {
			if root, ok, err := fb.promoteNumericRootConstant(value, 1, q); err != nil || ok {
				return root, err
			}
		}
	}
	name := fb.NextVarName("c")
	for name == fb.baseVar || fb.Field.Contains(name) || fb.Field.GetAlgebraicConstant(name) != nil {
		name = fb.NextVarName("c")
	}
	relation := polyMVPow(NewPolyVar(name), q).Mul(r.Den).Sub(r.Num)
	if lead := r.Den.Const; lead != nil && lead.Sign() != 0 {
		relation = relation.Mul(NewPolyConst(new(big.Rat).Inv(lead)))
	}
	// Read as a polynomial in c: the canonical order would put an older constant first (c1 before c2), and several readers
	// take MinimalPoly.Var for the name of the constant.
	order := []string{name}
	for _, v := range collectPolyVariables(relation) {
		if v != name {
			order = append(order, v)
		}
	}
	if err := fb.Field.AddAlgebraicConstant(buildPolyFromDense(polyMVToDense(relation), order), name, 0); err != nil {
		return nil, fmt.Errorf("numeric radical constant: %w", err)
	}
	radicand := fb.FormatWithSubstitution(r.String())
	if q == 2 {
		fb.VarToExpr[name] = ExtensionInfo{FuncName: "sqrt", ArgStr: radicand}
	} else {
		fb.VarToExpr[name] = ExtensionInfo{FuncName: "pow", ArgStr: fmt.Sprintf("(%s)^(1/%d)", radicand, q)}
	}
	return NewRationalFunc(NewPolyVar(name), polyOne), nil
}

// radicandModuloConstants reduces the radicand r modulo the relations of the field's algebraic constants when a coefficient
// that is zero by them goes away: the leading one of (sqrt(2)*sqrt(2)-2)*x^3+x^2+1, or the middle one of
// x^4+(sqrt(2)*sqrt(2)-2)*x+1. Any other radicand keeps its spelling, because the squarefree decompositions of the core read
// an algebraic constant as transcendental: they find the square in (x+sqrt(2))^2*(x-1), and no longer in its reduced form
// x^3+(2*sqrt(2)-1)*x^2+... A square found that way is one over the constant field too. So a radicand with a repeated factor
// in its spelling is reduced only when a degree drops.
func radicandModuloConstants(r *RationalFunc, field *DifferentialField) (*RationalFunc, error) {
	reduced, err := reduceRationalFuncModuloConstants(r, field)
	if err != nil || reduced == r || reduced == nil || reduced.IsZero() {
		return reduced, err
	}
	variables := map[string]bool{}
	collectPolyVariablesHelper(r.Num, variables)
	collectPolyVariablesHelper(r.Den, variables)
	constants := map[string]bool{}
	for v := range variables {
		if field.GetAlgebraicConstant(v) != nil {
			constants[v] = true
		}
	}
	if len(constants) == len(variables) {
		return reduced, nil // a constant
	}
	for v := range variables {
		if !constants[v] && (polyMVDegreeInVar(reduced.Num, v) != polyMVDegreeInVar(r.Num, v) || polyMVDegreeInVar(reduced.Den, v) != polyMVDegreeInVar(r.Den, v)) {
			return reduced, nil
		}
	}
	if monomialCount(reduced.Num, constants) < monomialCount(r.Num, constants) || monomialCount(reduced.Den, constants) < monomialCount(r.Den, constants) {
		odd, ok := squareClassOddPart(r)
		repeated := ok && odd != nil && polyMVTotalDegreeExcludingVars(odd, constants) < polyMVTotalDegreeExcludingVars(r.Num.Mul(r.Den), constants)
		if !repeated {
			return reduced, nil
		}
	}
	return r, nil
}

// monomialCount counts the distinct monomials of p, its constants taken into the coefficients.
func monomialCount(p *PolyMV, constants map[string]bool) int {
	seen := map[string]bool{}
	var walk func(p *PolyMV, monomial string)
	walk = func(p *PolyMV, monomial string) {
		if p == nil || p.IsZero() {
			return
		}
		if p.Head == nil {
			seen[monomial] = true
			return
		}
		for t := p.Head; t != nil; t = t.Next {
			factor := ""
			if t.Exp > 0 && !constants[p.Var] {
				factor = fmt.Sprintf("%s^%d*", p.Var, t.Exp)
			}
			walk(t.Coeff, monomial+factor)
		}
	}
	walk(p, "")
	return len(seen)
}

// promoteNestedNumericRadicals makes a verifying builder put numeric radicals into the constant field when one of the
// expressions nests them. The integrator may print sqrt(5-2*sqrt(6)) as sqrt(3)-sqrt(2); a builder that makes it a function
// of its own cannot see that the two agree. Without nesting the builder keeps its default, which is much cheaper (the field
// comment on promoteNumericRadicalsToConstantField).
func (fb *FieldBuilder) promoteNestedNumericRadicals(exprs ...ast.Expr) {
	for _, e := range exprs {
		if exprHasNestedNumericRadical(e, fb.Field.BaseVar) {
			fb.SetPromoteNumericRadicalsToConstantField(true)
			return
		}
	}
}

// exprHasNestedNumericRadical reports a radical of a constant that contains a radical itself, such as sqrt(2+sqrt(2)).
func exprHasNestedNumericRadical(e ast.Expr, baseVar string) bool {
	switch v := e.(type) {
	case *ast.CallExpr:
		for _, a := range v.Args {
			if exprHasNestedNumericRadical(a, baseVar) {
				return true
			}
		}
		return v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 &&
			!exprDependsOnVariable(v.Args[0], baseVar) && exprHasNumericRadicalCoefficient(v.Args[0], baseVar)
	case *ast.BinaryExpr:
		if exprHasNestedNumericRadical(v.Left, baseVar) || exprHasNestedNumericRadical(v.Right, baseVar) {
			return true
		}
		return v.Op == ast.BinaryPow && isFractionalPowerExponent(v.Right) &&
			!exprDependsOnVariable(v.Left, baseVar) && exprHasNumericRadicalCoefficient(v.Left, baseVar)
	case *ast.UnaryExpr:
		return exprHasNestedNumericRadical(v.Expr, baseVar)
	}
	return false
}
