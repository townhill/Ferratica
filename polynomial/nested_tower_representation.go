package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// nested_tower_representation.go (Ferratica-6nbz4): a nested radical tower over a log or exp
// monomial, re-presented as ONE curve over that monomial.
//
// THE PROBLEM. For sqrt(x + sqrt(x + log(x))) the builder makes Q(x)(t1)(y2)(y3) with t1 = log(x),
// y2^2 = x + t1, y3^2 = x + y2. integrateAlgebraicWrapper takes the base variable of the top curve
// from its minimal polynomial, which names the ALGEBRAIC y2, so the algebraic core ran on K(y2)[y3]
// with D(y2) = (x+1)/(2*x*y2), a setting neither Trager nor Bronstein 1990 covers, and ended
// undecided. The mixed case (Bronstein 1990: y algebraic over k(theta), theta an elementary monomial
// over k, p.119) needs the whole algebraic part as ONE extension of k(theta).
//
// THE STEP. Let R = k(theta)[y_1..y_m]/(P_1..P_m) be the tower as a ring (nested_tower_ring.go) and
// N = prod n_i its rank. For Y in R the powers 1, Y, ..., Y^(N-1) are written in the monomial basis as
// the rows of an N x N matrix M over k(theta). When M is invertible:
//
//   - Y^N = sum_j a_j*Y^j with (a_j) = (row of Y^N)*M^-1, so F = Y^N - sum_j a_j*Y^j has F(Y) = 0 in R;
//   - phi: C = k(theta)[Y]/(F) -> R, Y -> Y, is then a well-defined ring homomorphism, and on the
//     bases it is the matrix M, so it is bijective: R and C are isomorphic rings;
//   - every y_i is the polynomial p_i(Y) whose coefficients are the row of M^-1 at y_i.
//
// For the first tower above, Y = y3, F = Y^4 - 2*x*Y^2 + x^2 - x - theta and y2 = Y^2 - x.
//
// NOTHING IS TRUSTED. After the linear algebra, verifyIsomorphism recomputes by ring arithmetic alone
// that F(Y) = 0 in R, that M^-1*M = 1 (so p_i(Y) = y_i in R for every basis element) and that every
// tower relation P_i holds for the p_i modulo F. Any failure is a decline.
//
// THE DERIVATION. D on the new field is the one F forces, D(Y) = -(F with D applied to its
// coefficients)(Y)/F_Y(Y) (DifferentialField.AddAlgebraicExtension). It agrees with the tower's D under
// phi because (1) the tower's D is a derivation of R, which checkDerivationDescends proves exactly
// (D(P_i) = 0 in R, and the denominators of D(y_i) are units), (2) F(Y) = 0 in R, and (3) F_Y(Y) is a
// unit, which checkSquarefree proves. Applying the tower's D to
// F(Y) = 0 then gives the same formula, so the two derivations agree on k(theta) and on Y, hence
// everywhere. An identity D(G) = f proved on the curve is therefore the same identity in the tower.
// "Unit" always means PROVED a unit, by an inverse of its image at a rational point
// (nested_tower_unit.go).
//
// FIELD OR NOT. F is squarefree, so C is a finite product of fields, one per irreducible factor of F
// (Chinese remainder theorem, Lang, Algebra, Ch. II Thm 2.1 and Cor 2.2, printed pp.94-95: distinct
// irreducible factors generate pairwise comaximal ideals). The tower is a field exactly when F is
// irreducible over k(theta). An identity D(G) = f verified in C holds in every factor, so a positive
// verified answer needs no irreducibility. A proof that NO elementary integral exists does, and this
// file does not supply it: such a verdict is issued, with its own field certificate, by the algebraic
// side that receives F (algebraic/mixed_tower_bridge.go). For a single radical Y^n - a the field test
// is Capelli's (Lang Ch. VI §9 Thm 9.1, printed p.297); F here is not a binomial in general.
//
// SCOPE: planNestedTowerBlock (nested_tower_block.go). Further declines here: no generator among the
// candidates tried, theta in a denominator of F, F not squarefree, a derivation that does not descend.

// nestedTowerGeneratorBound bounds the integer coefficients c_i of the candidates
// Y = y_m + sum_{i<m} c_i*y_i tried as a generator, |c_i| <= bound.
//
// CLAUDE.md §7 override (Ferratica-6nbz4): over an infinite field all but finitely many such
// combinations generate a finite separable algebra, so a complete search has no bound; this one stops
// after (2*bound+1)^(m-1) candidates and declines. With m <= 3 (nestedTowerMaxDegree) that is at most
// 49 candidates, each one N ring products and one N x N inverse.
const nestedTowerGeneratorBound = 3

// nestedTowerRepresentation is one tower together with its curve and the two maps.
type nestedTowerRepresentation struct {
	source *DifferentialField
	block  *nestedTowerBlock
	tower  *nestedTowerRing // R, generators y_1..y_m
	curve  *nestedTowerRing // C = k(theta)[Y]/(F), one generator

	curveVar  string      // Y, a name not used by the source field
	generator []int64     // Y = sum_i generator[i]*y_i
	powers    []towerElem // powers[j] = Y^j in R, j = 0..N

	toTower [][]*RationalFunc // row j: the coordinates of Y^j in the tower basis (the matrix M)
	toCurve [][]*RationalFunc // row b: the coefficients in Y of the tower basis element b (M^-1)

	minimalPoly *PolyOverField   // F, monic in Y, coefficients in k[theta]
	images      []*PolyOverField // images[i](Y) = y_i
	field       *DifferentialField
}

// buildNestedTowerRepresentation re-presents the algebraic block of field as one curve. The string is
// the reason for a decline and is empty on success.
func buildNestedTowerRepresentation(field *DifferentialField) (*nestedTowerRepresentation, string) {
	block, why := planNestedTowerBlock(field)
	if why != "" {
		return nil, why
	}
	rep := &nestedTowerRepresentation{source: field, block: block}
	for _, step := range []func() string{
		rep.buildTowerRing,
		rep.findGenerator,
		rep.buildCurve,
		rep.verifyIsomorphism,
		rep.checkSquarefree,
		rep.buildField,
		rep.checkDerivationDescends,
	} {
		if why := step(); why != "" {
			return nil, why
		}
	}
	return rep, ""
}

// degree is N.
func (rep *nestedTowerRepresentation) degree() int { return rep.block.degree }

// topVar is the top generator y_m of the tower, the main variable of the wrapper's polynomials.
func (rep *nestedTowerRepresentation) topVar() string {
	return rep.block.gens[len(rep.block.gens)-1].Var
}

func (rep *nestedTowerRepresentation) buildTowerRing() string {
	r := newNestedTowerRing()
	for i, g := range rep.block.gens {
		n := rep.block.degs[i]
		rule := make([]towerElem, n)
		for j := 0; j < n; j++ {
			// P_i = y^n + sum_j c_j*y^j is the rule y^n = sum_j (-c_j)*y^j.
			e, err := r.fromRationalFunc(coeffAtPolyOverField(rep.block.polys[i], j).Neg())
			if err != nil {
				return fmt.Sprintf("the minimal polynomial of %s has no normal form in the tower: %v", g.Var, err)
			}
			rule[j] = e
		}
		if err := r.adjoin(g.Var, n, rule); err != nil {
			return err.Error()
		}
	}
	rep.tower = r
	return ""
}

// nestedTowerGeneratorCandidates lists the coefficient vectors of the candidates, the top generator
// alone first and then by increasing sum of absolute values.
func nestedTowerGeneratorCandidates(m int) [][]int64 {
	var out [][]int64
	cur := make([]int64, m)
	cur[m-1] = 1
	var walk func(i int)
	walk = func(i int) {
		if i == m-1 {
			out = append(out, append([]int64(nil), cur...))
			return
		}
		for c := int64(-nestedTowerGeneratorBound); c <= nestedTowerGeneratorBound; c++ {
			cur[i] = c
			walk(i + 1)
		}
		cur[i] = 0
	}
	walk(0)
	weight := func(v []int64) (w int64) {
		for _, c := range v {
			if c < 0 {
				c = -c
			}
			w += c
		}
		return w
	}
	sort.SliceStable(out, func(a, b int) bool { return weight(out[a]) < weight(out[b]) })
	return out
}

// findGenerator finds Y with 1, Y, .., Y^(N-1) linearly independent over k(theta).
func (rep *nestedTowerRepresentation) findGenerator() string {
	n := rep.degree()
	for _, cand := range nestedTowerGeneratorCandidates(len(rep.block.gens)) {
		y := rep.tower.zero()
		for i, c := range cand {
			if c != 0 {
				y = towerElemAdd(y, towerElemScale(rep.tower.gen(i), NewRationalConst(big.NewRat(c, 1))))
			}
		}
		powers := make([]towerElem, n+1)
		powers[0] = rep.tower.one()
		for j := 1; j <= n; j++ {
			powers[j] = rep.tower.mul(powers[j-1], y)
		}
		m := make([][]*RationalFunc, n)
		for j := 0; j < n; j++ {
			m[j] = powers[j]
		}
		inv, ok := rationalMatrixInverse(m)
		if !ok {
			continue
		}
		rep.generator, rep.powers, rep.toTower, rep.toCurve = cand, powers, m, inv
		return ""
	}
	return fmt.Sprintf("no combination y_m + sum c_i*y_i with |c_i| <= %d generates the tower over k(%s) (CLAUDE.md §7 override, nestedTowerGeneratorBound)",
		nestedTowerGeneratorBound, rep.block.theta.Var)
}

// buildCurve reads F and the images p_i off M^-1 and builds C.
func (rep *nestedTowerRepresentation) buildCurve() string {
	n, theta := rep.degree(), rep.block.theta.Var
	rep.curveVar = freshNestedTowerCurveVar(rep.source)
	a := rowTimesMatrix(rep.powers[n], rep.toCurve)
	coeffs := make([]*RationalFunc, n+1)
	rule := make([]towerElem, n)
	for j, aj := range a {
		// The mixed case takes the curve with y integral over k[theta]; a coefficient of F with a pole
		// at a finite place of theta is outside what this stage prepares.
		if polyMVDependsOnVar(aj.Den, theta) {
			return fmt.Sprintf("the minimal polynomial of the generator has %s in a denominator (%s), so the generator is not integral over k[%s]", theta, aj.Den.String(), theta)
		}
		coeffs[j] = aj.Neg()
		rule[j] = towerElem{aj}
	}
	coeffs[n] = rationalOne
	rep.minimalPoly = polyOverFieldFromCoeffs(rep.curveVar, coeffs)
	rep.curve = newNestedTowerRing()
	if err := rep.curve.adjoin(rep.curveVar, n, rule); err != nil {
		return err.Error()
	}
	for i := range rep.block.gens {
		rep.images = append(rep.images, polyOverFieldFromCoeffs(rep.curveVar, rep.toCurve[rep.tower.sizes[i]]))
	}
	return ""
}

// freshNestedTowerCurveVar is a generator name in the builder's style (y<k>) that the field does not
// use: not a generator, not a symbol of its derivation, not a symbol of a minimal polynomial.
func freshNestedTowerCurveVar(field *DifferentialField) string {
	used := map[string]bool{field.BaseVar: true}
	for v, d := range field.DerivOp.VarDeriv {
		used[v] = true
		collectRationalFuncVars(d, used)
	}
	for v := range field.DerivOp.ConstantVars {
		used[v] = true
	}
	for _, ext := range field.Extensions {
		used[ext.Var] = true
		collectRationalFuncVars(ext.Deriv, used)
		if ext.MinimalPoly != nil {
			for _, c := range polyOverFieldCoefficients(ext.MinimalPoly) {
				collectRationalFuncVars(c, used)
			}
		}
	}
	for k := len(field.Extensions) + 1; ; k++ {
		if name := fmt.Sprintf("y%d", k); !used[name] {
			return name
		}
	}
}

// verifyIsomorphism re-derives, by ring arithmetic only, the three facts the file comment relies on.
func (rep *nestedTowerRepresentation) verifyIsomorphism() string {
	n := rep.degree()
	// F(Y) = 0 in R.
	sum := rep.tower.zero()
	for j := 0; j < n; j++ {
		sum = towerElemAdd(sum, towerElemScale(rep.powers[j], coeffAtPolyOverField(rep.minimalPoly, j)))
	}
	if !towerElemIsZero(towerElemAdd(sum, rep.powers[n])) {
		return "internal check failed: F(Y) is not zero in the tower"
	}
	// M^-1*M = 1: every basis element b of the tower equals its image polynomial evaluated at Y.
	for b := 0; b < n; b++ {
		got := rowTimesMatrix(rep.toCurve[b], rep.toTower)
		want := rep.tower.zero()
		want[b] = rationalOne
		if !towerElemEqual(got, want) {
			return "internal check failed: a basis element of the tower is not its image polynomial at Y"
		}
	}
	// Every tower relation holds for the images modulo F.
	imgs := make([]towerElem, len(rep.block.gens))
	for i := range imgs {
		imgs[i] = towerElem(rep.toCurve[rep.tower.sizes[i]])
	}
	for i := range rep.block.gens {
		rhs := rep.curve.zero()
		pw := rep.curve.one()
		for j := 0; j < rep.block.degs[i]; j++ {
			rhs = towerElemAdd(rhs, rep.curve.mul(rep.substituteImages(i, rep.tower.rels[i][j], imgs), pw))
			pw = rep.curve.mul(pw, imgs[i])
		}
		if !towerElemEqual(pw, rhs) {
			return fmt.Sprintf("internal check failed: the relation of %s does not hold for the images modulo F", rep.block.gens[i].Var)
		}
	}
	return ""
}

// substituteImages evaluates an element of the tower ring on gens[:level] at y_l -> imgs[l], in C.
func (rep *nestedTowerRepresentation) substituteImages(level int, c towerElem, imgs []towerElem) towerElem {
	out := rep.curve.zero()
	for idx, coeff := range c {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		term := rep.curve.scalar(coeff)
		rest := idx
		for l := 0; l < level; l++ {
			e := rest % rep.tower.degs[l]
			rest /= rep.tower.degs[l]
			for k := 0; k < e; k++ {
				term = rep.curve.mul(term, imgs[l])
			}
		}
		out = towerElemAdd(out, term)
	}
	return out
}

// checkSquarefree proves F squarefree by proving F_Y a unit modulo F (nested_tower_unit.go): u*F_Y = 1
// mod F forces gcd(F, F_Y) = 1. A failure is "not proved squarefree", which declines.
func (rep *nestedTowerRepresentation) checkSquarefree() string {
	dF, err := rep.minimalPoly.Differentiate()
	if err != nil {
		return fmt.Sprintf("the derivative of F in %s could not be formed: %v", rep.curveVar, err)
	}
	if !rep.curve.provedUnit(rep.curvePolyElem(dF)) {
		return fmt.Sprintf("the minimal polynomial F of the generator was not proved squarefree in %s (its derivative was not proved a unit modulo F), so the tower ring may have nilpotents", rep.curveVar)
	}
	return ""
}

// curvePolyElem is the element of C of a polynomial in Y with coefficients free of Y (symbols beyond
// k(theta) in the coefficients are carried along).
func (rep *nestedTowerRepresentation) curvePolyElem(p *PolyOverField) towerElem {
	out := rep.curve.zero()
	y := rep.curve.gen(0)
	pw := rep.curve.one()
	deg := p.Degree()
	for j := 0; j <= deg; j++ {
		if c := coeffAtPolyOverField(p, j); !c.IsZero() {
			out = towerElemAdd(out, towerElemScale(pw, c))
		}
		if j < deg {
			pw = rep.curve.mul(pw, y)
		}
	}
	return out
}

// buildField builds the field of the curve: the generators below the block, unchanged and shared with
// the source (so an open derivative stays open), then Y with the derivation F forces. The request
// context travels with it; TopLevelRequest does not (it belongs to the outermost request only).
func (rep *nestedTowerRepresentation) buildField() string {
	src := rep.source
	nf := NewDifferentialField(src.BaseVar)
	nf.ConstField = src.ConstField
	nf.FreeParameters = src.FreeParameters
	nf.CanonicalConstantArithmetic = src.CanonicalConstantArithmetic
	nf.AdjoinDependentPrimitivesForZeroTest = src.AdjoinDependentPrimitivesForZeroTest
	nf.routeWork = src.routeWork
	nf.steps = src.steps
	nf.faithful = src.faithful
	nf.radicalReading = src.radicalReading
	inBlock := map[string]bool{}
	for _, g := range rep.block.gens {
		inBlock[g.Var] = true
	}
	for v, d := range src.DerivOp.VarDeriv {
		if !inBlock[v] {
			nf.DerivOp.VarDeriv[v] = d
		}
	}
	if src.DerivOp.ConstantVars != nil {
		nf.DerivOp.ConstantVars = make(map[string]bool, len(src.DerivOp.ConstantVars))
		for v, c := range src.DerivOp.ConstantVars {
			nf.DerivOp.ConstantVars[v] = c
		}
	}
	nf.Extensions = append(nf.Extensions, rep.block.lower...)
	if err := nf.AddAlgebraicExtension(rep.minimalPoly, rep.curveVar); err != nil {
		return fmt.Sprintf("the curve could not be adjoined to the field below the block: %v", err)
	}
	rep.field = nf
	return ""
}

// checkDerivationDescends proves that the tower's D is a derivation of the ring R: the denominator of
// each D(y_i) is a proved unit of R (isTowerUnit), and D maps each
// relation P_i to zero in R. D(P_i) is formed in the polynomial ring with the formal D(y_l); its
// denominator divides a product of those unit denominators and of denominators in k(theta), so it is a
// unit and D(P_i) = 0 in R exactly when its numerator has normal form zero.
func (rep *nestedTowerRepresentation) checkDerivationDescends() string {
	D := rep.source.DerivOp
	for i, g := range rep.block.gens {
		d := D.VarDeriv[g.Var]
		if d == nil {
			return fmt.Sprintf("the derivation is not defined on %s", g.Var)
		}
		if !rep.isTowerUnit(d.Den) {
			return fmt.Sprintf("the denominator of D(%s) is not a unit of the tower ring", g.Var)
		}
		rel, err := polyOverFieldToRationalFuncMultivariate(rep.block.polys[i])
		if err != nil {
			return fmt.Sprintf("the minimal polynomial of %s could not be read as a fraction: %v", g.Var, err)
		}
		if !towerElemIsZero(rep.tower.fromPolyMV(D.DerivRationalFunc(rel).Num)) {
			return fmt.Sprintf("the derivation of the tower does not respect the relation of %s", g.Var)
		}
	}
	return ""
}

// isTowerUnit reports whether the image of the polynomial p in R is PROVED invertible
// (nestedTowerRing.provedUnitPoly). false is "not proved": it also covers a polynomial with symbols
// outside the tower.
func (rep *nestedTowerRepresentation) isTowerUnit(p *PolyMV) bool {
	if p == nil || p.IsZero() || !rep.symbolsInTower(p) {
		return false
	}
	if rep.tower.freeOfGens(p) {
		return true // a nonzero element of the field k(theta)
	}
	return rep.tower.provedUnitPoly(p)
}

// symbolsInTower reports whether every symbol of p is x, a generator below the block or a block
// generator.
func (rep *nestedTowerRepresentation) symbolsInTower(p *PolyMV) bool {
	for v := range collectAllVariablesPolyMV(p) {
		if v != rep.source.BaseVar && rep.source.GetExtension(v) == nil {
			return false
		}
	}
	return true
}

// generatorString writes Y as the combination of tower generators it is.
func (rep *nestedTowerRepresentation) generatorString() string {
	var b strings.Builder
	for i := len(rep.generator) - 1; i >= 0; i-- {
		c := rep.generator[i]
		if c == 0 {
			continue
		}
		name := rep.block.gens[i].Var
		switch {
		case b.Len() == 0 && c == 1:
			b.WriteString(name)
		case b.Len() == 0:
			fmt.Fprintf(&b, "%d*%s", c, name)
		case c == 1:
			b.WriteString(" + " + name)
		case c == -1:
			b.WriteString(" - " + name)
		case c < 0:
			fmt.Fprintf(&b, " - %d*%s", -c, name)
		default:
			fmt.Fprintf(&b, " + %d*%s", c, name)
		}
	}
	return b.String()
}

// identitiesString lists Y and y_i = p_i(Y) for the trace.
func (rep *nestedTowerRepresentation) identitiesString() string {
	parts := make([]string, 0, len(rep.images)+1)
	parts = append(parts, fmt.Sprintf("%s = %s", rep.curveVar, rep.generatorString()))
	for i, g := range rep.block.gens {
		parts = append(parts, fmt.Sprintf("%s = %s", g.Var, rep.images[i].String()))
	}
	return strings.Join(parts, ";  ")
}

// thetaKind names the monomial's kind.
func (rep *nestedTowerRepresentation) thetaKind() string {
	if rep.block.theta.Type == ExtensionExp {
		return "exponential"
	}
	return "logarithmic"
}

// describe is a one-line name of the re-presentation for reasons and trace steps.
func (rep *nestedTowerRepresentation) describe() string {
	names := make([]string, len(rep.block.gens))
	for i, g := range rep.block.gens {
		names[i] = g.Var
	}
	theta := rep.block.theta.Var
	return fmt.Sprintf("the tower k(%s)(%s) over the %s monomial %s re-presented as the curve k(%s)[%s]/(F), F = %s, with %s",
		theta, strings.Join(names, ", "), rep.thetaKind(), theta, theta, rep.curveVar,
		rep.minimalPoly.String(), rep.identitiesString())
}
