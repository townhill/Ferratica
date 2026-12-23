package polynomial

import (
	"fmt"
)

// nested_tower_block.go (Ferratica-6nbz4): the scope of the nested-tower re-presentation
// (nested_tower_representation.go). It reads a differential field
//
//	Q(x)(lower generators)(y_1)...(y_m),   y_i algebraic over everything below it,
//
// and names the pieces the re-presentation needs: the algebraic block y_1..y_m, the monomial theta
// (the highest logarithm or exponential that the block's minimal polynomials involve) and the field
// k = Q(x, the other lower generators), over which theta is a monomial.
//
// Every test here is exact and every failure is a DECLINE with its reason. A decline says that this
// route does not apply; it is never a statement about the integral (CLAUDE.md, "Declining is not a
// proof").

// nestedTowerMaxDegree caps N = prod n_i, the degree of the curve the block is re-presented as.
//
// CLAUDE.md §7 override (Ferratica-6nbz4). The re-presentation itself is exact for any N; the
// cap bounds the work of the stages behind it, which grows quickly with N: an N x N inverse over
// k(theta) here, then an integral basis and Hermite reduction on a degree-N curve in the algebraic
// package, none of which takes a deadline. 12 admits the towers the bead names (a triple nesting of
// square roots, N = 8; a cube root over a square root, N = 6) and N = 9 and 12, and excludes a fourfold
// nesting (N = 16). Past the cap the route declines and the caller continues exactly as before. The
// complete version has no cap and bounds its work by the request's deadline instead.
const nestedTowerMaxDegree = 12

// nestedTowerBlock is the scope analysis of one field.
type nestedTowerBlock struct {
	theta *Extension   // the monomial below the block
	lower []*Extension // every non-algebraic extension, in tower order (theta among them)
	gens  []*Extension // the algebraic block, in tower order
	polys []*PolyOverField
	degs  []int
	// degree is N = prod degs.
	degree int
}

// planNestedTowerBlock returns the block of field, or the reason this route does not apply.
func planNestedTowerBlock(field *DifferentialField) (*nestedTowerBlock, string) {
	if field == nil || field.DerivOp == nil || field.DerivOp.VarDeriv == nil {
		return nil, "the differential field has no derivation"
	}
	if field.HasAlgebraicConstants() {
		// The zero test of the tower ring is "the numerator is the zero polynomial", which is false
		// for a relation that holds only modulo an algebraic constant's minimal polynomial.
		return nil, "the constant field contains algebraic constants"
	}
	b := &nestedTowerBlock{degree: 1}
	if why := b.split(field); why != "" {
		return nil, why
	}
	if why := b.readMinimalPolynomials(field); why != "" {
		return nil, why
	}
	if why := b.chooseTheta(); why != "" {
		return nil, why
	}
	if why := b.checkDerivation(field); why != "" {
		return nil, why
	}
	return b, ""
}

// split separates the algebraic block from the generators below it. An algebraic generator below a
// monomial (exp(sqrt(x)), say) is out of scope: the monomial would then not be a monomial over a field
// of the shape k = Q(x, lower generators).
func (b *nestedTowerBlock) split(field *DifferentialField) string {
	for _, ext := range field.Extensions {
		if ext == nil {
			return "the tower has a missing extension"
		}
		if ext.Type == ExtensionAlgebraic {
			b.gens = append(b.gens, ext)
			continue
		}
		if len(b.gens) > 0 {
			return fmt.Sprintf("the generator %s lies above the algebraic generator %s", ext.Var, b.gens[0].Var)
		}
		b.lower = append(b.lower, ext)
	}
	if len(b.gens) == 0 {
		return "the tower has no algebraic generator"
	}
	return ""
}

// readMinimalPolynomials checks that each P_i is monic in y_i with coefficients that are polynomials in
// the block generators below y_i over Q(x, lower generators), and normalizes a leading coefficient from
// that field to 1. A symbol outside the tower (a free parameter) is out of scope.
func (b *nestedTowerBlock) readMinimalPolynomials(field *DifferentialField) string {
	below := map[string]bool{field.BaseVar: true}
	for _, ext := range b.lower {
		below[ext.Var] = true
	}
	blockVars := map[string]bool{}
	for _, g := range b.gens {
		blockVars[g.Var] = true
	}
	lowerBlock := map[string]bool{}
	for _, g := range b.gens {
		p := normalizePolyOverFieldInput(g.MinimalPoly)
		if p == nil || p.IsZero() || p.Var != g.Var || p.Degree() < 2 {
			return fmt.Sprintf("the generator %s has no minimal polynomial of degree at least 2 in it", g.Var)
		}
		lead := p.LeadingCoeff()
		for v := range rationalFuncVariableSet(lead) {
			if !below[v] {
				return fmt.Sprintf("the minimal polynomial of %s is not monic: its leading coefficient involves %s", g.Var, v)
			}
		}
		n := p.Degree()
		coeffs := make([]*RationalFunc, n+1)
		for j := 0; j <= n; j++ {
			c := coeffAtPolyOverField(p, j).Div(lead)
			for v := range collectAllVariablesPolyMV(c.Den) {
				if !below[v] {
					return fmt.Sprintf("a coefficient of the minimal polynomial of %s has %s in its denominator", g.Var, v)
				}
			}
			for v := range collectAllVariablesPolyMV(c.Num) {
				switch {
				case below[v] || lowerBlock[v]:
				case blockVars[v]:
					return fmt.Sprintf("the minimal polynomial of %s involves %s, which is not below it", g.Var, v)
				default:
					return fmt.Sprintf("the minimal polynomial of %s involves the free symbol %s", g.Var, v)
				}
			}
			coeffs[j] = c
		}
		b.polys = append(b.polys, polyOverFieldFromCoeffs(g.Var, coeffs))
		b.degs = append(b.degs, n)
		b.degree *= n
		if b.degree > nestedTowerMaxDegree {
			return fmt.Sprintf("the block has degree above the work cap %d (CLAUDE.md §7 override, nestedTowerMaxDegree)", nestedTowerMaxDegree)
		}
		lowerBlock[g.Var] = true
	}
	return ""
}

// chooseTheta picks the highest logarithm or exponential, in tower order, that some minimal polynomial
// of the block involves. A block whose relations involve none (sqrt(1+sqrt(x)), a block over Q(x)) is
// not a mixed case and is declined.
func (b *nestedTowerBlock) chooseTheta() string {
	for i := len(b.lower) - 1; i >= 0; i-- {
		ext := b.lower[i]
		if ext.Type != ExtensionLog && ext.Type != ExtensionExp {
			continue
		}
		for _, p := range b.polys {
			if polyOverFieldDependsOnVar(p, ext.Var) {
				b.theta = ext
				return ""
			}
		}
	}
	return "the minimal polynomials of the algebraic block involve no logarithm or exponential of the tower"
}

// checkDerivation checks that k = Q(x, lower generators other than theta) is closed under D and that
// theta is a logarithm or an exponential over k: D(v) is free of theta and of the block for every
// generator v of k, D(theta) lies in k for a logarithm and D(theta)/theta lies in k for an exponential.
// These are the derivative conditions of an elementary monomial over k (Bronstein 1990, p.119:
// theta' = eta'/eta or theta' = eta'*theta with eta in k). That theta is transcendental over k with no
// new constant is the field builder's contract for a log or exp extension and is not re-proved here.
func (b *nestedTowerBlock) checkDerivation(field *DifferentialField) string {
	outside := []string{b.theta.Var}
	for _, g := range b.gens {
		outside = append(outside, g.Var)
	}
	inK := func(r *RationalFunc) (string, bool) {
		for _, v := range outside {
			if rationalFuncDependsOnVar(r, v) {
				return v, false
			}
		}
		return "", true
	}
	names := []string{field.BaseVar}
	for _, ext := range b.lower {
		if ext != b.theta {
			names = append(names, ext.Var)
		}
	}
	for _, name := range names {
		d := field.DerivOp.VarDeriv[name]
		if d == nil {
			return fmt.Sprintf("the derivation is not defined on %s", name)
		}
		if v, ok := inK(d); !ok {
			return fmt.Sprintf("D(%s) involves %s, so the generators below the block other than %s do not form a differential field", name, v, b.theta.Var)
		}
	}
	dTheta := field.DerivOp.VarDeriv[b.theta.Var]
	if dTheta == nil || dTheta.IsZero() {
		return fmt.Sprintf("D(%s) is zero or undefined", b.theta.Var)
	}
	if b.theta.Type == ExtensionExp {
		dTheta = dTheta.Div(NewRationalFunc(NewPolyVar(b.theta.Var), polyOne))
	}
	if v, ok := inK(dTheta); !ok {
		return fmt.Sprintf("%s is not a logarithm or exponential over the field below it: its derivative involves %s", b.theta.Var, v)
	}
	return ""
}

// rationalFuncVariableSet is the set of symbols of a fraction.
func rationalFuncVariableSet(r *RationalFunc) map[string]bool {
	out := map[string]bool{}
	collectRationalFuncVars(r, out)
	return out
}
