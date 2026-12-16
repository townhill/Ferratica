package algebraic

import (
	"ferratica/polynomial"
	"math/big"
	"sort"
)

// NewtonPolygon represents the lower convex hull of the support points of F(x,y).
type NewtonPolygon struct {
	Vertices []NewtonVertex
	Edges    []NewtonEdge
}

// NewtonVertex is a support point (i,j) corresponding to x^i y^j with non-zero coefficient.
type NewtonVertex struct {
	I     int
	J     int
	Coeff *big.Rat
}

// NewtonEdge connects two vertices on the lower hull.
type NewtonEdge struct {
	Start NewtonVertex
	End   NewtonVertex
	Slope *big.Rat // Δj/Δi
}

// SlopeNumerator returns the numerator of the edge slope (simplified).
func (e NewtonEdge) SlopeNumerator() *big.Int {
	if e.Slope == nil {
		return big.NewInt(0)
	}
	return new(big.Int).Set(e.Slope.Num())
}

// SlopeDenominator returns the denominator of the edge slope (simplified).
func (e NewtonEdge) SlopeDenominator() *big.Int {
	if e.Slope == nil {
		return big.NewInt(1)
	}
	return new(big.Int).Set(e.Slope.Denom())
}

// CharacteristicPolynomial returns the characteristic polynomial whose roots
// give leading coefficients for Puiseux branches associated with this edge.
// It collects terms along the edge and forms Σ a_j * c^j.
func (e *NewtonEdge) CharacteristicPolynomial(F *polynomial.PolyOverField, xVar, yVar string) *polynomial.PolyMV {
	// Gather support points exactly on this edge (same weighted degree).
	points := edgeSupport(F, xVar, yVar, e)
	if len(points) == 0 {
		return polynomial.NewPolyZero()
	}

	// Build polynomial Σ coeff(y^j) * c^j
	maxJ := 0
	for _, p := range points {
		if p.J > maxJ {
			maxJ = p.J
		}
	}
	coeffs := make([]*big.Rat, maxJ+1)
	for _, p := range points {
		coeffs[p.J] = p.Coeff
	}

	cPoly := polynomial.NewPolyZero()
	if coeffs[0] != nil && coeffs[0].Sign() != 0 {
		cPoly = cPoly.Add(polynomial.NewPolyConst(coeffs[0]))
	}
	for j := 1; j < len(coeffs); j++ {
		if coeffs[j] == nil || coeffs[j].Sign() == 0 {
			continue
		}
		// IMPORTANT: Create a fresh PolyMV struct instead of mutating the shared zero singleton
		mon := &polynomial.PolyMV{
			Var:  "c",
			Head: &polynomial.TermMV{Coeff: polynomial.NewPolyConst(coeffs[j]), Exp: j},
		}
		cPoly = cPoly.Add(mon)
	}
	return cPoly
}

// edgeSupport extracts support points of F lying on the edge.
func edgeSupport(F *polynomial.PolyOverField, xVar, yVar string, e *NewtonEdge) []NewtonVertex {
	all := extractSupport(F, xVar, yVar)
	if e == nil || e.Slope == nil {
		return nil
	}
	var pts []NewtonVertex
	for _, v := range all {
		if onEdge(v, e) {
			pts = append(pts, v)
		}
	}
	return pts
}

// onEdge tests whether vertex v lies on edge e by checking collinearity.
func onEdge(v NewtonVertex, e *NewtonEdge) bool {
	ai, aj := e.Start.I, e.Start.J
	bi, bj := e.End.I, e.End.J
	return (aj-bj)*(v.I-bi) == (v.J-bj)*(ai-bi)
}

// ComputeNewtonPolygon extracts the Newton polygon from F(x,y).
// It assumes F is given as a polynomial in y with coefficients in k(x).
func ComputeNewtonPolygon(F *polynomial.PolyOverField, xVar, yVar string) *NewtonPolygon {
	support := extractSupport(F, xVar, yVar)
	if len(support) == 0 {
		return &NewtonPolygon{}
	}
	hull := lowerConvexHull(support)
	edges := extractEdges(hull)
	return &NewtonPolygon{
		Vertices: hull,
		Edges:    edges,
	}
}

// extractSupport collects the support points (i, j) of F: one vertex per x-monomial of each
// y^j coefficient, with the EXACT x-exponent i and that monomial's rational coefficient.
//
// Local (Puiseux) analysis at the origin requires the true support. The previous version
// approximated i by the DEGREE of the y^j coefficient, losing low-order monomials: for
// y³−(x²+4x) it recorded only (2,0), so the Newton polygon produced the spurious (2,0)–(0,3)
// edge (slope −3/2) instead of the true ramified edge (1,0)–(0,3) (slope −3, branch
// y ~ c·x^{1/3}, c³=4). Coefficients whose numerator is not univariate in x keep the old
// degree/leading-coefficient approximation (conservative fallback).
func extractSupport(F *polynomial.PolyOverField, xVar, yVar string) []NewtonVertex {
	if F == nil || F.IsZero() {
		return nil
	}
	seen := make(map[[2]int]bool)
	var verts []NewtonVertex

	appendPt := func(i, j int, c *big.Rat) {
		if c == nil || c.Sign() == 0 {
			return
		}
		key := [2]int{i, j}
		if seen[key] {
			return
		}
		seen[key] = true
		verts = append(verts, NewtonVertex{I: i, J: j, Coeff: new(big.Rat).Set(c)})
	}
	constOf := func(p *polynomial.PolyMV) (*big.Rat, bool) {
		if p == nil {
			return nil, false
		}
		if p.Var == "" {
			if p.Const == nil {
				return big.NewRat(0, 1), true
			}
			return p.Const, true
		}
		return nil, false
	}
	add := func(rf *polynomial.RationalFunc, j int) {
		if rf == nil || rf.IsZero() {
			return
		}
		denCoeff := leadingCoeff(rf.Den)
		if denCoeff == nil || denCoeff.Sign() == 0 {
			denCoeff = big.NewRat(1, 1)
		}
		num := rf.Num
		if num == nil {
			return
		}
		scaled := func(c *big.Rat) *big.Rat { return new(big.Rat).Quo(c, denCoeff) }
		if num.Var == xVar {
			if num.Const != nil && num.Const.Sign() != 0 {
				appendPt(0, j, scaled(num.Const))
			}
			exact := true
			for t := num.Head; t != nil; t = t.Next {
				if t.Coeff == nil || t.Coeff.IsZero() {
					continue
				}
				if c, ok := constOf(t.Coeff); ok {
					appendPt(t.Exp, j, scaled(c))
				} else {
					exact = false
				}
			}
			if exact {
				return
			}
		} else if c, ok := constOf(num); ok {
			appendPt(0, j, scaled(c))
			return
		}
		// Not univariate in x (or mixed coefficients): previous approximation.
		appendPt(degreeInVar(num, xVar), j, rationalLeadingCoeff(rf))
	}

	if F.Const != nil && !F.Const.IsZero() {
		add(F.Const, 0)
	}
	for t := F.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		add(t.Coeff, t.Exp)
	}
	return verts
}

// lowerConvexHull computes the lower hull using Andrew's monotone chain algorithm.
func lowerConvexHull(points []NewtonVertex) []NewtonVertex {
	if len(points) <= 1 {
		return points
	}
	sort.Slice(points, func(a, b int) bool {
		if points[a].I != points[b].I {
			return points[a].I < points[b].I
		}
		return points[a].J < points[b].J
	})

	var lower []NewtonVertex
	for _, p := range points {
		for len(lower) >= 2 && cross(lower[len(lower)-2], lower[len(lower)-1], p) <= 0 {
			lower = lower[:len(lower)-1]
		}
		lower = append(lower, p)
	}
	return lower
}

// cross computes the cross product (OA x OB).
func cross(O, A, B NewtonVertex) int {
	return (A.I-O.I)*(B.J-O.J) - (A.J-O.J)*(B.I-O.I)
}

// extractEdges builds edges from consecutive hull vertices.
func extractEdges(hull []NewtonVertex) []NewtonEdge {
	if len(hull) < 2 {
		return nil
	}
	var edges []NewtonEdge
	for i := 0; i < len(hull)-1; i++ {
		start := hull[i]
		end := hull[i+1]
		slope := slopeBetween(start, end)
		edges = append(edges, NewtonEdge{Start: start, End: end, Slope: slope})
	}
	return edges
}

func slopeBetween(a, b NewtonVertex) *big.Rat {
	dI := b.I - a.I
	dJ := b.J - a.J
	if dI == 0 {
		return nil
	}
	return big.NewRat(int64(dJ), int64(dI))
}

// degreeInVar returns the degree of p in the given variable (approximate).
func degreeInVar(p *polynomial.PolyMV, varName string) int {
	if p == nil {
		return 0
	}
	if p.Var == "" {
		return 0
	}
	if p.Var != varName {
		// Look inside coefficients
		maxDeg := 0
		for t := p.Head; t != nil; t = t.Next {
			d := degreeInVar(t.Coeff, varName)
			if d > maxDeg {
				maxDeg = d
			}
		}
		return maxDeg
	}
	// Var matches
	return p.Degree()
}

// rationalLeadingCoeff returns a representative coefficient (leading term) of a rational function.
func rationalLeadingCoeff(r *polynomial.RationalFunc) *big.Rat {
	if r == nil || r.IsZero() {
		return big.NewRat(0, 1)
	}
	num := r.Num
	den := r.Den
	numCoeff := leadingCoeff(num)
	denCoeff := leadingCoeff(den)
	if denCoeff == nil || denCoeff.Sign() == 0 {
		denCoeff = big.NewRat(1, 1)
	}
	if numCoeff == nil {
		numCoeff = big.NewRat(0, 1)
	}
	val := new(big.Rat).Set(numCoeff)
	val.Quo(val, denCoeff)
	return val
}

func leadingCoeff(p *polynomial.PolyMV) *big.Rat {
	if p == nil {
		return nil
	}
	if p.Var == "" && p.Const != nil {
		return p.Const
	}
	if p.Head != nil && p.Head.Coeff != nil && p.Head.Coeff.Const != nil {
		return p.Head.Coeff.Const
	}
	return nil
}
