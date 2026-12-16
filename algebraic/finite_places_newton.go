package algebraic

// Certified rational places over a LINEAR prime x - a (Ferratica-atoj, blocker B1 of
// round 4).
//
// certifiedPlaceDegree used to certify deg P = 1 for every place over x - a whenever the Puiseux
// enumeration of places.go reported itself complete (sum of the branch ramifications = n). That
// enumeration does not produce DISTINCT places:
//
//   - characteristicRootsCertified returns [r, r] for a zero discriminant, and
//     rationalRootsCertified(simpleOnly = false) lists a repeated root once per occurrence, so a
//     repeated root of a Newton-edge polynomial becomes several "places";
//   - NewtonEdge.CharacteristicPolynomial uses ABSOLUTE y-exponents, so an edge whose lower end
//     lies at y-exponent j_s > 0 contributes j_s spurious roots c = 0.
//
// The count then reaches n while the true place over x - a has residue degree > 1:
// (y - x)^2 = x^4 (2 + x) has ONE place over x = 0, of degree 2 (y = x + x^2 w, w^2 = x + 2,
// w^2 = 2 at x = 0), and (y - x)^3 = x^6 (2 + x) one of degree 3; y^4 + x^2 y^2 - x^6 has three
// places over x = 0 (y ~ +-x^2, and y ~ c x with c^2 = -1, of degree 2) while the enumeration
// lists four "places", two of them the spurious root c = 0. IsPrincipal(Place{x,0} - 2 INF0) came
// back a DECIDED false for div(x).
//
// THE CERTIFICATE. Let F = Y^n + F_{n-1} Y^{n-1} + ... + F_0 be the monic model over Q[x]
// (hessFiniteModel), v_j = ord_{x=a} F_j and a_j the lowest Taylor coefficient of F_j at a. Take the
// lower convex hull of the points (j, v_j) from (0, v_0) to (n, 0): the Newton polygon at x = a.
// A segment from (j1, v1) to (j2, v2) with dj = j2 - j1, dv = v1 - v2 >= 0 and
// g = gcd(dj, dv) carries the branches y ~ c (x - a)^{p/q}, p = dv/g, q = dj/g, and its RESIDUAL
// polynomial is
//
//	chi(Z) = sum_{(j, v_j) on the segment} a_j Z^{(j - j1)/q},   deg chi = dj/q,
//
// with RELATIVE exponents, exactly as at infinity (infinitePlaceDetailsAtInfinityReason); the
// absolute polynomial of the repo's NewtonEdge is c^{j1} chi(c^q). This file certifies only the
// case in which every residual polynomial is SQUAREFREE and splits into DISTINCT LINEAR factors over
// Q (a certified factorization). Then every place over x - a is rational:
//
//   - each root lambda of chi is simple and nonzero (chi(0) = a_{j1} != 0, (j1, v1) being a
//     vertex), so Newton-Puiseux lifts it uniquely: with x - a = mu s^q, mu = lambda^k for an
//     integer k with k p = -1 mod q, the branch y = gamma s^p + ... has its coefficients in Q
//     (gamma^q = lambda mu^p is a q-th power in Q). That is an embedding of the function field into
//     Q((s)): a place P with residue field Q (f = 1) and, since gcd(p, q) = 1 makes the value
//     group of v_s on the function field all of Z, e(P | x - a) = v_s(x - a) = q;
//   - different (segment, lambda) give different places: the segments differ in
//     v_P(y)/v_P(x - a) = p/q, and on one segment lambda is the residue of y^q/(x - a)^p at P;
//   - the places found have sum e f = sum_segments q deg chi = sum dj = n, so by the Fundamental
//     Equality (Stichtenoth, Algebraic Function Fields and Codes, 2nd ed., Thm 3.1.11, p.74:
//     sum e_i f_i = n) they are ALL the places over x - a, each of degree 1. A horizontal segment
//     (dv = 0, q = 1) is Kummer's theorem (Thm 3.3.7, p.86) for the squarefree part of F(a, Y).
//
// Anything else -- a repeated factor (a branch not yet separated), an irreducible factor of degree
// > 1 (Ore's theorem would give f = its degree, but that is not in the repo's sources), an
// uncertified factorization, a characteristic polynomial beyond the cost guard -- is a decline.
//
// THE NAMES. The repo names the places over a linear prime by their index in the Puiseux
// enumeration (hessResolveFinitePrime's BranchIdx convention). The degree of the place a BranchIdx
// denotes is certified only when that enumeration is FAITHFUL: each Puiseux branch is matched to
// exactly one certified place -- by its exponent p/q, its ramification q and lambda = c^q for its
// leading coefficient c != 0, or as the simple root 0 of F(a, Y) the constant-root path reports
// with exponent 0 -- and every certified place is matched. A spurious c = 0 branch, a repeated
// branch or a missing one is a decline.

import (
	"math/big"

	"ferratica/polynomial"
)

// finiteNewtonPlace is one place over x - a certified rational by finiteLinearRationalPlaces.
type finiteNewtonPlace struct {
	slope  *big.Rat // p/q: the branch y ~ c (x - a)^{p/q}
	q      int      // e(P | x - a)
	lambda *big.Rat // the root of the segment's residual polynomial: lambda = c^q
	startJ int      // the segment's end points in y-exponent
	endJ   int
}

// hzTaylorShift returns a(x + c).
func hzTaylorShift(a hzPoly, c *big.Rat) hzPoly {
	ta := hzTrim(a)
	if len(ta) == 0 {
		return nil
	}
	lin := hzPoly{new(big.Rat).Set(c), big.NewRat(1, 1)}
	acc := hzPoly{}
	for i := len(ta) - 1; i >= 0; i-- {
		acc = hzAdd(hzMul(acc, lin), hzConst(ta[i]))
	}
	return hzTrim(acc)
}

// finiteLinearRationalPlaces returns every place over x - a of the monic model when the Newton
// polygon at x = a CERTIFIES that all of them are rational (see the file comment), or a reason.
func finiteLinearRationalPlaces(model *hessModel, a *big.Rat) ([]finiteNewtonPlace, string) {
	if model == nil || model.n < 1 || len(model.F) != model.n+1 || a == nil {
		return nil, "no monic model"
	}
	n := model.n
	if hzDeg(model.F[n]) != 0 || hzLead(model.F[n]).Cmp(big.NewRat(1, 1)) != 0 {
		return nil, "the model is not monic"
	}
	type npPoint struct {
		j, v int
		lead *big.Rat
	}
	var pts []npPoint
	for j := 0; j <= n; j++ {
		s := hzTaylorShift(model.F[j], a)
		if len(s) == 0 {
			continue
		}
		v := 0
		for v < len(s) && s[v].Sign() == 0 {
			v++
		}
		pts = append(pts, npPoint{j: j, v: v, lead: new(big.Rat).Set(s[v])})
	}
	if len(pts) < 2 || pts[0].j != 0 || pts[len(pts)-1].j != n || pts[len(pts)-1].v != 0 {
		return nil, "the model has a zero constant coefficient (reducible) or is not monic"
	}

	// Lower convex hull (Andrew's monotone chain); pts is sorted by j.
	hull := make([]npPoint, 0, len(pts))
	for _, p := range pts {
		for len(hull) >= 2 {
			o, b := hull[len(hull)-2], hull[len(hull)-1]
			if (b.j-o.j)*(p.v-o.v)-(b.v-o.v)*(p.j-o.j) > 0 {
				break
			}
			hull = hull[:len(hull)-1]
		}
		hull = append(hull, p)
	}

	var out []finiteNewtonPlace
	total := 0
	for s := 0; s+1 < len(hull); s++ {
		start, end := hull[s], hull[s+1]
		dj, dv := end.j-start.j, start.v-end.v
		if dj <= 0 || dv < 0 {
			return nil, "malformed Newton-polygon segment"
		}
		g := gcdInt(dj, dv)
		q := dj / g
		chi := polynomial.NewPolyOverFieldZero()
		for _, p := range pts {
			if p.j < start.j || p.j > end.j || p.v*dj != start.v*dj-(p.j-start.j)*dv {
				continue // not on the segment
			}
			if (p.j-start.j)%q != 0 {
				return nil, "a segment point off the lattice of the slope"
			}
			chi = chi.Add(polynomial.NewPolyOverFieldMonomial("c", polynomial.NewRationalConst(p.lead), (p.j-start.j)/q))
		}
		if chi.Degree() != dj/q {
			return nil, "the residual polynomial has the wrong degree"
		}
		if chi.Degree() > maxCharPolyDegreeForPlaceSplit {
			return nil, "residual polynomial beyond the cost guard"
		}
		sq, err := polynomial.Squarefree(chi)
		if err != nil {
			return nil, "squarefree decomposition of the residual polynomial failed"
		}
		for i := 2; i < len(sq); i++ {
			if sq[i] != nil && sq[i].Degree() > 0 {
				return nil, "a residual polynomial has a repeated factor (branch not separated)"
			}
		}
		factors, certified, err := factorUnivariateQCertifiedFn(chi)
		if err != nil {
			return nil, "factoring a residual polynomial failed"
		}
		if !certified {
			return nil, factorizationNotCertifiedReason + " (a residual polynomial at a finite point)"
		}
		slope := big.NewRat(int64(dv/g), int64(q))
		seen := map[string]bool{}
		for _, fac := range factors {
			if fac == nil || fac.Degree() < 1 {
				continue // the constant content
			}
			if fac.Degree() != 1 {
				return nil, "a residual factor of degree > 1: a place of residue degree > 1"
			}
			c1, ok1 := ratOfPOFCoeff(fac, 1)
			c0, ok0 := ratOfPOFCoeff(fac, 0)
			if !ok1 || !ok0 || c1.Sign() == 0 {
				return nil, "a residual factor with a coefficient outside Q"
			}
			lambda := new(big.Rat).Quo(new(big.Rat).Neg(c0), c1)
			if lambda.Sign() == 0 || seen[lambda.RatString()] {
				return nil, "a zero or repeated residual root"
			}
			seen[lambda.RatString()] = true
			out = append(out, finiteNewtonPlace{slope: slope, q: q, lambda: lambda, startJ: start.j, endJ: end.j})
			total += q
		}
	}
	if total != n {
		return nil, "sum e_P f_P != n"
	}
	return out, ""
}

// ratOfPOFCoeff returns the rational coefficient of v^k in a univariate PolyOverField.
func ratOfPOFCoeff(p *polynomial.PolyOverField, k int) (*big.Rat, bool) {
	if p == nil {
		return nil, false
	}
	if k == 0 {
		if p.Const == nil || p.Const.IsZero() {
			return new(big.Rat), true
		}
		c := extractRationalConst(p.Const)
		return c, c != nil
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == k {
			if t.Coeff == nil || t.Coeff.IsZero() {
				return new(big.Rat), true
			}
			c := extractRationalConst(t.Coeff)
			return c, c != nil
		}
	}
	return new(big.Rat), true
}

// puiseuxEnumerationFaithful reports whether the Puiseux enumeration over x - a lists each
// certified place exactly once and nothing else (see "THE NAMES" in the file comment).
func puiseuxEnumerationFaithful(places *PuiseuxPlaceCollection, certified []finiteNewtonPlace) bool {
	if places == nil || len(places.Places) != len(certified) || len(certified) == 0 {
		return false
	}
	used := make([]bool, len(certified))
	for _, pp := range places.Places {
		if pp == nil || pp.PuiseuxBranch == nil {
			return false
		}
		br := pp.PuiseuxBranch
		if br.InitialExp == nil || br.InitialExp.Sign() < 0 || len(br.Coefficients) == 0 || br.Coefficients[0] == nil {
			return false
		}
		c := br.Coefficients[0]
		match := -1
		for i, cp := range certified {
			if used[i] {
				continue
			}
			switch {
			case c.Sign() == 0:
				// The constant-root path reports a SIMPLE root 0 of F(a, Y) with exponent 0: the
				// segment from (0, v_0) to (1, 0), whose single place it is.
				if br.InitialExp.Sign() == 0 && br.Ramification == 1 && cp.startJ == 0 && cp.endJ == 1 {
					match = i
				}
			case br.InitialExp.Cmp(cp.slope) == 0 && br.Ramification == cp.q:
				lam := new(big.Rat).SetInt64(1)
				for k := 0; k < cp.q; k++ {
					lam.Mul(lam, c)
				}
				if pp.UniformizerScale != nil && pp.newton != nil && pp.newton.lambda != nil {
					// A branch in a scaled uniformizer x - a = mu t^q has c^q = lambda mu^p; the
					// residual root itself is recorded on the place (Ferratica-0y53q.7).
					lam = new(big.Rat).Set(pp.newton.lambda)
				}
				if lam.Cmp(cp.lambda) == 0 {
					match = i
				}
			}
			if match >= 0 {
				break
			}
		}
		if match < 0 {
			return false
		}
		used[match] = true
	}
	return true
}
