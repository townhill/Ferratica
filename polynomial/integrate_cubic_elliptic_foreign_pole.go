package polynomial

// A proof that P(x) * (u + v*x)^(-k) * prod_i P_i(x)^(k_i/2), prod P_i a cubic with symbolic coefficients and
// u, v built from symbols foreign to the P_i, has no elementary antiderivative (Ferratica-nk4cr), and the
// pre-core entry of the cubic elliptic route (integrate_cubic_elliptic_b21.go) that it licenses.
//
// WHY. RUBI 1.2.1.4 1/((d+e*x)*(f+g*x)^(5/2)*sqrt(a+c*x^2)): the pre-core parameter affine descent
// (integrate_parameter_affine_descent.go) sends the image through the pipeline, whose exact core grinds in
// algebraic.scanParametricPlaceReduction (SIGQUIT stack 2026-11-21: provedNoNonzeroResidues ->
// computeResiduePolynomialAtInfinity -> PolyMVGCD) past ten minutes, 493 GB allocated; the post-failure cubic route
// answers the integrand in milliseconds (TestCubicParamElliptic).
//
// THEOREM RELIED ON. This is part (c) of the theorem in integrate_linrad_elliptic_precore.go with the three linear
// radical forms replaced by bases P_i whose product Q is a cubic with distinct roots, and parts (a)-(d) of
// integrate_cubic_elliptic_zero_residue.go. C: y^2 = Q(x) over K0 = Q(symbols of the P_i), genus 1, O the point at
// infinity; omega = P(x) (u + v x)^(-k) prod P_i^(n_i) dx/y is odd under sigma: y -> -y.
//  - At the branch points the residues are 0 (zero_residue.go (a)). The only other poles are P+ = (p, y_p) and
//    P- = sigma(P+), p = -u/v, with residues r and -r (res at sigma(P) of omega = res at P of sigma^* omega).
//  - r != 0: by Trager Ch.1 p.238 (Trager/images/Chapter 1/page_240.png) an elementary omega is dv_0 + sum c_i
//    dv_i/v_i with the c_i a basis of the Z-module Z r of the residues, so some v_1 has div(v_1) = n (P+ - P-),
//    n != 0. P- = -P+ in the group (C, O), so P+ is a torsion point, and its x-coordinate is algebraic over K0 (a
//    root of a division polynomial over K0; Silverman AEC III.3.5, p.63, is the principal-divisor criterion used).
//    But p = -u/v with u, v non-zero, built from symbols foreign to K0 and from disjoint symbol sets, not both
//    constant, is transcendental over K0. So omega is not elementary.
//  - r = 0: every residue is 0 and elementary means exact (zero_residue.go (b)).
//  So omega is not elementary as soon as, generically, r != 0 or omega is not exact. That is decided at ONE rational
//  specialisation with three distinct rational roots and the pole off them, where the reduction runs in Q:
//    a non-zero Pi coefficient there is r != 0 there, and r (a Laurent coefficient at x = p, regular wherever
//    v != 0 and y_p != 0) is then non-zero generically;
//    Pi coefficient 0 and (cF, cE) != (0, 0) there is "not exact" there, hence not exact generically
//    (zero_residue.go (c), with (x - p)^(k-1) added to the pole bound N), and generically either r != 0 or r = 0
//    and not exact: not elementary in both cases.
//
// Not covered, hence never claimed: two or more pole factors, a pole of degree 2, a pole whose coefficients share a
// symbol with the radical bases or with each other (p could be algebraic over K0), numeric poles, and everything
// integrate_cubic_elliptic_zero_residue.go excludes. "false" is "not proved".

import "ferratica/ast"

// cubicEllipticForeignPoleProvesNoElementaryAntiderivative: the theorem above applies and the specialisation test
// found a non-zero F, E or Pi coefficient; false is "not proved".
func cubicEllipticForeignPoleProvesNoElementaryAntiderivative(parsed ast.Expr, variable string) bool {
	return parsed != nil && cubicEllipticShape(parsed, variable) && ceProvesNotElementary(parsed, variable, 1)
}

// ceForeignPole: the one linear pole factor has non-zero coefficients built from symbols that occur in no radical
// base, from disjoint symbol sets, at least one of them symbolic.
func ceForeignPole(t *ceTerm, baseSyms map[string]bool) bool {
	for _, l := range t.lins {
		if l.k >= 0 {
			continue
		}
		if l.c0.IsZero() || l.c1.IsZero() {
			return false
		}
		s0, ok0 := ceSymbolsOf(l.c0)
		s1, ok1 := ceSymbolsOf(l.c1)
		if !ok0 || !ok1 || len(s0)+len(s1) == 0 {
			return false
		}
		for k := range s0 {
			if baseSyms[k] || s1[k] {
				return false
			}
		}
		for k := range s1 {
			if baseSyms[k] {
				return false
			}
		}
	}
	return true
}

func ceSymbolsOf(c *RationalFunc) (map[string]bool, bool) {
	e, err := ekToAST(c)
	if err != nil || e == nil {
		return nil, false
	}
	out := map[string]bool{}
	collectSymbolNames(e, out)
	return out, true
}

// cubicEllipticForeignPolePreCoreOutcome runs the cubic route before the pre-core affine descent and the exact
// core where the theorem excludes an elementary antiderivative (outermost requests with heuristics allowed). The
// answer is accepted only by the route's own certificate; a decline leaves the pipeline unchanged.
//
// The theorem is about the integrand, not about the route, so when the cubic route declines the linear-radical
// elliptic route (integrate_linrad_elliptic.go, which admits one quadratic radicand) gets the same license. RUBI
// 1.2.1.3 1/((d+e*x)^3*sqrt(f+g*x)*sqrt(a+b*x+c*x^2)) over Q(a..g): the cubic route reached its work limit in its
// linear solve after 9 s, then the descent and the exact core declined for another 27 s, and only then did the
// linear-radical route answer, in 1.5 s, at the end of the chain (Ferratica-5v9xh).
func cubicEllipticForeignPolePreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts == nil || !opts.AllowHeuristics || !linearRadicalEllipticOutermost(opts) || !ceOutermostRequest(opts) {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if !cubicEllipticForeignPoleProvesNoElementaryAntiderivative(parsed, variable) {
		return nil, false
	}
	if outcome, ok := cubicEllipticFallbackOutcome(expr, variable, nil, opts, user); ok {
		return outcome, true
	}
	return linearRadicalEllipticFallbackOutcome(expr, variable, nil, opts, user)
}
