package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// standardBaseDerivationRewrite is the integration problem ∫ (f/h) du with the standard
// derivation d/du, equivalent to ∫ f dx over K(u)(y) when D(u) = h(u).
type standardBaseDerivationRewrite struct {
	fNum  *polynomial.PolyOverField
	fDen  *polynomial.PolyOverField
	D     *polynomial.DiffOperator
	field *polynomial.DifferentialField
	h     *polynomial.RationalFunc
}

// rewriteToStandardBaseDerivation moves an algebraic integrand over a monomial base variable
// into Trager's setting.
//
// Trager's algorithm is stated for K(z)(y) with the derivation d/dz. The Hermite step needs
// gcd(V, V') = 1 for every squarefree factor V of the denominator (Ch.4 printed p.266,
// conditions (4), Trager/images/Chapter 4/page_265.png), and the unique solvability of the
// local system (6) rests on Lemma 4.2 (printed p.267, page_266.png), v_p(u') = v_p(u) − r,
// which is a statement about d/dz. When the base variable u is itself a monomial over the
// constants, D(u) = h(u) with h ∈ K(u) (tan: h = η·(1+u²); exp: h = η·u), the derivation on
// K(u)(y) is D = h·d/du and every squarefree factor V of h is SPECIAL: D(V) = h·V_u is
// divisible by V, so gcd(V, D V) = V and system (6) is singular at V. Observed on
// (a+a·sin(e+f·x))^m·(A+B·sin(e+f·x))·(c−c·sin(e+f·x))^(n/2) with u = tan((e+f·x)/2): the
// (1+u²) system was identically zero modulo V, reported as "inconsistent linear system mod V"
// (n > 0) or as a stalled reduction (n < 0), and the integrand was then shipped as
// unsupported although RUBI has an elementary antiderivative.
//
// Derivations extend uniquely to algebraic extensions (Lang VI; the extension of D to K(u)(y)
// is the one determined by the minimal polynomial), so D and h·d/du agree on all of K(u)(y).
// Hence D(G) = f ⟺ dG/du = f/h: the integrand f/h with d/du is the SAME problem in Trager's
// setting. This is the substitution u = tan(x/2) (or u = exp(x)) in classical form, and G is
// the same field element either way, so the result needs no transport; only a remainder
// (the non-elementary part, an integrand w.r.t. d/du) is multiplied back by h.
//
// The rewrite needs h, the integrand and the minimal polynomial to lie in K(u)(y) with K
// the constants of D. A lower non-constant generator (x in x·sqrt(1+tan x), or exp(x²) with
// D(u) = 2x·u) leaves Trager's setting; the rewrite then declines, which decides nothing.
func rewriteToStandardBaseDerivation(
	fNum, fDen, minimalPoly *polynomial.PolyOverField,
	baseVar, extVar string,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*standardBaseDerivationRewrite, bool) {
	if D == nil || D.VarDeriv == nil || baseVar == "" || extVar == "" ||
		fNum == nil || fDen == nil || fDen.IsZero() || minimalPoly == nil {
		return nil, false
	}
	h, ok := D.VarDeriv[baseVar]
	if !ok || h == nil || h.IsZero() {
		return nil, false
	}
	h = h.Simplify()
	if h.IsOne() {
		return nil, false
	}
	isConstantVar := func(v string) bool {
		if v == baseVar || v == extVar {
			return false
		}
		if D.ConstantVars != nil && D.ConstantVars[v] {
			return true
		}
		d, present := D.VarDeriv[v]
		return !present || d == nil || d.IsZero()
	}
	vars := map[string]bool{}
	polyMVVariablesInto(h.Num, vars)
	polyMVVariablesInto(h.Den, vars)
	for v := range vars {
		if v != baseVar && !isConstantVar(v) {
			return nil, false // D(u) involves another generator: not h(u) ∈ K(u)
		}
	}
	vars = map[string]bool{}
	collect := func(p *polynomial.PolyOverField) {
		if p == nil {
			return
		}
		if p.Const != nil {
			polyMVVariablesInto(p.Const.Num, vars)
			polyMVVariablesInto(p.Const.Den, vars)
		}
		for t := p.Head; t != nil; t = t.Next {
			if t.Coeff != nil {
				polyMVVariablesInto(t.Coeff.Num, vars)
				polyMVVariablesInto(t.Coeff.Den, vars)
			}
		}
	}
	collect(fNum)
	collect(fDen)
	collect(minimalPoly)
	for v := range vars {
		if v == baseVar || v == extVar {
			continue
		}
		if !isConstantVar(v) {
			return nil, false // the integrand leaves K(u)(y)
		}
	}

	// K(u) with d/du, the same constants (algebraic constants, symbolic parameters) and the
	// same request-level flags. The monomial tower below u is not carried: nothing in the
	// integrand depends on it.
	field2 := polynomial.NewDifferentialField(baseVar)
	if field != nil {
		field2.ConstField = field.ConstField
		field2.CanonicalConstantArithmetic = field.CanonicalConstantArithmetic
		field2.TopLevelRequest = field.TopLevelRequest
	}
	for v, d := range D.VarDeriv {
		if v == baseVar || v == extVar {
			continue
		}
		if d == nil || d.IsZero() {
			field2.DerivOp.VarDeriv[v] = polynomial.NewRationalZero()
		}
	}
	if D.ConstantVars != nil {
		field2.DerivOp.ConstantVars = make(map[string]bool, len(D.ConstantVars))
		for v, c := range D.ConstantVars {
			field2.DerivOp.ConstantVars[v] = c
		}
	}
	return &standardBaseDerivationRewrite{
		fNum:  fNum,
		fDen:  fDen.Mul(polynomial.NewPolyOverFieldConst(h)),
		D:     field2.DerivOp,
		field: field2,
		h:     h,
	}, true
}

// describe renders the rewrite for the trace.
func (rw *standardBaseDerivationRewrite) describe(baseVar string) string {
	return fmt.Sprintf("D(%s) = %s is not d/d%s: the squarefree factors of D(%s) are special under D "+
		"(gcd(V, DV) = V), so Trager's Hermite step (Ch.4 printed p.266, conditions (4)) cannot apply to them. "+
		"Integrating f/D(%s) with the standard derivation d/d%s instead; both derivations agree on K(%s)(y) "+
		"up to the factor D(%s), so the antiderivative is the same field element.",
		baseVar, rw.h.String(), baseVar, baseVar, baseVar, baseVar, baseVar, baseVar)
}
