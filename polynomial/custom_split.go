package polynomial

import (
	"fmt"
	"sync/atomic"
)

// CustomDerivFunc defines the signature for a derivation on PolyOverField.
type CustomDerivFunc func(*PolyOverField) (*PolyOverField, error)

// CustomSplitLogger, if non-nil, is used for debug output with indentation depth.
var CustomSplitLogger func(depth int, format string, args ...interface{})

func logSplit(depth int, format string, args ...interface{}) {
	if CustomSplitLogger != nil {
		CustomSplitLogger(depth, format, args...)
	}
}

// normalizeMonicPrimitive scales a polynomial so its coefficient content is 1
// and its leading coefficient is 1. Constants and zero are returned unchanged.
func NormalizeMonicPrimitive(p *PolyOverField) (*PolyOverField, error) {
	if p == nil {
		return nil, fmt.Errorf("normalize: nil polynomial")
	}
	if p.IsZero() || p.Degree() <= 0 {
		return p, nil
	}

	prim, err := p.PrimitivePart()
	if err != nil {
		return nil, err
	}

	lc := prim.LeadingCoeff()
	if lc.IsZero() || lc.IsOne() {
		return prim, nil
	}

	return prim.DivByCoeff(lc)
}

// PolyPow returns p^exp for exp >= 0.
func PolyPow(p *PolyOverField, exp int) *PolyOverField {
	if exp <= 0 {
		return NewPolyOverFieldConst(NewRationalOne())
	}
	result := NewPolyOverFieldConst(NewRationalOne())
	for i := 0; i < exp; i++ {
		result = result.Mul(p)
	}
	return result
}

// CustomSplitFactor implements the SplitFactor algorithm from Bronstein's
// "Symbolic Integration I" (Algorithm 3.2, page 100).
//
// Given a polynomial p in k[t] and a derivation D on k(t), it returns (pn, ps)
// such that p = pn * ps, where:
//   - ps is special (every irreducible factor of ps divides its own derivative under D)
//   - every squarefree factor of pn is normal (coprime with its derivative under D)
//
// The algorithm uses the optimized approach: S = gcd(p, D(p)) / gcd(p, p')
// where p' = dp/dt is the formal derivative.
//
// By Corollary 3.1.3 in Bronstein, gcd(p, p') | gcd(p, D(p)) for any derivation D.
// However, due to coefficient field complications in nested extensions, this
// divisibility may not hold exactly in computed form. In such cases, the algorithm
// falls back to the simpler recursive approach using g = gcd(p, D(p)) directly.
func CustomSplitFactor(p *PolyOverField, D CustomDerivFunc) (*PolyOverField, *PolyOverField, error) {
	depth := int(customSplitDepth.Add(1)) - 1
	logSplit(depth, "[SplitFactor] depth=%d input p=%s", depth, p)
	defer func() {
		logSplit(depth, "[SplitFactor] depth=%d complete", depth)
		customSplitDepth.Add(-1)
	}()

	// Handle nil or zero polynomial
	if p == nil || p.IsZero() {
		logSplit(depth, "[SplitFactor] p is nil or zero, returning (0, 1)")
		return NewPolyOverFieldZero(), NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Handle constant polynomial (degree 0 in main variable)
	// Constants are considered normal since gcd(c, D(c)) is at most c itself,
	// and for most derivations D(c) = 0 for constants c in k.
	if p.Degree() <= 0 {
		logSplit(depth, "[SplitFactor] p is constant (degree=%d), returning (p, 1)", p.Degree())
		return p, NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Compute D(p) - the derivative under the given derivation
	Dp, err := D(p)
	if err != nil {
		logSplit(depth, "[SplitFactor] D(p) failed: %v", err)
		return nil, nil, fmt.Errorf("derivation failed: %w", err)
	}
	logSplit(depth, "[SplitFactor] D(p) = %s", Dp)

	// If D(p) = 0, then p is constant under D.
	// This can happen when p only involves constants of the derivation.
	// In this case, gcd(p, D(p)) = gcd(p, 0) = p, but we treat p as normal
	// since it doesn't contribute logarithmic terms to integrals.
	if Dp.IsZero() {
		logSplit(depth, "[SplitFactor] D(p) = 0, p is constant under D, returning (p, 1)")
		return p, NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Compute g1 = gcd(p, D(p))
	// This captures factors that are either:
	// 1. Repeated in p (multiplicity > 1), OR
	// 2. Special (divide their own derivative under D)
	g1, err := PolyGCD(p, Dp)
	if err != nil {
		logSplit(depth, "[SplitFactor] gcd(p, Dp) failed: %v", err)
		return nil, nil, fmt.Errorf("gcd(p, Dp) failed: %w", err)
	}
	g1, err = NormalizeMonicPrimitive(g1)
	if err != nil {
		logSplit(depth, "[SplitFactor] normalize g1 failed: %v", err)
		return nil, nil, fmt.Errorf("normalize gcd(p, Dp) failed: %w", err)
	}
	logSplit(depth, "[SplitFactor] g1 = gcd(p, Dp) = %s", g1)

	// If g1 is a unit (degree 0), then p is completely normal
	// (no repeated factors and no special factors)
	if g1.Degree() <= 0 {
		logSplit(depth, "[SplitFactor] g1 is unit (degree=%d), p is completely normal", g1.Degree())
		return p, NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Compute dp/dt - the formal derivative with respect to main variable
	dpdt, err := p.Differentiate()
	if err != nil {
		logSplit(depth, "[SplitFactor] dp/dt failed: %v", err)
		return nil, nil, fmt.Errorf("differentiation failed: %w", err)
	}
	logSplit(depth, "[SplitFactor] dp/dt = %s", dpdt)

	// Compute g2 = gcd(p, dp/dt)
	// This captures factors that are repeated in p (multiplicity > 1)
	g2, err := PolyGCD(p, dpdt)
	if err != nil {
		logSplit(depth, "[SplitFactor] gcd(p, dp/dt) failed: %v", err)
		return nil, nil, fmt.Errorf("gcd(p, dp/dt) failed: %w", err)
	}
	g2, err = NormalizeMonicPrimitive(g2)
	if err != nil {
		logSplit(depth, "[SplitFactor] normalize g2 failed: %v", err)
		return nil, nil, fmt.Errorf("normalize gcd(p, dp/dt) failed: %w", err)
	}
	logSplit(depth, "[SplitFactor] g2 = gcd(p, dp/dt) = %s", g2)

	// Try the optimized Bronstein approach: S = g1 / g2
	// S contains the special factors that are NOT explained by multiplicity.
	// By Corollary 3.1.3, g2 | g1, so this division should be exact.
	var S *PolyOverField
	var useSimpleFallback bool

	if g2.Degree() <= 0 {
		// g2 is a unit, so S = g1 (up to units)
		S = g1
		logSplit(depth, "[SplitFactor] g2 is unit, S = g1 = %s", S)
	} else {
		S_tmp, rem, divErr := PolyDivide(g1, g2)
		if divErr != nil {
			logSplit(depth, "[SplitFactor] g1/g2 division error: %v, falling back to simple recursion", divErr)
			useSimpleFallback = true
		} else if !rem.IsZero() {
			// Division not exact - this can happen due to coefficient field complications
			// in nested differential extensions. Fall back to simpler algorithm.
			logSplit(depth, "[SplitFactor] g1/g2 has non-zero remainder: %s, falling back to simple recursion", rem)
			useSimpleFallback = true
		} else {
			S = S_tmp
			S, err = NormalizeMonicPrimitive(S)
			if err != nil {
				logSplit(depth, "[SplitFactor] normalize S failed: %v", err)
				return nil, nil, fmt.Errorf("normalize S failed: %w", err)
			}
			logSplit(depth, "[SplitFactor] S = g1/g2 = %s", S)
		}
	}

	// Fallback: use simple recursive algorithm with g1 = gcd(p, D(p))
	// This is less efficient (more recursive calls) but always correct.
	if useSimpleFallback {
		logSplit(depth, "[SplitFactor] using simple fallback: recurse with g1 = gcd(p, Dp)")
		return customSplitFactorSimple(p, g1, D, depth)
	}

	// If S is a unit, all common factors are due to multiplicity (not specialness)
	// so p is normal
	if S.Degree() <= 0 {
		logSplit(depth, "[SplitFactor] S is unit (degree=%d), p is normal", S.Degree())
		return p, NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// S contains special factors. Divide p by S and recurse.
	p1, rem, err := PolyDivide(p, S)
	if err != nil {
		logSplit(depth, "[SplitFactor] p/S failed: %v", err)
		return nil, nil, fmt.Errorf("p/S failed: %w", err)
	}
	if !rem.IsZero() {
		// This shouldn't happen if S | p, but handle gracefully
		logSplit(depth, "[SplitFactor] p/S has remainder: %s, falling back to simple recursion", rem)
		return customSplitFactorSimple(p, g1, D, depth)
	}
	logSplit(depth, "[SplitFactor] p1 = p/S = %s", p1)

	// Recurse on p/S to find remaining normal/special factors
	logSplit(depth, "[SplitFactor] recurse with p1 = p/S")
	qn, qs, err := CustomSplitFactor(p1, D)
	if err != nil {
		logSplit(depth, "[SplitFactor] recursive call failed: %v", err)
		return nil, nil, err
	}
	logSplit(depth, "[SplitFactor] recursion returned qn=%s, qs=%s", qn, qs)

	// Combine: S goes to the special part
	resultSpecial := S.Mul(qs)
	logSplit(depth, "[SplitFactor] final pn=%s, ps=%s", qn, resultSpecial)
	return qn, resultSpecial, nil
}

// customSplitFactorSimple implements the simpler recursive SplitFactor algorithm.
// This is used as a fallback when the optimized g1/g2 approach fails.
//
// Algorithm: Given g = gcd(p, D(p)):
//   - If deg(g) = 0, p is normal → return (p, 1)
//   - Otherwise, recurse on p/g and accumulate g into special part
func customSplitFactorSimple(p, g *PolyOverField, D CustomDerivFunc, depth int) (*PolyOverField, *PolyOverField, error) {
	logSplit(depth, "[SplitFactor-Simple] p=%s, g=%s", p, g)

	// If g is a unit, p is completely normal
	if g.Degree() <= 0 {
		logSplit(depth, "[SplitFactor-Simple] g is unit, p is normal")
		return p, NewPolyOverFieldConst(NewRationalOne()), nil
	}

	// Divide p by g
	p1, rem, err := PolyDivide(p, g)
	if err != nil {
		logSplit(depth, "[SplitFactor-Simple] p/g failed: %v", err)
		return nil, nil, fmt.Errorf("splitfactor-simple: p/g failed: %w", err)
	}
	if !rem.IsZero() {
		logSplit(depth, "[SplitFactor-Simple] p/g has non-zero remainder: %s", rem)
		return nil, nil, fmt.Errorf("splitfactor-simple: p/g not exact (gcd doesn't divide p)")
	}
	logSplit(depth, "[SplitFactor-Simple] p1 = p/g = %s", p1)

	// Handle trivial case: p1 is constant or trivial
	if p1.IsZero() || p1.Degree() <= 0 {
		logSplit(depth, "[SplitFactor-Simple] p1 is trivial, returning (p1, g)")
		return p1, g, nil
	}

	// Recurse on p1
	logSplit(depth, "[SplitFactor-Simple] recurse with p1")
	qn, qs, err := CustomSplitFactor(p1, D)
	if err != nil {
		logSplit(depth, "[SplitFactor-Simple] recursive call failed: %v", err)
		return nil, nil, err
	}
	logSplit(depth, "[SplitFactor-Simple] recursion returned qn=%s, qs=%s", qn, qs)

	// g contains factors that divide D(p), which includes special factors.
	// Accumulate g into the special part.
	resultSpecial := g.Mul(qs)
	logSplit(depth, "[SplitFactor-Simple] final pn=%s, ps=%s", qn, resultSpecial)
	return qn, resultSpecial, nil
}

// CustomSplitSquarefreeFactor implements the SplitSquarefreeFactor algorithm
// from the book (p. 102). It expects p's squarefree factors are with respect
// to d/dt, but uses the provided derivation D when computing gcd(pi, Dpi).
// It returns slices (N1..Nm) and (S1..Sm) where each pi = Ni*Si, and
// p = c * (N1^1 ... Nm^m) * (S1^1 ... Sm^m) with c = Squarefree(p)'s element 0 (the content of p
// times the unit the squarefree layers leave over, Ferratica-ol8n).
func CustomSplitSquarefreeFactor(p *PolyOverField, D CustomDerivFunc) ([]*PolyOverField, []*PolyOverField, *PolyOverField, error) {
	if p == nil {
		return nil, nil, nil, fmt.Errorf("split squarefree: nil polynomial")
	}

	logSplit(0, "[SplitSquarefree] input p=%s", p)
	factors, err := Squarefree(p)
	if err != nil {
		logSplit(0, "[SplitSquarefree] squarefree failed: %v", err)
		return nil, nil, nil, fmt.Errorf("squarefree failed: %w", err)
	}
	if len(factors) <= 1 {
		logSplit(0, "[SplitSquarefree] p has no nontrivial squarefree factors")
		return nil, nil, nil, nil
	}
	content := factors[0]

	// Squarefree's identity p = factors[0] * prod factors[i]^i is EXACT (Ferratica-ol8n):
	// element 0 is the content times the unit the field-normalized gcds leave over. Before that
	// fix the reconstruction below was off by a constant for non-monic input with a multiplicity
	// layer and the "unit factor" adjustment compensated; it is now a no-op and kept as a
	// DEFENSIVE check that the layers still multiply back to p.
	rebuild := content
	for i := 1; i < len(factors); i++ {
		rebuild = rebuild.Mul(PolyPow(factors[i], i))
	}
	if !rebuild.Sub(p).IsZero() {
		logSplit(0, "[SplitSquarefree] WARNING: squarefree reconstruction mismatch: diff=%s", rebuild.Sub(p))
		if q, rem, err := PolyDivide(p, rebuild); err == nil && rem.IsZero() && q.Degree() <= 0 {
			logSplit(0, "[SplitSquarefree] adjusting content by unit factor %s", q)
			content = content.Mul(q)
			rebuild = rebuild.Mul(q)
			if rebuild.Sub(p).IsZero() {
				logSplit(0, "[SplitSquarefree] reconstruction fixed after unit adjustment")
			} else {
				logSplit(0, "[SplitSquarefree] still mismatched after adjustment: diff=%s", rebuild.Sub(p))
			}
		}
	}

	var Ns []*PolyOverField
	var Ss []*PolyOverField
	for i := 1; i < len(factors); i++ {
		pi := factors[i]
		logSplit(0, "[SplitSquarefree] p_%d = %s", i, pi)

		Dpi, err := D(pi)
		if err != nil {
			logSplit(0, "[SplitSquarefree] D(p_%d) failed: %v", i, err)
			return nil, nil, nil, fmt.Errorf("derivation of p_%d failed: %w", i, err)
		}
		logSplit(0, "[SplitSquarefree] D(p_%d) = %s", i, Dpi)

		Si, err := PolyGCD(pi, Dpi)
		if err != nil {
			logSplit(0, "[SplitSquarefree] gcd(p_%d, Dp_%d) failed: %v", i, i, err)
			return nil, nil, nil, fmt.Errorf("gcd(p_%d, Dp_%d) failed: %w", i, i, err)
		}
		logSplit(0, "[SplitSquarefree] S_%d = %s", i, Si)

		Ni, rem, err := PolyDivide(pi, Si)
		if err != nil {
			logSplit(0, "[SplitSquarefree] p_%d/S_%d failed: %v", i, i, err)
			return nil, nil, nil, fmt.Errorf("p_%d/S_%d failed: %w", i, i, err)
		}
		if !rem.IsZero() {
			logSplit(0, "[SplitSquarefree] p_%d/S_%d remainder not zero: %s", i, i, rem)
			return nil, nil, nil, fmt.Errorf("p_%d/S_%d not exact", i, i)
		}
		logSplit(0, "[SplitSquarefree] N_%d = %s", i, Ni)

		if diff := Ni.Mul(Si).Sub(pi); !diff.IsZero() {
			logSplit(0, "[SplitSquarefree] WARNING: N_%d * S_%d != p_%d: diff=%s", i, i, i, diff)
		}

		Ns = append(Ns, Ni)
		Ss = append(Ss, Si)
	}

	return Ns, Ss, content, nil
}

// customSplitDepth only feeds the indentation of logSplit. It is atomic because concurrent
// integrations run CustomSplitFactor at the same time (Ferratica-ww4p6).
var customSplitDepth atomic.Int64
