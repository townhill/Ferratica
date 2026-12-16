package algebraic

// Reduction of a Miller generator to Trager's single principal generator.
//
// Trager Ch. 6 (Trager/images/Chapter 6/page_279.png, p.281) computes ONE function per element of a
// ℚ-basis for the residues, and §6.1 characterises it sharply: the generator of a degree-zero
// principal divisor is "uniquely determined up to a scaling by a constant". Theorem 6.3
// (page_280.png, p.282) obtains it as the element of a normal basis for the ideal of multiples
// of D that is regular at infinity — a reduced, canonical function.
//
// MillerGeneratorOverK instead returns g as an unevaluated product ∏ f^e of chord/tangent lines
// and verticals. That product is a correct generator but a wildly redundant representation: the
// chain TELESCOPES, because consecutive Miller steps share lines and verticals, and div(g) is
// supported on only a handful of points with small multiplicities. On
// ∫(1-x³)^(1/3)/(1-x+x²)dx the four generators carry 27, 15, 7 and 7 factors for divisors
// supported on at most nine points.
//
// This file performs the cancellation the product defers. Every Miller factor is a function of
// the shape (X − x0) or (Y − λX − c) on the Weierstrass model Y² = X³ + b, so the whole product
// lives in
//
//	(Num0(X) + Num1(X)·Y) / Den(X),   Num0, Num1, Den ∈ K[X]
//
// and the telescoping is exactly gcd cancellation in K[X]. Multiplying there — rather than after
// pulling each factor back to the y^n = M(x) model — keeps the coefficients in the number field
// K instead of in rational functions of x, which is what makes the reduction tractable at all:
// a naive product of the pulled-back factors does not terminate.

import (
	"fmt"
	"math/big"
	"os"
	"time"

	"ferratica/polynomial"
)

// reducedGeneratorEmissionEnabled gates the single-generator emission below. DEFAULT OFF.
//
// EXPLICIT OVERRIDE (CLAUDE.md §7). The reduction itself is correct and does what Trager
// describes: on ∫(1-x³)^(1/3)/(1-x+x²)dx it turns generators of 27, 15, 7 and 7 Miller factors
// into single functions of degree 6/4/6, 4/2/4, 3/1/3 and 3/1/3, and the emission then produces
// 4 log terms — one per element of the ℚ-basis for the residues (Ch. 6 p.281) — instead of 20.
//
// The emitted terms DO pass the exact derivative gate. They did not originally: the tower
// inverse in K(x)[y,z]/(minimal polynomial, P) was reachable only for the normalized coefficient
// c(z) = z, so every generalized-coefficient factor of this path was diverted to the direct
// solve over the coefficient field, and the run did not return in 15 minutes. Generalizing
// algebraicDLogTraceByTowerInverse to accept any c(z) closed that; see
// dlog_trace_route_equivalence_test.go for the guard that the two routes still agree exactly.
//
// WHAT IS INCOMPLETE: cost, not correctness. The gated path takes ~156s on this integrand
// against ~19s for the default factored emission — roughly 8x — because it constructs exact
// local expansions at every place and runs the tower inverse on dense arguments. Nothing about
// the mathematics is provisional; the answer is 4 log terms at 2,060 characters with a clean
// derivative proof, where the default emits 20 terms at 20,153 characters.
//
// WHAT FLIPPING THE DEFAULT NEEDS: enough of that gap closed that the compact path is not a
// regression for the integrands that currently take the fast route. Until then the default keeps
// the factored emission, and this gate is how the compact one is exercised.
func reducedGeneratorEmissionEnabled() bool {
	v := os.Getenv("BL_REDUCED_GENERATOR")
	return v != "" && v != "0" && v != "false" && v != "off"
}

// kxK is a dense univariate polynomial over K: index i holds the coefficient of X^i as an
// sf coordinate vector. Trailing zero entries are allowed; use kxKDeg for the true degree.
type kxK [][]*big.Rat

func kxKDeg(sf *polynomial.SplitField, p kxK) int {
	for i := len(p) - 1; i >= 0; i-- {
		if p[i] != nil && !sf.IsZeroVec(p[i]) {
			return i
		}
	}
	return -1
}

func kxKIsZero(sf *polynomial.SplitField, p kxK) bool { return kxKDeg(sf, p) < 0 }

func kxKAdd(sf *polynomial.SplitField, a, b kxK) kxK {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(kxK, n)
	for i := 0; i < n; i++ {
		var acc []*big.Rat
		if i < len(a) && a[i] != nil {
			acc = cloneRatVector(a[i])
		} else {
			acc = sf.Scalar(new(big.Rat))
		}
		if i < len(b) && b[i] != nil {
			acc = kVecAdd(acc, b[i])
		}
		out[i] = acc
	}
	return out
}

func kxKNeg(sf *polynomial.SplitField, a kxK) kxK {
	out := make(kxK, len(a))
	minusOne := big.NewRat(-1, 1)
	for i := range a {
		if a[i] == nil {
			out[i] = sf.Scalar(new(big.Rat))
			continue
		}
		out[i] = kVecScale(minusOne, a[i])
	}
	return out
}

func kxKMul(sf *polynomial.SplitField, a, b kxK) (kxK, bool) {
	da, db := kxKDeg(sf, a), kxKDeg(sf, b)
	if da < 0 || db < 0 {
		return kxK{sf.Scalar(new(big.Rat))}, true
	}
	out := make(kxK, da+db+1)
	for i := range out {
		out[i] = sf.Scalar(new(big.Rat))
	}
	for i := 0; i <= da; i++ {
		if a[i] == nil || sf.IsZeroVec(a[i]) {
			continue
		}
		for j := 0; j <= db; j++ {
			if b[j] == nil || sf.IsZeroVec(b[j]) {
				continue
			}
			prod, ok := sf.Mul(a[i], b[j])
			if !ok {
				return nil, false
			}
			out[i+j] = kVecAdd(out[i+j], prod)
		}
	}
	return out, true
}

func kxKScaleVec(sf *polynomial.SplitField, a kxK, c []*big.Rat) (kxK, bool) {
	out := make(kxK, len(a))
	for i := range a {
		if a[i] == nil || sf.IsZeroVec(a[i]) {
			out[i] = sf.Scalar(new(big.Rat))
			continue
		}
		prod, ok := sf.Mul(a[i], c)
		if !ok {
			return nil, false
		}
		out[i] = prod
	}
	return out, true
}

func kxKShift(sf *polynomial.SplitField, a kxK, k int) kxK {
	if k <= 0 {
		return a
	}
	out := make(kxK, len(a)+k)
	for i := 0; i < k; i++ {
		out[i] = sf.Scalar(new(big.Rat))
	}
	copy(out[k:], a)
	return out
}

// kxKDivMod computes a = q·b + r with deg r < deg b, over the field K.
func kxKDivMod(sf *polynomial.SplitField, a, b kxK) (kxK, kxK, bool) {
	db := kxKDeg(sf, b)
	if db < 0 {
		return nil, nil, false
	}
	lcInv, ok := sf.Inv(b[db])
	if !ok {
		return nil, nil, false
	}
	rem := make(kxK, len(a))
	for i := range a {
		if a[i] == nil {
			rem[i] = sf.Scalar(new(big.Rat))
			continue
		}
		rem[i] = cloneRatVector(a[i])
	}
	da := kxKDeg(sf, rem)
	if da < db {
		return kxK{sf.Scalar(new(big.Rat))}, rem, true
	}
	quo := make(kxK, da-db+1)
	for i := range quo {
		quo[i] = sf.Scalar(new(big.Rat))
	}
	for {
		dr := kxKDeg(sf, rem)
		if dr < db {
			break
		}
		factor, ok := sf.Mul(rem[dr], lcInv)
		if !ok {
			return nil, nil, false
		}
		quo[dr-db] = factor
		scaled, ok := kxKScaleVec(sf, b, factor)
		if !ok {
			return nil, nil, false
		}
		rem = kxKAdd(sf, rem, kxKNeg(sf, kxKShift(sf, scaled, dr-db)))
		if kxKDeg(sf, rem) >= dr {
			return nil, nil, false // no progress: guard against a non-terminating loop
		}
	}
	return quo, rem, true
}

// kxKGCD returns the monic gcd of a and b over K[X].
func kxKGCD(sf *polynomial.SplitField, a, b kxK) (kxK, bool) {
	x, y := a, b
	for !kxKIsZero(sf, y) {
		_, r, ok := kxKDivMod(sf, x, y)
		if !ok {
			return nil, false
		}
		x, y = y, r
	}
	if kxKIsZero(sf, x) {
		return kxK{sf.One()}, true
	}
	return kxKMonic(sf, x)
}

func kxKMonic(sf *polynomial.SplitField, a kxK) (kxK, bool) {
	d := kxKDeg(sf, a)
	if d < 0 {
		return a, true
	}
	inv, ok := sf.Inv(a[d])
	if !ok {
		return nil, false
	}
	return kxKScaleVec(sf, a, inv)
}

// ecRatFuncK is the function (Num0(X) + Num1(X)·Y) / Den(X) on the Weierstrass curve
// Y² = X³ + curveB over K.
type ecRatFuncK struct {
	Num0, Num1, Den kxK
}

// ecCurvePolyK is X³ + b, the value of Y².
func ecCurvePolyK(sf *polynomial.SplitField, b []*big.Rat) kxK {
	zero := sf.Scalar(new(big.Rat))
	return kxK{cloneRatVector(b), zero, zero, sf.One()}
}

func ecRatFuncKOne(sf *polynomial.SplitField) *ecRatFuncK {
	zero := sf.Scalar(new(big.Rat))
	return &ecRatFuncK{Num0: kxK{sf.One()}, Num1: kxK{zero}, Den: kxK{sf.One()}}
}

// mul multiplies two functions on E, folding Y² back to X³ + b.
func (f *ecRatFuncK) mul(sf *polynomial.SplitField, curve kxK, g *ecRatFuncK) (*ecRatFuncK, bool) {
	a0b0, ok1 := kxKMul(sf, f.Num0, g.Num0)
	a1b1, ok2 := kxKMul(sf, f.Num1, g.Num1)
	a0b1, ok3 := kxKMul(sf, f.Num0, g.Num1)
	a1b0, ok4 := kxKMul(sf, f.Num1, g.Num0)
	den, ok5 := kxKMul(sf, f.Den, g.Den)
	if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
		return nil, false
	}
	a1b1c, ok := kxKMul(sf, a1b1, curve)
	if !ok {
		return nil, false
	}
	return &ecRatFuncK{
		Num0: kxKAdd(sf, a0b0, a1b1c),
		Num1: kxKAdd(sf, a0b1, a1b0),
		Den:  den,
	}, true
}

// inv inverts a function on E by rationalizing with the hyperelliptic conjugate:
// 1/((A0+A1·Y)/D) = D·(A0−A1·Y) / (A0² − A1²·(X³+b)).
func (f *ecRatFuncK) inv(sf *polynomial.SplitField, curve kxK) (*ecRatFuncK, bool) {
	a0sq, ok1 := kxKMul(sf, f.Num0, f.Num0)
	a1sq, ok2 := kxKMul(sf, f.Num1, f.Num1)
	if !ok1 || !ok2 {
		return nil, false
	}
	a1sqc, ok := kxKMul(sf, a1sq, curve)
	if !ok {
		return nil, false
	}
	norm := kxKAdd(sf, a0sq, kxKNeg(sf, a1sqc))
	if kxKIsZero(sf, norm) {
		return nil, false
	}
	n0, ok3 := kxKMul(sf, f.Den, f.Num0)
	n1, ok4 := kxKMul(sf, f.Den, kxKNeg(sf, f.Num1))
	if !ok3 || !ok4 {
		return nil, false
	}
	return &ecRatFuncK{Num0: n0, Num1: n1, Den: norm}, true
}

// reduce cancels the common K[X] factor of the numerator pair and the denominator, then makes
// the denominator monic. This is where the Miller chain's telescoping actually happens; the
// leftover constant is harmless, since scaling a logarithm's argument only shifts it by a
// constant of integration.
func (f *ecRatFuncK) reduce(sf *polynomial.SplitField) (*ecRatFuncK, bool) {
	g, ok := kxKGCD(sf, f.Num0, f.Num1)
	if !ok {
		return nil, false
	}
	g, ok = kxKGCD(sf, g, f.Den)
	if !ok {
		return nil, false
	}
	out := &ecRatFuncK{Num0: f.Num0, Num1: f.Num1, Den: f.Den}
	if kxKDeg(sf, g) > 0 {
		n0, r0, ok0 := kxKDivMod(sf, f.Num0, g)
		n1, r1, ok1 := kxKDivMod(sf, f.Num1, g)
		dd, rd, okd := kxKDivMod(sf, f.Den, g)
		if !ok0 || !ok1 || !okd ||
			!kxKIsZero(sf, r0) || !kxKIsZero(sf, r1) || !kxKIsZero(sf, rd) {
			return nil, false
		}
		out = &ecRatFuncK{Num0: n0, Num1: n1, Den: dd}
	}
	d := kxKDeg(sf, out.Den)
	if d < 0 {
		return nil, false
	}
	inv, ok := sf.Inv(out.Den[d])
	if !ok {
		return nil, false
	}
	n0, ok0 := kxKScaleVec(sf, out.Num0, inv)
	n1, ok1 := kxKScaleVec(sf, out.Num1, inv)
	dd, okd := kxKScaleVec(sf, out.Den, inv)
	if !ok0 || !ok1 || !okd {
		return nil, false
	}
	return &ecRatFuncK{Num0: n0, Num1: n1, Den: dd}, true
}

// reducedMillerGeneratorK multiplies out ∏ factor^Exp on Y² = X³ + b and returns the single
// reduced function — Trager's principal generator, up to the constant §6.1 allows.
func reducedMillerGeneratorK(
	sf *polynomial.SplitField,
	curveB []*big.Rat,
	factors []ecFactorK,
) (*ecRatFuncK, bool) {
	curve := ecCurvePolyK(sf, curveB)
	acc := ecRatFuncKOne(sf)
	zero := sf.Scalar(new(big.Rat))

	for _, factor := range factors {
		if factor.Exp == 0 {
			continue
		}
		var base *ecRatFuncK
		if factor.Vertical {
			// X - X0
			base = &ecRatFuncK{
				Num0: kxK{kVecScale(big.NewRat(-1, 1), factor.X0), sf.One()},
				Num1: kxK{zero},
				Den:  kxK{sf.One()},
			}
		} else {
			// Y - Lam·X - C
			base = &ecRatFuncK{
				Num0: kxK{kVecScale(big.NewRat(-1, 1), factor.C), kVecScale(big.NewRat(-1, 1), factor.Lam)},
				Num1: kxK{sf.One()},
				Den:  kxK{sf.One()},
			}
		}
		e := factor.Exp
		if e < 0 {
			inv, ok := base.inv(sf, curve)
			if !ok {
				return nil, false
			}
			base, e = inv, -e
		}
		for i := 0; i < e; i++ {
			t0 := time.Now()
			next, ok := acc.mul(sf, curve, base)
			if !ok {
				return nil, false
			}
			tMul := time.Since(t0)
			// Reduce after every step: the intermediate degrees are what the deferred
			// cancellation would otherwise let grow without bound.
			t1 := time.Now()
			acc, ok = next.reduce(sf)
			mrlDebugf("  reduce step: mul=%s reduce=%s -> n0=%d n1=%d den=%d ok=%v",
				tMul, time.Since(t1), kxKDeg(sf, acc.Num0), kxKDeg(sf, acc.Num1), kxKDeg(sf, acc.Den), ok)
			if !ok {
				return nil, false
			}
		}
	}
	out, ok := acc.reduce(sf)
	mrlDebugf("reducedMillerGenerator DONE ok=%v n0=%d n1=%d den=%d", ok, kxKDeg(sf, out.Num0), kxKDeg(sf, out.Num1), kxKDeg(sf, out.Den))
	return out, ok
}

// ecModelCoordinates returns the images ξ, η of the Weierstrass coordinates X and Y in the
// original y^n = M(x) function field, as elements of ext.
//
// These are exactly the substitutions ecFactorToModelArgument applies per factor; extracting
// them once lets an ARBITRARY polynomial in X and Y be pulled back, not just a line or a
// vertical.
func ecModelCoordinates(
	model *genus1WeierstrassModel,
	ext *AlgebraicExtension,
) (xi, eta *polynomial.PolyOverField, ok bool) {
	if model == nil || ext == nil {
		return nil, nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar(ext.BaseVar)
	yOne := polynomial.NewRationalOne()

	switch model.kind {
	case g1ModelDirect:
		// X = y, Y = x + shift
		xi = polynomial.NewPolyOverFieldMonomial(ext.ExtVar, yOne, 1)
		eta = polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(x.Add(polynomial.NewPolyConst(model.shift)), one))
		return xi, eta, true

	case g1ModelSquared:
		// X = (q/M)·y², Y = x + shift, with q = x² + qb·x + qc
		M, okM := extensionRadicand(ext)
		if !okM || M == nil || M.IsZero() {
			return nil, nil, false
		}
		q := x.Mul(x).
			Add(x.Mul(polynomial.NewPolyConst(model.qb))).
			Add(polynomial.NewPolyConst(model.qc))
		xi = polynomial.NewPolyOverFieldMonomial(ext.ExtVar, polynomial.NewRationalFunc(q, M), 2)
		eta = polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(x.Add(polynomial.NewPolyConst(model.shift)), one))
		return xi, eta, true

	case g1ModelCubic:
		// X = (4C/yScale)·y/(x−cr), Y = 4C·(2C + B·(x−cr))/(x−cr)
		xp := x.Sub(polynomial.NewPolyConst(model.cr))
		fourC := new(big.Rat).Mul(big.NewRat(4, 1), model.cC)
		yScale := model.yScale
		if yScale == nil || yScale.Sign() == 0 {
			yScale = big.NewRat(1, 1)
		}
		yCoeff := new(big.Rat).Quo(fourC, yScale)
		xi = polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
			polynomial.NewRationalFunc(polynomial.NewPolyConst(yCoeff), xp), 1)
		inner := polynomial.NewPolyConst(new(big.Rat).Mul(big.NewRat(2, 1), model.cC)).
			Add(xp.Mul(polynomial.NewPolyConst(model.cB)))
		eta = polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(inner.Mul(polynomial.NewPolyConst(fourC)), xp))
		return xi, eta, true

	case g1ModelSqrtCubic:
		// X = c*x + shift, Y = c*y   (c = coordScale, 1 for a monic radicand)
		c := model.modelCoordScale()
		xi = polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(
				x.Mul(polynomial.NewPolyConst(c)).Add(polynomial.NewPolyConst(model.shift)), one))
		eta = polynomial.NewPolyOverFieldMonomial(ext.ExtVar,
			polynomial.NewRationalFunc(polynomial.NewPolyConst(c), one), 1)
		return xi, eta, true
	}
	return nil, nil, false
}

// evalKxKAtModel evaluates Σ_i c_i·X^i in the original function field, with each K-coefficient
// carried through toPoly into the RootSum parameter.
func evalKxKAtModel(
	p kxK,
	sf *polynomial.SplitField,
	xi *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	toPoly func([]*big.Rat) (*polynomial.PolyMV, bool),
	zMod *polynomial.PolyMV,
) (*AlgebraicFunction, bool) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	d := kxKDeg(sf, p)
	if d < 0 {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), true
	}
	xiFunc := NewAlgebraicFunction(xi, ext)
	acc := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	// Horner keeps the number of function-field multiplications linear in the degree.
	//
	// Reducing modulo the RootSum parameter's minimal polynomial after every step is what makes
	// this affordable. The K-coefficients arrive as z-polynomials of degree < d, and each
	// multiplication adds their degrees; left unreduced the parameter degree reaches 30+ within
	// a few steps and the field inversion below never returns.
	for i := d; i >= 0; i-- {
		acc = acc.Mul(xiFunc)
		if p[i] != nil && !sf.IsZeroVec(p[i]) {
			cPoly, ok := toPoly(p[i])
			if !ok {
				return nil, false
			}
			acc = acc.Add(NewAlgebraicFunction(
				polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(cPoly, one)), ext))
		}
		if zMod != nil {
			acc = NewAlgebraicFunction(reducePolyOverFieldMod(acc.Rep, zMod), ext)
		}
	}
	return acc, true
}

// ecRatFuncToModelArgument pulls the reduced generator back to the y^n = M(x) function field as
// a single log argument (Num0(ξ) + Num1(ξ)·η) / Den(ξ).
func ecRatFuncToModelArgument(
	g *ecRatFuncK,
	sf *polynomial.SplitField,
	model *genus1WeierstrassModel,
	ext *AlgebraicExtension,
	toPoly func([]*big.Rat) (*polynomial.PolyMV, bool),
	k *kArith,
) (*polynomial.PolyOverField, bool) {
	if k == nil || k.P == nil {
		return nil, false
	}
	if model != nil && model.kind == g1ModelCubicOverK {
		// x' = x − r(z) has z-dependent denominators: see cubic_model_over_k_pullback.go.
		return ecRatFuncToModelArgumentOverK(g, sf, model, ext, toPoly, k)
	}
	zMod := polyOverFieldToPolyMV(k.P)
	xi, eta, ok := ecModelCoordinates(model, ext)
	if !ok {
		return nil, false
	}
	tEval := time.Now()
	n0, ok0 := evalKxKAtModel(g.Num0, sf, xi, ext, toPoly, zMod)
	n1, ok1 := evalKxKAtModel(g.Num1, sf, xi, ext, toPoly, zMod)
	den, okd := evalKxKAtModel(g.Den, sf, xi, ext, toPoly, zMod)
	mrlDebugf("pullback: eval took %s", time.Since(tEval))
	if !ok0 || !ok1 || !okd {
		return nil, false
	}
	num := n0.Add(n1.Mul(NewAlgebraicFunction(eta, ext)))
	if zMod != nil {
		num = NewAlgebraicFunction(reducePolyOverFieldMod(num.Rep, zMod), ext)
	}
	if num.Rep == nil || num.Rep.IsZero() {
		return nil, false
	}
	if den.Rep == nil || den.Rep.IsZero() {
		return nil, false
	}
	// One field inversion per GENERATOR, where the factored emission paid one per factor.
	tInv := time.Now()
	adj, N, okAdj := radicalAdjugate(den, k)
	mrlDebugf("pullback: adjugate took %s ok=%v", time.Since(tInv), okAdj)
	if !okAdj {
		return nil, false
	}
	tM := time.Now()
	// num/den = num·adj/N, and N carries no extension variable, so dividing by it is a scaling
	// of the RationalFunc coefficients rather than a field inversion.
	out := num.Mul(adj)
	if zMod != nil {
		out = NewAlgebraicFunction(reducePolyOverFieldMod(out.Rep, zMod), ext)
	}
	out = out.Scale(k.red(polynomial.NewRationalOne().Div(N)))
	if zMod != nil {
		out = NewAlgebraicFunction(reducePolyOverFieldMod(out.Rep, zMod), ext)
	}
	// Cancel each coefficient's own numerator/denominator gcd. The pullback multiplies by the
	// adjugate and divides by the norm, both of which carry large powers of the model's
	// denominator (x − cr for the cubic model), and those cancel almost entirely. Left in place
	// they make the downstream exact derivative verification intractable.
	//
	// Only a per-coefficient cancellation is sound here: scaling the whole argument by a
	// function of x would change the logarithm by a non-constant, so no content may be pulled
	// out across coefficients.
	rep := simplifyRationalCoeffsOfPolyOverField(out.Rep)
	mrlDebugf("pullback: final mul took %s", time.Since(tM))
	if rep == nil || rep.IsZero() {
		return nil, false
	}
	return rep, true
}

// radicalAdjugate returns (adj, N) with u·adj = N and N free of the extension variable, for a
// pure radical extension y^n = M. It is the classical adjugate identity, so it costs a handful
// of multiplications and NO elimination.
//
// This is what lets the pulled-back generator be emitted without a field inversion at all: N
// lands in the RationalFunc coefficients, which already carry denominators in x, so
// num/den becomes (num·adj)·(1/N) — a scaling. Both AlgebraicFunction.Inv and a
// reduction-aware Gauss-Jordan blow up here instead, because eliminating over K(x) with a
// degree-6 number field K grows the rational functions in x faster than the reduction shrinks
// the parameter.
//
// Scope is n ∈ {2,3}, which is every model the elementary-generator path can reach: the direct,
// squared and cubic Weierstrass models all come from a CUBIC radical, and the sqrt-of-cubic
// model from a quadratic one. Anything else declines.
func radicalAdjugate(u *AlgebraicFunction, k *kArith) (*AlgebraicFunction, *polynomial.RationalFunc, bool) {
	if u == nil || u.Rep == nil || u.Rep.IsZero() || k == nil {
		return nil, nil, false
	}
	ext := u.Extension
	n := ext.MinimalPoly.Degree()
	if n < 2 || n > 3 {
		return nil, nil, false
	}
	MPoly, okM := extensionRadicand(ext)
	if !okM || MPoly == nil {
		return nil, nil, false
	}
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	M := k.red(polynomial.NewRationalFunc(MPoly, one))
	if M == nil {
		return nil, nil, false
	}

	co := make([]*polynomial.RationalFunc, n)
	for i := range co {
		co[i] = polynomial.NewRationalZero()
	}
	if u.Rep.Const != nil && !u.Rep.Const.IsZero() {
		co[0] = k.red(u.Rep.Const)
	}
	for t := u.Rep.Head; t != nil; t = t.Next {
		if t.Exp < 0 || t.Exp >= n || t.Coeff == nil {
			continue
		}
		co[t.Exp] = k.red(t.Coeff)
	}
	for _, c := range co {
		if c == nil {
			return nil, nil, false
		}
	}
	mul := func(a, b *polynomial.RationalFunc) *polynomial.RationalFunc { return k.red(a.Mul(b)) }

	var adjCoeffs []*polynomial.RationalFunc
	var N *polynomial.RationalFunc
	if n == 2 {
		// u = A + B·y, y² = M:  adj = A − B·y,  N = A² − M·B².
		A, B := co[0], co[1]
		adjCoeffs = []*polynomial.RationalFunc{A, B.Neg()}
		N = k.red(mul(A, A).Sub(mul(M, mul(B, B))))
	} else {
		// u = A + B·y + C·y², y³ = M:
		//   adj = (A² − M·B·C) + (M·C² − A·B)·y + (B² − A·C)·y²
		//   N   = A³ + M·B³ + M²·C³ − 3·M·A·B·C
		A, B, C := co[0], co[1], co[2]
		adjCoeffs = []*polynomial.RationalFunc{
			k.red(mul(A, A).Sub(mul(M, mul(B, C)))),
			k.red(mul(M, mul(C, C)).Sub(mul(A, B))),
			k.red(mul(B, B).Sub(mul(A, C))),
		}
		three := polynomial.NewRationalConst(big.NewRat(3, 1))
		N = k.red(mul(A, mul(A, A)).
			Add(mul(M, mul(B, mul(B, B)))).
			Add(mul(mul(M, M), mul(C, mul(C, C)))).
			Sub(mul(three, mul(M, mul(A, mul(B, C))))))
	}
	if N == nil || N.IsZero() {
		return nil, nil, false
	}
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range adjCoeffs {
		if c == nil {
			return nil, nil, false
		}
		if c.IsZero() {
			continue
		}
		rep = rep.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, c, i))
	}
	if rep.IsZero() {
		return nil, nil, false
	}
	return NewAlgebraicFunction(rep, ext), N, true
}

// simplifyRationalCoeffsOfPolyOverField gcd-cancels every coefficient of p in place of leaving
// it as an unreduced quotient. The VALUE is unchanged, so this is purely a representation fix.
func simplifyRationalCoeffsOfPolyOverField(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	out := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		out = out.Add(polynomial.NewPolyOverFieldConst(p.Const.Simplify()))
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, t.Coeff.Simplify(), t.Exp))
	}
	return out
}

// emitElementaryGeneratorLogTermsOverKReduced is the single-generator emission described at the
// top of this file: one log term per element of the ℚ-basis for the residues, with the Miller
// chain multiplied out and cancelled first. Reachable only via reducedGeneratorEmissionEnabled;
// see that function for exactly what is incomplete.
func emitElementaryGeneratorLogTermsOverKReduced(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
) ([]LogTerm, string, bool, error) {
	sf := latticeBundle.Field.SF
	ext := basis.Extension
	d := sf.Dim
	if d < 2 || model == nil {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	zVar := emissionRootVar(ext)
	oneRF := polynomial.NewRationalConst(big.NewRat(1, 1))

	// ONE TERM PER GENERATOR — Trager Ch. 6 p.281 ("the log term associated with each element
	// of a Q-basis for the residues"), with the certified generator g_j reduced to the single
	// function §6.1 says it is, unique up to a constant.
	//
	// The previous emission kept g_j = ∏ f^e in FACTORED logarithmic form and emitted one
	// RootSum term per Miller factor, relying on
	//   (b_j/(n_j·s_j))·dlog(∏ f^e) = Σ_f (e_f·b_j/(n_j·s_j))·dlog(f).
	// That identity is true for the derivative but it is not Trager's answer: it multiplies the
	// term count by the length of the Miller chain (on ∫(1-x³)^(1/3)/(1-x+x²)dx, 20 terms
	// instead of 4), it freezes the chain before its telescoping can cancel, and as an
	// ANTIDERIVATIVE it is only correct up to the branch constants that splitting a logarithm
	// of a product introduces.
	// The primitive element depends only on K, so search for it at most once and share it
	// across every generator that needs the generalized coefficient.
	var (
		primPowers  [][]*big.Rat
		primExpress func([]*big.Rat) ([]*big.Rat, bool)
		primTried   bool
		primOK      bool
	)
	ensurePrimitive := func() bool {
		if !primTried {
			primTried = true
			_, primPowers, primExpress, primOK = kPrimitiveElement(sf)
		}
		return primOK
	}

	var terms []LogTerm
	for _, gen := range elementaryBundle.Generators {
		if gen.Gen == nil || gen.Order == nil || gen.Scale == nil || gen.Order.Sign() <= 0 || gen.Scale.Sign() <= 0 {
			return nil, "", false, fmt.Errorf("emitElementaryGeneratorLogTermsOverK: invalid elementary generator data")
		}
		if len(gen.BasisValue) != d {
			return nil, "", false, fmt.Errorf("emitElementaryGeneratorLogTermsOverK: basis value dimension mismatch")
		}
		// α = b_j/(n_j·s_j·d); the 1/d is the trace average over the d embeddings.
		den := new(big.Int).Mul(gen.Order, gen.Scale)
		w := kVecScale(new(big.Rat).SetFrac(big.NewInt(1), den), gen.BasisValue)
		alpha := kVecScale(new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(int64(d))), w)
		if sf.IsZeroVec(alpha) {
			continue
		}

		powers, okP := kPowers(sf, alpha, d)
		if !okP {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		var (
			P         *polynomial.PolyOverField
			express   func([]*big.Rat) ([]*big.Rat, bool)
			rootCoeff *polynomial.PolyOverField
		)
		traceAlpha := new(big.Rat)

		if solver, okB := kPowerBasisSolver(sf, powers); okB {
			// α is a primitive element: Trager's normalized form Σ_{P(z)=0} z·log(v), with P
			// the minimal polynomial of α.
			express = solver
			var aCoeffs []*big.Rat
			var okA bool
			P, aCoeffs, okA = kMinimalPolyFromPowers(express, powers, d, zVar, oneRF)
			if !okA {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			if d-1 < len(aCoeffs) && aCoeffs[d-1] != nil {
				traceAlpha.Set(aCoeffs[d-1])
			}
		} else {
			// α generates a PROPER SUBFIELD of K, so it cannot serve as the RootSum parameter.
			// Trager (Ch. 6 p.281) attaches a log term to each element of a Q-basis for the
			// residues with no primitivity condition, so reparameterize by a primitive θ and
			// carry the residue as c(z), c(θ) = α. The sum still runs over all d embeddings
			// because deg(minpoly θ) = d = [K:Q].
			if !ensurePrimitive() {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			express = primExpress
			var okA bool
			P, _, okA = kMinimalPolyFromPowers(express, primPowers, d, zVar, oneRF)
			if !okA {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			cCoeffs, okC := express(alpha)
			if !okC {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			rootCoeff = ratCoeffsToPolyOverField(cCoeffs, zVar)
			tr, okTr := kTrace(sf, alpha)
			if !okTr {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			traceAlpha.Set(tr)
		}

		zFree := true
		toZPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
			c, ok := express(u)
			if !ok {
				return nil, false
			}
			for i := 1; i < len(c); i++ {
				if c[i] != nil && c[i].Sign() != 0 {
					zFree = false
					break
				}
			}
			return ratCoeffsToPolyMV(c, zVar), true
		}

		// Multiply the Miller chain out and cancel it (Trager §6.1: the generator is a single
		// function, unique up to a constant), then pull that one function back.
		compacted := compactECFactorsK(gen.Gen.Factors)
		reduced, okR := reducedMillerGeneratorK(sf, model.curveBVec(sf), compacted)
		if !okR || reduced == nil {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		// The reduced generator only earns a VerifyAs certificate once it is PROVEN to be the
		// same function as the Miller product, by exact cross-multiplication in K[X].
		if !certifyReducedEqualsMillerProduct(sf, model.curveBVec(sf), compacted, reduced) {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		arg, okArg := ecRatFuncToModelArgument(reduced, sf, model, ext, toZPoly, &kArith{P: P, zVar: zVar})
		if !okArg {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		genValue := NewAlgebraicFunction(arg, ext)

		// The factored representation of the SAME function: sparse in y, so the exact derivative
		// gate can afford it. dlog(∏ f^e) = Σ_f e_f·dlog(f) exactly, and the product was just
		// proven equal to the reduced generator.
		var verifyAs []LogTerm
		for _, factor := range compacted {
			if factor.Exp == 0 {
				continue
			}
			fArg, okF := ecFactorToModelArgument(factor, model, ext, toZPoly)
			if !okF {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			expAlpha := kVecScale(big.NewRat(int64(factor.Exp), 1), alpha)
			expCoeffs, okE := express(expAlpha)
			if !okE {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			verifyAs = append(verifyAs, LogTerm{
				CoeffPoly:     P,
				AlgArgument:   fArg,
				RootCoeffPoly: ratCoeffsToPolyOverField(expCoeffs, zVar),
			})
		}

		if zFree {
			if traceAlpha.Sign() != 0 {
				terms = append(terms, LogTerm{
					Coeff:    polynomial.NewRationalConst(traceAlpha),
					Argument: genValue,
				})
			}
			continue
		}
		// rootCoeff is nil on the primitive-α path, which keeps the bare-z meaning.
		mrlDebugf("emitOverK generator term: order=%v scale=%v factors=%d numDeg=%d denDeg=%d rootCoeffDeg=%d Pdeg=%d",
			gen.Order, gen.Scale, len(compactECFactorsK(gen.Gen.Factors)),
			kxKDeg(sf, reduced.Num0), kxKDeg(sf, reduced.Den),
			polyOverFieldDegreeOrMinus1(rootCoeff), P.Degree())
		terms = append(terms, LogTerm{
			CoeffPoly:     P,
			AlgArgument:   genValue.Rep,
			RootCoeffPoly: rootCoeff,
			VerifyAs:      verifyAs,
		})
	}
	if len(terms) == 0 {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	return terms, ElementaryGeneratorStatusEmitted, true, nil
}

// unreducedMillerProductK forms ∏ factor^Exp with NO gcd cancellation. Degrees grow, but the
// arithmetic is plain K[X] multiplication with no division, so it is an independent witness for
// what the cancelling reduction produced.
func unreducedMillerProductK(
	sf *polynomial.SplitField,
	curveB []*big.Rat,
	factors []ecFactorK,
) (*ecRatFuncK, bool) {
	curve := ecCurvePolyK(sf, curveB)
	acc := ecRatFuncKOne(sf)
	zero := sf.Scalar(new(big.Rat))
	for _, factor := range factors {
		if factor.Exp == 0 {
			continue
		}
		var base *ecRatFuncK
		if factor.Vertical {
			base = &ecRatFuncK{
				Num0: kxK{kVecScale(big.NewRat(-1, 1), factor.X0), sf.One()},
				Num1: kxK{zero},
				Den:  kxK{sf.One()},
			}
		} else {
			base = &ecRatFuncK{
				Num0: kxK{kVecScale(big.NewRat(-1, 1), factor.C), kVecScale(big.NewRat(-1, 1), factor.Lam)},
				Num1: kxK{sf.One()},
				Den:  kxK{sf.One()},
			}
		}
		e := factor.Exp
		if e < 0 {
			inv, ok := base.inv(sf, curve)
			if !ok {
				return nil, false
			}
			base, e = inv, -e
		}
		for i := 0; i < e; i++ {
			next, ok := acc.mul(sf, curve, base)
			if !ok {
				return nil, false
			}
			acc = next
		}
	}
	return acc, true
}

// ecRatFuncKEqual decides A0/D == B0/E and A1/D == B1/E by exact cross-multiplication in K[X].
// No division and no gcd, so it cannot mask an error the reduction introduced.
func ecRatFuncKEqual(sf *polynomial.SplitField, a, b *ecRatFuncK) bool {
	if a == nil || b == nil {
		return false
	}
	cross := func(p, q, r, s kxK) bool {
		l, ok1 := kxKMul(sf, p, s)
		r2, ok2 := kxKMul(sf, r, q)
		if !ok1 || !ok2 {
			return false
		}
		return kxKIsZero(sf, kxKAdd(sf, l, kxKNeg(sf, r2)))
	}
	return cross(a.Num0, a.Den, b.Num0, b.Den) && cross(a.Num1, a.Den, b.Num1, b.Den)
}

// certifyReducedEqualsMillerProduct proves the reduced generator is the SAME function as the
// Miller product it came from. This is the exact equality that licenses LogTerm.VerifyAs: the
// two representations then have identical logarithmic derivatives, so verifying the sparse one
// against h verifies the dense one.
func certifyReducedEqualsMillerProduct(
	sf *polynomial.SplitField,
	curveB []*big.Rat,
	factors []ecFactorK,
	reduced *ecRatFuncK,
) bool {
	product, ok := unreducedMillerProductK(sf, curveB, factors)
	if !ok {
		return false
	}
	return ecRatFuncKEqual(sf, reduced, product)
}

// emitElementaryGeneratorLogTermsOverKWithDivisors is the emission entry point that knows about
// the direct original-curve generators.
//
// Routing, in order:
//  1. BL_REDUCED_GENERATOR off  → the historical factored Miller emission (default, unchanged).
//  2. Direct generators available and certified → one term per generator whose ARGUMENT is the
//     direct original-curve function, with the sparse Miller representation attached as
//     VerifyAs so the exact derivative gate stays affordable.
//  3. Direct construction declines → the reduced Weierstrass emission, itself VerifyAs-backed.
func emitElementaryGeneratorLogTermsOverKWithDivisors(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
	divisorBundle *CombinationDivisorCertification,
	poleDen *polynomial.PolyOverField,
) ([]LogTerm, string, bool, error) {
	if !reducedGeneratorEmissionEnabled() {
		return emitElementaryGeneratorLogTermsOverK(latticeBundle, elementaryBundle, basis, model)
	}
	if divisorBundle != nil && divisorBundle.System != nil && poleDen != nil {
		if terms, status, ok, err := emitDirectOriginalCurveLogTerms(
			latticeBundle, elementaryBundle, divisorBundle.System, basis, model, poleDen); err == nil && ok {
			return terms, status, ok, nil
		}
		mrlDebugf("direct original-curve emission declined; falling back to the reduced Weierstrass path")
	}
	return emitElementaryGeneratorLogTermsOverKReduced(latticeBundle, elementaryBundle, basis, model)
}

// emitDirectOriginalCurveLogTerms is the intended final shape: one log term per element of the
// ℚ-basis for the residues, whose displayed argument is the DIRECT original-curve generator and
// whose derivative certificate is the existing sparse Miller representation.
//
//	        D_j = n_j·C_j
//	              |
//	  +-----------+------------+
//	  v                        v
//	direct RR generator     Miller factors
//	on the original curve   (sparse, cheap to invert)
//	  |                        |
//	  v                        v
//	displayed argument      VerifyAs
//	  +-----------+------------+
//	              v
//	           LogTerm
//
// Both halves describe the SAME divisor n_j·C_j: the direct generator is certified by exact
// valuation at every place of the support, and the Miller product's divisor is certified
// upstream by ConstructElementaryGenerators. So the exact derivative gate, run through VerifyAs,
// still proves the emitted part correct.
func emitDirectOriginalCurveLogTerms(
	latticeBundle *CommonResidueLatticeCertification,
	elementaryBundle *ElementaryGeneratorCertification,
	sys *CombinationDivisorSystem,
	basis *IntegralBasis,
	model *genus1WeierstrassModel,
	poleDen *polynomial.PolyOverField,
) ([]LogTerm, string, bool, error) {
	sf := latticeBundle.Field.SF
	ext := basis.Extension
	d := sf.Dim
	if d < 2 || model == nil {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	direct, ok := directGeneratorsForEmission(latticeBundle, elementaryBundle, sys, basis, model, poleDen)
	if !ok || len(direct) != len(elementaryBundle.Generators) {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}

	zVar := emissionRootVar(ext)
	oneRF := polynomial.NewRationalConst(big.NewRat(1, 1))
	var (
		primPowers  [][]*big.Rat
		primExpress func([]*big.Rat) ([]*big.Rat, bool)
		primTried   bool
		primOK      bool
	)
	ensurePrimitive := func() bool {
		if !primTried {
			primTried = true
			_, primPowers, primExpress, primOK = kPrimitiveElement(sf)
		}
		return primOK
	}

	var terms []LogTerm
	for j, gen := range elementaryBundle.Generators {
		if gen.Gen == nil || gen.Order == nil || gen.Scale == nil ||
			gen.Order.Sign() <= 0 || gen.Scale.Sign() <= 0 || len(gen.BasisValue) != d {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		den := new(big.Int).Mul(gen.Order, gen.Scale)
		w := kVecScale(new(big.Rat).SetFrac(big.NewInt(1), den), gen.BasisValue)
		alpha := kVecScale(new(big.Rat).SetFrac(big.NewInt(1), big.NewInt(int64(d))), w)
		if sf.IsZeroVec(alpha) {
			continue
		}
		powers, okP := kPowers(sf, alpha, d)
		if !okP {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		var (
			P         *polynomial.PolyOverField
			express   func([]*big.Rat) ([]*big.Rat, bool)
			rootCoeff *polynomial.PolyOverField
		)
		traceAlpha := new(big.Rat)
		if solver, okB := kPowerBasisSolver(sf, powers); okB {
			express = solver
			var aCoeffs []*big.Rat
			var okA bool
			P, aCoeffs, okA = kMinimalPolyFromPowers(express, powers, d, zVar, oneRF)
			if !okA {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			if d-1 < len(aCoeffs) && aCoeffs[d-1] != nil {
				traceAlpha.Set(aCoeffs[d-1])
			}
		} else {
			if !ensurePrimitive() {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			express = primExpress
			var okA bool
			P, _, okA = kMinimalPolyFromPowers(express, primPowers, d, zVar, oneRF)
			if !okA {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			cCoeffs, okC := express(alpha)
			if !okC {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			rootCoeff = ratCoeffsToPolyOverField(cCoeffs, zVar)
			tr, okTr := kTrace(sf, alpha)
			if !okTr {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			traceAlpha.Set(tr)
		}

		zFree := true
		toZPoly := func(u []*big.Rat) (*polynomial.PolyMV, bool) {
			c, ok := express(u)
			if !ok {
				return nil, false
			}
			for i := 1; i < len(c); i++ {
				if c[i] != nil && c[i].Sign() != 0 {
					zFree = false
					break
				}
			}
			return ratCoeffsToPolyMV(c, zVar), true
		}

		arg, okArg := kFuncToModelArgument(direct[j], ext, toZPoly)
		if !okArg {
			return nil, ElementaryGeneratorStatusUnsupported, false, nil
		}
		argValue := NewAlgebraicFunction(arg, ext)

		// The sparse Miller representation of the SAME divisor, for the derivative gate.
		var verifyAs []LogTerm
		for _, factor := range compactECFactorsK(gen.Gen.Factors) {
			if factor.Exp == 0 {
				continue
			}
			fArg, okF := ecFactorToModelArgument(factor, model, ext, toZPoly)
			if !okF {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			expAlpha := kVecScale(big.NewRat(int64(factor.Exp), 1), alpha)
			expCoeffs, okE := express(expAlpha)
			if !okE {
				return nil, ElementaryGeneratorStatusUnsupported, false, nil
			}
			verifyAs = append(verifyAs, LogTerm{
				CoeffPoly:     P,
				AlgArgument:   fArg,
				RootCoeffPoly: ratCoeffsToPolyOverField(expCoeffs, zVar),
			})
		}

		if zFree {
			if traceAlpha.Sign() != 0 {
				terms = append(terms, LogTerm{
					Coeff:    polynomial.NewRationalConst(traceAlpha),
					Argument: argValue,
					VerifyAs: verifyAs,
				})
			}
			continue
		}
		// On the primitive-α path rootCoeff is nil, which MEANS c(z) = z. Stating that
		// explicitly costs nothing semantically and routes the term through the formatter's
		// existing generalized-coefficient branch, which renders the bound sum
		// Σ_{P(z)=0} c(z)·log(v) directly instead of substituting an explicit radical for z
		// once per embedding and once per power of z inside every coefficient.
		//
		// That substitution is what inflated a 594-character generator to 14,610 characters.
		// Taking the existing compact route needs no renderer change at all — and a renderer
		// change would not be display-only anyway: the rendered string is consumed by the
		// numeric verifier, so altering the global choice broke four unrelated radical-tower
		// tests when tried.
		if rootCoeff == nil {
			rootCoeff = polynomial.NewPolyOverFieldMonomial(zVar, oneRF, 1)
		}
		mrlDebugf("direct emission term j=%d: argYdeg=%d verifyAs=%d", j, arg.Degree(), len(verifyAs))
		terms = append(terms, LogTerm{
			CoeffPoly:     P,
			AlgArgument:   arg,
			RootCoeffPoly: rootCoeff,
			VerifyAs:      verifyAs,
		})
	}
	if len(terms) == 0 {
		return nil, ElementaryGeneratorStatusUnsupported, false, nil
	}
	return terms, ElementaryGeneratorStatusEmitted, true, nil
}
