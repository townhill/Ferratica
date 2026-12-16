package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Residue-polynomial depression for Rothstein–Trager log parts.
//
// A log part Σ_{R(z)=0} z·log S(z,x) whose residue polynomial R has a nonzero rational root-mean
// r = (Σ roots)/deg = −c_{n−1}/(n·c_n) splits exactly as
//
//	Σ_{R(z)=0} z·log S(z,x) = r·log(Π_k S(z_k,x)) + Σ_{R̃(w)=0} w·log(S(w+r, x)),
//
// where R̃(w) = R(w+r) is the depressed (trace-free) residue polynomial and the norm
// Π_k S(z_k,x) = Res_z(R_monic, S) is an exact resultant. This is the classical normalization
// that separates the rational part of the residues from the purely algebraic part: without it, a
// residue set like {1/2 + w_k} defeats the real-form pairing handlers (which recognize z⁴+Bz²+C
// shapes) and the formatter falls back to expanding quartic roots by radicals — which for complex
// conjugate root pairs produces non-real nested radicals (sqrt of negative constants) in a
// supposedly real primitive.
//
// The depressed remainder is only accepted when the biquadratic conjugate-pair handler produces a
// verified real form for it, and the ASSEMBLED result is then numerically re-verified against the
// exact reference Σ_k z_k·∂_x S(z_k,x)/S(z_k,x); any failure declines (returns ""), leaving the
// previous behavior untouched.

func tryFormatDepressedResidueRealForm(displayCoeff, argPoly *PolyOverField, variable string) string {
	if displayCoeff == nil || argPoly == nil || variable == "" {
		return ""
	}
	coeffs, deg, ok, _ := monicConstantCoefficients(displayCoeff)
	if !ok || deg < 3 {
		return ""
	}
	cTop := coeffs[deg-1]
	if cTop == nil || cTop.Sign() == 0 {
		return "" // already depressed — nothing to extract
	}
	r := new(big.Rat).Quo(new(big.Rat).Neg(cTop), big.NewRat(int64(deg), 1))
	zVar := displayCoeff.Var
	if zVar == "" {
		return ""
	}

	// Monic R (same roots as displayCoeff) and its Taylor shift R̃(w) = R(w+r).
	monicCoeffs := make([]*big.Rat, deg+1)
	for i := 0; i <= deg; i++ {
		if c, okc := coeffs[i]; okc && c != nil {
			monicCoeffs[i] = new(big.Rat).Set(c)
		} else {
			monicCoeffs[i] = new(big.Rat)
		}
	}
	monicCoeffs[deg] = big.NewRat(1, 1)
	shifted := taylorShiftRatCoeffs(monicCoeffs, r)
	depressed := polyOverFieldFromRatCoeffs(shifted, zVar)
	if depressed == nil {
		return ""
	}
	B, C, okBC := extractBiquadraticResidue(depressed)
	if !okBC {
		return "" // only the biquadratic conjugate-pair family has a verified real form today
	}

	// Argument coefficients in z: S(z,x) = Σ_i A_i(x)·z^i.
	argMV, okMV := argPoly.ToPolyMVOK()
	if !okMV || argMV == nil {
		return ""
	}
	zc, zdeg, okz := polyMVCoeffsByVar(argMV, zVar)
	if !okz || zdeg < 1 {
		return ""
	}

	// Shifted argument S̃(z,x) = S(z+r, x): Ã_i = Σ_{j≥i} C(j,i)·r^{j−i}·A_j.
	shiftedArgMV := shiftPolyMVInVar(zc, zdeg, zVar, r)
	if shiftedArgMV == nil {
		return ""
	}
	shiftedArgPoly := convertPolyMVToPolyOverField(shiftedArgMV, variable)
	if shiftedArgPoly == nil {
		return ""
	}

	// Norm Π_k S(z_k,x) = Res_z(R_monic, S-in-z) — exact; constant factors inside the log only
	// shift the primitive by a constant, so the display normalizes to a positive leading
	// coefficient (required for a real-valued log) and clears rational content.
	monicR := polyOverFieldFromRatCoeffs(monicCoeffs, zVar)
	sInZ := convertPolyMVToPolyOverField(argMV, zVar)
	if monicR == nil || sInZ == nil {
		return ""
	}
	res, err := Resultant(monicR, sInZ)
	if err != nil || res == nil || res.IsZero() {
		return ""
	}
	normStr, okN := normalizeNormForLogDisplay(res, variable)
	if !okN {
		return ""
	}

	// Real form for the depressed remainder (self-verified by the biquadratic handler).
	rest := tryFormatBiquadraticResidueRealForm(depressed, shiftedArgPoly, variable)
	if rest == "" {
		return ""
	}

	out := "(" + r.RatString() + ")*log(" + normStr + ") + (" + rest + ")"
	if !depressedResidueRealFormVerifies(out, zc, zdeg, r, B, C, variable) {
		return ""
	}
	if simplified, serr := SimplifyString(out, variable); serr == nil && strings.TrimSpace(simplified) != "" {
		if depressedResidueRealFormVerifies(simplified, zc, zdeg, r, B, C, variable) {
			out = simplified
		}
	}
	return out
}

// taylorShiftRatCoeffs returns the coefficients of P(z+r) given the coefficients of P(z):
// b_i = Σ_{j≥i} C(j,i)·c_j·r^{j−i}.
func taylorShiftRatCoeffs(c []*big.Rat, r *big.Rat) []*big.Rat {
	n := len(c) - 1
	binom := pascalRow(n)
	b := make([]*big.Rat, n+1)
	for i := 0; i <= n; i++ {
		acc := new(big.Rat)
		rPow := big.NewRat(1, 1)
		for j := i; j <= n; j++ {
			term := new(big.Rat).Mul(c[j], rPow)
			term.Mul(term, binom[j][i])
			acc.Add(acc, term)
			rPow = new(big.Rat).Mul(rPow, r)
		}
		b[i] = acc
	}
	return b
}

// pascalRow returns binomial coefficients C(j,i) for 0 ≤ i ≤ j ≤ n as exact rationals.
func pascalRow(n int) [][]*big.Rat {
	out := make([][]*big.Rat, n+1)
	for j := 0; j <= n; j++ {
		out[j] = make([]*big.Rat, j+1)
		out[j][0] = big.NewRat(1, 1)
		out[j][j] = big.NewRat(1, 1)
		for i := 1; i < j; i++ {
			out[j][i] = new(big.Rat).Add(out[j-1][i-1], out[j-1][i])
		}
	}
	return out
}

func polyOverFieldFromRatCoeffs(c []*big.Rat, v string) *PolyOverField {
	out := NewPolyOverFieldZero()
	for i, ci := range c {
		if ci == nil || ci.Sign() == 0 {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(v, NewRationalConst(ci), i))
	}
	return normalizePolyOverFieldInput(out)
}

// shiftPolyMVInVar rebuilds Σ_i A_i(x)·z^i as Σ_i Ã_i(x)·z^i with Ã_i = Σ_{j≥i} C(j,i)·r^{j−i}·A_j.
func shiftPolyMVInVar(zc []*PolyMV, zdeg int, zVar string, r *big.Rat) *PolyMV {
	binom := pascalRow(zdeg)
	total := NewPolyConst(big.NewRat(0, 1))
	z := NewPolyVar(zVar)
	zPow := NewPolyConst(big.NewRat(1, 1))
	for i := 0; i <= zdeg; i++ {
		acc := NewPolyConst(big.NewRat(0, 1))
		rPow := big.NewRat(1, 1)
		for j := i; j <= zdeg; j++ {
			if j < len(zc) && zc[j] != nil && !zc[j].IsZero() {
				scale := new(big.Rat).Mul(binom[j][i], rPow)
				if scale.Sign() != 0 {
					acc = acc.Add(NewPolyConst(scale).Mul(zc[j]))
				}
			}
			rPow = new(big.Rat).Mul(rPow, r)
		}
		if !acc.IsZero() {
			total = total.Add(acc.Mul(zPow))
		}
		if i < zdeg {
			zPow = zPow.Mul(z)
		}
	}
	return total
}

// normalizeNormForLogDisplay renders the resultant norm as a real-log-safe argument: rational
// content cleared and leading coefficient positive (a negative constant factor would make the
// displayed log argument negative-valued; constant factors only shift the primitive).
func normalizeNormForLogDisplay(res *PolyOverField, variable string) (string, bool) {
	rf := res.Const
	if res.Degree() > 0 || rf == nil {
		// The resultant of R(z) with S(z,x) w.r.t. z is z-free; its content lives in Const.
		return "", false
	}
	rf = rf.Simplify()
	if rf == nil || rf.IsZero() {
		return "", false
	}
	numPoly := convertPolyMVToPolyOverField(rf.Num, variable)
	denPoly := convertPolyMVToPolyOverField(rf.Den, variable)
	if numPoly == nil || denPoly == nil {
		return "", false
	}
	numStr, okN := primitivePositiveString(numPoly)
	denStr, okD := primitivePositiveString(denPoly)
	if !okN || !okD {
		return "", false
	}
	if denStr == "1" {
		return numStr, true
	}
	return "(" + numStr + ")/(" + denStr + ")", true
}

func primitivePositiveString(p *PolyOverField) (string, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return "", false
	}
	if prim, err := p.PrimitivePart(); err == nil && prim != nil && !prim.IsZero() {
		p = prim
	}
	if lc := p.LeadingCoeff(); lc != nil {
		if c := extractConstantRational(lc); c != nil && c.Sign() < 0 {
			p = p.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))
		}
	}
	s := strings.TrimSpace(p.String())
	if s == "" {
		return "", false
	}
	return s, true
}

// depressedResidueRealFormVerifies checks d/dx(form) ≈ Σ_k z_k·∂_x S(z_k,x)/S(z_k,x) at several
// real abscissae, with z_k = r + w_k and w_k the four roots of w⁴+Bw²+C (two conjugate pairs).
// The reference uses the ORIGINAL argument coefficients, so the extraction identity, the shift,
// the resultant norm, and the real-form conversion are all covered by one check.
func depressedResidueRealFormVerifies(form string, zc []*PolyMV, zdeg int, r, B, C *big.Rat, variable string) bool {
	formAST, errs := parser.Parse(form)
	if len(errs) > 0 || formAST == nil {
		return false
	}
	aAST := make([]ast.Expr, zdeg+1)
	for i := 0; i <= zdeg; i++ {
		s := "0"
		if i < len(zc) && zc[i] != nil && !zc[i].IsZero() {
			s = zc[i].String()
		}
		a, e := parser.Parse(s)
		if len(e) > 0 || a == nil {
			return false
		}
		aAST[i] = a
	}
	// The numeric evaluator resolves the symbol "x"; rename when integrating in another variable
	// (declining if a distinct symbol "x" is already present, to avoid capture).
	if variable != "x" {
		for _, e := range append([]ast.Expr{formAST}, aAST...) {
			syms := map[string]bool{}
			collectFreeSymbols(e, syms)
			if syms["x"] {
				return false
			}
		}
		formAST = substituteSymbolAST(formAST, variable, ast.NewVariable("x"))
		for i := range aAST {
			aAST[i] = substituteSymbolAST(aAST[i], variable, ast.NewVariable("x"))
		}
	}

	rf, _ := r.Float64()
	bf, _ := B.Float64()
	cf, _ := C.Float64()
	disc := cmplx.Sqrt(complex(bf*bf-4*cf, 0))
	w1 := (-complex(bf, 0) + disc) / 2
	w2 := (-complex(bf, 0) - disc) / 2
	roots := []complex128{
		complex(rf, 0) + cmplx.Sqrt(w1), complex(rf, 0) - cmplx.Sqrt(w1),
		complex(rf, 0) + cmplx.Sqrt(w2), complex(rf, 0) - cmplx.Sqrt(w2),
	}

	argAt := func(x, z complex128) complex128 {
		var s complex128
		zp := complex(1, 0)
		for i := 0; i <= zdeg; i++ {
			av, ok := cevalRadicalSum(aAST[i], x)
			if !ok {
				return cmplx.NaN()
			}
			s += av * zp
			zp *= z
		}
		return s
	}
	const h = 1e-6
	checked := 0
	for _, xr := range []float64{0.3, 0.8, 1.5, -0.4, 2.1, 0.55} {
		x := complex(xr, 0)
		// Reference: Σ_k z_k·(S(z_k,x+h)−S(z_k,x−h))/(2h·S(z_k,x)).
		var ref complex128
		bad := false
		for _, z := range roots {
			sp := argAt(x+complex(h, 0), z)
			sm := argAt(x-complex(h, 0), z)
			s0 := argAt(x, z)
			if cmplx.IsNaN(sp) || cmplx.IsNaN(sm) || cmplx.IsNaN(s0) || cmplx.Abs(s0) < 1e-12 {
				bad = true
				break
			}
			ref += z * (sp - sm) / (2 * h * s0)
		}
		if bad {
			continue
		}
		fp, ok1 := cevalRadicalSum(formAST, x+complex(h, 0))
		fm, ok2 := cevalRadicalSum(formAST, x-complex(h, 0))
		if !ok1 || !ok2 || cmplx.IsNaN(fp) || cmplx.IsNaN(fm) {
			continue
		}
		got := (fp - fm) / (2 * h)
		if cmplx.Abs(got-ref) > 1e-4*(1+cmplx.Abs(ref)) {
			return false
		}
		checked++
	}
	return checked >= 3
}

// NOTE on the by-radicals expansion downstream of the depression handler: expanding a RootSum
// with complex conjugate root pairs into explicit radicals renders sqrt/cbrt of negative
// constants (formally exact over ℂ, but not real-valued). Gating that expansion out was tried
// and reverted: several production routes (Kummer compositum pieces, parallel-Risch radical
// towers, exp-radical substitution) verify the FORMATTED string in-field and accept on it, so
// the expansion is load-bearing beyond display. The depression handler above removes the most
// visible family from that path; converting the remaining complex expansions to certified real
// forms is Phase 7 (`0n1p.8`) canonicalization work.
