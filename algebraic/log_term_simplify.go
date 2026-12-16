// log_term_simplify.go
//
// Exact display simplification of emitted logarithmic terms (Ferratica-2uww follow-up).
//
// A plain log term c*log(v), v in K(x, y), is replaced by (c/k)*log(v^k) when v^k, reduced
// modulo the minimal polynomial, lies in K(x) for some 2 <= k <= n = deg_y; the SMALLEST such k is
// taken.
//
// WHY IT IS SOUND. It is an identity of derivatives, d/dx[(c/k) log(v^k)] = (c/k) * k v^(k-1) v' /
// v^k = c v'/v, and an identity of divisors, div(v^k) = k div(v), so it can never change a result;
// it only picks the representative of the antiderivative that does not mention y. The generator
// search returns a generator of l*D for the least l (since the exact Riemann-Roch space finds the
// true least l), so on a curve where a divisor is principal only after taking a root -- the cusp
// y^2 = x^3, with x = t^2 and t = y/x -- it returns 2*log(y/x), which is correct but brings y into
// a K(x) answer: the same integral is 1*log(x). Trager's principle of not introducing algebraic
// quantities the answer does not require (Ch. 5, residue construction over K) is the reason to
// prefer the second form; the identity is what justifies the rewrite.
//
// WHAT IS LEFT ALONE. Only a plain rational-coefficient term is touched. Terms with a RootSum
// (CoeffPoly/AlgArgument/RootCoeffPoly), an arcsin or arctan, or a VerifyAs representation are
// returned unchanged: VerifyAs is a PROVEN equivalent representation of the specific term it was
// built beside, and nothing here may leave a proof describing a different term.
//
// PROOFS. The exact-proof capability (verifiedLogPart) is identity-based -- it covers a list of terms
// only if every term is the very same object it differentiated -- so a changed term can never be
// covered by a proof of the old one, and the caller's gate re-verifies the new list. This file
// goes further and does not simplify at all when a proof already covers the list (the caller passes
// proven = true): the proven, verbose terms are kept rather than discarding a completed proof for a
// display preference.
//
// ResidueScale. A term with ResidueScale s records div(Argument) = s*D_c with Coeff = c/s. The new
// term has div(v^k) = k*s*D_c and Coeff = c/(s*k), so its ResidueScale is max(s,1)*k, which keeps
// every consumer that rebuilds D_c from s*Coeff exact.
package algebraic

import (
	"ferratica/polynomial"
	"math/big"
)

// logSimplifySizeCap bounds the size proxy of an Argument whose powers are formed (CLAUDE.md §7:
// a display-only rewrite, so skipping a huge generator loses presentation, never correctness;
// the correct version would multiply with an exact early-exit test instead of whole powers).
const logSimplifySizeCap = 400

// simplifyLogTermsByRootInK applies simplifyLogTermByRootInK to every term. changed reports
// whether any term was replaced; when none was, the input slice is returned itself, so every
// term keeps its identity (and with it any exact-proof capability that covers the list).
func simplifyLogTermsByRootInK(terms []LogTerm) ([]LogTerm, bool) {
	var out []LogTerm
	for i := range terms {
		nt, ok := simplifyLogTermByRootInK(terms[i])
		if !ok {
			if out != nil {
				out = append(out, terms[i])
			}
			continue
		}
		if out == nil {
			out = make([]LogTerm, 0, len(terms))
			out = append(out, terms[:i]...)
		}
		out = append(out, nt)
	}
	if out == nil {
		return terms, false
	}
	return out, true
}

// simplifyLogTermByRootInK returns (c/k) log(v^k) for the smallest k in [2, n] with v^k in K(x),
// or the term unchanged with ok = false.
func simplifyLogTermByRootInK(lt LogTerm) (LogTerm, bool) {
	if lt.IsArcsin || lt.IsArctan || lt.CoeffPoly != nil || lt.AlgArgument != nil ||
		lt.RootCoeffPoly != nil || len(lt.VerifyAs) != 0 {
		return lt, false
	}
	v := lt.Argument
	if lt.Coeff == nil || lt.Coeff.IsZero() || v == nil || v.Rep == nil || v.Extension == nil ||
		v.Extension.MinimalPoly == nil || v.Rep.IsZero() {
		return lt, false
	}
	n := v.Extension.MinimalPoly.Degree()
	if n < 2 || v.Rep.Degree() < 1 {
		return lt, false // nothing to simplify: v already lies in K(x)
	}
	terms := 0
	size := 0
	for t := v.Rep.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		terms++
		size += t.Coeff.Num.Degree() + t.Coeff.Den.Degree() + 1
	}
	if v.Rep.Const != nil && !v.Rep.Const.IsZero() {
		terms++
		size += v.Rep.Const.Num.Degree() + v.Rep.Const.Den.Degree() + 1
	}
	if terms >= 2 && size > logSimplifySizeCap {
		return lt, false
	}

	pow := v
	for k := 2; k <= n; k++ {
		pow = pow.Mul(v)
		if pow.Rep == nil || pow.Rep.IsZero() {
			return lt, false
		}
		if pow.Rep.Degree() >= 1 {
			continue
		}
		// v^k is y-free. A constant v^k means v is a constant of the field and the term has
		// derivative zero; leave it to whoever owns that case.
		if pow.Rep.Const == nil || pow.Rep.Const.IsConstant() {
			return lt, false
		}
		scale := lt.ResidueScale
		if scale < 1 {
			scale = 1
		}
		return LogTerm{
			Coeff:        lt.Coeff.Div(polynomial.NewRationalConst(big.NewRat(int64(k), 1))),
			Argument:     monicLogArgument(pow),
			ResidueScale: scale * k,
		}, true
	}
	return lt, false
}

// monicLogArgument scales a y-free log argument r(x) = num/den by the rational constant that makes
// num and den monic. d log(c r) = d log(r) for a nonzero constant c, so this is an identity of
// derivatives; it only removes a spurious scalar from the generator (the generator of a divisor is
// determined up to one), e.g. log(4x) -> log(x). The argument is returned unchanged when a leading
// coefficient is not a rational number (a symbolic parameter) or the polynomials are not in the
// base variable.
func monicLogArgument(a *AlgebraicFunction) *AlgebraicFunction {
	if a == nil || a.Rep == nil || a.Rep.Const == nil || a.Extension == nil {
		return a
	}
	rf := a.Rep.Const
	nc, ok1 := polyMVConstCoeffsInVar(rf.Num, a.Extension.BaseVar)
	dc, ok2 := polyMVConstCoeffsInVar(rf.Den, a.Extension.BaseVar)
	if !ok1 || !ok2 || len(nc) == 0 || len(dc) == 0 {
		return a
	}
	lcN, lcD := nc[len(nc)-1], dc[len(dc)-1]
	if lcN == nil || lcD == nil || lcN.Sign() == 0 || lcD.Sign() == 0 {
		return a
	}
	ratio := new(big.Rat).Quo(lcN, lcD)
	if ratio.Cmp(big.NewRat(1, 1)) == 0 {
		return a
	}
	scaled := rf.Div(polynomial.NewRationalConst(ratio))
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(scaled), a.Extension)
}
