package polynomial

import (
	"fmt"
	"math/big"
)

func imagUnitPower(exp int) (int, int) {
	switch ((exp % 4) + 4) % 4 {
	case 0:
		return 1, 0
	case 1:
		return 0, 1
	case 2:
		return -1, 0
	default:
		return 0, -1
	}
}

func ratPow(base *big.Rat, exp int) *big.Rat {
	if base == nil {
		return big.NewRat(0, 1)
	}
	if exp == 0 {
		return big.NewRat(1, 1)
	}
	num := new(big.Int).Set(base.Num())
	den := new(big.Int).Set(base.Denom())
	numPow := new(big.Int).Exp(num, big.NewInt(int64(exp)), nil)
	denPow := new(big.Int).Exp(den, big.NewInt(int64(exp)), nil)
	return new(big.Rat).SetFrac(numPow, denPow)
}

func scaledPoly(p *PolyMV, scale *big.Rat) *PolyMV {
	if p == nil || p.IsZero() {
		return polyZero
	}
	if scale == nil {
		return polyZero
	}
	if scale.Sign() == 0 {
		return polyZero
	}
	if scale.Cmp(big.NewRat(1, 1)) == 0 {
		return p
	}
	return p.Mul(NewPolyConst(scale))
}

func addPoly(a, b *PolyMV) *PolyMV {
	if a == nil || a.IsZero() {
		if b == nil {
			return polyZero
		}
		return b
	}
	if b == nil || b.IsZero() {
		return a
	}
	return a.Add(b)
}

func subPoly(a, b *PolyMV) *PolyMV {
	if a == nil || a.IsZero() {
		if b == nil {
			return polyZero
		}
		return b.Neg()
	}
	if b == nil || b.IsZero() {
		return a
	}
	return a.Sub(b)
}

// decomposePolyMVAtImagScale reduces p modulo z^2 + r^2 and evaluates it at z=i*r.
// It returns (A,B) such that p(i*r)=A+i*B and A,B do not depend on z.
func decomposePolyMVAtImagScale(p *PolyMV, zVar string, imagScale *big.Rat) (*PolyMV, *PolyMV) {
	if p == nil || p.IsZero() {
		return polyZero, polyZero
	}
	if p.Var == "" {
		return p, polyZero
	}

	if p.Var == zVar {
		realPart := polyZero
		imagPart := polyZero
		if p.Const != nil && p.Const.Sign() != 0 {
			realPart = addPoly(realPart, NewPolyConst(p.Const))
		}

		for term := p.Head; term != nil; term = term.Next {
			cReal, cImag := decomposePolyMVAtImagScale(term.Coeff, zVar, imagScale)
			u, v := imagUnitPower(term.Exp)
			scale := ratPow(imagScale, term.Exp)

			realContrib := subPoly(
				scaledPoly(cReal, big.NewRat(int64(u), 1)),
				scaledPoly(cImag, big.NewRat(int64(v), 1)),
			)
			imagContrib := addPoly(
				scaledPoly(cReal, big.NewRat(int64(v), 1)),
				scaledPoly(cImag, big.NewRat(int64(u), 1)),
			)

			realPart = addPoly(realPart, scaledPoly(realContrib, scale))
			imagPart = addPoly(imagPart, scaledPoly(imagContrib, scale))
		}
		return realPart, imagPart
	}

	realPart := polyZero
	imagPart := polyZero
	if p.Const != nil && p.Const.Sign() != 0 {
		realPart = addPoly(realPart, NewPolyConst(p.Const))
	}
	for term := p.Head; term != nil; term = term.Next {
		cReal, cImag := decomposePolyMVAtImagScale(term.Coeff, zVar, imagScale)
		mainMonomial := NewPolyMVTerm(p.Var, term.Exp)
		realPart = addPoly(realPart, cReal.Mul(mainMonomial))
		imagPart = addPoly(imagPart, cImag.Mul(mainMonomial))
	}
	return realPart, imagPart
}

// splitArgPolyAtImagScale computes A,B in k(t) such that ArgPoly(i*r) = A + i*B.
func splitArgPolyAtImagScale(argPoly *PolyOverField, zVar string, imagScale *big.Rat) (*RationalFunc, *RationalFunc, error) {
	if argPoly == nil {
		return nil, nil, fmt.Errorf("splitArgPolyAtImagScale: nil ArgPoly")
	}
	if zVar == "" {
		return nil, nil, fmt.Errorf("splitArgPolyAtImagScale: empty z variable")
	}
	if imagScale == nil || imagScale.Sign() == 0 {
		return nil, nil, fmt.Errorf("splitArgPolyAtImagScale: invalid imaginary scale")
	}
	argRF, err := polyOverFieldToRationalFuncMultivariate(argPoly)
	if err != nil {
		return nil, nil, err
	}
	if argRF == nil || argRF.Den == nil || argRF.Den.IsZero() {
		return nil, nil, fmt.Errorf("splitArgPolyAtImagScale: invalid rational argument")
	}

	numReal, numImag := decomposePolyMVAtImagScale(argRF.Num, zVar, imagScale)
	denReal, denImag := decomposePolyMVAtImagScale(argRF.Den, zVar, imagScale)

	numRealRF := NewRationalFunc(numReal, polyOne)
	numImagRF := NewRationalFunc(numImag, polyOne)
	denRealRF := NewRationalFunc(denReal, polyOne)
	denImagRF := NewRationalFunc(denImag, polyOne)

	commonDen := denRealRF.Mul(denRealRF).Add(denImagRF.Mul(denImagRF)).Simplify()
	if commonDen == nil || commonDen.IsZero() {
		return nil, nil, fmt.Errorf("splitArgPolyAtImagScale: zero complex denominator norm")
	}

	realPart := numRealRF.Mul(denRealRF).Add(numImagRF.Mul(denImagRF)).Div(commonDen).Simplify()
	imagPart := numImagRF.Mul(denRealRF).Sub(numRealRF.Mul(denImagRF)).Div(commonDen).Simplify()
	return realPart, imagPart, nil
}

// riobooMaxRecursionDepth bounds the LogToAtan recursion. Bronstein's termination argument is
// max(deg C, deg D) < max(deg A, deg B), so the depth cannot exceed the starting degree; the cap
// exists only so a degenerate input cannot spin, never as a mathematical limit.
const riobooMaxRecursionDepth = 256

// riobooLogToAtanArgs is Bronstein's algorithm LogToAtan (Symbolic Integration I, section 2.8),
// Rioboo's conversion of complex logarithms to real arctangents.
//
//	if B | A            then return 2*arctan(A/B)
//	if deg(A) < deg(B)  then return LogToAtan(-B, A)
//	(D,C,G) <- ExtendedEuclidean(B, -A)          (* BD - AC = G *)
//	return 2*arctan((AD + BC)/G) + LogToAtan(D, C)
//
// It returns the arctangent ARGUMENTS a_i, so that
//
//	i*log((A+iB)/(A-iB))  and  sum_i 2*arctan(a_i)
//
// have equal derivatives. Every a_i is a POLYNOMIAL: in the first branch B | A by assumption, and
// in the recursive branch G = gcd(B,-A) divides both A and B hence divides AD+BC.
//
// WHY THE NAIVE FORM IS WRONG (Ferratica-o3q8). The identity
// Re(c)log|v|^2 + 2Im(c)arctan(Im(v)/Re(v)) is a correct statement about DERIVATIVES and a false
// one about FUNCTIONS: arctan(B/A) jumps by pi wherever A vanishes, so it is not an antiderivative
// on any interval containing such a point. Bronstein notes the two forms "differ only by a step
// function" (Fig. 2.2). Before this was implemented the repository returned the naive single
// arctan(B/A) and consequently produced definite integrals wrong by multiples of pi -- on the
// book's own reference example (2.20) it was off by exactly pi on [0,2].
//
// step records each level's A and B, the branch taken and its values (steps mode,
// Ferratica-k3wnj); nil records nothing.
func riobooLogToAtanArgs(A, B *PolyOverField, depth int, step *DerivationStep) ([]*PolyOverField, error) {
	if B == nil || B.IsZero() {
		return nil, fmt.Errorf("riobooLogToAtan: B must be nonzero")
	}
	if depth > riobooMaxRecursionDepth {
		return nil, fmt.Errorf("riobooLogToAtan: recursion depth %d exceeded", riobooMaxRecursionDepth)
	}
	if A == nil || A.IsZero() {
		// i*log((0+iB)/(0-iB)) = i*log(-1) is a constant, contributing no arctangent.
		if step != nil {
			step.AddWork(fmt.Sprintf("level %d: A = 0, so i*log(-1) is a constant", depth), "")
		}
		return nil, nil
	}
	if step != nil {
		step.AddWork(fmt.Sprintf("level %d: A", depth), A.String())
		step.AddWork(fmt.Sprintf("level %d: B", depth), B.String())
	}

	// if B | A then return 2*arctan(A/B)
	if q, r, err := PolyDivide(A, B); err == nil && q != nil && r != nil && r.IsZero() {
		if step != nil {
			step.AddWork(fmt.Sprintf("level %d: B | A, so 2*arctan(A/B) with A/B", depth), q.String())
		}
		return []*PolyOverField{q}, nil
	}

	// if deg(A) < deg(B) then return LogToAtan(-B, A)
	if A.Degree() < B.Degree() {
		if step != nil {
			step.AddWork(fmt.Sprintf("level %d: deg A < deg B, so LogToAtan(-B, A)", depth), "")
		}
		return riobooLogToAtanArgs(B.Neg(), A, depth+1, step)
	}

	// (D, C, G) <- ExtendedEuclidean(B, -A), i.e. B*D - A*C = G.
	// PolyExtendedGCD(a,b) returns (s,t,g) with s*a + t*b = g, so with a=B, b=-A this reads
	// D*B + C*(-A) = G, exactly the relation Bronstein requires.
	D, C, G, err := PolyExtendedGCD(B, A.Neg())
	if err != nil {
		return nil, fmt.Errorf("riobooLogToAtan: extended gcd: %w", err)
	}
	if G == nil || G.IsZero() {
		return nil, fmt.Errorf("riobooLogToAtan: zero gcd")
	}

	numer := A.Mul(D).Add(B.Mul(C))
	arg, rem, err := PolyDivide(numer, G)
	if err != nil {
		return nil, fmt.Errorf("riobooLogToAtan: dividing AD+BC by G: %w", err)
	}
	if rem != nil && !rem.IsZero() {
		// G = gcd(A,B) divides AD+BC identically; a nonzero remainder means the inputs or the
		// gcd are inconsistent, and continuing would emit a wrong arctangent.
		return nil, fmt.Errorf("riobooLogToAtan: (AD+BC) not divisible by G")
	}

	if step != nil {
		step.AddWork(fmt.Sprintf("level %d: D", depth), D.String())
		step.AddWork(fmt.Sprintf("level %d: C", depth), C.String())
		step.AddWork(fmt.Sprintf("level %d: G", depth), G.String())
		step.AddWork(fmt.Sprintf("level %d: 2*arctan((A*D + B*C)/G) with (A*D + B*C)/G", depth), arg.String())
	}
	out := []*PolyOverField{arg}
	if C == nil || C.IsZero() {
		// i*log((D+i*0)/(D-i*0)) = 0; nothing further to expand.
		return out, nil
	}
	rest, err := riobooLogToAtanArgs(D, C, depth+1, step)
	if err != nil {
		return nil, err
	}
	return append(out, rest...), nil
}

// riobooClearDenominators turns rational A,B into polynomials in topVar.
//
// i*log((A+iB)/(A-iB)) is invariant under A,B -> dA,dB for any nonzero real d, so clearing the
// common denominator changes neither the function nor its derivative. Bronstein's algorithm is
// stated for A,B in K[x], so this is required before it can be applied.
func riobooClearDenominators(A, B *RationalFunc, topVar string) (*PolyOverField, *PolyOverField, error) {
	if A == nil || B == nil {
		return nil, nil, fmt.Errorf("riobooLogToAtan: nil input")
	}
	aNum, aDen := A.Num, A.Den
	bNum, bDen := B.Num, B.Den
	if aDen == nil || aDen.IsZero() || bDen == nil || bDen.IsZero() {
		return nil, nil, fmt.Errorf("riobooLogToAtan: invalid rational input")
	}
	aPoly := PolyMVToPolyOverField(aNum.Mul(bDen), topVar)
	bPoly := PolyMVToPolyOverField(bNum.Mul(aDen), topVar)
	if aPoly == nil || bPoly == nil {
		return nil, nil, fmt.Errorf("riobooLogToAtan: cannot view input as polynomials in %q", topVar)
	}
	return aPoly, bPoly, nil
}

// riobooStripCommonFactor divides A and B by gcd(A,B) before the recursion.
//
// This is FREE mathematically: i*log((A+iB)/(A-iB)) is unchanged when A and B are both divided by a
// common nonzero factor, since it cancels in the ratio. Theorem 2.8.4 guarantees gcd(A,B)=1 after
// specialization, but running Rioboo GENERICALLY in indeterminates can leave a common factor that
// the specialized problem does not have, and carrying it inflates every degree in the recursion.
//
// It matters for cost, not correctness. Rioboo's arctangent arguments for a degree-8 integrand are
// cubic in x, and the SECONDARY re-verification that differentiates the rendered answer scales
// badly in their degree -- int dx/(x^8-x^4+1) went from 0.8s to 17.5s when this fix first landed
// without it, which under the shard gate's 8x-scaled budget became a 240s timeout in
// TestResultVerificationTimeout_DoesNotHang.
func riobooStripCommonFactor(a, b *PolyOverField) (*PolyOverField, *PolyOverField) {
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return a, b
	}
	_, _, g, err := PolyExtendedGCD(a, b)
	if err != nil || g == nil || g.IsZero() || g.Degree() <= 0 {
		return a, b
	}
	qa, ra, err := PolyDivide(a, g)
	if err != nil || ra == nil || !ra.IsZero() || qa == nil || qa.IsZero() {
		return a, b
	}
	qb, rb, err := PolyDivide(b, g)
	if err != nil || rb == nil || !rb.IsZero() || qb == nil || qb.IsZero() {
		return a, b
	}
	return qa, qb
}

// riobooNormalizeArg folds a CONSTANT denominator into the numerator so the argument is rendered
// expanded -- 2u+1 rather than (1/6)*(12u+6).
//
// THIS IS NOT COSMETIC. Downstream routes choose among candidate spellings of an answer by putting
// each through a verification gate and shipping the first that passes; the odd-cofactor trig
// substitution tries the plain spelling, then a sign-carried sqrt(u^2)/u variant, and so on. An
// unexpanded argument made the plain spelling fail its gate, so a sign-carried spelling shipped
// instead and the whole answer picked up a spurious sqrt(cos(x)^2)/cos(x) factor that the numeric
// verifier then rejected. Keeping the argument in normal form keeps those gates seeing what they
// saw before.
func riobooNormalizeArg(rf *RationalFunc) *RationalFunc {
	if rf == nil || rf.Num == nil || rf.Den == nil || rf.Den.IsZero() {
		return rf
	}
	if c := extractConstantRational(NewRationalFunc(rf.Den, polyOne)); c != nil && c.Sign() != 0 {
		inv := new(big.Rat).Inv(c)
		return NewRationalFunc(rf.Num.Mul(NewPolyConst(inv)), polyOne).Simplify()
	}
	return rf.Simplify()
}

// riobooArctanTerms runs LogToAtan and packages the result as real arctangent terms, each carrying
// the supplied coefficient. Callers pass 2*r for an imaginary root scale r, because the conjugate
// pair contributes r * (sum of 2*arctan(a_i)).
func riobooArctanTerms(A, B *RationalFunc, topVar string, coeff *RationalFunc) ([]*RealLogTerm, error) {
	return riobooArctanTermsStep(A, B, topVar, coeff, nil)
}

// riobooArctanTermsStep is riobooArctanTerms recording on step: the polynomial A and B the
// recursion starts from, every level of LogToAtan (box p.63) and the terms (steps mode,
// Ferratica-k3wnj). A nil step records nothing.
func riobooArctanTermsStep(A, B *RationalFunc, topVar string, coeff *RationalFunc, step *DerivationStep) ([]*RealLogTerm, error) {
	aPoly, bPoly, err := riobooClearDenominators(A, B, topVar)
	if err != nil {
		return nil, err
	}
	if bPoly.IsZero() {
		return nil, fmt.Errorf("LogToAtan: zero imaginary part")
	}
	aPoly, bPoly = riobooStripCommonFactor(aPoly, bPoly)
	if step != nil {
		step.AddInput("A", FieldValue{Tower: aPoly.String()})
		step.AddInput("B", FieldValue{Tower: bPoly.String()})
	}
	args, err := riobooLogToAtanArgs(aPoly, bPoly, 0, step)
	if err != nil {
		return nil, err
	}
	terms := make([]*RealLogTerm, 0, len(args))
	for _, a := range args {
		if a == nil || a.IsZero() {
			continue
		}
		argRF, err := polyOverFieldToRationalFuncMultivariate(a)
		if err != nil || argRF == nil {
			return nil, fmt.Errorf("riobooLogToAtan: cannot render arctangent argument: %w", err)
		}
		c, ar := normalizeOddArctanTerm(coeff, riobooNormalizeArg(argRF))
		terms = append(terms, &RealLogTerm{Coeff: c, Arg: ar, IsArctan: true})
		if step != nil {
			step.AddOutput(fmt.Sprintf("term %d", len(terms)), FieldValue{Tower: "(" + c.String() + ")*arctan(" + ar.String() + ")"})
		}
	}
	return terms, nil
}

// riobooRadicalVar is the indeterminate standing for the imaginary root magnitude r while Rioboo's
// algorithm runs. It is never shown to a user: every term is reduced modulo r^2 - rho before
// rendering. The name is deliberately unusable as an ordinary symbol so it cannot collide with an
// integration variable or a parameter.
const riobooRadicalVar = "__rioboo_r__"

// riobooSplitPolyMVAtRadical writes p, viewed as a polynomial in riobooRadicalVar, in the form
// a0 + a1*r after applying r^2 = rho. Returns a0, a1 free of the radical variable.
//
// This is the specialization step of Bronstein's generic treatment (section 2.8, Theorem 2.8.4).
// Rioboo's recursion is run once with r as an INDEPENDENT INDETERMINATE, which is legitimate
// because the algorithm's correctness needs only BD - AC = G with G dividing A and B -- properties
// that hold for the generic gcd whether or not it coincides with the gcd after specialization.
func riobooSplitPolyMVAtRadical(p *PolyMV, rho *big.Rat) (*RationalFunc, *RationalFunc, bool) {
	if p == nil || rho == nil {
		return nil, nil, false
	}
	pof := PolyMVToPolyOverField(p, riobooRadicalVar)
	if pof == nil {
		return nil, nil, false
	}
	even := rationalZero
	odd := rationalZero
	if pof.Const != nil {
		even = even.Add(pof.Const)
	}
	for term := pof.Head; term != nil; term = term.Next {
		if term.Coeff == nil {
			continue
		}
		scaled := term.Coeff.Mul(NewRationalConst(ratPow(rho, term.Exp/2)))
		if term.Exp%2 == 0 {
			even = even.Add(scaled)
		} else {
			odd = odd.Add(scaled)
		}
	}
	e, o := even.Simplify(), odd.Simplify()
	if e == nil || o == nil {
		return nil, nil, false
	}
	return e, o, true
}

// riobooSplitAtRadical writes rf in the form a0 + a1*r, with a0 and a1 free of the radical
// variable, given r^2 = rho.
//
// The denominator is rationalized in the quadratic extension: (n0+n1*r)/(d0+d1*r) is multiplied
// above and below by the conjugate d0-d1*r, whose product with the denominator is d0^2 - d1^2*rho
// and therefore radical-free.
func riobooSplitAtRadical(rf *RationalFunc, rho *big.Rat) (*RationalFunc, *RationalFunc, bool) {
	if rf == nil || rf.Num == nil || rf.Den == nil || rf.Den.IsZero() {
		return nil, nil, false
	}
	n0, n1, ok1 := riobooSplitPolyMVAtRadical(rf.Num, rho)
	d0, d1, ok2 := riobooSplitPolyMVAtRadical(rf.Den, rho)
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	rhoRF := NewRationalConst(rho)
	den := d0.Mul(d0).Sub(d1.Mul(d1).Mul(rhoRF)).Simplify()
	if den == nil || den.IsZero() {
		// d0^2 = d1^2*rho would make the conjugate vanish, which needs sqrt(rho) in the base
		// field. Decline rather than divide by zero.
		return nil, nil, false
	}
	// riobooNormalizeArg keeps these in normal form; see its comment for why an unexpanded
	// argument changes which candidate spelling downstream routes ship.
	a0 := riobooNormalizeArg(n0.Mul(d0).Sub(n1.Mul(d1).Mul(rhoRF)).Div(den))
	a1 := riobooNormalizeArg(n1.Mul(d0).Sub(n0.Mul(d1)).Div(den))
	if a0 == nil || a1 == nil {
		return nil, nil, false
	}
	return a0, a1, true
}

// RiobooRadicalArctanTerm is one arctangent produced for a conjugate pair whose imaginary root
// magnitude is an irrational r with r^2 rational. Coefficient and argument are each split into a
// radical-free part and the part multiplying r, so a caller holding r's radical representation can
// render them without the radical ever entering the polynomial arithmetic.
type RiobooRadicalArctanTerm struct {
	CoeffBase, CoeffRadical *RationalFunc // Coeff = CoeffBase + CoeffRadical*r
	ArgBase, ArgRadical     *RationalFunc // Arg   = ArgBase   + ArgRadical*r
}

// RiobooRadicalArctanTerms runs Rioboo's LogToAtan for a conjugate pair whose log argument is
// Q + i*r*P, where P and Q are radical-free and the imaginary magnitude r satisfies r^2 = rho.
//
// The pair contributes r * LogToAtan(Q, r*P) = sum_i 2*r*arctan(a_i), so each returned term carries
// the coefficient 2*r before splitting.
func RiobooRadicalArctanTerms(P, Q *RationalFunc, topVar string, rho *big.Rat) ([]RiobooRadicalArctanTerm, error) {
	return riobooRadicalArctanTermsStep(P, Q, topVar, rho, nil)
}

// riobooRadicalArctanTermsStep is RiobooRadicalArctanTerms recording the generic LogToAtan run on
// step (steps mode, Ferratica-k3wnj); the radical appears there as riobooRadicalVar.
func riobooRadicalArctanTermsStep(P, Q *RationalFunc, topVar string, rho *big.Rat, step *DerivationStep) ([]RiobooRadicalArctanTerm, error) {
	if P == nil || Q == nil || rho == nil || rho.Sign() <= 0 {
		return nil, fmt.Errorf("RiobooRadicalArctanTerms: invalid input")
	}
	if topVar == "" || topVar == riobooRadicalVar {
		return nil, fmt.Errorf("RiobooRadicalArctanTerms: invalid integration variable %q", topVar)
	}
	r := NewRationalFunc(NewPolyVar(riobooRadicalVar), polyOne)
	terms, err := riobooArctanTermsStep(Q, P.Mul(r).Simplify(), topVar,
		NewRationalFuncFromInt(2).Mul(r).Simplify(), step)
	if err != nil {
		return nil, err
	}
	out := make([]RiobooRadicalArctanTerm, 0, len(terms))
	for _, t := range terms {
		if t == nil || t.Coeff == nil || t.Arg == nil {
			return nil, fmt.Errorf("RiobooRadicalArctanTerms: malformed term")
		}
		cb, cr, ok1 := riobooSplitAtRadical(t.Coeff, rho)
		ab, ar, ok2 := riobooSplitAtRadical(t.Arg, rho)
		if !ok1 || !ok2 {
			return nil, fmt.Errorf("RiobooRadicalArctanTerms: term is not linear in the radical")
		}
		out = append(out, RiobooRadicalArctanTerm{
			CoeffBase: cb, CoeffRadical: cr, ArgBase: ab, ArgRadical: ar,
		})
	}
	return out, nil
}

// LogToAtan converts the conjugate-log identity with argument A+iB into a SUM of arctangent terms
// with polynomial arguments, via Rioboo's algorithm. See riobooLogToAtanArgs.
func LogToAtan(A, B *RationalFunc, topVar string) ([]*RealLogTerm, error) {
	return LogToAtanScaled(A, B, topVar, big.NewRat(1, 1))
}

// LogToAtanScaled converts the conjugate-log identity with argument A+iB into arctangent terms
// with imaginary root scale r:
//
//	z = ± i*r  =>  Σ z*log(A+iB) = r * LogToAtan(A,B) = Σ_i 2*r*arctan(a_i)
//
// where the a_i are polynomials produced by Rioboo's algorithm. The result is continuous wherever
// the integrand is; the former single -2*r*arctan(B/A) was not.
func LogToAtanScaled(A, B *RationalFunc, topVar string, imagScale *big.Rat) ([]*RealLogTerm, error) {
	if A == nil || B == nil {
		return nil, fmt.Errorf("LogToAtan: nil input")
	}
	if imagScale == nil || imagScale.Sign() == 0 {
		return nil, fmt.Errorf("LogToAtan: invalid imaginary scale")
	}
	coeff := NewRationalConst(new(big.Rat).Mul(big.NewRat(2, 1), imagScale))
	return riobooArctanTerms(A, B, topVar, coeff)
}

// logToAtanScaledStep is LogToAtanScaled or, with imagScaleRF set, LogToAtanScaledRF, recording
// on step (steps mode, Ferratica-k3wnj).
func logToAtanScaledStep(A, B *RationalFunc, topVar string, imagScale *big.Rat, imagScaleRF *RationalFunc, step *DerivationStep) ([]*RealLogTerm, error) {
	if step == nil {
		if imagScaleRF != nil {
			return LogToAtanScaledRF(A, B, topVar, imagScaleRF)
		}
		return LogToAtanScaled(A, B, topVar, imagScale)
	}
	if A == nil || B == nil {
		return nil, fmt.Errorf("LogToAtan: nil input")
	}
	var coeff *RationalFunc
	switch {
	case imagScaleRF != nil && !imagScaleRF.IsZero():
		coeff = NewRationalConst(big.NewRat(2, 1)).Mul(imagScaleRF).Simplify()
	case imagScale != nil && imagScale.Sign() != 0:
		coeff = NewRationalConst(new(big.Rat).Mul(big.NewRat(2, 1), imagScale))
	default:
		return nil, fmt.Errorf("LogToAtan: invalid imaginary scale")
	}
	return riobooArctanTermsStep(A, B, topVar, coeff, step)
}

// LogToAtanScaledRF is LogToAtanScaled with a root scale that is itself a rational function of the
// remaining variables rather than a rational constant.
func LogToAtanScaledRF(A, B *RationalFunc, topVar string, imagScale *RationalFunc) ([]*RealLogTerm, error) {
	if A == nil || B == nil {
		return nil, fmt.Errorf("LogToAtan: nil input")
	}
	if imagScale == nil || imagScale.IsZero() {
		return nil, fmt.Errorf("LogToAtan: invalid imaginary scale")
	}
	coeff := NewRationalConst(big.NewRat(2, 1)).Mul(imagScale).Simplify()
	return riobooArctanTerms(A, B, topVar, coeff)
}

func normalizeOddArctanTerm(coeff, arg *RationalFunc) (*RationalFunc, *RationalFunc) {
	if coeff == nil || arg == nil {
		return coeff, arg
	}
	if arg.Num != nil && arg.Num.Sign() < 0 {
		return coeff.Neg().Simplify(), arg.Neg().Simplify()
	}
	if arg.Den != nil && arg.Den.Sign() < 0 {
		return coeff.Neg().Simplify(), arg.Neg().Simplify()
	}
	return coeff, arg
}

func coeffPolyImaginaryScale(coeffPoly *PolyOverField) (*big.Rat, bool) {
	if coeffPoly == nil || coeffPoly.Degree() != 2 {
		return nil, false
	}
	var aCoeff, bCoeff *RationalFunc
	cCoeff := coeffPoly.Const
	for term := coeffPoly.Head; term != nil; term = term.Next {
		switch term.Exp {
		case 2:
			aCoeff = term.Coeff
		case 1:
			bCoeff = term.Coeff
		}
	}
	if aCoeff == nil || cCoeff == nil {
		return nil, false
	}
	if bCoeff != nil && !bCoeff.IsZero() {
		return nil, false
	}
	aRat := extractConstantRational(aCoeff)
	cRat := extractConstantRational(cCoeff)
	if aRat == nil || cRat == nil || aRat.Sign() == 0 {
		return nil, false
	}
	cOverA := new(big.Rat).Quo(cRat, aRat)
	if cOverA.Sign() <= 0 {
		return nil, false
	}
	r := tryRatSqrt(cOverA)
	if r == nil {
		return nil, false
	}
	return r, true
}

func coeffPolyImaginaryScaleRF(coeffPoly *PolyOverField, zVar, topVar string) (*RationalFunc, bool) {
	if coeffPoly == nil || coeffPoly.Degree() != 2 {
		return nil, false
	}
	var aCoeff, bCoeff *RationalFunc
	cCoeff := coeffPoly.Const
	for term := coeffPoly.Head; term != nil; term = term.Next {
		switch term.Exp {
		case 2:
			aCoeff = term.Coeff
		case 1:
			bCoeff = term.Coeff
		}
	}
	if aCoeff == nil || cCoeff == nil || aCoeff.IsZero() {
		return nil, false
	}
	if bCoeff != nil && !bCoeff.IsZero() {
		return nil, false
	}
	if zVar != "" {
		if rationalFuncContainsVar(aCoeff, zVar) || rationalFuncContainsVar(cCoeff, zVar) {
			return nil, false
		}
	}
	if topVar != "" {
		if rationalFuncContainsVar(aCoeff, topVar) || rationalFuncContainsVar(cCoeff, topVar) {
			return nil, false
		}
	}
	cOverA := cCoeff.Div(aCoeff).Simplify()
	return tryExactRationalFuncSquareRoot(cOverA)
}

func tryExactRationalFuncSquareRoot(rf *RationalFunc) (*RationalFunc, bool) {
	if rf == nil {
		return nil, false
	}
	if rf.IsZero() {
		return rationalZero, true
	}
	numRoot, ok := tryExactPolyMVSquareRoot(rf.Num)
	if !ok {
		return nil, false
	}
	denRoot, ok := tryExactPolyMVSquareRoot(rf.Den)
	if !ok || denRoot == nil || denRoot.IsZero() {
		return nil, false
	}
	return NewRationalFunc(numRoot, denRoot).Simplify(), true
}

func tryExactPolyMVSquareRoot(p *PolyMV) (*PolyMV, bool) {
	if p == nil {
		return nil, false
	}
	if p.IsZero() {
		return polyZero, true
	}
	dense := polyMVToDense(p)
	if len(dense) != 1 {
		return nil, false
	}
	for key, coeff := range dense {
		if coeff == nil || coeff.Sign() < 0 {
			return nil, false
		}
		rootCoeff := tryRatSqrt(coeff)
		if rootCoeff == nil {
			return nil, false
		}
		exps := decodeMonomial(key)
		rootExp := make(map[string]int, len(exps))
		for varName, exp := range exps {
			if exp%2 != 0 {
				return nil, false
			}
			if exp/2 != 0 {
				rootExp[varName] = exp / 2
			}
		}
		return densePolyToPolyMV(densePoly{
			encodeMonomial(rootExp): rootCoeff,
		}), true
	}
	return nil, false
}

func splitPolyMVLinearInVar(p *PolyMV, varName string) (*PolyMV, *PolyMV, bool) {
	if p == nil || p.IsZero() {
		return polyZero, polyZero, true
	}
	if p.Var == "" {
		return p, polyZero, true
	}
	if p.Var == varName {
		constPart := polyZero
		if p.Const != nil && p.Const.Sign() != 0 {
			constPart = NewPolyConst(p.Const)
		}
		linearPart := polyZero
		for term := p.Head; term != nil; term = term.Next {
			if term.Coeff == nil || term.Coeff.IsZero() {
				continue
			}
			if term.Exp != 1 {
				return nil, nil, false
			}
			if !linearPart.IsZero() {
				return nil, nil, false
			}
			linearPart = term.Coeff
		}
		return constPart, linearPart, true
	}

	constPart := polyZero
	if p.Const != nil && p.Const.Sign() != 0 {
		constPart = NewPolyConst(p.Const)
	}
	linearPart := polyZero
	for term := p.Head; term != nil; term = term.Next {
		c0, c1, ok := splitPolyMVLinearInVar(term.Coeff, varName)
		if !ok {
			return nil, nil, false
		}
		monomial := NewPolyMVTerm(p.Var, term.Exp)
		if c0 != nil && !c0.IsZero() {
			constPart = constPart.Add(c0.Mul(monomial))
		}
		if c1 != nil && !c1.IsZero() {
			linearPart = linearPart.Add(c1.Mul(monomial))
		}
	}
	return constPart, linearPart, true
}

func splitArgPolyLinearAtImagScaleRF(argPoly *PolyOverField, zVar string, imagScale *RationalFunc) (*RationalFunc, *RationalFunc, error) {
	if argPoly == nil {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: nil ArgPoly")
	}
	if zVar == "" {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: empty z variable")
	}
	if imagScale == nil || imagScale.IsZero() {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: invalid imaginary scale")
	}
	argRF, err := polyOverFieldToRationalFuncMultivariate(argPoly)
	if err != nil {
		return nil, nil, err
	}
	if argRF == nil || argRF.Den == nil || argRF.Den.IsZero() {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: invalid rational argument")
	}
	if polyMVContainsVar(argRF.Den, zVar) {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: denominator depends on %s", zVar)
	}
	c0, c1, ok := splitPolyMVLinearInVar(argRF.Num, zVar)
	if !ok {
		return nil, nil, fmt.Errorf("splitArgPolyLinearAtImagScaleRF: numerator not linear in %s", zVar)
	}
	denRF := NewRationalFunc(argRF.Den, polyOne)
	realPart := NewRationalFunc(c0, polyOne).Div(denRF).Simplify()
	imagPart := NewRationalFunc(c1, polyOne).Mul(imagScale).Div(denRF).Simplify()
	return realPart, imagPart, nil
}

// tryStructuralRiobooArctan returns the arctangent terms for a conjugate-imaginary residue pair.
// Rioboo's algorithm generally yields SEVERAL arctangents of polynomials rather than one of a
// rational function, so this returns a slice (Ferratica-o3q8).
func tryStructuralRiobooArctan(lp LogPart, topVar string) ([]*RealLogTerm, bool) {
	terms, _, ok := tryStructuralRiobooArctanStep(lp, topVar, nil)
	return terms, ok
}

// tryStructuralRiobooArctanStep is tryStructuralRiobooArctan recording, on a converted pair, a
// LogToReal step (Bronstein box p.69) with its LogToAtan run (steps mode, Ferratica-k3wnj).
// The step is opened only once the residue polynomial is known to have the roots ±i*r, and is
// returned so the caller can record whether the conversion was kept.
func tryStructuralRiobooArctanStep(lp LogPart, topVar string, rec *stepRecorder) ([]*RealLogTerm, *DerivationStep, bool) {
	// This conversion uses the root itself as the residue. A separate c(z)
	// needs its own conjugate-pair calculation and remains in exact RootSum form.
	if lp.RootCoeffPoly != nil || lp.CoeffPoly == nil || lp.ArgPoly == nil || lp.CoeffPoly.Degree() != 2 {
		return nil, nil, false
	}
	zVar := lp.CoeffPoly.Var
	if !isZVariable(zVar) {
		zVar = findZVariable(lp.CoeffPoly)
	}
	if zVar == "" {
		zVar = findZVariable(lp.ArgPoly)
	}
	if zVar == "" {
		return nil, nil, false
	}
	imagScale, ok := coeffPolyImaginaryScale(lp.CoeffPoly)
	var imagScaleRF *RationalFunc
	if !ok {
		if imagScaleRF, ok = coeffPolyImaginaryScaleRF(lp.CoeffPoly, zVar, topVar); !ok {
			return nil, nil, false
		}
	}
	var A, B *RationalFunc
	var err error
	if imagScaleRF == nil {
		A, B, err = splitArgPolyAtImagScale(lp.ArgPoly, zVar, imagScale)
	} else {
		A, B, err = splitArgPolyLinearAtImagScaleRF(lp.ArgPoly, zVar, imagScaleRF)
	}
	if err != nil || A == nil || B == nil {
		return nil, nil, false
	}
	var realStep, atan *DerivationStep
	if rec != nil {
		v := imagScaleRF
		if v == nil {
			v = NewRationalConst(imagScale)
		}
		realStep = beginLogToRealStep(rec, lp)
		realStep.AddWork("R has no z term, so Q = 2*a*u*v = 0 with v > 0 gives u", "0")
		realStep.AddWork("P(0, v) = c - a*v^2 = 0 gives v", v.String())
		realStep.AddWork("S(u + i*v, x) = A + i*B: A", A.String())
		realStep.AddWork("S(u + i*v, x) = A + i*B: B", B.String())
		realStep.AddWork("u*log(A^2 + B^2)", "0, since u = 0")
		defer rec.End(realStep)
		atan = beginLogToAtanStep(rec, "v*LogToAtan(A, B)")
		defer rec.End(atan)
	}
	arctanTerms, err := logToAtanScaledStep(A, B, topVar, imagScale, imagScaleRF, atan)
	if err != nil || len(arctanTerms) == 0 {
		if atan != nil {
			atan.AddWork("LogToAtan did not complete; the pair stays a sum over the roots", fmt.Sprint(err))
		}
		return nil, realStep, false
	}
	return arctanTerms, realStep, true
}

// RealLogTerm represents a logarithmic term in real form.
// Either a real log term: coeff * log(arg)
// Or an arctan term: coeff * arctan(arg)
// Or an arcsin term: coeff * arcsin(arg)
type RealLogTerm struct {
	Coeff    *RationalFunc // Coefficient (always real)
	Arg      *RationalFunc // Argument of log, arctan, or arcsin
	IsArctan bool          // If true, this is arctan(Arg)
	IsArcsin bool          // If true, this is arcsin(Arg)
}

// LogToReal implements Bronstein's algorithm for converting complex logarithms
// to real form (Rioboo-Rothstein-Trager).
//
// Given a list of log terms Σ cᵢ·log(vᵢ) where cᵢ are algebraic and vᵢ are polynomials,
// returns an equivalent sum using only real logarithms and arctangents.
//
// The key insight: if α and ᾱ are complex conjugates with
//
//	c·log(v(x,α)) + c̄·log(v(x,ᾱ))
//
// then this equals:
//
//	Re(c)·log|v|² + 2·Im(c)·arctan(Im(v)/Re(v))
//
// Reference: Bronstein, "Symbolic Integration I", Section 5.12
func LogToReal(logParts []LogPart, topVar string) ([]*RealLogTerm, error) {
	if len(logParts) == 0 {
		return nil, nil
	}

	// For simple cases where coefficients are already real
	realTerms := make([]*RealLogTerm, 0, len(logParts))

	for _, lp := range logParts {
		// Extract coefficient and argument from the LogPart
		// LogPart has CoeffPoly (s_i(z)) and ArgPoly (g_i(t,z))
		// For simplification, we convert these to RationalFunc form

		// Skip LogParts with non-constant coefficient polynomials.
		// These require symbolic sum notation and cannot be simplified here.
		if !riobooConvertibleLogPart(lp) {
			// Don't process - let formatLogPartSimple handle with symbolic notation
			continue
		}

		// The coefficient is typically evaluated at roots of CoeffPoly
		// For now, use a unit coefficient for real terms
		coeff := rationalOne
		if lp.CoeffPoly != nil && !lp.CoeffPoly.IsZero() {
			// Extract constant coefficient if available
			if lp.CoeffPoly.Const != nil {
				coeff = lp.CoeffPoly.Const
			}
		}

		// The argument is ArgPoly evaluated appropriately.
		// Always convert the full ArgPoly (not just its constant term) to avoid
		// dropping the variable part as happened with sec(x) → log(-1).
		// Prefer the multivariate conversion so coefficient denominators are preserved.
		var arg *RationalFunc
		if lp.ArgPoly != nil {
			if argRF, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly); err == nil && argRF != nil {
				arg = argRF
			}
		}

		// Check if the coefficient is real (in the base field)
		if isRealCoefficient(coeff) {
			realTerms = append(realTerms, &RealLogTerm{
				Coeff:    coeff,
				Arg:      arg,
				IsArctan: false,
			})
			continue
		}

		// Complex coefficient case - need to find conjugate pair
		// and convert to real form
		// For now, just keep as log (full implementation would pair conjugates)
		realTerms = append(realTerms, &RealLogTerm{
			Coeff:    coeff,
			Arg:      arg,
			IsArctan: false,
		})
	}

	// 1. Try to recognize standard patterns (like x^2+1)
	realTerms = recognizeArctanPatterns(realTerms, topVar)

	// 2. Perform general conjugate pairing for everything else
	// This activates the logic in ConvertToArctan to find and convert
	// conjugate pairs of complex logarithms to real arctangents
	realTerms = ConvertToArctan(realTerms, topVar)

	return realTerms, nil
}

// isRealCoefficient checks if a RationalFunc represents a real number.
// For coefficients in k(x) where k = Q, everything is real.
// This becomes more complex with algebraic extensions.
func isRealCoefficient(r *RationalFunc) bool {
	if r == nil {
		return true
	}
	// For now, all rational functions over Q(x) are considered real
	// A full implementation would check algebraic extensions for imaginary parts
	return true
}

// recognizeArctanPatterns looks for patterns that indicate arctangent.
// The key pattern is: if we have log(x+α) + log(x-α) where α² = -1,
// this corresponds to log(x²+1) which often comes from arctan.
//
// More generally: log((a+bi)) where b/a gives the arctan argument.
func recognizeArctanPatterns(terms []*RealLogTerm, topVar string) []*RealLogTerm {
	result := make([]*RealLogTerm, 0, len(terms))

	for i := 0; i < len(terms); i++ {
		term := terms[i]

		// Check for x² + 1 pattern (comes from ∫1/(x²+1))
		if isXSquaredPlusOne(term.Arg, topVar) {
			// log(x² + 1) with coefficient c becomes:
			// We keep it as log, but note this often accompanies arctan
			// The actual arctan comes from the imaginary coefficient pairing
			result = append(result, term)
			continue
		}

		// Check for linear x + c pattern that could be paired
		if isLinearInVar(term.Arg, topVar) {
			// Could be part of an arctan pattern - needs conjugate matching
			result = append(result, term)
			continue
		}

		result = append(result, term)
	}

	return result
}

// isXSquaredPlusOne checks if r = x² + 1 for some variable x.
func isXSquaredPlusOne(r *RationalFunc, topVar string) bool {
	if r == nil || !r.Den.IsOne() {
		return false
	}

	p := r.Num
	if p.Var != topVar {
		return false
	}

	// Check for degree 2 with coefficient 1
	if p.Head == nil || p.Head.Exp != 2 {
		return false
	}
	if !p.Head.Coeff.IsOne() {
		return false
	}

	// Check for constant term = 1
	if p.Const == nil || p.Const.Cmp(big.NewRat(1, 1)) != 0 {
		return false
	}

	// Check no linear term
	if p.Head.Next != nil {
		return false
	}

	return true
}

// isLinearInVar checks if r is linear in the given variable: ax + b
func isLinearInVar(r *RationalFunc, topVar string) bool {
	if r == nil || !r.Den.IsOne() {
		return false
	}

	p := r.Num
	if p.Var != topVar {
		return false
	}

	// Should have degree 1
	if p.Head == nil || p.Head.Exp != 1 {
		return false
	}

	// No higher terms
	if p.Head.Next != nil {
		return false
	}

	return true
}

// ApplyRiobooSimplification applies the Rioboo algorithm to convert complex logarithms
// to real form (arctangents and real logarithms). This modifies the IntegrationResult
// in-place by populating RealLogParts and ArctanParts from LogParts.
//
// The Rioboo algorithm converts conjugate pairs of complex logarithms:
//
//	c*log(x + α) + c̄*log(x + ᾱ) → 2*Re(c)*log|x+α| + 2*Im(c)*arctan(...)
//
// This is called automatically after ResidueReduce to produce user-friendly output.
func ApplyRiobooSimplification(result *IntegrationResult, topVar string) error {
	return applyRiobooSimplificationStep(result, topVar, nil)
}

// applyRiobooSimplificationStep is ApplyRiobooSimplification recording one LogToReal step per
// converted pair, and whether the exact derivative check committed the conversion (steps mode,
// Ferratica-k3wnj). A nil recorder records nothing.
func applyRiobooSimplificationStep(result *IntegrationResult, topVar string, rec *stepRecorder) error {
	if result == nil {
		return fmt.Errorf("ApplyRiobooSimplification: nil result")
	}

	// If no log parts, nothing to convert
	if len(result.LogParts) == 0 {
		return nil
	}

	// Partition the source terms so each one ends up with EXACTLY ONE owner: it is either
	// retained verbatim in LogParts, or replaced by the real terms produced for it.
	//
	// Both failure modes of a non-exclusive split are real. A term left in LogParts *and*
	// represented in RealLogParts is differentiated twice by VerifyIntegrationResult. A term
	// in neither list is silently dropped. The latter used to happen on every result that
	// mixed convertible and non-convertible residues: LogToReal skips RootSum residues
	// (riobooConvertibleLogPart), yet this function republished every source term in
	// LogParts and then overwrote RealLogParts, so consumers — which treat a non-empty
	// RealLogParts as superseding LogParts wholesale — annihilated precisely the skipped
	// ones. ∫log(sin x)/(1+sin x) dx lost 2·log(u) − 2·arctan(u) that way and was reported
	// non-elementary.
	var (
		convertedSources []LogPart
		retainedSources  []LogPart
		convertible      []LogPart
		structuralTerms  []*RealLogTerm
	)
	var recorded []*DerivationStep
	for _, lp := range result.LogParts {
		if rts, realStep, ok := tryStructuralRiobooArctanStep(lp, topVar, rec); ok && len(rts) > 0 {
			if realStep != nil {
				recorded = append(recorded, realStep)
			}
			convertedSources = append(convertedSources, lp)
			structuralTerms = append(structuralTerms, rts...)
			continue
		}
		if !riobooConvertibleLogPart(lp) {
			retainedSources = append(retainedSources, lp)
			continue
		}
		convertedSources = append(convertedSources, lp)
		convertible = append(convertible, lp)
	}
	if len(convertedSources) == 0 {
		// Nothing this pass can convert. Leaving the result untouched is also what makes a
		// second application a no-op.
		return nil
	}

	realLogParts, err := LogToReal(convertible, topVar)
	if err != nil {
		return fmt.Errorf("ApplyRiobooSimplification: %w", err)
	}

	produced := make([]*RealLogTerm, 0, len(structuralTerms)+len(realLogParts))
	produced = append(produced, structuralTerms...)
	produced = append(produced, realLogParts...)
	kept := produced[:0]
	for _, lt := range produced {
		if lt == nil {
			continue
		}
		// Simplify the arguments and coefficients
		if lt.Arg != nil {
			lt.Arg = lt.Arg.Simplify()
		}
		if lt.Coeff != nil {
			lt.Coeff = lt.Coeff.Simplify()
		}
		kept = append(kept, lt)
	}
	produced = kept

	// Transactional commit. The rewrite is sound only if the terms produced for
	// convertedSources have the same derivative as convertedSources themselves; everything
	// above was computed on local slices, so returning here leaves the caller's result
	// exactly as it was found.
	if !riobooConversionPreservesDerivative(convertedSources, produced, topVar) {
		for _, s := range recorded {
			s.AddWork("D(real form) = D(complex form), checked exactly", "fails: the conversion is not kept and the logarithms stay complex")
		}
		return nil
	}
	for _, s := range recorded {
		s.AddWork("D(real form) = D(complex form), checked exactly", "holds")
	}

	var logTerms []*RealLogTerm
	var arctanTerms []*RealLogTerm
	for _, lt := range produced {
		if lt.IsArctan {
			arctanTerms = append(arctanTerms, lt)
		} else {
			logTerms = append(logTerms, lt)
		}
	}

	// Commit. Append rather than assign: RealLogParts/ArctanParts may already carry terms
	// merged in from a sub-integration by combineIntegrationResults, and those have no
	// representation in LogParts to be recovered from if they are overwritten here.
	result.LogParts = retainedSources
	result.RealLogParts = concatRealLogTerms(result.RealLogParts, logTerms)
	result.ArctanParts = concatRealLogTerms(result.ArctanParts, arctanTerms)

	return nil
}

// riobooConvertibleLogPart reports whether LogToReal can produce a closed real form for lp.
//
// LogToReal can only evaluate a residue whose defining polynomial s_i(z) is constant. A
// non-constant s_i(z) denotes the formal sum Σ_{s_i(α)=0} α·log(g_i(t,α)), which has no
// finite real-log/arctangent expansion here and has to stay in RootSum form for the
// symbolic-sum formatter. LogToReal and ApplyRiobooSimplification both consult this single
// predicate, so the set of terms LogToReal silently skips cannot drift from the set
// ApplyRiobooSimplification believes it converted.
func riobooConvertibleLogPart(lp LogPart) bool {
	return lp.CoeffPoly == nil || lp.CoeffPoly.Degree() <= 0
}

// riobooConversionPreservesDerivative decides D(Σ produced) = D(Σ sources) exactly.
//
// Both sides are logarithms and arctangents of rational functions of topVar whose
// coefficients are free of topVar, so the identity under test is an identity in ℚ(topVar)
// and the ordinary derivation D(topVar) = 1 decides it. Comparing derivatives rather than
// the terms themselves is the point: the Rioboo real form legitimately differs from the
// complex-log form by a constant of integration (arctangent branch), and that is the only
// discrepancy this must tolerate.
func riobooConversionPreservesDerivative(sources []LogPart, produced []*RealLogTerm, topVar string) bool {
	if topVar == "" {
		return false
	}
	field := NewDifferentialField(topVar)
	if field == nil || field.DerivOp == nil {
		return false
	}
	D := field.DerivOp

	srcNum, srcDen, err := differentiateLogParts(sources, D)
	if err != nil {
		return false
	}

	var logs, arctans []*RealLogTerm
	for _, lt := range produced {
		if lt == nil {
			continue
		}
		if lt.IsArcsin {
			// differentiateRealLogParts/differentiateArctanParts cannot score an arcsin
			// term, so the transaction is not decidable and must not be committed.
			return false
		}
		if lt.IsArctan {
			arctans = append(arctans, lt)
		} else {
			logs = append(logs, lt)
		}
	}

	gotNum, gotDen, err := differentiateRealLogParts(logs, D)
	if err != nil {
		return false
	}
	arctanNum, arctanDen, err := differentiateArctanParts(arctans, D)
	if err != nil {
		return false
	}
	if arctanNum != nil && !arctanNum.IsZero() {
		gotNum, gotDen = addRationalFunctions(gotNum, gotDen, arctanNum, arctanDen)
	}

	if srcNum == nil || srcDen == nil || gotNum == nil || gotDen == nil {
		return false
	}

	// Normalize both sides to a single multivariate rational function before comparing.
	// The two differentiators legitimately return different encodings of the same value —
	// differentiateLogParts yields 2/(x²+1) as a PolyOverField fraction (num 2, den x²+1),
	// while differentiateArctanParts yields it as a constant whose coefficient is the
	// RationalFunc 2/(x²+1). Cross-multiplying those directly would mix the polynomial
	// variable x with the x living inside a coefficient and never cancel.
	srcRF, err := polyOverFieldFracToRationalFuncMultivariate(srcNum, srcDen)
	if err != nil || srcRF == nil {
		return false
	}
	gotRF, err := polyOverFieldFracToRationalFuncMultivariate(gotNum, gotDen)
	if err != nil || gotRF == nil {
		return false
	}
	diff := srcRF.Sub(gotRF)
	if diff == nil {
		return false
	}
	if diff.IsZero() {
		return true
	}
	diff = diff.Simplify()
	return diff != nil && diff.IsZero()
}

// polyOverFieldToRationalFunc converts PolyOverField numerator and denominator
// to a single RationalFunc. Only works if the PolyOverField is effectively
// a constant (no symbolic variable in the top level).
func polyOverFieldToRationalFunc(num, den *PolyOverField) *RationalFunc {
	if num == nil || num.IsZero() {
		return rationalZero
	}
	if den == nil || den.IsZero() {
		return nil // Division by zero
	}

	// If both are constants, extract and divide
	if num.Var == "" && den.Var == "" {
		numRF := num.Const
		denRF := den.Const
		if numRF == nil {
			return rationalZero
		}
		if denRF == nil || denRF.IsZero() {
			return nil
		}
		return numRF.Div(denRF)
	}

	rf, err := polyOverFieldFracToRationalFuncMultivariate(num, den)
	if err != nil || rf == nil {
		return nil
	}
	return rf
}

// ConvertToArctan attempts to recognize when a log sum represents an arctangent.
//
// The classical result: arctan(x) = (1/2i) * log((1+ix)/(1-ix))
//
// So if we see: c*log(a+bx) + c̄*log(a-bx) where c has imaginary part,
// this may be convertible to arctan form.
//
// For the specific case of ∫1/(x²+1):
// Rothstein-Trager produces roots α where α² = -1 (i.e., α = ±i)
// The result is (1/2i)*log(x-i) - (1/2i)*log(x+i)
// = (1/2i)*log((x-i)/(x+i))
// = arctan(x)  (by the formula above)
func ConvertToArctan(logTerms []*RealLogTerm, topVar string) []*RealLogTerm {
	// Look for conjugate pairs that can be converted to arctan
	result := make([]*RealLogTerm, 0)
	used := make(map[int]bool)

	for i := 0; i < len(logTerms); i++ {
		if used[i] {
			continue
		}

		term1 := logTerms[i]

		// Try to find a conjugate pair
		foundPair := false
		for j := i + 1; j < len(logTerms); j++ {
			if used[j] {
				continue
			}

			term2 := logTerms[j]

			// Check if term1 and term2 form a conjugate pair
			if areConjugatePair(term1, term2, topVar) {
				// Convert to arctan
				arctanTerm := convertPairToArctan(term1, term2, topVar)
				if arctanTerm != nil {
					result = append(result, arctanTerm)
					used[i] = true
					used[j] = true
					foundPair = true
					break
				}
			}
		}

		if !foundPair {
			result = append(result, term1)
		}
	}

	return result
}

// areConjugatePair checks if two log terms form a conjugate pair.
// This requires checking if their arguments are conjugates and
// their coefficients are conjugates.
//
// For complex logarithms from Rothstein-Trager:
// - c*log(x + α) and c̄*log(x + ᾱ) are conjugate pairs
// - The coefficients c and c̄ must be complex conjugates
// - The constants α and ᾱ in the arguments must be complex conjugates
func areConjugatePair(t1, t2 *RealLogTerm, topVar string) bool {
	// Both must be log terms (not already arctan)
	if t1.IsArctan || t2.IsArctan {
		return false
	}

	// Check if arguments are of form (x + a) and (x - a)
	arg1 := t1.Arg
	arg2 := t2.Arg

	if arg1 == nil || arg2 == nil {
		return false
	}

	// For linear arguments ax + b, check if they differ only in the constant
	if !isLinearInVar(arg1, topVar) || !isLinearInVar(arg2, topVar) {
		return false
	}

	// Extract the linear structure: arg = a*x + b
	a1, b1 := extractLinearCoeffs(arg1, topVar)
	a2, b2 := extractLinearCoeffs(arg2, topVar)

	// Leading coefficients must be equal
	if a1 == nil || a2 == nil {
		return false
	}
	if !rationalFuncEqual(a1, a2) {
		return false
	}

	// For conjugate pair, b1 and b2 must be conjugates
	// In the real case (algebraic roots), this means b1 = -b2 for imaginary parts
	// or b1 and b2 are roots of the same irreducible quadratic with negative discriminant

	// Check if b1 + b2 = 0 (for pure imaginary conjugates like +i and -i)
	if b1 != nil && b2 != nil {
		sum := b1.Add(b2)
		if sum.IsZero() || IsZeroConstant(sum) {
			// In Q, conjugation is identity; real shifts ±a are not conjugates unless a=0.
			if b1Rat, ok1 := rationalFuncAsRat(b1.Simplify()); ok1 {
				if b2Rat, ok2 := rationalFuncAsRat(b2.Simplify()); ok2 {
					if b1Rat.Cmp(b2Rat) != 0 {
						return false
					}
				}
			}
			// Also check coefficients are conjugate-related
			return checkCoefficientsConjugate(t1.Coeff, t2.Coeff)
		}
	}

	// Check for algebraic conjugates from the same minimal polynomial
	// This would require tracking the minimal polynomial of the constants
	if b1 != nil && b2 != nil {
		if areAlgebraicConjugates(b1, b2) {
			return checkCoefficientsConjugate(t1.Coeff, t2.Coeff)
		}
	}

	return false
}

// extractLinearCoeffs extracts a and b from ax + b.
func extractLinearCoeffs(r *RationalFunc, topVar string) (*RationalFunc, *RationalFunc) {
	if r == nil || !r.Den.IsOne() {
		return nil, nil
	}

	p := r.Num
	if p.Var != topVar {
		// r is a constant
		return nil, r
	}

	a := rationalZero
	b := rationalZero

	if p.Const != nil && p.Const.Sign() != 0 {
		b = NewRationalConst(p.Const)
	}

	for term := p.Head; term != nil; term = term.Next {
		coeff := NewRationalFunc(term.Coeff, polyOne)
		switch term.Exp {
		case 1:
			a = a.Add(coeff).Simplify()
		case 0:
			b = b.Add(coeff).Simplify()
		default:
			// Not linear in topVar.
			return nil, nil
		}
	}

	return a, b
}

// checkCoefficientsConjugate checks if two coefficients are complex conjugates.
// For real coefficients c and -c are related (imaginary unit factor).
// For complex coefficients, c and c̄ should have equal real parts and opposite imaginary parts.
func checkCoefficientsConjugate(c1, c2 *RationalFunc) bool {
	if c1 == nil || c2 == nil {
		return false
	}

	// Case 1: c1 = c2 (both real, which happens for symmetric log sums)
	if rationalFuncEqual(c1, c2) {
		return true
	}

	// Case 2: c1 = -c2 (for imaginary coefficients like 1/2i and -1/2i)
	neg := c2.Neg()
	if rationalFuncEqual(c1, neg) {
		return true
	}

	// Case 3: True complex conjugates (would need algebraic number support)
	// For c = a + bi and c̄ = a - bi:
	// - Real parts equal: Re(c1) = Re(c2)
	// - Imaginary parts opposite: Im(c1) = -Im(c2)

	return false
}

// areAlgebraicConjugates checks if two rational functions represent
// conjugate algebraic numbers.
func areAlgebraicConjugates(r1, r2 *RationalFunc) bool {
	if r1 == nil || r2 == nil {
		return false
	}

	// Both should be constants (no variable)
	if !r1.IsConstant() || !r2.IsConstant() {
		return false
	}

	// For purely rational numbers, only r1 = r2 makes them "conjugates"
	// Complex conjugates require algebraic extensions.
	if r1Rat, ok1 := rationalFuncAsRat(r1.Simplify()); ok1 {
		if r2Rat, ok2 := rationalFuncAsRat(r2.Simplify()); ok2 {
			return r1Rat.Cmp(r2Rat) == 0
		}
	}

	// Heuristic fallback for non-rational constants (e.g. ±i-like representations):
	// treat r1 = -r2 as conjugate.
	sum := r1.Add(r2)
	if sum.IsZero() || IsZeroConstant(sum) {
		return true
	}

	return false
}

// rationalFuncEqual checks if two rational functions are equal.
func rationalFuncEqual(r1, r2 *RationalFunc) bool {
	if r1 == nil && r2 == nil {
		return true
	}
	if r1 == nil || r2 == nil {
		return false
	}

	// r1/r2 - 1 = 0 ?
	// Or equivalently, r1*den2 - r2*den1 = 0
	diff := r1.Sub(r2)
	return diff.IsZero() || IsZeroConstant(diff)
}

// convertPairToArctan converts a conjugate pair of log terms to arctan form.
//
// The key identity (Rioboo):
//
//	c*log(x + α) + c̄*log(x + ᾱ) = 2*Re(c)*log|x + α| + 2*Im(c)*arctan(Im(x+α)/Re(x+α))
//
// For the common case from ∫1/(x²+1):
//
//	(1/2i)*log(x+i) + (-1/2i)*log(x-i)
//	= (1/2i - 1/2i)*log|x+i| + 2*(1/2)*arctan(1/x)
//	Wait, let's be more careful...
//
// The correct formula for c*log(x-α) + c̄*log(x-ᾱ) where α = a + bi:
//
//	= Re(c)*log((x-a)² + b²) + Im(c)*arctan(b/(x-a))
//	or equivalently using atan2:
//	= Re(c)*log|x - α|² + 2*Im(c)*arctan(Im(x-α)/Re(x-α))
//
// For ∫1/(1+x²), Rothstein-Trager gives:
//
//	c₁ = 1/(2i), α₁ = i  → log(x - i)
//	c₂ = -1/(2i), α₂ = -i → log(x + i)
//
// Converting:
//
//	(1/2i)*log(x-i) + (-1/2i)*log(x+i)
//	Re(1/2i) = 0, Im(1/2i) = -1/2
//	So: 0*log|x-i|² + 2*(-1/2)*arctan(Im(x-i)/Re(x-i))
//	= -arctan(-1/x) = arctan(1/x)... hmm, signs
//
// Actually the simpler formula:
//
//	(1/2i)*log(z) - (1/2i)*log(z̄) = (1/2i)*log(z/z̄) = arctan(Im(z)/Re(z))
//
// For z = x - i: Im(z) = -1, Re(z) = x
//
//	arctan(-1/x)
//
// But we want arctan(x), so there's a sign/reciprocal issue...
//
// The standard result is: arctan(x) = (1/2i)*log((1+ix)/(1-ix))
// Let's verify: log(x+i) - log(x-i) = log((x+i)/(x-i))
// And (x+i)/(x-i) * (x+i)/(x+i) = (x+i)²/(x²+1) = (x²+2ix-1)/(x²+1)
// So Re = (x²-1)/(x²+1), Im = 2x/(x²+1)
// arctan(Im/Re) = arctan(2x/(x²-1))... not quite arctan(x)
//
// The issue is the standard form uses log((1+ix)/(1-ix)), not log(x+i)-log(x-i).
func convertPairToArctan(t1, t2 *RealLogTerm, topVar string) *RealLogTerm {
	if t1 == nil || t2 == nil {
		return nil
	}

	// Extract the coefficients and arguments
	c1, c2 := t1.Coeff, t2.Coeff
	arg1, arg2 := t1.Arg, t2.Arg

	if c1 == nil || c2 == nil || arg1 == nil || arg2 == nil {
		return nil
	}

	// Extract the linear structure: arg = a·x + b
	a1, b1 := extractLinearCoeffs(arg1, topVar)
	a2, b2 := extractLinearCoeffs(arg2, topVar)

	if b1 == nil || b2 == nil {
		return nil
	}

	// For a valid conjugate pair the slopes must be equal (both are real).
	if a1 != nil && a2 != nil {
		diff := a1.Sub(a2).Simplify()
		if !diff.IsZero() {
			return nil
		}
	}

	// For conjugates, b1 = α and b2 = ᾱ = -α (pure imaginary case)
	// The arctan contribution comes from the antisymmetric part of the coefficients.
	//
	// Identity (Rioboo):
	//   c₁·log(a·x + b₁) + c₂·log(a·x + b₂)
	//   = c₁·log(a·x + b₁) + c₂·log(a·x - b₁)        [since b₂ = -b₁]
	//
	// When c₁ = -c₂ (antisymmetric):
	//   → c₁ · log((a·x + b₁)/(a·x - b₁))
	//   This is proportional to arctan(a·x / b₁) via the identity
	//   log((1+u)/(1-u)) = 2·arctanh(u), and for imaginary b₁ gives arctan.

	// Case 1: Pure imaginary constants (b1 = -b2)
	sum := b1.Add(b2)
	if sum.IsZero() || IsZeroConstant(sum) {
		// In Q, conjugation is identity: real shifts ±a (a != 0) are not
		// a conjugate-imaginary pair and must not be converted to arctan.
		if b1Rat, ok1 := rationalFuncAsRat(b1.Simplify()); ok1 {
			if b2Rat, ok2 := rationalFuncAsRat(b2.Simplify()); ok2 {
				if b1Rat.Cmp(b2Rat) != 0 {
					return nil
				}
			}
		}

		// To produce a pure arctan term we require antisymmetric coefficients:
		// c₁ + c₂ = 0.
		csum := c1.Add(c2).Simplify()
		if csum.IsZero() || IsZeroConstant(csum) || rationalFuncEqual(csum, rationalZero) {
			coeff := b1.Mul(c1.Sub(c2)).Simplify()
			if coeff != nil && !coeff.IsZero() {
				// Build arctan argument: a₁·x / b₁
				// (When a₁ = 1 and b₁ = i this reduces to just x.)
				xVar := NewPolyVar(topVar)
				arctanArg := NewRationalFunc(xVar, polyOne)

				// Scale by a₁ if present and non-unit
				if a1 != nil && !a1.IsZero() && !a1.IsOne() {
					arctanArg = arctanArg.Mul(a1)
				}

				// Divide by b₁ if present and non-unit
				if b1 != nil && !b1.IsZero() && !b1.IsOne() {
					arctanArg = arctanArg.Div(b1)
				}

				candidate := &RealLogTerm{
					Coeff:    coeff,
					Arg:      arctanArg.Simplify(),
					IsArctan: true,
				}
				if equivalentLogPairAndArctan(t1, t2, candidate, topVar) {
					return candidate
				}
				return nil
			}
		}
	}

	// Case 2: General complex constants
	// Use the formula: Re(c)*log|arg|² + 2*Im(c)*arctan(Im(arg)/Re(arg))

	// Since we don't have explicit real/imaginary decomposition of
	// arbitrary algebraic numbers, we handle the simple cases and
	// return nil for complex cases requiring more infrastructure

	return nil
}

func equivalentLogPairAndArctan(t1, t2, atanTerm *RealLogTerm, topVar string) bool {
	if t1 == nil || t2 == nil || atanTerm == nil || atanTerm.Arg == nil {
		return false
	}
	if topVar == "" {
		topVar = "x"
	}
	D := &DiffOperator{
		VarDeriv: map[string]*RationalFunc{
			topVar: rationalOne,
		},
	}

	logDeriv := rationalZero
	for _, term := range []*RealLogTerm{t1, t2} {
		if term == nil || term.Coeff == nil || term.Arg == nil {
			continue
		}
		dArg := D.DerivRationalFunc(term.Arg)
		if dArg == nil {
			return false
		}
		logDeriv = logDeriv.Add(term.Coeff.Mul(dArg).Div(term.Arg))
	}

	dArg := D.DerivRationalFunc(atanTerm.Arg)
	if dArg == nil || atanTerm.Coeff == nil {
		return false
	}
	atanDen := rationalOne.Add(atanTerm.Arg.Mul(atanTerm.Arg))
	if atanDen == nil || atanDen.IsZero() {
		return false
	}
	atanDeriv := atanTerm.Coeff.Mul(dArg).Div(atanDen)

	diff := logDeriv.Sub(atanDeriv).Simplify()
	return diff != nil && (diff.IsZero() || IsZeroConstant(diff))
}

// RealLogTermString returns a string representation of a RealLogTerm.
func (r *RealLogTerm) String() string {
	if r == nil {
		return "0"
	}

	coeffStr := "1"
	if r.Coeff != nil && !r.Coeff.IsOne() {
		coeffStr = fmt.Sprintf("(%s)", r.Coeff.String())
	}

	argStr := "?"
	if r.Arg != nil {
		argStr = r.Arg.String()
	}

	// Handle arcsin case
	if r.IsArcsin {
		if r.Coeff != nil && r.Coeff.IsOne() {
			return fmt.Sprintf("arcsin(%s)", argStr)
		}
		return fmt.Sprintf("%s*arcsin(%s)", coeffStr, argStr)
	}

	if r.IsArctan {
		if r.Coeff != nil && r.Coeff.IsOne() {
			return fmt.Sprintf("arctan(%s)", argStr)
		}
		return fmt.Sprintf("%s*arctan(%s)", coeffStr, argStr)
	}

	if r.Coeff != nil && r.Coeff.IsOne() {
		return fmt.Sprintf("log(%s)", argStr)
	}
	return fmt.Sprintf("%s*log(%s)", coeffStr, argStr)
}
