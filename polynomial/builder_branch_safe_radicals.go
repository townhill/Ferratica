package polynomial

// Branch-safe radicals in the FieldBuilder (Ferratica-64obz).
//
// The builder's radicals are ALGEBRAIC: a generator y with y^n = f stands for some root of
// y^n = f, and the tower identifies radicals that agree up to a root of unity (sqrt(s^2) = s,
// sqrt(x)*sqrt(x+1) = sqrt(x^2+x), sqrt(1/x) = 1/sqrt(x), (x^2)^(1/3) = x^(2/3)). That is what
// Trager's algorithm needs, and integration, verification and the internal SimplifyString keep it.
// The PUBLIC simplifier prints its output as an identity, with variables real and every function
// on its principal branch (z^(p/q) = exp((p/q) Log z), sqrt cut (-inf, 0], value from above), so
// there every identification that is valid only up to a root of unity is a wrong answer for some
// real x.
//
// With SetBranchSafeRadicals(true) the builder therefore either builds a rewrite it can prove exact
// on principal branches or returns errBranchUnsafeRadical, which the public simplifier answers by
// keeping the input's radicals (simplifyStringInternalMode). The proofs, all from Corless-Jeffrey,
// The Unwinding Number, SIGSAM Bulletin 30(2) (1996), pdf/Corless_Jeffrey_*.pdf (PDF page N =
// journal page 27+N):
//
//   - sqrt(s^2) for real s is |s|, not s (sec. 5.2, p.32, Aslaksen test 2): a perfect-power root is
//     extracted only for an s whose sign is proved (signOfRationalFunc); an even root of a negative s gives
//     -s = |s|; an odd root of a negative s ((-8)^(1/3) = 1 + i*sqrt(3)) is not real, so it is refused.
//   - (z1*z2)^w = z1^w z2^w exp(2*pi*i*w*K(ln z1 + ln z2)) (Theorem 5, pp.30-31): a product of two
//     radicals is the radical of the product when one radicand is a positive real (arg(c*z) = arg z),
//     when both are decided by sqrtMergeIsBranchSafe, and in no other case the builder can see.
//     A quotient r = ri/rj (sqrt(r) = sqrt(ri)/sqrt(rj)) is the same merge of r and rj, since
//     ri = r*rj; ri being positive is not enough: for ri > 0 > rj, arg(ri/rj) = pi but
//     -arg(rj) = -pi. A reciprocal sqrt(1/g) = 1/sqrt(g) needs g > 0.
//   - (z^v)^w = z^(vw) exp(2*pi*i*w*K(v ln z)) (Theorem 5(c)): powers of the SAME base always add
//     exponents (exp(a Log z) exp(b Log z) = exp((a+b) Log z)), so a radical z^(e) is reused for
//     z^(e') when e'-k*e is an integer for some k; z^(p/q) is never identified with (z^p)^(1/q).
//
// A generator's meaning is recorded in radicalForms: y = base^(num/den), the principal power of its
// base. The record exists only under the option, so integration pays nothing.

import (
	"errors"
	"fmt"
	"math/cmplx"

	"ferratica/ast"
	"ferratica/parser"
)

// errBranchUnsafeRadical is returned (wrapped, with context) by a FieldBuilder in branch-safe mode
// instead of an algebraic radical identification that holds only up to a root of unity.
var errBranchUnsafeRadical = errors.New("radical identification is valid only up to a root of unity")

func branchUnsafeRadicalError(format string, args ...any) error {
	return fmt.Errorf("%w: %s", errBranchUnsafeRadical, fmt.Sprintf(format, args...))
}

// radicalForm records that a radical generator y equals base^(num/den) on principal branches:
// exp((num/den) * Log base).
type radicalForm struct {
	base     *RationalFunc
	num, den int
}

// SetBranchSafeRadicals makes the builder refuse every radical identification that is valid only
// algebraically (see the file comment). Call it BEFORE building. It is OFF by default: integration,
// verification and the internal SimplifyString rely on the algebraic identifications.
func (fb *FieldBuilder) SetBranchSafeRadicals(enabled bool) {
	fb.branchSafeRadicals = enabled
}

// recordRadicalForm notes that the new generator varName denotes base^(num/den). It is a no-op
// outside branch-safe mode.
func (fb *FieldBuilder) recordRadicalForm(varName string, base *RationalFunc, num, den int) {
	if !fb.branchSafeRadicals || varName == "" || base == nil {
		return
	}
	if fb.radicalForms == nil {
		fb.radicalForms = make(map[string]radicalForm)
	}
	fb.radicalForms[varName] = radicalForm{base: base, num: num, den: den}
}

// signSet is the set of signs a real quantity can take, as a bit mask; 0 means "possibly not real,
// nothing proved". The arithmetic below is interval-style sign arithmetic with no correlation
// between operands, so every set is a sound over-approximation.
type signSet uint8

const (
	signNeg  signSet = 1
	signZero signSet = 2
	signPos  signSet = 4
	signAny  signSet = signNeg | signZero | signPos
)

func (a signSet) add(b signSet) signSet {
	if a == 0 || b == 0 {
		return 0
	}
	var out signSet
	for _, x := range []signSet{signNeg, signZero, signPos} {
		for _, y := range []signSet{signNeg, signZero, signPos} {
			if a&x == 0 || b&y == 0 {
				continue
			}
			switch {
			case x == signZero:
				out |= y
			case y == signZero:
				out |= x
			case x == y:
				out |= x
			default:
				out |= signAny
			}
		}
	}
	return out
}

func (a signSet) mul(b signSet) signSet {
	if a == 0 || b == 0 {
		return 0
	}
	var out signSet
	for _, x := range []signSet{signNeg, signZero, signPos} {
		for _, y := range []signSet{signNeg, signZero, signPos} {
			if a&x == 0 || b&y == 0 {
				continue
			}
			switch {
			case x == signZero || y == signZero:
				out |= signZero
			case x == y:
				out |= signPos
			default:
				out |= signNeg
			}
		}
	}
	return out
}

// signOfRationalFunc is the sign set of r over every real value of every symbol where r is defined
// (a zero denominator is undefined, not a value, so it is dropped from the denominator's set).
func (fb *FieldBuilder) signOfRationalFunc(r *RationalFunc) signSet {
	if r == nil || r.Num == nil {
		return 0
	}
	num := fb.signOfPoly(r.Num)
	if r.Den == nil {
		return num
	}
	den := fb.signOfPoly(r.Den) &^ signZero
	return num.mul(den)
}

func (fb *FieldBuilder) signOfPoly(p *PolyMV) signSet {
	if p == nil {
		return 0
	}
	if p.Var == "" {
		if p.Const == nil {
			return signZero
		}
		switch p.Const.Sign() {
		case 1:
			return signPos
		case -1:
			return signNeg
		}
		return signZero
	}
	v := fb.signOfGeneratorVar(p.Var)
	var out signSet
	first := true
	for t := p.Head; t != nil; t = t.Next {
		term := fb.signOfPoly(t.Coeff).mul(signOfPower(v, t.Exp))
		if first {
			out, first = term, false
		} else {
			out = out.add(term)
		}
	}
	if first {
		return signZero
	}
	return out
}

// signOfPower is the sign set of v^k for k >= 0 given v's: an even power of a real is non-negative.
func signOfPower(v signSet, k int) signSet {
	switch {
	case k == 0:
		return signPos
	case v == 0:
		return 0
	case v == signPos:
		return signPos
	case k%2 == 0:
		return signZero | signPos
	}
	return v
}

// signOfGeneratorVar is the sign set of the polynomial variable v: positive for t = exp(u) with u
// provably real, for pi and e, and for a principal power of a positive base; any real for the base
// variable and for free symbols and parameters (variables are real); 0 (possibly not real) for the
// imaginary unit and for every other generator.
func (fb *FieldBuilder) signOfGeneratorVar(v string) signSet {
	if form, ok := fb.radicalForms[v]; ok {
		if fb.signOfRationalFunc(form.base) == signPos {
			return signPos
		}
		return 0
	}
	if info, ok := fb.VarToExpr[v]; ok {
		switch info.FuncName {
		case "exp":
			arg, errs := parser.Parse(info.ArgStr)
			if len(errs) == 0 && arg != nil && fb.isProvablyRealExprAST(arg) {
				return signPos
			}
		case "const":
			if info.ArgStr == "pi" || info.ArgStr == "e" {
				return signPos
			}
		}
		return 0
	}
	if fb.Field != nil {
		if fb.Field.GetAlgebraicConstant(v) != nil {
			return 0
		}
		for _, ext := range fb.Field.Extensions {
			if ext != nil && ext.Var == v {
				return 0
			}
		}
	}
	return signAny
}

// isProvablyRealExprAST is isGuaranteedRealExprAST without the real-domain convention that the
// argument of a logarithm already in the tower is positive: exp(x*log(x)) = x^x is not positive
// for x < 0, where log(x) = log|x| + i*pi, so sqrt(x^(2x)) is not exp(x*log(x)) there.
func (fb *FieldBuilder) isProvablyRealExprAST(expr ast.Expr) bool {
	return realValuedWith(expr, fb.isProvablyPositiveRealExprAST)
}

// provableSign returns +1 when r > 0 and -1 when r < 0 for every real value of every symbol where r
// is defined, and 0 when neither is proved.
func (fb *FieldBuilder) provableSign(r *RationalFunc) int {
	switch fb.signOfRationalFunc(r) {
	case signPos:
		return 1
	case signNeg:
		return -1
	}
	return 0
}

// principalPerfectRoot returns the principal n-th root of s^n for a root s found in the field. For
// real s that is |s| under an even root and s under an odd root of a non-negative s; the principal
// n-th root of a negative real (n odd) is not real, so no field element equals it.
func (fb *FieldBuilder) principalPerfectRoot(s *RationalFunc, n int) (*RationalFunc, error) {
	set := fb.signOfRationalFunc(s)
	switch {
	case set != 0 && set&signNeg == 0: // s >= 0
		return s, nil
	case set != 0 && set&signPos == 0 && n%2 == 0: // s <= 0, |s| = -s
		return s.Neg(), nil
	case set != 0 && set&signPos == 0:
		return nil, branchUnsafeRadicalError("the principal %d-th root of the negative real %s^%d is not real", n, s.String(), n)
	}
	return nil, branchUnsafeRadicalError("the principal %d-th root of %s^%d is |%s| or %s depending on a sign that is not decided", n, s.String(), n, s.String(), s.String())
}

// perfectNthRoot is tryPerfectNthRootInField for the request base^(p/q), whose radicand is
// radicand = base^p. Outside branch-safe mode it is that function with the sign of a number corrected
// (principalSignOfNumber). In branch-safe mode a
// root found in the field is returned only as the principal value:
//   - p == 1: the principal q-th root of s^q (principalPerfectRoot);
//   - p > 1: (base^p)^(1/q) is base^(p/q) only for a non-negative base, since Log(s^q) = q*Log s fails
//     for a negative real s ((x^3)^(2/3) = |x|^2*exp(2*pi*i/3) for x < 0, not x^2).
func (fb *FieldBuilder) perfectNthRoot(radicand, base *RationalFunc, p, q int, mainVar string) (*RationalFunc, bool, error) {
	root, ok, err := tryPerfectNthRootInField(radicand, q, mainVar)
	if err != nil || !ok {
		return root, ok, err
	}
	if !fb.branchSafeRadicals {
		return fb.principalSignOfNumber(root, base, p, q), true, nil
	}
	if set := fb.signOfRationalFunc(base); p != 1 && (set == 0 || set&signNeg != 0) {
		return nil, false, branchUnsafeRadicalError("(%s)^(%d/%d) equals the root of (%s)^%d only for a non-negative base", base.String(), p, q, base.String(), p)
	}
	principal, err := fb.principalPerfectRoot(root, q)
	if err != nil {
		return nil, false, err
	}
	return principal, true, nil
}

// principalSignOfNumber returns root or -root, whichever is the principal value of base^(p/q), when both are numbers:
// the factorization finds -cos(1) for sqrt(cos(1)^2) (Ferratica-s180n). The two differ by twice their size, so the
// float64 values decide. Anything else is returned as it is.
func (fb *FieldBuilder) principalSignOfNumber(root, base *RationalFunc, p, q int) *RationalFunc {
	if _, isRational := rationalFuncAsRat(root); isRational {
		return root
	}
	value := func(r *RationalFunc) (complex128, bool) {
		e, ok := fb.rationalFuncAST(r)
		if !ok || !isConstantOfNumbers(e) {
			return 0, false
		}
		return constantNumericValue(evaluableConstantForm(e), map[string]complex128{"i": 1i, imaginaryUnitSymbol: 1i})
	}
	r, okR := value(root)
	if !okR {
		return root
	}
	b, okB := value(base)
	if !okB {
		return root
	}
	if want := cmplx.Pow(b, complex(float64(p)/float64(q), 0)); cmplx.Abs(r+want) <= 1e-6*cmplx.Abs(want) {
		return root.Neg()
	}
	return root
}

// quadraticRelationIsExact reports whether sqrt(r) = the combination of the existing square roots
// that tryExpressSqrtViaExistingQuadraticRadicals found, on every principal branch. kind is the
// relation r = 1/ri ("reciprocal"), ri/rj ("quotient") or ri*rj ("product").
//
// A product r = ri*rj is exact when sqrt(ri*rj) = sqrt(ri)*sqrt(rj), i.e. K(ln ri + ln rj) = 0
// (mergeOfSquareRootsIsExact). A quotient r = ri/rj asks for sqrt(ri) = sqrt(r)*sqrt(rj) with
// ri = r*rj: the same merge, of r and rj. A reciprocal needs ri to be positive: for ri < 0 the two
// sides differ by the sign of Im (Aslaksen test 3, p.32).
func (fb *FieldBuilder) quadraticRelationIsExact(kind string, r, ri, rj *RationalFunc) bool {
	switch kind {
	case "reciprocal":
		return fb.provableSign(ri) > 0
	case "quotient":
		return fb.mergeOfSquareRootsIsExact(r, rj)
	case "product":
		return fb.mergeOfSquareRootsIsExact(ri, rj)
	}
	return false
}

// mergeOfSquareRootsIsExact reports whether sqrt(a)*sqrt(b) = sqrt(a*b) for every real value of the
// symbols: one factor is positive (arg(c*z) = arg z; Corless-Jeffrey Thm 5, pp.30-31), or
// sqrtMergeIsBranchSafe decides it for the two radicands.
func (fb *FieldBuilder) mergeOfSquareRootsIsExact(a, b *RationalFunc) bool {
	if fb.provableSign(a) > 0 || fb.provableSign(b) > 0 {
		return true
	}
	astA, okA := fb.rationalFuncAST(a)
	astB, okB := fb.rationalFuncAST(b)
	return okA && okB && sqrtMergeIsBranchSafe(astA, astB, fb.baseVar)
}

// rationalFuncAST parses r as printed with the tower's generators substituted by their display.
func (fb *FieldBuilder) rationalFuncAST(r *RationalFunc) (ast.Expr, bool) {
	if r == nil {
		return nil, false
	}
	parsed, errs := parser.Parse(fb.FormatWithSubstitution(r.String()))
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}

// existingRadicalRoot looks for base^(p/q) among the radicals already in the tower, for the request
// whose radicand is basePow = base^p. Outside branch-safe mode it is tryExpressRootViaExistingSimpleRadical,
// then, for a base that involves an algebraic generator, reuseNestedRadicalOfSameBase.
// In branch-safe mode it reuses a generator only when the request and the generator are principal
// powers of the SAME base (reuseRadicalOfSameBase), or when base and every radical's base are
// provably positive, where each root is the unique positive real one and the radicand relations
// the algebraic search uses are exact. Any other relation that the algebraic search would have
// used is refused.
func (fb *FieldBuilder) existingRadicalRoot(base, basePow *RationalFunc, p, q int) (*RationalFunc, bool, error) {
	if !fb.branchSafeRadicals {
		if res, ok := fb.tryExpressRootViaExistingSimpleRadical(basePow, q); ok {
			return res, true, nil
		}
		// A nested base: the search above stops at a radicand that involves an algebraic generator,
		// which left a^(1/3) and a^(2/3) as two dependent generators (builder_nested_radical_power.go).
		res, ok := fb.reuseNestedRadicalOfSameBase(base, p, q)
		return res, ok, nil
	}
	if res, ok := fb.reuseRadicalOfSameBase(base, p, q); ok {
		return res, true, nil
	}
	res, ok := fb.tryExpressRootViaExistingSimpleRadical(basePow, q)
	if !ok {
		return nil, false, nil
	}
	if fb.provableSign(base) > 0 && fb.everyRadicalBaseIsPositive() {
		return res, true, nil
	}
	return nil, false, branchUnsafeRadicalError("(%s)^(%d/%d) would be expressed through an existing radical of a related radicand, which holds only up to a root of unity", base.String(), p, q)
}

func (fb *FieldBuilder) everyRadicalBaseIsPositive() bool {
	for _, form := range fb.radicalForms {
		if fb.provableSign(form.base) <= 0 {
			return false
		}
	}
	return true
}

// reuseRadicalOfSameBase expresses base^(p/q) as z^k * base^h for an existing generator z =
// base^(num/den) of the same base: p/q = k*num/den + h with integers k >= 1 and h. All three are
// principal powers of base, so exp(a Log base) exp(b Log base) = exp((a+b) Log base) makes it exact.
func (fb *FieldBuilder) reuseRadicalOfSameBase(base *RationalFunc, p, q int) (*RationalFunc, bool) {
	if fb.Field == nil || base == nil || q <= 0 || len(fb.radicalForms) == 0 {
		return nil, false
	}
	const maxPowerSearch = 4096
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		form, ok := fb.radicalForms[ext.Var]
		if !ok || form.den <= 0 || !sameRationalFuncForRootReuse(base, form.base, fb.Field) {
			continue
		}
		// p/q - k*num/den = (p*den - k*num*q)/(q*den) must be an integer.
		modulus := q * form.den
		for k := 1; k <= modulus && k <= maxPowerSearch; k++ {
			numer := p*form.den - k*form.num*q
			if numer%modulus != 0 {
				continue
			}
			z := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
			zk, err := rationalFuncPowInt(z, k)
			if err != nil || zk == nil {
				return nil, false
			}
			bh, err := rationalFuncPowInt(base, numer/modulus)
			if err != nil || bh == nil {
				return nil, false
			}
			return zk.Mul(bh).Simplify(), true
		}
	}
	return nil, false
}

// checkDependentRadicalSubstitution validates the substitution item -> max^power that
// simplifyDependentRadicals makes for two radicals with equal radicands: it is exact when both are
// principal powers of the same base with item's exponent power times max's, or when both bases are
// provably positive.
func (fb *FieldBuilder) checkDependentRadicalSubstitution(item, max simpleRadical, power int) error {
	fi, okI := fb.radicalForms[item.varName]
	fm, okM := fb.radicalForms[max.varName]
	if okI && okM {
		if fb.provableSign(fi.base) > 0 && fb.provableSign(fm.base) > 0 {
			return nil
		}
		if sameRationalFuncForRootReuse(fi.base, fm.base, fb.Field) && fi.num*fm.den == power*fm.num*fi.den {
			return nil
		}
	}
	return branchUnsafeRadicalError("the radicals %s and %s share the radicand %s but are not powers of one principal radical",
		item.varName, max.varName, item.radicand.String())
}
