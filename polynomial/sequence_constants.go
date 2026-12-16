package polynomial

// Exact comparison of the constants a sequence command has to match
// (Ferratica-gfzjs).
//
// metric_sequence_converges, is_null_sequence, eventually_constant and the discrete metric decide
// "the limit equals the target" by comparing two constants. They used to compare the PRINTED
// forms: the limit engine prints 1 / sqrt(2), the user writes sqrt(2)/2, and a sequence that
// converges to sqrt(2)/2 was reported as not converging to it. Equal text is a sufficient test
// for equal values and no test at all for different ones; an unequal text proves nothing.
//
// compareConstantExprs answers with three values and never turns "could not decide" into
// "different" (CLAUDE.md Conventions: declining is not a proof):
//
//	constantsEqual     the two values are certified equal;
//	constantsDiffer    the two values are certified different;
//	constantsUndecided neither could be certified, and the reason says why.
//
// EQUAL. Two exact rationals compare exactly. Otherwise a - b is built over a fresh
// FieldBuilder and certified zero by CertifyZeroInField (the zero test of rewrite_exactness.go).
// A field identity is only an identity of the FORMAL expressions, and the builder merges
// radicals without looking at branches: sqrt(-2)*sqrt(-3) - sqrt(6) is zero in the field
// (y^2 = -2, z^2 = -3, w^2 = 6, yz = w), but on the principal branches sqrt(-2)*sqrt(-3) is
// -sqrt(6). Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Theorems 1-5
// (pp.30-31): (z1 z2)^w = z1^w z2^w exp(2 pi i w K(ln z1 + ln z2)), exact only where K vanishes.
// So a zero verdict is accepted only if principal-branch evaluation of the two constants does not
// contradict it (constantsNumericallyAgree); a contradiction is "undecided", never an answer.
//
// The veto is a float64 evaluation, so it has a RESOLUTION: rounding errors are proportional to the
// sum of the magnitudes of all sub-expressions (constantEvaluationProfile), and the two values
// count as the same number when they differ by less than constantVetoRelTol times that sum.
// sqrt(3)*sqrt(3) - 3 evaluates to 4e-16 for the exact value 0, so the test cannot be relative to
// the value itself. The window must stay far below the smallest change a wrong sheet can make: a
// merged radical changes a node by a unit-phase factor and a merged logarithm by 2 pi i, so a
// change is at least a fixed fraction of the smallest nonzero sub-expression (or of 1). When the
// window is wider than that (1e30 + sqrt(-2)*sqrt(-3) rounds to 1e30, which hides the sheet), the
// veto does not RESOLVE the pair and says so: an unresolved pair is not accepted on the float
// evidence, and the same holds for a pair the float evaluator cannot value at all (a pole, a
// function value cancelled to zero and then divided by, an overflow). A complex parameter sample can
// also sit on the wrong sheet of exp/log (log(exp(a)) = a - 2 pi i K), so the samples include
// arguments with |Im| above pi (constantParameterSamples).
//
// An unresolved pair is accepted only when BOTH sides have a rigorous real enclosure
// (constantEnclosure, interval arithmetic with outward rounding). The enclosure exists only for
// values that are real and DEFINED (it rejects a division by an interval containing 0, a radical
// of a negative interval, a logarithm of a non-positive one), so every radical and logarithm in
// such a pair has a nonnegative real base and merging them is an exact identity (Corless-Jeffrey
// 1996, Thms 1-5: K vanishes for positive arguments). exp(1000)*sqrt(2)*sqrt(3) vs exp(1000)*sqrt(6)
// is such a pair. A SHAPE test ("every radical has a positive base by construction") is not enough
// here, because it says nothing about definedness: tan(pi/2) has the shape of a branch-safe
// expression and no value. Otherwise the comparison is undecided.
//
// DIFFER. Two exact rationals that are not equal differ. Otherwise two constants differ when
// outward-rounded interval arithmetic gives DISJOINT enclosures (constantsProvablyDiffer,
// constant_enclosure.go), at up to three working precisions. This is a proof of inequality for
// every expression the enclosure covers: rationals, + - * /, integer and rational powers, roots,
// exp, log, sin, cos, tan, atan, sinh, cosh, tanh, pi and e, with real principal-branch values. It
// replaces an earlier argument from the transcendence of one constant (Hermite-Lindemann), which
// could not separate pi from e, nor a limit from a decimal approximation of it. The builder's own
// "nonzero" verdict is no proof: exp(2) - exp(1)^2, log(2) - log(4)/2, sin(pi) and
// atan(1) - pi/4 are all "nonzero" there although each is 0.
//
// SEQUENCES. The sequence variable never reaches this file: sequence_eventual.go decides which
// sequences are constant, and compares only that constant with the target.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"

	"ferratica/ast"
)

type constantRelation int

const (
	constantsEqual constantRelation = iota
	constantsDiffer
	constantsUndecided
)

// constantComparison is the three-valued outcome of comparing two constants.
type constantComparison struct {
	relation constantRelation
	reason   string
}

// constantNumericRelTol is the tolerance, relative to the error scale of the two evaluations
// (constantErrorScale), below which two principal-branch values count as the same number. A
// float64 evaluation of these closed forms is accurate to about 1e-14 of that scale, and a wrong
// branch changes a value by a unit factor, so the veto has a wide margin on both sides.
const constantNumericRelTol = 1e-9

// compareConstantTexts compares two constants given as text. The text is parsed and nothing else:
// the normalizer merges radicals regardless of branch (sqrt(-2)*sqrt(-3) becomes sqrt(6)), so it
// is only applied inside compareConstantExprs, where the principal-branch values of the ORIGINAL
// expressions stay the arbiter.
func compareConstantTexts(aText, bText string) (constantComparison, error) {
	a, err := parseStandaloneExpr(strings.TrimSpace(aText))
	if err != nil {
		return constantComparison{}, err
	}
	b, err := parseStandaloneExpr(strings.TrimSpace(bText))
	if err != nil {
		return constantComparison{}, err
	}
	return compareConstantExprs(a, b), nil
}

// constantMaxExactBits bounds the size of an exact rational the comparison will evaluate. The
// repeated-multiplication power in evalNumericRationalConstant would otherwise spend minutes on a
// target such as 2^10000000. It is a resource guard, never a verdict: such a comparison is
// undecided.
const constantMaxExactBits = 1 << 16

// constantExactCostIsModest reports whether every exact rational power inside expr is small.
func constantExactCostIsModest(expr ast.Expr) bool {
	_, ok := constantBitBound(expr)
	return ok
}

// constantBitBound returns an upper bound on the bit length of the numerator and denominator of
// the rational values formed inside expr, and ok = false when a power would exceed
// constantMaxExactBits.
func constantBitBound(expr ast.Expr) (int, bool) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 1, true
		}
		bits := n.Value.Num().BitLen()
		if d := n.Value.Denom().BitLen(); d > bits {
			bits = d
		}
		return bits + 1, bits <= constantMaxExactBits
	case *ast.UnaryExpr:
		if n == nil {
			return 1, true
		}
		return constantBitBound(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return 1, true
		}
		l, okL := constantBitBound(n.Left)
		r, okR := constantBitBound(n.Right)
		if !okL || !okR {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return l + r + 1, l+r+1 <= constantMaxExactBits
		case ast.BinaryPow:
			// The exponent's own value is cheap to compute: its powers were just bounded.
			k, ok := evalNumericRationalConstant(n.Right)
			if !ok || !k.IsInt() {
				return l, true
			}
			if !k.Num().IsInt64() || k.Num().CmpAbs(big.NewInt(constantMaxExactBits)) > 0 {
				return 0, false
			}
			size := int(k.Num().Int64())
			if size < 0 {
				size = -size
			}
			bits := l * size
			return bits + 1, bits <= constantMaxExactBits
		}
		return l + r, true
	case *ast.CallExpr:
		if n == nil {
			return 1, true
		}
		for _, arg := range n.Args {
			if _, ok := constantBitBound(arg); !ok {
				return 0, false
			}
		}
		return 1, true
	}
	return 1, true
}

// compareConstantExprs compares two constants as described in the file comment.
//
// The difference is certified in the field generated by the two constants in up to three spellings
// of the pair, because the builder does not identify every spelling of one radical (it has no
// relation between sqrt(12) and 2*sqrt(3), nor a denesting of sqrt(3 + 2*sqrt(2))): the pair as
// written, the pair after normalizeStandaloneExpr, and the pair after the printing simplifier. Each
// spelling starts from the pair AS GIVEN, so an identity the simplifier knows on the original text
// (log(exp(2)) = 2) is not lost to the preparation step. A rewrite may change the value on a
// non-principal branch, so every zero verdict is judged against the principal-branch values of the
// pair as written.
func compareConstantExprs(a, b ast.Expr) (cmp constantComparison) {
	defer func() {
		if r := recover(); r != nil {
			cmp = constantComparison{constantsUndecided, fmt.Sprintf("the exact comparison failed internally (%v)", r)}
		}
	}()
	if !constantExactCostIsModest(a) || !constantExactCostIsModest(b) {
		return constantComparison{constantsUndecided, "an exact power in the comparison is too large to evaluate"}
	}
	pa, pb := prepareComparedConstant(a), prepareComparedConstant(b)

	if ra, ok := evalNumericRationalConstant(pa); ok {
		if rb, ok := evalNumericRationalConstant(pb); ok {
			if ra.Cmp(rb) == 0 {
				return constantComparison{constantsEqual, "both are the rational " + ra.RatString()}
			}
			return constantComparison{constantsDiffer, "the rationals " + ra.RatString() + " and " + rb.RatString() + " differ"}
		}
	}

	// Two real constants whose rigorous enclosures are disjoint differ, whatever the field says.
	if constantsProvablyDiffer(pa, pb, nil) {
		return constantComparison{constantsDiffer, "interval arithmetic encloses the two values in disjoint intervals"}
	}
	veto := constantNumericVeto(pa, pb)
	// A zero verdict needs either a resolved float agreement on the principal branches, or (when
	// the float evaluation cannot resolve the pair) rigorous real enclosures of both sides.
	accepted := veto == constantVetoAgrees ||
		(veto == constantVetoUnresolved && constantHasEnclosure(pa) && constantHasEnclosure(pb))
	zero := false
	firstReason := ""
	for _, form := range constantComparisonForms(a, b, pa, pb) {
		fa, fb, ok := form()
		if !ok {
			continue
		}
		status, why := certifyConstantDifference(fa, fb)
		if status == ZeroInFieldZero {
			zero = true
			if accepted {
				return constantComparison{constantsEqual, "the difference is zero in the field generated by the two constants"}
			}
			break
		}
		if status != ZeroInFieldNonZero && firstReason == "" {
			firstReason = why
		}
	}
	switch {
	case zero && veto == constantVetoSeparated:
		return constantComparison{constantsUndecided, "the field reduction merges radicals without regard to branches and reports a zero difference, but the principal-branch values of the two constants differ"}
	case zero:
		return constantComparison{constantsUndecided, "the field reports a zero difference by merging radicals or logarithms, but the principal-branch values of the two constants could not be compared reliably (a pole, a cancelled value, or a value too large or too small for the float evaluation) and they do not both have a rigorous real enclosure"}
	}
	if params := constantParameterNames(pa, pb); len(params) > 0 {
		return constantComparison{constantsUndecided, "the comparison involves the parameter " + strings.Join(params, ", ") + ", which may take a value that makes the two sides equal, and the two sides are not identical in it"}
	}
	if firstReason == "" {
		firstReason = "the two constants are not provably equal in the exact field, and their interval enclosures overlap or are outside the supported functions"
	}
	return constantComparison{constantsUndecided, firstReason}
}

// constantParameterNames are the free symbols of the pair other than pi.
func constantParameterNames(a, b ast.Expr) []string {
	names := make(map[string]bool)
	collectSymbolNames(a, names)
	collectSymbolNames(b, names)
	var params []string
	for name := range names {
		if !strings.EqualFold(name, "pi") {
			params = append(params, name)
		}
	}
	sort.Strings(params)
	return params
}

// constantComparisonForms yields the spellings of the pair to certify, cheapest first. pa and pb
// are the prepared pair as given. Each form is a thunk so that a later spelling is built only when
// the earlier ones did not settle the pair; a spelling equal to the first is skipped.
func constantComparisonForms(a, b, pa, pb ast.Expr) []func() (ast.Expr, ast.Expr, bool) {
	v := chooseFreshAuxVar(ast.NewSub(a, b), "n")
	changed := func(fa, fb ast.Expr) bool {
		return formatExpr(fa) != formatExpr(pa) || formatExpr(fb) != formatExpr(pb)
	}
	return []func() (ast.Expr, ast.Expr, bool){
		func() (ast.Expr, ast.Expr, bool) { return pa, pb, true },
		func() (ast.Expr, ast.Expr, bool) {
			fa := prepareComparedConstant(normalizeStandaloneExpr(cloneExprAST(a), v))
			fb := prepareComparedConstant(normalizeStandaloneExpr(cloneExprAST(b), v))
			return fa, fb, changed(fa, fb)
		},
		func() (ast.Expr, ast.Expr, bool) {
			sa, errA := parseStandaloneExpr(simplifyStandaloneFormattedExpr(a, v))
			sb, errB := parseStandaloneExpr(simplifyStandaloneFormattedExpr(b, v))
			if errA != nil || errB != nil {
				return nil, nil, false
			}
			fa, fb := prepareComparedConstant(sa), prepareComparedConstant(sb)
			return fa, fb, changed(fa, fb)
		},
	}
}

// certifyConstantDifference builds fa - fb over a fresh FieldBuilder and returns the zero test of
// the difference. A failure to build, or a panic inside the builder, is "unknown".
func certifyConstantDifference(fa, fb ast.Expr) (status ZeroInFieldStatus, why string) {
	defer func() {
		if r := recover(); r != nil {
			status, why = ZeroInFieldUnknown, fmt.Sprintf("the field builder failed on the difference (%v)", r)
		}
	}()
	diff := ast.NewSub(cloneExprAST(fa), cloneExprAST(fb))
	builder := NewFieldBuilder(chooseFreshAuxVar(diff, "x"))
	rf, err := builder.BuildNormalized(diff)
	if err != nil || rf == nil || builder.Field == nil {
		return ZeroInFieldUnknown, "the difference of the two constants is outside the exact field builder"
	}
	cert := CertifyZeroInField(rf, builder.Field)
	return cert.Status, "the zero test of the difference is not certified: " + cert.Reason
}

// prepareComparedConstant puts a constant in the form the exact comparison reads. Every step is an
// exact identity on the principal branches:
//   - the symbol e is Euler's number, written exp(1) as the limit engine prints it;
//   - exp(k) for an integer k is exp(1)^k, so that exp(2) and e^2 are one atom;
//   - sqrt(q) for a positive rational q is s*sqrt(m)/d with m squarefree (the field builder has no
//     relation between sqrt(12) and 2*sqrt(3), nor between sqrt(18) and 3*sqrt(2));
//   - log(q) for a positive rational q is k*log(t) with t > 1 not a perfect power, so that log(8)
//     is 3*log(2) and log(1/2) is -log(2) (log(a^k) = k log(a) for a > 0), the form in which the
//     builder identifies them;
//   - the values the field builder keeps as opaque atoms are folded (sin(pi) = 0, ...).
func prepareComparedConstant(expr ast.Expr) ast.Expr {
	expr = substituteSymbolAST(cloneExprAST(expr), "e", ast.NewCall("exp", ast.NewNumberLiteral(big.NewRat(1, 1))))
	return foldConstantAtoms(foldKnownZeroValues(expr))
}

// squareRootTrialBound bounds the trial division that extracts square factors from a radicand. A
// larger square factor is left in place: the rewrite stays exact, it just does less.
const squareRootTrialBound = 5000

// constantSquareRootParts writes sqrt(q) = coeff*sqrt(m) for a positive rational q, with m a squarefree
// (up to the trial bound) integer, and ok = false when q is not a positive rational of moderate size.
func constantSquareRootParts(q *big.Rat) (coeff *big.Rat, m *big.Int, ok bool) {
	if q == nil || q.Sign() <= 0 {
		return nil, nil, false
	}
	// sqrt(n/d) = sqrt(n*d)/d.
	rem := new(big.Int).Mul(q.Num(), q.Denom())
	if rem.BitLen() > 256 {
		return nil, nil, false
	}
	root := big.NewInt(1)
	for p := int64(2); p <= squareRootTrialBound; p++ {
		bp := big.NewInt(p)
		pp := new(big.Int).Mul(bp, bp)
		if pp.Cmp(rem) > 0 {
			break
		}
		for {
			quo, r := new(big.Int).QuoRem(rem, pp, new(big.Int))
			if r.Sign() != 0 {
				break
			}
			rem = quo
			root.Mul(root, bp)
		}
	}
	if r := new(big.Int).Sqrt(rem); new(big.Int).Mul(r, r).Cmp(rem) == 0 {
		root.Mul(root, r)
		rem = big.NewInt(1)
	}
	return new(big.Rat).SetFrac(root, q.Denom()), rem, true
}

// constantIntegerRoot returns r with r^k = n for a positive integer n and k >= 1, if there is one.
func constantIntegerRoot(n *big.Int, k int) (*big.Int, bool) {
	if k == 1 || n.Cmp(big.NewInt(1)) == 0 {
		return new(big.Int).Set(n), true
	}
	lo, hi := big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(n.BitLen()/k+1))
	for lo.Cmp(hi) <= 0 {
		mid := new(big.Int).Rsh(new(big.Int).Add(lo, hi), 1)
		switch p := new(big.Int).Exp(mid, big.NewInt(int64(k)), nil); p.Cmp(n) {
		case 0:
			return mid, true
		case -1:
			lo = new(big.Int).Add(mid, big.NewInt(1))
		default:
			hi = new(big.Int).Sub(mid, big.NewInt(1))
		}
	}
	return nil, false
}

// constantRationalLog writes log(q) for a positive rational q as k*log(t), t > 1 rational and not
// a perfect power (or 0 when q = 1): q = (a/b)^k, and log(q) = k*log(a/b) with the sign of log q.
func constantRationalLog(q *big.Rat) (ast.Expr, bool) {
	if q == nil || q.Sign() <= 0 {
		return nil, false
	}
	if q.Cmp(big.NewRat(1, 1)) == 0 {
		return ast.NewNumberLiteral(big.NewRat(0, 1)), true
	}
	sign := int64(1)
	if q.Cmp(big.NewRat(1, 1)) < 0 {
		q, sign = new(big.Rat).Inv(q), -1
	}
	n, d := q.Num(), q.Denom()
	if n.BitLen() > 256 || d.BitLen() > 256 {
		return nil, false
	}
	for k := n.BitLen(); k >= 1; k-- {
		a, okA := constantIntegerRoot(n, k)
		if !okA {
			continue
		}
		b, okB := constantIntegerRoot(d, k)
		if !okB {
			continue
		}
		atom := ast.NewCall("log", ast.NewNumberLiteral(new(big.Rat).SetFrac(a, b)))
		if coeff := sign * int64(k); coeff != 1 {
			return ast.NewMul(ast.NewNumberLiteral(big.NewRat(coeff, 1)), atom), true
		}
		return atom, true
	}
	return nil, false
}

// constantLogOfExpPower recognizes exp(1) and exp(1)^k (k rational) and returns the exponent: the
// principal log of the positive real e^k is k.
func constantLogOfExpPower(expr ast.Expr) (*big.Rat, bool) {
	isExpOne := func(e ast.Expr) bool {
		call, ok := e.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "exp") {
			return false
		}
		q, ok := evalNumericRationalConstant(call.Args[0])
		return ok && q.Cmp(big.NewRat(1, 1)) == 0
	}
	if isExpOne(expr) {
		return big.NewRat(1, 1), true
	}
	if pow, ok := expr.(*ast.BinaryExpr); ok && pow != nil && pow.Op == ast.BinaryPow && isExpOne(pow.Left) && constantExactCostIsModest(pow.Right) {
		return evalNumericRationalConstant(pow.Right)
	}
	return nil, false
}

// constantExpOfRationalLog recognizes log(t) and k*log(t) (t a rational above 1, k an integer) and
// returns t^k: exp(k log t) = t^k for a positive real t.
func constantExpOfRationalLog(expr ast.Expr) (*big.Rat, bool) {
	logArg := func(e ast.Expr) (*big.Rat, bool) {
		call, ok := e.(*ast.CallExpr)
		if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
			return nil, false
		}
		if name := strings.ToLower(call.Callee.Name); name != "log" && name != "ln" {
			return nil, false
		}
		q, ok := evalNumericRationalConstant(call.Args[0])
		return q, ok && q.Sign() > 0
	}
	if t, ok := logArg(expr); ok {
		return t, true
	}
	if mul, ok := expr.(*ast.BinaryExpr); ok && mul != nil && mul.Op == ast.BinaryMul {
		k, okK := evalNumericRationalConstant(mul.Left)
		t, okT := logArg(mul.Right)
		if okK && okT && k.IsInt() && k.Num().IsInt64() {
			n := k.Num().Int64()
			if n < -256 || n > 256 || t.Num().BitLen() > 64 || t.Denom().BitLen() > 64 {
				return nil, false
			}
			out := big.NewRat(1, 1)
			base := new(big.Rat).Set(t)
			if n < 0 {
				base.Inv(base)
				n = -n
			}
			for i := int64(0); i < n; i++ {
				out.Mul(out, base)
			}
			return out, true
		}
	}
	return nil, false
}

func foldConstantAtoms(expr ast.Expr) ast.Expr {
	one := func() *ast.NumberLiteral { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	// squareRootOf rewrites sqrt(arg) when arg is a positive rational.
	squareRootOf := func(arg ast.Expr) (ast.Expr, bool) {
		q, ok := evalNumericRationalConstant(arg)
		if !ok {
			return nil, false
		}
		coeff, m, ok := constantSquareRootParts(q)
		if !ok {
			return nil, false
		}
		if m.Cmp(big.NewInt(1)) == 0 {
			return ast.NewNumberLiteral(coeff), true
		}
		root := ast.NewCall("sqrt", ast.NewNumberLiteral(new(big.Rat).SetInt(m)))
		if coeff.Cmp(big.NewRat(1, 1)) == 0 {
			return root, true
		}
		return ast.NewMul(ast.NewNumberLiteral(coeff), root), true
	}
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		if n == nil {
			return expr
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: foldConstantAtoms(n.Expr)}
	case *ast.BinaryExpr:
		if n == nil {
			return expr
		}
		left, right := foldConstantAtoms(n.Left), foldConstantAtoms(n.Right)
		if n.Op == ast.BinaryPow {
			if e, ok := evalNumericRationalConstant(right); ok && e.Cmp(big.NewRat(1, 2)) == 0 {
				if folded, ok := squareRootOf(left); ok {
					return folded
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			args[i] = foldConstantAtoms(arg)
		}
		if len(args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "exp":
				// exp(log(t)) = t and exp(k*log(t)) = t^k for a positive rational t and an integer k.
				if q, ok := constantExpOfRationalLog(args[0]); ok {
					return ast.NewNumberLiteral(q)
				}
				if k, ok := evalNumericRationalConstant(args[0]); ok && k.IsInt() && k.Num().IsInt64() {
					switch k.Num().Int64() {
					case 0:
						return one()
					case 1:
						return ast.NewCall("exp", one())
					}
					return ast.NewPower(ast.NewCall("exp", one()), ast.NewNumberLiteral(new(big.Rat).Set(k)))
				}
			case "sqrt":
				if folded, ok := squareRootOf(args[0]); ok {
					return folded
				}
			case "log", "ln":
				// log(exp(1)^k) = k for a real k: exp(1)^k is a positive real.
				if k, ok := constantLogOfExpPower(args[0]); ok {
					return ast.NewNumberLiteral(k)
				}
				if q, ok := evalNumericRationalConstant(args[0]); ok {
					if folded, ok := constantRationalLog(q); ok {
						return folded
					}
				}
			}
		}
		return ast.NewCall(n.Callee.Name, args...)
	default:
		return expr
	}
}

// ---------------------------------------------------------------------------
// Signs, realness and branch safety by construction
// ---------------------------------------------------------------------------

// constantSignEnv computes signs and realness by construction. positive names the symbols known to
// be positive reals (the sequence variable, which ranges over the positive integers). When
// eventualVar is set, a sub-expression that is a RATIONAL FUNCTION of that variable with rational
// coefficients also takes the sign it has for every x beyond a Cauchy bound (sequence_eventual.go);
// the largest bound used is recorded in threshold, and every claim holds for all x > threshold.
type constantSignEnv struct {
	positive    map[string]bool
	eventualVar string
	threshold   *big.Rat
}

func (e *constantSignEnv) noteThreshold(t *big.Rat) {
	if t == nil {
		return
	}
	if e.threshold == nil || e.threshold.Cmp(t) < 0 {
		e.threshold = new(big.Rat).Set(t)
	}
}

// constantSignOf returns +1 when expr is a real number that is positive by construction, -1 when
// it is negative by construction, and 0 when the sign is not known (including exactly 0). The rules
// are the closure of the positive reals under + * / and powers with a positive base, the real
// roots and exp of a real number, and cosh.
func constantSignOf(expr ast.Expr, positive map[string]bool) int {
	return (&constantSignEnv{positive: positive}).sign(expr)
}

func (e *constantSignEnv) sign(expr ast.Expr) int {
	if s := e.structuralSign(expr); s != 0 || e.eventualVar == "" {
		return s
	}
	if f, ok := seqASTRationalFunction(expr, e.eventualVar); ok {
		if sg, threshold, ok := seqRatFuncSignBeyond(f); ok && sg != 0 {
			e.noteThreshold(threshold)
			return sg
		}
	}
	return 0
}

func (e *constantSignEnv) structuralSign(expr ast.Expr) int {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 0
		}
		return n.Value.Sign()
	case *ast.Symbol:
		if n != nil && (e.positive[n.Name] || strings.EqualFold(n.Name, "pi")) {
			return 1
		}
	case *ast.UnaryExpr:
		if n == nil {
			return 0
		}
		switch n.Op {
		case ast.UnaryPlus:
			return e.sign(n.Expr)
		case ast.UnaryMinus:
			return -e.sign(n.Expr)
		}
	case *ast.BinaryExpr:
		if n == nil {
			return 0
		}
		l, r := e.sign(n.Left), e.sign(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			if l != 0 && l == r {
				return l
			}
		case ast.BinarySub:
			if l != 0 && l == -r {
				return l
			}
		case ast.BinaryMul, ast.BinaryDiv:
			return l * r
		case ast.BinaryPow:
			if !constantExactCostIsModest(n.Right) {
				return 0
			}
			if k, ok := evalNumericRationalConstant(n.Right); ok {
				switch {
				case l > 0:
					return 1
				case l < 0 && k.IsInt() && k.Num().IsInt64():
					if k.Num().Int64()%2 == 0 {
						return 1
					}
					return -1
				}
				return 0
			}
			if l > 0 && e.real(n.Right) {
				return 1
			}
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return 0
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt", "cbrt":
			if e.sign(n.Args[0]) > 0 {
				return 1
			}
		case "exp", "cosh":
			if e.real(n.Args[0]) {
				return 1
			}
		case "log", "ln":
			if q, ok := evalNumericRationalConstant(n.Args[0]); ok && q.Cmp(big.NewRat(1, 1)) > 0 {
				return 1
			}
		case "abs":
			// |x| > 0 for an x known to be nonzero.
			if e.sign(n.Args[0]) != 0 {
				return 1
			}
		}
	}
	return 0
}

// constantIsRealValued reports whether expr is a real number by construction: built from real
// numbers, pi and the positive symbols by the field operations, integer powers, powers with a
// positive base, roots and logarithms of positive numbers, and the real functions exp, sin, cos,
// tan, sinh, cosh, tanh, atan and abs.
func constantIsRealValued(expr ast.Expr, positive map[string]bool) bool {
	return (&constantSignEnv{positive: positive}).real(expr)
}

func (e *constantSignEnv) real(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil
	case *ast.Symbol:
		return n != nil && (e.positive[n.Name] || strings.EqualFold(n.Name, "pi"))
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus) && e.real(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return e.real(n.Left) && e.real(n.Right)
		case ast.BinaryPow:
			if !constantExactCostIsModest(n.Right) {
				return false
			}
			if k, ok := evalNumericRationalConstant(n.Right); ok && k.IsInt() {
				return e.real(n.Left)
			}
			return e.sign(n.Left) > 0 && e.real(n.Right)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt", "cbrt", "log", "ln":
			return e.sign(n.Args[0]) > 0
		case "exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "atan", "arctan", "abs":
			return e.real(n.Args[0])
		}
	}
	return false
}

// constantBranchSafe reports whether every merge the exact field makes in expr is an identity on
// the principal branches: the expression is built from the field operations, integer powers,
// single-valued functions (exp, sin, cos, tan, sinh, cosh, tanh, abs) and radicals, powers and
// logarithms whose base is positive BY CONSTRUCTION, for which sqrt(a) sqrt(b) = sqrt(ab),
// (a^p)^q = a^(pq) and log(a) + log(b) = log(ab) hold exactly (Corless-Jeffrey 1996, Thms 1-5: the
// unwinding number K vanishes when the arguments are positive reals). A free symbol is allowed as
// an operand, never as the base of a radical or logarithm, which it could make negative.
func constantBranchSafe(expr ast.Expr, positive map[string]bool) bool {
	return (&constantSignEnv{positive: positive}).branchSafe(expr)
}

func (e *constantSignEnv) branchSafe(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		return n != nil && n.Value != nil
	case *ast.Symbol:
		return n != nil
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus) && e.branchSafe(n.Expr)
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			return e.branchSafe(n.Left) && e.branchSafe(n.Right)
		case ast.BinaryPow:
			if !constantExactCostIsModest(n.Right) {
				return false
			}
			if k, ok := evalNumericRationalConstant(n.Right); ok && k.IsInt() {
				return e.branchSafe(n.Left)
			}
			return e.sign(n.Left) > 0 && e.branchSafe(n.Left) && e.branchSafe(n.Right)
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt", "cbrt", "log", "ln":
			return e.sign(n.Args[0]) > 0 && e.branchSafe(n.Args[0])
		case "exp", "sin", "cos", "tan", "sinh", "cosh", "tanh", "abs":
			return e.branchSafe(n.Args[0])
		}
	}
	return false
}

// ---------------------------------------------------------------------------
// Principal-branch evaluation (the veto of a branch-blind zero)
// ---------------------------------------------------------------------------

// constantNumericValue evaluates a constant on the principal branches (complex automatic
// differentiation evaluator, derivative unused). bindings gives the values of free symbols.
func constantNumericValue(expr ast.Expr, bindings map[string]complex128) (v complex128, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			v, ok = 0, false
		}
	}()
	env := make(map[string]complex128, len(bindings))
	for name, value := range bindings {
		env[strings.ToLower(name)] = value
	}
	// The differentiation variable cannot clash with a symbol: it contains a NUL.
	d, err := cdEval(expr, "\x00sequence-constant", env)
	if err != nil || cmplx.IsNaN(d.v) || cmplx.IsInf(d.v) {
		return 0, false
	}
	return d.v, true
}

// constantErrorScale is the sum of the magnitudes of all sub-expressions of expr: the scale to
// which the rounding errors of the float64 evaluation are proportional. A cancelling expression
// such as sqrt(3)*sqrt(3) - 3 is small against its own terms, and a comparison that is relative to
// its own value would read the 4e-16 of rounding as a disagreement with the exact 0. ok is false
// when the evaluation is not trustworthy: a value overflowed, or a power or function value
// underflowed to (almost) 0 (exp(-1000) is 0 in float64, which would hide a factor on the wrong
// sheet from the comparison).
func constantErrorScale(expr ast.Expr, bindings map[string]complex128) (float64, bool) {
	total := 0.0
	nodes := 0
	const (
		walkOK = iota
		walkTooLarge
		walkUnreliable
	)
	var walk func(e ast.Expr) int
	walk = func(e ast.Expr) int {
		nodes++
		if nodes > 400 {
			return walkTooLarge
		}
		v, ok := constantNumericValue(e, bindings)
		if !ok {
			return walkUnreliable
		}
		magnitude := cmplx.Abs(v)
		total += magnitude
		children := []ast.Expr(nil)
		switch n := e.(type) {
		case *ast.UnaryExpr:
			children = []ast.Expr{n.Expr}
		case *ast.BinaryExpr:
			children = []ast.Expr{n.Left, n.Right}
			if n.Op == ast.BinaryPow && magnitude < 1e-290 {
				return walkUnreliable
			}
		case *ast.CallExpr:
			children = n.Args
			if magnitude < 1e-290 {
				return walkUnreliable
			}
		}
		for _, child := range children {
			if state := walk(child); state != walkOK {
				return state
			}
		}
		return walkOK
	}
	switch walk(expr) {
	case walkOK:
		return total, true
	case walkTooLarge:
		// Too large to walk: the value itself is the only scale left.
		v, ok := constantNumericValue(expr, bindings)
		return cmplx.Abs(v), ok
	}
	return 0, false
}

// constantParameterSamples are complex values at which a parameter is tried when two constants
// with free symbols are compared numerically. They are off the real axis, so that no principal
// square root or logarithm sits on its branch cut, and their arguments are spread over the circle
// so that a merged product of radicals lands on the other sheet for some pair. Three of them have
// |Im| > pi, where log(exp(a)) = a - 2 pi i K(a) leaves the principal strip.
var constantParameterSamples = []complex128{
	complex(1.37, 0.52), complex(-0.83, 1.21), complex(2.19, -0.64), complex(-1.55, -0.97),
	complex(-2.4, 0.35), complex(0.45, -1.8), complex(-0.6, -0.4),
	complex(0.7, 4.1), complex(-1.1, -4.9), complex(0.3, 7.7),
}

// constantVeto is the outcome of the principal-branch float check of a pair.
type constantVeto int

const (
	// constantVetoAgrees: at every evaluated sample the two values are within the window, and the
	// window is far below the smallest change a wrong sheet could make.
	constantVetoAgrees constantVeto = iota
	// constantVetoSeparated: some resolved sample separates the two values.
	constantVetoSeparated
	// constantVetoUnresolved: no sample could be evaluated reliably and resolved, so the float
	// check says nothing either way.
	constantVetoUnresolved
)

// constantVetoRelTol is the half-width of the veto window relative to the sum of the magnitudes of
// all sub-expressions: float64 rounding in these closed forms is about 1e-15 of that sum, and the
// factor 1e3 covers the depth of the expression tree.
const constantVetoRelTol = 1e-12

// constantVetoResolution is the largest fraction of the least sub-expression magnitude (or of 1)
// the veto window may take. A wrong sheet changes a radical node u to eta*u with eta a nonidentity
// root of unity (at least 2 sin(pi/q) away from 1, a fixed fraction of u for the exponents that
// occur) and a logarithm by 2 pi i, and the change reaches the root of the expression undiminished
// in size relative to every ancestor node: through a sum or difference absolutely, and through a
// product, quotient or power as a constant RELATIVE change of that ancestor. So if every ancestor
// has magnitude at least m, the root changes by at least about m times that fraction.
const constantVetoResolution = 1e-3

// constantZeroRelTol decides that a sub-expression is "numerically zero": its value is at most this
// fraction of the sum of the magnitudes of its own sub-expressions (sqrt(3)*sqrt(3) - 3, sin(pi)).
// Such a node is zero or an exact cancellation; it is excluded from the least magnitude, and it is
// never divided by, raised to a non-positive or fractional power, or taken a root or logarithm of
// (the float result there is rounding noise amplified, not a value).
const constantZeroRelTol = 1e-10

// constantNodeIsZero reports whether a node is numerically zero: zero, or the exact cancellation of
// a rounding-level remainder. Only an operation that can CANCEL is judged by its size against its
// inputs: a sum or difference (sqrt(3)*sqrt(3) - 3), and sin, cos, tan and log, whose zeros sit at
// nonzero arguments (sin(pi), cos(pi/2), log(1)). A product, quotient or power is small because a
// factor is small (1e-20*sqrt(-2) is NOT zero, however small it is against sqrt(-2)): it is zero
// only when a factor is. sum is the sum of the magnitudes of the node's subtree and kids are the
// verdicts on its operands.
func constantNodeIsZero(e ast.Expr, magnitude, sum float64, kids []constantNodeVerdict) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return magnitude == 0
	case *ast.UnaryExpr:
		return len(kids) == 1 && kids[0].zero
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			return magnitude <= constantZeroRelTol*sum
		case ast.BinaryMul:
			return kids[0].zero || kids[1].zero
		case ast.BinaryDiv:
			return kids[0].zero
		case ast.BinaryPow:
			return kids[0].zero
		}
	case *ast.CallExpr:
		if n.Callee == nil || len(kids) != 1 {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sin", "cos", "tan", "log", "ln":
			return magnitude <= constantZeroRelTol*sum
		case "sqrt", "cbrt", "sinh", "tanh", "atan", "arctan", "abs":
			return kids[0].zero
		}
	}
	return false
}

// constantNodeVerdict is what the evaluation walk knows about one sub-expression.
type constantNodeVerdict struct {
	sum  float64 // magnitudes in the subtree, the node included
	zero bool    // the node is numerically zero
}

// constantEvalProfile describes one float evaluation: the sum of the magnitudes of all
// sub-expressions (the scale of the rounding errors) and the least magnitude of a sub-expression
// that is neither a number literal nor numerically zero.
type constantEvalProfile struct {
	scale   float64
	minNode float64
}

// constantEvaluationProfile evaluates every sub-expression of expr and reports the profile. ok is
// false when the evaluation is not trustworthy: a value is undefined or infinite, overflowed,
// underflowed to (almost) 0, or the expression divides by, or takes a root, a logarithm or a
// non-positive or fractional power of, a numerically zero value, or the expression is too large to
// walk.
func constantEvaluationProfile(expr ast.Expr, bindings map[string]complex128) (constantEvalProfile, bool) {
	prof := constantEvalProfile{minNode: math.Inf(1)}
	nodes := 0
	type result = constantNodeVerdict
	var walk func(e ast.Expr) (result, bool)
	walk = func(e ast.Expr) (result, bool) {
		nodes++
		if nodes > 400 {
			return result{}, false
		}
		v, ok := constantNumericValue(e, bindings)
		if !ok {
			return result{}, false
		}
		magnitude := cmplx.Abs(v)
		var children []ast.Expr
		switch n := e.(type) {
		case *ast.UnaryExpr:
			children = []ast.Expr{n.Expr}
		case *ast.BinaryExpr:
			children = []ast.Expr{n.Left, n.Right}
			if n.Op == ast.BinaryPow && magnitude < 1e-290 {
				return result{}, false
			}
		case *ast.CallExpr:
			children = n.Args
			if magnitude < 1e-290 {
				return result{}, false
			}
		}
		sum := magnitude
		kids := make([]result, len(children))
		for i, child := range children {
			r, ok := walk(child)
			if !ok {
				return result{}, false
			}
			kids[i] = r
			sum += r.sum
		}
		prof.scale += magnitude
		zero := constantNodeIsZero(e, magnitude, sum, kids)
		if _, literal := e.(*ast.NumberLiteral); !literal && !zero && magnitude < prof.minNode {
			prof.minNode = magnitude
		}
		switch n := e.(type) {
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				if kids[1].zero {
					return result{}, false
				}
			case ast.BinaryPow:
				if kids[0].zero {
					if k, ok := evalNumericRationalConstant(n.Right); !ok || !k.IsInt() || k.Sign() <= 0 {
						return result{}, false
					}
				}
			}
		case *ast.CallExpr:
			if n.Callee != nil && len(kids) == 1 && kids[0].zero {
				switch strings.ToLower(n.Callee.Name) {
				case "sqrt", "cbrt", "log", "ln":
					return result{}, false
				}
			}
		}
		return result{sum: sum, zero: zero}, true
	}
	if _, ok := walk(expr); !ok {
		return constantEvalProfile{}, false
	}
	return prof, true
}

// constantNumericVeto evaluates both constants on the principal branches (at several parameter
// samples when they have free symbols) and compares them inside the window described at the top of
// this file. A sample that cannot be evaluated, or whose window is too wide to expose a wrong
// sheet, is skipped; with no resolved sample the outcome is constantVetoUnresolved.
func constantNumericVeto(a, b ast.Expr) constantVeto {
	names := make(map[string]bool)
	collectSymbolNames(a, names)
	collectSymbolNames(b, names)
	var params []string
	for name := range names {
		if !strings.EqualFold(name, "pi") {
			params = append(params, name)
		}
	}
	sort.Strings(params)
	trials := 1
	if len(params) > 0 {
		trials = len(constantParameterSamples)
	}
	samples := make([]map[string]complex128, trials)
	for t := range samples {
		samples[t] = make(map[string]complex128, len(params))
		for i, name := range params {
			samples[t][name] = constantParameterSamples[(t+i)%len(constantParameterSamples)]
		}
	}
	return constantNumericVetoAt(a, b, samples)
}

// constantNumericVetoAt is constantNumericVeto at the given bindings of the free symbols.
func constantNumericVetoAt(a, b ast.Expr, samples []map[string]complex128) constantVeto {
	resolved := false
	for _, bindings := range samples {
		va, okA := constantNumericValue(a, bindings)
		vb, okB := constantNumericValue(b, bindings)
		pa, okPA := constantEvaluationProfile(a, bindings)
		pb, okPB := constantEvaluationProfile(b, bindings)
		if !okA || !okB || !okPA || !okPB {
			continue
		}
		window := constantVetoRelTol * (pa.scale + pb.scale)
		floor := math.Min(1, math.Min(pa.minNode, pb.minNode))
		if window > constantVetoResolution*floor {
			continue
		}
		resolved = true
		if cmplx.Abs(va-vb) > window {
			return constantVetoSeparated
		}
	}
	if !resolved {
		return constantVetoUnresolved
	}
	return constantVetoAgrees
}

// constantHasEnclosure reports whether expr has a rigorous real enclosure (constant_enclosure.go):
// it is a real, defined number, every radical and logarithm in it has a nonnegative (positive for
// a logarithm) real base, and nothing in it is a free symbol other than pi or e.
func constantHasEnclosure(expr ast.Expr) bool {
	_, ok := constantEnclosure(expr, nil, constantEnclosurePrecisions[0])
	return ok
}
