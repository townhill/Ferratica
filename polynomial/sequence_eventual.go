package polynomial

// Eventual constancy and eventual equality of a sequence (Ferratica-gfzjs).
//
// "a_n is eventually constant" means a_n = c for ALL n >= N. eventually_constant and the discrete
// metric ask for it. The answer has three values, and "could not decide" is never "false"
// (CLAUDE.md Conventions: declining is not a proof). The old code answered false for every
// formula that still contained n after normalization, which was wrong for sin(n)^2 + cos(n)^2,
// n/n, abs(n)/n, sign(1/n), sin(pi*n) and floor(1/n), all constant from some index on.
//
// Decision (decideEventual):
//
//  1. SIGNS. abs and sign of an argument that is positive (or negative) by construction are
//     resolved first (n > 0 is the sequence variable). abs(n)/n becomes n/n.
//
//  2. CONSTANT. A formula without n is constant, and its value is the formula AS WRITTEN: the
//     normalizer merges radicals regardless of branch (sqrt(-2)*sqrt(-3) -> sqrt(6)), so its output
//     is never the value that is compared with a target. A formula that only cancels to a constant
//     (n/n, sin(n)^2 + cos(n)^2, and sin(pi*n) = 0 by the integer identities of
//     sequenceIntegerRewrite) is accepted when it is BRANCH-SAFE by construction
//     (constantBranchSafe: every radical and logarithm has a base positive for all large n, so the
//     simplification is an exact identity) and the simplified value agrees with the formula at
//     several large integers on the principal branches.
//
//  3. NOT CONSTANT (sequenceCertifiedNonconstant). A parameter-free rational function of n that is
//     not constant takes each value finitely often. Otherwise a formula in the exp-log class
//     (below) that takes two different values is not constant. An eventually constant sequence has
//     eventually constant subsequences a(2m) and a(2m+1), so a subsequence certified by the same
//     two tests refutes it ((-1)^n/n). Otherwise the limit engine may show that the sequence has
//     no limit or diverges, which no eventually constant sequence does (sequenceLimitEngineAdmits
//     keeps the engine away from the nonsmooth functions it does not terminate on).
//
//  4. TARGET. A sequence a_n converges to T in the discrete metric exactly when a_n = T for all
//     large n. That is refuted by (3), by a single value a(x0) different from T (below), or by a
//     certified limit different from T. It is proved only by (2).
//
// EXP-LOG CLASS. Let a(x) be built from rational numbers, pi and x by + - *, division by an
// expression whose sign is known, integer powers, exp, and log, sqrt, cbrt, rational powers and
// real powers u^v of expressions that are POSITIVE FOR ALL x > X0 (constantSignEnv: positive by
// construction, or a rational function of x with a leading-coefficient sign beyond its Cauchy
// root bound). Such an a is a logarithmico-exponential function (a root of a positive u is
// exp(log(u)/k)), and
//
//	(Hardy) a is ultimately of constant sign: either a(x) = 0 for all large x, or a(x) != 0 for all
//	large x. [G. H. Hardy, Orders of Infinity, Cambridge Tract 12 (1910), and Properties of
//	logarithmico-exponential functions, Proc. London Math. Soc. (2) 10 (1912): every such function
//	is ultimately continuous, of constant sign and monotonic. In the language of Hardy fields
//	(M. Rosenlicht, Hardy fields, J. Math. Anal. Appl. 93 (1983)): a nonzero germ has an
//	ultimately nonzero inverse in the field, hence is ultimately nonzero with constant sign.
//	NOT IN THE REPO, and the original papers were not opened: the dichotomy for Hardy fields was
//	read in secondary web sources on 2026-10-08 (Wikipedia, "Hardy field"; lecture notes
//	https://www.mat.univie.ac.at/~maschenbrenner/pdf/hf-survey.pdf, search result only). The
//	attribution of the exp-log class to Hardy is likewise from those sources. Treat the citation
//	as unverified against the primary text.]
//
// If a(n) = c for all large integers n then a(x) - c has infinitely many zeros going to infinity,
// so by Hardy's dichotomy a(x) = c for all large real x. The sign conditions make a real analytic
// on all of (X0, infinity) (no pole, no branch point), a connected interval, so by the identity
// theorem a(x) = c on (X0, infinity). Therefore:
//
//   - a(x0) != a(x1) at two points beyond X0 proves a is not eventually constant;
//   - a(x0) != T at one point beyond X0 proves a is not eventually equal to T.
//
// Both inequalities are proved by disjoint interval enclosures (constant_enclosure.go). The same
// holds for F(a) with F injective (atan, tanh, sinh, exp, log, sqrt, cbrt, u -> u^q, an affine map
// or a division by a nonzero constant, and sin, tan or cos where the argument tends to a limit
// inside the interval of injectivity), since F(a(n)) = F(a(n+1)) forces a(n) = a(n+1):
// sequencePeelInjective strips those layers and the exp-log argument is applied to the core.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

type triState int

const (
	triUnknown triState = iota
	triYes
	triNo
)

// eventualOutcome is the result of decideEventual.
type eventualOutcome struct {
	// constant: the sequence is constant from some index on.
	constant triState
	// value is the constant (as written, or simplified with a branch-safety proof) when
	// constant == triYes.
	value  ast.Expr
	reason string
	// equals: the sequence equals the target from some index on (meaningful with a target).
	equals    triState
	equalsWhy string
}

// sequenceLimitEngineFunctions are the functions the limit engine handles by series and
// L'Hopital's rule. Its differentiation cascade does not terminate on the nonsmooth functions
// (limit(abs(x), x, 5) never returns), so a formula with any other function is not sent to it
// from the eventual-constancy decision (CLAUDE.md section 7: a documented hang guard, not a
// verdict; the answer for such a formula is "undecided" unless an exact argument above applies).
var sequenceLimitEngineFunctions = map[string]bool{
	"sqrt": true, "cbrt": true, "exp": true, "log": true, "ln": true,
	"sin": true, "cos": true, "tan": true, "cot": true, "sec": true, "csc": true,
	"atan": true, "arctan": true, "asin": true, "arcsin": true, "acos": true, "arccos": true,
	"sinh": true, "cosh": true, "tanh": true, "asinh": true, "acosh": true, "atanh": true,
}

func sequenceLimitEngineAdmits(expr ast.Expr) bool {
	switch n := expr.(type) {
	case *ast.UnaryExpr:
		return n != nil && sequenceLimitEngineAdmits(n.Expr)
	case *ast.BinaryExpr:
		return n != nil && sequenceLimitEngineAdmits(n.Left) && sequenceLimitEngineAdmits(n.Right)
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || !sequenceLimitEngineFunctions[strings.ToLower(n.Callee.Name)] {
			return false
		}
		for _, arg := range n.Args {
			if !sequenceLimitEngineAdmits(arg) {
				return false
			}
		}
	}
	return true
}

// sequenceResolveSigns replaces abs(g), sign(g) and sgn(g) by their value when g is positive or
// negative by construction, or is a rational function of v with a known sign beyond its Cauchy
// root bound (constantSignEnv with the sequence variable positive). The replacement is an identity
// for all large v, which is all a question about the tail of a sequence needs.
func sequenceResolveSigns(expr ast.Expr, v string) ast.Expr {
	env := &constantSignEnv{positive: map[string]bool{v: true}, eventualVar: v}
	var walk func(e ast.Expr) ast.Expr
	walk = func(e ast.Expr) ast.Expr {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			if n == nil {
				return e
			}
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.BinaryExpr:
			if n == nil {
				return e
			}
			return &ast.BinaryExpr{Op: n.Op, Left: walk(n.Left), Right: walk(n.Right)}
		case *ast.CallExpr:
			if n == nil || n.Callee == nil {
				return e
			}
			args := make([]ast.Expr, len(n.Args))
			for i, arg := range n.Args {
				args[i] = walk(arg)
			}
			if len(args) == 1 {
				name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
				isAbs, isSign := name == "abs", name == "sign" || name == "sgn"
				if isAbs || isSign {
					switch s := env.sign(args[0]); {
					case s > 0 && isAbs:
						return args[0]
					case s < 0 && isAbs:
						if neg, ok := args[0].(*ast.UnaryExpr); ok && neg != nil && neg.Op == ast.UnaryMinus {
							return neg.Expr
						}
						return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: args[0]}
					case s != 0 && isSign:
						return ast.NewNumberLiteral(big.NewRat(int64(s), 1))
					}
				}
			}
			return ast.NewCall(n.Callee.Name, args...)
		}
		return e
	}
	return walk(expr)
}

// ---------------------------------------------------------------------------
// Rational functions of the sequence variable: the sign beyond a root bound
// ---------------------------------------------------------------------------

// seqPoly holds the coefficients of a polynomial, index i for v^i, without trailing zeros.
type seqPoly []*big.Rat

// sequenceMaxPolyDegree bounds the polynomials the sign analysis builds.
const sequenceMaxPolyDegree = 48

func (p seqPoly) trim() seqPoly {
	for len(p) > 0 && p[len(p)-1].Sign() == 0 {
		p = p[:len(p)-1]
	}
	return p
}

func seqPolyAdd(a, b seqPoly, sub bool) seqPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(seqPoly, n)
	for i := range out {
		out[i] = new(big.Rat)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			if sub {
				out[i].Sub(out[i], b[i])
			} else {
				out[i].Add(out[i], b[i])
			}
		}
	}
	return out.trim()
}

func seqPolyMul(a, b seqPoly) (seqPoly, bool) {
	if len(a) == 0 || len(b) == 0 {
		return nil, true
	}
	if len(a)+len(b)-2 > sequenceMaxPolyDegree {
		return nil, false
	}
	out := make(seqPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j].Add(out[i+j], new(big.Rat).Mul(x, y))
		}
	}
	return out.trim(), true
}

// seqRatFunc is the unreduced quotient num/den of two polynomials in the sequence variable.
type seqRatFunc struct{ num, den seqPoly }

// seqASTRationalFunction reads expr as a quotient of polynomials in v with rational coefficients, or
// reports ok = false (another symbol, a function, a non-integer power, a division by 0).
func seqASTRationalFunction(expr ast.Expr, v string) (seqRatFunc, bool) {
	one := seqPoly{big.NewRat(1, 1)}
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return seqRatFunc{}, false
		}
		return seqRatFunc{seqPoly{new(big.Rat).Set(n.Value)}.trim(), one}, true
	case *ast.Symbol:
		if n != nil && n.Name == v {
			return seqRatFunc{seqPoly{new(big.Rat), big.NewRat(1, 1)}, one}, true
		}
	case *ast.UnaryExpr:
		if n == nil {
			break
		}
		f, ok := seqASTRationalFunction(n.Expr, v)
		if !ok {
			break
		}
		switch n.Op {
		case ast.UnaryPlus:
			return f, true
		case ast.UnaryMinus:
			return seqRatFunc{seqPolyAdd(nil, f.num, true), f.den}, true
		}
	case *ast.BinaryExpr:
		if n == nil {
			break
		}
		if n.Op == ast.BinaryPow {
			return seqASTRationalPower(n, v)
		}
		a, okA := seqASTRationalFunction(n.Left, v)
		b, okB := seqASTRationalFunction(n.Right, v)
		if !okA || !okB {
			break
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			x, ok1 := seqPolyMul(a.num, b.den)
			y, ok2 := seqPolyMul(b.num, a.den)
			d, ok3 := seqPolyMul(a.den, b.den)
			if !ok1 || !ok2 || !ok3 {
				return seqRatFunc{}, false
			}
			return seqRatFunc{seqPolyAdd(x, y, n.Op == ast.BinarySub), d}, true
		case ast.BinaryMul:
			x, ok1 := seqPolyMul(a.num, b.num)
			d, ok2 := seqPolyMul(a.den, b.den)
			if !ok1 || !ok2 {
				return seqRatFunc{}, false
			}
			return seqRatFunc{x, d}, true
		case ast.BinaryDiv:
			if len(b.num) == 0 {
				return seqRatFunc{}, false
			}
			x, ok1 := seqPolyMul(a.num, b.den)
			d, ok2 := seqPolyMul(a.den, b.num)
			if !ok1 || !ok2 {
				return seqRatFunc{}, false
			}
			return seqRatFunc{x, d}, true
		}
	}
	return seqRatFunc{}, false
}

func seqASTRationalPower(n *ast.BinaryExpr, v string) (seqRatFunc, bool) {
	if !constantExactCostIsModest(n.Right) {
		return seqRatFunc{}, false
	}
	k, ok := evalNumericRationalConstant(n.Right)
	if !ok || !k.IsInt() || !k.Num().IsInt64() {
		return seqRatFunc{}, false
	}
	exp := k.Num().Int64()
	if exp > 16 || exp < -16 {
		return seqRatFunc{}, false
	}
	base, ok := seqASTRationalFunction(n.Left, v)
	if !ok {
		return seqRatFunc{}, false
	}
	if exp < 0 {
		if len(base.num) == 0 {
			return seqRatFunc{}, false
		}
		base = seqRatFunc{base.den, base.num}
		exp = -exp
	}
	result := seqRatFunc{seqPoly{big.NewRat(1, 1)}, seqPoly{big.NewRat(1, 1)}}
	for i := int64(0); i < exp; i++ {
		num, ok1 := seqPolyMul(result.num, base.num)
		den, ok2 := seqPolyMul(result.den, base.den)
		if !ok1 || !ok2 {
			return seqRatFunc{}, false
		}
		result = seqRatFunc{num, den}
	}
	return result, true
}

// seqCauchyRootBound is B = 1 + max |a_i / a_d| for a polynomial of degree d >= 1 (Cauchy): every
// real root x satisfies |x| < B. A constant has no roots: bound 0.
func seqCauchyRootBound(p seqPoly) *big.Rat {
	d := len(p) - 1
	bound := new(big.Rat)
	if d < 1 {
		return bound
	}
	for i := 0; i < d; i++ {
		ratio := new(big.Rat).Quo(p[i], p[d])
		ratio.Abs(ratio)
		if ratio.Cmp(bound) > 0 {
			bound.Set(ratio)
		}
	}
	return bound.Add(bound, big.NewRat(1, 1))
}

// seqRatFuncSignBeyond returns the sign (+1 or -1) that num/den has for every x beyond the returned
// threshold, where neither polynomial vanishes (ok = false for a zero numerator or denominator).
func seqRatFuncSignBeyond(f seqRatFunc) (sign int, threshold *big.Rat, ok bool) {
	if len(f.num) == 0 || len(f.den) == 0 {
		return 0, nil, false
	}
	sign = f.num[len(f.num)-1].Sign() * f.den[len(f.den)-1].Sign()
	threshold = seqCauchyRootBound(f.num)
	if other := seqCauchyRootBound(f.den); other.Cmp(threshold) > 0 {
		threshold = other
	}
	return sign, threshold, true
}

// ---------------------------------------------------------------------------
// The exp-log class and its certificates
// ---------------------------------------------------------------------------

// sequenceInExpLogClass reports whether expr lies in the exp-log class of the file comment, with
// the sequence variable v ranging over the reals beyond the returned threshold (0 when every sign
// is positive by construction).
func sequenceInExpLogClass(expr ast.Expr, v string) (bool, *big.Rat) {
	env := &constantSignEnv{positive: map[string]bool{v: true}, eventualVar: v}
	var ok func(e ast.Expr) bool
	ok = func(e ast.Expr) bool {
		switch n := e.(type) {
		case *ast.NumberLiteral:
			return n != nil && n.Value != nil
		case *ast.Symbol:
			return n != nil && (n.Name == v || strings.EqualFold(n.Name, "pi"))
		case *ast.UnaryExpr:
			return n != nil && (n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus) && ok(n.Expr)
		case *ast.BinaryExpr:
			if n == nil {
				return false
			}
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
				return ok(n.Left) && ok(n.Right)
			case ast.BinaryDiv:
				return ok(n.Left) && ok(n.Right) && env.sign(n.Right) != 0
			case ast.BinaryPow:
				if !constantExactCostIsModest(n.Right) {
					return false
				}
				if k, isConst := evalNumericRationalConstant(n.Right); isConst {
					if !ok(n.Left) {
						return false
					}
					if k.IsInt() && k.Sign() >= 0 {
						return true
					}
					// A negative integer power needs a nonzero base, a fractional power a positive one.
					if k.IsInt() {
						return env.sign(n.Left) != 0
					}
					return env.sign(n.Left) > 0
				}
				return env.sign(n.Left) > 0 && ok(n.Left) && ok(n.Right)
			}
		case *ast.CallExpr:
			if n == nil || n.Callee == nil || len(n.Args) != 1 {
				return false
			}
			switch strings.ToLower(n.Callee.Name) {
			case "exp":
				return ok(n.Args[0])
			case "log", "ln", "sqrt", "cbrt":
				return env.sign(n.Args[0]) > 0 && ok(n.Args[0])
			}
		}
		return false
	}
	if !ok(expr) {
		return false, nil
	}
	if env.threshold == nil {
		return true, new(big.Rat)
	}
	return true, env.threshold
}

// sequencePeelInjective strips, from the top of expr, layers F with F(g(n)) = F(g(n+1)) implying
// g(n) = g(n+1): the sign, an additive or nonzero constant multiplicative or divisive term, and the
// injective functions of the file comment. peeled reports whether anything was removed.
func sequencePeelInjective(expr ast.Expr, v string) (core ast.Expr, peeled bool) {
	positive := map[string]bool{v: true}
	free := func(e ast.Expr) bool { return !containsVariable(e, v) }
	// A constant factor is nonzero when it is a nonzero rational or its sign is known (pi, sqrt(2)).
	nonzeroConstant := func(e ast.Expr) bool {
		if !free(e) || !constantExactCostIsModest(e) {
			return false
		}
		if q, ok := evalNumericRationalConstant(e); ok {
			return q.Sign() != 0
		}
		return constantSignOf(e, positive) != 0
	}
	core = expr
	for {
		next := (ast.Expr)(nil)
		switch n := core.(type) {
		case *ast.UnaryExpr:
			if n != nil && (n.Op == ast.UnaryPlus || n.Op == ast.UnaryMinus) {
				next = n.Expr
			}
		case *ast.BinaryExpr:
			if n == nil {
				break
			}
			switch n.Op {
			case ast.BinaryAdd, ast.BinarySub:
				switch {
				case free(n.Right):
					next = n.Left
				case free(n.Left):
					next = n.Right
				}
			case ast.BinaryMul:
				switch {
				case nonzeroConstant(n.Left):
					next = n.Right
				case nonzeroConstant(n.Right):
					next = n.Left
				}
			case ast.BinaryDiv:
				switch {
				case nonzeroConstant(n.Right):
					next = n.Left
				case nonzeroConstant(n.Left):
					next = n.Right
				}
			case ast.BinaryPow:
				if nonzeroConstant(n.Right) && constantSignOf(n.Left, positive) > 0 {
					next = n.Left
				} else if constantExactCostIsModest(n.Left) {
					// q^g = exp(g log q) with q > 0, q != 1, is injective in g.
					if q, ok := evalNumericRationalConstant(n.Left); ok && q.Sign() > 0 && q.Cmp(big.NewRat(1, 1)) != 0 {
						next = n.Right
					}
				}
			}
		case *ast.CallExpr:
			if n == nil || n.Callee == nil || len(n.Args) != 1 {
				break
			}
			switch strings.ToLower(n.Callee.Name) {
			case "atan", "arctan", "tanh", "sinh", "asinh", "exp", "cbrt", "log", "ln", "sqrt":
				next = n.Args[0]
			}
		}
		if next == nil || free(next) {
			return core, peeled
		}
		core, peeled = next, true
	}
}

// sequencePeelBoundedTrig peels sin(g), tan(g) or cos(g) when g is in the exp-log class and
// converges to a limit L strictly inside an interval on which the function is injective:
// (-3/2, 3/2) for sin and tan (inside (-pi/2, pi/2)), (1/10, 3) for cos (inside (0, pi)). Then
// g(n) lies in that interval for all large n, where F is injective. The limit is the limit
// engine's, which the class keeps away from the functions it does not terminate on; the bound on L
// is certified by an enclosure.
func sequencePeelBoundedTrig(core ast.Expr, v string) (ast.Expr, bool) {
	call, ok := core.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "sin" && name != "tan" && name != "cos" {
		return nil, false
	}
	arg := call.Args[0]
	if inClass, _ := sequenceInExpLogClass(arg, v); !inClass || !containsVariable(arg, v) {
		return nil, false
	}
	verdict, err := sequenceLimitVerdict(ast.Format(arg), v)
	if err != nil || verdict.kind != sequenceConverges {
		return nil, false
	}
	limit, err := parseStandaloneExpr(verdict.limit)
	if err != nil {
		return nil, false
	}
	enc, ok := constantEnclosure(limit, nil, 96)
	if !ok {
		return nil, false
	}
	lo, hi := big.NewFloat(-1.5), big.NewFloat(1.5)
	if name == "cos" {
		lo, hi = big.NewFloat(0.1), big.NewFloat(3)
	}
	if enc.lo.Cmp(lo) <= 0 || enc.hi.Cmp(hi) >= 0 {
		return nil, false
	}
	return arg, true
}

// sequenceTestOffsets are the offsets, beyond the class threshold, at which an exp-log formula is
// evaluated. With a zero threshold the points are 1/2 and the offsets themselves.
var sequenceTestOffsets = []*big.Rat{
	big.NewRat(1, 1), big.NewRat(2, 1), big.NewRat(3, 1), big.NewRat(5, 1), big.NewRat(8, 1), big.NewRat(13, 1),
}

func sequenceTestPoints(threshold *big.Rat) []*big.Rat {
	var points []*big.Rat
	if threshold == nil || threshold.Sign() == 0 {
		points = append(points, big.NewRat(1, 2))
		threshold = new(big.Rat)
	}
	for _, off := range sequenceTestOffsets {
		points = append(points, new(big.Rat).Add(threshold, off))
	}
	return points
}

// sequenceTakesTwoValues reports whether the exp-log expression takes certified different values
// at two points beyond the threshold (so it is not constant there, hence not eventually constant).
func sequenceTakesTwoValues(expr ast.Expr, v string, threshold *big.Rat) bool {
	for _, prec := range constantEnclosurePrecisions {
		var enclosures []fiv
		for _, x := range sequenceTestPoints(threshold) {
			enc, ok := constantEnclosure(expr, map[string]*big.Rat{v: x}, prec)
			if !ok {
				continue
			}
			for _, prev := range enclosures {
				if prev.disjointFrom(enc) {
					return true
				}
			}
			enclosures = append(enclosures, enc)
		}
	}
	return false
}

// sequenceValueAvoidsTarget reports whether the exp-log expression is certified different from the
// target at some point beyond the threshold.
func sequenceValueAvoidsTarget(expr, target ast.Expr, v string, threshold *big.Rat) bool {
	for _, prec := range constantEnclosurePrecisions {
		te, ok := constantEnclosure(target, nil, prec)
		if !ok {
			return false
		}
		for _, x := range sequenceTestPoints(threshold) {
			enc, ok := constantEnclosure(expr, map[string]*big.Rat{v: x}, prec)
			if ok && enc.disjointFrom(te) {
				return true
			}
		}
	}
	return false
}

// sequenceCertifiedNonconstant returns a reason when the sequence expr (in v) is certified not
// constant from any index on by the rational or exp-log test, and "" otherwise.
func sequenceCertifiedNonconstant(expr ast.Expr, v string) string {
	normalized := normalizeStandaloneExpr(cloneExprAST(expr), v)
	if sequenceIsNonconstantRational(normalized, v) {
		return "a nonconstant rational function of " + v + " takes each value at most finitely often"
	}
	core := expr
	for i := 0; i < 8; i++ {
		core, _ = sequencePeelInjective(core, v)
		next, ok := sequencePeelBoundedTrig(core, v)
		if !ok {
			break
		}
		core = next
	}
	if inClass, threshold := sequenceInExpLogClass(core, v); inClass && sequenceTakesTwoValues(core, v, threshold) {
		return "the formula is a logarithmico-exponential function that takes two different values beyond " + threshold.RatString() + ", so by Hardy's theorem and analyticity it is not constant on any tail"
	}
	return ""
}

// sequenceParityNonconstant tries the even and odd subsequences n = 2m and n = 2m+1: an eventually
// constant sequence has eventually constant subsequences, so a subsequence certified not
// constant refutes it. The subsequence formula is the normalized, integer-rewritten one, and it
// is compared with the original at integers first (the rewrites are exact identities for integer
// m, but the normalizer is not branch-aware).
func sequenceParityNonconstant(expr ast.Expr, v string) string {
	mVar := chooseFreshAuxVar(expr, "m")
	for r := 0; r < 2; r++ {
		var index ast.Expr = ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), ast.NewVariable(mVar))
		if r == 1 {
			index = ast.NewAdd(index, ast.NewNumberLiteral(big.NewRat(1, 1)))
		}
		sub := substituteSymbolAST(cloneExprAST(expr), v, index)
		simplified := sequenceIntegerRewrite(normalizeStandaloneExpr(cloneExprAST(sub), mVar), mVar)
		if !containsVariable(simplified, mVar) || !sequenceAgreesAtIntegers(sub, simplified, mVar) {
			continue
		}
		if why := sequenceCertifiedNonconstant(simplified, mVar); why != "" {
			parity := "even"
			if r == 1 {
				parity = "odd"
			}
			return "the " + parity + " subsequence is not eventually constant (" + why + ")"
		}
	}
	return ""
}

// sequenceAgreesAtIntegers is true when the two formulas in v have the same principal-branch value
// at several integers, and at least one of the samples could be evaluated.
func sequenceAgreesAtIntegers(a, b ast.Expr, v string) bool {
	evaluated := false
	for _, n := range []float64{3, 7, 20, 101} {
		bindings := map[string]complex128{v: complex(n, 0)}
		va, okA := constantNumericValue(a, bindings)
		vb, okB := constantNumericValue(b, bindings)
		sa, okSA := constantErrorScale(a, bindings)
		sb, okSB := constantErrorScale(b, bindings)
		if !okA || !okB || !okSA || !okSB {
			continue
		}
		evaluated = true
		if diff := va - vb; real(diff)*real(diff)+imag(diff)*imag(diff) > constantNumericRelTol*constantNumericRelTol*(sa+sb)*(sa+sb) {
			return false
		}
	}
	return evaluated
}

// sequenceCancellationAgrees checks the formula against the simplified constant at several large
// integers beyond the threshold on the principal branches; a sample that cannot be evaluated is
// skipped (the formula is branch-safe by construction).
func sequenceCancellationAgrees(formula, value ast.Expr, v string, threshold *big.Rat) bool {
	base := 0.0
	if threshold != nil {
		base, _ = threshold.Float64()
	}
	for _, n := range []float64{3, 7, 20, 101, 1009} {
		bindings := map[string]complex128{v: complex(base+n, 0)}
		vf, okF := constantNumericValue(formula, bindings)
		vv, okV := constantNumericValue(value, bindings)
		sf, okSF := constantErrorScale(formula, bindings)
		sv, okSV := constantErrorScale(value, bindings)
		if !okF || !okV || !okSF || !okSV {
			continue
		}
		if diff := vf - vv; real(diff)*real(diff)+imag(diff)*imag(diff) > constantNumericRelTol*constantNumericRelTol*(sf+sv)*(sf+sv) {
			return false
		}
	}
	return true
}

// decideEventual decides whether the sequence seqExpr (in the variable nVar) is constant from some
// index on and, when target is non-nil, whether it equals the target from some index on. The only
// error is a parse error.
func decideEventual(seqExpr, nVar string, target ast.Expr) (eventualOutcome, error) {
	parsed, err := parseStandaloneExpr(seqExpr)
	if err != nil {
		return eventualOutcome{}, err
	}
	// The symbol e is Euler's number (as in the field builder) unless it is the sequence variable.
	if nVar != "e" {
		parsed = substituteSymbolAST(cloneExprAST(parsed), "e", ast.NewCall("exp", ast.NewNumberLiteral(big.NewRat(1, 1))))
	}
	orig := sequenceResolveSigns(parsed, nVar)

	out := eventualOutcome{}
	fixTarget := func() {
		if target == nil || out.constant != triYes {
			return
		}
		cmp := compareConstantExprs(out.value, target)
		switch cmp.relation {
		case constantsEqual:
			out.equals, out.equalsWhy = triYes, cmp.reason
		case constantsDiffer:
			out.equals, out.equalsWhy = triNo, cmp.reason
		default:
			out.equals, out.equalsWhy = triUnknown, cmp.reason
		}
	}

	if !containsVariable(orig, nVar) {
		out.constant, out.value = triYes, orig
		out.reason = "the sequence formula is independent of " + nVar
		fixTarget()
		return out, nil
	}

	normalized := normalizeStandaloneExpr(cloneExprAST(orig), nVar)
	var cancelled ast.Expr
	switch {
	case !containsVariable(normalized, nVar):
		cancelled = normalized
	default:
		if again, perr := parseStandaloneExpr(simplifyStandaloneFormattedExpr(normalized, nVar)); perr == nil && !containsVariable(normalizeStandaloneExpr(again, nVar), nVar) {
			cancelled = again
		} else if rewritten := sequenceIntegerRewrite(normalized, nVar); !containsVariable(rewritten, nVar) {
			// sin(pi*n) = 0 and (-1)^(2n) = 1 for an integer n.
			cancelled = rewritten
		}
	}
	if cancelled != nil {
		// The simplifier's output is the value only when the cancellation is an exact identity: no
		// radical or logarithm whose base could be negative for large n.
		env := &constantSignEnv{positive: map[string]bool{nVar: true}, eventualVar: nVar}
		if !env.branchSafe(orig) {
			out.reason = "the formula simplifies to an expression independent of " + nVar + ", but it has a radical or logarithm whose base is not known to be positive, so the simplification is not an identity on the principal branches"
			return out, nil
		}
		if !sequenceCancellationAgrees(orig, cancelled, nVar, env.threshold) {
			out.reason = "the formula simplifies to an expression independent of " + nVar + ", but its principal-branch values at large integers do not agree with it"
			return out, nil
		}
		out.constant, out.value = triYes, cancelled
		out.reason = "the sequence formula simplifies to an expression independent of " + nVar
		fixTarget()
		return out, nil
	}

	notConstant := func(why string) {
		out.constant, out.reason = triNo, why
		if target != nil {
			out.equals, out.equalsWhy = triNo, "a sequence that is not eventually constant is not eventually equal to a constant"
		}
	}
	if why := sequenceCertifiedNonconstant(orig, nVar); why != "" {
		notConstant(why)
		return out, nil
	}
	if why := sequenceParityNonconstant(orig, nVar); why != "" {
		notConstant(why)
		return out, nil
	}
	if inClass, threshold := sequenceInExpLogClass(orig, nVar); target != nil && inClass && sequenceValueAvoidsTarget(orig, target, nVar, threshold) {
		out.equals = triNo
		out.equalsWhy = "the formula is a logarithmico-exponential function that is not the target at some point beyond " + threshold.RatString() + ", so by Hardy's theorem and analyticity it differs from the target on every tail"
	}

	// The limit engine: a sequence without a limit, or that diverges, is not eventually constant;
	// a limit different from the target refutes eventual equality.
	if !sequenceLimitEngineAdmits(orig) {
		if out.reason == "" {
			out.reason = "the formula depends on " + nVar + " and uses a function the limit engine does not handle (abs, sign, floor, ...); no exact argument decides whether it is constant from some index on"
		}
		return out, nil
	}
	verdict, verr := sequenceLimitVerdict(ast.Format(orig), nVar)
	if verr == nil {
		switch verdict.kind {
		case sequenceDivergesToInfinity, sequenceNoLimit:
			notConstant("the sequence does not converge (" + verdict.reason + "), so it is not eventually constant")
			return out, nil
		case sequenceConverges:
			env := &constantSignEnv{positive: map[string]bool{nVar: true}, eventualVar: nVar}
			if target != nil && out.equals == triUnknown && env.branchSafe(orig) {
				if limitExpr, perr := parseStandaloneExpr(verdict.limit); perr == nil {
					if cmp := compareConstantExprs(limitExpr, target); cmp.relation == constantsDiffer {
						out.equals = triNo
						out.equalsWhy = "the sequence converges to " + verdict.limit + ", which differs from the target, so it is not eventually equal to it"
					}
				}
			}
		}
	}
	if out.reason == "" {
		out.reason = fmt.Sprintf("the formula depends on %s and is neither a nonconstant rational or logarithmico-exponential function of %s nor a sequence shown not to converge; a formula such as floor(1/%s) (0 for %s >= 2) or a*%s/(%s+1) (constant at a = 0) can be constant from some index on, so no exact argument decides it", nVar, nVar, nVar, nVar, nVar, nVar)
	}
	return out, nil
}
