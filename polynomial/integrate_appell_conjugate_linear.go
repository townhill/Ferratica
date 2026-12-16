package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// conjugateLinearFactor is one factor (A + B*x)^E of the integrand with a non-integer or symbolic
// exponent E, read over Q(params).
type conjugateLinearFactor struct {
	index  int           // position among the flattened factors
	a, b   *RationalFunc // A and B, free of x, B nonzero
	exp    *big.Rat      // rational exponent, or nil
	expSym ast.Expr      // symbolic exponent, or nil
}

// sameExponent reports that two factors carry the same exponent: equal rationals, or symbolic
// exponents with the same printed form.
func (f *conjugateLinearFactor) sameExponent(g *conjugateLinearFactor) bool {
	if f.exp != nil && g.exp != nil {
		return f.exp.Cmp(g.exp) == 0
	}
	if f.expSym != nil && g.expSym != nil {
		return formatExpr(f.expSym) == formatExpr(g.expSym)
	}
	return false
}

// appellF1ConjugateLinearMergeCandidate handles products that contain two linear factors with the
// same non-integer (or symbolic) exponent whose product has no linear term,
//
//	(A1 + B1*x)^E * (A2 + B2*x)^E,  A1*B2 + A2*B1 = 0,
//
// such as (d-e*x)^m*(d+e*x)^m and (d+e*x)^m*(d*f-e*f*x)^m (RUBI 1.2.1.4 rows 801-803,
// Ferratica-0kki6). With Q = A1*A2 + B1*B2*x^2 = (A1+B1*x)*(A2+B2*x), the ratio
//
//	U = (A1+B1*x)^E * (A2+B2*x)^E / Q^E
//
// of principal powers has zero logarithmic derivative, E*B1/(A1+B1*x) + E*B2/(A2+B2*x) - E*Q'/Q = 0,
// so it is locally constant wherever it is analytic: the unwinding unit exp(2*pi*i*E*K) of
// Corless-Jeffrey, The Unwinding Number, Thm 1 (p.30). The integrand is therefore U times the
// product with the two factors replaced by Q^E, a binomial product in x^2 that
// appellF1BinomialProductCandidate integrates; the answer is U, as written, times that
// antiderivative. The caller certifies the result against the original integrand by complex AD.
// ok=false is "not handled".
func appellF1ConjugateLinearMergeCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	factors := flattenMulFactors(cloneExprAST(expr))
	params := collectFreeParams(expr, variable)
	x := NewRationalFunc(NewPolyVar(variable), polyOne)
	var linear []*conjugateLinearFactor
	for j, f := range factors {
		if !containsVariable(f, variable) {
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok || (expSym == nil && (exp == nil || exp.IsInt())) {
			continue
		}
		a, b, ok := conjugateLinearCoefficients(base, variable, params, x)
		if !ok {
			continue
		}
		linear = append(linear, &conjugateLinearFactor{index: j, a: a, b: b, exp: exp, expSym: expSym})
	}
	for i := 0; i < len(linear); i++ {
		for k := i + 1; k < len(linear); k++ {
			f, g := linear[i], linear[k]
			if !f.sameExponent(g) || !f.a.Mul(g.b).Add(g.a.Mul(f.b)).Simplify().IsZero() {
				continue
			}
			if answer, ok := conjugateLinearMergedAnswer(factors, f, g, variable); ok {
				return answer, true
			}
		}
	}
	return "", false
}

// conjugateLinearCoefficients reads base = A + B*x over Q(params), B nonzero. ok=false for anything
// else (an extension, a pole, a higher degree).
func conjugateLinearCoefficients(base ast.Expr, variable string, params []string, x *RationalFunc) (a, b *RationalFunc, ok bool) {
	builder := NewFieldBuilderWithParams(variable, params)
	rf, err := builder.BuildNormalized(cloneExprAST(base))
	if err != nil || rf == nil || builder.Field == nil || len(builder.Field.Extensions) > 0 ||
		polyHasVariable(rf.Den, variable) {
		return nil, nil, false
	}
	a0 := substituteVarInRationalFunc(rf, variable, rationalZero)
	a1 := substituteVarInRationalFunc(rf, variable, rationalOne)
	if a0 == nil || a1 == nil {
		return nil, nil, false
	}
	bb := a1.Sub(a0).Simplify()
	if bb == nil || bb.IsZero() || !rf.Sub(a0.Add(bb.Mul(x))).Simplify().IsZero() {
		return nil, nil, false
	}
	return a0.Simplify(), bb, true
}

// conjugateLinearMergedAnswer integrates the product with factors f and g replaced by Q^E and
// returns U times that antiderivative (see appellF1ConjugateLinearMergeCandidate).
func conjugateLinearMergedAnswer(factors []ast.Expr, f, g *conjugateLinearFactor, variable string) (string, bool) {
	constExpr, errA := parseStandaloneExpr(f.a.Mul(g.a).Simplify().String())
	quadExpr, errB := parseStandaloneExpr(f.b.Mul(g.b).Simplify().String())
	if errA != nil || errB != nil || constExpr == nil || quadExpr == nil {
		return "", false
	}
	two := ast.NewNumberLiteral(big.NewRat(2, 1))
	q := ast.NewAdd(constExpr, ast.NewMul(quadExpr, ast.NewPower(ast.NewVariable(variable), two)))
	var exponent ast.Expr
	if f.exp != nil {
		exponent = ast.NewNumberLiteral(new(big.Rat).Set(f.exp))
	} else {
		exponent = cloneExprAST(f.expSym)
	}
	merged := ast.NewPower(q, exponent)
	var piece ast.Expr = cloneExprAST(merged)
	for j, other := range factors {
		if j == f.index || j == g.index {
			continue
		}
		piece = ast.NewMul(piece, cloneExprAST(other))
	}
	inner, _, ok := appellF1BinomialProductCandidate(piece, variable)
	if !ok || strings.TrimSpace(inner) == "" {
		return "", false
	}
	innerExpr, err := parseStandaloneExpr(inner)
	if err != nil || innerExpr == nil {
		return "", false
	}
	pair := ast.NewMul(cloneExprAST(factors[f.index]), cloneExprAST(factors[g.index]))
	// The inner answer usually carries Q^E as a factor (its Lemma B prefactor, as written); U*Q^E is
	// the original pair of factors, so replace that factor instead of printing Q^E/Q^E.
	mergedText := formatExpr(merged)
	innerFactors := flattenMulFactors(innerExpr)
	for j, innerFactor := range innerFactors {
		if formatExpr(innerFactor) != mergedText {
			continue
		}
		out := pair
		for i, other := range innerFactors {
			if i != j {
				out = ast.NewMul(out, other)
			}
		}
		return strings.TrimSpace(formatExpr(out)), true
	}
	return strings.TrimSpace(formatExpr(ast.NewMul(ast.NewDiv(pair, merged), innerExpr))), true
}

// maxQuadraticPolePower bounds the pole order k of appellF1QuadraticPoleSplitCandidate. The split is
// exact for every k; the bound only keeps the number of pieces (2k) small.
const maxQuadraticPolePower = 3

// appellF1QuadraticPoleSplitCandidate handles products with one denominator factor (A + C*x^2)^k,
// A and C free of x, 1 <= k <= maxQuadraticPolePower, among factors that are linear in x, such as
// (g*x)^m*(d+e*x)^n/(a+c*x^2)^2 (RUBI 1.2.1.4 row 379, Ferratica-0kki6). With
// w = sqrt(C)/sqrt(-A), w^2 = -C/A exactly (the square of a principal root is its radicand), so
//
//	A + C*x^2 = A*(1 - w*x)*(1 + w*x).
//
// Writing P = 1/(1-w*x) and M = 1/(1+w*x), P*M = (P + M)/2, and repeated use of it expands
//
//	1/(A + C*x^2)^k = A^(-k) * P^k * M^k = A^(-k) * sum_i (c_i*P^i + c_i*M^i),  c_i rational
//
// (k = 2: (P^2 + M^2 + P + M)/4). Each piece is a binomial product with n = 1 that
// appellF1BinomialProductCandidate must recognize; the caller certifies the summed answer against the
// original integrand by complex AD. It generalizes appellF1QuadraticSplitCandidate, whose factor is
// k*(1+x^2) with the roots +-i. ok=false is "not handled".
func appellF1QuadraticPoleSplitCandidate(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}
	factors := flattenMulFactors(cloneExprAST(expr))
	idx, power := -1, int64(0)
	var aExpr, cExpr ast.Expr
	for j, f := range factors {
		if !containsVariable(f, variable) {
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok || expSym != nil || exp == nil || !exp.IsInt() || exp.Sign() >= 0 {
			continue
		}
		a, c, _, _, n, ok := parseBinomialBase(base, variable)
		if !ok || n != 2 {
			continue
		}
		if idx >= 0 {
			return "", false // two quadratic poles: not this shape
		}
		k := new(big.Int).Neg(exp.Num())
		if !k.IsInt64() || k.Int64() > maxQuadraticPolePower {
			return "", false
		}
		idx, power, aExpr, cExpr = j, k.Int64(), a, c
	}
	if idx < 0 {
		return "", false
	}
	one := func() ast.Expr { return ast.NewNumberLiteral(big.NewRat(1, 1)) }
	w := ast.NewDiv(ast.NewCall("sqrt", cloneExprAST(cExpr)),
		ast.NewCall("sqrt", &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(aExpr)}))
	wx := ast.NewMul(w, ast.NewVariable(variable))
	bases := [2]ast.Expr{ast.NewSub(one(), cloneExprAST(wx)), ast.NewAdd(one(), cloneExprAST(wx))}
	var total ast.Expr
	for i, coef := range quadraticPoleSplitCoefficients(power) {
		if coef.Sign() == 0 {
			continue
		}
		for _, linear := range bases {
			var piece ast.Expr = ast.NewDiv(ast.NewNumberLiteral(new(big.Rat).Set(coef)),
				ast.NewMul(ast.NewPower(cloneExprAST(aExpr), ast.NewNumberLiteral(big.NewRat(power, 1))),
					ast.NewPower(cloneExprAST(linear), ast.NewNumberLiteral(big.NewRat(int64(i), 1)))))
			for j, other := range factors {
				if j != idx {
					piece = ast.NewMul(piece, cloneExprAST(other))
				}
			}
			ans, _, ok := appellF1BinomialProductCandidate(piece, variable)
			if !ok || strings.TrimSpace(ans) == "" {
				return "", false
			}
			ansExpr, err := parseStandaloneExpr(ans)
			if err != nil || ansExpr == nil {
				return "", false
			}
			if total == nil {
				total = ansExpr
			} else {
				total = ast.NewAdd(total, ansExpr)
			}
		}
	}
	if total == nil {
		return "", false
	}
	return strings.TrimSpace(formatExpr(total)), true
}

// quadraticPoleSplitCoefficients returns c_0..c_k with P^k*M^k = sum_i c_i*(P^i + M^i), where
// P*M = (P + M)/2 (c_0 = 0). It reduces P^i*M^j, i, j >= 1, by P^i*M^j = (P^i*M^(j-1) + P^(i-1)*M^j)/2;
// by the symmetry P <-> M the coefficient of P^i equals that of M^i.
func quadraticPoleSplitCoefficients(k int64) []*big.Rat {
	type key struct{ i, j int64 }
	memo := map[key][]*big.Rat{}
	half := big.NewRat(1, 2)
	// pureP(i, j) is the coefficient vector of the pure powers of P in P^i*M^j.
	var pureP func(i, j int64) []*big.Rat
	pureP = func(i, j int64) []*big.Rat {
		out := make([]*big.Rat, k+1)
		for n := range out {
			out[n] = new(big.Rat)
		}
		if j == 0 {
			out[i].SetInt64(1)
			return out
		}
		if i == 0 {
			return out // a pure power of M
		}
		if cached, ok := memo[key{i, j}]; ok {
			return cached
		}
		left, right := pureP(i, j-1), pureP(i-1, j)
		for n := range out {
			out[n].Add(left[n], right[n])
			out[n].Mul(out[n], half)
		}
		memo[key{i, j}] = out
		return out
	}
	return pureP(k, k)
}
