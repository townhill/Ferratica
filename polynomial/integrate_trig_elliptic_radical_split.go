package polynomial

// Radical splits that bring trigonometric integrands into the classes of the elliptic engines
// (integrate_trig_elliptic.go: one square root linear in sin u, cos u, sin^2 u or sin u cos u;
// integrate_trig_elliptic_tworad.go: two square roots linear in t = sin u or t = cos u), RUBI batch 24.
//
// Both rewrite a radical power B^r (r a non-integer rational) as a product B1^r * M^(e r) with B = B1 M^e,
// M a trig monomial: as values B^r and B1^r M^(e r) differ by a factor whose logarithmic derivative is
// zero, i.e. a locally constant unit (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996),
// Thm 1-5, pp.30-31). The caller integrates the split integrand and multiplies the answer by
// unit = original/split, written explicitly, so the derivative of the final answer is the original
// integrand pointwise; the complex-AD certificate against the original integrand decides.
//
//  - tworadSplitReciprocalRadicals: B a Laurent polynomial t^low P(t) in t = kept(u) with low < 0
//    (a + b*sec u = (a cos u + b)/cos u for kept = cos): B^r -> P(t)^r kept(u)^(low r).
//  - ellipticSplitMonomialRadicals: B = N * sin(u)^i cos(u)^j with i < 0 or j < 0 (tan, cot, sec, csc
//    inside the radical): the even parts of the negative powers leave the radical,
//    sqrt(e tan u) = sqrt(e sin u cos u)/cos u, so the radicand becomes linear in sin u cos u.

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// tworadSplitReciprocalRadicals rewrites every radical power B^r (r a non-integer rational, or sqrt(B)) whose
// base B is a Laurent polynomial t^low P(t) in t = kept(u), low < 0 (sec u = 1/t for kept = cos, csc u = 1/t
// for kept = sin), as P(t)^r * kept(u)^(low r). As values B^r = P^r t^(low r) up to a factor whose logarithmic
// derivative is zero (Corless-Jeffrey, The Unwinding Number, SIGSAM Bulletin 30(2) (1996), Thm 1-5, pp.30-31),
// a locally constant unit the caller restores by multiplying the answer by original/split. changed=false
// when nothing was rewritten.
func tworadSplitReciprocalRadicals(e ast.Expr, variable, kept string) (ast.Expr, ast.Expr, bool) {
	var units []ast.Expr
	recip := "csc"
	if kept == "cos" {
		recip = "sec"
	}
	var rewrite func(ast.Expr) (ast.Expr, bool)
	split := func(base ast.Expr, r *big.Rat) (ast.Expr, bool) {
		theta, ok := commonTrigArgument(base)
		if !ok || !containsVariable(theta, variable) {
			return nil, false
		}
		thetaStr := strings.TrimSpace(formatExpr(theta))
		u := freshVariableName("U", base)
		image, ok := oddParitySubstituteSym(tworadRecipToKept(base, kept, recip), kept, thetaStr, u, variable)
		if !ok {
			return nil, false
		}
		poly, low, ok := trigChartLaurent(image, u, 4)
		if !ok || low >= 0 {
			// only a reciprocal (low < 0) needs the split; radicals of polynomials in t are read natively
			return nil, false
		}
		keptCall := ast.NewCall(kept, cloneExprAST(theta))
		var p ast.Expr
		for k, c := range poly {
			if !sicfNonzero(c) {
				continue
			}
			ce, ok := trigChartParse(c)
			if !ok {
				return nil, false
			}
			term := ast.Expr(ce)
			if k > 0 {
				term = ast.NewMul(ce, ast.NewPower(cloneExprAST(keptCall), ast.NewInteger(big.NewInt(int64(k)))))
			}
			if p == nil {
				p = term
			} else {
				p = ast.NewAdd(p, term)
			}
		}
		if p == nil {
			return nil, false
		}
		shift := new(big.Rat).Mul(big.NewRat(int64(low), 1), r)
		monomial := ast.NewPower(keptCall, ast.NewNumberLiteral(shift))
		if lit, isLit := extractNumericConstant(p); isLit && lit.Cmp(big.NewRat(1, 1)) == 0 {
			return monomial, true // (1/t^j)^r: the monomial alone
		}
		return ast.NewMul(ast.NewPower(p, ast.NewNumberLiteral(new(big.Rat).Set(r))), monomial), true
	}
	rewrite = func(n ast.Expr) (ast.Expr, bool) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if out, ok := split(v.Args[0], big.NewRat(1, 2)); ok {
					units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
					return out, true
				}
			}
			changed := false
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				var c bool
				args[i], c = rewrite(a)
				changed = changed || c
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}, changed
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() {
					if out, ok := split(v.Left, r); ok {
						units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
						return out, true
					}
				}
			}
			l, cl := rewrite(v.Left)
			r, cr := rewrite(v.Right)
			return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, cl || cr
		case *ast.UnaryExpr:
			inner, c := rewrite(v.Expr)
			return &ast.UnaryExpr{Op: v.Op, Expr: inner}, c
		}
		return n, false
	}
	out, changed := rewrite(e)
	if !changed {
		return e, nil, false
	}
	return out, multiplyExprs(units), true
}

// tworadRecipToKept replaces recip(theta) calls by 1/kept(theta).
func tworadRecipToKept(e ast.Expr, kept, recip string) ast.Expr {
	switch v := e.(type) {
	case *ast.CallExpr:
		if v.Callee != nil && strings.EqualFold(v.Callee.Name, recip) && len(v.Args) == 1 {
			return ast.NewDiv(ast.NewInteger(big.NewInt(1)), ast.NewCall(kept, cloneExprAST(v.Args[0])))
		}
		args := make([]ast.Expr, len(v.Args))
		for i, a := range v.Args {
			args[i] = tworadRecipToKept(a, kept, recip)
		}
		return &ast.CallExpr{Callee: v.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: v.Op, Left: tworadRecipToKept(v.Left, kept, recip), Right: tworadRecipToKept(v.Right, kept, recip)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: v.Op, Expr: tworadRecipToKept(v.Expr, kept, recip)}
	}
	return e
}

// ellipticSplitMonomialRadicals rewrites every radical power B^r whose base is a product N * sin(u)^i *
// cos(u)^j (tan, cot, sec, csc read as quotients of sin and cos of one argument u) with i < 0 or j < 0 as
// (N sin^(i') cos^(j'))^r * sin(u)^((i-i') r) * cos(u)^((j-j') r), where i' = i mod 2 and j' = j mod 2, so
// the radicand keeps only a nonnegative power <= 1 of sin and cos. Applied only when (i-i') r and (j-j') r
// are integers (r a half-integer, the square roots of the elliptic engines). changed=false when nothing was
// rewritten.
func ellipticSplitMonomialRadicals(e ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	var units []ast.Expr
	var rewrite func(ast.Expr) (ast.Expr, bool)
	rewrite = func(n ast.Expr) (ast.Expr, bool) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if out, ok := ellipticSplitMonomialBase(v.Args[0], big.NewRat(1, 2), variable); ok {
					units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
					return out, true
				}
			}
			changed := false
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				var c bool
				args[i], c = rewrite(a)
				changed = changed || c
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}, changed
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() {
					if out, ok := ellipticSplitMonomialBase(v.Left, r, variable); ok {
						units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
						return out, true
					}
				}
			}
			l, cl := rewrite(v.Left)
			r, cr := rewrite(v.Right)
			return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, cl || cr
		case *ast.UnaryExpr:
			inner, c := rewrite(v.Expr)
			return &ast.UnaryExpr{Op: v.Op, Expr: inner}, c
		}
		return n, false
	}
	out, changed := rewrite(e)
	if !changed {
		return e, nil, false
	}
	return out, multiplyExprs(units), true
}

// ellipticSplitMonomialBase is the rewrite of one radical power base^r (see ellipticSplitMonomialRadicals).
func ellipticSplitMonomialBase(base ast.Expr, r *big.Rat, variable string) (ast.Expr, bool) {
	nums, dens, sign := collectMulFactors(base)
	var theta ast.Expr
	thetaKey := ""
	sinExp, cosExp := 0, 0
	var rest []ast.Expr
	var restDen []ast.Expr
	read := func(f ast.Expr, side int) bool {
		b, k := f, int64(1)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			n, okN := sfbpSmallInteger(p.Right)
			if !okN {
				return false
			}
			b, k = p.Left, n
		}
		call, ok := b.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
			return false
		}
		key := sfbpKey(call.Args[0])
		if thetaKey != "" && key != thetaKey {
			return false
		}
		var s, c int64
		switch strings.ToLower(call.Callee.Name) {
		case "sin":
			s = 1
		case "cos":
			c = 1
		case "tan":
			s, c = 1, -1
		case "cot":
			s, c = -1, 1
		case "sec":
			c = -1
		case "csc":
			s = -1
		default:
			return false
		}
		thetaKey, theta = key, call.Args[0]
		sinExp += int(s * k * int64(side))
		cosExp += int(c * k * int64(side))
		return true
	}
	for _, f := range nums {
		if !containsVariable(f, variable) {
			rest = append(rest, f)
			continue
		}
		if !read(f, 1) {
			rest = append(rest, f)
		}
	}
	for _, f := range dens {
		if !containsVariable(f, variable) {
			restDen = append(restDen, f)
			continue
		}
		if !read(f, -1) {
			return nil, false // a non-monomial denominator is not split here
		}
	}
	if theta == nil || (sinExp >= 0 && cosExp >= 0) {
		return nil, false
	}
	mod2 := func(n int) int { return ((n % 2) + 2) % 2 }
	si, ci := mod2(sinExp), mod2(cosExp)
	outS := new(big.Rat).Mul(big.NewRat(int64(sinExp-si), 1), r)
	outC := new(big.Rat).Mul(big.NewRat(int64(cosExp-ci), 1), r)
	if !outS.IsInt() || !outC.IsInt() {
		return nil, false
	}
	var rad ast.Expr
	if len(rest) > 0 {
		rad = multiplyExprs(rest)
	}
	mul := func(f ast.Expr) {
		if rad == nil {
			rad = f
		} else {
			rad = ast.NewMul(rad, f)
		}
	}
	if si == 1 {
		mul(ast.NewCall("sin", cloneExprAST(theta)))
	}
	if ci == 1 {
		mul(ast.NewCall("cos", cloneExprAST(theta)))
	}
	if rad == nil {
		rad = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if sign < 0 {
		rad = negateExprAST(rad)
	}
	if len(restDen) > 0 {
		rad = ast.NewDiv(rad, multiplyExprs(restDen))
	}
	var out ast.Expr
	if lit, isLit := extractNumericConstant(rad); !isLit || lit.Cmp(big.NewRat(1, 1)) != 0 {
		out = ast.NewPower(rad, ast.NewNumberLiteral(new(big.Rat).Set(r)))
	}
	times := func(f ast.Expr) {
		if out == nil {
			out = f
		} else {
			out = ast.NewMul(out, f)
		}
	}
	if outS.Sign() != 0 {
		times(ast.NewPower(ast.NewCall("sin", cloneExprAST(theta)), ast.NewNumberLiteral(outS)))
	}
	if outC.Sign() != 0 {
		times(ast.NewPower(ast.NewCall("cos", cloneExprAST(theta)), ast.NewNumberLiteral(outC)))
	}
	if out == nil {
		return nil, false
	}
	return out, true
}

// ellipticRunSplits runs the one-radical engine on the split forms of the integrand (see runOnRadicalSplits).
func ellipticRunSplits(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (string, bool) {
	return runOnRadicalSplits(parsed, variable, false, func(split ast.Expr) (string, bool) {
		return ellipticRun(split, variable, params, opts)
	})
}

// runOnRadicalSplits runs an integrator on the split forms of the integrand (the monomial split, then the
// reciprocal splits for cos and sin) and returns unit * answer, unit = the product of original/split over the rewritten radicals: as the unit is locally
// constant, unit * (an antiderivative of the split form) is an antiderivative of the original. ok=false when no
// split applies or the integrator declines every one.
//
// A split form is run only when every radical base is free of tan, cot, sec and csc (such a base is linear in no
// mode of the reducer, whose radical prepass grinds on it before declining), and, unless mixedSums is set (the
// phase-shift route), free of sums mixing sin and cos.
func runOnRadicalSplits(parsed ast.Expr, variable string, mixedSums bool, run func(ast.Expr) (string, bool)) (string, bool) {
	type splitForm struct{ expr, unit ast.Expr }
	var splits []splitForm
	if s, u, changed := ellipticSplitMonomialRadicals(parsed, variable); changed {
		splits = append(splits, splitForm{s, u})
	}
	for _, kept := range []string{"cos", "sin"} {
		if s, u, changed := tworadSplitReciprocalRadicals(parsed, variable, kept); changed {
			splits = append(splits, splitForm{s, u})
		}
	}
	if s, u, changed := trigSplitCommonDenominatorRadicals(parsed, variable); changed {
		splits = append(splits, splitForm{s, u})
	}
	// a + b sin(u) cos(u) = a + (b/2) sin(2u) and the like (exp_polylog_double_angle.go): an exact rewrite, unit 1,
	// whose radicand is linear in sin(2u) (RUBI 4.7.6 1/(a+b*cos(c+d*x)*sin(c+d*x))^(5/2)).
	if s, changed := trigDoubleAngleRewrite(parsed, variable); changed {
		splits = append(splits, splitForm{s, ast.NewInteger(big.NewInt(1))})
	}
	for _, split := range splits {
		if normalized, okN := normalizeTrigLaurentIntegerFactors(split.expr, variable); okN {
			split.expr = normalized // an exact identity: the unit is unchanged
		}
		if merged, mUnit := mergeTrigMonomialPowers(split.expr, variable); mUnit != nil {
			split.expr, split.unit = merged, ast.NewMul(split.unit, mUnit)
		}
		if !splitRadicalBasesUsable(split.expr, variable, mixedSums) {
			continue
		}
		splitAnswer, ok := run(split.expr)
		if !ok {
			continue
		}
		ans, err := parseStandaloneExpr(splitAnswer)
		if err != nil || ans == nil {
			continue
		}
		return formatExpr(ast.NewMul(cloneExprAST(split.unit), ans)), true
	}
	return "", false
}

// trigLaurent2 is a Laurent polynomial in S = sin u, C = cos u: exponent pair (i, j) -> coefficient.
type trigLaurent2 map[[2]int]sicfCoef

// trigLaurent2MaxTerms bounds the terms of a product (a cost guard).
const trigLaurent2MaxTerms = 24

// readTrigLaurent2 reads e as a Laurent polynomial in sin, cos of one argument (tan, cot, sec, csc read as
// quotients); theta is that argument. ok=false for anything else (a non-monomial denominator, another function).
func readTrigLaurent2(e ast.Expr, variable string, theta *ast.Expr) (trigLaurent2, bool) {
	if !exprDependsOnVariable(e, variable) {
		return trigLaurent2{{0, 0}: sicfConstOf(e)}, true
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !exprDependsOnVariable(n.Args[0], variable) {
			return nil, false
		}
		exps := map[string][2]int{"sin": {1, 0}, "cos": {0, 1}, "tan": {1, -1}, "cot": {-1, 1}, "sec": {0, -1}, "csc": {-1, 0}}
		ex, ok := exps[strings.ToLower(n.Callee.Name)]
		if !ok || (*theta != nil && sfbpKey(*theta) != sfbpKey(n.Args[0])) {
			return nil, false
		}
		*theta = n.Args[0]
		return trigLaurent2{ex: sicfInt(1)}, true
	case *ast.UnaryExpr:
		in, ok := readTrigLaurent2(n.Expr, variable, theta)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			out := trigLaurent2{}
			for k, c := range in {
				out[k] = sicfNeg(c)
			}
			return out, true
		}
		return in, n.Op == ast.UnaryPlus
	case *ast.BinaryExpr:
		l, okL := readTrigLaurent2(n.Left, variable, theta)
		if !okL {
			return nil, false
		}
		if n.Op == ast.BinaryPow {
			k, okK := sfbpSmallInteger(n.Right)
			if !okK || k < -4 || k > 4 {
				return nil, false
			}
			if k < 0 {
				if len(l) != 1 {
					return nil, false
				}
				out := trigLaurent2{}
				for key, c := range l {
					inv := sicfInt(1)
					for i := int64(0); i < -k; i++ {
						inv = sicfDiv(inv, c)
					}
					out[[2]int{key[0] * int(k), key[1] * int(k)}] = inv
				}
				return out, true
			}
			out := trigLaurent2{{0, 0}: sicfInt(1)}
			for i := int64(0); i < k; i++ {
				out = trigLaurent2Mul(out, l)
				if len(out) > trigLaurent2MaxTerms {
					return nil, false
				}
			}
			return out, true
		}
		r, okR := readTrigLaurent2(n.Right, variable, theta)
		if !okR {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			out := trigLaurent2{}
			for k, c := range l {
				out[k] = c
			}
			for k, c := range r {
				if n.Op == ast.BinarySub {
					c = sicfNeg(c)
				}
				if cur, ok := out[k]; ok {
					out[k] = sicfAdd(cur, c)
				} else {
					out[k] = c
				}
			}
			for k, c := range out {
				if !sicfNonzero(c) {
					delete(out, k)
				}
			}
			return out, true
		case ast.BinaryMul:
			out := trigLaurent2Mul(l, r)
			return out, len(out) <= trigLaurent2MaxTerms
		case ast.BinaryDiv:
			if len(r) != 1 {
				return nil, false
			}
			out := trigLaurent2{}
			for rk, rc := range r {
				for lk, lc := range l {
					out[[2]int{lk[0] - rk[0], lk[1] - rk[1]}] = sicfDiv(lc, rc)
				}
			}
			return out, true
		}
	}
	return nil, false
}

func trigLaurent2Mul(a, b trigLaurent2) trigLaurent2 {
	out := trigLaurent2{}
	for ka, ca := range a {
		for kb, cb := range b {
			k := [2]int{ka[0] + kb[0], ka[1] + kb[1]}
			if cur, ok := out[k]; ok {
				out[k] = sicfAdd(cur, sicfMul(ca, cb))
			} else {
				out[k] = sicfMul(ca, cb)
			}
		}
	}
	for k, c := range out {
		if !sicfNonzero(c) {
			delete(out, k)
		}
	}
	return out
}

// trigSplitCommonDenominatorRadicals rewrites every radical power B^r whose base is a Laurent polynomial in sin u,
// cos u with a negative power of either (a + b*sec u + c*tan u = (a cos u + c sin u + b)/cos u) as
// N^r sin(u)^(i0 r) cos(u)^(j0 r), B = sin^i0 cos^j0 N with N a polynomial in sin u, cos u. Same unit
// bookkeeping as the other splits.
func trigSplitCommonDenominatorRadicals(e ast.Expr, variable string) (ast.Expr, ast.Expr, bool) {
	var units []ast.Expr
	split := func(base ast.Expr, r *big.Rat) (ast.Expr, bool) {
		var theta ast.Expr
		l, ok := readTrigLaurent2(base, variable, &theta)
		if !ok || theta == nil || len(l) == 0 {
			return nil, false
		}
		i0, j0 := 0, 0
		for k := range l {
			if k[0] < i0 {
				i0 = k[0]
			}
			if k[1] < j0 {
				j0 = k[1]
			}
		}
		if i0 == 0 && j0 == 0 {
			return nil, false
		}
		keys := make([][2]int, 0, len(l))
		for k := range l {
			keys = append(keys, k)
		}
		sort.Slice(keys, func(a, b int) bool {
			if keys[a][0] != keys[b][0] {
				return keys[a][0] < keys[b][0]
			}
			return keys[a][1] < keys[b][1]
		})
		var num ast.Expr
		for _, k := range keys {
			term, ok := trigChartParse(l[k])
			if !ok {
				return nil, false
			}
			for _, name := range []string{"sin", "cos"} {
				ex := k[0] - i0
				if name == "cos" {
					ex = k[1] - j0
				}
				switch {
				case ex == 1:
					term = ast.NewMul(term, ast.NewCall(name, cloneExprAST(theta)))
				case ex > 1:
					term = ast.NewMul(term, ast.NewPower(ast.NewCall(name, cloneExprAST(theta)), ast.NewInteger(big.NewInt(int64(ex)))))
				}
			}
			if num == nil {
				num = term
			} else {
				num = ast.NewAdd(num, term)
			}
		}
		var out ast.Expr
		if lit, isLit := extractNumericConstant(num); !isLit || lit.Cmp(big.NewRat(1, 1)) != 0 {
			out = ast.NewPower(num, ast.NewNumberLiteral(new(big.Rat).Set(r)))
		}
		for _, name := range []string{"sin", "cos"} {
			ex := i0
			if name == "cos" {
				ex = j0
			}
			if ex == 0 {
				continue
			}
			f := ast.NewPower(ast.NewCall(name, cloneExprAST(theta)), ast.NewNumberLiteral(new(big.Rat).Mul(big.NewRat(int64(ex), 1), r)))
			if out == nil {
				out = f
			} else {
				out = ast.NewMul(out, f)
			}
		}
		return out, out != nil
	}
	var rewrite func(ast.Expr) (ast.Expr, bool)
	rewrite = func(n ast.Expr) (ast.Expr, bool) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				if out, ok := split(v.Args[0], big.NewRat(1, 2)); ok {
					units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
					return out, true
				}
			}
			changed := false
			args := make([]ast.Expr, len(v.Args))
			for i, a := range v.Args {
				var c bool
				args[i], c = rewrite(a)
				changed = changed || c
			}
			return &ast.CallExpr{Callee: v.Callee, Args: args}, changed
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() {
					if out, ok := split(v.Left, r); ok {
						units = append(units, ast.NewDiv(cloneExprAST(v), cloneExprAST(out)))
						return out, true
					}
				}
			}
			l, cl := rewrite(v.Left)
			r, cr := rewrite(v.Right)
			return &ast.BinaryExpr{Op: v.Op, Left: l, Right: r}, cl || cr
		case *ast.UnaryExpr:
			inner, c := rewrite(v.Expr)
			return &ast.UnaryExpr{Op: v.Op, Expr: inner}, c
		}
		return n, false
	}
	out, changed := rewrite(e)
	if !changed {
		return e, nil, false
	}
	return out, multiplyExprs(units), true
}

// mergeTrigMonomialPowers combines the factors sin(u)^q, cos(u)^q (q rational, one argument each) of the
// top-level product into one power per function: prod T^(q_k) = T^(sum q_k) up to a locally constant unit,
// returned as unit (nil when nothing was merged). A total power 0 drops the function.
func mergeTrigMonomialPowers(e ast.Expr, variable string) (ast.Expr, ast.Expr) {
	nums, dens, sign := collectMulFactors(e)
	type acc struct {
		call  *ast.CallExpr
		total *big.Rat
		parts []ast.Expr
	}
	groups := map[string]*acc{}
	var order []string
	var rest, restDen []ast.Expr
	read := func(f ast.Expr) (*ast.CallExpr, *big.Rat, bool) {
		base, q := f, big.NewRat(1, 1)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			r, okR := ratOfExpr(p.Right)
			if !okR {
				return nil, nil, false
			}
			base, q = p.Left, r
		}
		call, ok := base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 || !containsVariable(call.Args[0], variable) {
			return nil, nil, false
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "sin" && name != "cos" {
			return nil, nil, false
		}
		return call, q, true
	}
	for side, factors := range [][]ast.Expr{nums, dens} {
		for _, f := range factors {
			call, q, ok := read(f)
			if !ok {
				if side == 0 {
					rest = append(rest, f)
				} else {
					restDen = append(restDen, f)
				}
				continue
			}
			if side == 1 {
				q = new(big.Rat).Neg(q)
			}
			key := strings.ToLower(call.Callee.Name) + "|" + sfbpKey(call.Args[0])
			g, ok := groups[key]
			if !ok {
				g = &acc{call: call, total: new(big.Rat)}
				groups[key] = g
				order = append(order, key)
			}
			g.total.Add(g.total, q)
			g.parts = append(g.parts, ast.NewPower(cloneExprAST(call), ast.NewNumberLiteral(q)))
		}
	}
	merged := false
	for _, k := range order {
		if len(groups[k].parts) > 1 {
			merged = true
		}
	}
	if !merged {
		return e, nil
	}
	out := multiplyExprs(rest)
	var unitNum, unitDen []ast.Expr
	for _, k := range order {
		g := groups[k]
		unitNum = append(unitNum, g.parts...)
		if g.total.Sign() == 0 {
			continue
		}
		p := ast.NewPower(cloneExprAST(g.call), ast.NewNumberLiteral(new(big.Rat).Set(g.total)))
		unitDen = append(unitDen, cloneExprAST(p))
		out = ast.NewMul(out, p)
	}
	if len(restDen) > 0 {
		out = ast.NewDiv(out, multiplyExprs(restDen))
	}
	if sign < 0 {
		out = negateExprAST(out)
	}
	return out, ast.NewDiv(multiplyExprs(unitNum), multiplyExprs(unitDen))
}

// splitRadicalBasesUsable reports whether every radical base of e (sqrt, or a power with a non-integer rational
// exponent) is free of tan, cot, sec, csc and, unless mixedSums, of a sum in which both sin and cos occur.
func splitRadicalBasesUsable(e ast.Expr, variable string, mixedSums bool) bool {
	usableBase := func(b ast.Expr) bool {
		bad := false
		var walk func(ast.Expr, bool)
		// inSum: below a + or - node; sum[0], sum[1] record sin and cos seen below the current sum
		var sinSeen, cosSeen bool
		walk = func(n ast.Expr, inSum bool) {
			switch v := n.(type) {
			case *ast.CallExpr:
				if v.Callee != nil {
					switch strings.ToLower(v.Callee.Name) {
					case "tan", "cot", "sec", "csc":
						bad = true
					case "sin":
						if inSum {
							sinSeen = true
						}
					case "cos":
						if inSum {
							cosSeen = true
						}
					}
				}
				for _, a := range v.Args {
					walk(a, false)
				}
			case *ast.BinaryExpr:
				sum := v.Op == ast.BinaryAdd || v.Op == ast.BinarySub
				walk(v.Left, inSum || sum)
				walk(v.Right, inSum || sum)
			case *ast.UnaryExpr:
				walk(v.Expr, inSum)
			}
		}
		walk(b, false)
		return !bad && (mixedSums || !(sinSeen && cosSeen))
	}
	ok := true
	var visit func(ast.Expr)
	visit = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v.Callee != nil && strings.EqualFold(v.Callee.Name, "sqrt") && len(v.Args) == 1 && containsVariable(v.Args[0], variable) {
				ok = ok && usableBase(v.Args[0])
			}
			for _, a := range v.Args {
				visit(a)
			}
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow && containsVariable(v.Left, variable) {
				if r, isR := ratOfExpr(v.Right); isR && !r.IsInt() {
					ok = ok && usableBase(v.Left)
				}
			}
			visit(v.Left)
			visit(v.Right)
		case *ast.UnaryExpr:
			visit(v.Expr)
		}
	}
	visit(e)
	return ok
}

// normalizeTrigLaurentIntegerFactors rewrites every top-level factor B^k with an INTEGER k whose base is a
// Laurent polynomial in sin u, cos u with a negative power (A + B sec u + C sec(u)^2) as N^k sin(u)^(i0 k)
// cos(u)^(j0 k), B = sin^i0 cos^j0 N: an exact value identity for integer k (no unit). With the monomial
// powers merged afterwards, the elliptic reducer then evaluates a polynomial in sin, cos times monomials,
// with no rational function of its variable w to normalise by multivariate gcds at every product.
func normalizeTrigLaurentIntegerFactors(e ast.Expr, variable string) (ast.Expr, bool) {
	nums, dens, sign := collectMulFactors(e)
	changed := false
	rewrite := func(f ast.Expr) ast.Expr {
		base, k := f, int64(1)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			n, okN := sfbpSmallInteger(p.Right)
			if !okN {
				return f
			}
			base, k = p.Left, n
		}
		if !containsVariable(base, variable) {
			return f
		}
		var theta ast.Expr
		l, ok := readTrigLaurent2(base, variable, &theta)
		if !ok || theta == nil || len(l) < 2 {
			return f
		}
		i0, j0 := 0, 0
		for key := range l {
			if key[0] < i0 {
				i0 = key[0]
			}
			if key[1] < j0 {
				j0 = key[1]
			}
		}
		if i0 == 0 && j0 == 0 {
			return f
		}
		keys := make([][2]int, 0, len(l))
		for key := range l {
			keys = append(keys, key)
		}
		sort.Slice(keys, func(a, b int) bool {
			if keys[a][0] != keys[b][0] {
				return keys[a][0] < keys[b][0]
			}
			return keys[a][1] < keys[b][1]
		})
		var num ast.Expr
		for _, key := range keys {
			term, okC := trigChartParse(l[key])
			if !okC {
				return f
			}
			for _, name := range []string{"sin", "cos"} {
				ex := key[0] - i0
				if name == "cos" {
					ex = key[1] - j0
				}
				switch {
				case ex == 1:
					term = ast.NewMul(term, ast.NewCall(name, cloneExprAST(theta)))
				case ex > 1:
					term = ast.NewMul(term, ast.NewPower(ast.NewCall(name, cloneExprAST(theta)), ast.NewInteger(big.NewInt(int64(ex)))))
				}
			}
			if num == nil {
				num = term
			} else {
				num = ast.NewAdd(num, term)
			}
		}
		out := ast.Expr(ast.NewPower(num, ast.NewInteger(big.NewInt(k))))
		for _, name := range []string{"sin", "cos"} {
			ex := int64(i0)
			if name == "cos" {
				ex = int64(j0)
			}
			if ex != 0 {
				out = ast.NewMul(out, ast.NewPower(ast.NewCall(name, cloneExprAST(theta)), ast.NewInteger(big.NewInt(ex*k))))
			}
		}
		changed = true
		return out
	}
	for i, f := range nums {
		nums[i] = rewrite(f)
	}
	for i, f := range dens {
		dens[i] = rewrite(f)
	}
	if !changed {
		return e, false
	}
	out := multiplyExprs(nums)
	if len(dens) > 0 {
		out = ast.NewDiv(out, multiplyExprs(dens))
	}
	if sign < 0 {
		out = negateExprAST(out)
	}
	return out, true
}

// ellipticLinearTermsMax bounds the number of terms of the split sum factor.
const ellipticLinearTermsMax = 6

// integrateByLinearTerms splits the integrand over its first top-level additive factor S = sum_k c_k m_k (c_k free
// of the variable, m_k not): f = R * S gives int f = sum_k c_k int R m_k (linearity of the integral), each piece
// solved by solve (which certifies its own answer) with the constants c_k outside, so the reducer's parameter
// field loses A, B, C of RUBI's (A + B sec u + C sec(u)^2) factors (RUBI batch 24, 4.5.4). The caller certifies
// the sum against the original integrand. ok=false when there is no such factor or any piece declines.
func integrateByLinearTerms(parsed ast.Expr, variable string, solve func(string) (string, bool)) (string, bool) {
	nums, dens, sign := collectMulFactors(parsed)
	idx := -1
	for i, f := range nums {
		if b, ok := f.(*ast.BinaryExpr); ok && (b.Op == ast.BinaryAdd || b.Op == ast.BinarySub) && containsVariable(f, variable) {
			idx = i
			break
		}
	}
	if idx < 0 {
		return "", false
	}
	terms := additiveTermsWithSigns(nums[idx])
	if len(terms) < 2 || len(terms) > ellipticLinearTermsMax {
		return "", false
	}
	var parts []ast.Expr
	for _, t := range terms {
		tn, td, ts := collectMulFactors(t)
		var coef, xpart []ast.Expr
		for _, f := range tn {
			if containsVariable(f, variable) {
				xpart = append(xpart, f)
			} else {
				coef = append(coef, f)
			}
		}
		var xden []ast.Expr
		for _, f := range td {
			if containsVariable(f, variable) {
				xden = append(xden, f)
			} else {
				coef = append(coef, ast.NewDiv(ast.NewInteger(big.NewInt(1)), f))
			}
		}
		if len(xpart)+len(xden) == 0 {
			xpart = []ast.Expr{ast.NewInteger(big.NewInt(1))}
		}
		factors := append([]ast.Expr(nil), nums[:idx]...)
		factors = append(factors, xpart...)
		factors = append(factors, nums[idx+1:]...)
		piece := multiplyExprs(factors)
		allDen := append(append([]ast.Expr(nil), dens...), xden...)
		if len(allDen) > 0 {
			piece = ast.NewDiv(piece, multiplyExprs(allDen))
		}
		ans, ok := solve(strings.TrimSpace(formatExpr(piece)))
		if !ok {
			return "", false
		}
		pa, err := parseStandaloneExpr(ans)
		if err != nil || pa == nil {
			// A root-sum answer (Sigma_{z: P(z)=0} c(z)*log(v(x,z)), which the parser cannot read) is
			// carried as opaque TEXT, as the constant-ratio route carries one; the caller's certificate
			// evaluates root sums (expandRootSumsNumerically).
			if !strings.Contains(ans, "Σ") {
				return "", false
			}
			pa = &ast.Symbol{Name: "(" + ans + ")"}
		}
		c := ast.Expr(ast.NewInteger(big.NewInt(int64(sign * ts))))
		if len(coef) > 0 {
			c = ast.NewMul(c, multiplyExprs(coef))
		}
		parts = append(parts, ast.NewMul(c, pa))
	}
	total := parts[0]
	for _, p := range parts[1:] {
		total = ast.NewAdd(total, p)
	}
	return formatExpr(total), true
}

// linearTermsHaveSymbolicCoefficients reports a first top-level additive factor of which at least two terms carry
// a non-numeric constant coefficient (A + B sec u + C sec(u)^2): the elliptic hooks then try the linear split
// first, since the plain reduction over the extra parameters runs into its work limit.
func linearTermsHaveSymbolicCoefficients(parsed ast.Expr, variable string) bool {
	nums, _, _ := collectMulFactors(parsed)
	for _, f := range nums {
		b, ok := f.(*ast.BinaryExpr)
		if !ok || (b.Op != ast.BinaryAdd && b.Op != ast.BinarySub) || !containsVariable(f, variable) {
			continue
		}
		symbolic := 0
		for _, t := range additiveTermsWithSigns(f) {
			tn, td, _ := collectMulFactors(t)
			for _, c := range append(tn, td...) {
				if !containsVariable(c, variable) {
					if _, isNum := extractNumericConstant(c); !isNum {
						symbolic++
						break
					}
				}
			}
		}
		return symbolic >= 2
	}
	return false
}
