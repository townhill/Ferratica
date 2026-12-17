package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Unilateral Z-transform, Z{f}(z) = sum_{n >= 0} f(n) * z^(-n).
//
// The class handled is the linear span of n^k * c^n * T(b*n), with k a nonnegative integer, c
// and b free of n, and T one of 1, sin, cos: exactly the sequences whose transform is a rational
// function of z. Everything is derived from the geometric series and one operator identity, both
// valid for |z| > |c|:
//
//	Z{c^n}          = z / (z - c)                                   (geometric series)
//	Z{c^n cos(b n)} = z (z - c cos b) / (z^2 - 2 c cos(b) z + c^2)  (real part of c -> c e^(ib))
//	Z{c^n sin(b n)} = c sin(b) z / (z^2 - 2 c cos(b) z + c^2)       (imaginary part)
//	Z{n f(n)}       = -z d/dz Z{f}                                  (termwise differentiation)
//
// The last one is applied k times to F = P/Q^m, which stays of that shape:
// -z F' = -z (P' Q - m P Q') / Q^(m+1).
//
// The input is brought to that span by exact identities only: distributing products, the
// product-to-sum formulas for sin and cos, the addition formulas for a phase (sin(b n + q)), and
// base^(p n + q) = base^q * (base^p)^n, which holds on principal branches because n is an
// integer. Anything else is declined: the result is never an unevaluated transform.

// ztTerm is coeff * n^deg * base^n * trig(freq*n), with coeff, base and freq free of n. A nil
// base means 1.
type ztTerm struct {
	coeff ast.Expr
	deg   int
	base  ast.Expr
	trig  int // ztNone, ztSin or ztCos
	freq  ast.Expr
}

const (
	ztNone = iota
	ztSin
	ztCos
)

// ztMaxTerms bounds the expansion of products and powers of sums.
const ztMaxTerms = 4096

func ztInt(v int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(v, 1)) }

func ztBin(op ast.BinaryOp, l, r ast.Expr) ast.Expr {
	return &ast.BinaryExpr{Op: op, Left: l, Right: r}
}

func ztCall(name string, arg ast.Expr) ast.Expr {
	return &ast.CallExpr{Callee: &ast.Symbol{Name: name}, Args: []ast.Expr{arg}}
}

// ztMulExpr multiplies two factors, either of which may be nil (meaning 1).
func ztMulExpr(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return ztBin(ast.BinaryMul, a, b)
}

func ztIsZeroLiteral(e ast.Expr) bool {
	lit, ok := e.(*ast.NumberLiteral)
	return ok && lit.Value.Sign() == 0
}

// ZTransformString returns the unilateral Z-transform of expr, a sequence in indexVar, as an
// expression in transformVar.
func ZTransformString(expr, indexVar, transformVar string) (string, error) {
	n := normalizeStandaloneVariable(indexVar, "n")
	z := normalizeStandaloneVariable(transformVar, "z")
	if n == z {
		return "", fmt.Errorf("the index and the transform variable are both %s", n)
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	if containsVariable(parsed, z) {
		return "", fmt.Errorf("the sequence already contains the transform variable %s", z)
	}
	terms, err := ztExpand(parsed, n)
	if err != nil {
		return "", err
	}
	terms = ztCollect(terms)
	if len(terms) == 0 {
		return "0", nil
	}
	var sb strings.Builder
	for i, t := range terms {
		// A term with a negative coefficient is subtracted, so that the sum does not read "+ -".
		negative := false
		if text := ast.Format(t.coeff); i > 0 && strings.HasPrefix(text, "-") {
			if flipped := ztExpandOr("0 - (" + text + ")"); !strings.HasPrefix(flipped, "-") {
				if reparsed, err := parseStandaloneExpr(flipped); err == nil {
					t.coeff, negative = reparsed, true
				}
			}
		}
		part, err := ztTransformTerm(t, z)
		if err != nil {
			return "", err
		}
		switch {
		case negative:
			sb.WriteString(" - ")
		case i > 0:
			sb.WriteString(" + ")
		}
		sb.WriteString(part)
	}
	out := sb.String()
	// Print through the parser, which drops the redundant parentheses.
	reparsed, err := parseStandaloneExpr(out)
	if err != nil {
		return "", fmt.Errorf("internal error: cannot read the transform %q: %v", out, err)
	}
	return ast.Format(rewriteNeutralElements(reparsed)), nil
}

// affineInSymbol writes e as p*n + q with p and q free of the symbol n, when e is affine in n
// by its structure (no expansion is attempted).
func affineInSymbol(e ast.Expr, n string) (p, q ast.Expr, ok bool) {
	if !containsVariable(e, n) {
		return ztInt(0), e, true
	}
	switch v := e.(type) {
	case *ast.Symbol:
		return ztInt(1), ztInt(0), true // the symbol is n
	case *ast.UnaryExpr:
		p, q, ok = affineInSymbol(v.Expr, n)
		if !ok {
			return nil, nil, false
		}
		if v.Op == ast.UnaryMinus {
			return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: p}, &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: q}, true
		}
		return p, q, true
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryAdd, ast.BinarySub:
			p1, q1, ok1 := affineInSymbol(v.Left, n)
			p2, q2, ok2 := affineInSymbol(v.Right, n)
			if !ok1 || !ok2 {
				return nil, nil, false
			}
			return ztBin(v.Op, p1, p2), ztBin(v.Op, q1, q2), true
		case ast.BinaryMul:
			if !containsVariable(v.Left, n) {
				p, q, ok = affineInSymbol(v.Right, n)
				if !ok {
					return nil, nil, false
				}
				return ztBin(ast.BinaryMul, v.Left, p), ztBin(ast.BinaryMul, v.Left, q), true
			}
			if !containsVariable(v.Right, n) {
				p, q, ok = affineInSymbol(v.Left, n)
				if !ok {
					return nil, nil, false
				}
				return ztBin(ast.BinaryMul, p, v.Right), ztBin(ast.BinaryMul, q, v.Right), true
			}
		case ast.BinaryDiv:
			if !containsVariable(v.Right, n) {
				p, q, ok = affineInSymbol(v.Left, n)
				if !ok {
					return nil, nil, false
				}
				return ztBin(ast.BinaryDiv, p, v.Right), ztBin(ast.BinaryDiv, q, v.Right), true
			}
		}
	}
	return nil, nil, false
}

// ztTidy folds the zeros and ones that affineInSymbol leaves behind (0*b + 1*c), so that equal
// frequencies print equal.
func ztTidy(e ast.Expr) ast.Expr {
	text, _, err := ExpandFlatString(ast.Format(e))
	if err != nil {
		return rewriteNeutralElements(e)
	}
	tidy, err := parseStandaloneExpr(text)
	if err != nil {
		return rewriteNeutralElements(e)
	}
	return tidy
}

func ztUnsupported(e ast.Expr, n string) error {
	return fmt.Errorf("no Z-transform rule for %s: the supported sequences are sums of products of powers of %s, exponentials c^%s, and sin and cos of a multiple of %s",
		ast.Format(e), n, n, n)
}

// ztExpand writes e as a sum of ztTerms.
func ztExpand(e ast.Expr, n string) ([]ztTerm, error) {
	if !containsVariable(e, n) {
		return []ztTerm{{coeff: e}}, nil
	}
	switch v := e.(type) {
	case *ast.Symbol:
		return []ztTerm{{coeff: ztInt(1), deg: 1}}, nil
	case *ast.UnaryExpr:
		terms, err := ztExpand(v.Expr, n)
		if err != nil || v.Op != ast.UnaryMinus {
			return terms, err
		}
		return ztScale(terms, ztInt(-1)), nil
	case *ast.BinaryExpr:
		switch v.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, err := ztExpand(v.Left, n)
			if err != nil {
				return nil, err
			}
			right, err := ztExpand(v.Right, n)
			if err != nil {
				return nil, err
			}
			if v.Op == ast.BinarySub {
				right = ztScale(right, ztInt(-1))
			}
			return append(left, right...), nil
		case ast.BinaryMul:
			left, err := ztExpand(v.Left, n)
			if err != nil {
				return nil, err
			}
			right, err := ztExpand(v.Right, n)
			if err != nil {
				return nil, err
			}
			return ztProduct(left, right)
		case ast.BinaryDiv:
			left, err := ztExpand(v.Left, n)
			if err != nil {
				return nil, err
			}
			inv, err := ztReciprocal(v.Right, n)
			if err != nil {
				return nil, err
			}
			return ztProduct(left, []ztTerm{inv})
		case ast.BinaryPow:
			return ztExpandPower(v, n)
		}
	case *ast.CallExpr:
		if len(v.Args) != 1 || v.Callee == nil {
			return nil, ztUnsupported(e, n)
		}
		p, q, ok := affineInSymbol(v.Args[0], n)
		if !ok {
			return nil, ztUnsupported(e, n)
		}
		p, q = ztTidy(p), ztTidy(q)
		phase := !ztIsZeroLiteral(q)
		half := ast.NewNumberLiteral(big.NewRat(1, 2))
		switch v.Callee.Name {
		case "exp":
			// exp(p n + q) = exp(q) * exp(p)^n
			if !phase {
				return []ztTerm{{coeff: ztInt(1), base: ztCall("exp", p)}}, nil
			}
			return []ztTerm{{coeff: ztCall("exp", q), base: ztCall("exp", p)}}, nil
		case "sin":
			// sin(p n + q) = sin(p n) cos(q) + cos(p n) sin(q)
			if !phase {
				return []ztTerm{{coeff: ztInt(1), trig: ztSin, freq: p}}, nil
			}
			return []ztTerm{
				{coeff: ztCall("cos", q), trig: ztSin, freq: p},
				{coeff: ztCall("sin", q), trig: ztCos, freq: p},
			}, nil
		case "cos":
			// cos(p n + q) = cos(p n) cos(q) - sin(p n) sin(q)
			if !phase {
				return []ztTerm{{coeff: ztInt(1), trig: ztCos, freq: p}}, nil
			}
			return []ztTerm{
				{coeff: ztCall("cos", q), trig: ztCos, freq: p},
				{coeff: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ztCall("sin", q)}, trig: ztSin, freq: p},
			}, nil
		case "sinh", "cosh":
			// (exp(p n + q) +- exp(-(p n + q))) / 2
			neg := func(x ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: x} }
			first, second := ast.Expr(half), ast.Expr(half)
			if phase {
				first = ztBin(ast.BinaryMul, half, ztCall("exp", q))
				second = ztBin(ast.BinaryMul, half, ztCall("exp", neg(q)))
			}
			if v.Callee.Name == "sinh" {
				second = neg(second)
			}
			return []ztTerm{
				{coeff: first, base: ztCall("exp", p)},
				{coeff: second, base: ztCall("exp", ztTidy(neg(p)))},
			}, nil
		}
	}
	return nil, ztUnsupported(e, n)
}

func ztExpandPower(v *ast.BinaryExpr, n string) ([]ztTerm, error) {
	baseHasN, expHasN := containsVariable(v.Left, n), containsVariable(v.Right, n)
	if baseHasN && !expHasN {
		// (sum of terms)^k for an integer k: repeated multiplication, of the reciprocal if k < 0.
		lit, ok := v.Right.(*ast.NumberLiteral)
		if u, isUnary := v.Right.(*ast.UnaryExpr); !ok && isUnary && u.Op == ast.UnaryMinus {
			if inner, isLit := u.Expr.(*ast.NumberLiteral); isLit {
				lit, ok = ast.NewNumberLiteral(new(big.Rat).Neg(inner.Value)), true
			}
		}
		if !ok || !lit.Value.IsInt() || !lit.Value.Num().IsInt64() {
			return nil, ztUnsupported(v, n)
		}
		k := lit.Value.Num().Int64()
		var factor []ztTerm
		var err error
		if k < 0 {
			var inv ztTerm
			if inv, err = ztReciprocal(v.Left, n); err == nil {
				factor, k = []ztTerm{inv}, -k
			}
		} else {
			factor, err = ztExpand(v.Left, n)
		}
		if err != nil {
			return nil, err
		}
		if k > 64 {
			return nil, fmt.Errorf("the power %d of an expression in %s is too large to expand", k, n)
		}
		result := []ztTerm{{coeff: ztInt(1)}}
		for i := int64(0); i < k; i++ {
			if result, err = ztProduct(result, factor); err != nil {
				return nil, err
			}
		}
		return result, nil
	}
	if !baseHasN && expHasN {
		// base^(p n + q) = base^q * (base^p)^n, exact for an integer n.
		p, q, ok := affineInSymbol(v.Right, n)
		if !ok {
			return nil, ztUnsupported(v, n)
		}
		p, q = ztTidy(p), ztTidy(q)
		return []ztTerm{{
			coeff: ztBin(ast.BinaryPow, v.Left, q),
			base:  ztBin(ast.BinaryPow, v.Left, p),
		}}, nil
	}
	return nil, ztUnsupported(v, n)
}

// ztReciprocal returns 1/e as one term: e must be a single term without a power of n and
// without sin or cos, that is coeff * base^n.
func ztReciprocal(e ast.Expr, n string) (ztTerm, error) {
	if !containsVariable(e, n) {
		return ztTerm{coeff: ztBin(ast.BinaryDiv, ztInt(1), e)}, nil
	}
	terms, err := ztExpand(e, n)
	if err != nil {
		return ztTerm{}, err
	}
	if len(terms) != 1 || terms[0].deg != 0 || terms[0].trig != ztNone {
		return ztTerm{}, fmt.Errorf("no Z-transform rule for a division by %s", ast.Format(e))
	}
	t := terms[0]
	inv := ztTerm{coeff: ztBin(ast.BinaryDiv, ztInt(1), t.coeff)}
	if t.base != nil {
		inv.base = ztBin(ast.BinaryDiv, ztInt(1), t.base)
	}
	return inv, nil
}

func ztScale(terms []ztTerm, c ast.Expr) []ztTerm {
	out := make([]ztTerm, len(terms))
	for i, t := range terms {
		t.coeff = ztMulExpr(c, t.coeff)
		out[i] = t
	}
	return out
}

func ztProduct(xs, ys []ztTerm) ([]ztTerm, error) {
	out := make([]ztTerm, 0, len(xs)*len(ys))
	for _, x := range xs {
		for _, y := range ys {
			out = append(out, ztMulTerms(x, y)...)
			if len(out) > ztMaxTerms {
				return nil, fmt.Errorf("the expansion has more than %d terms", ztMaxTerms)
			}
		}
	}
	return out, nil
}

// ztMulTerms multiplies two terms; two trigonometric factors become a sum by the product-to-sum
// formulas.
func ztMulTerms(x, y ztTerm) []ztTerm {
	t := ztTerm{coeff: ztMulExpr(x.coeff, y.coeff), deg: x.deg + y.deg, base: ztMulExpr(x.base, y.base)}
	switch {
	case x.trig == ztNone:
		t.trig, t.freq = y.trig, y.freq
		return []ztTerm{t}
	case y.trig == ztNone:
		t.trig, t.freq = x.trig, x.freq
		return []ztTerm{t}
	}
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	sum := ztTidy(ztBin(ast.BinaryAdd, x.freq, y.freq))
	diff := ztTidy(ztBin(ast.BinarySub, x.freq, y.freq))
	make2 := func(kind int, freq ast.Expr, sign int64) ztTerm {
		u := t
		u.coeff = ztMulExpr(ztBin(ast.BinaryMul, ztInt(sign), half), t.coeff)
		u.trig, u.freq = kind, freq
		return u
	}
	switch {
	case x.trig == ztSin && y.trig == ztSin: // (cos(u - v) - cos(u + v)) / 2
		return []ztTerm{make2(ztCos, diff, 1), make2(ztCos, sum, -1)}
	case x.trig == ztCos && y.trig == ztCos: // (cos(u - v) + cos(u + v)) / 2
		return []ztTerm{make2(ztCos, diff, 1), make2(ztCos, sum, 1)}
	case x.trig == ztSin: // sin u cos v = (sin(u + v) + sin(u - v)) / 2
		return []ztTerm{make2(ztSin, sum, 1), make2(ztSin, diff, 1)}
	default: // cos u sin v = (sin(u + v) - sin(u - v)) / 2
		return []ztTerm{make2(ztSin, sum, 1), make2(ztSin, diff, -1)}
	}
}

// ztCollect adds the coefficients of the terms with the same n^deg * base^n * trig(freq n), and
// resolves a zero frequency (cos(0) = 1, sin(0) = 0).
func ztCollect(terms []ztTerm) []ztTerm {
	var order []string
	byKey := map[string]*ztTerm{}
	for _, t := range terms {
		if t.trig != ztNone && ztIsZeroLiteral(t.freq) {
			if t.trig == ztSin {
				continue
			}
			t.trig, t.freq = ztNone, nil
		}
		base, freq := "1", ""
		if t.base != nil {
			base = ast.Format(ztTidy(t.base))
		}
		if t.trig != ztNone {
			freq = ast.Format(t.freq)
		}
		key := fmt.Sprintf("%d|%s|%d|%s", t.deg, base, t.trig, freq)
		if have, ok := byKey[key]; ok {
			have.coeff = ztBin(ast.BinaryAdd, have.coeff, t.coeff)
			continue
		}
		kept := t
		byKey[key] = &kept
		order = append(order, key)
	}
	sort.SliceStable(order, func(i, j int) bool { return byKey[order[i]].deg > byKey[order[j]].deg })
	out := make([]ztTerm, 0, len(order))
	for _, key := range order {
		t := *byKey[key]
		t.coeff = ztTidy(t.coeff)
		if ztIsZeroLiteral(t.coeff) {
			continue
		}
		out = append(out, t)
	}
	return out
}

// ztExpandOr prints s expanded when it is a polynomial expression, and unchanged otherwise.
func ztExpandOr(s string) string {
	if text, _, err := ExpandFlatString(s); err == nil {
		return text
	}
	return s
}

// ztTransformTerm returns coeff * (-z d/dz)^deg applied to the transform of base^n * trig.
func ztTransformTerm(t ztTerm, z string) (string, error) {
	c := "1"
	if t.base != nil {
		c = "(" + ast.Format(ztTidy(t.base)) + ")"
	}
	var num, den string
	switch t.trig {
	case ztNone:
		num, den = z, z+" - "+c
	default:
		b := "(" + ast.Format(t.freq) + ")"
		den = fmt.Sprintf("%s^2 - 2*%s*cos%s*%s + %s^2", z, c, b, z, c)
		if t.trig == ztCos {
			num = fmt.Sprintf("%s*(%s - %s*cos%s)", z, z, c, b)
		} else {
			num = fmt.Sprintf("%s*sin%s*%s", c, b, z)
		}
	}
	num, den = ztExpandOr(num), ztExpandOr(den)
	dDen, err := DiffExprString(den, z)
	if err != nil {
		return "", err
	}
	for m := 1; m <= t.deg; m++ {
		dNum, err := DiffExprString(num, z)
		if err != nil {
			return "", err
		}
		// -z (P' Q - m P Q')
		num = ztExpandOr(fmt.Sprintf("0 - %s*((%s)*(%s) - %d*(%s)*(%s))", z, dNum, den, m, num, dDen))
	}
	out := "(" + num + ")/(" + den + ")"
	if t.deg > 0 {
		out += fmt.Sprintf("^%d", t.deg+1)
	}
	if coeff := ast.Format(t.coeff); coeff != "1" {
		out = "(" + coeff + ")*" + out
	}
	return out, nil
}
