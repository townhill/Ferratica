package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type mobiusDef struct {
	A ast.Expr
	B ast.Expr
	C ast.Expr
	D ast.Expr
}

type mobiusPoint struct {
	Infinity bool
	Value    *complexConstExpr
}

func parseMobiusCoeffExpr(expr string) (ast.Expr, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	return normalizeStandaloneExpr(parsed, "z"), nil
}

func parseMobiusPoint(expr string) (*mobiusPoint, ast.Expr, error) {
	trimmed := strings.TrimSpace(expr)
	switch strings.ToLower(trimmed) {
	case "inf", "infty", "infinity":
		return &mobiusPoint{Infinity: true}, nil, nil
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	cc, err := evalStandaloneComplexSymbolicExpr(parsed)
	if err != nil {
		return nil, nil, err
	}
	return &mobiusPoint{Value: collapseStandaloneComplexConstExpr(cc)}, parsed, nil
}

func parseMobiusDef(aExpr, bExpr, cExpr, dExpr string) (*mobiusDef, error) {
	a, err := parseMobiusCoeffExpr(aExpr)
	if err != nil {
		return nil, err
	}
	b, err := parseMobiusCoeffExpr(bExpr)
	if err != nil {
		return nil, err
	}
	c, err := parseMobiusCoeffExpr(cExpr)
	if err != nil {
		return nil, err
	}
	d, err := parseMobiusCoeffExpr(dExpr)
	if err != nil {
		return nil, err
	}
	m := &mobiusDef{A: a, B: b, C: c, D: d}
	if mobiusExprIsZero(m.detAST()) {
		return nil, fmt.Errorf("mobius requires ad-bc != 0")
	}
	return m, nil
}

func (m *mobiusDef) detAST() ast.Expr {
	return ast.NewSub(
		ast.NewMul(cloneExprAST(m.A), cloneExprAST(m.D)),
		ast.NewMul(cloneExprAST(m.B), cloneExprAST(m.C)),
	)
}

func (m *mobiusDef) applyAST(arg ast.Expr) ast.Expr {
	return ast.NewDiv(
		ast.NewAdd(ast.NewMul(cloneExprAST(m.A), cloneExprAST(arg)), cloneExprAST(m.B)),
		ast.NewAdd(ast.NewMul(cloneExprAST(m.C), cloneExprAST(arg)), cloneExprAST(m.D)),
	)
}

func (m *mobiusDef) inverseAST(arg ast.Expr) ast.Expr {
	return ast.NewDiv(
		ast.NewSub(ast.NewMul(cloneExprAST(m.D), cloneExprAST(arg)), cloneExprAST(m.B)),
		ast.NewAdd(ast.NewMul(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(m.C)}, cloneExprAST(arg)), cloneExprAST(m.A)),
	)
}

func composeMobiusDefs(outer, inner *mobiusDef) *mobiusDef {
	return &mobiusDef{
		A: normalizeStandaloneExpr(ast.NewAdd(ast.NewMul(cloneExprAST(outer.A), cloneExprAST(inner.A)), ast.NewMul(cloneExprAST(outer.B), cloneExprAST(inner.C))), "z"),
		B: normalizeStandaloneExpr(ast.NewAdd(ast.NewMul(cloneExprAST(outer.A), cloneExprAST(inner.B)), ast.NewMul(cloneExprAST(outer.B), cloneExprAST(inner.D))), "z"),
		C: normalizeStandaloneExpr(ast.NewAdd(ast.NewMul(cloneExprAST(outer.C), cloneExprAST(inner.A)), ast.NewMul(cloneExprAST(outer.D), cloneExprAST(inner.C))), "z"),
		D: normalizeStandaloneExpr(ast.NewAdd(ast.NewMul(cloneExprAST(outer.C), cloneExprAST(inner.B)), ast.NewMul(cloneExprAST(outer.D), cloneExprAST(inner.D))), "z"),
	}
}

func mobiusExprIsZero(expr ast.Expr) bool {
	cc, err := evalStandaloneComplexSymbolicExpr(normalizeStandaloneExpr(cloneExprAST(expr), "z"))
	if err != nil {
		return false
	}
	return realExprCanonicalString(cc.Re) == "0" && realExprCanonicalString(cc.Im) == "0"
}

func guessStandaloneVariable(exprs ...ast.Expr) string {
	used := make(map[string]bool)
	for _, expr := range exprs {
		collectSymbolNames(expr, used)
	}
	delete(used, "pi")
	delete(used, "e")
	delete(used, "i")
	delete(used, "inf")
	delete(used, "infty")
	delete(used, "infinity")
	if len(used) == 0 {
		return "z"
	}
	names := make([]string, 0, len(used))
	for name := range used {
		names = append(names, name)
	}
	sort.Strings(names)
	return names[0]
}

func mobiusFormatExpr(expr ast.Expr, fallback string) string {
	varName := fallback
	if varName == "" {
		varName = guessStandaloneVariable(expr)
	}
	return simplifyStandaloneFormattedExpr(expr, varName)
}

func mobiusCIsZero(m *mobiusDef) bool {
	return mobiusExprIsZero(m.C)
}

func mobiusApplyAtInfinity(m *mobiusDef) (string, error) {
	if mobiusCIsZero(m) {
		return "inf", nil
	}
	return mobiusFormatExpr(ast.NewDiv(cloneExprAST(m.A), cloneExprAST(m.C)), guessStandaloneVariable(m.A, m.C)), nil
}

func mobiusInverseAtInfinity(m *mobiusDef) (string, error) {
	if mobiusExprIsZero(m.C) {
		return "inf", nil
	}
	return mobiusFormatExpr(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(m.D)}, cloneExprAST(m.C)), guessStandaloneVariable(m.C, m.D)), nil
}

func mobiusApplyAtFinitePoint(m *mobiusDef, point ast.Expr, variable string) (string, error) {
	num := normalizeStandaloneExpr(substituteSymbolAST(ast.NewAdd(ast.NewMul(cloneExprAST(m.A), ast.NewVariable(variable)), cloneExprAST(m.B)), variable, point), variable)
	den := normalizeStandaloneExpr(substituteSymbolAST(ast.NewAdd(ast.NewMul(cloneExprAST(m.C), ast.NewVariable(variable)), cloneExprAST(m.D)), variable, point), variable)
	denCC, err := evalStandaloneComplexConstExpr(den)
	if err != nil {
		return "", err
	}
	denCC = collapseStandaloneComplexConstExpr(denCC)
	if realExprCanonicalString(denCC.Re) == "0" && realExprCanonicalString(denCC.Im) == "0" {
		return "inf", nil
	}
	numCC, err := evalStandaloneComplexConstExpr(num)
	if err != nil {
		return "", err
	}
	numCC = collapseStandaloneComplexConstExpr(numCC)
	quotient, err := complexDiv(numCC, denCC)
	if err != nil {
		return "", err
	}
	return formatStandaloneComplexExpr(collapseStandaloneComplexConstExpr(quotient)), nil
}

func MobiusString(aExpr, bExpr, cExpr, dExpr, expr string) (string, error) {
	m, err := parseMobiusDef(aExpr, bExpr, cExpr, dExpr)
	if err != nil {
		return "", err
	}
	trimmed := strings.TrimSpace(expr)
	switch strings.ToLower(trimmed) {
	case "inf", "infty", "infinity":
		return mobiusApplyAtInfinity(m)
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	if _, err := evalStandaloneComplexConstExpr(parsed); err == nil {
		if out, perr := mobiusApplyAtFinitePoint(m, parsed, "z"); perr == nil {
			return out, nil
		}
	}
	return mobiusFormatExpr(m.applyAST(parsed), guessStandaloneVariable(parsed, m.A, m.B, m.C, m.D)), nil
}

func MobiusInverseString(aExpr, bExpr, cExpr, dExpr, expr string) (string, error) {
	m, err := parseMobiusDef(aExpr, bExpr, cExpr, dExpr)
	if err != nil {
		return "", err
	}
	trimmed := strings.TrimSpace(expr)
	switch strings.ToLower(trimmed) {
	case "inf", "infty", "infinity":
		return mobiusInverseAtInfinity(m)
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	parsed = normalizeStandaloneExpr(parsed, "z")
	if _, err := evalStandaloneComplexConstExpr(parsed); err == nil {
		inverse := &mobiusDef{
			A: cloneExprAST(m.D),
			B: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(m.B)},
			C: &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(m.C)},
			D: cloneExprAST(m.A),
		}
		if out, perr := mobiusApplyAtFinitePoint(inverse, parsed, "z"); perr == nil {
			return out, nil
		}
	}
	return mobiusFormatExpr(m.inverseAST(parsed), guessStandaloneVariable(parsed, m.A, m.B, m.C, m.D)), nil
}

func MobiusComposeString(a1, b1, c1, d1, a2, b2, c2, d2, expr string) (string, error) {
	outer, err := parseMobiusDef(a1, b1, c1, d1)
	if err != nil {
		return "", err
	}
	inner, err := parseMobiusDef(a2, b2, c2, d2)
	if err != nil {
		return "", err
	}
	composed := composeMobiusDefs(outer, inner)
	out, err := MobiusString(
		ast.Format(composed.A),
		ast.Format(composed.B),
		ast.Format(composed.C),
		ast.Format(composed.D),
		expr,
	)
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"A = " + mobiusFormatExpr(composed.A, guessStandaloneVariable(composed.A)),
		"B = " + mobiusFormatExpr(composed.B, guessStandaloneVariable(composed.B)),
		"C = " + mobiusFormatExpr(composed.C, guessStandaloneVariable(composed.C)),
		"D = " + mobiusFormatExpr(composed.D, guessStandaloneVariable(composed.D)),
		"mobius = " + out,
	}, "\n"), nil
}

func CrossRatioString(z1Expr, z2Expr, z3Expr, z4Expr string) (string, error) {
	z1, z1AST, err := parseMobiusPoint(z1Expr)
	if err != nil {
		return "", err
	}
	z2, z2AST, err := parseMobiusPoint(z2Expr)
	if err != nil {
		return "", err
	}
	z3, z3AST, err := parseMobiusPoint(z3Expr)
	if err != nil {
		return "", err
	}
	z4, z4AST, err := parseMobiusPoint(z4Expr)
	if err != nil {
		return "", err
	}
	if z1.Infinity && z2.Infinity || z1.Infinity && z3.Infinity || z1.Infinity && z4.Infinity ||
		z2.Infinity && z3.Infinity || z2.Infinity && z4.Infinity || z3.Infinity && z4.Infinity {
		return "", fmt.Errorf("cross_ratio requires at most one point at infinity")
	}
	var expr ast.Expr
	switch {
	case z1.Infinity:
		expr = ast.NewDiv(ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z4AST)), ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z3AST)))
	case z2.Infinity:
		expr = ast.NewDiv(ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z3AST)), ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z4AST)))
	case z3.Infinity:
		expr = ast.NewDiv(ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z4AST)), ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z4AST)))
	case z4.Infinity:
		expr = ast.NewDiv(ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z3AST)), ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z3AST)))
	default:
		expr = ast.NewDiv(
			ast.NewMul(ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z3AST)), ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z4AST))),
			ast.NewMul(ast.NewSub(cloneExprAST(z1AST), cloneExprAST(z4AST)), ast.NewSub(cloneExprAST(z2AST), cloneExprAST(z3AST))),
		)
	}
	return mobiusFormatExpr(expr, guessStandaloneVariable(expr)), nil
}

func mobiusStandardTripleMap(p1, p2, p3 *mobiusPoint, p1AST, p2AST, p3AST, u ast.Expr) ast.Expr {
	switch {
	case p1.Infinity:
		return ast.NewDiv(ast.NewSub(cloneExprAST(p2AST), cloneExprAST(p3AST)), ast.NewSub(cloneExprAST(u), cloneExprAST(p3AST)))
	case p2.Infinity:
		return ast.NewDiv(ast.NewSub(cloneExprAST(u), cloneExprAST(p1AST)), ast.NewSub(cloneExprAST(u), cloneExprAST(p3AST)))
	case p3.Infinity:
		return ast.NewDiv(ast.NewSub(cloneExprAST(u), cloneExprAST(p1AST)), ast.NewSub(cloneExprAST(p2AST), cloneExprAST(p1AST)))
	default:
		return ast.NewDiv(
			ast.NewMul(ast.NewSub(cloneExprAST(u), cloneExprAST(p1AST)), ast.NewSub(cloneExprAST(p2AST), cloneExprAST(p3AST))),
			ast.NewMul(ast.NewSub(cloneExprAST(u), cloneExprAST(p3AST)), ast.NewSub(cloneExprAST(p2AST), cloneExprAST(p1AST))),
		)
	}
}

func mobiusStandardTripleInverse(w1, w2, w3 *mobiusPoint, w1AST, w2AST, w3AST, lambda ast.Expr) ast.Expr {
	switch {
	case w1.Infinity:
		return ast.NewAdd(cloneExprAST(w3AST), ast.NewDiv(ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w3AST)), cloneExprAST(lambda)))
	case w2.Infinity:
		return ast.NewDiv(
			ast.NewSub(ast.NewMul(cloneExprAST(lambda), cloneExprAST(w3AST)), cloneExprAST(w1AST)),
			ast.NewSub(cloneExprAST(lambda), ast.NewNumberLiteral(big.NewRat(1, 1))),
		)
	case w3.Infinity:
		return ast.NewAdd(cloneExprAST(w1AST), ast.NewMul(cloneExprAST(lambda), ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w1AST))))
	default:
		return ast.NewDiv(
			ast.NewSub(
				ast.NewMul(ast.NewMul(cloneExprAST(lambda), cloneExprAST(w3AST)), ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w1AST))),
				ast.NewMul(cloneExprAST(w1AST), ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w3AST))),
			),
			ast.NewSub(
				ast.NewMul(cloneExprAST(lambda), ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w1AST))),
				ast.NewSub(cloneExprAST(w2AST), cloneExprAST(w3AST)),
			),
		)
	}
}

func MobiusFromPointsString(z1Expr, z2Expr, z3Expr, w1Expr, w2Expr, w3Expr, expr string) (string, error) {
	z1, z1AST, err := parseMobiusPoint(z1Expr)
	if err != nil {
		return "", err
	}
	z2, z2AST, err := parseMobiusPoint(z2Expr)
	if err != nil {
		return "", err
	}
	z3, z3AST, err := parseMobiusPoint(z3Expr)
	if err != nil {
		return "", err
	}
	w1, w1AST, err := parseMobiusPoint(w1Expr)
	if err != nil {
		return "", err
	}
	w2, w2AST, err := parseMobiusPoint(w2Expr)
	if err != nil {
		return "", err
	}
	w3, w3AST, err := parseMobiusPoint(w3Expr)
	if err != nil {
		return "", err
	}
	u, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	u = normalizeStandaloneExpr(u, "z")
	lambda := mobiusStandardTripleMap(z1, z2, z3, z1AST, z2AST, z3AST, u)
	image := mobiusStandardTripleInverse(w1, w2, w3, w1AST, w2AST, w3AST, lambda)
	return mobiusFormatExpr(image, guessStandaloneVariable(u, lambda)), nil
}

func lineDeterminant(p1, p2, p3 *complexConstExpr) ast.Expr {
	x1, y1 := cloneExprAST(p1.Re), cloneExprAST(p1.Im)
	x2, y2 := cloneExprAST(p2.Re), cloneExprAST(p2.Im)
	x3, y3 := cloneExprAST(p3.Re), cloneExprAST(p3.Im)
	return collapseStandaloneRealConstantAST(normalizeStandaloneExpr(
		ast.NewAdd(
			ast.NewAdd(
				ast.NewMul(x1, ast.NewSub(y2, y3)),
				ast.NewMul(x2, ast.NewSub(y3, y1)),
			),
			ast.NewMul(x3, ast.NewSub(y1, y2)),
		),
		"z",
	))
}

func circleFromThreePoints(p1, p2, p3 *complexConstExpr) (*complexConstExpr, ast.Expr, error) {
	d := collapseStandaloneRealConstantAST(ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), lineDeterminant(p1, p2, p3)))
	if realExprCanonicalString(d) == "0" {
		return nil, nil, fmt.Errorf("points are collinear")
	}
	x1, y1 := cloneExprAST(p1.Re), cloneExprAST(p1.Im)
	x2, y2 := cloneExprAST(p2.Re), cloneExprAST(p2.Im)
	x3, y3 := cloneExprAST(p3.Re), cloneExprAST(p3.Im)
	s1 := ast.NewAdd(squareStandaloneExpr(x1), squareStandaloneExpr(y1))
	s2 := ast.NewAdd(squareStandaloneExpr(x2), squareStandaloneExpr(y2))
	s3 := ast.NewAdd(squareStandaloneExpr(x3), squareStandaloneExpr(y3))
	ux := collapseStandaloneRealConstantAST(ast.NewDiv(
		ast.NewAdd(
			ast.NewAdd(
				ast.NewMul(s1, ast.NewSub(y2, y3)),
				ast.NewMul(s2, ast.NewSub(y3, y1)),
			),
			ast.NewMul(s3, ast.NewSub(y1, y2)),
		),
		cloneExprAST(d),
	))
	uy := collapseStandaloneRealConstantAST(ast.NewDiv(
		ast.NewAdd(
			ast.NewAdd(
				ast.NewMul(s1, ast.NewSub(x3, x2)),
				ast.NewMul(s2, ast.NewSub(x1, x3)),
			),
			ast.NewMul(s3, ast.NewSub(x2, x1)),
		),
		cloneExprAST(d),
	))
	center := collapseStandaloneComplexConstExpr(&complexConstExpr{Re: ux, Im: uy})
	radius := collapseStandaloneRealConstantAST(ast.NewCall("sqrt", ast.NewAdd(
		squareStandaloneExpr(ast.NewSub(cloneExprAST(center.Re), cloneExprAST(p1.Re))),
		squareStandaloneExpr(ast.NewSub(cloneExprAST(center.Im), cloneExprAST(p1.Im))),
	)))
	return center, radius, nil
}

func mobiusApplyPoint(m *mobiusDef, point *mobiusPoint) (*mobiusPoint, error) {
	if point.Infinity {
		if mobiusCIsZero(m) {
			return &mobiusPoint{Infinity: true}, nil
		}
		text := mobiusFormatExpr(ast.NewDiv(cloneExprAST(m.A), cloneExprAST(m.C)), guessStandaloneVariable(m.A, m.C))
		cc, err := parseStandaloneComplexConst(text)
		if err != nil {
			return nil, err
		}
		return &mobiusPoint{Value: collapseStandaloneComplexConstExpr(cc)}, nil
	}
	text, err := mobiusApplyAtFinitePoint(m, complexExprToAST(point.Value), "z")
	if err != nil {
		return nil, err
	}
	switch strings.TrimSpace(text) {
	case "inf":
		return &mobiusPoint{Infinity: true}, nil
	default:
		cc, err := parseStandaloneComplexConst(text)
		if err != nil {
			return nil, err
		}
		return &mobiusPoint{Value: collapseStandaloneComplexConstExpr(cc)}, nil
	}
}

func formatRealCoeffTerm(coeff ast.Expr, variable string) string {
	text := simplifyRealStandaloneExpr(coeff)
	switch realExprCanonicalString(coeff) {
	case "1":
		return variable
	case "-1":
		return "-" + variable
	default:
		if strings.ContainsAny(text, "+-") && !(strings.HasPrefix(text, "-") && !strings.Contains(text[1:], "-")) {
			return "(" + text + ")*" + variable
		}
		return text + "*" + variable
	}
}

func normalizeLineCoefficients(a, b, c ast.Expr) (ast.Expr, ast.Expr, ast.Expr) {
	lead := a
	if realExprCanonicalString(lead) == "0" {
		lead = b
	}
	if realExprCanonicalString(lead) == "0" {
		lead = c
	}
	sign, err := realExprSign(lead)
	if err == nil && sign < 0 {
		a = collapseStandaloneRealConstantAST(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(a)})
		b = collapseStandaloneRealConstantAST(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(b)})
		c = collapseStandaloneRealConstantAST(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(c)})
		lead = collapseStandaloneRealConstantAST(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(lead)})
	}
	if rat, ok := evalNumericRat(lead); ok && rat != nil && rat.Sign() != 0 {
		scale := new(big.Rat).Inv(rat)
		factor := ast.NewNumberLiteral(scale)
		a = collapseStandaloneRealConstantAST(ast.NewMul(cloneExprAST(a), cloneExprAST(factor)))
		b = collapseStandaloneRealConstantAST(ast.NewMul(cloneExprAST(b), cloneExprAST(factor)))
		c = collapseStandaloneRealConstantAST(ast.NewMul(cloneExprAST(c), factor))
	}
	return a, b, c
}

func formatLineEquation(a, b, c ast.Expr) string {
	a, b, c = normalizeLineCoefficients(
		collapseStandaloneRealConstantAST(a),
		collapseStandaloneRealConstantAST(b),
		collapseStandaloneRealConstantAST(c),
	)
	parts := make([]string, 0, 3)
	appendTerm := func(coeff ast.Expr, variable string) {
		if realExprCanonicalString(coeff) == "0" {
			return
		}
		term := formatRealCoeffTerm(coeff, variable)
		if len(parts) == 0 {
			parts = append(parts, term)
			return
		}
		if strings.HasPrefix(term, "-") {
			parts = append(parts, "- "+strings.TrimPrefix(term, "-"))
		} else {
			parts = append(parts, "+ "+term)
		}
	}
	appendConst := func(coeff ast.Expr) {
		if realExprCanonicalString(coeff) == "0" {
			return
		}
		text := simplifyRealStandaloneExpr(coeff)
		if len(parts) == 0 {
			parts = append(parts, text)
			return
		}
		if sign, err := realExprSign(coeff); err == nil && sign < 0 {
			parts = append(parts, "- "+simplifyRealStandaloneExpr(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(coeff)}))
		} else {
			parts = append(parts, "+ "+text)
		}
	}
	appendTerm(a, "x")
	appendTerm(b, "y")
	appendConst(c)
	if len(parts) == 0 {
		return "0 = 0"
	}
	return strings.Join(parts, " ") + " = 0"
}

func lineFromTwoPoints(p1, p2 *complexConstExpr) (ast.Expr, ast.Expr, ast.Expr) {
	a := collapseStandaloneRealConstantAST(ast.NewSub(cloneExprAST(p1.Im), cloneExprAST(p2.Im)))
	b := collapseStandaloneRealConstantAST(ast.NewSub(cloneExprAST(p2.Re), cloneExprAST(p1.Re)))
	c := collapseStandaloneRealConstantAST(ast.NewSub(ast.NewMul(cloneExprAST(p1.Re), cloneExprAST(p2.Im)), ast.NewMul(cloneExprAST(p2.Re), cloneExprAST(p1.Im))))
	return a, b, c
}

func generalizedCircleImageSummary(points ...*mobiusPoint) (string, error) {
	finite := make([]*complexConstExpr, 0, 3)
	hasInfinity := false
	for _, p := range points {
		if p == nil {
			continue
		}
		if p.Infinity {
			hasInfinity = true
			continue
		}
		finite = append(finite, p.Value)
	}
	if len(finite) < 2 {
		return "", fmt.Errorf("insufficient image data")
	}
	if hasInfinity || (len(finite) == 3 && realExprCanonicalString(lineDeterminant(finite[0], finite[1], finite[2])) == "0") {
		a, b, c := lineFromTwoPoints(finite[0], finite[1])
		return strings.Join([]string{
			"type = line",
			"w = x + i*y",
			"equation = " + formatLineEquation(a, b, c),
		}, "\n"), nil
	}
	center, radius, err := circleFromThreePoints(finite[0], finite[1], finite[2])
	if err != nil {
		return "", err
	}
	centerText := formatStandaloneComplexExpr(center)
	radiusText := simplifyRealStandaloneExpr(radius)
	return strings.Join([]string{
		"type = circle",
		"center = " + centerText,
		"radius = " + radiusText,
		"equation = |w-(" + centerText + ")| = " + radiusText,
	}, "\n"), nil
}

func CircleImageString(aExpr, bExpr, cExpr, dExpr, centerExpr, radiusExpr string) (string, error) {
	m, err := parseMobiusDef(aExpr, bExpr, cExpr, dExpr)
	if err != nil {
		return "", err
	}
	center, _, err := parseMobiusPoint(centerExpr)
	if err != nil {
		return "", err
	}
	if center.Infinity {
		return "", fmt.Errorf("circle_image requires a finite centre")
	}
	radiusAST, err := parseMobiusCoeffExpr(radiusExpr)
	if err != nil {
		return "", err
	}
	radiusCC, err := evalStandaloneComplexConstExpr(radiusAST)
	if err != nil {
		return "", err
	}
	radiusCC = collapseStandaloneComplexConstExpr(radiusCC)
	if realExprCanonicalString(radiusCC.Im) != "0" {
		return "", fmt.Errorf("circle_image requires a real radius")
	}
	radiusSign, err := realExprSign(radiusCC.Re)
	if err != nil {
		return "", err
	}
	if radiusSign <= 0 {
		return "", fmt.Errorf("circle_image requires a positive radius")
	}
	centerAST := complexExprToAST(center.Value)
	samples := []ast.Expr{
		ast.NewAdd(cloneExprAST(centerAST), cloneExprAST(radiusCC.Re)),
		ast.NewAdd(cloneExprAST(centerAST), ast.NewMul(cloneExprAST(radiusCC.Re), &ast.Symbol{Name: "i"})),
		ast.NewSub(cloneExprAST(centerAST), cloneExprAST(radiusCC.Re)),
	}
	images := make([]*mobiusPoint, 0, len(samples))
	for _, sample := range samples {
		p, err := mobiusApplyPoint(m, &mobiusPoint{Value: collapseStandaloneComplexConstExpr(mustEvalComplexConst(sample))})
		if err != nil {
			return "", err
		}
		images = append(images, p)
	}
	return generalizedCircleImageSummary(images...)
}

func mustEvalComplexConst(expr ast.Expr) *complexConstExpr {
	cc, err := evalStandaloneComplexConstExpr(normalizeStandaloneExpr(cloneExprAST(expr), "z"))
	if err != nil {
		return &complexConstExpr{Re: cloneExprAST(expr), Im: zeroExprAST()}
	}
	return collapseStandaloneComplexConstExpr(cc)
}

func LineImageString(aExpr, bExpr, cExpr, dExpr, alphaExpr, betaExpr string) (string, error) {
	m, err := parseMobiusDef(aExpr, bExpr, cExpr, dExpr)
	if err != nil {
		return "", err
	}
	alpha, _, err := parseMobiusPoint(alphaExpr)
	if err != nil {
		return "", err
	}
	beta, _, err := parseMobiusPoint(betaExpr)
	if err != nil {
		return "", err
	}
	if alpha.Infinity || beta.Infinity {
		return "", fmt.Errorf("line_image requires finite sample points on the source line")
	}
	images := make([]*mobiusPoint, 0, 3)
	for _, point := range []*mobiusPoint{alpha, beta, &mobiusPoint{Infinity: true}} {
		img, err := mobiusApplyPoint(m, point)
		if err != nil {
			return "", err
		}
		images = append(images, img)
	}
	return generalizedCircleImageSummary(images...)
}

func MobiusFixedPointsString(aExpr, bExpr, cExpr, dExpr string) (string, error) {
	m, err := parseMobiusDef(aExpr, bExpr, cExpr, dExpr)
	if err != nil {
		return "", err
	}
	adiff := normalizeStandaloneExpr(ast.NewSub(cloneExprAST(m.A), cloneExprAST(m.D)), "z")
	cZero := mobiusCIsZero(m)
	bZero := mobiusExprIsZero(m.B)
	adiffZero := mobiusExprIsZero(adiff)
	switch {
	case cZero && bZero && adiffZero:
		return "all points of Ĉ are fixed", nil
	case cZero && adiffZero:
		return "fixed_points = [inf]", nil
	case cZero:
		finite := mobiusFormatExpr(ast.NewDiv(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(m.B)}, cloneExprAST(adiff)), guessStandaloneVariable(m.A, m.B, m.D))
		return "fixed_points = [" + finite + ", inf]", nil
	default:
		discriminant := normalizeStandaloneExpr(ast.NewAdd(squareStandaloneExpr(ast.NewSub(cloneExprAST(m.D), cloneExprAST(m.A))), ast.NewMul(ast.NewNumberLiteral(big.NewRat(4, 1)), ast.NewMul(cloneExprAST(m.B), cloneExprAST(m.C)))), "z")
		sqrtDisc := ast.NewCall("sqrt", cloneExprAST(discriminant))
		twoC := ast.NewMul(ast.NewNumberLiteral(big.NewRat(2, 1)), cloneExprAST(m.C))
		root1 := mobiusFormatExpr(ast.NewDiv(ast.NewAdd(cloneExprAST(adiff), cloneExprAST(sqrtDisc)), cloneExprAST(twoC)), guessStandaloneVariable(discriminant, m.C))
		if mobiusExprIsZero(discriminant) {
			return "fixed_points = [" + root1 + "]", nil
		}
		root2 := mobiusFormatExpr(ast.NewDiv(ast.NewSub(cloneExprAST(adiff), cloneExprAST(sqrtDisc)), cloneExprAST(twoC)), guessStandaloneVariable(discriminant, m.C))
		if root1 == root2 {
			return "fixed_points = [" + root1 + "]", nil
		}
		return "fixed_points = [" + root1 + ", " + root2 + "]", nil
	}
}
