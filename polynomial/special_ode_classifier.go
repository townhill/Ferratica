package polynomial

// Exact structural classification of second-order linear ODEs into named special-function
// families (Ferratica-3hnn0).
//
// The classifier works on the coefficient ASTs a2, a1, a0 of a2*y'' + a1*y' + a0*y = 0 that
// dsolve decomposes, never on their printed text. A family matches only when the coefficients
// have the family's exact shape, and every parameter is then read off exactly:
//
//   - x-dependence is decided by containsVariable on the AST (the old matcher looked for the
//     letter "a" in the text, which "tan" contains);
//   - polynomial structure comes from specialODEPolyFromAST (coefficients are x-free ASTs, so
//     parameters stay symbolic);
//   - "equal" and "zero" are decided by the exact multivariate simplifier on x-free text
//     (symbolicIsZero), never by comparing strings;
//   - a decision that needs the sign of a coefficient (Weber's equation) is made only when the
//     coefficient is an exact rational; otherwise the family DECLINES.
//
// Declining is not a verdict: a declined family falls through to the generic dsolve output.
//
// Sources (read from the NIST Handbook, Ch.12/28, and DLMF Ch.15):
//
//   - DLMF 12.2.1: w'' + (a z^2 + b z + c) w = 0; 12.2.2: w'' - (z^2/4 + a) w = 0 with solutions
//     U(a,±z), V(a,±z); 12.2.3: w'' + (z^2/4 - a) w = 0 with solutions W(a,±x);
//     12.2.4/12.2.5: D_nu(z) = U(-1/2-nu, z).
//   - DLMF 28.2.1: w'' + (a - 2q cos 2z) w = 0 (MathieuC, MathieuS); 28.20.1:
//     w'' - (a - 2q cosh 2z) w = 0.
//   - DLMF 15.10.1: z(1-z) w'' + (c - (a+b+1) z) w' - a b w = 0.

import (
	"ferratica/ast"
	"math/big"
	"sort"
	"strings"
)

// specialODEAlg does exact arithmetic on x-free coefficient text over Q(params).
type specialODEAlg struct{ variable string }

// S simplifies an x-free expression. An expression that calls a circular or hyperbolic function
// is only tidied, never run through the simplifier: the package simplifier rewrites
// sin(1) and friends into tan(1/2) towers (the same reason dsolve prints the sum of its
// constant-coefficient parts as is). Zero tests still use the exact simplifier.
func (al specialODEAlg) S(expr string) string {
	if parsed, err := parseStandaloneExpr(expr); err == nil && specialODEHasTrigCall(parsed) {
		return ast.Format(specialODEPrettyAST(rewriteNeutralElements(parsed)))
	}
	return dsolveClean(expr, al.variable)
}

func specialODEHasTrigCall(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return specialODEHasTrigCall(n.Expr)
	case *ast.BinaryExpr:
		return specialODEHasTrigCall(n.Left) || specialODEHasTrigCall(n.Right)
	case *ast.CallExpr:
		if n.Callee == nil {
			return false
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch":
			return true
		}
		for _, a := range n.Args {
			if specialODEHasTrigCall(a) {
				return true
			}
		}
	}
	return false
}

// Zero reports whether an x-free expression is identically zero (exact simplifier verdict).
func (al specialODEAlg) Zero(expr string) bool { return symbolicIsZero(expr) }

// ---------------------------------------------------------------------------------------
// Text helpers
// ---------------------------------------------------------------------------------------

// specialODEHasTopLevelSign reports whether s has a binary + or - outside all brackets (a
// sign directly after an operator, a comma or an opening bracket is unary).
func specialODEHasTopLevelSign(s string) bool {
	depth := 0
	prev := byte(0) // previous non-space byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == ' ' {
			continue
		}
		switch c {
		case '(':
			depth++
		case ')':
			depth--
		case '+', '-':
			if depth == 0 && prev != 0 && !strings.ContainsRune("(*/^+-,", rune(prev)) {
				return true
			}
		}
		prev = c
	}
	return false
}

// specialODEIsAtomText reports whether s is a single token that needs no brackets as a factor.
func specialODEIsAtomText(s string) bool {
	s = strings.TrimSpace(s)
	if s == "" || s[0] == '-' || s[0] == '+' {
		return false
	}
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
		case '+', '-', '*', '/', '^', ' ':
			if depth == 0 {
				return false
			}
		}
	}
	return true
}

func specialODEWrap(s string) string {
	if specialODEIsAtomText(s) {
		return s
	}
	return "(" + s + ")"
}

// specialODEAddText returns "base + term" with the sign of term folded into the operator.
func specialODEAddText(base, term string) string {
	term = strings.TrimSpace(term)
	switch {
	case term == "" || term == "0":
		return base
	case base == "" || base == "0":
		return term
	case strings.HasPrefix(term, "-") && !specialODEHasTopLevelSign(term[1:]):
		return base + " - " + term[1:]
	case !specialODEHasTopLevelSign(term):
		return base + " + " + term
	default:
		return base + " + (" + term + ")"
	}
}

func specialODENegText(s string) string {
	s = strings.TrimSpace(s)
	switch {
	case s == "" || s == "0":
		return "0"
	case strings.HasPrefix(s, "-") && !specialODEHasTopLevelSign(s[1:]):
		return s[1:]
	case !specialODEHasTopLevelSign(s) && !strings.HasPrefix(s, "-"):
		return "-" + s
	default:
		return "-(" + s + ")"
	}
}

// specialODERat reads an exact rational from x-free text.
func specialODERat(text string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, false
	}
	return specialODENumber(parsed)
}

// specialODEExtractPowers writes t = root^k * rem by trial division (root^k is the part with
// all prime factors below 2^16 that appear k or more times). It is exact for any rem; only
// the amount of simplification depends on the trial bound.
func specialODEExtractPowers(t *big.Int, k int) (root, rem *big.Int) {
	root = big.NewInt(1)
	rem = new(big.Int).Set(t)
	if rem.Sign() <= 0 {
		return root, rem
	}
	pk := new(big.Int)
	for p := int64(2); p <= 1<<16; p++ {
		bp := big.NewInt(p)
		pk.Exp(bp, big.NewInt(int64(k)), nil)
		if pk.Cmp(rem) > 0 {
			break
		}
		for {
			q, r := new(big.Int).QuoRem(rem, pk, new(big.Int))
			if r.Sign() != 0 {
				break
			}
			rem = q
			root.Mul(root, bp)
		}
	}
	return root, rem
}

// specialODERootSplit writes the positive rational r^(1/k) (k = 2 or 4) as f * m^(1/k) with f
// rational and m a positive integer (m = 1 when the root is rational).
func specialODERootSplit(r *big.Rat, k int) (*big.Rat, *big.Int) {
	n := new(big.Int).Set(r.Num())
	d := new(big.Int).Set(r.Denom())
	// r^(1/k) = (n d^(k-1))^(1/k) / d
	t := new(big.Int).Mul(n, new(big.Int).Exp(d, big.NewInt(int64(k-1)), nil))
	root, rem := specialODEExtractPowers(t, k)
	return new(big.Rat).SetFrac(root, d), rem
}

// specialODEWrapFactor brackets s when it is a sum or starts with a minus sign, so that it can
// be used as a multiplicative factor (quotients and products need no brackets).
func specialODEWrapFactor(s string) string {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "-") || specialODEHasTopLevelSign(s) {
		return "(" + s + ")"
	}
	return s
}

// specialODEFourthRootText prints f * m^(1/4) (f rational, m a positive integer), using
// sqrt(s) when m = s^2.
func specialODEFourthRootText(f *big.Rat, m *big.Int) string {
	one := big.NewInt(1)
	if m.Cmp(one) == 0 {
		if f.Cmp(big.NewRat(1, 1)) == 0 {
			return ""
		}
		return specialODERatText(f)
	}
	root := m.String() + "^(1/4)"
	if s := new(big.Int).Sqrt(m); new(big.Int).Mul(s, s).Cmp(m) == 0 {
		root = "sqrt(" + s.String() + ")"
	}
	if f.Cmp(big.NewRat(1, 1)) == 0 {
		return root
	}
	return specialODEWrap(specialODERatText(f)) + "*" + root
}

// specialODEPrettyAST removes the "+ t*-1" and "t*-1" spellings that the ODE decomposition
// produces, purely cosmetically (a - b instead of a + b*-1).
func specialODEPrettyAST(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: specialODEPrettyAST(n.Expr)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = specialODEPrettyAST(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		l, r := specialODEPrettyAST(n.Left), specialODEPrettyAST(n.Right)
		if n.Op == ast.BinaryMul {
			if v, ok := specialODENumber(r); ok && v.Cmp(big.NewRat(-1, 1)) == 0 {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: l}
			}
			if v, ok := specialODENumber(l); ok && v.Cmp(big.NewRat(-1, 1)) == 0 {
				return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: r}
			}
		}
		if n.Op == ast.BinaryAdd {
			if u, ok := r.(*ast.UnaryExpr); ok && u.Op == ast.UnaryMinus {
				return ast.NewSub(l, u.Expr)
			}
			if v, ok := specialODENumber(r); ok && v.Sign() < 0 {
				return ast.NewSub(l, specialODELit(new(big.Rat).Neg(v)))
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	}
	return e
}

func specialODERatText(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// specialODERatGCD returns the generator of the group generated by the nonzero rationals rs.
func specialODERatGCD(rs []*big.Rat) *big.Rat {
	l := big.NewInt(1)
	for _, r := range rs {
		d := r.Denom()
		g := new(big.Int).GCD(nil, nil, l, d)
		l.Mul(l, new(big.Int).Quo(d, g))
	}
	var g *big.Int
	for _, r := range rs {
		n := new(big.Int).Mul(r.Num(), new(big.Int).Quo(l, r.Denom()))
		n.Abs(n)
		if g == nil {
			g = n
		} else {
			g = new(big.Int).GCD(nil, nil, g, n)
		}
	}
	if g == nil || g.Sign() == 0 {
		return nil
	}
	return new(big.Rat).SetFrac(g, l)
}

// ---------------------------------------------------------------------------------------
// Polynomials in the ODE variable with x-free AST coefficients
// ---------------------------------------------------------------------------------------

// specialODEPoly maps degree -> x-free coefficient AST. A missing degree is zero.
type specialODEPoly map[int]ast.Expr

func specialODELit(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(r) }

// specialODENumber evaluates a purely numeric expression (+, -, *, / and small integer powers
// of rational literals) exactly. It is deliberately bounded: a huge literal power such as
// 2^100000000 must not stall the classifier, so such an expression is "not a number" here.
func specialODENumber(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return nil, false
		}
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		v, ok := specialODENumber(n.Expr)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v, true
		case ast.UnaryMinus:
			return v.Neg(v), true
		}
	case *ast.BinaryExpr:
		l, okL := specialODENumber(n.Left)
		if !okL {
			return nil, false
		}
		r, okR := specialODENumber(n.Right)
		if !okR {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.Add(l, r), true
		case ast.BinarySub:
			return l.Sub(l, r), true
		case ast.BinaryMul:
			return l.Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return l.Quo(l, r), true
		case ast.BinaryPow:
			if !r.IsInt() || !r.Num().IsInt64() {
				return nil, false
			}
			k := r.Num().Int64()
			if k > specialODEMaxDegree || k < -specialODEMaxDegree {
				return nil, false
			}
			if k < 0 {
				if l.Sign() == 0 {
					return nil, false
				}
				l.Inv(l)
				k = -k
			}
			out := big.NewRat(1, 1)
			for i := int64(0); i < k; i++ {
				out.Mul(out, l)
			}
			return out, true
		}
	}
	return nil, false
}

func specialODECoeffMul(a, b ast.Expr) ast.Expr {
	if a == nil || b == nil {
		return nil
	}
	ra, aNum := specialODENumber(a)
	rb, bNum := specialODENumber(b)
	switch {
	case aNum && bNum:
		p := new(big.Rat).Mul(ra, rb)
		if p.Sign() == 0 {
			return nil
		}
		return specialODELit(p)
	case aNum && ra.Sign() == 0, bNum && rb.Sign() == 0:
		return nil
	case aNum && ra.Cmp(big.NewRat(1, 1)) == 0:
		return b
	case bNum && rb.Cmp(big.NewRat(1, 1)) == 0:
		return a
	}
	return ast.NewMul(a, b)
}

func specialODECoeffAdd(a, b ast.Expr) ast.Expr {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	ra, aNum := specialODENumber(a)
	rb, bNum := specialODENumber(b)
	if aNum && bNum {
		s := new(big.Rat).Add(ra, rb)
		if s.Sign() == 0 {
			return nil
		}
		return specialODELit(s)
	}
	return ast.NewAdd(a, b)
}

func specialODECoeffNeg(a ast.Expr) ast.Expr {
	if a == nil {
		return nil
	}
	if r, ok := specialODENumber(a); ok {
		return specialODELit(new(big.Rat).Neg(r))
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}
}

func specialODECoeffDiv(a, d ast.Expr) ast.Expr {
	if a == nil {
		return nil
	}
	if r, ok := specialODENumber(d); ok && r.Cmp(big.NewRat(1, 1)) == 0 {
		return a
	}
	return ast.NewDiv(a, d)
}

const specialODEMaxDegree = 64

func specialODEPolyAdd(a, b specialODEPoly, negateB bool) specialODEPoly {
	out := specialODEPoly{}
	for d, c := range a {
		out[d] = c
	}
	for d, c := range b {
		if negateB {
			c = specialODECoeffNeg(c)
		}
		if sum := specialODECoeffAdd(out[d], c); sum != nil {
			out[d] = sum
		} else {
			delete(out, d)
		}
	}
	return out
}

func specialODEPolyMul(a, b specialODEPoly) (specialODEPoly, bool) {
	out := specialODEPoly{}
	for da, ca := range a {
		for db, cb := range b {
			if da+db > specialODEMaxDegree {
				return nil, false
			}
			prod := specialODECoeffMul(ca, cb)
			if prod == nil {
				continue
			}
			if sum := specialODECoeffAdd(out[da+db], prod); sum != nil {
				out[da+db] = sum
			} else {
				delete(out, da+db)
			}
		}
	}
	return out, true
}

// specialODENonNegIntExponent returns n when e is an integer literal n >= 0.
func specialODENonNegIntExponent(e ast.Expr) (int, bool) {
	r, ok := specialODENumber(e)
	if !ok || !r.IsInt() || r.Sign() < 0 || !r.Num().IsInt64() {
		return 0, false
	}
	n := r.Num().Int64()
	if n > specialODEMaxDegree {
		return 0, false
	}
	return int(n), true
}

// specialODEPolyFromAST reads expr as a polynomial in variable with x-free coefficients. It
// fails when expr is not such a polynomial: a function of the variable, a negative or
// symbolic power, or a division by something that depends on the variable.
func specialODEPolyFromAST(expr ast.Expr, variable string) (specialODEPoly, bool) {
	if expr == nil {
		return specialODEPoly{}, true
	}
	if !containsVariable(expr, variable) {
		if r, ok := specialODENumber(expr); ok && r.Sign() == 0 {
			return specialODEPoly{}, true
		}
		return specialODEPoly{0: cloneExprAST(expr)}, true
	}
	switch n := expr.(type) {
	case *ast.Symbol:
		if n.Name == variable {
			return specialODEPoly{1: specialODELit(big.NewRat(1, 1))}, true
		}
	case *ast.UnaryExpr:
		inner, ok := specialODEPolyFromAST(n.Expr, variable)
		if !ok {
			return nil, false
		}
		switch n.Op {
		case ast.UnaryPlus:
			return inner, true
		case ast.UnaryMinus:
			return specialODEPolyAdd(specialODEPoly{}, inner, true), true
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			l, ok := specialODEPolyFromAST(n.Left, variable)
			if !ok {
				return nil, false
			}
			r, ok := specialODEPolyFromAST(n.Right, variable)
			if !ok {
				return nil, false
			}
			return specialODEPolyAdd(l, r, n.Op == ast.BinarySub), true
		case ast.BinaryMul:
			l, ok := specialODEPolyFromAST(n.Left, variable)
			if !ok {
				return nil, false
			}
			r, ok := specialODEPolyFromAST(n.Right, variable)
			if !ok {
				return nil, false
			}
			return specialODEPolyMul(l, r)
		case ast.BinaryDiv:
			if containsVariable(n.Right, variable) {
				return nil, false
			}
			l, ok := specialODEPolyFromAST(n.Left, variable)
			if !ok {
				return nil, false
			}
			out := specialODEPoly{}
			for d, c := range l {
				out[d] = specialODECoeffDiv(c, cloneExprAST(n.Right))
			}
			return out, true
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return nil, false
			}
			k, ok := specialODENonNegIntExponent(n.Right)
			if !ok {
				return nil, false
			}
			base, ok := specialODEPolyFromAST(n.Left, variable)
			if !ok {
				return nil, false
			}
			out := specialODEPoly{0: specialODELit(big.NewRat(1, 1))}
			for i := 0; i < k; i++ {
				out, ok = specialODEPolyMul(out, base)
				if !ok {
					return nil, false
				}
			}
			return out, true
		}
	}
	return nil, false
}

// specialODEPolyTexts simplifies every coefficient; coefficients that are exactly zero are
// dropped, so the keys are the degrees that really occur.
func specialODEPolyTexts(al specialODEAlg, p specialODEPoly) map[int]string {
	out := map[int]string{}
	for d, c := range p {
		t := al.S(ast.Format(c))
		if t == "0" || t == "" {
			continue
		}
		out[d] = t
	}
	return out
}

func specialODEDegreesWithin(texts map[int]string, lo, hi int) bool {
	for d := range texts {
		if d < lo || d > hi {
			return false
		}
	}
	return true
}

func specialODETextOrZero(texts map[int]string, d int) string {
	if t, ok := texts[d]; ok {
		return t
	}
	return "0"
}

// ---------------------------------------------------------------------------------------
// Terms and factors
// ---------------------------------------------------------------------------------------

// specialODETermFactors splits a term into an exact numeric coefficient and its remaining
// factors. Numeric divisors are folded into the coefficient.
func specialODETermFactors(term ast.Expr) (*big.Rat, []ast.Expr) {
	coef := big.NewRat(1, 1)
	var rest []ast.Expr
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.UnaryExpr:
			switch n.Op {
			case ast.UnaryMinus:
				coef.Neg(coef)
				walk(n.Expr)
				return
			case ast.UnaryPlus:
				walk(n.Expr)
				return
			}
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryMul {
				walk(n.Left)
				walk(n.Right)
				return
			}
			if n.Op == ast.BinaryDiv {
				if d, ok := specialODENumber(n.Right); ok && d.Sign() != 0 {
					coef.Quo(coef, d)
					walk(n.Left)
					return
				}
			}
		}
		if r, ok := specialODENumber(e); ok {
			coef.Mul(coef, r)
			return
		}
		rest = append(rest, e)
	}
	walk(term)
	return coef, rest
}

// specialODEProduct rebuilds coef * product(factors) as an AST.
func specialODEProduct(coef *big.Rat, factors []ast.Expr) ast.Expr {
	var out ast.Expr = specialODELit(coef)
	for _, f := range factors {
		out = specialODECoeffMul(out, cloneExprAST(f))
		if out == nil {
			return specialODELit(big.NewRat(0, 1))
		}
	}
	return out
}

func specialODEAdditiveTerms(e ast.Expr) []ast.Expr {
	var terms []ast.Expr
	collectAddTermsRec(e, &terms, false)
	return terms
}

// specialODESquareBase returns S when e is S^2 with S free of the variable.
func specialODESquareBase(e ast.Expr, variable string) (ast.Expr, bool) {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != ast.BinaryPow || containsVariable(b.Left, variable) {
		return nil, false
	}
	if r, ok := specialODENumber(b.Right); !ok || r.Cmp(big.NewRat(2, 1)) != 0 {
		return nil, false
	}
	return b.Left, true
}

// ---------------------------------------------------------------------------------------
// Trigonometric atoms
// ---------------------------------------------------------------------------------------

// specialODETrigCall recognizes sin/cos/sinh/cosh of c*x with c a nonzero exact rational.
func specialODETrigCall(al specialODEAlg, e ast.Expr, variable string) (string, *big.Rat, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	switch name {
	case "sin", "cos", "sinh", "cosh":
	default:
		return "", nil, false
	}
	poly, ok := specialODEPolyFromAST(call.Args[0], variable)
	if !ok || len(poly) != 1 || poly[1] == nil {
		return "", nil, false
	}
	c, ok := specialODENumber(poly[1])
	if !ok {
		c, ok = specialODERat(al.S(ast.Format(poly[1])))
	}
	if !ok || c.Sign() == 0 {
		return "", nil, false
	}
	return name, c, true
}

type specialODEAtom struct {
	Name  string   // lower-case function name, or the variable itself
	Freq  *big.Rat // positive frequency for sin/cos/sinh/cosh atoms, else nil
	Coeff ast.Expr // accumulated x-free coefficient
}

// specialODEAffine is c0 + sum_i c_i * atom_i with every c_i free of the variable.
type specialODEAffine struct {
	Const ast.Expr
	Atoms map[string]*specialODEAtom
}

// specialODEAffineAtoms decomposes expr into a constant plus x-free multiples of atoms (the
// variable itself, or a function call that depends on it). It fails when expr is not affine
// in its atoms: a product of two x-dependent factors, a power of one, a quotient by one.
func specialODEAffineAtoms(al specialODEAlg, expr ast.Expr, variable string) (*specialODEAffine, bool) {
	acc := &specialODEAffine{Atoms: map[string]*specialODEAtom{}}
	if !specialODEAffineRec(al, expr, variable, specialODELit(big.NewRat(1, 1)), acc) {
		return nil, false
	}
	return acc, true
}

func specialODEAffineRec(al specialODEAlg, e ast.Expr, variable string, scale ast.Expr, acc *specialODEAffine) bool {
	if e == nil {
		return true
	}
	if !containsVariable(e, variable) {
		acc.Const = specialODECoeffAdd(acc.Const, specialODECoeffMul(scale, cloneExprAST(e)))
		return true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		a := acc.Atoms[n.Name]
		if a == nil {
			a = &specialODEAtom{Name: n.Name}
			acc.Atoms[n.Name] = a
		}
		a.Coeff = specialODECoeffAdd(a.Coeff, scale)
		return true
	case *ast.UnaryExpr:
		switch n.Op {
		case ast.UnaryPlus:
			return specialODEAffineRec(al, n.Expr, variable, scale, acc)
		case ast.UnaryMinus:
			return specialODEAffineRec(al, n.Expr, variable, specialODECoeffNeg(scale), acc)
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd:
			return specialODEAffineRec(al, n.Left, variable, scale, acc) &&
				specialODEAffineRec(al, n.Right, variable, scale, acc)
		case ast.BinarySub:
			return specialODEAffineRec(al, n.Left, variable, scale, acc) &&
				specialODEAffineRec(al, n.Right, variable, specialODECoeffNeg(scale), acc)
		case ast.BinaryMul:
			switch {
			case !containsVariable(n.Left, variable):
				return specialODEAffineRec(al, n.Right, variable, specialODECoeffMul(scale, cloneExprAST(n.Left)), acc)
			case !containsVariable(n.Right, variable):
				return specialODEAffineRec(al, n.Left, variable, specialODECoeffMul(scale, cloneExprAST(n.Right)), acc)
			}
			return false
		case ast.BinaryDiv:
			if containsVariable(n.Right, variable) {
				return false
			}
			return specialODEAffineRec(al, n.Left, variable, specialODECoeffDiv(scale, cloneExprAST(n.Right)), acc)
		}
		return false
	case *ast.CallExpr:
		if n.Callee == nil {
			return false
		}
		key := ast.Format(n)
		atom := &specialODEAtom{Name: strings.ToLower(n.Callee.Name)}
		if name, c, ok := specialODETrigCall(al, n, variable); ok {
			freq := new(big.Rat).Abs(c)
			sc := scale
			if c.Sign() < 0 && (name == "sin" || name == "sinh") {
				sc = specialODECoeffNeg(scale) // odd function
			}
			key = name + "|" + freq.RatString()
			atom.Name, atom.Freq = name, freq
			scale = sc
		}
		if existing := acc.Atoms[key]; existing != nil {
			atom = existing
		} else {
			acc.Atoms[key] = atom
		}
		atom.Coeff = specialODECoeffAdd(atom.Coeff, scale)
		return true
	}
	return false
}

// specialODETrigPolyFrequencies collects the |frequencies| of the sin/cos atoms of expr when
// expr is a trigonometric polynomial: a polynomial, with x-free coefficients, in sin(c x)
// and cos(c x) for exact rational c. It fails for any other dependence on the variable
// (x itself, tan, sin(x^2), hyperbolic functions, a variable denominator ...).
func specialODETrigPolyFrequencies(al specialODEAlg, e ast.Expr, variable string, freqs map[string]*big.Rat) bool {
	if e == nil || !containsVariable(e, variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return specialODETrigPolyFrequencies(al, n.Expr, variable, freqs)
	case *ast.CallExpr:
		name, c, ok := specialODETrigCall(al, n, variable)
		if !ok || (name != "sin" && name != "cos") {
			return false
		}
		f := new(big.Rat).Abs(c)
		freqs[f.RatString()] = f
		return true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			return specialODETrigPolyFrequencies(al, n.Left, variable, freqs) &&
				specialODETrigPolyFrequencies(al, n.Right, variable, freqs)
		case ast.BinaryDiv:
			return !containsVariable(n.Right, variable) &&
				specialODETrigPolyFrequencies(al, n.Left, variable, freqs)
		case ast.BinaryPow:
			if containsVariable(n.Right, variable) {
				return false
			}
			if _, ok := specialODENonNegIntExponent(n.Right); !ok {
				return false
			}
			return specialODETrigPolyFrequencies(al, n.Left, variable, freqs)
		}
	}
	return false
}

// ---------------------------------------------------------------------------------------
// Parabolic cylinder (Weber) equation, DLMF 12.2
// ---------------------------------------------------------------------------------------

// specialODEParabolic is the exact reduction of y” + q(x) y = 0 with q = c2 x^2 + c1 x + c0
// (c2 an exact nonzero rational) to a standard form of DLMF 12.2:
//
//	c2 < 0:  z = (4k)^(1/4) (x + c1/(2 c2)),  w'' - (z^2/4 + A) w = 0   (12.2.2), A = -r0/(2 sqrt k)
//	c2 > 0:  z = (4k)^(1/4) (x + c1/(2 c2)),  w'' + (z^2/4 - A) w = 0   (12.2.3), A = -r0/(2 sqrt k)
//
// with k = |c2| and r0 = c0 - c1^2/(4 c2). Proof: y(x) = w(z(x)) has y” = lambda^2 w” for
// lambda = (4k)^(1/4), and q(x) = c2 X^2 + r0 for X = x + c1/(2 c2); since lambda^4 = 4k the
// X^2 terms match, and lambda^2 A = 2 sqrt(k) A = -r0 matches the constant terms.
type specialODEParabolic struct {
	UV    bool   // true: DLMF 12.2.2 (U, V); false: DLMF 12.2.3 (W)
	A, Z  string // parameter a and argument z of the standard form
	Q     string // the normal-form coefficient q(x)
	C2    *big.Rat
	Shift string // c1/(2 c2)
}

func specialODEMatchParabolic(al specialODEAlg, a2, a0 ast.Expr, variable string) (*specialODEParabolic, bool) {
	if containsVariable(a2, variable) {
		return nil, false
	}
	q := ast.NewDiv(cloneExprAST(a0), cloneExprAST(a2))
	poly, ok := specialODEPolyFromAST(q, variable)
	if !ok {
		return nil, false
	}
	tx := specialODEPolyTexts(al, poly)
	if !specialODEDegreesWithin(tx, 0, 2) {
		return nil, false
	}
	c2s, ok := tx[2]
	if !ok {
		return nil, false
	}
	c2, ok := specialODERat(c2s)
	if !ok || c2.Sign() == 0 {
		return nil, false // the sign of c2 is not decidable: decline
	}
	c1s := specialODETextOrZero(tx, 1)
	c0s := specialODETextOrZero(tx, 0)

	shift := "0"
	if c1s != "0" {
		shift = al.S("(" + c1s + ")/(2*(" + c2s + "))")
	}
	r0 := al.S("(" + c0s + ")-(" + c1s + ")^2/(4*(" + c2s + "))")

	// Exact completion of the square: q = c2 (x+shift)^2 + r0.
	if !al.Zero("("+c1s+")-2*("+c2s+")*("+shift+")") ||
		!al.Zero("("+c0s+")-("+c2s+")*("+shift+")^2-("+r0+")") {
		return nil, false
	}

	k := new(big.Rat).Abs(c2)
	sf, sm := specialODERootSplit(k, 2)                                     // sqrt(k) = sf*sqrt(sm)
	lf, lm := specialODERootSplit(new(big.Rat).Mul(big.NewRat(4, 1), k), 4) // (4k)^(1/4)

	negR0 := al.S("-(" + r0 + ")")
	var A string
	if sm.Cmp(big.NewInt(1)) == 0 {
		// sqrt(k) = sf is rational.
		A = al.S("(" + negR0 + ")/(2*(" + specialODERatText(sf) + "))")
	} else {
		// sqrt(k) = sf*sqrt(sm): A = -r0/(2 sf sqrt(sm)) = -r0*sqrt(sm)/(2 sf sm).
		den := new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(sf, new(big.Rat).SetInt(sm)))
		A = al.S("(" + negR0 + ")*sqrt(" + sm.String() + ")/(" + specialODERatText(den) + ")")
	}

	x := variable
	X := x
	if shift != "0" {
		X = specialODEAddText(x, shift)
	}
	lam := specialODEFourthRootText(lf, lm)
	Z := X
	if lam != "" {
		if shift == "0" {
			Z = lam + "*" + x
		} else {
			Z = lam + "*(" + X + ")"
		}
	}
	return &specialODEParabolic{
		UV: c2.Sign() < 0, A: A, Z: Z, Q: al.S(ast.Format(q)), C2: c2, Shift: shift,
	}, true
}

// ---------------------------------------------------------------------------------------
// Mathieu and modified Mathieu equations, DLMF 28.2.1 and 28.20.1
// ---------------------------------------------------------------------------------------

// specialODEMathieu is the exact reduction of y” + q(x) y = 0, q = K0 + C f(c x) with
// f = cos or cosh, to w” + (a - 2 qq f(2z)) w = 0 (DLMF 28.2.1) resp. w” - (a - 2 qq cosh 2z) w = 0
// (DLMF 28.20.1), where z = beta x, beta = c/2:
//
//	cos:   a = K0/beta^2,  qq = -C/(2 beta^2)
//	cosh:  a = -K0/beta^2, qq =  C/(2 beta^2)
//
// (y” = beta^2 w”, so beta^2 w” + q w = 0.)
type specialODEMathieu struct {
	Modified bool
	A, Q     string   // the Mathieu parameters a and q
	Beta     *big.Rat // z = beta*x
	Z        string
	Normal   string // the normal-form coefficient q(x) = K0 + C f(c x), printed
}

func specialODEMatchMathieu(al specialODEAlg, a2, a0 ast.Expr, variable string, modified bool) (*specialODEMathieu, bool) {
	if containsVariable(a2, variable) {
		return nil, false
	}
	aff, ok := specialODEAffineAtoms(al, ast.NewDiv(cloneExprAST(a0), cloneExprAST(a2)), variable)
	if !ok || len(aff.Atoms) != 1 {
		return nil, false
	}
	var atom *specialODEAtom
	for _, a := range aff.Atoms {
		atom = a
	}
	want := "cos"
	if modified {
		want = "cosh"
	}
	if atom.Name != want || atom.Freq == nil || atom.Coeff == nil {
		return nil, false
	}
	C := al.S(ast.Format(atom.Coeff))
	if C == "0" {
		return nil, false
	}
	K0 := "0"
	if aff.Const != nil {
		K0 = al.S(ast.Format(aff.Const))
	}
	beta := new(big.Rat).Quo(atom.Freq, big.NewRat(2, 1))
	beta2 := new(big.Rat).Mul(beta, beta)
	inv := specialODERatText(new(big.Rat).Inv(beta2))
	var A, Q string
	if !modified {
		A = al.S("(" + K0 + ")*(" + inv + ")")
		Q = al.S("-(" + C + ")*(" + inv + ")/2")
	} else {
		A = al.S("-(" + K0 + ")*(" + inv + ")")
		Q = al.S("(" + C + ")*(" + inv + ")/2")
	}
	// Exact scaling check: K0 = +-beta^2 a and C = -+2 beta^2 q.
	b2 := specialODERatText(beta2)
	sgn := "1"
	if modified {
		sgn = "-1"
	}
	if !al.Zero("("+K0+")-("+sgn+")*("+b2+")*("+A+")") ||
		!al.Zero("("+C+")+("+sgn+")*2*("+b2+")*("+Q+")") {
		return nil, false
	}
	Z := variable
	if beta.Cmp(big.NewRat(1, 1)) != 0 {
		Z = specialODEWrap(specialODERatText(beta)) + "*" + variable
	}
	trig := atom.Name + "(" + specialODEWrap(specialODERatText(atom.Freq)) + "*" + variable + ")"
	switch {
	case C == "1":
	case C == "-1":
		trig = "-" + trig
	case strings.HasPrefix(C, "-") && !specialODEHasTopLevelSign(C[1:]):
		trig = "-" + C[1:] + "*" + trig
	default:
		trig = specialODEWrapFactor(C) + "*" + trig
	}
	return &specialODEMathieu{Modified: modified, A: A, Q: Q, Beta: beta, Z: Z, Normal: specialODEAddText(K0, trig)}, true
}

// ---------------------------------------------------------------------------------------
// Hill equation, DLMF 28.29
// ---------------------------------------------------------------------------------------

// specialODEMatchHill recognizes y” + theta(x) y = 0 with theta a nonconstant trigonometric
// polynomial in sin(c x), cos(c x) over exact rational frequencies c. All frequencies are
// integer multiples of the returned omega, so theta(x + 2 pi/omega) = theta(x).
func specialODEMatchHill(al specialODEAlg, a2, a0 ast.Expr, variable string) (*big.Rat, bool) {
	if containsVariable(a2, variable) {
		return nil, false
	}
	freqs := map[string]*big.Rat{}
	if !specialODETrigPolyFrequencies(al, ast.NewDiv(cloneExprAST(a0), cloneExprAST(a2)), variable, freqs) || len(freqs) == 0 {
		return nil, false
	}
	list := make([]*big.Rat, 0, len(freqs))
	for _, f := range freqs {
		list = append(list, f)
	}
	sort.Slice(list, func(i, j int) bool { return list[i].Cmp(list[j]) < 0 })
	omega := specialODERatGCD(list)
	if omega == nil {
		return nil, false
	}
	return omega, true
}

// ---------------------------------------------------------------------------------------
// Gauss hypergeometric equation, DLMF 15.10.1
// ---------------------------------------------------------------------------------------

// specialODEGauss holds the exact reading of kappa*x*(1-x) y” + (kappa*c - kappa*e*x) y' - kappa*f*y = 0
// as z(1-z) w” + (c - (A+B+1) z) w' - A B w = 0 (DLMF 15.10.1): A + B = e - 1, A B = f.
type specialODEGauss struct {
	A, B, C string
	E, F    string
}

func specialODEMatchGauss(al specialODEAlg, a2, a1, a0 ast.Expr, variable string) (*specialODEGauss, bool) {
	m, ok := specialODEReadGauss(al, a2, a1, a0, variable)
	if !ok {
		return nil, false
	}
	// 2F1 does not exist for c = 0, -1, -2, ... (DLMF 15.2.1).
	if c, ok := specialODERat(m.C); ok && c.IsInt() && c.Sign() <= 0 {
		return nil, false
	}
	return m, true
}

// specialODEReadGauss is specialODEMatchGauss for every c.
func specialODEReadGauss(al specialODEAlg, a2, a1, a0 ast.Expr, variable string) (*specialODEGauss, bool) {
	p2, ok2 := specialODEPolyFromAST(a2, variable)
	p1, ok1 := specialODEPolyFromAST(a1, variable)
	p0, ok0 := specialODEPolyFromAST(a0, variable)
	if !ok2 || !ok1 || !ok0 {
		return nil, false
	}
	t2 := specialODEPolyTexts(al, p2)
	t1 := specialODEPolyTexts(al, p1)
	t0 := specialODEPolyTexts(al, p0)
	if !specialODEDegreesWithin(t2, 1, 2) || !specialODEDegreesWithin(t1, 0, 1) || !specialODEDegreesWithin(t0, 0, 0) {
		return nil, false
	}
	kappa, has1 := t2[1]
	k2, has2 := t2[2]
	if !has1 || !has2 || !al.Zero("("+kappa+")+("+k2+")") {
		return nil, false // not kappa*x*(1-x)
	}
	c := al.S("(" + specialODETextOrZero(t1, 0) + ")/(" + kappa + ")")
	e := al.S("-(" + specialODETextOrZero(t1, 1) + ")/(" + kappa + ")")
	f := al.S("-(" + specialODETextOrZero(t0, 0) + ")/(" + kappa + ")")
	p := al.S("(" + e + ")-1")
	D := al.S("(" + p + ")^2-4*(" + f + ")")
	A, B := specialODEGaussParameters(al, p, D, f)
	if A == "" || B == "" {
		return nil, false
	}
	return &specialODEGauss{A: A, B: B, C: c, E: e, F: f}, true
}

// specialODEGaussParameters solves A + B = p, A B = f, i.e. A, B = (p +- sqrt D)/2 for
// D = p^2 - 4 f, exactly: rational (or rational-function) roots when D is a perfect square,
// radicals otherwise.
func specialODEGaussParameters(al specialODEAlg, p, D, f string) (string, string) {
	if al.Zero(D) {
		h := al.S("(" + p + ")/2")
		return h, h
	}
	var root, sqrtD string
	if r, ok := specialODERat(D); ok {
		if r.Sign() > 0 {
			f, m := specialODERootSplit(r, 2) // sqrt(D) = f*sqrt(m)
			switch {
			case m.Cmp(big.NewInt(1)) == 0:
				root = specialODERatText(f)
			case f.Cmp(big.NewRat(1, 1)) == 0:
				sqrtText := "sqrt(" + m.String() + ")"
				sqrtD = sqrtText
			default:
				sqrtD = specialODEWrapFactor(specialODERatText(f)) + "*sqrt(" + m.String() + ")"
			}
		}
	} else if rf, _, err := parseStandaloneRational(D, "_mv"); err == nil && rf != nil {
		if sq := symbolicPerfectSquareSqrt(rf); sq != nil {
			root = al.S(sq.Simplify().String())
		}
	}
	if root != "" {
		a := al.S("((" + p + ")+(" + root + "))/2")
		b := al.S("((" + p + ")-(" + root + "))/2")
		if !al.Zero("("+a+")+("+b+")-("+p+")") || !al.Zero("("+a+")*("+b+")-("+f+")") {
			return "", ""
		}
		if a > b {
			a, b = b, a
		}
		return a, b
	}
	// p^2 - D = 4 f identically (definition of D); A, B are (p +- sqrt D)/2.
	if !al.Zero("(" + p + ")^2-(" + D + ")-4*(" + f + ")") {
		return "", ""
	}
	if sqrtD == "" {
		sqrtD = "sqrt(" + D + ")"
	}
	return "(" + p + " + " + sqrtD + ")/2", "(" + p + " - " + sqrtD + ")/2"
}

// ---------------------------------------------------------------------------------------
// Spheroidal wave equation, DLMF 30.2.1
// ---------------------------------------------------------------------------------------

type specialODESpheroidal struct {
	Lambda, Mu, Gamma string
}

// specialODEUnitQuadratic reports whether p is 1 - x^2 (sign +1) or x^2 - 1 (sign -1).
func specialODEUnitQuadratic(al specialODEAlg, p ast.Expr, variable string) (int, bool) {
	poly, ok := specialODEPolyFromAST(p, variable)
	if !ok {
		return 0, false
	}
	tx := specialODEPolyTexts(al, poly)
	if len(tx) != 2 {
		return 0, false
	}
	switch {
	case tx[0] == "1" && tx[2] == "-1":
		return 1, true
	case tx[0] == "-1" && tx[2] == "1":
		return -1, true
	}
	return 0, false
}

// specialODEMatchSpheroidal matches (1-x^2) y” - 2 x y' + (lambda + gamma^2 (1-x^2) - mu^2/(1-x^2)) y = 0.
func specialODEMatchSpheroidal(al specialODEAlg, a2, a1, a0 ast.Expr, variable string) (*specialODESpheroidal, bool) {
	p2, ok := specialODEPolyFromAST(a2, variable)
	if !ok {
		return nil, false
	}
	t2 := specialODEPolyTexts(al, p2)
	if len(t2) != 2 || t2[0] != "1" || t2[2] != "-1" {
		return nil, false
	}
	p1, ok := specialODEPolyFromAST(a1, variable)
	if !ok {
		return nil, false
	}
	t1 := specialODEPolyTexts(al, p1)
	if len(t1) != 1 || t1[1] != "-2" {
		return nil, false
	}
	var lam, gam, mu ast.Expr
	var lamCount, gamCount, muCount int
	for _, term := range specialODEAdditiveTerms(a0) {
		coef, rest := specialODETermFactors(term)
		if !containsVariable(term, variable) {
			lamCount++
			lam = specialODEProduct(coef, rest)
			continue
		}
		switch len(rest) {
		case 2: // gamma^2 * (1-x^2)
			var sq, quad ast.Expr
			if s, ok := specialODESquareBase(rest[0], variable); ok {
				sq, quad = s, rest[1]
			} else if s, ok := specialODESquareBase(rest[1], variable); ok {
				sq, quad = s, rest[0]
			}
			if sq == nil {
				return nil, false
			}
			sign, ok := specialODEUnitQuadratic(al, quad, variable)
			if !ok || new(big.Rat).Mul(coef, big.NewRat(int64(sign), 1)).Cmp(big.NewRat(1, 1)) != 0 {
				return nil, false
			}
			gamCount++
			gam = sq
		case 1: // -mu^2/(1-x^2)
			div, ok := rest[0].(*ast.BinaryExpr)
			if !ok || div.Op != ast.BinaryDiv {
				return nil, false
			}
			sq, ok := specialODESquareBase(div.Left, variable)
			if !ok {
				return nil, false
			}
			sign, ok := specialODEUnitQuadratic(al, div.Right, variable)
			if !ok || new(big.Rat).Mul(coef, big.NewRat(int64(sign), 1)).Cmp(big.NewRat(-1, 1)) != 0 {
				return nil, false
			}
			muCount++
			mu = sq
		default:
			return nil, false
		}
	}
	if lamCount != 1 || gamCount != 1 || muCount != 1 {
		return nil, false
	}
	return &specialODESpheroidal{
		Lambda: al.S(ast.Format(lam)),
		Gamma:  al.S(ast.Format(gam)),
		Mu:     al.S(ast.Format(mu)),
	}, true
}

// ---------------------------------------------------------------------------------------
// General Heun equation, DLMF 31.2.1
// ---------------------------------------------------------------------------------------

type specialODEHeun struct {
	Gamma, Delta, Epsilon, A string
	Alpha, Beta, Q           string
	// Fuchs is "satisfied" when alpha+beta+1-gamma-delta-epsilon simplifies to 0, and "open"
	// when it is a nonzero symbolic expression (the equation is then not of Heun type unless
	// the parameters satisfy it).
	Fuchs string
}

// specialODEPoleTerm reads a term as res/(x - pole) with res and pole free of the variable.
func specialODEPoleTerm(al specialODEAlg, term ast.Expr, variable string) (res, pole string, ok bool) {
	coef, rest := specialODETermFactors(term)
	var num []ast.Expr
	var denPoly specialODEPoly
	found := false
	for _, f := range rest {
		if !containsVariable(f, variable) {
			num = append(num, f)
			continue
		}
		div, isDiv := f.(*ast.BinaryExpr)
		if found || !isDiv || div.Op != ast.BinaryDiv || containsVariable(div.Left, variable) {
			return "", "", false
		}
		dp, okp := specialODEPolyFromAST(div.Right, variable)
		if !okp {
			return "", "", false
		}
		denPoly = dp
		num = append(num, div.Left)
		found = true
	}
	if !found {
		return "", "", false
	}
	tx := specialODEPolyTexts(al, denPoly)
	d1, has1 := tx[1]
	if !specialODEDegreesWithin(tx, 0, 1) || !has1 {
		return "", "", false
	}
	d0 := specialODETextOrZero(tx, 0)
	pole = al.S("-(" + d0 + ")/(" + d1 + ")")
	res = al.S("(" + ast.Format(specialODEProduct(coef, num)) + ")/(" + d1 + ")")
	return res, pole, true
}

func specialODEMatchHeun(al specialODEAlg, a2, a1, a0 ast.Expr, variable string) (*specialODEHeun, bool) {
	if containsVariable(a2, variable) {
		return nil, false
	}
	if r, ok := specialODERat(al.S(ast.Format(a2))); !ok || r.Cmp(big.NewRat(1, 1)) != 0 {
		return nil, false
	}
	terms := specialODEAdditiveTerms(a1)
	if len(terms) != 3 {
		return nil, false
	}
	var gamma, delta, eps, pos string
	var gCount, dCount, eCount int
	for _, t := range terms {
		res, pole, ok := specialODEPoleTerm(al, t, variable)
		if !ok {
			return nil, false
		}
		switch pole {
		case "0":
			gCount++
			gamma = res
		case "1":
			dCount++
			delta = res
		default:
			eCount++
			eps, pos = res, pole
		}
	}
	if gCount != 1 || dCount != 1 || eCount != 1 {
		return nil, false
	}
	div, ok := a0.(*ast.BinaryExpr)
	if !ok || div.Op != ast.BinaryDiv {
		return nil, false
	}
	numPoly, ok := specialODEPolyFromAST(div.Left, variable)
	if !ok {
		return nil, false
	}
	denPoly, ok := specialODEPolyFromAST(div.Right, variable)
	if !ok {
		return nil, false
	}
	nt := specialODEPolyTexts(al, numPoly)
	dt := specialODEPolyTexts(al, denPoly)
	// denominator must be x (x-1) (x-a): x^3 - (1+a) x^2 + a x
	if len(dt) != 3 || dt[3] != "1" ||
		!al.Zero("("+specialODETextOrZero(dt, 2)+")+(1+("+pos+"))") ||
		!al.Zero("("+specialODETextOrZero(dt, 1)+")-("+pos+")") {
		return nil, false
	}
	if !specialODEDegreesWithin(nt, 0, 1) || nt[1] == "" {
		return nil, false
	}
	// alpha*beta must be a product of two distinct free symbols in the source AST.
	if numPoly[1] == nil {
		return nil, false
	}
	coef, factors := specialODETermFactors(numPoly[1])
	if coef.Cmp(big.NewRat(1, 1)) != 0 || len(factors) != 2 {
		return nil, false
	}
	sa, okA := factors[0].(*ast.Symbol)
	sb, okB := factors[1].(*ast.Symbol)
	if !okA || !okB || sa.Name == sb.Name || sa.Name == variable || sb.Name == variable {
		return nil, false
	}
	q := al.S("-(" + specialODETextOrZero(nt, 0) + ")")
	rho := al.S("(" + sa.Name + ")+(" + sb.Name + ")+1-(" + gamma + ")-(" + delta + ")-(" + eps + ")")
	fuchs := "satisfied"
	if rho != "0" {
		if r, ok := specialODERat(rho); ok && r.Sign() != 0 {
			return nil, false // the Fuchs relation fails for these exact parameters
		}
		fuchs = "open"
	}
	return &specialODEHeun{
		Gamma: gamma, Delta: delta, Epsilon: eps, A: pos,
		Alpha: sa.Name, Beta: sb.Name, Q: q, Fuchs: fuchs,
	}, true
}
