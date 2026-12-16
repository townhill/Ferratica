package polynomial

// Exact coefficient algebra for the exponential / incomplete-gamma route (integrate_exp_gamma.go).
//
// The route reads an integrand as R(x)*exp(g(x)) with R and g rational in x over Q(params) and needs, exactly,
// the coefficient lists of numerators and denominators, Taylor shifts and polynomial division. It does that on
// the AST: every x-free non-rational piece (log(F), sqrt(d), Euler's e, pi) is held as an opaque parameter
// (an "atom"), the field builder normalizes the rational function in x over Q(params, atoms), and the result is
// read back. Nothing here decides anything numerically: a zero test is the builder's canonical zero.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// egCtx holds the atoms of one request. variable is the polynomial variable of the current normalization.
type egCtx struct {
	variable string
	sh       *egShared
}

// egShared is what contexts of different variables share: the parameters and the atom table.
type egShared struct {
	params  []string
	atoms   map[string]ast.Expr // atom symbol -> the original x-free expression
	atomSym map[string]string   // text of the expression -> atom symbol
}

// newEgCtx collects the symbols of parsed (but the integration variable) as parameters.
func newEgCtx(variable string, parsed ast.Expr) *egCtx {
	c := &egCtx{variable: variable, sh: &egShared{atoms: map[string]ast.Expr{}, atomSym: map[string]string{}}}
	seen := map[string]bool{}
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name != variable && n.Name != "e" && n.Name != "pi" && n.Name != "π" && n.Name != "i" && n.Name != "I" && !seen[n.Name] {
				seen[n.Name] = true
				c.sh.params = append(c.sh.params, n.Name)
			}
		case *ast.BinaryExpr:
			walk(n.Left)
			walk(n.Right)
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.CallExpr:
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(parsed)
	return c
}

// withVariable is the same context normalizing in another variable name.
func (c *egCtx) withVariable(name string) *egCtx {
	d := *c
	d.variable = name
	return &d
}

func (c *egCtx) atom(e ast.Expr) ast.Expr {
	key := strings.TrimSpace(formatExpr(e))
	if s, ok := c.sh.atomSym[key]; ok {
		return ast.NewVar(s)
	}
	s := fmt.Sprintf("Zg%d", len(c.sh.atoms)+1)
	c.sh.atoms[s] = cloneExprAST(e)
	c.sh.atomSym[key] = s
	c.sh.params = append(c.sh.params, s)
	return ast.NewVar(s)
}

// abstract replaces every x-free piece that is not rational in the parameters by an atom. ok=false when the
// expression is not a rational function of the variable over such pieces.
func (c *egCtx) abstract(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case nil:
		return nil, false
	case *ast.NumberLiteral:
		return n, true
	case *ast.ComplexLiteral:
		return c.atom(n), true // the imaginary unit i: an opaque constant of the algebra
	case *ast.Symbol:
		switch n.Name {
		case "e", "pi", "π", "i", "I":
			// Euler's number, pi and a symbol named i (the builder reads it as the imaginary unit) are opaque
			// constants here: the algebra is over Q(params, atoms) and the symbol is written back unchanged.
			if n.Name != c.variable {
				return c.atom(n), true
			}
		}
		return n, true
	case *ast.UnaryExpr:
		if n.Op != ast.UnaryMinus {
			return nil, false
		}
		in, ok := c.abstract(n.Expr)
		if !ok {
			return nil, false
		}
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: in}, true
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if lit, ok := extractSimpleRationalLiteral(n.Right); ok && lit != nil && lit.IsInt() {
				base, okB := c.abstract(n.Left)
				if !okB {
					return nil, false
				}
				return ast.NewPower(base, n.Right), true
			}
			if !containsVariable(e, c.variable) {
				return c.atom(e), true
			}
			return nil, false
		}
		l, okL := c.abstract(n.Left)
		r, okR := c.abstract(n.Right)
		if !okL || !okR {
			return nil, false
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}, true
	case *ast.CallExpr:
		if !containsVariable(e, c.variable) {
			return c.atom(e), true
		}
	}
	return nil, false
}

// restore writes the atoms back.
func (c *egCtx) restore(e ast.Expr) ast.Expr {
	if e == nil {
		return nil
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if orig, ok := c.sh.atoms[n.Name]; ok {
			return cloneExprAST(orig)
		}
		return n
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: c.restore(n.Expr)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: c.restore(n.Left), Right: c.restore(n.Right)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = c.restore(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// norm is the canonical numerator and denominator of e as polynomials in the variable (atoms restored).
func (c *egCtx) norm(e ast.Expr) (num, den ast.Expr, ok bool) {
	abs, ok := c.abstract(e)
	if !ok {
		return nil, nil, false
	}
	b := NewFieldBuilderWithParams(c.variable, c.sh.params)
	rf, err := b.BuildNormalized(abs)
	if err != nil || rf == nil || b.Field == nil || len(b.Field.Extensions) > 0 {
		return nil, nil, false
	}
	rf = rf.Simplify()
	n, errN := parseStandaloneExpr(rf.Num.String())
	d, errD := parseStandaloneExpr(rf.Den.String())
	if errN != nil || errD != nil || n == nil || d == nil {
		return nil, nil, false
	}
	return n, d, true
}

// simp is e as one normalized quotient; ok=false keeps the caller from using an expression the builder cannot read.
func (c *egCtx) simp(e ast.Expr) (ast.Expr, bool) {
	n, d, ok := c.norm(e)
	if !ok {
		return nil, false
	}
	if r, isNum := extractNumericConstant(d); isNum && r.Cmp(big.NewRat(1, 1)) == 0 {
		return c.restore(n), true
	}
	return ast.NewDiv(c.restore(n), c.restore(d)), true
}

// isZero is the canonical-zero test.
func (c *egCtx) isZero(e ast.Expr) bool {
	n, _, ok := c.norm(e)
	if !ok {
		return false
	}
	r, isNum := extractNumericConstant(n)
	return isNum && r.Sign() == 0
}

// polyCoeffs is the coefficient list of a polynomial (trailing zeros trimmed, each coefficient normalized).
func (c *egCtx) polyCoeffs(e ast.Expr) ([]ast.Expr, bool) {
	n, d, ok := c.norm(e)
	if !ok {
		return nil, false
	}
	if _, free := extractNumericConstant(d); !free && containsVariable(d, c.variable) {
		return nil, false
	}
	raw, ok := astPolyCoeffsInVar(n, c.variable)
	if !ok {
		return nil, false
	}
	out := make([]ast.Expr, len(raw))
	for i, r := range raw {
		s, ok := c.simp(ast.NewDiv(r, d))
		if !ok {
			return nil, false
		}
		out[i] = s
	}
	for len(out) > 1 && c.isZero(out[len(out)-1]) {
		out = out[:len(out)-1]
	}
	return out, true
}

// ---- AST construction ----

func egNum(n int64) ast.Expr { return ast.NewNumberLiteral(big.NewRat(n, 1)) }

func egRat(r *big.Rat) ast.Expr { return ast.NewNumberLiteral(new(big.Rat).Set(r)) }

func egIsNum(e ast.Expr, n int64) bool {
	r, ok := extractNumericConstant(e)
	return ok && r.Cmp(big.NewRat(n, 1)) == 0
}

func egAdd(a, b ast.Expr) ast.Expr {
	switch {
	case a == nil || egIsNum(a, 0):
		return b
	case b == nil || egIsNum(b, 0):
		return a
	}
	return ast.NewAdd(a, b)
}

func egNeg(a ast.Expr) ast.Expr {
	if egIsNum(a, 0) {
		return a
	}
	return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: a}
}

func egSub(a, b ast.Expr) ast.Expr { return egAdd(a, egNeg(b)) }

// egFold is the product or quotient of two rational literals, when both are.
func egFold(a, b ast.Expr, quo bool) (ast.Expr, bool) {
	ra, okA := extractNumericConstant(a)
	rb, okB := extractNumericConstant(b)
	if !okA || !okB {
		return nil, false
	}
	if quo {
		if rb.Sign() == 0 {
			return nil, false
		}
		return egRat(new(big.Rat).Quo(ra, rb)), true
	}
	return egRat(new(big.Rat).Mul(ra, rb)), true
}

func egMul(a, b ast.Expr) ast.Expr {
	if f, ok := egFold(a, b, false); ok {
		return f
	}
	switch {
	case egIsNum(a, 0) || egIsNum(b, 0):
		return egNum(0)
	case egIsNum(a, 1):
		return b
	case egIsNum(b, 1):
		return a
	}
	return ast.NewMul(a, b)
}

func egDiv(a, b ast.Expr) ast.Expr {
	if f, ok := egFold(a, b, true); ok {
		return f
	}
	if egIsNum(b, 1) {
		return a
	}
	if egIsNum(a, 0) {
		return a
	}
	return ast.NewDiv(a, b)
}

// egPowInt is base^k for an integer k.
func egPowInt(base ast.Expr, k int64) ast.Expr {
	switch k {
	case 0:
		return egNum(1)
	case 1:
		return base
	}
	return ast.NewPower(base, egNum(k))
}

func egPowRat(base ast.Expr, k *big.Rat) ast.Expr {
	if k.IsInt() && k.Num().IsInt64() {
		return egPowInt(base, k.Num().Int64())
	}
	return ast.NewPower(base, egRat(k))
}

func egCall(name string, args ...ast.Expr) ast.Expr { return ast.NewCall(name, args...) }

func egFactorial(n int) *big.Int {
	f := big.NewInt(1)
	for i := 2; i <= n; i++ {
		f.Mul(f, big.NewInt(int64(i)))
	}
	return f
}

func egBinomial(n, k int) *big.Int { return new(big.Int).Binomial(int64(n), int64(k)) }

// ---- polynomials over AST coefficients ----

// shiftCoeffs is P(v + rho) as a coefficient list in v, P given by its coefficients in t.
func (c *egCtx) shiftCoeffs(p []ast.Expr, rho ast.Expr) ([]ast.Expr, bool) {
	out := make([]ast.Expr, len(p))
	for j := range p {
		var sum ast.Expr
		for i := j; i < len(p); i++ {
			term := egMul(ast.NewNumberLiteral(new(big.Rat).SetInt(egBinomial(i, j))), egMul(p[i], egPowInt(rho, int64(i-j))))
			sum = egAdd(sum, term)
		}
		if sum == nil {
			sum = egNum(0)
		}
		s, ok := c.simp(sum)
		if !ok {
			return nil, false
		}
		out[j] = s
	}
	return out, true
}

// divCoeffs is the quotient and remainder of N by D (coefficient lists in the variable).
func (c *egCtx) divCoeffs(n, d []ast.Expr) (q, r []ast.Expr, ok bool) {
	r = append([]ast.Expr(nil), n...)
	dd := len(d) - 1
	if dd < 0 || c.isZero(d[dd]) {
		return nil, nil, false
	}
	if len(r)-1 < dd {
		return nil, r, true
	}
	q = make([]ast.Expr, len(r)-dd)
	for i := range q {
		q[i] = egNum(0)
	}
	for deg := len(r) - 1; deg >= dd; deg-- {
		coef, okS := c.simp(egDiv(r[deg], d[dd]))
		if !okS {
			return nil, nil, false
		}
		q[deg-dd] = coef
		for j := 0; j <= dd; j++ {
			v, okS := c.simp(egSub(r[deg-dd+j], egMul(coef, d[j])))
			if !okS {
				return nil, nil, false
			}
			r[deg-dd+j] = v
		}
	}
	r = r[:dd]
	if len(r) == 0 {
		r = []ast.Expr{egNum(0)}
	}
	return q, r, true
}

// evalCoeffs is sum p[i]*x^i as an expression.
func evalCoeffs(p []ast.Expr, x ast.Expr) ast.Expr {
	var sum ast.Expr
	for i, ci := range p {
		sum = egAdd(sum, egMul(ci, egPowInt(x, int64(i))))
	}
	if sum == nil {
		return egNum(0)
	}
	return sum
}

// cleanup removes what the construction leaves behind: exp(0), x^1, x^0, 1*x.
func (c *egCtx) cleanup(e ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: c.cleanup(n.Expr)}
	case *ast.BinaryExpr:
		l, r := c.cleanup(n.Left), c.cleanup(n.Right)
		switch n.Op {
		case ast.BinaryPow:
			if egIsNum(r, 1) {
				return l
			}
			if egIsNum(r, 0) {
				return egNum(1)
			}
		case ast.BinaryMul:
			return egMul(l, r)
		case ast.BinaryDiv:
			return egDiv(l, r)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = c.cleanup(a)
		}
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(args) == 1 {
			if !containsVariable(args[0], c.variable) && c.isZero(args[0]) {
				return egNum(1)
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}
