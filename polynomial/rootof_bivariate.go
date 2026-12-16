package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// rootof_bivariate.go: the dense bivariate polynomials P(x, y) in Q[x, y] behind the RootOf
// generator (rootof_generator.go, Ferratica-mjcof), and the reader that turns the AST of P
// into one. The reader accepts exactly the polynomials in the integration variable and the bound
// symbol with rational coefficients; everything else is rejected with an explicit message.

// maxRootOfPolyDegree bounds deg_x and deg_y of P and of every intermediate power while P is read.
// It is an input-size guard against expressions such as (x+y)^100000, not a mathematical
// restriction (CLAUDE.md §7: a RootOf generator of higher degree is declined with an explicit error,
// never approximated).
const maxRootOfPolyDegree = 256

// rootOfBivar holds P(x, y) densely: p[i][j] is the coefficient of y^i x^j. A canonical value has no
// trailing zero row and no trailing zero entry in a row; the zero polynomial is the empty slice.
type rootOfBivar [][]*big.Rat

func rootOfBivarConst(r *big.Rat) rootOfBivar {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	return rootOfBivar{{new(big.Rat).Set(r)}}
}

// rootOfBivarMonomial is y^i x^j.
func rootOfBivarMonomial(i, j int) rootOfBivar {
	row := make([]*big.Rat, j+1)
	for k := range row {
		row[k] = new(big.Rat)
	}
	row[j] = big.NewRat(1, 1)
	out := make(rootOfBivar, i+1)
	out[i] = row
	return out
}

func (p rootOfBivar) coeff(i, j int) *big.Rat {
	if i < 0 || i >= len(p) || j < 0 || j >= len(p[i]) || p[i][j] == nil {
		return new(big.Rat)
	}
	return p[i][j]
}

// trimmed returns p in canonical form (fresh slices; the entries are shared).
func (p rootOfBivar) trimmed() rootOfBivar {
	out := make(rootOfBivar, len(p))
	for i, row := range p {
		n := len(row)
		for n > 0 && (row[n-1] == nil || row[n-1].Sign() == 0) {
			n--
		}
		if n == 0 {
			continue
		}
		r := make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			if row[j] == nil {
				r[j] = new(big.Rat)
			} else {
				r[j] = row[j]
			}
		}
		out[i] = r
	}
	m := len(out)
	for m > 0 && len(out[m-1]) == 0 {
		m--
	}
	return out[:m]
}

func (p rootOfBivar) isZero() bool { return len(p.trimmed()) == 0 }

// degY is deg_y p, -1 for the zero polynomial.
func (p rootOfBivar) degY() int { return len(p.trimmed()) - 1 }

// degX is deg_x p, -1 for the zero polynomial.
func (p rootOfBivar) degX() int {
	d := -1
	for _, row := range p.trimmed() {
		if len(row)-1 > d {
			d = len(row) - 1
		}
	}
	return d
}

// row is the coefficient of y^i as a polynomial in x (ascending), nil when it is zero.
func (p rootOfBivar) row(i int) []*big.Rat {
	t := p.trimmed()
	if i < 0 || i >= len(t) {
		return nil
	}
	return t[i]
}

func rootOfBivarAdd(p, q rootOfBivar) rootOfBivar {
	n := len(p)
	if len(q) > n {
		n = len(q)
	}
	out := make(rootOfBivar, n)
	for i := 0; i < n; i++ {
		var a, b []*big.Rat
		if i < len(p) {
			a = p[i]
		}
		if i < len(q) {
			b = q[i]
		}
		m := len(a)
		if len(b) > m {
			m = len(b)
		}
		row := make([]*big.Rat, m)
		for j := 0; j < m; j++ {
			s := new(big.Rat)
			if j < len(a) && a[j] != nil {
				s.Add(s, a[j])
			}
			if j < len(b) && b[j] != nil {
				s.Add(s, b[j])
			}
			row[j] = s
		}
		out[i] = row
	}
	return out.trimmed()
}

func (p rootOfBivar) scale(r *big.Rat) rootOfBivar {
	if r == nil || r.Sign() == 0 {
		return nil
	}
	out := make(rootOfBivar, len(p))
	for i, row := range p {
		out[i] = make([]*big.Rat, len(row))
		for j, c := range row {
			v := new(big.Rat)
			if c != nil {
				v.Mul(c, r)
			}
			out[i][j] = v
		}
	}
	return out.trimmed()
}

func (p rootOfBivar) neg() rootOfBivar { return p.scale(big.NewRat(-1, 1)) }

func rootOfBivarMul(p, q rootOfBivar) rootOfBivar {
	p, q = p.trimmed(), q.trimmed()
	if len(p) == 0 || len(q) == 0 {
		return nil
	}
	out := make(rootOfBivar, len(p)+len(q)-1)
	for i, a := range p {
		for k, b := range q {
			if len(out[i+k]) < len(a)+len(b)-1 {
				grown := make([]*big.Rat, len(a)+len(b)-1)
				copy(grown, out[i+k])
				for t := range grown {
					if grown[t] == nil {
						grown[t] = new(big.Rat)
					}
				}
				out[i+k] = grown
			}
			for j, ca := range a {
				if ca == nil || ca.Sign() == 0 {
					continue
				}
				for l, cb := range b {
					if cb == nil || cb.Sign() == 0 {
						continue
					}
					out[i+k][j+l].Add(out[i+k][j+l], new(big.Rat).Mul(ca, cb))
				}
			}
		}
	}
	return out.trimmed()
}

// derivY is ∂p/∂y.
func (p rootOfBivar) derivY() rootOfBivar {
	t := p.trimmed()
	if len(t) <= 1 {
		return nil
	}
	out := make(rootOfBivar, len(t)-1)
	for i := 1; i < len(t); i++ {
		out[i-1] = make([]*big.Rat, len(t[i]))
		for j, c := range t[i] {
			out[i-1][j] = new(big.Rat).Mul(c, big.NewRat(int64(i), 1))
		}
	}
	return out.trimmed()
}

// evalX is p(x0, y) as the coefficients of a polynomial in y, ascending.
func (p rootOfBivar) evalX(x0 *big.Rat) []*big.Rat {
	t := p.trimmed()
	out := make([]*big.Rat, len(t))
	for i, row := range t {
		out[i] = evalPolyAtRat(row, x0)
	}
	return out
}

// equal reports p == q.
func (p rootOfBivar) equal(q rootOfBivar) bool {
	return rootOfBivarAdd(p, q.neg()).isZero()
}

// rootOfRatPolyToPolyMV is sum_j c[j] * v^j.
func rootOfRatPolyToPolyMV(c []*big.Rat, v string) *PolyMV {
	out := NewPolyZero()
	pow := NewPolyConst(big.NewRat(1, 1))
	vp := NewPolyVar(v)
	for j, cj := range c {
		if j > 0 {
			pow = pow.Mul(vp)
		}
		if cj == nil || cj.Sign() == 0 {
			continue
		}
		out = out.Add(pow.Mul(NewPolyConst(cj)))
	}
	return out
}

// rootOfRatPolyToPolyOverField is sum_j c[j] * v^j as a univariate PolyOverField.
func rootOfRatPolyToPolyOverField(c []*big.Rat, v string) *PolyOverField {
	out := NewPolyOverFieldZero()
	for j, cj := range c {
		if cj == nil || cj.Sign() == 0 {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(v, NewRationalConst(cj), j))
	}
	return out
}

// toPolyMV is p with x named xName and y named yName.
func (p rootOfBivar) toPolyMV(xName, yName string) *PolyMV {
	out := NewPolyZero()
	ypow := NewPolyConst(big.NewRat(1, 1))
	yv := NewPolyVar(yName)
	for i, row := range p.trimmed() {
		if i > 0 {
			ypow = ypow.Mul(yv)
		}
		if len(row) == 0 {
			continue
		}
		out = out.Add(rootOfRatPolyToPolyMV(row, xName).Mul(ypow))
	}
	return out
}

// toPolyOverField is p as a polynomial in yName whose coefficients are polynomials in xName.
func (p rootOfBivar) toPolyOverField(xName, yName string) *PolyOverField {
	out := NewPolyOverFieldZero()
	for i, row := range p.trimmed() {
		if len(row) == 0 {
			continue
		}
		coeff := NewRationalFunc(rootOfRatPolyToPolyMV(row, xName), NewPolyConst(big.NewRat(1, 1)))
		out = out.Add(NewPolyOverFieldMonomial(yName, coeff, i))
	}
	return out
}

// rootOfBivarFromPolyMV reads a PolyMV in at most the two variables xName, yName back into a rootOfBivar.
func rootOfBivarFromPolyMV(mv *PolyMV, xName, yName string) (rootOfBivar, error) {
	var out rootOfBivar
	for key, c := range polyMVToDense(mv) {
		i, j := 0, 0
		for v, e := range decodeMonomialKey(key) {
			switch v {
			case xName:
				j = e
			case yName:
				i = e
			default:
				return nil, fmt.Errorf("unexpected variable %s in a bivariate factor", v)
			}
		}
		out = rootOfBivarAdd(out, rootOfBivarMonomial(i, j).scale(c))
	}
	return out, nil
}

// format prints p as an expression the parser reads back to the same polynomial: terms by
// descending y-degree, then descending x-degree (y^5+y-x, y^2-x^2).
func (p rootOfBivar) format(xName, yName string) string {
	t := p.trimmed()
	var b strings.Builder
	first := true
	one := big.NewRat(1, 1)
	for i := len(t) - 1; i >= 0; i-- {
		for j := len(t[i]) - 1; j >= 0; j-- {
			c := t[i][j]
			if c == nil || c.Sign() == 0 {
				continue
			}
			var parts []string
			switch {
			case i == 1:
				parts = append(parts, yName)
			case i > 1:
				parts = append(parts, fmt.Sprintf("%s^%d", yName, i))
			}
			switch {
			case j == 1:
				parts = append(parts, xName)
			case j > 1:
				parts = append(parts, fmt.Sprintf("%s^%d", xName, j))
			}
			mono := strings.Join(parts, "*")
			abs := new(big.Rat).Abs(c)
			switch {
			case first && c.Sign() < 0:
				b.WriteString("-")
			case !first && c.Sign() < 0:
				b.WriteString("-")
			case !first:
				b.WriteString("+")
			}
			first = false
			switch {
			case mono == "":
				b.WriteString(abs.RatString())
			case abs.Cmp(one) == 0:
				b.WriteString(mono)
			default:
				b.WriteString(abs.RatString() + "*" + mono)
			}
		}
	}
	if first {
		return "0"
	}
	return b.String()
}

// rootOfPolyReader turns the AST of P into a rootOfBivar. xName is the integration variable and
// yName the bound symbol; an empty name matches no symbol, so the reader with both names empty
// reads rational constants only.
type rootOfPolyReader struct {
	xName, yName string
}

func (r rootOfPolyReader) read(e ast.Expr) (rootOfBivar, error) {
	switch n := e.(type) {
	case nil:
		return nil, fmt.Errorf("missing expression")
	case *ast.NumberLiteral:
		if n.Value == nil {
			return nil, fmt.Errorf("malformed number")
		}
		return rootOfBivarConst(n.Value), nil
	case *ast.Symbol:
		switch {
		case n.Name != "" && n.Name == r.yName:
			return rootOfBivarMonomial(1, 0), nil
		case n.Name != "" && n.Name == r.xName:
			return rootOfBivarMonomial(0, 1), nil
		}
		return nil, fmt.Errorf("the symbol %s is not allowed here", n.Name)
	case *ast.UnaryExpr:
		inner, err := r.read(n.Expr)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return inner.neg(), nil
		}
		return inner, nil
	case *ast.BinaryExpr:
		return r.readBinary(n)
	case *ast.CallExpr:
		name := "a function call"
		if n.Callee != nil {
			name = n.Callee.Name + "(...)"
		}
		return nil, fmt.Errorf("%s is not a polynomial", name)
	}
	return nil, fmt.Errorf("%s is not a polynomial with rational coefficients", ast.Format(e))
}

func (r rootOfPolyReader) readBinary(n *ast.BinaryExpr) (rootOfBivar, error) {
	left, err := r.read(n.Left)
	if err != nil {
		return nil, err
	}
	if n.Op == ast.BinaryPow {
		k, err := r.readExponent(n.Right)
		if err != nil {
			return nil, err
		}
		if dy, dx := left.degY(), left.degX(); dy*k > maxRootOfPolyDegree || dx*k > maxRootOfPolyDegree {
			return nil, fmt.Errorf("degree above the supported maximum %d", maxRootOfPolyDegree)
		}
		out := rootOfBivarConst(big.NewRat(1, 1))
		for ; k > 0; k-- {
			out = rootOfBivarMul(out, left)
		}
		return out, nil
	}
	right, err := r.read(n.Right)
	if err != nil {
		return nil, err
	}
	switch n.Op {
	case ast.BinaryAdd:
		return rootOfBivarAdd(left, right), nil
	case ast.BinarySub:
		return rootOfBivarAdd(left, right.neg()), nil
	case ast.BinaryMul:
		if left.degY()+right.degY() > maxRootOfPolyDegree || left.degX()+right.degX() > maxRootOfPolyDegree {
			return nil, fmt.Errorf("degree above the supported maximum %d", maxRootOfPolyDegree)
		}
		return rootOfBivarMul(left, right), nil
	case ast.BinaryDiv:
		c, ok := right.constant()
		if !ok {
			return nil, fmt.Errorf("division by %s, which is not a rational number", ast.Format(n.Right))
		}
		if c.Sign() == 0 {
			return nil, fmt.Errorf("division by zero")
		}
		return left.scale(new(big.Rat).Inv(c)), nil
	}
	return nil, fmt.Errorf("unsupported operator in %s", ast.Format(n))
}

// readExponent reads a power's exponent, which must be a natural number.
func (r rootOfPolyReader) readExponent(e ast.Expr) (int, error) {
	v, err := rootOfPolyReader{}.read(e)
	if err != nil {
		return 0, fmt.Errorf("exponent %s is not a natural number", ast.Format(e))
	}
	c, ok := v.constant()
	if !ok || !c.IsInt() || c.Sign() < 0 || c.Num().Cmp(big.NewInt(maxRootOfPolyDegree)) > 0 {
		return 0, fmt.Errorf("exponent %s is not a natural number at most %d", ast.Format(e), maxRootOfPolyDegree)
	}
	return int(c.Num().Int64()), nil
}

// constant returns the value of a polynomial of degree 0 in both variables.
func (p rootOfBivar) constant() (*big.Rat, bool) {
	t := p.trimmed()
	switch {
	case len(t) == 0:
		return new(big.Rat), true
	case len(t) == 1 && len(t[0]) == 1:
		return new(big.Rat).Set(t[0][0]), true
	}
	return nil, false
}

// readRootOfRational reads a selector argument, which must be a rational number.
func readRootOfRational(e ast.Expr) (*big.Rat, error) {
	v, err := rootOfPolyReader{}.read(e)
	if err != nil {
		return nil, err
	}
	c, ok := v.constant()
	if !ok {
		return nil, fmt.Errorf("%s is not a rational number", ast.Format(e))
	}
	return c, nil
}
