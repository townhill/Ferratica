package polynomial

// First-order linear systems with constant coefficients,
//
//	M*x' + N*x + g(t) = 0     (M, N rational n-by-n matrices, M invertible),
//
// that is x' = A*x + b(t) with A = -M^-1*N and b = -M^-1*g.
//
// Sources, read on the rendered pages:
//
//   - E. A. Coddington, N. Levinson, Theory of Ordinary Differential Equations (1955), Ch. 3
//     sec. 4: Theorem 4.1 (p. 75), exp(t*A) is a fundamental matrix of x' = A*x, and (4.3)
//     (p. 76) the solution with x(tau) = xi is exp((t - tau)*A)*xi. Sec. 2, Theorem 2.2
//     (p. 69): a solution matrix is fundamental if and only if its determinant is not zero at
//     one point. Sec. 6, Theorem 6.1 (p. 83): uniqueness for the scalar equation of order n.
//   - E. Kreyszig, Advanced Engineering Mathematics, 10th ed. (2011), sec. 4.3 (p. 140): the
//     solutions x^(k)*exp(lambda_k*t) from eigenvectors (4), a basis when A has n linearly
//     independent eigenvectors, in particular n different eigenvalues (Theorem 1); complex
//     eigenvalues give real solutions through the real and imaginary parts.
//
// The homogeneous solution is built in one of two ways.
//
// Different eigenvalues (the characteristic polynomial is squarefree): Kreyszig's (4). For an
// eigenvalue l an eigenvector is a nonzero column of adj(l*I - A), because
// (l*I - A)*adj(l*I - A) = p(l)*I = 0. A real l gives v*exp(l*t); a pair a +- b*i with
// v = p + i*q gives exp(a*t)*(p*cos(b*t) - q*sin(b*t)) and exp(a*t)*(p*sin(b*t) + q*cos(b*t)).
//
// Repeated eigenvalues, all in Q(i): the matrix exp(t*A) of Theorem 4.1, computed exactly as
//
//	exp(t*A) = sum_{k < n} phi_k(t)*A^k,   phi_k = sum_{j > k} c_j*g^(j-k-1),
//
// where p(r) = sum c_j*r^j is the characteristic polynomial and g the solution of p(D)g = 0
// with g(0) = ... = g^(n-2)(0) = 0, g^(n-1)(0) = 1 (dsCCKernel). This formula is a derivation of
// this file, not a quotation: both sides satisfy p(D)X = 0 (the left by Cayley-Hamilton) with
// the same derivatives A^j at 0 for j < n, so they agree by Theorem 6.1. It is therefore not
// relied on: the matrix X it gives is accepted only after X(0) = I and X' = A*X have been
// checked exactly in the exponential-polynomial ring, which with Theorems 2.2 and 4.1 is what
// makes X the fundamental matrix exp(t*A).
//
// A repeated eigenvalue outside Q(i) is declined.
//
// A particular solution, for b a vector of exponential polynomials: with w_j any solution of
// p(D)w_j = b_j (dsCCSolveExpPoly), x_p = adj(D*I - A)*w, because
// (D*I - A)*adj(D*I - A) = p(D)*I in the commutative ring Q[D]. It is checked exactly too.
//
// Every solution returned is also substituted into the equations as they were entered and
// checked numerically, like the solutions of the scalar solver.

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"regexp"
	"sort"
	"strings"

	"ferratica/ast"
)

// dsolveSystemMaxSize bounds the number of equations: determinants are expanded by minors.
const dsolveSystemMaxSize = 6

// DSolveSystemSolution is the solution of a system of differential equations.
type DSolveSystemSolution struct {
	Type      string   // the family that was recognised
	Order     int      // the highest order of a derivative in the equations
	Functions []string // the unknown functions, as given
	Solutions []string // one expression per function, in the same order
	Constants []string // the arbitrary constants left in Solutions
	// Conditions are the relations between the symbols of the equations under which Solutions hold.
	Conditions []string
}

type dsRatMatrix [][]*big.Rat

func dsRatIdentity(n int) dsRatMatrix {
	m := make(dsRatMatrix, n)
	for i := range m {
		m[i] = make([]*big.Rat, n)
		for j := range m[i] {
			m[i][j] = new(big.Rat)
		}
		m[i][i].SetInt64(1)
	}
	return m
}

func (a dsRatMatrix) mul(b dsRatMatrix) dsRatMatrix {
	n := len(a)
	out := make(dsRatMatrix, n)
	for i := range out {
		out[i] = make([]*big.Rat, len(b[0]))
		for j := range out[i] {
			sum := new(big.Rat)
			for k := 0; k < len(b); k++ {
				sum.Add(sum, new(big.Rat).Mul(a[i][k], b[k][j]))
			}
			out[i][j] = sum
		}
	}
	return out
}

// inverse is the inverse by Gauss-Jordan elimination, or false for a singular matrix.
func (a dsRatMatrix) inverse() (dsRatMatrix, bool) {
	n := len(a)
	w := make(dsRatMatrix, n)
	id := dsRatIdentity(n)
	for i := range w {
		w[i] = make([]*big.Rat, 2*n)
		for j := 0; j < n; j++ {
			w[i][j] = new(big.Rat).Set(a[i][j])
			w[i][n+j] = id[i][j]
		}
	}
	for col := 0; col < n; col++ {
		pivot := -1
		for r := col; r < n; r++ {
			if w[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			return nil, false
		}
		w[col], w[pivot] = w[pivot], w[col]
		inv := new(big.Rat).Inv(w[col][col])
		for j := range w[col] {
			w[col][j] = new(big.Rat).Mul(w[col][j], inv)
		}
		for r := 0; r < n; r++ {
			if r == col || w[r][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(w[r][col])
			for j := range w[r] {
				w[r][j] = new(big.Rat).Sub(w[r][j], new(big.Rat).Mul(f, w[col][j]))
			}
		}
	}
	out := make(dsRatMatrix, n)
	for i := range out {
		out[i] = w[i][n:]
	}
	return out, true
}

func dsRPAdd(a, b []*big.Rat) []*big.Rat {
	if len(a) < len(b) {
		a, b = b, a
	}
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Set(a[i])
		if i < len(b) {
			out[i].Add(out[i], b[i])
		}
	}
	return out
}

func dsRPNeg(a []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(a))
	for i := range a {
		out[i] = new(big.Rat).Neg(a[i])
	}
	return out
}

// dsRPDet is the determinant of a square matrix of polynomials, expanded along the first row.
func dsRPDet(m [][][]*big.Rat) []*big.Rat {
	n := len(m)
	if n == 0 {
		return []*big.Rat{big.NewRat(1, 1)}
	}
	if n == 1 {
		return m[0][0]
	}
	total := []*big.Rat{new(big.Rat)}
	for j := 0; j < n; j++ {
		if len(dsRPTrim(m[0][j])) == 1 && m[0][j][0].Sign() == 0 {
			continue
		}
		term := dsRPMul(m[0][j], dsRPDet(dsRPMinor(m, 0, j)))
		if j%2 == 1 {
			term = dsRPNeg(term)
		}
		total = dsRPAdd(total, term)
	}
	return total
}

func dsRPMinor(m [][][]*big.Rat, row, col int) [][][]*big.Rat {
	var out [][][]*big.Rat
	for i := range m {
		if i == row {
			continue
		}
		var r [][]*big.Rat
		for j := range m[i] {
			if j != col {
				r = append(r, m[i][j])
			}
		}
		out = append(out, r)
	}
	return out
}

// dsSystemCharacteristic returns p(l) = det(l*I - A) and adj(l*I - A), whose entry (i, j) is
// (-1)^(i+j) times the minor of l*I - A without row j and column i.
func dsSystemCharacteristic(a dsRatMatrix) ([]*big.Rat, [][][]*big.Rat) {
	n := len(a)
	m := make([][][]*big.Rat, n)
	for i := range m {
		m[i] = make([][]*big.Rat, n)
		for j := range m[i] {
			m[i][j] = []*big.Rat{new(big.Rat).Neg(a[i][j])}
			if i == j {
				m[i][j] = append(m[i][j], big.NewRat(1, 1))
			}
		}
	}
	adj := make([][][]*big.Rat, n)
	for i := range adj {
		adj[i] = make([][]*big.Rat, n)
		for j := range adj[i] {
			minor := dsRPDet(dsRPMinor(m, j, i))
			if (i+j)%2 == 1 {
				minor = dsRPNeg(minor)
			}
			adj[i][j] = dsRPTrim(minor)
		}
	}
	return dsRPTrim(dsRPDet(m)), adj
}

// dsolveSystemAtoms replaces the unknown functions and their first derivatives in e by the
// symbols values[j] and derivatives[j]. A derivative of higher order, or a function evaluated
// at something other than the variable, is an error.
func dsolveSystemAtoms(e ast.Expr, names []string, variable string, values, derivatives []string) (ast.Expr, error) {
	if base, order, ok := matchDiffCall(e, variable); ok {
		for j, name := range names {
			if isDependentAtom(base, name, variable) {
				if order != 1 {
					return nil, fmt.Errorf("a derivative of %s of order %d appears; only first-order systems are solved", name, order)
				}
				return &ast.Symbol{Name: derivatives[j]}, nil
			}
		}
	}
	for j, name := range names {
		if isDependentAtom(e, name, variable) {
			return &ast.Symbol{Name: values[j]}, nil
		}
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		inner, err := dsolveSystemAtoms(n.Expr, names, variable, values, derivatives)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		left, err := dsolveSystemAtoms(n.Left, names, variable, values, derivatives)
		if err != nil {
			return nil, err
		}
		right, err := dsolveSystemAtoms(n.Right, names, variable, values, derivatives)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		if n.Callee != nil && containsString(names, n.Callee.Name) {
			return nil, fmt.Errorf("%s is evaluated at something other than %s", n.Callee.Name, variable)
		}
		args := make([]ast.Expr, len(n.Args))
		for i, arg := range n.Args {
			var err error
			if args[i], err = dsolveSystemAtoms(arg, names, variable, values, derivatives); err != nil {
				return nil, err
			}
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}, nil
	}
	return e, nil
}

// dsSystemTerm writes coefficient*body as a signed term, for a rational coefficient.
func dsSystemTerm(c *big.Rat, body string) dsSigned {
	if c.Sign() == 0 {
		return dsSigned{}
	}
	abs := new(big.Rat).Abs(c)
	text := body
	switch {
	case body == "1":
		text = formatRat(abs)
	case abs.Cmp(big.NewRat(1, 1)) != 0:
		text = formatRat(abs) + "*" + body
	}
	return dsSigned{negative: c.Sign() < 0, body: text}
}

// dsSystemPrimitive scales rational vectors by one positive rational so that their entries are
// integers without a common factor.
func dsSystemPrimitive(vectors ...[]*big.Rat) {
	lcm, gcd := big.NewInt(1), new(big.Int)
	for _, v := range vectors {
		for _, x := range v {
			if x.Sign() == 0 {
				continue
			}
			d := x.Denom()
			lcm.Mul(lcm, new(big.Int).Quo(d, new(big.Int).GCD(nil, nil, lcm, d)))
		}
	}
	for _, v := range vectors {
		for _, x := range v {
			gcd.GCD(nil, nil, gcd, new(big.Int).Abs(new(big.Int).Quo(new(big.Int).Mul(x.Num(), lcm), x.Denom())))
		}
	}
	if gcd.Sign() == 0 {
		return
	}
	scale := new(big.Rat).SetFrac(lcm, gcd)
	for _, v := range vectors {
		for _, x := range v {
			x.Mul(x, scale)
		}
	}
}

// dsSystemConstantText simplifies a constant expression and writes it as a tidy sum.
func dsSystemConstantText(text string) string {
	if simple, err := SimplifyAutoString(text); err == nil && strings.TrimSpace(simple) != "" {
		text = simple
	}
	if tidy, ok := dsolveTidySum(text, ""); ok {
		text = tidy
	}
	return text
}

// dsSystemScaled is coefficient*body as a signed term, for a coefficient given as a text;
// negate flips its sign.
func dsSystemScaled(coefficient string, negate bool, body string) dsSigned {
	if coefficient == "0" || coefficient == "" {
		return dsSigned{}
	}
	term := dsSignedText(coefficient)
	term.negative = term.negative != negate
	switch {
	case term.body == "1":
		term.body = body
	case body != "1":
		term.body += "*" + body
	}
	return term
}

// dsSystemPowerParts are the real and imaginary parts of (a + b*i)^k as texts in a and b.
func dsSystemPowerParts(a, b string, k int) (re, im []dsSigned) {
	power := func(base string, e int) string {
		switch e {
		case 0:
			return ""
		case 1:
			return dsWrapSum(base)
		}
		return fmt.Sprintf("%s^%d", dsWrapSum(base), e)
	}
	for j := 0; j <= k; j++ {
		factors := []string{}
		if c := new(big.Int).Binomial(int64(k), int64(j)); c.Cmp(big.NewInt(1)) != 0 {
			factors = append(factors, c.String())
		}
		for _, f := range []string{power(a, k-j), power(b, j)} {
			if f != "" {
				factors = append(factors, f)
			}
		}
		body := strings.Join(factors, "*")
		if body == "" {
			body = "1"
		}
		term := dsSigned{negative: j%4 >= 2, body: body}
		if j%2 == 0 {
			re = append(re, term)
		} else {
			im = append(im, term)
		}
	}
	return re, im
}

// dsolveSystemEigenColumns are the n solutions of Kreyszig's (4) for different eigenvalues:
// columns[c][i] is component i of solution c, as a text.
func dsolveSystemEigenColumns(adj [][][]*big.Rat, roots []dsCCRoot, variable string) ([][]string, error) {
	n := len(adj)
	var columns [][]string
	for _, root := range roots {
		basis := dsolveCCBasisTexts([]dsCCRoot{root}, "", variable)
		if lambda, ok := root.gaussian(); ok {
			// Exact: the first nonzero column of adj(lambda*I - A).
			var re, im []*big.Rat
			for col := 0; col < n && re == nil; col++ {
				v := make([]dsGQ, n)
				zero := true
				for i := 0; i < n; i++ {
					value := dsGQInt(0)
					for k := len(adj[i][col]) - 1; k >= 0; k-- {
						value = value.mul(lambda).add(dsGQRat(adj[i][col][k]))
					}
					v[i] = value
					zero = zero && value.isZero()
				}
				if zero {
					continue
				}
				re, im = make([]*big.Rat, n), make([]*big.Rat, n)
				for i := range v {
					re[i], im[i] = v[i].re, v[i].im
				}
			}
			if re == nil {
				return nil, fmt.Errorf("no eigenvector was found for the eigenvalue %s", root.re)
			}
			dsSystemPrimitive(re, im)
			if !root.isPair() {
				column := make([]string, n)
				for i := range column {
					column[i] = dsSignedSum([]dsSigned{dsSystemTerm(re[i], basis[0])})
				}
				columns = append(columns, column)
				continue
			}
			first, second := make([]string, n), make([]string, n)
			for i := 0; i < n; i++ {
				first[i] = dsSignedSum([]dsSigned{dsSystemTerm(re[i], basis[0]), dsSystemTerm(new(big.Rat).Neg(im[i]), basis[1])})
				second[i] = dsSignedSum([]dsSigned{dsSystemTerm(re[i], basis[1]), dsSystemTerm(im[i], basis[0])})
			}
			columns = append(columns, first, second)
			continue
		}
		// An eigenvalue with radicals: the column of adj(lambda*I - A) that is largest
		// numerically, with its entries written as polynomials in the eigenvalue.
		lambda := complex(root.approxRe, root.approxIm)
		best, bestNorm := -1, 0.0
		for col := 0; col < n; col++ {
			norm := 0.0
			for i := 0; i < n; i++ {
				value := complex(0, 0)
				for k := len(adj[i][col]) - 1; k >= 0; k-- {
					value = value*lambda + complex(dsRatFloat(adj[i][col][k]), 0)
				}
				norm += cmplx.Abs(value)
			}
			if norm > bestNorm {
				best, bestNorm = col, norm
			}
		}
		if best < 0 || bestNorm < 1e-9 || math.IsNaN(bestNorm) {
			return nil, fmt.Errorf("no eigenvector was found for the eigenvalue %s", root.re)
		}
		re, im := make([]string, n), make([]string, n)
		for i := 0; i < n; i++ {
			var reTerms, imTerms []dsSigned
			for k, c := range adj[i][best] {
				if c.Sign() == 0 {
					continue
				}
				partsRe, partsIm := dsSystemPowerParts(root.re, root.im, k)
				if !root.isPair() {
					partsRe, partsIm = partsRe[:1], nil
				}
				scale := func(parts []dsSigned) []dsSigned {
					out := make([]dsSigned, len(parts))
					for j, part := range parts {
						out[j] = dsSystemTerm(c, part.body)
						out[j].negative = out[j].negative != part.negative
					}
					return out
				}
				reTerms = append(reTerms, scale(partsRe)...)
				imTerms = append(imTerms, scale(partsIm)...)
			}
			re[i] = dsSystemConstantText(dsSignedSum(reTerms))
			im[i] = dsSystemConstantText(dsSignedSum(imTerms))
		}
		if !root.isPair() {
			column := make([]string, n)
			for i := range column {
				column[i] = dsSignedSum([]dsSigned{dsSystemScaled(re[i], false, basis[0])})
			}
			columns = append(columns, column)
			continue
		}
		first, second := make([]string, n), make([]string, n)
		for i := 0; i < n; i++ {
			first[i] = dsSignedSum([]dsSigned{dsSystemScaled(re[i], false, basis[0]), dsSystemScaled(im[i], true, basis[1])})
			second[i] = dsSignedSum([]dsSigned{dsSystemScaled(re[i], false, basis[1]), dsSystemScaled(im[i], false, basis[0])})
		}
		columns = append(columns, first, second)
	}
	return columns, nil
}

// dsolveSystemExponentialColumns are the columns of exp(t*A) when every eigenvalue is in Q(i),
// checked exactly: X(0) = I and X' = A*X.
func dsolveSystemExponentialColumns(a dsRatMatrix, p []*big.Rat, roots []dsCCRoot, variable string) ([][]string, error) {
	n := len(a)
	g, ok := dsCCKernel(p, roots)
	if !ok {
		return nil, fmt.Errorf("a repeated characteristic root of %s is not a rational or Gaussian rational number: that case is not solved for systems", dsRPText(p))
	}
	derivatives := []*dsExpPoly{g}
	for k := 1; k < n; k++ {
		derivatives = append(derivatives, derivatives[k-1].deriv())
	}
	x := make([][]*dsExpPoly, n)
	for i := range x {
		x[i] = make([]*dsExpPoly, n)
		for j := range x[i] {
			x[i][j] = newDsExpPoly()
		}
	}
	power := dsRatIdentity(n)
	for k := 0; k < n; k++ {
		phi := newDsExpPoly()
		for j := k + 1; j <= n; j++ {
			phi = phi.add(derivatives[j-k-1].scale(dsGQRat(p[j])))
		}
		for i := 0; i < n; i++ {
			for j := 0; j < n; j++ {
				x[i][j] = x[i][j].add(phi.scale(dsGQRat(power[i][j])))
			}
		}
		power = power.mul(a)
	}
	columns := make([][]string, n)
	for j := 0; j < n; j++ {
		columns[j] = make([]string, n)
		for i := 0; i < n; i++ {
			want := dsGQInt(0)
			if i == j {
				want = dsGQInt(1)
			}
			rhs := newDsExpPoly()
			for k := 0; k < n; k++ {
				rhs = rhs.add(x[k][j].scale(dsGQRat(a[i][k])))
			}
			if !x[i][j].valueAtZero().equal(want) || !x[i][j].deriv().equal(rhs) {
				return nil, fmt.Errorf("the matrix exponential of the system could not be confirmed")
			}
			text, ok := x[i][j].realString(variable)
			if !ok {
				return nil, fmt.Errorf("the matrix exponential of the system has no real form here")
			}
			columns[j][i] = text
		}
	}
	return columns, nil
}

// dsolveSystemParticular is x_p = adj(D*I - A)*w with p(D)w_j = b_j, checked exactly:
// x_p' = A*x_p + b.
func dsolveSystemParticular(a dsRatMatrix, p []*big.Rat, adj [][][]*big.Rat, forcing []*dsExpPoly, variable string) ([]string, error) {
	n := len(a)
	w := make([]*dsExpPoly, n)
	for j, f := range forcing {
		w[j] = newDsExpPoly()
		if f.isZero() {
			continue
		}
		solved, ok := dsCCSolveExpPoly(p, f)
		if !ok {
			return nil, fmt.Errorf("no particular solution was found for the forcing terms")
		}
		w[j] = solved
	}
	xp := make([]*dsExpPoly, n)
	for i := range xp {
		xp[i] = newDsExpPoly()
		for j := range w {
			xp[i] = xp[i].add(w[j].applyOperator(adj[i][j]))
		}
	}
	out := make([]string, n)
	for i := range xp {
		rhs := forcing[i]
		for k := 0; k < n; k++ {
			rhs = rhs.add(xp[k].scale(dsGQRat(a[i][k])))
		}
		if !xp[i].deriv().equal(rhs) {
			return nil, fmt.Errorf("the particular solution of the system could not be confirmed")
		}
		text, ok := xp[i].realString(variable)
		if !ok {
			return nil, fmt.Errorf("the particular solution of the system has no real form here")
		}
		out[i] = text
	}
	return out, nil
}

// dsSystemLeadingRat matches a single product that starts with a rational number.
var dsSystemLeadingRat = regexp.MustCompile(`^([0-9]+(?:/[0-9]+)?)\*(.+)$`)

// dsSystemTimesConstant writes constant*text: "2*C1*exp(t)" for one product, "C1*(a + b)" for
// a sum, "" for zero. A negative product keeps its sign in front.
func dsSystemTimesConstant(constant, text string) string {
	sign := ""
	if rest, ok := strings.CutPrefix(text, "-"); ok && !strings.ContainsAny(dsStripParens(rest), "+-") {
		sign, text = "-", rest
	}
	switch {
	case text == "0":
		return ""
	case text == "1":
		return sign + constant
	case strings.ContainsAny(dsStripParens(text), "+-"):
		return constant + "*(" + text + ")"
	}
	if m := dsSystemLeadingRat.FindStringSubmatch(text); m != nil && !strings.HasPrefix(m[2], "sqrt(") && !strings.HasPrefix(m[2], "cbrt(") {
		return sign + m[1] + "*" + constant + "*" + m[2]
	}
	return sign + constant + "*" + text
}

// dsolveSystemCheck substitutes the solutions into the residuals and evaluates them at several
// points, as dsolveCheckSolution does for one equation.
func dsolveSystemCheck(residuals []ast.Expr, names []string, variable string, solutions []string) error {
	var all []string
	substituted := append([]ast.Expr(nil), residuals...)
	for j, name := range names {
		parsed, err := parseStandaloneExpr(solutions[j])
		if err != nil {
			return fmt.Errorf("cannot read the candidate solution for %s: %v", name, err)
		}
		derivs := []ast.Expr{parsed}
		for i := range substituted {
			if substituted[i], err = dsolveSubstituteSolution(substituted[i], name, variable, &derivs); err != nil {
				return fmt.Errorf("the solution could not be checked: %v", err)
			}
		}
		for _, d := range derivs {
			all = append(all, ast.Format(d))
		}
	}
	texts := make([]string, len(substituted))
	for i, e := range substituted {
		texts[i] = ast.Format(e)
	}
	point := dsolveGenericBindings(variable, append(append([]string(nil), texts...), all...)...)
	checked := 0
	for _, x := range []complex128{0.3719, 1.1327, 2.4113, -0.8341, 3.7729, complex(0.6113, 0.4507)} {
		point[variable] = x
		scale, ok := 1.0, true
		for _, text := range all {
			v, good := dsolveNumericValue(text, variable, point)
			if !good {
				ok = false
				break
			}
			scale += cmplx.Abs(v)
		}
		if !ok {
			continue
		}
		for i, text := range texts {
			r, good := dsolveNumericValue(text, variable, point)
			if !good {
				ok = false
				break
			}
			if cmplx.Abs(r) > 1e-9*scale {
				return fmt.Errorf("internal check failed: the candidate solution does not satisfy equation %d at %s = %v", i+1, variable, x)
			}
		}
		if ok {
			checked++
		}
	}
	if checked < 2 {
		return fmt.Errorf("the candidate solution could not be checked numerically")
	}
	return nil
}

// dsSystemCondition is the condition names[function](point) = value.
type dsSystemCondition struct {
	function     int
	point, value string
}

// dsolveSystemConditionCheck evaluates the solutions at the points of the conditions.
func dsolveSystemConditionCheck(conditions []dsSystemCondition, names []string, variable string, solutions []string) error {
	for _, c := range conditions {
		at, err := SubsExprString(solutions[c.function], map[string]string{variable: "(" + c.point + ")"})
		if err != nil {
			return err
		}
		difference := "(" + at + ") - (" + c.value + ")"
		point := dsolveGenericBindings(variable, difference)
		got, ok := dsolveNumericValue(difference, variable, point)
		want, okWant := dsolveNumericValue(c.value, variable, point)
		if !ok || !okWant || cmplx.Abs(got) > 1e-9*(1+cmplx.Abs(want)) {
			return fmt.Errorf("no solution of the system satisfies %s(%s) = %s", names[c.function], c.point, c.value)
		}
	}
	return nil
}

// dsSystemBeyondRational is the reason why the arithmetic with rational numbers of this file does
// not reach a system: symbols among the coefficients or in the forcing terms, or a repeated
// irrational eigenvalue. Such a system is tried again with symbols (dsolve_system_symbolic.go).
type dsSystemBeyondRational struct{ error }

// dsSystemEquations is a system as it was read.
type dsSystemEquations struct {
	names               []string // the unknown functions
	residuals           []ast.Expr
	flat                []ast.Expr // the residuals with symbols for the functions and derivatives
	values, derivatives []string   // those symbols
}

// DSolveLinearSystemString solves a linear system with constant coefficients for the functions (of
// variable) named in functions. Each condition is "x(t0) = value" for one of the functions, or
// "x'(t0) = value" for a derivative below the highest one of that function. Coefficients may hold symbols; the answer then states what it needs of them in
// Conditions.
func DSolveLinearSystemString(equations, functions []string, variable string, conditions []string) (*DSolveSystemSolution, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	if res, ok, err := dsolveSystemOfHigherOrder(equations, functions, variable, conditions); ok {
		return res, err
	}
	system, err := dsolveSystemRead(equations, functions, variable)
	if err != nil {
		return nil, err
	}
	res, err := dsolveRationalSystem(system, variable, conditions)
	var beyond dsSystemBeyondRational
	if errors.As(err, &beyond) {
		res, err = dsolveSymbolicSystem(system, variable, conditions, beyond.error)
	}
	if err != nil {
		return nil, err
	}
	res.Order = 1
	return res, nil
}

func dsolveSystemRead(equations, functions []string, variable string) (*dsSystemEquations, error) {
	n := len(functions)
	if n == 0 {
		return nil, fmt.Errorf("no unknown function was named")
	}
	if len(equations) != n {
		return nil, fmt.Errorf("%d equation(s) for %d unknown function(s): a system needs as many equations as functions", len(equations), n)
	}
	if n > dsolveSystemMaxSize {
		return nil, fmt.Errorf("systems of more than %d equations are not solved here", dsolveSystemMaxSize)
	}
	names := make([]string, n)
	for j, f := range functions {
		name, err := parseDependentFunctionName(f, variable)
		if err != nil {
			return nil, err
		}
		if name == variable || containsString(names[:j], name) {
			return nil, fmt.Errorf("the functions must have different names, none of them %s", variable)
		}
		names[j] = name
	}
	residuals := make([]ast.Expr, n)
	all := variable + " " + strings.Join(names, " ")
	for i, eq := range equations {
		residual, err := dsolveReadEquation(eq, names, variable)
		var elsewhere dsolveElsewhereError
		if errors.As(err, &elsewhere) {
			return nil, fmt.Errorf("equation %d: %w", i+1, err)
		}
		if err != nil {
			return nil, fmt.Errorf("cannot read equation %d: %v", i+1, err)
		}
		if symbols, _, err := ExprSymbolsString(ast.Format(residual)); err == nil {
			for _, s := range symbols {
				if dsolveConstantName.MatchString(s) {
					return nil, fmt.Errorf("the equations use the name %s, which the solution needs for an arbitrary constant", s)
				}
			}
		}
		if holdsImpulse(residual, variable) {
			return nil, impulseDeclined("equation %d of the system has an impulse, which only single equations can have", i+1)
		}
		residuals[i] = residual
		all += " " + ast.Format(residual)
	}
	values, derivatives := make([]string, n), make([]string, n)
	for j := range names {
		values[j] = dsolveFreshSymbol(all, fmt.Sprintf("dsv%d", j))
		derivatives[j] = dsolveFreshSymbol(all, fmt.Sprintf("dsd%d", j))
	}
	flat := make([]ast.Expr, n)
	for i, residual := range residuals {
		var err error
		if flat[i], err = dsolveSystemAtoms(residual, names, variable, values, derivatives); err != nil {
			return nil, fmt.Errorf("equation %d: %v", i+1, err)
		}
	}
	return &dsSystemEquations{names, residuals, flat, values, derivatives}, nil
}

// at is equation i with the symbol chosen set to 1 and the other functions and derivatives to 0.
func (s *dsSystemEquations) at(i int, chosen string) ast.Expr {
	e := cloneExprAST(s.flat[i])
	for _, name := range append(append([]string(nil), s.values...), s.derivatives...) {
		value := new(big.Rat)
		if name == chosen {
			value.SetInt64(1)
		}
		e = substituteSymbolAST(e, name, &ast.NumberLiteral{Value: value})
	}
	return e
}

// dsolveRationalSystem solves a system whose coefficients are rational numbers.
func dsolveRationalSystem(system *dsSystemEquations, variable string, conditions []string) (*DSolveSystemSolution, error) {
	names, residuals, values, derivatives := system.names, system.residuals, system.values, system.derivatives
	n := len(names)
	m, nn := make(dsRatMatrix, n), make(dsRatMatrix, n)
	free := make([]ast.Expr, n)
	for i, flat := range system.flat {
		var err error
		at := func(chosen string) ast.Expr { return system.at(i, chosen) }
		free[i] = dsolveFoldConstants(at(""))
		linear := ast.Expr(cloneExprAST(free[i]))
		coefficient := func(symbol string) (*big.Rat, error) {
			diff := &ast.BinaryExpr{Op: ast.BinarySub, Left: at(symbol), Right: cloneExprAST(free[i])}
			r, ok := dsolveParseRat(simplifyStandaloneFormattedExpr(diff, variable))
			if !ok {
				return nil, dsSystemBeyondRational{fmt.Errorf("equation %d is not linear with constant rational coefficients in the unknown functions and their derivatives", i+1)}
			}
			linear = &ast.BinaryExpr{Op: ast.BinaryAdd, Left: linear,
				Right: &ast.BinaryExpr{Op: ast.BinaryMul, Left: &ast.NumberLiteral{Value: r}, Right: &ast.Symbol{Name: symbol}}}
			return r, nil
		}
		m[i], nn[i] = make([]*big.Rat, n), make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			if m[i][j], err = coefficient(derivatives[j]); err != nil {
				return nil, err
			}
			if nn[i][j], err = coefficient(values[j]); err != nil {
				return nil, err
			}
		}
		rest := &ast.BinaryExpr{Op: ast.BinarySub, Left: flat, Right: linear}
		if !dsolveExprIsZero(simplifyStandaloneFormattedExpr(rest, variable), variable) {
			return nil, fmt.Errorf("equation %d is not linear in the unknown functions and their derivatives", i+1)
		}
	}
	inverse, ok := m.inverse()
	if !ok {
		return nil, fmt.Errorf("the equations do not determine the derivatives of the unknown functions: the matrix of their coefficients is singular")
	}
	a := inverse.mul(nn)
	for i := range a {
		for j := range a[i] {
			a[i][j].Neg(a[i][j])
		}
	}
	p, adj := dsSystemCharacteristic(a)
	roots, err := dsolveCCRoots(p)
	if err != nil {
		return nil, dsSystemBeyondRational{err}
	}
	simple := true
	for _, r := range roots {
		simple = simple && r.mult == 1
	}
	var columns [][]string
	if simple {
		columns, err = dsolveSystemEigenColumns(adj, roots, variable)
	} else {
		columns, err = dsolveSystemExponentialColumns(a, p, roots, variable)
	}
	if err != nil {
		return nil, dsSystemBeyondRational{err}
	}
	if len(columns) != n {
		return nil, fmt.Errorf("found %d of the %d solutions of the homogeneous system", len(columns), n)
	}
	// b = -M^-1*g, as exponential polynomials.
	forcing := make([]*dsExpPoly, n)
	forced := false
	for i := range forcing {
		forcing[i] = newDsExpPoly()
		for j := 0; j < n; j++ {
			if inverse[i][j].Sign() == 0 {
				continue
			}
			if text := simplifyStandaloneFormattedExpr(free[j], variable); symbolicIsZero(text) {
				continue
			}
			g, ok := dsExpPolyFromAST(free[j], variable)
			if !ok {
				return nil, dsSystemBeyondRational{fmt.Errorf("the forcing term %s of equation %d is not a sum of polynomials times exponentials, sines and cosines with rational rates: other forcing terms are not solved for systems", simplifyStandaloneFormattedExpr(&ast.UnaryExpr{Op: ast.UnaryMinus, Expr: free[j]}, variable), j+1)}
			}
			forcing[i] = forcing[i].add(g.scale(dsGQRat(new(big.Rat).Neg(inverse[i][j]))))
		}
		forced = forced || !forcing[i].isZero()
	}
	var particular []string
	if forced {
		if particular, err = dsolveSystemParticular(a, p, adj, forcing, variable); err != nil {
			return nil, err
		}
	}
	constants := make([]string, n)
	for j := range constants {
		constants[j] = fmt.Sprintf("C%d", j+1)
	}
	solutions := make([]string, n)
	for i := 0; i < n; i++ {
		var parts []string
		for j, column := range columns {
			parts = append(parts, dsSystemTimesConstant(constants[j], column[i]))
		}
		if particular != nil && particular[i] != "0" {
			// The particular solution is a sum: its own signs are kept.
			parts = append(parts, strings.TrimPrefix(particular[i], "+"))
		}
		var kept []dsSigned
		for _, part := range parts {
			if rest, ok := strings.CutPrefix(part, "-"); ok {
				kept = append(kept, dsSigned{negative: true, body: rest})
			} else if part != "" {
				kept = append(kept, dsSigned{body: part})
			}
		}
		solutions[i] = dsSignedSum(kept)
	}
	if err := dsolveSystemCheck(residuals, names, variable, solutions); err != nil {
		return nil, err
	}
	out := &DSolveSystemSolution{Type: "linear_system_constant_coefficients", Functions: names, Solutions: solutions, Constants: constants}
	if len(conditions) == 0 {
		return out, nil
	}
	// The conditions: one linear equation on the constants each (Coddington-Levinson (4.3)
	// says a full set at one point has exactly one solution).
	rows := make([][]dsEntry, 0, len(conditions))
	var parsedConditions []dsSystemCondition
	for _, raw := range conditions {
		found := false
		for j, name := range names {
			c, err := ParseODEConditionString(raw, name)
			if err != nil {
				continue
			}
			if c.Order != 0 {
				return nil, fmt.Errorf("the condition %q is on a derivative; conditions of a system are on the functions themselves", raw)
			}
			row, err := dsolveConditionRow(solutions[j], constants, variable, c.Point, c.Value, name+"("+c.Point+")")
			if err != nil {
				return nil, err
			}
			rows = append(rows, row)
			parsedConditions = append(parsedConditions, dsSystemCondition{j, c.Point, c.Value})
			found = true
			break
		}
		if !found {
			return nil, fmt.Errorf("the condition %q is not of the form %s(0) = 1 for one of the functions %s", raw, names[0], strings.Join(names, ", "))
		}
	}
	bind, err := dsolveSolveConditionRows(rows, constants, variable)
	if err != nil {
		return nil, err
	}
	left := map[string]bool{}
	for i := range solutions {
		text, err := SubsExprString(solutions[i], bind)
		if err != nil {
			return nil, err
		}
		if sum, ok := dsolveSurdSum(text); ok {
			text = sum
		} else if normal, ok := dsolveLinearNormalForm(text, variable); ok {
			text = normal
		} else if parsed, err := parseStandaloneExpr(text); err == nil {
			if tidy, ok := dsolveTidySum(ast.Format(dsolveFoldConstants(parsed)), variable); ok {
				text = tidy
			}
		}
		solutions[i] = text
		for _, c := range dsolveConstantsOf(text) {
			left[c] = true
		}
	}
	if err := dsolveSystemCheck(residuals, names, variable, solutions); err != nil {
		return nil, err
	}
	if err := dsolveSystemConditionCheck(parsedConditions, names, variable, solutions); err != nil {
		return nil, err
	}
	out.Solutions = solutions
	out.Constants = out.Constants[:0]
	for c := range left {
		out.Constants = append(out.Constants, c)
	}
	sort.Strings(out.Constants)
	return out, nil
}
