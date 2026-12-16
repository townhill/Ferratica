package polynomial

// The SOLVABLE case of the Risch differential equation of power_image_polynomial_cofactor_certificate.go
// (Ferratica-2d86r). For h(v) = K * prod_j B_j(v)^(m_j) * G(v) with a polynomial cofactor G, that file
// proves NON-solvability of
//
//	D(y) + (Dt/t)*y = G,   t = prod_j B_j^(m_j),   y = Pi*P,   Pi = prod_j B_j                       (*)
//
// (Bronstein, Symbolic Integration I, Theorem 5.9.1, pp.160-161) by a rank computation at one rational parameter
// point. When (*) HAS a solution the exact core finds it only through a tower of one logarithm and one exponential
// per base over Q(params): the written-out derivative of (a+b*x)^(m+1)*(c+d*x)^(n+1)*(e+f*x)^(p+1) did not return.
// This file solves (*) over Q(params) and returns K*y*t.
//
// THE IDENTITY. With W = sum_j (1 + m_j)*DB_j*prod_(h != j) B_h, D(Pi*t) = W*t (the product rule and
// D(B_j^(m_j)) = m_j*DB_j*B_j^(m_j - 1)), so for ANY polynomial P
//
//	D(K * P * Pi * t) = K * t * (Pi*DP + W*P).
//
// Hence K * P * prod_j B_j^(m_j + 1) is an antiderivative of h whenever Pi*DP + W*P = G, a polynomial identity in
// v over Q(params). No hypothesis on the m_j or the B_j is needed for that direction; the hypotheses of the
// certificate are needed only to prove that NO solution exists, which this file never claims.
//
// THE SOLVE. Let s = deg Pi, d = deg G, S = sum_j m_j*deg(B_j) and N = max(d+1, -S) - s (the -S only when S is a
// rational integer), the degree bound of step 3 of the certificate's proof. Column j of the system is
// Pi*D(v^j) + W*v^j, of degree s+j-1 with leading coefficient lc(Pi)*(j + s + S). So the rows of v^(s-1), ...,
// v^(s+N-1) are triangular in p_0..p_N and are solved by back substitution over Q(params), from the top degree
// down; the rows of v^0..v^(s-2) are then conditions on the parameters. When a diagonal entry vanishes
// identically (j + s + S = 0) the whole system is solved by Gauss-Jordan elimination instead
// (SolveLinearSystemAugmented). Either way the candidate is kept only when EVERY row of Pi*DP + W*P - G is the
// zero rational function. That is an exact certificate of the polynomial identity; the answer built from it is
// still checked against the integrand as written by the engine's verification before it ships.
//
// A rank computation at rational parameter points (the certificate's own matrix) only decides whether the symbolic
// solve is worth attempting: an inconsistent system at a point ends the attempt. It is never the answer. Every
// decline here is "not handled": the exact core runs as before.

import (
	"fmt"
	"math/big"
	"os"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// pwcSolveMaxUnknowns caps the unknown polynomial P, and pwcSolveBudget the wall-clock time of the symbolic solve.
// Cost guards (CLAUDE.md §7): past either the route declines and the core runs as before; the correct behaviour
// there is the same solve with no bound.
const (
	pwcSolveMaxUnknowns = 12
	pwcSolveBudget      = 20 * time.Second
)

// pwcSolveMinPowers is the least number of power bases the route answers. One base is the core's own short tower.
// Two already hang it when the bases are not linear: the image of the reparametrization y^2 = c + d*x of
// D[(a+b*x)^(m+1)*(c+d*x)^(3/2)*(e+f*x)^(p+1)] has the two power bases a + b*(y^2-c)/d and e + f*(y^2-c)/d, and its
// Risch differential equation did not return in 90 s.
const pwcSolveMinPowers = 2

// pwcSolveSamplePoints is the number of parameter points at which the system must be consistent before the
// symbolic solve is attempted.
const pwcSolveSamplePoints = 2

const powerImagePolynomialCofactorSolvedMethod = "power-image-polynomial-cofactor-rde-solved"

const powerImagePolynomialCofactorSolvedReason = "With t = prod B_j^(m_j) and Pi = prod B_j, D(P*Pi*t) = t*(Pi*DP + W*P) for " +
	"W = sum_j (1+m_j)*DB_j*prod_(h != j) B_h (the product rule). The polynomial P solves Pi*DP + W*P = G, the Risch differential equation " +
	"D(y) + (Dt/t)*y = G of Bronstein, Symbolic Integration I, Theorem 5.9.1 (pp.160-161) for y = Pi*P, by exact linear algebra over Q(params); " +
	"every coefficient of Pi*DP + W*P - G was checked to be zero."

// rfPoly is a polynomial in the variable with coefficients in Q(params), ascending.
type rfPoly []*RationalFunc

func rfPolyTrim(p rfPoly) rfPoly {
	for len(p) > 0 && p[len(p)-1].IsZero() {
		p = p[:len(p)-1]
	}
	return p
}

func rfPolyAdd(a, b rfPoly) rfPoly {
	if len(a) < len(b) {
		a, b = b, a
	}
	out := make(rfPoly, len(a))
	copy(out, a)
	for i, y := range b {
		out[i] = out[i].Add(y).Simplify()
	}
	return out
}

func rfPolyMul(a, b rfPoly) rfPoly {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(rfPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = NewRationalZero()
	}
	for i, x := range a {
		for j, y := range b {
			out[i+j] = out[i+j].Add(x.Mul(y))
		}
	}
	for i := range out {
		out[i] = out[i].Simplify()
	}
	return out
}

func rfPolyScale(a rfPoly, c *RationalFunc) rfPoly {
	out := make(rfPoly, len(a))
	for i, x := range a {
		out[i] = x.Mul(c).Simplify()
	}
	return out
}

func rfPolyDerivative(a rfPoly) rfPoly {
	if len(a) < 2 {
		return nil
	}
	out := make(rfPoly, len(a)-1)
	for i := 1; i < len(a); i++ {
		out[i-1] = a[i].Mul(NewRationalConst(big.NewRat(int64(i), 1)))
	}
	return out
}

func rfPolyShift(a rfPoly, k int) rfPoly {
	out := make(rfPoly, len(a)+k)
	for i := 0; i < k; i++ {
		out[i] = NewRationalZero()
	}
	copy(out[k:], a)
	return out
}

func rfPolyAt(a rfPoly, i int) *RationalFunc {
	if i < 0 || i >= len(a) {
		return NewRationalZero()
	}
	return a[i]
}

// pwcRationalFunc reads e as a rational function over Q of its symbols: numbers, symbols, + - * / and integer
// powers. ok=false (the imaginary unit, a call, a symbolic power) is a decline.
func pwcRationalFunc(e ast.Expr) (*RationalFunc, bool) {
	switch t := e.(type) {
	case *ast.NumberLiteral:
		if t.Value == nil {
			return nil, false
		}
		return NewRationalConst(new(big.Rat).Set(t.Value)), true
	case *ast.Symbol:
		if t.Name == "i" || t.Name == "I" {
			return nil, false
		}
		return NewRationalFunc(NewPolyVar(t.Name), NewPolyConst(big.NewRat(1, 1))), true
	case *ast.UnaryExpr:
		v, ok := pwcRationalFunc(t.Expr)
		if !ok {
			return nil, false
		}
		switch t.Op {
		case ast.UnaryMinus:
			return v.Neg(), true
		case ast.UnaryPlus:
			return v, true
		}
	case *ast.BinaryExpr:
		l, ok := pwcRationalFunc(t.Left)
		if !ok {
			return nil, false
		}
		if t.Op == ast.BinaryPow {
			k, isInt := sfbpSmallInteger(t.Right)
			if !isInt {
				return nil, false
			}
			if k < 0 {
				if l.IsZero() {
					return nil, false
				}
				l, k = NewRationalOne().Div(l), -k
			}
			out := NewRationalOne()
			for ; k > 0; k-- {
				out = out.Mul(l)
			}
			return out.Simplify(), true
		}
		r, ok := pwcRationalFunc(t.Right)
		if !ok {
			return nil, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return l.Add(r), true
		case ast.BinarySub:
			return l.Sub(r), true
		case ast.BinaryMul:
			return l.Mul(r), true
		case ast.BinaryDiv:
			if r.IsZero() {
				return nil, false
			}
			return l.Div(r), true
		}
	}
	return nil, false
}

// pwcRFPoly is the base's polynomial over Q(params); its formal leading coefficient must be nonzero.
func pwcRFPoly(b *pwcBase) (rfPoly, bool) {
	p := make(rfPoly, len(b.coeffs))
	for j, c := range b.coeffs {
		v, ok := pwcRationalFunc(c)
		if !ok {
			return nil, false
		}
		p[j] = v.Simplify()
	}
	if len(p) < 2 || p[len(p)-1].IsZero() {
		return nil, false
	}
	return p, true
}

// polynomialCofactorWorthSolving reports that the certificate's system is consistent at pwcSolveSamplePoints
// parameter points and inconsistent at none tried: a screen for the symbolic solve, never a result.
func (r *pwcImage) polynomialCofactorWorthSolving(minusS int, sIsInteger bool) bool {
	consistent := 0
	for index := 0; index < ttpEnvPoints && consistent < pwcSolveSamplePoints; index++ {
		rows, ok := r.polynomialCofactorSystemAt(ttpEnv(r.names, index), minusS, sIsInteger)
		if !ok {
			continue
		}
		coefficients := make([][]gaussRat, len(rows))
		for i, row := range rows {
			coefficients[i] = row[:len(row)-1]
		}
		if gaussRatRank(rows) != gaussRatRank(coefficients) {
			return false
		}
		consistent++
	}
	return consistent == pwcSolveSamplePoints
}

// polynomialCofactorPrimitive solves Pi*DP + W*P = G over Q(params) (file comment) and returns
// K * P * prod_j B_j^(m_j + 1). ok=false is "not handled".
func (r *pwcImage) polynomialCofactorPrimitive(variable string) (ast.Expr, bool) {
	if len(r.powers) == 0 {
		return nil, false
	}
	for _, f := range r.factors {
		if f.order < 1 {
			return nil, false
		}
	}
	// The degree bound: -S enters only when S is a rational integer. An S that is neither read as rational nor
	// proved irrational leaves the bound d+1-s, a smaller space of candidates (never a wrong answer).
	minusS, sIsInteger, okS := r.cofactorDegreeAtInfinity(&ttpProof{names: r.names})
	if !okS {
		minusS, sIsInteger = 0, false
	}
	if !r.polynomialCofactorWorthSolving(minusS, sIsInteger) {
		return nil, false
	}
	deadline := time.Now().Add(pwcSolveBudget)
	one := NewRationalOne()
	powers := make([]rfPoly, len(r.powers))
	onePlusM := make([]*RationalFunc, len(r.powers))
	for j, b := range r.powers {
		p, ok := pwcRFPoly(b)
		if !ok {
			return nil, false
		}
		m, ok := pwcRationalFunc(b.exp)
		if !ok {
			return nil, false
		}
		powers[j], onePlusM[j] = p, one.Add(m).Simplify()
	}
	g := rfPoly{one}
	for _, f := range r.factors {
		p, ok := pwcRFPoly(f)
		if !ok {
			return nil, false
		}
		for k := 0; k < f.order; k++ {
			if g = rfPolyMul(g, p); len(g) > 4*pwcSolveMaxUnknowns || time.Now().After(deadline) {
				return nil, false
			}
		}
	}
	pi := rfPoly{one}
	for _, p := range powers {
		pi = rfPolyMul(pi, p)
	}
	var w rfPoly
	for j, p := range powers {
		term := rfPolyScale(rfPolyDerivative(p), onePlusM[j])
		for h, q := range powers {
			if h != j {
				term = rfPolyMul(term, q)
			}
		}
		w = rfPolyAdd(w, term)
	}
	g, pi = rfPolyTrim(g), rfPolyTrim(pi)
	if len(g) == 0 || len(pi) == 0 || time.Now().After(deadline) {
		return nil, false
	}
	d, s := len(g)-1, len(pi)-1
	n := d + 1 - s
	if sIsInteger && minusS-s > n {
		n = minusS - s
	}
	if n < 0 || n+1 > pwcSolveMaxUnknowns {
		return nil, false
	}
	columns := make([]rfPoly, n+1)
	for j := 0; j <= n; j++ {
		col := rfPolyShift(w, j)
		if j > 0 {
			col = rfPolyAdd(col, rfPolyShift(rfPolyScale(pi, NewRationalConst(big.NewRat(int64(j), 1))), j-1))
		}
		columns[j] = col
	}
	height := len(g)
	for _, col := range columns {
		if len(col) > height {
			height = len(col)
		}
	}
	solution, ok := pwcTriangularSolve(columns, g, s, deadline)
	if !ok {
		if time.Now().After(deadline) {
			return nil, false
		}
		aug := NewRFMatrix(height, n+2)
		for i := 0; i < height; i++ {
			for j, col := range columns {
				aug.Set(i, j, rfPolyAt(col, i))
			}
			aug.Set(i, n+1, rfPolyAt(g, i))
		}
		sol, err := SolveLinearSystemAugmented(aug)
		if err != nil || len(sol) != n+1 {
			return nil, false
		}
		solution = sol
	}
	// The exact certificate: every coefficient of Pi*DP + W*P - G is the zero rational function.
	for i := 0; i < height; i++ {
		if time.Now().After(deadline) {
			return nil, false
		}
		residual := rfPolyAt(g, i).Neg()
		for j, col := range columns {
			residual = residual.Add(rfPolyAt(col, i).Mul(solution[j]))
		}
		if !residual.Simplify().IsZero() {
			return nil, false
		}
	}
	return r.polynomialCofactorAnswer(solution, variable)
}

// pwcTriangularSolve is the back substitution of the file comment on the rows of v^(s-1)..v^(s+n-1). ok=false
// when a diagonal entry is identically zero or the budget ran out.
func pwcTriangularSolve(columns []rfPoly, g rfPoly, s int, deadline time.Time) ([]*RationalFunc, bool) {
	n := len(columns) - 1
	solution := make([]*RationalFunc, n+1)
	for j := n; j >= 0; j-- {
		if time.Now().After(deadline) {
			return nil, false
		}
		row := s + j - 1
		if row < 0 {
			return nil, false
		}
		diagonal := rfPolyAt(columns[j], row)
		if diagonal.Simplify().IsZero() {
			return nil, false
		}
		rhs := rfPolyAt(g, row)
		for k := j + 1; k <= n; k++ {
			rhs = rhs.Sub(rfPolyAt(columns[k], row).Mul(solution[k]))
		}
		solution[j] = rhs.Div(diagonal).Simplify()
	}
	return solution, true
}

// polynomialCofactorAnswer builds K * P * prod_j B_j^(m_j + 1) from the solved coefficients of P.
func (r *pwcImage) polynomialCofactorAnswer(solution []*RationalFunc, variable string) (ast.Expr, bool) {
	// A constant K that is a rational function of the parameters is multiplied into P, so that it cancels there
	// (the reparametrization y^2 = c + d*x leaves K = 1/2 * d * 2 * d^(-1)); any other K stays a factor as written.
	konst := r.konst
	product := NewRationalOne()
	for _, k := range r.konst {
		v, ok := pwcRationalFunc(k)
		if !ok {
			product = nil
			break
		}
		product = product.Mul(v)
	}
	if product != nil {
		scaled := make([]*RationalFunc, len(solution))
		for j, c := range solution {
			scaled[j] = c.Mul(product).Simplify()
		}
		solution, konst = scaled, nil
	}
	var poly ast.Expr
	for j, c := range solution {
		if c.IsZero() {
			continue
		}
		term, ok := rationalFuncToAST(c)
		if !ok {
			return nil, false
		}
		switch {
		case j == 1:
			term = ast.NewMul(term, ast.NewVariable(variable))
		case j > 1:
			term = ast.NewMul(term, ast.NewPower(ast.NewVariable(variable), ast.NewNumberLiteral(big.NewRat(int64(j), 1))))
		}
		if poly == nil {
			poly = term
		} else {
			poly = ast.NewAdd(poly, term)
		}
	}
	if poly == nil {
		return nil, false // P = 0 solves only G = 0
	}
	eng := &sfbpEngine{variable: variable, params: r.names, inner: sfbpMaxInner, memo: map[string]ast.Expr{}}
	factors := []ast.Expr{poly}
	for _, k := range konst {
		factors = append(factors, cloneExprAST(k))
	}
	for _, b := range r.powers {
		exponent := eng.tidy(ast.NewAdd(cloneExprAST(b.exp), ast.NewNumberLiteral(big.NewRat(1, 1))))
		factors = append(factors, ast.NewPower(cloneExprAST(b.base), exponent))
	}
	return rewriteNeutralElements(buildMulFromFactors(factors)), true
}

// powerImagePolynomialCofactorSolvedOutcome is the pre-core route of the file comment: the verified elementary
// answer, or ok=false ("not handled": the exact core runs as before).
func powerImagePolynomialCofactorSolvedOutcome(expr, variable string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if opts == nil {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ttpImageShape(parsed, variable) {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	start := time.Now()
	debug := os.Getenv("BL_PREEXACT_DECISIONS") != ""
	answer, ok := powerImagePolynomialCofactorSolved(parsed, variable, params)
	if !ok {
		if debug {
			fmt.Fprintf(os.Stderr, "power-image polynomial-cofactor solve: not handled in %.2fs for %q\n", time.Since(start).Seconds(), expr)
		}
		return nil, false
	}
	formatted := formatExpr(answer)
	ver, declineHard := preExactCandidateVerify(expr, formatted, variable)
	dec := acceptPreExactCandidate(preExactAcceptance{
		Work:        opts.routeWorkContext(),
		Method:      powerImagePolynomialCofactorSolvedMethod,
		Expr:        expr,
		Formatted:   formatted,
		Variable:    variable,
		Params:      params,
		Ver:         ver,
		DeclineHard: declineHard,
	})
	if debug {
		fmt.Fprintf(os.Stderr, "power-image polynomial-cofactor solve: candidate %q accepted=%v (%s) in %.2fs for %q\n",
			formatted, dec.Accepted, dec.Reason, time.Since(start).Seconds(), expr)
	}
	if !dec.Accepted || !dec.Verification.Certifies() {
		return nil, false
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: formatted,
		Status:    IntegrationStatusSuccess,
		Semantics: successSemantics(dec.Verification),
		Certificate: &IntegrationCertificate{
			Engine:       "service-preexact-candidate",
			Method:       powerImagePolynomialCofactorSolvedMethod,
			Verified:     dec.Verification.Certifies(),
			Verification: dec.Verification,
			Reason:       powerImagePolynomialCofactorSolvedReason,
		},
	}, true
}

// powerImagePolynomialCofactorSolved reads the image and solves it, for at least pwcSolveMinPowers power bases.
// ok=false decides nothing.
func powerImagePolynomialCofactorSolved(image ast.Expr, variable string, params []string) (answer ast.Expr, ok bool) {
	defer func() {
		if recover() != nil {
			answer, ok = nil, false
		}
	}()
	r, okR := pwcRead(image, variable, params)
	if !okR || len(r.powers) < pwcSolveMinPowers {
		return nil, false
	}
	return r.polynomialCofactorPrimitive(variable)
}
