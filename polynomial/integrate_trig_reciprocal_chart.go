package polynomial

// Reciprocal charts v = sec(theta) and v = csc(theta) for the odd-parity chain (RUBI batch 13).
//
// The odd chart C (u = cos theta) maps sin(theta)^Ns * Prod E_i with Ns odd and every E_i sin-even
// to an image h_C(u). For a radical of tan(theta)^2 = sin^2/cos^2 the image radicand is a LAURENT
// polynomial in u: sin * sqrt(a + b tan^2) becomes -(1/beta) sqrt(a + b (1-u^2) u^(-2)). The
// presentation sqrt(N(u)/u^2) is the same function field as sqrt(N(u)), but the inner pipeline is
// much weaker on it (the exact core declines csc * sqrt(a + b tan^2) with two quadratic residue
// orbits, and answers the sin row only through a root sum). With v = 1/u = sec(theta) the same
// radicand is the polynomial a - b + b v^2, which the established quadratic routes integrate in
// closed form.
//
// THEOREM (Bronstein, Symbolic Integration I, section 3.2, Lemma 3.2.2 -- the chain rule). Let H_C
// be an antiderivative of h_C, so int F dx = H_C(cos theta) (chart C, integrate_trig_odd_parity_chain.go).
// The Moebius change u = 1/v gives int h_C(u) du = int h_C(1/v) (-1/v^2) dv, so for any
// antiderivative H of
//
//	h_sec(v) = -h_C(1/v)/v^2 = (1/beta) K (v^2-1)^m v^(-Nc-2-2m) Prod E_i(v),   m = (Ns-1)/2,
//
// H(1/u) is an antiderivative of h_C(u), hence int F dx = H(1/cos theta) = H(sec theta). Here
// E_i(v) is E_i with cos(theta) -> 1/v and sin(theta)^(2j) -> (1 - v^(-2))^j, and
// (1 - v^(-2))^m = (v^2-1)^m v^(-2m) for the integer m. The csc chart is the mirror image of chart S
// (u = sin theta, Nc odd, every E_i cos-even): v = 1/u = csc(theta) and
//
//	h_csc(v) = -h_S(1/v)/v^2 = -(1/beta) K (v^2-1)^m v^(-Ns-2-2m) Prod E_i(v),  m = (Nc-1)/2.
//
// WHY NO BRANCH IS CHOSEN. sec(theta) = 1/cos(theta) and sin^2 = 1 - cos^2 are identities of
// VALUES, and the Laurent expansion of a radicand (a + b (1 - v^(-2)) v^2 = a - b + b v^2) is an
// identity of rational functions. Every radicand therefore takes the same complex value before and
// after the change, and its principal radical is unchanged: F dx = h_sec(v) dv holds pointwise
// wherever cos(theta) != 0. No sqrt(1 - v^2) or sqrt(v^2 - 1) is introduced (the odd factor is
// consumed by the differential exactly as in chart C).
//
// SCOPE. A reciprocal chart is offered only when it is the better presentation: some radicand of the
// plain chart's image is a Laurent polynomial with a NEGATIVE power of u, while every radicand of the
// reciprocal image is a polynomial in v. Inputs whose plain image already has polynomial radicands
// keep their chart and their answers.

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

var (
	oddParityChartSec = oddParityChart{kept: "sec", even: "sin", jacobianNegative: false, reciprocal: true}
	oddParityChartCsc = oddParityChart{kept: "csc", even: "cos", jacobianNegative: true, reciprocal: true}
)

// oddParityReciprocalOf returns the reciprocal chart of a plain odd chart (sec for C, csc for S).
func oddParityReciprocalOf(chart oddParityChart) (oddParityChart, bool) {
	if chart.kappa || chart.shifted || chart.tangent || chart.euler || chart.reciprocal {
		return oddParityChart{}, false
	}
	switch chart.kept {
	case "cos":
		return oddParityChartSec, true
	case "sin":
		return oddParityChartCsc, true
	}
	return oddParityChart{}, false
}

// oddParityReciprocalCandidate builds the reciprocal-chart candidate for a plain odd chart whose
// substituted chain is plainChain. ok=false when the reciprocal chart is not the better presentation
// (see SCOPE above) or a factor cannot be substituted.
func oddParityReciprocalCandidate(f *oddParityFactors, plain oddParityChart, plainChain []ast.Expr,
	oddN, keptN int, thetaStr string, beta ast.Expr, uVar, variable string) (oddParityCandidate, bool) {
	rchart, ok := oddParityReciprocalOf(plain)
	if !ok {
		return oddParityCandidate{}, false
	}
	// The plain image must have a radicand with a negative power of u.
	plainNegative := false
	for _, c := range plainChain {
		if oddParityHasLaurentRadicand(c, uVar) {
			plainNegative = true
			break
		}
	}
	if !plainNegative {
		return oddParityCandidate{}, false
	}
	vInv := func() ast.Expr {
		return ast.NewPower(&ast.Symbol{Name: uVar}, ast.NewNumberLiteral(big.NewRat(-1, 1)))
	}
	chain := make([]ast.Expr, len(f.chain))
	for i, t := range f.chain {
		sub, ok := oddParitySubstitute(oddParityDistributeTrigPowers(t.expr), plain, thetaStr, uVar, variable)
		if !ok {
			return oddParityCandidate{}, false
		}
		// kept(theta) = 1/v: replace the plain chart variable u by v^(-1) (the same name is reused
		// for v; the plain image is not built from this tree).
		sub = substituteSymbolAST(sub, uVar, vInv())
		normalized, polynomial := oddParityLaurentRadicands(sub, uVar)
		if !polynomial {
			return oddParityCandidate{}, false
		}
		// A factor that is itself a Laurent polynomial (an integer power of a + b tan^2) is expanded
		// too, so that the parity test below sees v^(-2) rather than (v^(-1))^(-2).
		if p, isLaurent := oddParityToLaurent(normalized, uVar); isLaurent {
			if expanded := oddParityPolyToAST(p, uVar); oddParitySameValues(normalized, expanded, uVar) {
				normalized = expanded
			}
		}
		chain[i] = normalized
	}
	// SQUARE PULLBACK (w = v^2 = sec(theta)^2). When the image is v^pv E(v^2) with pv odd, i.e. every
	// chain factor is even in v, and some radicand has degree >= 3 in v (a + b tan^2 + c tan^4 becomes
	// the even quartic a - b + c + (b - 2c) v^2 + c v^4), the chain rule with w = v^2 (D(w) = 2 v D(v))
	// gives h(v) dv = (1/2) w^((pv-1)/2) E(w) dw, whose radicand is a quadratic in w (genus 0). The
	// image changes only by the value identity v^(2j) = w^j, so no branch is chosen, and the
	// antiderivative is H(sec(theta)^2).
	m := (oddN - 1) / 2
	if pv := -keptN - 2 - 2*m; pv%2 != 0 && oddParityHasHighDegreeRadicand(chain, uVar) {
		squared := make([]ast.Expr, len(chain))
		good := true
		for i, c := range chain {
			if !oddParityEvenInU(c, uVar) {
				good = false
				break
			}
			halved := oddParityHalveEvenPowers(c, uVar)
			normalized, polynomial := oddParityLaurentRadicands(halved, uVar)
			if !polynomial {
				good = false
				break
			}
			squared[i] = normalized
		}
		if good {
			schart := rchart
			schart.squared = true
			return oddParityCandidate{
				chart: schart,
				image: oddParityBuildReciprocalImage(f, squared, schart, oddN, keptN, beta, uVar),
			}, true
		}
	}
	return oddParityCandidate{
		chart: rchart,
		image: oddParityBuildReciprocalImage(f, chain, rchart, oddN, keptN, beta, uVar),
	}, true
}

// oddParityHasHighDegreeRadicand reports whether some radical base of a chain factor is a polynomial
// of degree >= 3 in vVar.
func oddParityHasHighDegreeRadicand(chain []ast.Expr, vVar string) bool {
	found := false
	for _, c := range chain {
		oddParityRadicalBases(c, func(base ast.Expr) {
			if found || !containsVariable(base, vVar) {
				return
			}
			if p, ok := oddParityToLaurent(base, vVar); ok {
				for key := range p {
					if oddParityMonoFromKey(key)[vVar] >= 3 {
						found = true
						return
					}
				}
			}
		})
	}
	return found
}

// oddParityHalveEvenPowers replaces every vVar^(2j) in e by vVar^j (the same name now stands for
// w = v^2). The caller has checked oddParityEvenInU, so every occurrence is such a power.
func oddParityHalveEvenPowers(e ast.Expr, vVar string) ast.Expr {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: oddParityHalveEvenPowers(n.Expr, vVar)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = oddParityHalveEvenPowers(a, vVar)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if sym, ok := n.Left.(*ast.Symbol); ok && sym.Name == vVar {
				if k, isInt := oddParityIntLiteral(n.Right); isInt && k%2 == 0 {
					if k == 2 {
						return &ast.Symbol{Name: vVar}
					}
					return ast.NewPower(&ast.Symbol{Name: vVar}, ast.NewNumberLiteral(big.NewRat(int64(k/2), 1)))
				}
			}
		}
		return &ast.BinaryExpr{Op: n.Op, Left: oddParityHalveEvenPowers(n.Left, vVar), Right: oddParityHalveEvenPowers(n.Right, vVar)}
	}
	return e
}

// oddParityBuildReciprocalImage assembles h(v) = (+-1/beta) K (v^2-1)^m v^(-keptN-2-2m) Prod E_i(v)
// with m = (oddN-1)/2 (sign + for sec, - for csc). For a squared chart (w = v^2, chain already in w)
// it assembles h(w) = (+-1/(2 beta)) K (w-1)^m w^((pv-1)/2) Prod E_i(w), pv = -keptN-2-2m.
func oddParityBuildReciprocalImage(f *oddParityFactors, chain []ast.Expr, chart oddParityChart, oddN, keptN int,
	beta ast.Expr, vVar string) ast.Expr {
	m := (oddN - 1) / 2
	pv := -keptN - 2 - 2*m
	var nums, dens []ast.Expr
	pow := func(base ast.Expr, p int) ast.Expr {
		if p == 1 {
			return base
		}
		return ast.NewPower(base, ast.NewNumberLiteral(big.NewRat(int64(p), 1)))
	}
	place := func(base ast.Expr, p int) {
		switch {
		case p > 0:
			nums = append(nums, pow(base, p))
		case p < 0:
			dens = append(dens, pow(base, -p))
		}
	}
	sign := f.sign
	if chart.jacobianNegative {
		sign = -sign
	}
	coef := new(big.Rat).Set(f.coef)
	if chart.squared {
		coef.Mul(coef, big.NewRat(1, 2))
	}
	if coef.Sign() < 0 {
		sign = -sign
		coef.Neg(coef)
	}
	numLit := new(big.Int).Set(coef.Num())
	if sign < 0 {
		numLit.Neg(numLit)
	}
	if numLit.Cmp(big.NewInt(1)) != 0 {
		nums = append(nums, ast.NewNumberLiteral(new(big.Rat).SetInt(numLit)))
	}
	if coef.Denom().Cmp(big.NewInt(1)) != 0 {
		dens = append(dens, ast.NewNumberLiteral(new(big.Rat).SetInt(coef.Denom())))
	}
	if c, isConst := extractNumericConstant(beta); !isConst || c.Cmp(big.NewRat(1, 1)) != 0 {
		dens = append(dens, cloneExprAST(beta))
	}
	for _, t := range f.consts {
		place(cloneExprAST(t.expr), t.mult)
	}
	v := func() ast.Expr { return &ast.Symbol{Name: vVar} }
	if chart.squared {
		place(ast.NewSub(v(), ast.NewNumberLiteral(big.NewRat(1, 1))), m)
		place(v(), (pv-1)/2)
	} else {
		place(ast.NewSub(ast.NewPower(v(), ast.NewNumberLiteral(big.NewRat(2, 1))), ast.NewNumberLiteral(big.NewRat(1, 1))), m)
		place(v(), pv)
	}
	for i, t := range f.chain {
		place(chain[i], t.mult)
	}
	num := multiplyExprs(nums)
	if len(nums) == 0 {
		num = ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	if len(dens) == 0 {
		return num
	}
	return ast.NewDiv(num, multiplyExprs(dens))
}

// oddParityRadicalBases calls visit on every base of a sqrt or of a power with a non-integer
// (fractional or symbolic) exponent in e.
func oddParityRadicalBases(e ast.Expr, visit func(base ast.Expr)) {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		oddParityRadicalBases(n.Expr, visit)
	case *ast.CallExpr:
		if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			visit(n.Args[0])
		}
		for _, a := range n.Args {
			oddParityRadicalBases(a, visit)
		}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if _, isInt := oddParityIntLiteral(n.Right); !isInt {
				visit(n.Left)
			}
		}
		oddParityRadicalBases(n.Left, visit)
		oddParityRadicalBases(n.Right, visit)
	}
}

// oddParityHasLaurentRadicand reports whether some radical base of e is a Laurent polynomial in uVar
// with a negative power of uVar (after expansion).
func oddParityHasLaurentRadicand(e ast.Expr, uVar string) bool {
	found := false
	oddParityRadicalBases(e, func(base ast.Expr) {
		if found || !containsVariable(base, uVar) {
			return
		}
		if p, ok := oddParityToLaurent(base, uVar); ok && oddParityMinDegree(p, uVar) < 0 {
			found = true
		}
	})
	return found
}

// oddParityLaurentRadicands expands every radical base of e that mentions uVar as a Laurent
// polynomial in uVar. polynomial=false when some such base is not a Laurent polynomial or still has
// a negative power of uVar after expansion. Each expansion is checked by value (oddParitySameValues),
// so the principal radical of each base is unchanged.
func oddParityLaurentRadicands(e ast.Expr, uVar string) (out ast.Expr, polynomial bool) {
	polynomial = true
	expand := func(base ast.Expr) ast.Expr {
		if !containsVariable(base, uVar) {
			return base
		}
		if oddParityMentionsConstantSymbol(base) {
			polynomial = false
			return base
		}
		p, ok := oddParityToLaurent(base, uVar)
		if !ok || oddParityMinDegree(p, uVar) < 0 {
			polynomial = false
			return base
		}
		expanded := oddParityPolyToAST(p, uVar)
		if !oddParitySameValues(base, expanded, uVar) {
			polynomial = false
			return base
		}
		return expanded
	}
	var walk func(ast.Expr) ast.Expr
	walk = func(x ast.Expr) ast.Expr {
		switch n := x.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: walk(n.Expr)}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = walk(a)
			}
			if n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(args) == 1 {
				args[0] = expand(args[0])
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			l := walk(n.Left)
			r := walk(n.Right)
			if n.Op == ast.BinaryPow {
				if _, isInt := oddParityIntLiteral(r); !isInt {
					l = expand(l)
				}
			}
			return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
		}
		return x
	}
	out = walk(e)
	return out, polynomial
}

// oddParityMinDegree is the least exponent of uVar over the monomials of p (0 for the zero
// polynomial or when uVar does not occur).
func oddParityMinDegree(p oddParityPoly, uVar string) int {
	minDeg, first := 0, true
	for key := range p {
		d := oddParityMonoFromKey(key)[uVar]
		if first || d < minDeg {
			minDeg, first = d, false
		}
	}
	return minDeg
}

// oddParityToLaurent converts a tree of numbers, symbols, +, -, * and integer powers to a Laurent
// polynomial: a negative integer power, or a division, is allowed only when its base (divisor) is a
// single monomial whose coefficient is a nonzero number, which is then inverted exactly.
func oddParityToLaurent(e ast.Expr, uVar string) (oddParityPoly, bool) {
	invertMonomial := func(p oddParityPoly) (oddParityPoly, bool) {
		if len(p) != 1 {
			return nil, false
		}
		for key, c := range p {
			if c.Sign() == 0 {
				return nil, false
			}
			m := oddParityMonoFromKey(key)
			for n := range m {
				m[n] = -m[n]
			}
			return oddParityPoly{oddParityMonoKey(m): new(big.Rat).Inv(c)}, true
		}
		return nil, false
	}
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return oddParityToPoly(n)
	case *ast.UnaryExpr:
		inner, ok := oddParityToLaurent(n.Expr, uVar)
		if !ok {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			return oddParityPolyAdd(oddParityPoly{}, inner, true), true
		}
		return inner, true
	case *ast.BinaryExpr:
		l, okL := oddParityToLaurent(n.Left, uVar)
		if !okL {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul, ast.BinaryDiv:
			r, okR := oddParityToLaurent(n.Right, uVar)
			if !okR {
				return nil, false
			}
			switch n.Op {
			case ast.BinaryAdd:
				return oddParityPolyAdd(l, r, false), true
			case ast.BinarySub:
				return oddParityPolyAdd(l, r, true), true
			case ast.BinaryDiv:
				inv, ok := invertMonomial(r)
				if !ok {
					return nil, false
				}
				return oddParityPolyMul(l, inv), true
			}
			return oddParityPolyMul(l, r), true
		case ast.BinaryPow:
			k, ok := oddParityIntLiteral(n.Right)
			if !ok {
				return nil, false
			}
			base := l
			if k < 0 {
				inv, okInv := invertMonomial(l)
				if !okInv {
					return nil, false
				}
				base, k = inv, -k
			}
			out := oddParityPoly{}
			out.addTerm("", big.NewRat(1, 1))
			for i := 0; i < k; i++ {
				out = oddParityPolyMul(out, base)
			}
			return out, true
		}
	}
	return nil, false
}
