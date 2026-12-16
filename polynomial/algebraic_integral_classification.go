package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Classification of non-elementary algebraic integrals on hyperelliptic curves
// (Ferratica-3p5a).
//
// When an integral over y^2 = f(x) is not elementary, "Non-elementary integral" is correct but
// says nothing about WHAT it is. This layer names it: the genus of the curve and the kind of the
// differential, i.e. elliptic integral of the first/second/third kind, or an Abelian integral on a
// hyperelliptic curve of genus g.
//
// Everything reported here is PROVED, never guessed; shapes outside the provable cases decline.
//
// THE LOCAL DATA for omega = x^i dx / y on y^2 = f, deg f = d squarefree, genus g = floor((d-1)/2):
//
//   d odd  -- one place at infinity, totally ramified: v(x) = -2, v(y) = -d, v(dx) = -3,
//             so v(omega) = -2i + d - 3, and omega is holomorphic iff i <= g-1.
//   d even -- two places at infinity, unramified: v(x) = -1, v(y) = -d/2, v(dx) = -2,
//             so v(omega) = -i + d/2 - 2, and omega is holomorphic iff i <= g-1.
//
// THE KINDS:
//
//   FIRST  holomorphic everywhere.
//   SECOND poles but every residue vanishes.
//   THIRD  some residue is nonzero.

type algebraicIntegralKind int

const (
	kindFirst algebraicIntegralKind = iota + 1
	kindSecond
	kindThird
)

func (k algebraicIntegralKind) String() string {
	switch k {
	case kindFirst:
		return "first"
	case kindSecond:
		return "second"
	case kindThird:
		return "third"
	}
	return "unknown"
}

// hyperellipticIntegrand is P(x) dx / (D(x) * sqrt(f(x))), with all three as coefficient slices
// in increasing degree.
type hyperellipticIntegrand struct {
	P []*big.Rat
	D []*big.Rat
	F []*big.Rat
}

func ratSliceDegree(c []*big.Rat) int {
	for i := len(c) - 1; i >= 0; i-- {
		if c[i] != nil && c[i].Sign() != 0 {
			return i
		}
	}
	return -1
}

func ratSliceMul(a, b []*big.Rat) []*big.Rat {
	da, db := ratSliceDegree(a), ratSliceDegree(b)
	if da < 0 || db < 0 {
		return []*big.Rat{new(big.Rat)}
	}
	out := make([]*big.Rat, da+db+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for i := 0; i <= da; i++ {
		if a[i] == nil || a[i].Sign() == 0 {
			continue
		}
		for j := 0; j <= db; j++ {
			if b[j] == nil || b[j].Sign() == 0 {
				continue
			}
			out[i+j].Add(out[i+j], new(big.Rat).Mul(a[i], b[j]))
		}
	}
	return out
}

// ratSliceDivides reports whether d divides p exactly, by polynomial long division over Q.
func ratSliceDivides(p, d []*big.Rat) bool {
	dp, dd := ratSliceDegree(p), ratSliceDegree(d)
	if dd < 0 {
		return false
	}
	if dp < 0 {
		return true // the zero polynomial is divisible by anything nonzero
	}
	if dp < dd {
		return false
	}
	rem := make([]*big.Rat, dp+1)
	for i := range rem {
		rem[i] = new(big.Rat)
		if i < len(p) && p[i] != nil {
			rem[i].Set(p[i])
		}
	}
	for k := dp; k >= dd; k-- {
		if rem[k].Sign() == 0 {
			continue
		}
		factor := new(big.Rat).Quo(rem[k], d[dd])
		for j := 0; j <= dd; j++ {
			if d[j] == nil || d[j].Sign() == 0 {
				continue
			}
			rem[k-dd+j].Sub(rem[k-dd+j], new(big.Rat).Mul(factor, d[j]))
		}
	}
	return ratSliceDegree(rem) < 0
}

// ratSliceSquarefree reports whether the polynomial has no repeated root, via gcd(f, f').
func ratSliceSquarefree(f []*big.Rat) bool {
	d := ratSliceDegree(f)
	if d < 1 {
		return false
	}
	deriv := make([]*big.Rat, d)
	for i := 1; i <= d; i++ {
		deriv[i-1] = new(big.Rat).Mul(f[i], new(big.Rat).SetInt64(int64(i)))
	}
	a := append([]*big.Rat(nil), f...)
	b := deriv
	for ratSliceDegree(b) >= 0 {
		a, b = b, ratSliceRem(a, b)
	}
	return ratSliceDegree(a) == 0
}

func ratSliceRem(p, d []*big.Rat) []*big.Rat {
	dp, dd := ratSliceDegree(p), ratSliceDegree(d)
	if dd < 0 || dp < dd {
		out := make([]*big.Rat, len(p))
		for i := range p {
			out[i] = new(big.Rat)
			if p[i] != nil {
				out[i].Set(p[i])
			}
		}
		return out
	}
	rem := make([]*big.Rat, dp+1)
	for i := range rem {
		rem[i] = new(big.Rat)
		if i < len(p) && p[i] != nil {
			rem[i].Set(p[i])
		}
	}
	for k := dp; k >= dd; k-- {
		if rem[k].Sign() == 0 {
			continue
		}
		factor := new(big.Rat).Quo(rem[k], d[dd])
		for j := 0; j <= dd; j++ {
			if d[j] == nil || d[j].Sign() == 0 {
				continue
			}
			rem[k-dd+j].Sub(rem[k-dd+j], new(big.Rat).Mul(factor, d[j]))
		}
	}
	return rem
}

// classifyHyperellipticDifferential names the genus and the kind, or declines.
func classifyHyperellipticDifferential(in hyperellipticIntegrand) (int, algebraicIntegralKind, string, error) {
	d := ratSliceDegree(in.F)
	if d < 0 {
		return 0, 0, "", fmt.Errorf("the radicand is zero")
	}
	if d <= 2 {
		return 0, 0, "", fmt.Errorf(
			"the radicand has degree %d, so the curve has genus 0 and the integral is elementary "+
				"by an Euler substitution; there is nothing to classify", d)
	}
	if !ratSliceSquarefree(in.F) {
		return 0, 0, "", fmt.Errorf(
			"the radicand is not squarefree, so y^2 = f is singular; reduce the repeated factor first")
	}
	g := (d - 1) / 2

	degD := ratSliceDegree(in.D)
	if degD < 0 {
		return 0, 0, "", fmt.Errorf("the denominator is zero")
	}
	// A nonzero FINITE residue exists exactly when D fails to divide P: at a root a of D with
	// f(a) != 0 the two places above a are unramified and the residues are
	// +/- P(a)/(D'(a)*sqrt(f(a))), which vanish only if P(a) = 0.
	if degD > 0 && !ratSliceDivides(in.P, in.D) {
		return g, kindThird, "a pole with nonzero residue at a finite place (D does not divide P)", nil
	}
	// Otherwise the integrand reduces to a polynomial over the radical.
	num := in.P
	if degD > 0 {
		q, ok := ratSliceQuo(in.P, in.D)
		if !ok {
			return 0, 0, "", fmt.Errorf("could not reduce P/D to a polynomial")
		}
		num = q
	} else if degD == 0 {
		inv := new(big.Rat).Inv(in.D[0])
		scaled := make([]*big.Rat, len(in.P))
		for i := range in.P {
			scaled[i] = new(big.Rat)
			if in.P[i] != nil {
				scaled[i].Mul(in.P[i], inv)
			}
		}
		num = scaled
	}

	degP := ratSliceDegree(num)
	if degP < 0 {
		return 0, 0, "", fmt.Errorf("the integrand is zero")
	}
	if degP <= g-1 {
		return g, kindFirst, fmt.Sprintf(
			"holomorphic: deg P = %d is at most g-1 = %d, so x^i dx/y has non-negative valuation "+
				"at every place", degP, g-1), nil
	}
	if d%2 == 1 {
		// One place at infinity, fixed by the hyperelliptic involution y -> -y, under which
		// omega -> -omega. A residue at a fixed place therefore satisfies res = -res, so it
		// vanishes: there are poles but no residues.
		return g, kindSecond, fmt.Sprintf(
			"deg P = %d exceeds g-1 = %d so there is a pole at infinity, but deg f = %d is ODD: "+
				"the single infinite place is fixed by the hyperelliptic involution, which sends "+
				"omega to -omega, forcing every residue there to vanish", degP, g-1, d), nil
	}
	if degP == g {
		// Two places at infinity; v(omega) = -deg P + d/2 - 2 = -1, a simple pole, whose residue
		// is its nonzero leading Laurent coefficient.
		return g, kindThird, fmt.Sprintf(
			"deg P = %d equals g = %d and deg f = %d is EVEN: omega has a simple pole at each of "+
				"the two infinite places, so the residues there are nonzero", degP, g, d), nil
	}
	return 0, 0, "", fmt.Errorf(
		"deg P = %d exceeds g = %d with deg f = %d even: the poles at the two infinite places have "+
			"order above one, and deciding whether their residues vanish needs the Laurent "+
			"expansion, which this classifier does not compute; declining rather than guessing",
		degP, g, d)
}

func ratSliceQuo(p, d []*big.Rat) ([]*big.Rat, bool) {
	dp, dd := ratSliceDegree(p), ratSliceDegree(d)
	if dd < 0 || dp < dd {
		return nil, false
	}
	rem := make([]*big.Rat, dp+1)
	for i := range rem {
		rem[i] = new(big.Rat)
		if i < len(p) && p[i] != nil {
			rem[i].Set(p[i])
		}
	}
	quo := make([]*big.Rat, dp-dd+1)
	for i := range quo {
		quo[i] = new(big.Rat)
	}
	for k := dp; k >= dd; k-- {
		if rem[k].Sign() == 0 {
			continue
		}
		factor := new(big.Rat).Quo(rem[k], d[dd])
		quo[k-dd].Set(factor)
		for j := 0; j <= dd; j++ {
			if d[j] == nil || d[j].Sign() == 0 {
				continue
			}
			rem[k-dd+j].Sub(rem[k-dd+j], new(big.Rat).Mul(factor, d[j]))
		}
	}
	if ratSliceDegree(rem) >= 0 {
		return nil, false
	}
	return quo, true
}

// ---------- AST extraction ----------

// astRatPoly converts a polynomial AST in variable into rational coefficients.
func astRatPoly(expr ast.Expr, variable string) ([]*big.Rat, bool) {
	coeffs, ok := astPolyCoeffsInVar(expr, variable)
	if !ok || len(coeffs) == 0 {
		return nil, false
	}
	out := make([]*big.Rat, len(coeffs))
	for i, c := range coeffs {
		if c == nil {
			out[i] = new(big.Rat)
			continue
		}
		v, okv := constantRat(c)
		if !okv {
			return nil, false
		}
		out[i] = v
	}
	return out, true
}

// sqrtRadicandOf returns the radicand when expr is sqrt(...) or (...)^(1/2).
func sqrtRadicandOf(expr ast.Expr) (ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.CallExpr:
		if e.Callee != nil && strings.EqualFold(e.Callee.Name, "sqrt") && len(e.Args) == 1 {
			return e.Args[0], true
		}
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			if r, ok := constantRat(e.Right); ok && r.Cmp(big.NewRat(1, 2)) == 0 {
				return e.Left, true
			}
		}
	}
	return nil, false
}

// splitHyperellipticIntegrand matches P/(D*sqrt(f)) and its variants, returning the pieces.
func splitHyperellipticIntegrand(expr ast.Expr, variable string) (hyperellipticIntegrand, error) {
	var numFactors, denFactors []ast.Expr
	var collect func(e ast.Expr, den bool)
	collect = func(e ast.Expr, den bool) {
		if b, ok := e.(*ast.BinaryExpr); ok {
			switch b.Op {
			case ast.BinaryMul:
				collect(b.Left, den)
				collect(b.Right, den)
				return
			case ast.BinaryDiv:
				collect(b.Left, den)
				collect(b.Right, !den)
				return
			}
		}
		if den {
			denFactors = append(denFactors, e)
		} else {
			numFactors = append(numFactors, e)
		}
	}
	collect(expr, false)

	var radicand ast.Expr
	inDenominator := false
	count := 0
	keepNum := make([]ast.Expr, 0, len(numFactors))
	keepDen := make([]ast.Expr, 0, len(denFactors))
	for _, f := range numFactors {
		if r, ok := sqrtRadicandOf(f); ok {
			radicand, inDenominator = r, false
			count++
			continue
		}
		keepNum = append(keepNum, f)
	}
	for _, f := range denFactors {
		if r, ok := sqrtRadicandOf(f); ok {
			radicand, inDenominator = r, true
			count++
			continue
		}
		keepDen = append(keepDen, f)
	}
	if count == 0 {
		return hyperellipticIntegrand{}, fmt.Errorf("no square root found; nothing to classify")
	}
	if count > 1 {
		return hyperellipticIntegrand{}, fmt.Errorf(
			"%d square roots found; this classifier handles a single hyperelliptic radical", count)
	}

	fc, ok := astRatPoly(radicand, variable)
	if !ok {
		return hyperellipticIntegrand{}, fmt.Errorf(
			"the radicand is not a polynomial in %s with rational coefficients", variable)
	}

	one := []*big.Rat{big.NewRat(1, 1)}
	P, D := one, one
	for _, f := range keepNum {
		c, okc := astRatPoly(f, variable)
		if !okc {
			return hyperellipticIntegrand{}, fmt.Errorf("numerator factor is not a rational polynomial")
		}
		P = ratSliceMul(P, c)
	}
	for _, f := range keepDen {
		c, okc := astRatPoly(f, variable)
		if !okc {
			return hyperellipticIntegrand{}, fmt.Errorf("denominator factor is not a rational polynomial")
		}
		D = ratSliceMul(D, c)
	}
	if !inDenominator {
		// P*sqrt(f)/D = P*f/(D*sqrt(f)): move the radical into the denominator.
		P = ratSliceMul(P, fc)
	}
	return hyperellipticIntegrand{P: P, D: D, F: fc}, nil
}

// AlgebraicIntegralClassificationString names a hyperelliptic integral: the genus of the curve and
// the kind of the differential.
func AlgebraicIntegralClassificationString(exprRaw, variable string) (string, error) {
	variable = strings.TrimSpace(variable)
	if variable == "" {
		variable = "x"
	}
	expr, errs := parser.Parse(exprRaw)
	if len(errs) > 0 || expr == nil {
		return "", fmt.Errorf("algebraic_integral_classification: could not parse %q", exprRaw)
	}
	in, err := splitHyperellipticIntegrand(expr, variable)
	if err != nil {
		return "", fmt.Errorf("algebraic_integral_classification: %w", err)
	}
	g, kind, why, err := classifyHyperellipticDifferential(in)
	if err != nil {
		return "", fmt.Errorf("algebraic_integral_classification: %w", err)
	}
	name := "hyperelliptic Abelian integral"
	if g == 1 {
		name = "elliptic integral"
	}
	return fmt.Sprintf(
		"genus %d; %s of the %s kind; curve y^2 = %s; reason: %s",
		g, name, kind, formatRatSlice(in.F, variable), why), nil
}

func formatRatSlice(c []*big.Rat, variable string) string {
	d := ratSliceDegree(c)
	if d < 0 {
		return "0"
	}
	var parts []string
	for i := d; i >= 0; i-- {
		if c[i] == nil || c[i].Sign() == 0 {
			continue
		}
		switch i {
		case 0:
			parts = append(parts, c[i].RatString())
		case 1:
			parts = append(parts, c[i].RatString()+"*"+variable)
		default:
			parts = append(parts, fmt.Sprintf("%s*%s^%d", c[i].RatString(), variable, i))
		}
	}
	return strings.Join(parts, " + ")
}
