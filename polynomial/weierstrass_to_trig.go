package polynomial

import (
	"math/big"
	"strings"
)

// TrigExpr represents a polynomial in sin(x) and cos(x) plus an optional x term:
//
//	Σ a_k cos^k(x) + sin(x)·Σ b_k cos^k(x) + c·x
type TrigExpr struct {
	EvenTerms []*RationalFunc // coefficients of cos^k(x)
	OddTerms  []*RationalFunc // coefficients of sin(x)*cos^k(x)
	XCoeff    *RationalFunc   // coefficient of x
}

// DetectOnePlusT2Power checks if den = c·(1+t²)^N. Returns (N, c, true) or ok=false.
func DetectOnePlusT2Power(den *PolyOverField, t string) (int, *RationalFunc, bool) {
	den = normalizePolyOverFieldInput(den)
	if den == nil || den.IsZero() {
		return 0, nil, false
	}
	if t == "" {
		t = den.Var
	}
	// Variable must match if present.
	if den.Var != "" && den.Var != t {
		return 0, nil, false
	}

	deg := den.Degree()
	if deg < 0 || deg%2 != 0 {
		return 0, nil, false
	}
	N := deg / 2
	if N == 0 {
		return 0, nil, false
	}

	lc := den.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return 0, nil, false
	}

	// Make monic by scaling with 1/lc.
	lcInv := lc.Inv()
	monic := den.Mul(NewPolyOverFieldConst(lcInv))

	// Constant term must be 1.
	if monic.Const == nil || !monic.Const.IsOne() {
		return 0, nil, false
	}

	// The odd coefficients of (1 + t^2)^N are zero. Without this test t^2 + (2/x)*t + 1 passed as
	// 1 + t^2, and the core's correct (t^2+1)/(x*t^2+2*t+x) = 1/(sin(x)+x) was printed as 1/x
	// (Ferratica-zm7jq).
	for exp := 1; exp < deg; exp += 2 {
		if c := coeffForExp(monic, exp); c != nil && !c.IsZero() {
			return 0, nil, false
		}
	}

	// Build expected coefficients for (1 + t^2)^N.
	for k := 0; k <= N; k++ {
		exp := 2 * k
		expected := binomialRat(N, k)
		actual := coeffForExp(monic, exp)
		if actual == nil || !actual.IsConstant() {
			return 0, nil, false
		}
		if !rationalFuncEqual(actual, NewRationalConst(expected)) {
			return 0, nil, false
		}
	}

	return N, lc, true
}

// WeierstrassToTrig converts num/den with den=c·(1+t²)^N to a TrigExpr in x.
// Returns (expr, true) on success; otherwise (nil, false).
func WeierstrassToTrig(num, den *PolyOverField, t, x string) (*TrigExpr, bool) {
	N, scalar, ok := DetectOnePlusT2Power(den, t)
	if !ok || scalar == nil || N < 1 {
		return nil, false
	}

	// Absorb scalar into numerator: num/c.
	scalarInv := scalar.Inv()
	scaledNum := num.Mul(NewPolyOverFieldConst(scalarInv))

	// Build (1+t²)^N for division.
	onePlusPow := onePlusT2Power(t, N)
	q, r, err := PolyDivide(scaledNum, onePlusPow)
	if err != nil {
		return nil, false
	}

	expr := &TrigExpr{
		EvenTerms: nil,
		OddTerms:  nil,
		XCoeff:    rationalZero,
	}

	// Allow a constant quotient term (base-field term).
	if q != nil && !q.IsZero() {
		if q.Head != nil || q.Const == nil || rationalFuncDependsOnVar(q.Const, t) {
			return nil, false
		}
		expr.addEven(0, q.Const)
	}

	// Convert each monomial in r.
	for term := r.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		if rationalFuncDependsOnVar(term.Coeff, t) {
			return nil, false
		}
		if term.Exp >= 2*N {
			return nil, false
		}
		mono := MonomialToTrig(term.Exp, N)
		if mono == nil {
			return nil, false
		}
		expr.addScaled(mono, term.Coeff)
	}

	// Constant term in r (exp=0) lives in r.Const.
	if r.Const != nil && !r.Const.IsZero() {
		if rationalFuncDependsOnVar(r.Const, t) {
			return nil, false
		}
		mono := MonomialToTrig(0, N)
		if mono == nil {
			return nil, false
		}
		expr.addScaled(mono, r.Const)
	}

	return expr, true
}

// MonomialToTrig maps t^m/(1+t²)^N (with m < 2N) to a TrigExpr using
// t = tan(x/2), the identity sin(x) = 2t/(1+t²), cos(x) = (1-t²)/(1+t²), and
// algebraic simplification to sin/cos powers.
func MonomialToTrig(m, N int) *TrigExpr {
	if N <= 0 || m < 0 || m >= 2*N {
		return nil
	}

	// Overall scale 2^{-N}.
	scale := new(big.Rat).SetInt(big.NewInt(1))
	scale.Quo(scale, powTwo(N))

	if m%2 == 0 {
		// m = 2k: t^{2k}/(1+t^2)^N = 2^{-N} (1+cos)^{N-k} (1-cos)^k
		k := m / 2
		polyPlus := expandOnePlusCos(N - k)
		polyMinus := expandOneMinusCos(k)

		res := &TrigExpr{EvenTerms: nil, OddTerms: nil, XCoeff: rationalZero}
		for powPlus, coeffPlus := range polyPlus {
			for powMinus, coeffMinus := range polyMinus {
				totalPow := powPlus + powMinus
				coeff := mulRat(scale, mulRat(coeffPlus, coeffMinus))
				res.addEven(totalPow, NewRationalConst(coeff))
			}
		}
		return res
	}

	// m = 2k+1: t^{2k+1}/(1+t^2)^N = 2^{-N} sin(x) (1+cos)^{N-k-1} (1-cos)^k
	k := (m - 1) / 2
	polyPlus := expandOnePlusCos(N - k - 1)
	polyMinus := expandOneMinusCos(k)

	res := &TrigExpr{EvenTerms: nil, OddTerms: nil, XCoeff: rationalZero}
	for powPlus, coeffPlus := range polyPlus {
		for powMinus, coeffMinus := range polyMinus {
			totalPow := powPlus + powMinus
			coeff := mulRat(scale, mulRat(coeffPlus, coeffMinus))
			res.addOdd(totalPow, NewRationalConst(coeff))
		}
	}
	return res
}

// String renders the trig expression.
func (t *TrigExpr) String(x string) string {
	if t == nil {
		return "0"
	}
	var parts []string

	// Even terms: Σ a_k cos^k(x)
	for k, coeff := range t.EvenTerms {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		base := "cos(" + x + ")"
		if k == 0 {
			base = ""
		}
		term := formatTrigTerm(coeff, base, k)
		if term != "" {
			parts = append(parts, term)
		}
	}

	// Odd terms: sin(x)·Σ b_k cos^k(x)
	for k, coeff := range t.OddTerms {
		if coeff == nil || coeff.IsZero() {
			continue
		}
		base := "sin(" + x + ")"
		if k > 0 {
			base += "*cos(" + x + ")"
			if k > 1 {
				base += "^" + intToString(k)
			}
		}
		term := formatTrigTerm(coeff, base, 0)
		if term != "" {
			parts = append(parts, term)
		}
	}

	// x term
	if t.XCoeff != nil && !t.XCoeff.IsZero() {
		parts = append(parts, formatTrigTerm(t.XCoeff, x, 0))
	}

	if len(parts) == 0 {
		return "0"
	}
	return joinWithPlus(parts)
}

// --- helpers ---

func (t *TrigExpr) addEven(power int, coeff *RationalFunc) {
	if coeff == nil || coeff.IsZero() {
		return
	}
	for len(t.EvenTerms) <= power {
		t.EvenTerms = append(t.EvenTerms, rationalZero)
	}
	if t.EvenTerms[power] == nil || t.EvenTerms[power].IsZero() {
		t.EvenTerms[power] = coeff
	} else {
		t.EvenTerms[power] = t.EvenTerms[power].Add(coeff)
	}
}

func (t *TrigExpr) addOdd(power int, coeff *RationalFunc) {
	if coeff == nil || coeff.IsZero() {
		return
	}
	for len(t.OddTerms) <= power {
		t.OddTerms = append(t.OddTerms, rationalZero)
	}
	if t.OddTerms[power] == nil || t.OddTerms[power].IsZero() {
		t.OddTerms[power] = coeff
	} else {
		t.OddTerms[power] = t.OddTerms[power].Add(coeff)
	}
}

func (t *TrigExpr) addScaled(other *TrigExpr, coeff *RationalFunc) {
	if other == nil || coeff == nil || coeff.IsZero() {
		return
	}
	for k, c := range other.EvenTerms {
		if c == nil || c.IsZero() {
			continue
		}
		t.addEven(k, c.Mul(coeff))
	}
	for k, c := range other.OddTerms {
		if c == nil || c.IsZero() {
			continue
		}
		t.addOdd(k, c.Mul(coeff))
	}
	if other.XCoeff != nil && !other.XCoeff.IsZero() {
		if t.XCoeff == nil || t.XCoeff.IsZero() {
			t.XCoeff = other.XCoeff.Mul(coeff)
		} else {
			t.XCoeff = t.XCoeff.Add(other.XCoeff.Mul(coeff))
		}
	}
}

func coeffForExp(p *PolyOverField, exp int) *RationalFunc {
	if p == nil {
		return nil
	}
	if exp == 0 {
		return p.Const
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == exp {
			return t.Coeff
		}
	}
	return rationalZero
}

func binomialRat(n, k int) *big.Rat {
	if k < 0 || k > n {
		return big.NewRat(0, 1)
	}
	num := new(big.Int).Binomial(int64(n), int64(k))
	return new(big.Rat).SetInt(num)
}

func powTwo(n int) *big.Rat {
	if n <= 0 {
		return big.NewRat(1, 1)
	}
	val := new(big.Int).Lsh(big.NewInt(1), uint(n))
	return new(big.Rat).SetInt(val)
}

// expandOnePlusCos returns coefficients of (1+cos x)^p as map power->coeff.
func expandOnePlusCos(p int) map[int]*big.Rat {
	res := make(map[int]*big.Rat)
	for k := 0; k <= p; k++ {
		res[k] = binomialRat(p, k)
	}
	return res
}

// expandOneMinusCos returns coefficients of (1 - cos x)^p as map power->coeff.
func expandOneMinusCos(p int) map[int]*big.Rat {
	res := make(map[int]*big.Rat)
	for k := 0; k <= p; k++ {
		coeff := binomialRat(p, k)
		if k%2 == 1 {
			coeff = new(big.Rat).Neg(coeff)
		}
		res[k] = coeff
	}
	return res
}

func mulRat(a, b *big.Rat) *big.Rat {
	if a == nil || b == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Mul(a, b)
}

func joinWithPlus(parts []string) string {
	if len(parts) == 0 {
		return ""
	}
	out := parts[0]
	for i := 1; i < len(parts); i++ {
		out += " + " + parts[i]
	}
	return out
}

func intToString(n int) string {
	return new(big.Int).SetInt64(int64(n)).String()
}

// formatTrigTerm renders coeff * base^power (power=0 means base as-is).
func formatTrigTerm(coeff *RationalFunc, base string, power int) string {
	if coeff == nil || coeff.IsZero() {
		return ""
	}

	coeffStr := coeff.String()
	if base == "" || base == "1" {
		return coeffStr
	}

	term := base
	if power > 1 {
		term += "^" + intToString(power)
	}

	// Handle ±1 coefficients cleanly.
	if coeff.IsOne() {
		return term
	}
	if coeff.Neg().IsOne() {
		return "-" + term
	}
	// Wrap coefficient if it's a sum/diff or starts negative to keep multiplication clear.
	if coeffStr != "" {
		if coeffStr[0] == '-' || strings.Contains(coeffStr, " + ") || strings.Contains(coeffStr, " - ") {
			return "(" + coeffStr + ")*" + term
		}
	}
	return coeffStr + "*" + term
}

// onePlusT2Power builds (1 + t^2)^N as PolyOverField.
func onePlusT2Power(t string, N int) *PolyOverField {
	if N <= 0 {
		return NewPolyOverFieldConst(rationalOne)
	}
	// Start with 1 + t^2.
	t2 := NewPolyOverFieldMonomial(t, rationalOne, 2)
	base := t2.Add(NewPolyOverFieldConst(rationalOne))
	res := NewPolyOverFieldConst(rationalOne)
	for i := 0; i < N; i++ {
		res = res.Mul(base)
	}
	return res
}
