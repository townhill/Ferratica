package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// ModString returns the canonical residue of value modulo modulus.
func ModString(valueExpr, modulusExpr string) (string, error) {
	value, err := parseIntBigExpr(valueExpr, "mod value")
	if err != nil {
		return "", err
	}
	modulus, err := parsePositiveIntBigExpr(modulusExpr, "mod modulus")
	if err != nil {
		return "", err
	}
	return normalizeModBig(value, modulus).String(), nil
}

// ModInverseString returns the multiplicative inverse of value modulo modulus,
// or "no inverse" when gcd(value, modulus) != 1.
func ModInverseString(valueExpr, modulusExpr string) (string, error) {
	value, err := parseIntBigExpr(valueExpr, "mod_inverse value")
	if err != nil {
		return "", err
	}
	modulus, err := parsePositiveIntBigExpr(modulusExpr, "mod_inverse modulus")
	if err != nil {
		return "", err
	}
	inv, ok := modInverseBig(value, modulus)
	if !ok {
		return "no inverse", nil
	}
	return inv.String(), nil
}

// SolveCongruenceString solves a*x ≡ b (mod m), returning either a canonical
// congruence class or "no solution".
func SolveCongruenceString(aExpr, bExpr, modulusExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "solve_congruence coefficient")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "solve_congruence right-hand side")
	if err != nil {
		return "", err
	}
	modulus, err := parsePositiveIntBigExpr(modulusExpr, "solve_congruence modulus")
	if err != nil {
		return "", err
	}
	residue, familyModulus, ok := solveLinearCongruenceBig(a, b, modulus)
	if !ok {
		return "no solution", nil
	}
	return formatCongruenceFamily("x", residue, familyModulus), nil
}

// CRTString solves a simultaneous congruence system x ≡ r_i (mod m_i).
func CRTString(residuesRaw, moduliRaw string) (string, error) {
	residues, err := parseExactIntList(residuesRaw, "crt residues")
	if err != nil {
		return "", err
	}
	moduli, err := parsePositiveIntList(moduliRaw, "crt moduli")
	if err != nil {
		return "", err
	}
	if len(residues) != len(moduli) {
		return "", fmt.Errorf("crt requires the same number of residues and moduli")
	}
	if len(residues) == 0 {
		return "", fmt.Errorf("crt requires at least one congruence")
	}
	residue, modulus, ok := crtSolveBig(residues, moduli)
	if !ok {
		return "no solution", nil
	}
	return formatCongruenceFamily("x", residue, modulus), nil
}

// LinearDiophantineString solves a*x + b*y = c over the integers.
func LinearDiophantineString(aExpr, bExpr, cExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "linear_diophantine coefficient a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "linear_diophantine coefficient b")
	if err != nil {
		return "", err
	}
	c, err := parseIntBigExpr(cExpr, "linear_diophantine right-hand side")
	if err != nil {
		return "", err
	}
	out, ok := solveLinearDiophantineText(a, b, c)
	if !ok {
		return "no solution", nil
	}
	return out, nil
}

func parsePositiveIntBigExpr(expr, what string) (*big.Int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	nRat, ok := evalNumericRat(parsed)
	if !ok || nRat == nil {
		return nil, fmt.Errorf("%s must be an exact integer expression", what)
	}
	if !nRat.IsInt() {
		return nil, fmt.Errorf("%s must be an integer", what)
	}
	nBig := new(big.Int).Set(nRat.Num())
	if nBig.Sign() <= 0 {
		return nil, fmt.Errorf("%s must be positive", what)
	}
	return nBig, nil
}

func parseExactIntList(raw, what string) ([]*big.Int, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", what, err)
	}
	values := make([]*big.Int, 0, len(parts))
	for i, part := range parts {
		value, err := parseIntBigExpr(part, fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
		values = append(values, value)
	}
	return values, nil
}

func parsePositiveIntList(raw, what string) ([]*big.Int, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", what, err)
	}
	values := make([]*big.Int, 0, len(parts))
	for i, part := range parts {
		value, err := parsePositiveIntBigExpr(part, fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
		values = append(values, value)
	}
	return values, nil
}

func normalizeModBig(value, modulus *big.Int) *big.Int {
	if modulus == nil || modulus.Sign() <= 0 {
		return big.NewInt(0)
	}
	out := new(big.Int).Mod(new(big.Int).Set(value), modulus)
	if out.Sign() < 0 {
		out.Add(out, modulus)
	}
	return out
}

func modInverseBig(value, modulus *big.Int) (*big.Int, bool) {
	if modulus == nil || modulus.Sign() <= 0 {
		return nil, false
	}
	reduced := normalizeModBig(value, modulus)
	g := new(big.Int)
	s := new(big.Int)
	g.GCD(s, nil, reduced, modulus)
	if g.Cmp(big.NewInt(1)) != 0 {
		return nil, false
	}
	return normalizeModBig(s, modulus), true
}

func solveLinearCongruenceBig(a, b, modulus *big.Int) (*big.Int, *big.Int, bool) {
	if modulus == nil || modulus.Sign() <= 0 {
		return nil, nil, false
	}
	aNorm := normalizeModBig(a, modulus)
	bNorm := normalizeModBig(b, modulus)
	d := new(big.Int)
	s := new(big.Int)
	d.GCD(s, nil, aNorm, modulus)
	if new(big.Int).Mod(bNorm, d).Sign() != 0 {
		return nil, nil, false
	}

	aReduced := new(big.Int).Quo(aNorm, d)
	bReduced := new(big.Int).Quo(bNorm, d)
	modReduced := new(big.Int).Quo(modulus, d)
	if modReduced.Sign() == 0 {
		return nil, nil, false
	}

	inv, ok := modInverseBig(aReduced, modReduced)
	if !ok {
		return nil, nil, false
	}
	residue := normalizeModBig(new(big.Int).Mul(inv, bReduced), modReduced)
	return residue, modReduced, true
}

func crtSolveBig(residues, moduli []*big.Int) (*big.Int, *big.Int, bool) {
	if len(residues) == 0 || len(residues) != len(moduli) {
		return nil, nil, false
	}
	currentResidue := normalizeModBig(residues[0], moduli[0])
	currentModulus := new(big.Int).Set(moduli[0])
	for i := 1; i < len(residues); i++ {
		nextResidue := normalizeModBig(residues[i], moduli[i])
		nextModulus := moduli[i]
		mergedResidue, mergedModulus, ok := crtCombineBig(currentResidue, currentModulus, nextResidue, nextModulus)
		if !ok {
			return nil, nil, false
		}
		currentResidue = mergedResidue
		currentModulus = mergedModulus
	}
	return currentResidue, currentModulus, true
}

func crtCombineBig(r1, m1, r2, m2 *big.Int) (*big.Int, *big.Int, bool) {
	if m1 == nil || m2 == nil || m1.Sign() <= 0 || m2.Sign() <= 0 {
		return nil, nil, false
	}
	r1 = normalizeModBig(r1, m1)
	r2 = normalizeModBig(r2, m2)

	diff := new(big.Int).Sub(r2, r1)
	d := new(big.Int)
	s := new(big.Int)
	d.GCD(s, nil, m1, m2)
	if new(big.Int).Mod(diff, d).Sign() != 0 {
		return nil, nil, false
	}

	m1Reduced := new(big.Int).Quo(m1, d)
	m2Reduced := new(big.Int).Quo(m2, d)
	diffReduced := new(big.Int).Quo(diff, d)
	inv := normalizeModBig(s, m2Reduced)
	t := normalizeModBig(new(big.Int).Mul(diffReduced, inv), m2Reduced)

	combinedModulus := new(big.Int).Mul(m1Reduced, m2)
	combinedResidue := new(big.Int).Add(r1, new(big.Int).Mul(m1, t))
	combinedResidue = normalizeModBig(combinedResidue, combinedModulus)
	return combinedResidue, combinedModulus, true
}

func formatCongruenceFamily(variable string, residue, modulus *big.Int) string {
	if modulus == nil || modulus.Sign() <= 0 {
		return variable + " arbitrary integer"
	}
	if modulus.Cmp(big.NewInt(1)) == 0 {
		return variable + " arbitrary integer"
	}
	return variable + " ≡ " + normalizeModBig(residue, modulus).String() + " (mod " + modulus.String() + ")"
}

func solveLinearDiophantineText(a, b, c *big.Int) (string, bool) {
	if a.Sign() == 0 && b.Sign() == 0 {
		if c.Sign() == 0 {
			return "x arbitrary integer, y arbitrary integer", true
		}
		return "", false
	}

	d := new(big.Int)
	s := new(big.Int)
	t := new(big.Int)
	d.GCD(s, t, a, b)
	if new(big.Int).Mod(c, d).Sign() != 0 {
		return "", false
	}

	scale := new(big.Int).Quo(c, d)
	x0 := new(big.Int).Mul(s, scale)
	y0 := new(big.Int).Mul(t, scale)
	stepX := new(big.Int).Quo(new(big.Int).Set(b), d)
	stepY := new(big.Int).Quo(new(big.Int).Neg(new(big.Int).Set(a)), d)

	return formatLinearFamilyText(x0, y0, stepX, stepY), true
}

func formatLinearFamilyText(x0, y0, stepX, stepY *big.Int) string {
	xText := formatAffineIntegerFamily("x", x0, stepX)
	yText := formatAffineIntegerFamily("y", y0, stepY)
	if strings.Contains(xText, "arbitrary integer") && strings.Contains(yText, "arbitrary integer") {
		return "x arbitrary integer, y arbitrary integer"
	}
	return xText + ", " + yText + ", k in Z"
}

func formatAffineIntegerFamily(variable string, base, step *big.Int) string {
	if step == nil || step.Sign() == 0 {
		return variable + " = " + base.String()
	}
	if step.Cmp(big.NewInt(1)) == 0 {
		if base.Sign() == 0 {
			return variable + " = k"
		}
		return variable + " = " + base.String() + " + k"
	}
	if step.Cmp(big.NewInt(-1)) == 0 {
		if base.Sign() == 0 {
			return variable + " = -k"
		}
		return variable + " = " + base.String() + " - k"
	}
	// base + step*k in the form the other answers print: 4 + 5*k, -2 - 3*k, 3*k, -2*k.
	stepText := new(big.Int).Abs(step).String() + "*k"
	switch {
	case base.Sign() == 0 && step.Sign() > 0:
		return variable + " = " + stepText
	case base.Sign() == 0:
		return variable + " = -" + stepText
	case step.Sign() > 0:
		return variable + " = " + base.String() + " + " + stepText
	}
	return variable + " = " + base.String() + " - " + stepText
}
