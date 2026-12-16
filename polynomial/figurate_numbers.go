package polynomial

import (
	"fmt"
	"math/big"
)

// PolygonalString returns the k-gonal number P(k,n).
func PolygonalString(kExpr, nExpr string) (string, error) {
	k, n, err := parseFigurateArgs(kExpr, nExpr, "polygonal")
	if err != nil {
		return "", err
	}
	return polygonalBig(k, n).String(), nil
}

// PyramidalString returns the k-gonal pyramidal number Q(k,n).
func PyramidalString(kExpr, nExpr string) (string, error) {
	k, n, err := parseFigurateArgs(kExpr, nExpr, "pyramidal")
	if err != nil {
		return "", err
	}
	return pyramidalBig(k, n).String(), nil
}

// IsTriangularString reports whether n is triangular.
func IsTriangularString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntBigExpr(nExpr, "is_triangular argument")
	if err != nil {
		return "", err
	}
	index, ok := polygonalIndexBig(big.NewInt(3), n)
	if !ok {
		return "false", nil
	}
	return "true (index = " + index.String() + ")", nil
}

// IsPolygonalString reports whether value is a k-gonal number.
func IsPolygonalString(kExpr, valueExpr string) (string, error) {
	k, err := parsePositiveIntBigExpr(kExpr, "is_polygonal sides")
	if err != nil {
		return "", err
	}
	if k.Cmp(big.NewInt(3)) < 0 {
		return "", fmt.Errorf("is_polygonal sides must be at least 3")
	}
	value, err := parseNonNegativeIntBigExpr(valueExpr, "is_polygonal value")
	if err != nil {
		return "", err
	}
	index, ok := polygonalIndexBig(k, value)
	if !ok {
		return "false", nil
	}
	return "true (index = " + index.String() + ")", nil
}

func parseFigurateArgs(kExpr, nExpr, name string) (*big.Int, *big.Int, error) {
	k, err := parsePositiveIntBigExpr(kExpr, name+" sides")
	if err != nil {
		return nil, nil, err
	}
	if k.Cmp(big.NewInt(3)) < 0 {
		return nil, nil, fmt.Errorf("%s sides must be at least 3", name)
	}
	n, err := parseNonNegativeIntBigExpr(nExpr, name+" index")
	if err != nil {
		return nil, nil, err
	}
	return k, n, nil
}

func polygonalBig(k, n *big.Int) *big.Int {
	if n == nil || n.Sign() == 0 {
		return big.NewInt(0)
	}
	kMinusTwo := new(big.Int).Sub(k, big.NewInt(2))
	kMinusFour := new(big.Int).Sub(k, big.NewInt(4))
	quad := new(big.Int).Mul(kMinusTwo, new(big.Int).Mul(n, n))
	linear := new(big.Int).Mul(kMinusFour, n)
	num := new(big.Int).Sub(quad, linear)
	return num.Quo(num, big.NewInt(2))
}

func pyramidalBig(k, n *big.Int) *big.Int {
	if n == nil || n.Sign() == 0 {
		return big.NewInt(0)
	}
	kMinusTwo := new(big.Int).Sub(k, big.NewInt(2))
	inner := new(big.Int).Mul(kMinusTwo, n)
	inner.Sub(inner, k)
	inner.Add(inner, big.NewInt(5))
	num := new(big.Int).Mul(n, new(big.Int).Add(n, big.NewInt(1)))
	num.Mul(num, inner)
	return num.Quo(num, big.NewInt(6))
}

func polygonalIndexBig(k, value *big.Int) (*big.Int, bool) {
	if k == nil || value == nil || k.Cmp(big.NewInt(3)) < 0 || value.Sign() < 0 {
		return nil, false
	}
	if value.Sign() == 0 {
		return big.NewInt(0), true
	}
	kMinusTwo := new(big.Int).Sub(k, big.NewInt(2))
	kMinusFour := new(big.Int).Sub(k, big.NewInt(4))
	discriminant := new(big.Int).Mul(kMinusFour, kMinusFour)
	tmp := new(big.Int).Mul(big.NewInt(8), kMinusTwo)
	tmp.Mul(tmp, value)
	discriminant.Add(discriminant, tmp)
	sqrtDisc, ok := exactIntegerSquareRoot(discriminant)
	if !ok {
		return nil, false
	}
	numerator := new(big.Int).Add(kMinusFour, sqrtDisc)
	denominator := new(big.Int).Mul(big.NewInt(2), kMinusTwo)
	quotient := new(big.Int)
	remainder := new(big.Int)
	quotient.QuoRem(numerator, denominator, remainder)
	if remainder.Sign() != 0 || quotient.Sign() < 0 {
		return nil, false
	}
	if polygonalBig(k, quotient).Cmp(value) != 0 {
		return nil, false
	}
	return quotient, true
}

func exactIntegerSquareRoot(n *big.Int) (*big.Int, bool) {
	if n == nil || n.Sign() < 0 {
		return nil, false
	}
	root := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(root, root).Cmp(n) != 0 {
		return nil, false
	}
	return root, true
}
