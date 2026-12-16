package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type pythagoreanTriple struct {
	X *big.Int
	Y *big.Int
	Z *big.Int
}

func makePythagoreanTriple(x, y, z *big.Int) pythagoreanTriple {
	if x.Cmp(y) > 0 {
		x, y = y, x
	}
	return pythagoreanTriple{
		X: new(big.Int).Set(x),
		Y: new(big.Int).Set(y),
		Z: new(big.Int).Set(z),
	}
}

func formatPythagoreanTriple(triple pythagoreanTriple) string {
	return fmt.Sprintf("(%s, %s, %s)", triple.X.String(), triple.Y.String(), triple.Z.String())
}

func formatPythagoreanTripleList(triples []pythagoreanTriple) string {
	if len(triples) == 0 {
		return "[]"
	}
	parts := make([]string, 0, len(triples))
	for _, triple := range triples {
		parts = append(parts, formatPythagoreanTriple(triple))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func comparePythagoreanTriples(a, b pythagoreanTriple) bool {
	if cmp := a.Z.Cmp(b.Z); cmp != 0 {
		return cmp < 0
	}
	if cmp := a.X.Cmp(b.X); cmp != 0 {
		return cmp < 0
	}
	return a.Y.Cmp(b.Y) < 0
}

func validatePrimitivePythagoreanParameters(m, n *big.Int) error {
	if m == nil || n == nil || m.Sign() <= 0 || n.Sign() <= 0 {
		return fmt.Errorf("m and n must be positive integers")
	}
	if m.Cmp(n) <= 0 {
		return fmt.Errorf("require m > n")
	}
	if new(big.Int).GCD(nil, nil, m, n).Cmp(big.NewInt(1)) != 0 {
		return fmt.Errorf("m and n must be coprime")
	}
	if m.Bit(0) == n.Bit(0) {
		return fmt.Errorf("m and n must have opposite parity")
	}
	return nil
}

func buildPrimitivePythagoreanTriple(m, n *big.Int) (pythagoreanTriple, error) {
	if err := validatePrimitivePythagoreanParameters(m, n); err != nil {
		return pythagoreanTriple{}, err
	}
	twoMN := new(big.Int).Mul(new(big.Int).Set(m), n)
	twoMN.Mul(twoMN, big.NewInt(2))
	m2 := new(big.Int).Mul(new(big.Int).Set(m), m)
	n2 := new(big.Int).Mul(new(big.Int).Set(n), n)
	y := new(big.Int).Sub(m2, n2)
	z := new(big.Int).Add(m2, n2)
	return makePythagoreanTriple(twoMN, y, z), nil
}

func scalePythagoreanTriple(triple pythagoreanTriple, k *big.Int) pythagoreanTriple {
	return pythagoreanTriple{
		X: new(big.Int).Mul(new(big.Int).Set(triple.X), k),
		Y: new(big.Int).Mul(new(big.Int).Set(triple.Y), k),
		Z: new(big.Int).Mul(new(big.Int).Set(triple.Z), k),
	}
}

// PythagoreanTripleString returns the Euclid-parameterized Pythagorean triple
// (2kmn, k(m^2-n^2), k(m^2+n^2)).
func PythagoreanTripleString(mExpr, nExpr string, scaleExpr ...string) (string, error) {
	m, err := parsePositiveIntBigExpr(mExpr, "pythagorean_triple m")
	if err != nil {
		return "", err
	}
	n, err := parsePositiveIntBigExpr(nExpr, "pythagorean_triple n")
	if err != nil {
		return "", err
	}
	k := big.NewInt(1)
	if len(scaleExpr) > 0 {
		k, err = parsePositiveIntBigExpr(scaleExpr[0], "pythagorean_triple scale")
		if err != nil {
			return "", err
		}
	}
	primitive, err := buildPrimitivePythagoreanTriple(m, n)
	if err != nil {
		return "", err
	}
	return formatPythagoreanTriple(scalePythagoreanTriple(primitive, k)), nil
}

// PrimitivePythagoreanTriplesString enumerates primitive triples with hypotenuse
// at most the given limit.
func PrimitivePythagoreanTriplesString(limitExpr string) (string, error) {
	limit, err := parsePositiveIntBigExpr(limitExpr, "primitive_pythagorean_triples limit")
	if err != nil {
		return "", err
	}
	triples := primitivePythagoreanTriplesByHypotenuse(limit)
	return formatPythagoreanTripleList(triples), nil
}

func primitivePythagoreanTriplesByHypotenuse(limit *big.Int) []pythagoreanTriple {
	if limit == nil || limit.Sign() <= 0 {
		return nil
	}
	maxM := new(big.Int).Sqrt(limit)
	m := big.NewInt(2)
	n := big.NewInt(1)
	var triples []pythagoreanTriple
	for m.Cmp(maxM) <= 0 {
		n.SetInt64(1)
		for n.Cmp(m) < 0 {
			if err := validatePrimitivePythagoreanParameters(m, n); err == nil {
				triple, _ := buildPrimitivePythagoreanTriple(m, n)
				if triple.Z.Cmp(limit) <= 0 {
					triples = append(triples, triple)
				}
			}
			n.Add(n, big.NewInt(1))
		}
		m.Add(m, big.NewInt(1))
	}
	sort.Slice(triples, func(i, j int) bool { return comparePythagoreanTriples(triples[i], triples[j]) })
	return triples
}

// PythagoreanTriplesWithLegString enumerates primitive triples whose first
// (even) leg equals x, following the chapter convention.
func PythagoreanTriplesWithLegString(xExpr string) (string, error) {
	x, err := parsePositiveIntBigExpr(xExpr, "pythagorean_triples_with_leg argument")
	if err != nil {
		return "", err
	}
	xSquared := new(big.Int).Mul(new(big.Int).Set(x), x)
	divisors, err := positiveDivisorsBigInt(xSquared)
	if err != nil {
		return "", err
	}
	var triples []pythagoreanTriple
	seen := make(map[string]struct{})
	for _, d := range divisors {
		if d == nil || d.Sign() <= 0 {
			continue
		}
		e := new(big.Int).Quo(new(big.Int).Set(xSquared), d)
		if d.Cmp(e) > 0 {
			continue
		}
		if d.Bit(0) != e.Bit(0) {
			continue
		}
		y := new(big.Int).Sub(new(big.Int).Set(e), d)
		y.Quo(y, big.NewInt(2))
		if y.Sign() <= 0 {
			continue
		}
		z := new(big.Int).Add(new(big.Int).Set(e), d)
		z.Quo(z, big.NewInt(2))
		triple := makePythagoreanTriple(x, y, z)
		key := formatPythagoreanTriple(triple)
		if _, ok := seen[key]; ok {
			continue
		}
		seen[key] = struct{}{}
		triples = append(triples, triple)
	}
	sort.Slice(triples, func(i, j int) bool { return comparePythagoreanTriples(triples[i], triples[j]) })
	return formatPythagoreanTripleList(triples), nil
}

// IsPythagoreanTripleString tests whether x^2+y^2=z^2 and classifies the
// triple as primitive or not.
func IsPythagoreanTripleString(xExpr, yExpr, zExpr string) (string, error) {
	x, err := parsePositiveIntBigExpr(xExpr, "is_pythagorean_triple x")
	if err != nil {
		return "", err
	}
	y, err := parsePositiveIntBigExpr(yExpr, "is_pythagorean_triple y")
	if err != nil {
		return "", err
	}
	z, err := parsePositiveIntBigExpr(zExpr, "is_pythagorean_triple z")
	if err != nil {
		return "", err
	}
	left := new(big.Int).Mul(new(big.Int).Set(x), x)
	left.Add(left, new(big.Int).Mul(new(big.Int).Set(y), y))
	right := new(big.Int).Mul(new(big.Int).Set(z), z)
	if left.Cmp(right) != 0 {
		return "false", nil
	}
	if new(big.Int).GCD(nil, nil, x, y).Cmp(big.NewInt(1)) == 0 {
		return "true (primitive)", nil
	}
	return "true (non-primitive)", nil
}
