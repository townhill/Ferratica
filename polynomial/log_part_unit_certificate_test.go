package polynomial

import (
	"math/big"
	"testing"
)

// certifyUnitModuloResiduePolynomial (log_part_unit_certificate.go) decides whether the leading
// coefficient of a log argument is a unit modulo the residue polynomial, by a gcd over Q at a
// specialization point (a certificate of the unit) with the exact extended Euclidean algorithm as
// the fallback.

func unitCertZPoly(t *testing.T, expr string) *PolyOverField {
	t.Helper()
	return normalizePolyOverFieldInput(parsePolyOverField(t, expr, "z"))
}

func TestCertifyUnitModuloResiduePolynomial(t *testing.T) {
	for _, tc := range []struct {
		name   string
		lc, s  string
		isUnit bool
	}{
		// gcd(z^2 + a, z^3 + b*z + 1) = 1 over Q(a,b): certified at the first point.
		{"parametric unit", "z^2 + a", "z^3 + b*z + 1", true},
		// A parametric common factor z - a: not a unit, and no point can certify it.
		{"parametric common factor", "(z - a)*(z + 1)", "(z - a)*(z^2 + 2)", false},
		// gcd 1 over Q(a), but the first point a = 2 makes z - 2 a common factor: the certificate
		// must not conclude from that point, and the exact fallback decides.
		{"accidental common factor at the first point", "z - 2", "(z - a)*(z^2 + 1)", true},
		// No symbols at all: the exact algorithm over Q decides.
		{"rational unit", "z + 1", "z^2 + 1", true},
		{"rational common factor", "z + 1", "z^2 + 2*z + 1", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := certifyUnitModuloResiduePolynomial(unitCertZPoly(t, tc.lc), unitCertZPoly(t, tc.s), "z")
			if tc.isUnit && err != nil {
				t.Fatalf("%s is a unit modulo %s, got %v", tc.lc, tc.s, err)
			}
			if !tc.isUnit && err == nil {
				t.Fatalf("%s is not a unit modulo %s, but was certified", tc.lc, tc.s)
			}
		})
	}
}

// A coefficient denominator a - 2 vanishes at the first point (a = 2); the second point
// certifies z/(a-2) + 1 as a unit modulo z^2 + a.
func TestCertifyUnitModuloResiduePolynomialSkipsVanishingDenominators(t *testing.T) {
	aMinus2 := NewPolyVar("a").Add(NewPolyConst(big.NewRat(-2, 1)))
	lc := NewPolyOverFieldMonomial("z", NewRationalFunc(polyOne, aMinus2), 1).
		Add(NewPolyOverFieldConst(NewRationalOne()))
	s := unitCertZPoly(t, "z^2 + a")
	if err := certifyUnitModuloResiduePolynomial(lc, s, "z"); err != nil {
		t.Fatalf("z/(a-2) + 1 is a unit modulo z^2 + a, got %v", err)
	}
	// The same leading coefficient against s = (z - 2 + (a - 2)*z^3)... keep it simple: against
	// (z + 1)*(z^2 + a) the gcd is 1 as well, certified at the second point.
	s2 := unitCertZPoly(t, "(z + 1)*(z^2 + a)")
	if err := certifyUnitModuloResiduePolynomial(lc, s2, "z"); err != nil {
		t.Fatalf("z/(a-2) + 1 is a unit modulo (z+1)(z^2+a), got %v", err)
	}
}

func TestUnitCertificatePointsAreDistinctAcrossAttempts(t *testing.T) {
	symbols := []string{"a", "b", "x"}
	seen := map[string]map[string]bool{}
	for attempt := 0; attempt < unitCertificateAttempts; attempt++ {
		point := unitCertificatePoint(symbols, attempt)
		if len(point) != len(symbols) {
			t.Fatalf("attempt %d assigned %d of %d symbols", attempt, len(point), len(symbols))
		}
		for _, v := range symbols {
			val := point[v].String()
			if seen[v] == nil {
				seen[v] = map[string]bool{}
			}
			if seen[v][val] {
				t.Fatalf("symbol %s repeats the value %s across attempts", v, val)
			}
			seen[v][val] = true
		}
		if point["a"].Cmp(point["b"]) == 0 || point["a"].Cmp(point["x"]) == 0 || point["b"].Cmp(point["x"]) == 0 {
			t.Fatalf("attempt %d gives two symbols the same value: %v", attempt, point)
		}
	}
	if got := unitCertificatePoint(nil, 0); len(got) != 0 {
		t.Fatalf("no symbols must give an empty point, got %v", got)
	}
	_ = big.NewRat
}
