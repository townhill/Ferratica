package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// The finite-place orbit certificate on any y² = M(x), M ∈ Q[x] squarefree of degree ≥ 3
// (Ferratica-89ww follow-up). Before, it covered y² = x⁴ + A only, through a Weierstrass
// map, and 1/((x−1)·√(x⁶+1)) printed "Undecided" although its class has orders 6 mod 7 and 9 mod 17.
// See SOUNDNESS (d) in finite_place_orbit_certificate.go for the places over x = ∞.

// TestFinitePlaceCurveOrdersAgreeWithCantor pins the general kernel against an INDEPENDENT
// computation: Cantor's algorithm in Mumford coordinates (a Python script, not this repository's
// code) on an odd-degree model, where [P₊ − P₋] = 2·[P₊ − ∞]. For x⁶ + 1 the model is
// v = c/(x − a), W = c²·y·(x − a)⁻³ with a a root of x⁶ + 1 mod p and c the leading coefficient of
// u⁶·M(a + 1/u), which needs a root, so p = 7 (where x⁶ + 1 has none) is not in the list. The
// pairs (9 mod 17, 21 mod 41) and (25 mod 7, 29 mod 17) are each incompatible (Trager Cor 6.5), so
// both classes are non-torsion independently of this code.
func TestFinitePlaceCurveOrdersAgreeWithCantor(t *testing.T) {
	for _, tc := range []struct {
		name   string
		expr   string
		x0     int64
		orders map[int64]int64
	}{
		{"x^6+1", "1/((x-1)*sqrt(x^6+1))", 1, map[int64]int64{17: 9, 41: 21, 73: 21, 89: 45}},
		{"x^5+1", "1/((x-1)*sqrt(x^5+1))", 1, map[int64]int64{7: 25, 17: 29}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			in := quarticTargetResidueInputs(t, tc.expr)
			curve, ok := finitePlaceCurveModel(in.ext)
			if !ok || curve.genus != 2 || curve.quartic {
				t.Fatalf("model: %+v ok=%v", curve, ok)
			}
			for p, want := range tc.orders {
				red := curve.atPrime(p)
				if red == nil {
					t.Fatalf("p = %d: no good reduction", p)
				}
				got, ok := red.order(tc.x0)
				if !ok || got != want {
					t.Fatalf("p = %d: order %d (ok=%v), Cantor gives %d", p, got, ok, want)
				}
			}
		})
	}
}

func TestFinitePlaceCurveModel(t *testing.T) {
	for _, tc := range []struct {
		expr          string
		ok            bool
		genus         int
		quartic       bool
		lcSquare      bool
		holomorphicAt bool // f dx holomorphic at the places over x = ∞ (even degree only)
	}{
		{"1/((x-1)*sqrt(x^6+1))", true, 2, false, true, true},
		{"1/((x-1)*sqrt(x^5+1))", true, 2, false, true, false},
		{"1/((x-1)*sqrt(2*x^6+1))", true, 2, false, false, true},
		{"x^4/((x-1)*sqrt(2*x^6+1))", true, 2, false, false, false},
		{"1/((x-1)*sqrt(x^8+1))", true, 3, false, true, true},
		{"1/((x-1)*sqrt(x^3+2))", true, 1, false, true, false},
		{"x/((x+2)*sqrt(1+x^4))", true, 1, true, true, true},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			in := quarticTargetResidueInputs(t, tc.expr)
			curve, ok := finitePlaceCurveModel(in.ext)
			if ok != tc.ok {
				t.Fatalf("model ok = %v, want %v", ok, tc.ok)
			}
			if !ok {
				return
			}
			if curve.genus != tc.genus || curve.quartic != tc.quartic || ratIsSquare(curve.lc) != tc.lcSquare {
				t.Fatalf("model %+v: want genus %d, quartic %v, lc square %v", curve, tc.genus, tc.quartic, tc.lcSquare)
			}
			if got := finitePlaceHolomorphicAtInfinity(curve, in.A, in.denom, in.field); got != tc.holomorphicAt {
				t.Fatalf("holomorphic at infinity = %v, want %v (A = %s, denom = %s)", got, tc.holomorphicAt, in.A.Rep, in.denom)
			}
		})
	}
}

// TestStripRadicandFactorsFromPole: over K = Q the pole polynomial keeps the branch factor
// (reducedResidueEliminationTarget only strips over a number field), so a prime at which M̄ and the
// pole polynomial share a root would be skipped. The orbit's x₀ = 1 is not a root of M, so it
// survives the exact division.
func TestStripRadicandFactorsFromPole(t *testing.T) {
	in := quarticTargetResidueInputs(t, "1/((x-1)*sqrt(x^6+1))")
	curve, ok := finitePlaceCurveModel(in.ext)
	if !ok {
		t.Fatal("no curve model")
	}
	if in.pole.Degree() != 7 {
		t.Fatalf("pole polynomial %s: expected (x − 1)(x⁶ + 1) over K = Q", in.pole)
	}
	got := stripRadicandFactorsFromPole(in.pole, curve, in.field)
	if got.Degree() != 1 {
		t.Fatalf("stripped pole %s, want x − 1", got)
	}
	coeffs, ok := reducePolyOverKModP(got, "", 0, 101)
	if !ok || evalCoeffsModP(coeffs, 1, 101) != 0 {
		t.Fatalf("stripped pole %s does not vanish at x = 1", got)
	}
}

// generalCurveCases are proved non-elementary by the certificate. Each has one pole place pair
// (x₀, ±y₀) and one even quadratic residue orbit; the columns are what the certificate must report.
var generalCurveCases = []struct {
	name     string
	expr     string
	genus    int
	rational bool   // K = Q
	infinity string // substring of the SOUNDNESS (d) case
}{
	// The reported target: genus 2, even degree, monic.
	{"genus 2 target", "1/((x-1)*sqrt(x^6+1))", 2, true, "two degree-one places"},
	{"genus 2, linear numerator", "x/((x+2)*sqrt(x^6+1))", 2, true, "two degree-one places"},
	// Odd degree: one ι-fixed place over ∞.
	{"genus 2, odd degree", "1/((x-1)*sqrt(x^5+1))", 2, true, "odd degree"},
	{"genus 3, odd degree", "1/((x-1)*sqrt(x^7+1))", 3, true, "odd degree"},
	{"genus 3, even degree", "1/((x-1)*sqrt(x^8+1))", 3, true, "two degree-one places"},
	// Genus 1 off the x⁴ + A shape (the Weierstrass kernel does not apply).
	{"genus 1 cubic", "1/((x-1)*sqrt(x^3+2))", 1, true, "odd degree"},
	// Non-square leading coefficient: holomorphic at ∞, or the Legendre condition on lc = 2.
	{"lc 2, holomorphic at infinity", "1/((x-1)*sqrt(2*x^6+1))", 2, true, "holomorphic"},
	{"lc 2, square at the witness prime", "x^4/((x-1)*sqrt(2*x^6+1))", 2, true, "K(√2)"},
	// K = Q(√3): the orbit z² − 3/28 has rational coefficients, r = √21/14 ∉ K.
	{"K = Q(sqrt3)", "x/((x+sqrt(3))*sqrt(x^6+1))", 2, false, "two degree-one places"},
}

func TestFinitePlaceOrbitGeneralCurveCertifies(t *testing.T) {
	for _, tc := range generalCurveCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			in := quarticTargetResidueInputs(t, tc.expr)
			cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field)
			if !ok || cert == nil {
				t.Fatalf("%s: expected a certified verdict (orbits %v)", tc.expr, in.orbits)
			}
			t.Logf("%s: witness p=%d, orders %v mod %d vs %v mod %d; %s", tc.expr, cert.IsolationPrime,
				cert.OrdersP, cert.PrimeP, cert.OrdersQ, cert.PrimeQ, cert.InfinityArgument)
			if cert.Genus != tc.genus || cert.RationalConstantField != tc.rational || cert.RadicandConst != 0 ||
				cert.Radicand == "" || !strings.Contains(cert.InfinityArgument, tc.infinity) {
				t.Fatalf("malformed certificate: %+v", cert)
			}
			if len(cert.OrdersP) != 1 || len(cert.OrdersQ) != 1 ||
				!twoPrimeOrdersForceNonTorsion(cert.OrdersP[0], cert.PrimeP, cert.OrdersQ[0], cert.PrimeQ) {
				t.Fatalf("orders do not force non-torsion: %+v", cert)
			}
			if !strings.Contains(cert.Description, "Hensel witness") || !strings.Contains(cert.Description, cert.Radicand) {
				t.Fatalf("description lacks the witness or the curve: %s", cert.Description)
			}
			proof := finitePlaceOrbitLogPartProof(in.Rz, in.orbits, in.A, nil, in.denom, in.ext, in.field)
			if proof == nil || proof.MixedResidueCertificate == nil || proof.MixedResidueCertificate.FinitePlaceOrbit == nil {
				t.Fatalf("log-part wrapper did not return the typed proof: %+v", proof)
			}
			res := nonElementaryResult(&NonElementaryCertificate{Reason: proof.Reason})
			attachTypedLogPartProof(res, proof)
			if !res.Certificate.provesNonElementary() {
				t.Fatal("the wrapper's proof does not cross the bridge")
			}
		})
	}
}

// TestFinitePlaceOrbitGeneralCurveDeclines are the rows the certificate must NOT decide.
//
//   - x⁴/((x−1)·√(2x⁶+6)): residues ±r = ±1/(2√2) at (1, ±√8), and f dx has residues ∓1/√2 at the
//     two places over ∞ (f = (√2/2)(1 + t + …) in t = 1/x). So r is a RATIONAL multiple of an
//     infinite residue, the divisor of the basis element is P₊ − P₋ ∓ 2(∞₊ − ∞₋), not P₊ − P₋, and
//     non-torsion of [P₊ − P₋] would prove nothing. The plain witness exists (−c = 1/8 is a
//     non-residue mod 5); what declines is SOUNDNESS (d)'s condition that lc = 2 be a square at the
//     witness prime, which can never hold together with −c a non-residue because −c·lc = 1/4.
//   - 1/((x−1)·√(x⁶+3)): the residues ±1/2 are rational, so they lie in Q_p at every prime and the
//     orbits are linear; there is no even quadratic orbit.
//   - 1/((x²−2)·√(x⁶+1)): the residue ±1/(6√2) sits at TWO place pairs (x = ±√2), so the orbit has
//     multiplicity 2 in R and is not one place pair.
func TestFinitePlaceOrbitGeneralCurveDeclines(t *testing.T) {
	t.Run("residue at infinity a rational multiple of r", func(t *testing.T) {
		in := quarticTargetResidueInputs(t, "x^4/((x-1)*sqrt(2*x^6+6))")
		curve, ok := finitePlaceCurveModel(in.ext)
		if !ok || curve.lc.Cmp(big.NewRat(2, 1)) != 0 {
			t.Fatalf("model %+v ok=%v: want y² = 2x⁶ + 6", curve, ok)
		}
		if finitePlaceHolomorphicAtInfinity(curve, in.A, in.denom, in.field) {
			t.Fatal("f dx has a pole at the places over x = ∞")
		}
		lcSquare, _ := finitePlaceInfinityCondition(curve, in.A, in.denom, in.field)
		if lcSquare == nil {
			t.Fatal("the infinity condition must require lc to be a square at the witness prime")
		}
		var orbit *polynomial.PolyOverField
		for _, o := range in.orbits {
			if evenQuadraticOrbit(o) {
				orbit = o
			}
		}
		if orbit == nil {
			t.Fatalf("no even quadratic orbit in %v", in.orbits)
		}
		if _, _, ok := henselIsolationWitness(in.Rz, orbit, in.field); !ok {
			t.Fatal("the decline must come from the infinity condition, but no plain witness exists")
		}
		if _, _, ok := henselIsolationWitnessWithSquare(in.Rz, orbit, in.field, lcSquare); ok {
			t.Fatal("a witness with lc = 2 a square must not exist when −c·lc is a square")
		}
		if cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field); ok {
			t.Fatalf("must decline, got %+v", cert)
		}
	})
	for _, expr := range []string{"1/((x-1)*sqrt(x^6+3))", "1/((x^2-2)*sqrt(x^6+1))"} {
		t.Run(expr, func(t *testing.T) {
			in := quarticTargetResidueInputs(t, expr)
			if cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field); ok {
				t.Fatalf("must decline, got %+v", cert)
			}
		})
	}
}
