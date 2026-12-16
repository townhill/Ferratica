package algebraic

import (
	"errors"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-xffvm: the finite-place orbit certificate on SINGLE-orbit inputs. Each row has
// one pole place pair P± = (x₀, ±y₀) on y² = x⁴ + A and one residue orbit z² − r² with r = x₀/y₀
// (f = a₁(x)·y/den, a₁(x₀)/(den'(x₀)·y₀) for den = x − x₀). The residue polynomial has RATIONAL
// coefficients even over K = Q(√d), so residuePolynomialNeedsCoefficientField is false and the
// K path never ran; and the multi-orbit rescue that does run the certificate is not reached for one
// orbit. Measured orders of [P₊−P₋] (Y² = X³ − 4AX), with x₀ = −√d for the first five rows:
//
//	x+√2, A = 1:  4 (p=31), 4 (p=41), 6 (p=71), 10 (p=79)
//	x+√3, A = 1:  10 (p=13), 6 (p=37), 18 (p=71)
//	x+√5, A = 1:  2 (p=5), 6 (p=11), 10 (p=19), 6 (p=59)
//	x+√2, A = 2:  6 (p=23), 12 (p=47), 6 (p=71), 10 (p=73)
//	x+√3, A = −1: 3 (p=23), 6 (p=47), 9 (p=71), 5 (p=73)
//	x+2 over Q:   10 (p=13), 10 (p=19), 22 (p=43), 4 (p=47)
//
// and every listed row has an incompatible pair, so each class is non-torsion.
var singleOrbitCases = []struct {
	name      string
	expr      string
	rationalK bool
	r2        *big.Rat // r² for the orbit z² − r²
}{
	{"sqrt2", "x/((x+sqrt(2))*sqrt(1+x^4))", false, big.NewRat(2, 5)},
	{"sqrt3", "x/((x+sqrt(3))*sqrt(1+x^4))", false, big.NewRat(3, 10)},
	{"sqrt5", "x/((x+sqrt(5))*sqrt(1+x^4))", false, big.NewRat(5, 26)},
	{"sqrt2 radicand x^4+2", "x/((x+sqrt(2))*sqrt(x^4+2))", false, big.NewRat(1, 3)},
	{"sqrt3 radicand x^4-1", "x/((x+sqrt(3))*sqrt(x^4-1))", false, big.NewRat(3, 8)},
	{"K=Q x+2", "x/((x+2)*sqrt(1+x^4))", true, big.NewRat(4, 17)},
	{"K=Q constant numerator", "1/((x+2)*sqrt(1+x^4))", true, big.NewRat(1, 17)},
}

// soleEvenQuadraticOrbit returns the one nonzero residue orbit and checks it is z² − r2 up to a
// constant factor.
func soleEvenQuadraticOrbit(t *testing.T, orbits []*polynomial.PolyOverField, r2 *big.Rat) *polynomial.PolyOverField {
	t.Helper()
	if len(orbits) != 1 {
		t.Fatalf("expected exactly one nonzero residue orbit, got %d: %v", len(orbits), orbits)
	}
	q := orbits[0]
	if !evenQuadraticOrbit(q) {
		t.Fatalf("orbit %s is not z² + c", q)
	}
	lc := q.LeadingCoeff()
	if lc == nil || lc.Num == nil || lc.Num.Const == nil || q.Const == nil || q.Const.Num == nil || q.Const.Num.Const == nil {
		t.Fatalf("orbit %s does not have rational coefficients", q)
	}
	got := new(big.Rat).Quo(q.Const.Num.Const, lc.Num.Const)
	got.Quo(got, q.Const.Den.Const)
	got.Mul(got, lc.Den.Const)
	got.Neg(got)
	if got.Cmp(r2) != 0 {
		t.Fatalf("orbit %s has r² = %s, want %s", q, got.RatString(), r2.RatString())
	}
	return q
}

func TestFinitePlaceOrbitSingleOrbitCertifies(t *testing.T) {
	for _, tc := range singleOrbitCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			in := quarticTargetResidueInputs(t, tc.expr)
			q := soleEvenQuadraticOrbit(t, in.orbits, tc.r2)
			if !polynomial.PolyOverFieldHasRationalCoeffs(in.Rz) {
				t.Fatalf("R = %s: expected rational coefficients", in.Rz)
			}
			// The reason the residue-lattice K path never saw these rows.
			if residuePolynomialNeedsCoefficientField(in.Rz, in.field) {
				t.Fatalf("R = %s: the K path must be skipped for rational R", in.Rz)
			}
			if got := constantFieldIsRationals(in.field); got != tc.rationalK {
				t.Fatalf("constantFieldIsRationals = %v, want %v", got, tc.rationalK)
			}
			if _, _, ok := henselIsolationWitness(in.Rz, q, in.field); !ok {
				t.Fatalf("orbit %s: no Hensel isolation witness", q)
			}

			cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field)
			if !ok || cert == nil {
				t.Fatal("expected a certified non-elementary verdict")
			}
			t.Logf("%s: witness p=%d alpha=%d, orders %v mod %d vs %v mod %d",
				tc.expr, cert.IsolationPrime, cert.IsolationConstRoot, cert.OrdersP, cert.PrimeP, cert.OrdersQ, cert.PrimeQ)
			if cert.RationalConstantField != tc.rationalK || cert.OrbitDegree != 2 {
				t.Fatalf("malformed certificate: %+v", cert)
			}
			// One pole place pair, so one order per prime, and the two must be incompatible.
			if len(cert.OrdersP) != 1 || len(cert.OrdersQ) != 1 ||
				!twoPrimeOrdersForceNonTorsion(cert.OrdersP[0], cert.PrimeP, cert.OrdersQ[0], cert.PrimeQ) {
				t.Fatalf("orders do not force non-torsion: %+v", cert)
			}

			// The log-part wrapper returns the typed proof that attachTypedLogPartProof moves onto
			// the result.
			proof := finitePlaceOrbitLogPartProof(in.Rz, in.orbits, in.A, nil, in.pole, in.ext, in.field)
			if proof == nil || proof.MixedResidueCertificate == nil || proof.MixedResidueCertificate.FinitePlaceOrbit == nil {
				t.Fatalf("log-part wrapper did not return the typed proof: %+v", proof)
			}
			if proof.Status != finitePlaceOrbitStatus || !errors.Is(proof, ErrNonElementaryLogPart) {
				t.Fatalf("log-part proof has status %q, errors.Is(ErrNonElementaryLogPart) = %v",
					proof.Status, errors.Is(proof, ErrNonElementaryLogPart))
			}
			res := nonElementaryResult(&NonElementaryCertificate{Reason: proof.Reason})
			attachTypedLogPartProof(res, proof)
			if !res.Certificate.provesNonElementary() {
				t.Fatal("the wrapper's proof does not cross the bridge")
			}
		})
	}
}

// TestFinitePlaceOrbitSingleOrbitCompatibleOrdersDecline is the decline control. On
// x/((x+1)·√(1+x⁴)) the orbit 2z² − 1 is isolated (a witness exists), so the certificate reaches
// the order stage, but [P₊−P₋] has order 2 at every usable prime: the orders are compatible with a
// global 2-torsion class, which proves nothing either way. It must decline. (The integral is
// non-elementary for a different reason, proved by the torsion log part; see
// TestReportedTargetTorsionLogPartProofCrossesThePublicBoundary in polynomial/.)
func TestFinitePlaceOrbitSingleOrbitCompatibleOrdersDecline(t *testing.T) {
	in := quarticTargetResidueInputs(t, "x/((x+1)*sqrt(1+x^4))")
	q := soleEvenQuadraticOrbit(t, in.orbits, big.NewRat(1, 2))
	if !constantFieldIsRationals(in.field) {
		t.Fatal("expected K = Q")
	}
	if _, _, ok := henselIsolationWitness(in.Rz, q, in.field); !ok {
		t.Fatal("the decline must come from the orders, but no isolation witness was found")
	}
	usable := 0
	for _, p := range smallOddPrimesForReduction(199) {
		m, ok := quarticFinitePlaceOrderModP(1, p-1, p)
		if !ok {
			continue
		}
		usable++
		if m != 2 {
			t.Fatalf("[P₊−P₋] at x₀ = −1 has order %d mod %d, want 2", m, p)
		}
	}
	if usable < 8 {
		t.Fatalf("only %d usable primes up to 199", usable)
	}
	if cert, ok := certifyFinitePlaceOrbitNonElementary(in.Rz, in.orbits, in.A, in.pole, in.denom, in.ext, in.field); ok {
		t.Fatalf("compatible orders must decline, got %+v", cert)
	}
	if proof := finitePlaceOrbitLogPartProof(in.Rz, in.orbits, in.A, nil, in.pole, in.ext, in.field); proof != nil {
		t.Fatalf("compatible orders must decline in the log part, got %+v", proof)
	}
}

// TestFinitePlaceOrbitRationalFieldRejectsVariables pins the K = Q reduction: no constant is
// substituted, so a coefficient carrying any variable (a symbolic parameter, or an algebraic
// constant left as a tower generator) cannot be reduced, and the certificate declines.
func TestFinitePlaceOrbitRationalFieldRejectsVariables(t *testing.T) {
	field := polynomial.NewDifferentialField("x")
	if !constantFieldIsRationals(field) {
		t.Fatal("a field with no algebraic constant is K = Q")
	}
	roots, constVar, ok := constantFieldSimpleRootsModP(field, 7)
	if !ok || constVar != "" || len(roots) != 1 {
		t.Fatalf("K = Q: simple roots (%v, %q, %v), want one placeholder and no constant variable", roots, constVar, ok)
	}
	if _, cv, okR := constantFieldRootModP(field, 7); !okR || cv != "" {
		t.Fatalf("K = Q: root (constVar %q, ok %v), want ok with no constant variable", cv, okR)
	}
	if constantFieldIsRationals(sqrt5ConstantField(t)) || constantFieldIsRationals(nil) {
		t.Fatal("Q(√5) and a nil field are not treated as K = Q")
	}

	rational := zPolyInts(-4, 0, 17) // 17z² − 4
	if got, okR := reducePolyOverKModP(rational, "", 0, 7); !okR || len(got) != 3 || got[2] != 3 || got[0] != 3 {
		t.Fatalf("17z² − 4 mod 7 = (%v, %v), want [3 0 3]", got, okR)
	}
	param := polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(
		polynomial.NewPolyVar("a"), polynomial.NewPolyConst(big.NewRat(1, 1))))
	withParam := rational.Add(param)
	if got, okR := reducePolyOverKModP(withParam, "", 0, 7); okR {
		t.Fatalf("a parameter coefficient must not reduce over K = Q, got %v", got)
	}
}
