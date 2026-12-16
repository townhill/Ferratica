package algebraic

import (
	"fmt"
	"math/big"
	"strings"
	"sync"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Core-level tests for Ferratica-y7kl (package algebraic). The end-to-end tests, which go
// through polynomial.IntegrateString and check rendered answers by complex automatic differentiation,
// are in mixed_orbit_residue_lattice_test.go (package algebraic_test).
//
// The bug. When R(z) has a nonzero RATIONAL root AND an algebraic orbit, the orbit's classical
// construction succeeds, so none of the lattice reroutes ran: they fire only on a typed decline or for
// a SOLE nonzero-residue orbit. For (1+9x^3)^(1/3)/(1+x^3)^2 on y^3 = 1+9x^3 the residues are the
// roots of z^3 + (7/36)^3 = (z + 7/36)(z^2 - (7/36) z + (7/36)^2): a rational root and a quadratic
// orbit, because K = b - a = 8 is a rational cube. Trager's Q-basis (Ch.5 §5.2, printed p.276) runs
// over ALL the residues, so the divisors couple across those two orbits and only the residue lattice
// sees it.

func y7klZ(coeffs ...int64) *polynomial.PolyOverField {
	p := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == 0 {
			continue
		}
		p = p.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(c, 1)), i))
	}
	return p
}

func TestMixedOrbitHelpers_OrbitCountAndRamificationClass(t *testing.T) {
	zFactor := y7klZ(0, 1)      // z: only the zero residue
	rational := y7klZ(-1, 3)    // 3z - 1: the rational root 1/3
	quadratic := y7klZ(1, 3, 9) // 9z^2 + 3z + 1
	otherQuad := y7klZ(2, 0, 1) // z^2 + 2
	cases := []struct {
		name    string
		factors []*polynomial.PolyOverField
		want    int
	}{
		{"bare z only", []*polynomial.PolyOverField{zFactor}, 0},
		{"rational root alone", []*polynomial.PolyOverField{zFactor, rational}, 1},
		{"rational root plus quadratic orbit", []*polynomial.PolyOverField{zFactor, rational, quadratic}, 2},
		{"two algebraic orbits", []*polynomial.PolyOverField{quadratic, otherQuad}, 2},
		{"a repeated associate counts once", []*polynomial.PolyOverField{rational, rational.Add(rational)}, 1},
	}
	for _, tc := range cases {
		if got := nonzeroResidueOrbitCount(tc.factors); got != tc.want {
			t.Errorf("%s: nonzeroResidueOrbitCount = %d, want %d", tc.name, got, tc.want)
		}
	}

	// Ramification classes. The nonzero orbits all live in class 1 while the branch primes of a Hermite
	// remainder contribute only the zero residue z^3 in class 3: one shared class, r = 1.
	p1 := rational.Mul(quadratic)
	p3 := zFactor.Mul(zFactor).Mul(zFactor)
	parts := &residueRamificationParts{parts: map[int]*polynomial.PolyOverField{1: p1, 3: p3}}
	factors := []*polynomial.PolyOverField{zFactor, rational, quadratic}
	if r, ok := parts.sharedNonzeroOrbitClass(factors); !ok || r != 1 {
		t.Errorf("zero residue in class 3, nonzero orbits in class 1: got r=%d ok=%v, want 1 true", r, ok)
	}
	// Two nonzero orbits in DIFFERENT classes: no single eq (4.10) numerator, so no claim.
	split := &residueRamificationParts{parts: map[int]*polynomial.PolyOverField{1: rational, 3: quadratic}}
	if _, ok := split.sharedNonzeroOrbitClass(factors); ok {
		t.Errorf("orbits in different ramification classes must not share a numerator")
	}
	// An orbit dividing two parts cannot be attributed to one class.
	ambiguous := &residueRamificationParts{parts: map[int]*polynomial.PolyOverField{1: quadratic, 3: quadratic}}
	if _, ok := ambiguous.sharedNonzeroOrbitClass([]*polynomial.PolyOverField{quadratic}); ok {
		t.Errorf("an orbit in two parts is not attributable to one class")
	}
	// Every pole prime ramified alike: that class's factor r is the shared one.
	three := &residueRamificationParts{parts: map[int]*polynomial.PolyOverField{3: p1}}
	if r, ok := three.sharedNonzeroOrbitClass(factors); !ok || r != 3 {
		t.Errorf("all orbits in class 3: got r=%d ok=%v, want 3 true", r, ok)
	}
	// forFactor is untouched and still reports 1 where it cannot attribute.
	if got := ambiguous.forFactor(quadratic); got != 1 {
		t.Errorf("forFactor must keep answering 1 for an unattributable factor, got %d", got)
	}
}

// TestMixedOrbitRescue_FactorStructureOfTheReproducers pins the premise: both reproducers have a
// nonzero rational root and a quadratic orbit in R(z), the shape no earlier route handled.
func TestMixedOrbitRescue_FactorStructureOfTheReproducers(t *testing.T) {
	cases := []struct {
		name string
		fx   func() *lbk5Fixture
	}{
		{"(2+x^3)^(1/3)/(1+x^3)^2", func() *lbk5Fixture { return c557Family2(t, 2, 1, 1, 1) }},
		{"(1+9x^3)^(1/3)/(1+x^3)^2", func() *lbk5Fixture { return c557Family2(t, 1, 9, 1, 1) }},
	}
	for _, tc := range cases {
		fx := tc.fx()
		factors, err := factorResiduePolynomial(fx.Rz, fx.field)
		if err != nil {
			t.Fatalf("%s: factorResiduePolynomial: %v", tc.name, err)
		}
		linear, quad := 0, 0
		for _, g := range factors {
			switch {
			case g.Degree() == 1 && g.Const != nil && !g.Const.IsZero():
				linear++
			case g.Degree() == 2:
				quad++
			}
		}
		if linear != 1 || quad != 1 || nonzeroResidueOrbitCount(factors) != 2 {
			t.Errorf("%s: R(z) = %s has %d nonzero rational root(s) and %d quadratic orbit(s), want 1 and 1",
				tc.name, fx.Rz.String(), linear, quad)
		}
	}
}

// c557Family2 builds (a + b x^3)^(1/3)/(c + d x^3)^2 on y^3 = a + b x^3, i.e. y/(c + d x^3)^2.
func c557Family2(t *testing.T, a, b, c, d int64) *lbk5Fixture {
	t.Helper()
	x := polynomial.NewPolyVar("x")
	x3 := x.Mul(x).Mul(x)
	rat := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
	M := x3.Mul(rat(b)).Add(rat(a))
	cd := x3.Mul(rat(d)).Add(rat(c))
	return lbk5Curve(t, M, 3, rat(1), 1, cd.Mul(cd))
}

// TestMixedOrbitRescue_CertifiesNonTorsionWithARationalRoot: (a+b x^3)^(1/3)/(1+x^3)^2 with a = 1 and
// b - a a rational cube m^3 has the residues of a rational root and a quadratic orbit, rho_s = c w^s
// with c = (2a-b)/(9 m^2), each at three places. (1+9x^3) is the bead's case 4 (m = 2). The route
// reaches the full-residue-divisor place reduction THROUGH the rescue and certifies the integral
// non-elementary; without the rescue the pipeline ended in an unverified candidate and an AppellF1
// fallback.
//
// Independent evidence that these ARE non-torsion (so the certificate is a true statement, not just
// self-consistent): a scratch Python computation, sharing no code with this repository, enumerated
// the nine places over 1 + x^3 = 0 in F_p, took the residue at each from the closed form
// r = -b x0/(9 y0^2) - (2/9) x0 y0 (checked against a power-series expansion at every place), grouped
// them into D_0, D_1, D_2 by residue value and computed the orders of C_1 = D_0 - D_2 and
// C_2 = D_1 - D_2 in the plane cubic Y^3 = Z^3 + b X^3 by its own chord-tangent law with the flex
// (0 : 1 : 1) as origin. For b = 9 they are 7 at p = 61 and 67, 1 at 73 and 13 at 103 (the orders this
// test logs); for b = 28 and b = 65 they vary from prime to prime (13, 4, 13, 7, 14, 19, ... and 13, 4,
// 2, 5, 7, 1, 7, 31, 37, 43, ...), which no torsion order allows.
func TestMixedOrbitRescue_CertifiesNonTorsionWithARationalRoot(t *testing.T) {
	for _, b := range []int64{9, 28, 65} {
		b := b
		t.Run(fmt.Sprintf("a=1,b=%d", b), func(t *testing.T) {
			fx := c557Family2(t, 1, b, 1, 1)
			if !fx.infinityIsZero {
				t.Fatalf("fixture must have provably zero residues at infinity")
			}
			factors, ferr := factorResiduePolynomial(fx.Rz, fx.field)
			if ferr != nil || nonzeroResidueOrbitCount(factors) != 2 {
				t.Fatalf("R(z) = %s must have exactly two nonzero-residue orbits (err %v)", fx.Rz.String(), ferr)
			}
			_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, fx.field, nil)
			var nonElem *NonElementaryLogPartError
			if !errorsAs(err, &nonElem) {
				t.Fatalf("IntegrateLogPart: want a certified non-elementary error, got %v", err)
			}
			if nonElem.Status != "certified_non_elementary_mixed_residue_lattice" || nonElem.MixedResidueCertificate == nil {
				t.Fatalf("status %q, certificate %v; want the mixed residue-lattice certificate", nonElem.Status, nonElem.MixedResidueCertificate)
			}
			cert := nonElem.MixedResidueCertificate
			if len(cert.PrimeOrders) == 0 || !strings.Contains(cert.Description, "FULL residue divisors") {
				t.Fatalf("the certificate did not come from the full-residue-divisor reduction: %q", cert.Description)
			}
			if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
				t.Errorf("orders %d@%d, %d@%d are not actually incompatible", cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
			}
			if !cert.CrossOrbit {
				t.Errorf("the deciding direction must couple the rational root with the quadratic orbit")
			}
			t.Logf("certificate: order %d at p=%d vs order %d at p=%d; all recorded orders:%s",
				cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ, lbk5Orders(cert.PrimeOrders))
		})
	}
}

// TestMixedOrbitRescue_OutOfScopeDeclinesCleanly: 1/((3+10x^3)(3+5x^3)^(2/3)) (a=3, b=5, c=3, d=10,
// ad = 2bc) is elementary in truth, but the field holding every place is out of reach. The number-field
// model needs a root of 3 + 5x^3 beyond the residue field K_c (dimension 6), giving E of dimension 18,
// and the PLACES themselves lie over the roots (-3/10)^(1/3) of the pole denominator, which are not in
// E either: the field that holds them all is Q(w, 2^(1/3), 3^(1/3), 5^(1/3)) of degree 54, above
// multiPlaceDimCap and elementaryTorsionDimCap. The route must decline with no terms and no claim
// (declining is not a proof), and in particular must not certify the integral non-elementary.
//
// This pins the DECLINE OF THE COMMON-RESIDUE-FIELD ROUTE. Since Ferratica-8nqp the integral
// itself is found one level up, by the per-orbit order-l divisor sum of IntegrateLogPart
// (k_divisor_sum_order.go), which needs only Q(w) of degree 3 and one nonlinear prime of degree 3
// (end to end: TestDivisorSumOrderEndToEnd_PlacesNeedingADegree54CommonField).
func TestMixedOrbitRescue_OutOfScopeDeclinesCleanly(t *testing.T) {
	fx := c557Family(t, 3, 5, 3, 10)
	out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
	if out.OK || len(out.EmittedTerms) != 0 || out.NonElementaryCertificate != nil || out.ElementaryCertificate != nil {
		t.Fatalf("out of scope must be a clean decline, got %+v", out)
	}
	bundle := fx.lattice(t)
	lifted, model, _, why := liftResidueBundleToCubicModelField(bundle, fx.basis, fx.Rz)
	if lifted == nil || model == nil {
		t.Logf("lift declined: %s", why)
		return
	}
	t.Logf("lift: K_c dimension %d, E dimension %d", bundle.Field.SF.Dim, lifted.Field.SF.Dim)
	// The cheap necessary test refutes the field without any root search: a prime that splits
	// completely in E leaves 10x^3 + 3 without its three roots.
	if poleFactorsMaySplitOverField(lifted.Field.SF, fx.den, fx.basis.Extension) {
		t.Errorf("poleFactorsMaySplitOverField must refute E for the pole factor 10x^3 + 3")
	}
	// and does not refute a field that does hold the places (the elementary member's E).
	ok1 := c557Family(t, 2, 1, 1, 1)
	b1 := ok1.lattice(t)
	l1, _, _, why1 := liftResidueBundleToCubicModelField(b1, ok1.basis, ok1.Rz)
	if l1 == nil || !poleFactorsMaySplitOverField(l1.Field.SF, ok1.den, ok1.basis.Extension) {
		t.Errorf("poleFactorsMaySplitOverField refuted a field that holds every place (%s)", why1)
	}
	places, reason := buildMultiPlaceResiduePointsOnModel(lifted.Field, lifted.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true, model)
	if places != nil || !strings.Contains(reason, "does not split") {
		t.Fatalf("the place search over E must decline because the pole roots are not in E, got places=%v reason=%q", places != nil, reason)
	}
}

// TestMixedOrbitRescue_ElementaryMemberVerifiesExactly: the elementary member
// 1/((1+x^3)(2+x^3)^(2/3)) (ad = 2bc, no Q-model) has R(z) = rational root x quadratic orbit. The core
// must RETURN log terms that pass the exact derivative gate.
func TestMixedOrbitRescue_ElementaryMemberVerifiesExactly(t *testing.T) {
	fx := c557Family(t, 2, 1, 1, 1)
	start := time.Now()
	terms, err := IntegrateLogPart(fx.h, fx.basis, fx.D, fx.field, nil)
	if err != nil || len(terms) == 0 {
		t.Fatalf("IntegrateLogPart: terms=%d err=%v", len(terms), err)
	}
	verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
	if verr != nil || !verified || mismatch {
		t.Fatalf("returned log part failed the exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	t.Logf("%d term(s) verified exactly in %s", len(terms), time.Since(start).Round(time.Millisecond))
}

// errorsAs is errors.As without importing errors under another name in this file's helpers.
func errorsAs(err error, target **NonElementaryLogPartError) bool {
	for err != nil {
		if e, ok := err.(*NonElementaryLogPartError); ok {
			*target = e
			return true
		}
		u, ok := err.(interface{ Unwrap() error })
		if !ok {
			return false
		}
		err = u.Unwrap()
	}
	return false
}

// TestMixedOrbitRescue_CoreVerdictThroughTheRegisteredIntegrator is the reachability test for the
// non-elementary verdict. polynomial.IntegrateExpr is run on the real input and its published answer
// is the AppellF1 special function (a certified special-function antiderivative, which says nothing
// about elementarity), so the verdict of the algebraic core is observed in two places on the
// production path: the integrator IntegrateExpr actually calls is wrapped, and the memo of the rescue
// (emptied first, so that only THIS call can have filled it) must hold the certified mixed
// residue-lattice error. The polynomial layer does not carry this certificate across the package
// boundary (certifiedNonElementaryReason threads only the obstruction certificates), which is why the
// reason string of the wrapped result is not asserted.
func TestMixedOrbitRescue_CoreVerdictThroughTheRegisteredIntegrator(t *testing.T) {
	mixedOrbitRescueCache.mu.Lock()
	mixedOrbitRescueCache.m = map[string]mixedOrbitRescueEntry{}
	mixedOrbitRescueCache.mu.Unlock()

	var mu sync.Mutex
	nonElementary := 0
	polynomial.RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *polynomial.PolyOverField, baseVar, extVar string,
		D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) (*polynomial.IntegrationResult, error) {
		res, err := integrateFromPolynomial(fNum, fDen, minimalPoly, baseVar, extVar, D, field, tracer)
		mu.Lock()
		if res != nil && !res.IsElementary {
			nonElementary++
		}
		mu.Unlock()
		return res, err
	})
	defer polynomial.RegisterAlgebraicIntegrator(integrateFromPolynomial)

	start := time.Now()
	out, err := polynomial.IntegrateExpr("(1+9*x^3)^(1/3)/(1+x^3)^2", "x", polynomial.DefaultIntegrateOptions())
	if err != nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	t.Logf("published outcome after %s: status=%s semantics=%s formatted=%s",
		time.Since(start).Round(time.Millisecond), out.Status, out.Semantics, out.Formatted)
	if out.Semantics == polynomial.IntegrationSemanticProvedElementary {
		t.Fatalf("a non-elementary integrand was published as a proved elementary answer: %s", out.Formatted)
	}
	mu.Lock()
	gotNonElementary := nonElementary
	mu.Unlock()
	if gotNonElementary == 0 {
		t.Fatalf("the algebraic core never returned a non-elementary result for the real input")
	}
	mixedOrbitRescueCache.mu.Lock()
	defer mixedOrbitRescueCache.mu.Unlock()
	certified := 0
	for _, e := range mixedOrbitRescueCache.m {
		var nonElem *NonElementaryLogPartError
		if e.handled && errorsAs(e.err, &nonElem) &&
			nonElem.Status == "certified_non_elementary_mixed_residue_lattice" &&
			nonElem.MixedResidueCertificate != nil && len(nonElem.MixedResidueCertificate.PrimeOrders) > 0 {
			certified++
		}
	}
	if certified == 0 {
		t.Fatalf("the rescue memo holds no certified mixed residue-lattice verdict (%d entries): the real input never reached the lattice through the rescue",
			len(mixedOrbitRescueCache.m))
	}
}
