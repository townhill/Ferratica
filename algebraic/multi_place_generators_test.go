package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Tests for the multi-place elementary-side construction (Ferratica-c557, stage c557a,
// algebraic/multi_place_generators.go).
//
// The family. For a, b, c, d nonzero with ad != bc,
//
//	int dx / ((c + d x^3) (a + b x^3)^(2/3))   on   y^3 = a + b x^3
//
// is  y / ((c + d x^3)(a + b x^3)) dx. At the pole c + d x^3 = 0 the residue of dx/((c + dx^3) y^2)
// is 1/(3 d x0^2 y0^2), a root of z^3 = 2/(27 a b c^3) when ad = 2bc, and each residue sits at THREE
// places (multiplicity 3 in R(z)), so Phase D builds no divisor. For ad = 2bc the residue divisors
// are 2-torsion and the integral is elementary,
//
//	sum over w^3 = K of (w/(6 d K)) log(x y - w),   K = -b c^2/d^2   (checked in the end-to-end test).
//
// The a, b, c, d used here all have a Q-model of the curve (a rational root of the radicand and a
// rational-cube leading coefficient); see TestMultiPlaceScope_NoQModelRunsOverANumberField for the rest.

// c557Family builds y / ((c + d x^3)(a + b x^3)) on y^3 = a + b x^3, exactly as
// IntegrateWithField would see it after Hermite reduction.
func c557Family(t *testing.T, a, b, c, d int64) *lbk5Fixture {
	t.Helper()
	x := polynomial.NewPolyVar("x")
	x3 := x.Mul(x).Mul(x)
	rat := func(v int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(v, 1)) }
	M := x3.Mul(rat(b)).Add(rat(a))
	cd := x3.Mul(rat(d)).Add(rat(c))
	return lbk5Curve(t, M, 3, rat(1), 1, cd.Mul(M))
}

// c557Members are members of the ad = 2bc family with a Q-model. (1,1,2,4) is 1/2 of (1,1,1,2), kept
// to show the construction does not depend on the overall constant; (1,8,1,16) is the x -> 2x
// rescaling, and the last two change the rational root of the radicand.
var c557Members = [][4]int64{{1, 1, 1, 2}, {1, 8, 1, 16}, {1, 1, 2, 4}, {8, 1, 4, 1}, {27, 1, 27, 2}}

func c557Name(m [4]int64) string {
	return fmt.Sprintf("a=%d,b=%d,c=%d,d=%d", m[0], m[1], m[2], m[3])
}

func c557TermString(tm LogTerm) string {
	parts := []string{}
	if tm.CoeffPoly != nil {
		parts = append(parts, "P="+tm.CoeffPoly.String())
	}
	if tm.RootCoeffPoly != nil {
		parts = append(parts, "c(z)="+tm.RootCoeffPoly.String())
	}
	if tm.AlgArgument != nil {
		parts = append(parts, "arg="+tm.AlgArgument.String())
	}
	if tm.Coeff != nil {
		parts = append(parts, "coeff="+tm.Coeff.String())
	}
	if tm.Argument != nil && tm.Argument.Rep != nil {
		parts = append(parts, "argument="+tm.Argument.Rep.String())
	}
	return strings.Join(parts, "  ")
}

// TestMultiPlaceResiduePlaces_EveryResidueHasAllItsPlaces: Trager Ch.5 (printed p.278) says a root of
// R(z) of multiplicity m carries m places, and Phase D cannot represent that. The new search must
// return, for every residue root, exactly m places as points of E(K_c), all distinct and on the
// curve, with every combination divisor of degree zero.
func TestMultiPlaceResiduePlaces_EveryResidueHasAllItsPlaces(t *testing.T) {
	for _, m := range c557Members {
		m := m
		t.Run(c557Name(m), func(t *testing.T) {
			fx := c557Family(t, m[0], m[1], m[2], m[3])
			if !fx.infinityIsZero {
				t.Fatalf("fixture must have provably zero residues at infinity")
			}
			bundle := fx.lattice(t)
			crf, lat := bundle.Field, bundle.Lattice

			// The premise: Phase D declines because the orbit has three places per residue.
			sys, ok, err := BuildCombinationDivisorsOverK(crf, lat, fx.A, fx.DPrime, fx.den, nil, fx.basis, fx.D, nil)
			if err != nil || !ok || sys == nil {
				t.Fatalf("BuildCombinationDivisors: ok=%v err=%v", ok, err)
			}
			for i, pd := range sys.Places {
				if pd.Built {
					t.Fatalf("orbit %d: Phase D built a single place for a residue carried by three", i)
				}
			}

			places, reason := buildMultiPlaceResiduePoints(crf, lat, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true)
			if places == nil {
				t.Fatalf("multi-place search declined: %s", reason)
			}
			sf := crf.SF
			curveB := kConst(sf, places.Model.curveB)
			seen := map[string]bool{}
			for k, pts := range places.Points {
				want := crf.OrbitMultiplicity[crf.Roots[k].OrbitIndex]
				if want != 3 || len(pts) != want {
					t.Fatalf("root %d: %d places, multiplicity %d (want 3 and 3)", k, len(pts), want)
				}
				for _, pt := range pts {
					if pt.inf || !ecOnCurveK(sf, curveB, pt) {
						t.Fatalf("root %d: a place is not a finite point of E", k)
					}
					key := ecPointKey(pt)
					if seen[key] {
						t.Fatalf("root %d: a place repeats", k)
					}
					seen[key] = true
				}
			}
			if len(seen) != 3*len(crf.Roots) {
				t.Fatalf("%d distinct places for %d roots", len(seen), len(crf.Roots))
			}
			for j := 0; j < lat.Rank; j++ {
				deg := new(big.Int)
				for k := range crf.Roots {
					deg.Add(deg, new(big.Int).Mul(lat.IntCoords[k][j], big.NewInt(int64(len(places.Points[k])))))
				}
				if deg.Sign() != 0 {
					t.Fatalf("direction %d: degree %s, want 0", j, deg)
				}
			}
			t.Logf("%s: K_c dimension %d, rank %d, places per root %d", c557Name(m), sf.Dim, lat.Rank, len(places.Points[0]))
		})
	}
}

// TestMultiPlaceElementary_CoreFindsAndVerifiesTheIntegral is the point of the stage: through
// IntegrateLogPart, which runs the unchanged exact derivative gate, the core now RETURNS the log
// terms of an integral that ends in AppellF1 today. The gate is then re-run independently on the
// returned terms, and the certificate must record what was constructed: order 2 for every
// direction, built from the multi-place divisors.
func TestMultiPlaceElementary_CoreFindsAndVerifiesTheIntegral(t *testing.T) {
	for _, m := range c557Members {
		m := m
		t.Run(c557Name(m), func(t *testing.T) {
			fx := c557Family(t, m[0], m[1], m[2], m[3])
			start := time.Now()
			terms, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
			if err != nil {
				t.Fatalf("IntegrateLogPart: %v", err)
			}
			if len(terms) == 0 {
				t.Fatalf("IntegrateLogPart returned no terms")
			}
			verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
			if verr != nil || !verified || mismatch {
				t.Fatalf("the exact derivative gate rejects the returned terms: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
			}
			t.Logf("%s: %d term(s) in %v, exact gate passed", c557Name(m), len(terms), time.Since(start))
			for i, tm := range terms {
				t.Logf("  term %d: %s", i, c557TermString(tm))
			}
		})
	}

	t.Run("outcome records the multi-place construction", func(t *testing.T) {
		fx := c557Family(t, 1, 1, 1, 2)
		out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
		if !out.OK || out.NonElementaryCertificate != nil || len(out.EmittedTerms) == 0 {
			t.Fatalf("outcome: ok=%v status=%q terms=%d nonElementary=%v", out.OK, out.Status, len(out.EmittedTerms), out.NonElementaryCertificate != nil)
		}
		if out.Status != ElementaryGeneratorStatusEmitted {
			t.Errorf("status %q, want %q", out.Status, ElementaryGeneratorStatusEmitted)
		}
		cert := out.ElementaryCertificate
		if cert == nil || cert.CombinationDivisorStatus != MultiPlaceDivisorStatusConstructed ||
			!cert.GeneratorsDivisorVerified || !cert.AllCombinationTorsionChecked {
			t.Fatalf("certificate does not record the multi-place construction: %+v", cert)
		}
		if len(cert.Orders) != 2 {
			t.Fatalf("orders %v, want two directions", cert.Orders)
		}
		for j, ord := range cert.Orders {
			if ord.Cmp(big.NewInt(2)) != 0 {
				t.Errorf("direction %d: order %s, want 2 (the residue divisors are 2-torsion)", j, ord)
			}
		}
	})
}

// TestMultiPlaceElementary_NonMembersAreNotClaimedElementary: outside ad = 2bc the residue divisors
// are not torsion. The reduction scan certifies that and the new route must not run (it would only
// waste a construction) and above all must never emit terms.
func TestMultiPlaceElementary_NonMembersAreNotClaimedElementary(t *testing.T) {
	for _, m := range [][4]int64{{1, 1, 1, 3}, {1, 1, 1, 4}, {1, 1, 2, 5}} {
		m := m
		t.Run(c557Name(m), func(t *testing.T) {
			fx := c557Family(t, m[0], m[1], m[2], m[3])
			out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
			if len(out.EmittedTerms) != 0 || out.ElementaryCertificate != nil {
				t.Fatalf("a non-member (ad != 2bc) was given elementary terms: %+v", out)
			}
			if out.NonElementaryCertificate == nil {
				t.Fatalf("expected the place-reduction certificate (order incompatibility), got status %q", out.Status)
			}
		})
	}
}

// TestMultiPlaceGate_CandidateOrders pins the cost gate: the construction is attempted only when
// the reduction scan produced no certificate, recorded orders at enough primes for EVERY direction,
// and the lcm of the recorded orders is small. Each refusal is a decline, never a verdict.
func TestMultiPlaceGate_CandidateOrders(t *testing.T) {
	orders := func(prime int64, per ...int64) []PlaceReductionOrder {
		var out []PlaceReductionOrder
		for j, o := range per {
			out = append(out, PlaceReductionOrder{Prime: prime, Direction: j, Order: o})
		}
		return out
	}
	join := func(parts ...[]PlaceReductionOrder) []PlaceReductionOrder {
		var out []PlaceReductionOrder
		for _, p := range parts {
			out = append(out, p...)
		}
		return out
	}
	scan := func(o []PlaceReductionOrder) *placeReductionScan { return &placeReductionScan{Orders: o} }

	got, why := multiPlaceCandidateOrders(scan(join(orders(31, 2, 2), orders(43, 2, 2), orders(109, 2, 2))), 2)
	if got == nil || got[0].Int64() != 2 || got[1].Int64() != 2 {
		t.Fatalf("three primes of order 2: got %v (%s), want [2 2]", got, why)
	}
	// Order 1 (a principal class) is a torsion order too: N = 1.
	got, why = multiPlaceCandidateOrders(scan(join(orders(31, 1, 2), orders(43, 1, 2), orders(109, 1, 2))), 2)
	if got == nil || got[0].Int64() != 1 || got[1].Int64() != 2 {
		t.Fatalf("mixed orders 1 and 2: got %v (%s), want [1 2]", got, why)
	}
	if got, _ = multiPlaceCandidateOrders(scan(join(orders(31, 2, 2), orders(43, 2, 2))), 2); got != nil {
		t.Errorf("two primes only: the scan ran out of primes, the construction must not be attempted: %v", got)
	}
	// One direction short of primes is enough to refuse.
	if got, _ = multiPlaceCandidateOrders(scan(join(orders(31, 2, 2), orders(43, 2, 2), orders(109, 2))), 2); got != nil {
		t.Errorf("a direction with two primes: %v", got)
	}
	if got, _ = multiPlaceCandidateOrders(scan(join(orders(31, 97, 2), orders(43, 97, 2), orders(109, 97, 2))), 2); got != nil {
		t.Errorf("candidate order 97 > %d must be refused: %v", multiPlaceMaxOrder, got)
	}
	if got, _ = multiPlaceCandidateOrders(&placeReductionScan{Orders: orders(31, 2, 2), Certificate: &MixedResidueCertificate{}}, 2); got != nil {
		t.Errorf("a non-torsion certificate was present: %v", got)
	}
	if got, _ = multiPlaceCandidateOrders(nil, 2); got != nil {
		t.Errorf("no scan: %v", got)
	}
}

// TestMultiPlaceSoundness_DeclinesInsteadOfGuessing: every precondition of the search is enforced,
// and a divisor that is not COMPLETE is refused instead of being built from a subset of the places.
func TestMultiPlaceSoundness_DeclinesInsteadOfGuessing(t *testing.T) {
	fx := c557Family(t, 1, 1, 1, 2)
	bundle := fx.lattice(t)
	crf, lat := bundle.Field, bundle.Lattice

	if p, why := buildMultiPlaceResiduePoints(crf, lat, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, false); p != nil ||
		!strings.Contains(why, "infinity") {
		t.Errorf("without a proof that the residues at infinity vanish the search must decline, got %v %q", p != nil, why)
	}

	// The multiplicity is the number of places (Trager p.278). Claiming four places per residue must
	// make the three that exist an INCOMPLETE divisor.
	tampered := *crf
	tampered.OrbitMultiplicity = []int{4}
	if p, why := buildMultiPlaceResiduePoints(&tampered, lat, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true); p != nil ||
		!strings.Contains(why, "incomplete") {
		t.Errorf("a shortfall of places must be refused as incomplete, got %v %q", p != nil, why)
	}

	// A nontrivial coefficient field: the Q-model is not the model of the integrand's field.
	withEmb := *crf
	withEmb.Emb = &ConstEmbedding{}
	if p, _ := buildMultiPlaceResiduePoints(&withEmb, lat, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true); p != nil {
		t.Errorf("a coefficient field K != Q must decline")
	}

	// The scan is part of the gate: with no orders, the construction is not attempted.
	if out, ok := tryMultiPlaceElementaryOutcome(bundle, &placeReductionAttempt{Scan: &placeReductionScan{}, InfinityZero: true},
		fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz); ok || len(out.EmittedTerms) != 0 {
		t.Errorf("no recorded orders: the construction must not run")
	}
	if out, ok := tryMultiPlaceElementaryOutcome(bundle, nil, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz); ok || len(out.EmittedTerms) != 0 {
		t.Errorf("no scan attempt: the construction must not run")
	}
}

// TestMultiPlaceScope_NoQModelRunsOverANumberField: a per-prime model is finite-field only, and the
// Q-model needs a rational root of the radicand and a rational-cube leading coefficient, so the Q-model
// entry point still declines on 1/((1+4x^3)(1+2x^3)^(2/3)) (ad = 4 = 2bc: elementary in truth). Until
// Ferratica-y7kl this was the end of the road, and this test pinned a clean decline. The
// construction now runs over the number field E = K_c(root of 1 + 2x^3) (cubicModelOverK), and the
// emitted terms are accepted only by the unchanged exact derivative gate.
func TestMultiPlaceScope_NoQModelRunsOverANumberField(t *testing.T) {
	fx := c557Family(t, 1, 2, 1, 4)
	bundle := fx.lattice(t)
	if p, why := buildMultiPlaceResiduePoints(bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true); p != nil ||
		!strings.Contains(why, "no Q-model") {
		t.Fatalf("the Q-model entry point must still decline naming the missing Q-model, got %v %q", p != nil, why)
	}
	out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
	if !out.OK || len(out.EmittedTerms) == 0 || out.NonElementaryCertificate != nil || out.ElementaryCertificate == nil {
		t.Fatalf("the number-field construction must emit certified terms, got %+v", out)
	}
	if out.ElementaryCertificate.CombinationDivisorStatus != MultiPlaceDivisorStatusConstructed {
		t.Errorf("certificate does not record the multi-place construction: %+v", out.ElementaryCertificate)
	}
	terms, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	if err != nil || len(terms) == 0 {
		t.Fatalf("IntegrateLogPart: terms=%d err=%v", len(terms), err)
	}
	verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
	if verr != nil || !verified || mismatch {
		t.Fatalf("returned log part failed the exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) {
		t.Fatalf("a member of the ELEMENTARY family was certified non-elementary: %v", err)
	}
}

// TestMultiPlaceScope_MixedOrbitMemberCompletes: 1/((1+x^3)(2+x^3)^(2/3)) (a=2, b=1, c=1, d=1, ad = 2bc)
// has no Q-model either, and its residue sits at ONE place over K = Q(omega), so the ordinary Trager
// construction of an orbit of degree 2 (P = 9z^2 + 3z + 1) succeeds. But R(z) also has the nonzero
// RATIONAL root 1/3, the orbit's term is only a PARTIAL log part, and no lattice route ran: this test
// used to pin that older behaviour ("only pinned, not fixed"). Ferratica-y7kl fixes it: the
// assembled candidate is a verified mismatch, the whole R(z) goes through the lattice, and the core
// returns terms that pass the exact derivative gate.
func TestMultiPlaceScope_MixedOrbitMemberCompletes(t *testing.T) {
	fx := c557Family(t, 2, 1, 1, 1)
	bundle := fx.lattice(t)
	if p, why := buildMultiPlaceResiduePoints(bundle.Field, bundle.Lattice, fx.A, fx.DPrime, fx.den, fx.basis, fx.Rz, true); p != nil {
		t.Fatalf("the Q-model entry point must decline without a Q-model, got places (%s)", why)
	}
	out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
	if !out.OK || len(out.EmittedTerms) == 0 {
		t.Fatalf("the lattice pipeline must now emit terms here, got %+v", out)
	}
	terms, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	if err != nil || len(terms) == 0 {
		t.Fatalf("IntegrateLogPart: terms=%d err=%v", len(terms), err)
	}
	verified, mismatch, verr := verifyLogPartDerivative(fx.h, terms, fx.basis, fx.D, fx.field)
	if verr != nil || !verified || mismatch {
		t.Fatalf("returned log part failed the exact derivative gate: verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	// The common-residue-field route (the lattice pipeline) still emits over the degree-6 field
	// E = Q(omega, 2^(1/3)) when called directly.
	for i, tm := range out.EmittedTerms {
		if tm.CoeffPoly != nil && tm.CoeffPoly.Degree() != 6 {
			t.Errorf("lattice term %d has a RootSum of degree %d, want the degree-6 field E = Q(omega, 2^(1/3)): %s",
				i, tm.CoeffPoly.Degree(), c557TermString(tm))
		}
	}
	// IntegrateLogPart no longer reaches it here: since Ferratica-8nqp the mixed-orbit rescue
	// first builds ONE order-2 term per orbit over the orbit's own field (k_divisor_sum_order.go),
	// so the RootSum is over the quadratic orbit 9z^2 + 3z + 1 and the rational root is a plain log.
	for i, tm := range terms {
		if tm.CoeffPoly != nil && tm.CoeffPoly.Degree() != 2 {
			t.Errorf("term %d has a RootSum of degree %d, want the quadratic orbit itself: %s",
				i, tm.CoeffPoly.Degree(), c557TermString(tm))
		}
	}
	t.Logf("%d term(s), exact gate verified", len(terms))
}

// TestMultiPlaceMismatch_TorsionButNotElementary: (1+x^3)^(1/3)/(1+2x^3)^2 has torsion residue
// divisors (the same 2-torsion as above) but is NOT elementary: the holomorphic remainder is nonzero
// (1/(6y^2) dx up to a constant). The construction produces its candidate terms, the exact gate
// MISMATCHES, and the typed error keeps the candidates. This stage adds no non-elementary
// classification, so the result is the existing ElementaryGeneratorUnsupportedError.
func TestMultiPlaceMismatch_TorsionButNotElementary(t *testing.T) {
	fx := lbk5Cubic(t, 2, false)
	terms, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil)
	if len(terms) != 0 {
		t.Fatalf("terms were returned for a non-elementary integrand: %d", len(terms))
	}
	var eg *ElementaryGeneratorUnsupportedError
	if !errors.As(err, &eg) {
		t.Fatalf("want ElementaryGeneratorUnsupportedError, got %v", err)
	}
	if eg.Status != ElementaryGeneratorStatusMismatch {
		t.Fatalf("status %q, want %q", eg.Status, ElementaryGeneratorStatusMismatch)
	}
	if len(eg.CandidateTerms) == 0 {
		t.Fatalf("the mismatch must keep the candidate terms")
	}
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) || errors.Is(err, ErrNonElementaryLogPart) {
		t.Fatalf("this stage must not classify the integral as non-elementary: %v", err)
	}
	if verified, mismatch, verr := verifyLogPartDerivative(fx.h, eg.CandidateTerms, fx.basis, fx.D, fx.field); verr != nil || verified || !mismatch {
		t.Fatalf("the candidates must MISMATCH the exact gate, got verified=%v mismatch=%v err=%v", verified, mismatch, verr)
	}
	t.Logf("candidate terms (%d), for stage c557b:", len(eg.CandidateTerms))
	for i, tm := range eg.CandidateTerms {
		t.Logf("  candidate %d: %s", i, c557TermString(tm))
	}
	// Candidate terms are residue-correct: each is a log of a function whose divisor is a multiple
	// of C_j, so the certificate must say so.
	if eg.Certificate == nil || eg.Certificate.CombinationDivisorStatus != MultiPlaceDivisorStatusConstructed {
		t.Errorf("certificate does not record the multi-place construction: %+v", eg.Certificate)
	}

	// The whole pipeline may not report this integral as an elementary success.
	res, ierr := IntegrateWithField(fx.f, fx.basis, fx.D, nil)
	if ierr == nil && res != nil && res.IsElementary {
		t.Fatalf("IntegrateWithField reported an elementary result for a non-elementary integral")
	}
}

// TestMultiPlaceControls_PlaceReductionStillCertifiesNonTorsion: the route must not disturb the
// certificate it runs after. (1+x^3)^(1/3)/(1+3x^3)^2 has non-torsion residue divisors; the scan
// certifies it and no construction is attempted.
func TestMultiPlaceControls_PlaceReductionStillCertifiesNonTorsion(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
	if !out.OK || out.NonElementaryCertificate == nil || len(out.EmittedTerms) != 0 {
		t.Fatalf("want the certified non-elementary outcome, got %+v", out)
	}
	if out.Status != "certified_non_elementary_mixed_residue_lattice" {
		t.Errorf("status %q", out.Status)
	}
	if !strings.Contains(out.NonElementaryCertificate.Description, "FULL residue divisors") {
		t.Errorf("the certificate did not come from the full-residue-divisor reduction: %q", out.NonElementaryCertificate.Description)
	}
}
