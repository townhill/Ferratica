package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-4r0j: FactorUnivariateQ must return a factor list whose product is EXACTLY f.
//
// Before this bead the list dropped the SIGN of f and, for non-monic multiplicity layers, a
// rational scalar:
//
//	FactorUnivariateQ(-x^3+2)                  = [x^3-2]                        product -f
//	FactorUnivariateQ(-(x-1)(x-2)(x-3)(x-4))   = [x-3, x-2, x-4, x-1]           product -f
//	FactorUnivariateQ(-(1/2)(x-1)(x-2)(x-3))   = [1/2, x-2, x-1, x-3]           product -f
//	FactorUnivariateQ(-(x-1)^2 (x-2))          = [x-2, -x+1, -x+1]              product -f
//	FactorUnivariateQ((2x+1)^2 (3x+1)^2)       = [18x+6, 18x+6, 2x+1, 2x+1]     product 36 f
//
// (the first from recombination returning integer factors whose product is -FiPrim when
// lc(FiPrim) < 0, MCA Algorithm 15.2/15.19 require lc > 0 on input and Algorithm 15.5 step 1 moves
// the sign into the constant; the last two from Squarefree's layer scaling, bead
// Ferratica-ol8n, which 4r0j did not fix and which is now FIXED in Squarefree itself:
// Squarefree((2x+1)^2 (3x+1)^2) = [1/36, 1, 36x^2+30x+6] and Squarefree(-(x-1)^2 (x-2)) =
// [-1, x-2, -x+1], layers unchanged, element 0 the exact unit). The convention is: the list is
// [kappa?, factors...] with prod(list) == f exactly, kappa a separate constant factor at index 0,
// present iff kappa != 1; every NON-CONSTANT factor is exactly what it was before. The lists
// asserted below are unchanged by the ol8n fix, because kappa already absorbed the unit.
//
// The test is a FAMILY, as CLAUDE.md §6 requires. Every case is checked through
// FactorUnivariateQ, FactorUnivariateQCertified and FactorUnivariateQWithCertificate for
//
//	(i)   the product of the returned list equals f EXACTLY,
//	(ii)  every non-constant factor divides f,
//	(iii) at most one constant factor, and if present it sits at index 0 and is != 1,
//	(iv)  the multiset of non-constant degrees.
//
// The cases cover negative leading coefficients on every recombination tier (brute force,
// trace-pruned, the forced bounded-LLL tier and its step-10 degrade), the perfect-power binomial
// rescale, the unit-binomial skip (degree >= 32) and the certified cyclotomic path, rational
// content, multiplicities, and positive-lc controls whose exact output is pinned as it was BEFORE
// this change.

// sgnRat is the constant polynomial n/d.
func sgnRat(n, d int64) *PolyOverField {
	return NewPolyOverFieldConst(NewRationalConst(big.NewRat(n, d)))
}

// sgnRatLin is the linear polynomial x + c with c an exact rational n/d.
func sgnRatLin(n, d int64) *PolyOverField {
	return nmRatPoly("x", map[int]*big.Rat{1: big.NewRat(1, 1), 0: big.NewRat(n, d)})
}

// sgnPow is p^e.
func sgnPow(p *PolyOverField, e int) *PolyOverField {
	out := NewPolyOverFieldConst(NewRationalOne())
	for i := 0; i < e; i++ {
		out = out.Mul(p)
	}
	return out
}

// sgnNeg is -p.
func sgnNeg(p *PolyOverField) *PolyOverField { return sgnRat(-1, 1).Mul(p) }

// sgnFactorStrings renders a factor list.
func sgnFactorStrings(fs []*PolyOverField) []string {
	out := make([]string, len(fs))
	for i, g := range fs {
		out[i] = g.String()
	}
	return out
}

// sgnCheck asserts (i)-(iv) on one factor list. wantDegs == nil skips (iv) except that the
// non-constant degrees must add up to deg f (used where the tier legitimately under-splits).
func sgnCheck(t *testing.T, label string, f *PolyOverField, fs []*PolyOverField, wantDegs []int) {
	t.Helper()
	// (i) exact product.
	if !cfSameRational(t, cfProduct(fs), f) {
		t.Errorf("%s: product of the list %v is %v, want exactly %v", label, sgnFactorStrings(fs), cfProduct(fs), f)
	}
	// (ii) every non-constant factor divides f.
	for _, g := range fs {
		if g == nil || g.Degree() < 1 {
			continue
		}
		_, rem, err := PolyDivide(f, g)
		if err != nil || rem == nil || !rem.IsZero() {
			t.Errorf("%s: factor %v does not divide the input (rem=%v err=%v)", label, g, rem, err)
		}
	}
	// (iii) at most one constant factor, at index 0, != 1.
	consts := 0
	for idx, g := range fs {
		if g == nil || g.Degree() >= 1 {
			continue
		}
		consts++
		if idx != 0 {
			t.Errorf("%s: constant factor %v at index %d, want index 0 (list %v)", label, g, idx, sgnFactorStrings(fs))
		}
		if g.IsOne() && f.Degree() >= 1 {
			t.Errorf("%s: the constant factor is 1 (list %v)", label, sgnFactorStrings(fs))
		}
	}
	if consts > 1 {
		t.Errorf("%s: %d constant factors in %v", label, consts, sgnFactorStrings(fs))
	}
	// (iv) degrees.
	got := cfNonConstDegrees(fs)
	if wantDegs == nil {
		sum := 0
		for _, d := range got {
			sum += d
		}
		if f.Degree() >= 1 && sum != f.Degree() {
			t.Errorf("%s: non-constant degrees %v do not add up to deg f = %d", label, got, f.Degree())
		}
		return
	}
	if !cfIntsEqual(got, wantDegs) {
		t.Errorf("%s: non-constant degrees %v, want %v (list %v)", label, got, wantDegs, sgnFactorStrings(fs))
	}
}

type sgnCase struct {
	name string
	f    *PolyOverField
	// degs is the sorted non-constant degree multiset of the certified (complete) factorization.
	degs []int
	// legacyDegs overrides degs for the legacy API (FactorUnivariateQ and
	// FactorUnivariateQWithCertificate) where it deliberately differs: the unit-binomial skip
	// returns z^n +- 1 of degree >= 32 unfactored.
	legacyDegs []int
	// tier is a progress message the legacy run must have emitted, proving which tier was taken.
	tier string
}

func sgnCases() []sgnCase {
	x1 := sgnRatLin(-1, 1) // x - 1
	x2 := sgnRatLin(-2, 1)
	x3 := sgnRatLin(-3, 1)
	x4 := sgnRatLin(-4, 1)
	lin := nmLin
	var cases []sgnCase

	// Controls that were already exact: the degree-1 and quadratic fast paths.
	cases = append(cases,
		sgnCase{name: "ctrl_degree1_-3x+2", f: lin(-3, 2), degs: []int{1}},
		sgnCase{name: "ctrl_quadratic_-(x-1)(x-2)", f: sgnNeg(x1.Mul(x2)), degs: []int{1, 1}},
		sgnCase{name: "ctrl_quadratic_-2x^2+3x-1", f: cfPoly("x", map[int]int64{2: -2, 1: 3, 0: -1}), degs: []int{1, 1}},
	)

	// Irreducible with negative leading coefficient. x^3-2: Eisenstein at 2. x^5-x-3 is irreducible
	// over Q: modulo 5, x^5 - x - 3 has no root (x^5 = x mod 5, so it equals -3 != 0) and is
	// therefore the Artin-Schreier-type polynomial x^p - x - a, which is irreducible over F_5 for
	// a != 0 (Lang, Algebra, VI Thm 6.4); an irreducible reduction of the same degree, with the
	// leading coefficient a unit mod 5, makes it irreducible over Q. 7x^4-2: Eisenstein at 2 (2
	// divides every lower coefficient, 2 does not divide 7, 4 does not divide 2).
	cases = append(cases,
		sgnCase{name: "irreducible_-x^3+2", f: cfPoly("x", map[int]int64{3: -1, 0: 2}), degs: []int{3}},
		sgnCase{name: "irreducible_-x^5+x+3", f: cfPoly("x", map[int]int64{5: -1, 1: 1, 0: 3}), degs: []int{5}},
		sgnCase{name: "irreducible_-7x^4+2", f: cfPoly("x", map[int]int64{4: -7, 0: 2}), degs: []int{4}},
	)

	// Brute-force tier (few modular factors).
	cases = append(cases,
		sgnCase{name: "bruteforce_-(x-1)(x-2)(x-3)(x-4)", f: sgnNeg(x1.Mul(x2).Mul(x3).Mul(x4)), degs: []int{1, 1, 1, 1}},
		sgnCase{name: "bruteforce_(-2x+1)(3x-1)(x-5)", f: lin(-2, 1).Mul(lin(3, -1)).Mul(lin(1, -5)), degs: []int{1, 1, 1}},
		sgnCase{
			name: "bruteforce_-(x^2+1)(x^2+2)(x-3)",
			f:    sgnNeg(cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(cfPoly("x", map[int]int64{2: 1, 0: 2})).Mul(x3)),
			degs: []int{1, 2, 2},
		},
	)

	// Trace-pruned tier (19..26 lifted factors).
	cases = append(cases, sgnCase{
		name: "tracepruned_-prod_1_to_20",
		f:    sgnNeg(nmRootsProduct(1, 20)),
		degs: nmOnes(20),
		tier: "trace-pruned recombination found",
	})

	// Perfect-power binomial rescale with negative leading coefficient (odd n only: for even n a
	// negative lc is no n-th power). The legacy tier takes maybeNormalizePerfectPowerBinomial and
	// then recombination; the certified tier takes the cyclotomic split. -(16x^4-1) is the even-n
	// control that must NOT be rescaled.
	cases = append(cases,
		sgnCase{name: "binomial_rescale_1-8x^3", f: cfPoly("x", map[int]int64{3: -8, 0: 1}), degs: []int{1, 2}, tier: "detected perfect-power binomial"},
		sgnCase{name: "binomial_rescale_1-27x^3", f: cfPoly("x", map[int]int64{3: -27, 0: 1}), degs: []int{1, 2}, tier: "detected perfect-power binomial"},
		sgnCase{name: "binomial_rescale_1-32x^5", f: cfPoly("x", map[int]int64{5: -32, 0: 1}), degs: []int{1, 4}, tier: "detected perfect-power binomial"},
		sgnCase{name: "binomial_norescale_-(16x^4-1)", f: cfPoly("x", map[int]int64{4: -16, 0: 1}), degs: []int{1, 1, 2}},
		sgnCase{name: "binomial_rescale_positive_8x^3-1", f: cfPoly("x", map[int]int64{3: 8, 0: -1}), degs: []int{1, 2}, tier: "detected perfect-power binomial"},
	)

	// Unit-binomial skip (degree >= 32), negative leading coefficient. The legacy path returns the
	// binomial unfactored; the certified path splits it into cyclotomic factors. x^32-1 =
	// Phi_1 Phi_2 Phi_4 Phi_8 Phi_16 Phi_32 and x^33-1 = Phi_1 Phi_3 Phi_11 Phi_33.
	two33 := new(big.Int).Lsh(big.NewInt(1), 33)
	cases = append(cases,
		sgnCase{
			name: "binomial_skip_1-x^32", f: cfPoly("x", map[int]int64{32: -1, 0: 1}),
			degs: []int{1, 1, 2, 4, 8, 16}, legacyDegs: []int{32}, tier: "skipping full Z-factorization",
		},
		sgnCase{
			name: "binomial_skip_1-x^33", f: cfPoly("x", map[int]int64{33: -1, 0: 1}),
			degs: []int{1, 2, 10, 20}, legacyDegs: []int{33}, tier: "skipping full Z-factorization",
		},
		sgnCase{
			name: "binomial_skip_rescaled_1-2^33x^33", f: cfBinomial("x", new(big.Int).Neg(two33), 33, 1),
			degs: []int{1, 2, 10, 20}, legacyDegs: []int{33}, tier: "skipping full Z-factorization",
		},
		sgnCase{
			name: "binomial_skip_positive_x^32-1", f: cfPoly("x", map[int]int64{32: 1, 0: -1}),
			degs: []int{1, 1, 2, 4, 8, 16}, legacyDegs: []int{32}, tier: "skipping full Z-factorization",
		},
	)

	// Rational content.
	cases = append(cases,
		sgnCase{name: "content_-(1/2)(x-1)(x-2)(x-3)", f: sgnRat(-1, 2).Mul(x1).Mul(x2).Mul(x3), degs: []int{1, 1, 1}},
		sgnCase{
			name: "content_(-3/7)(x+1/2)(x-1/3)(x-5)",
			f:    sgnRat(-3, 7).Mul(sgnRatLin(1, 2)).Mul(sgnRatLin(-1, 3)).Mul(sgnRatLin(-5, 1)),
			degs: []int{1, 1, 1},
		},
		sgnCase{name: "content_(2/3)(-x^3+2)", f: sgnRat(2, 3).Mul(cfPoly("x", map[int]int64{3: -1, 0: 2})), degs: []int{3}},
		sgnCase{name: "content_(1/6)(x^3-2)", f: sgnRat(1, 6).Mul(cfPoly("x", map[int]int64{3: 1, 0: -2})), degs: []int{3}},
	)

	// Multiplicities (including the non-monic squared layer whose scalar Squarefree used to get
	// wrong, bead ol8n, fixed in Squarefree).
	cases = append(cases,
		sgnCase{name: "mult_-(x-1)^2(x-2)", f: sgnNeg(sgnPow(x1, 2).Mul(x2)), degs: []int{1, 1, 1}},
		sgnCase{name: "mult_-(x-1)^3(x-2)^2(x+3)", f: sgnNeg(sgnPow(x1, 3).Mul(sgnPow(x2, 2)).Mul(sgnRatLin(3, 1))), degs: []int{1, 1, 1, 1, 1, 1}},
		sgnCase{name: "mult_(2x+1)^2(3x+1)^2", f: sgnPow(lin(2, 1), 2).Mul(sgnPow(lin(3, 1), 2)), degs: []int{1, 1, 1, 1}},
		sgnCase{name: "mult_-(2x+1)^2(3x+1)(x-4)", f: sgnNeg(sgnPow(lin(2, 1), 2).Mul(lin(3, 1)).Mul(x4)), degs: []int{1, 1, 1, 1}},
		sgnCase{
			name: "mult_-(x^2+1)^2(x-1)",
			f:    sgnNeg(sgnPow(cfPoly("x", map[int]int64{2: 1, 0: 1}), 2).Mul(x1)),
			degs: []int{1, 2, 2},
		},
	)

	// Positive-lc controls: the output is pinned (sgnPinned) as it was before this change.
	cases = append(cases,
		sgnCase{name: "poscontrol_prod_1_to_6", f: nmRootsProduct(1, 6), degs: nmOnes(6)},
		sgnCase{name: "poscontrol_(x^2+1)(x-3)", f: cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(x3), degs: []int{1, 2}},
		sgnCase{name: "poscontrol_(1/2)(x-1)(x-2)(x-3)", f: sgnRat(1, 2).Mul(x1).Mul(x2).Mul(x3), degs: []int{1, 1, 1}},
	)

	return cases
}

// sgnPinned is the exact factor list (as strings, in order) that FactorUnivariateQ returned for
// each positive-lc control BEFORE bead 4r0j, captured by running this very case table on the
// unchanged factorization.go. These inputs were already exact, so the output must be byte for
// byte identical afterwards: the sign/scalar fix only ever touches the separate constant factor.
// The order is the deterministic one of the Cantor-Zassenhaus splitter (fixed seed 1); it was
// identical over repeated runs.
var sgnPinned = map[string][]string{
	"poscontrol_prod_1_to_6":          {"x - 1", "x - 4", "x - 3", "x - 5", "x - 2", "x - 6"},
	"poscontrol_(x^2+1)(x-3)":         {"x - 3", "x^2 + 1"},
	"poscontrol_(1/2)(x-1)(x-2)(x-3)": {"1/2", "x - 2", "x - 1", "x - 3"},
}

func TestFactorUnivariateQSignFamily(t *testing.T) {
	for _, c := range sgnCases() {
		c := c
		t.Run(c.name, func(t *testing.T) {
			legacyDegs := c.degs
			if c.legacyDegs != nil {
				legacyDegs = c.legacyDegs
			}

			rec := &cfTraceRecorder{}
			fs, err := FactorUnivariateQWithOptions(c.f, FactorizationOptions{Tracer: rec})
			if err != nil {
				t.Fatalf("FactorUnivariateQ: %v", err)
			}
			if c.tier != "" && !rec.saw(c.tier) {
				t.Fatalf("the input did not reach the expected tier (want progress %q, got %v)", c.tier, rec.msgs)
			}
			sgnCheck(t, "FactorUnivariateQ", c.f, fs, legacyDegs)
			if want, ok := sgnPinned[c.name]; ok {
				if got := sgnFactorStrings(fs); strings.Join(got, " | ") != strings.Join(want, " | ") {
					t.Errorf("FactorUnivariateQ output changed for a positive-lc control: got %v, want %v", got, want)
				}
			}

			cfs, cert, err := FactorUnivariateQWithCertificate(c.f)
			if err != nil {
				t.Fatalf("FactorUnivariateQWithCertificate: %v", err)
			}
			sgnCheck(t, "FactorUnivariateQWithCertificate", c.f, cfs, legacyDegs)
			if strings.Join(sgnFactorStrings(cfs), " | ") != strings.Join(sgnFactorStrings(fs), " | ") {
				t.Errorf("FactorUnivariateQWithCertificate %v differs from FactorUnivariateQ %v", sgnFactorStrings(cfs), sgnFactorStrings(fs))
			}
			if c.legacyDegs == nil && !cert {
				t.Errorf("FactorUnivariateQWithCertificate: not certified (degrees %v)", cfNonConstDegrees(cfs))
			}

			qfs, qcert, err := FactorUnivariateQCertified(c.f)
			if err != nil {
				t.Fatalf("FactorUnivariateQCertified: %v", err)
			}
			if !qcert {
				t.Errorf("FactorUnivariateQCertified: not certified (degrees %v)", cfNonConstDegrees(qfs))
			}
			sgnCheck(t, "FactorUnivariateQCertified", c.f, qfs, c.degs)
		})
	}
}

// The pinned positive-lc controls (see sgnPinned) are present in the table.
func TestFactorUnivariateQSignPinnedControlsPresent(t *testing.T) {
	names := map[string]bool{}
	for _, c := range sgnCases() {
		names[c.name] = true
	}
	for name := range sgnPinned {
		if !names[name] {
			t.Errorf("pinned control %q is not in the case table", name)
		}
	}
	for _, want := range []string{"poscontrol_prod_1_to_6", "poscontrol_(x^2+1)(x-3)", "poscontrol_(1/2)(x-1)(x-2)(x-3)"} {
		if _, ok := sgnPinned[want]; !ok {
			t.Errorf("positive-lc control %q has no pinned output", want)
		}
	}
}

// The forced bounded-LLL tier, on negative-lc inputs: the legacy mode (the LLL tier is the one
// that factors) and the certified mode with the step-10 degrade forced (the cofactor may stay
// unsplit, which is a correct but possibly non-irreducible factorization). The product must be
// exactly f either way and the constant factor sits at index 0.
func TestFactorUnivariateQSignForcedLLLTier(t *testing.T) {
	small := sgnNeg(cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(cfPoly("x", map[int]int64{2: 1, 0: -3})).
		Mul(nmLin(1, -3)).Mul(nmLin(2, 5)))
	big20 := sgnNeg(nmRootsProduct(1, 20))
	smallMixed := sgnRat(-2, 3).Mul(cfPoly("x", map[int]int64{2: 1, 0: 1})).Mul(cfPoly("x", map[int]int64{2: 1, 0: -3})).
		Mul(nmLin(1, -3)).Mul(nmLin(2, 5))
	posSmall := cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(cfPoly("x", map[int]int64{2: 1, 0: -3})).
		Mul(nmLin(1, -3)).Mul(nmLin(2, 5))

	for _, c := range []struct {
		name string
		f    *PolyOverField
		// legacyDegs / degradeDegs are the expected non-constant degrees of the legacy forced-LLL
		// run and of the certified step-10 degrade (nil = only the degree sum is checked: the
		// degrade of the 20-factor product legitimately leaves the cofactor unsplit).
		legacyDegs, degradeDegs []int
	}{
		{"-(x^2+1)(x^2-3)(x-3)(2x+5)", small, []int{1, 1, 2, 2}, []int{1, 1, 2, 2}},
		{"(-2/3)(x^2+1)(x^2-3)(x-3)(2x+5)", smallMixed, []int{1, 1, 2, 2}, []int{1, 1, 2, 2}},
		{"-prod_1_to_20", big20, nmOnes(20), nil},
		{"control_(x^2+1)(x^2-3)(x-3)(2x+5)", posSmall, []int{1, 1, 2, 2}, []int{1, 1, 2, 2}},
	} {
		c := c
		t.Run("legacy_"+c.name, func(t *testing.T) {
			fs, _, err := factorUnivariateQCore(c.f, NoOpTracer{}, newFactorWorkMeter(0), factorQMode{forceLLLTier: true})
			if err != nil {
				t.Fatalf("legacy forced LLL tier: %v", err)
			}
			sgnCheck(t, "legacy forced LLL tier", c.f, fs, c.legacyDegs)
		})
		t.Run("degrade_"+c.name, func(t *testing.T) {
			fs, _, err := factorUnivariateQCertifiedMode(c.f, FactorizationOptions{}, factorQMode{forceLLLTier: true, forceLLLGuardTrip: true})
			if err != nil {
				t.Fatalf("certified step-10 degrade: %v", err)
			}
			sgnCheck(t, "certified step-10 degrade", c.f, fs, c.degradeDegs)
		})
	}
}

// sgnIntLin is the integer polynomial a*x + b.
func sgnIntLin(a, b int64) *PolyInt {
	return &PolyInt{Coeffs: []*big.Int{big.NewInt(b), big.NewInt(a)}}
}

// The end-to-end certificate of factorProductInvariant.constantFactor: it computes kappa exactly,
// reuses Squarefree's content object when that is already kappa, and REFUSES (error naming
// Ferratica-4r0j) a factor list whose product is not a constant multiple of f.
func TestFactorProductInvariantCertificate(t *testing.T) {
	x1, x2, x3 := nmLin(1, -1), nmLin(1, -2), nmLin(1, -3)
	cubic := x1.Mul(x2).Mul(x3)
	layer := []*PolyInt{sgnIntLin(1, -1), sgnIntLin(1, -2), sgnIntLin(1, -3)}
	one := big.NewRat(1, 1)

	// kappa == 1: no constant factor.
	inv := newFactorProductInvariant()
	inv.addLayer(layer, one, 1)
	if k, err := inv.constantFactor(cubic, sgnRat(1, 1)); err != nil || k != nil {
		t.Errorf("exact monic product: want (nil, nil), got (%v, %v)", k, err)
	}

	// kappa == -1/2: Squarefree's content (+1/2, wrong sign) is NOT reused, a new constant is built.
	f := sgnRat(-1, 2).Mul(cubic)
	wrongContent := sgnRat(1, 2)
	k, err := inv.constantFactor(f, wrongContent)
	if err != nil || k == nil || k == wrongContent {
		t.Fatalf("negative-content input: want a freshly built constant, got (%v, %v)", k, err)
	}
	if kv, ok := constPolyRat(k); !ok || kv.Cmp(big.NewRat(-1, 2)) != 0 {
		t.Errorf("kappa = %v, want -1/2", k)
	}
	// ... and when the content already IS kappa, that very object comes back (byte-for-byte reuse).
	rightContent := sgnRat(-1, 2)
	if k, err := inv.constantFactor(f, rightContent); err != nil || k != rightContent {
		t.Errorf("content == kappa: want the content object itself, got (%v, %v)", k, err)
	}

	// A scalar folded into a layer of multiplicity 2: f = 9 (x-1)^2 has kappa == 1.
	sq := newFactorProductInvariant()
	sq.addLayer([]*PolyInt{sgnIntLin(1, -1)}, big.NewRat(3, 1), 2)
	if k, err := sq.constantFactor(sgnRat(9, 1).Mul(x1).Mul(x1), nil); err != nil || k != nil {
		t.Errorf("scalar^mult folded: want (nil, nil), got (%v, %v)", k, err)
	}

	// Refusals: a missing factor, a wrong factor, a wrong multiplicity and the zero product.
	for name, build := range map[string]func() *factorProductInvariant{
		"missing factor": func() *factorProductInvariant {
			v := newFactorProductInvariant()
			v.addLayer(layer[:2], one, 1)
			return v
		},
		"wrong factor": func() *factorProductInvariant {
			v := newFactorProductInvariant()
			v.addLayer([]*PolyInt{sgnIntLin(1, -1), sgnIntLin(1, -2), sgnIntLin(1, -4)}, one, 1)
			return v
		},
		"wrong multiplicity": func() *factorProductInvariant {
			v := newFactorProductInvariant()
			v.addLayer(layer, one, 2)
			return v
		},
		"no layers": func() *factorProductInvariant { return newFactorProductInvariant() },
	} {
		k, err := build().constantFactor(cubic, nil)
		if err == nil || k != nil || !strings.Contains(err.Error(), "Ferratica-4r0j") {
			t.Errorf("%s: want an error naming Ferratica-4r0j, got (%v, %v)", name, k, err)
		}
	}
}
