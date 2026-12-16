package polynomial

import (
	"math/big"
	"sort"
	"strings"
	"testing"
)

// Tests for FactorUnivariateQCertified and FactorOverNumberFieldCertified
// (factorization_certified.go, Ferratica-peu9).

// cfPoly builds sum c_e * v^e from {e: c}.
func cfPoly(v string, coeffs map[int]int64) *PolyOverField {
	out := NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c == 0 {
			continue
		}
		if e == 0 {
			out = out.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(c, 1))))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(v, NewRationalConst(big.NewRat(c, 1)), e))
		}
	}
	return &PolyOverField{Var: v, Head: out.Head, Const: out.Const}
}

// cfBinomial is c*v^n + d.
func cfBinomial(v string, c *big.Int, n int, d int64) *PolyOverField {
	out := NewPolyOverFieldMonomial(v, NewRationalConst(new(big.Rat).SetInt(c)), n).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(d, 1))))
	return &PolyOverField{Var: v, Head: out.Head, Const: out.Const}
}

func cfProduct(fs []*PolyOverField) *PolyOverField {
	prod := NewPolyOverFieldConst(NewRationalOne())
	for _, f := range fs {
		prod = prod.Mul(f)
	}
	return prod
}

func cfSameRational(t *testing.T, a, b *PolyOverField) bool {
	t.Helper()
	d := a.Sub(b)
	return d.IsZero()
}

// cfNonConstDegrees returns the sorted degrees of the non-constant factors.
func cfNonConstDegrees(fs []*PolyOverField) []int {
	var out []int
	for _, f := range fs {
		if f != nil && f.Degree() >= 1 {
			out = append(out, f.Degree())
		}
	}
	sort.Ints(out)
	return out
}

func cfIntsEqual(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// cfMustCyclotomic is Phi_d in v.
func cfMustCyclotomic(t *testing.T, d int, v string) *PolyOverField {
	t.Helper()
	p, err := CyclotomicPolynomial(d, v)
	if err != nil {
		t.Fatalf("Phi_%d: %v", d, err)
	}
	return p
}

// cfCheckCertified factors f with the certified API and checks: no error, certified, the product
// equals f exactly, every factor is irreducible as far as an independent cyclotomic count tells
// (degrees), and the non-constant degrees are wantDegs.
func cfCheckCertified(t *testing.T, label string, f *PolyOverField, wantDegs []int) []*PolyOverField {
	t.Helper()
	fs, cert, err := FactorUnivariateQCertified(f)
	if err != nil {
		t.Fatalf("%s: error %v", label, err)
	}
	if !cert {
		t.Fatalf("%s: not certified", label)
	}
	if !cfSameRational(t, cfProduct(fs), f) {
		t.Fatalf("%s: product of factors %v differs from the input", label, fs)
	}
	if got := cfNonConstDegrees(fs); !cfIntsEqual(got, wantDegs) {
		t.Fatalf("%s: factor degrees %v, want %v", label, got, wantDegs)
	}
	return fs
}

func TestFactorUnivariateQCertifiedUnitBinomials(t *testing.T) {
	one := big.NewInt(1)

	// y^36 + 1 = Phi_8 Phi_24 Phi_72 (degrees 4, 8, 24): divisors of 72 that do not divide 36.
	fs := cfCheckCertified(t, "y^36+1", cfBinomial("y", one, 36, 1), []int{4, 8, 24})
	for _, d := range []int{8, 24, 72} {
		phi := cfMustCyclotomic(t, d, "y")
		found := false
		for _, f := range fs {
			if f.Degree() == phi.Degree() && cfSameRational(t, f, phi) {
				found = true
			}
		}
		if !found {
			t.Errorf("y^36+1: Phi_%d = %s is not among the factors %v", d, phi, fs)
		}
	}

	// The historic FactorUnivariateQ keeps returning y^36+1 unfactored (its callers rely on it).
	if legacy, err := FactorUnivariateQ(cfBinomial("y", one, 36, 1)); err != nil || len(cfNonConstDegrees(legacy)) != 1 {
		t.Errorf("FactorUnivariateQ(y^36+1) changed: %v %v", legacy, err)
	}

	// y^33 + 1 = Phi_2 Phi_6 Phi_22 Phi_66 (1, 2, 10, 20).
	cfCheckCertified(t, "y^33+1", cfBinomial("y", one, 33, 1), []int{1, 2, 10, 20})
	// y^105 - 1: the 8 divisors 1, 3, 5, 7, 15, 21, 35, 105 of 105.
	cfCheckCertified(t, "y^105-1", cfBinomial("y", one, 105, -1), []int{1, 2, 4, 6, 8, 12, 24, 48})
	// y^32 + 1 = Phi_64, irreducible.
	fs = cfCheckCertified(t, "y^32+1", cfBinomial("y", one, 32, 1), []int{32})
	if !cfSameRational(t, fs[0], cfMustCyclotomic(t, 64, "y")) {
		t.Errorf("y^32+1: factor %s is not Phi_64", fs[0])
	}
	// y^64 - 1 = prod_{d | 64} Phi_d (1, 1, 2, 4, 8, 16, 32).
	cfCheckCertified(t, "y^64-1", cfBinomial("y", one, 64, -1), []int{1, 1, 2, 4, 8, 16, 32})
	// y^32 - 1 (the residue of y^32 = x + 1 at x = 0).
	cfCheckCertified(t, "y^32-1", cfBinomial("y", one, 32, -1), []int{1, 1, 2, 4, 8, 16})
	// Below the historic skip threshold the cyclotomic route agrees with the modular one.
	cfCheckCertified(t, "y^12-1", cfBinomial("y", one, 12, -1), []int{1, 1, 2, 2, 2, 4})
	cfCheckCertified(t, "y^4+1", cfBinomial("y", one, 4, 1), []int{4})

	// Family variations: sign, perfect-power rescaling, content, multiplicity, extra factors.
	// 1 - y^33 = -(y^33 - 1): Phi_1 Phi_3 Phi_11 Phi_33 (1, 2, 10, 20).
	cfCheckCertified(t, "1-y^33", cfBinomial("y", big.NewInt(-1), 33, 1), []int{1, 2, 10, 20})
	// 2^36 y^36 + 1 = (2y)^36 + 1.
	cfCheckCertified(t, "2^36 y^36+1", cfBinomial("y", new(big.Int).Lsh(one, 36), 36, 1), []int{4, 8, 24})
	// 3^33 y^33 - 1 = (3y)^33 - 1.
	c33 := new(big.Int).Exp(big.NewInt(3), big.NewInt(33), nil)
	cfCheckCertified(t, "3^33 y^33-1", cfBinomial("y", c33, 33, -1), []int{1, 2, 10, 20})
	// -(36z)^36 ... with an odd degree: 1 - (5y)^35.
	c35 := new(big.Int).Exp(big.NewInt(5), big.NewInt(35), nil)
	cfCheckCertified(t, "1-(5y)^35", cfBinomial("y", new(big.Int).Neg(c35), 35, 1), []int{1, 4, 6, 24})
	// (y^36 + 1)/7.
	seventh := cfBinomial("y", one, 36, 1).Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(1, 7))))
	cfCheckCertified(t, "(y^36+1)/7", seventh, []int{4, 8, 24})
	// (y^36 + 1)^2: every factor twice.
	sq := cfBinomial("y", one, 36, 1).Mul(cfBinomial("y", one, 36, 1))
	cfCheckCertified(t, "(y^36+1)^2", sq, []int{4, 4, 8, 8, 24, 24})
	// y (y - 2) (y^40 + 1): every factor has multiplicity 1, so the three form ONE squarefree layer,
	// y^42 - 2y^41 + y^2 - 2y, which is NOT a unit binomial: the modular route factors it (y^40 + 1 =
	// Phi_16 Phi_80, degrees 8 and 32) and the certificate must still hold.
	oneLayer := cfBinomial("y", one, 40, 1).Mul(cfPoly("y", map[int]int64{2: 1, 1: -2}))
	cfCheckCertified(t, "y(y-2)(y^40+1)", oneLayer, []int{1, 1, 8, 32})
	// y^2 (y - 2)^3 (y^40 + 1): now the binomial IS a squarefree layer of its own (multiplicity 1,
	// next to the layers y of multiplicity 2 and y - 2 of multiplicity 3), so it takes the
	// cyclotomic split.
	layered := cfBinomial("y", one, 40, 1).Mul(cfPoly("y", map[int]int64{2: 1})).
		Mul(cfPoly("y", map[int]int64{3: 1, 2: -6, 1: 12, 0: -8}))
	rec := &cfTraceRecorder{}
	fs, cert, err := FactorUnivariateQCertifiedWithOptions(layered, FactorizationOptions{Tracer: rec})
	if err != nil || !cert {
		t.Fatalf("y^2(y-2)^3(y^40+1): certified=%v err=%v", cert, err)
	}
	if !rec.saw("unit binomial of degree 40 split into 2 cyclotomic factor(s)") {
		t.Errorf("y^2(y-2)^3(y^40+1): the binomial layer did not take the cyclotomic split (%v)", rec.msgs)
	}
	if got := cfNonConstDegrees(fs); !cfIntsEqual(got, []int{1, 1, 1, 1, 1, 8, 32}) {
		t.Errorf("y^2(y-2)^3(y^40+1): degrees %v, want [1 1 1 1 1 8 32]", got)
	}
	if !cfSameRational(t, cfProduct(fs), layered) {
		t.Errorf("y^2(y-2)^3(y^40+1): product differs from the input")
	}
}

// A polynomial that is not a unit binomial goes through the modular path, and its certified
// factorization is the historic one, factor for factor.
func TestFactorUnivariateQCertifiedNonBinomialUnchanged(t *testing.T) {
	// A reducible non-binomial octic, stated expanded and checked against its factors by exact
	// multiplication: (x^4 - 10x^2 + 1)(x^4 + 2x + 2), both quartics irreducible (the first is the
	// Swinnerton-Dyer polynomial of sqrt2 + sqrt3, the second is Eisenstein at 2).
	octic := cfPoly("x", map[int]int64{8: 1, 6: -10, 5: 2, 4: 3, 3: -20, 2: -20, 1: 2, 0: 2})
	sd := cfPoly("x", map[int]int64{4: 1, 2: -10, 0: 1})
	eis := cfPoly("x", map[int]int64{4: 1, 1: 2, 0: 2})
	if !cfSameRational(t, sd.Mul(eis), octic) {
		t.Fatalf("the octic is not (x^4 - 10x^2 + 1)(x^4 + 2x + 2)")
	}
	if fs, cert, err := FactorUnivariateQCertified(octic); err != nil || !cert || !cfIntsEqual(cfNonConstDegrees(fs), []int{4, 4}) {
		t.Fatalf("octic: certified=%v err=%v degrees %v, want [4 4]", cert, err, cfNonConstDegrees(fs))
	}
	cases := []*PolyOverField{
		cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(cfPoly("x", map[int]int64{3: 1, 0: -2})).Mul(cfPoly("x", map[int]int64{1: 1, 0: -5})),
		sd, // Swinnerton-Dyer SD(2,3): irreducible
		cfPoly("x", map[int]int64{5: 3, 3: -7, 1: 2, 0: 11}), // irreducible quintic, non-monic
		cfPoly("x", map[int]int64{6: 1, 4: -2, 2: 1}),        // x^2 (x^2-1)^2
		octic,
	}
	for i, f := range cases {
		legacy, err := FactorUnivariateQ(f)
		if err != nil {
			t.Fatalf("case %d: FactorUnivariateQ: %v", i, err)
		}
		cfs, cert, err := FactorUnivariateQCertified(f)
		if err != nil || !cert {
			t.Fatalf("case %d: certified=%v err=%v", i, cert, err)
		}
		if len(cfs) != len(legacy) {
			t.Fatalf("case %d: %d certified factors against %d historic ones (%v vs %v)", i, len(cfs), len(legacy), cfs, legacy)
		}
		for k := range cfs {
			if cfs[k].String() != legacy[k].String() {
				t.Errorf("case %d factor %d: certified %s, historic %s", i, k, cfs[k], legacy[k])
			}
		}
	}
}

// The injected bounded-LLL degrade: with forceLLLTier + forceLLLGuardTrip the recombination
// returns the whole squarefree layer as its step-10 "irreducible" cofactor.
//   - With more than bruteForceRecombinationMaxFactors modular factors it cannot be re-proved:
//     certified = false, and the list is still a correct factorization.
//   - With few modular factors the certification step re-splits it completely: certified = true.
func TestFactorUnivariateQCertifiedInjectedDegrade(t *testing.T) {
	// prod_{i=1}^{20} (x - i): 20 linear factors, 20 modular factors for any good prime.
	big20 := NewPolyOverFieldConst(NewRationalOne())
	for i := int64(1); i <= 20; i++ {
		big20 = big20.Mul(cfPoly("x", map[int]int64{1: 1, 0: -i}))
	}
	hooks := factorQMode{forceLLLTier: true, forceLLLGuardTrip: true}
	fs, cert, err := factorUnivariateQCertifiedMode(big20, FactorizationOptions{}, hooks)
	if err != nil {
		t.Fatalf("degrade (20 factors): %v", err)
	}
	if cert {
		t.Fatalf("degrade (20 factors): certified although the LLL step-10 cofactor has 20 modular factors (%v)", cfNonConstDegrees(fs))
	}
	if !cfSameRational(t, cfProduct(fs), big20) {
		t.Fatalf("degrade (20 factors): product differs from the input")
	}
	// Without the hook the same polynomial is certified (trace-pruned tier, 20 lifted factors).
	cfCheckCertified(t, "prod_{i<=20}(x-i)", big20, []int{1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1})

	// (x^2+1)(x^2-3)(x-3)(2x+5): the degrade is rescued by the certification step.
	small := cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(cfPoly("x", map[int]int64{2: 1, 0: -3})).
		Mul(cfPoly("x", map[int]int64{1: 1, 0: -3})).Mul(cfPoly("x", map[int]int64{1: 2, 0: 5}))
	fs, cert, err = factorUnivariateQCertifiedMode(small, FactorizationOptions{}, hooks)
	if err != nil || !cert {
		t.Fatalf("degrade (small): certified=%v err=%v", cert, err)
	}
	if got := cfNonConstDegrees(fs); !cfIntsEqual(got, []int{1, 1, 2, 2}) {
		t.Fatalf("degrade (small): degrees %v, want [1 1 2 2]", got)
	}
	if !cfSameRational(t, cfProduct(fs), small) {
		t.Fatalf("degrade (small): product differs from the input")
	}
}

// cfTraceRecorder records progress messages.
type cfTraceRecorder struct {
	NoOpTracer
	msgs []string
}

func (r *cfTraceRecorder) Progress(s string) { r.msgs = append(r.msgs, s) }

func (r *cfTraceRecorder) saw(sub string) bool {
	for _, m := range r.msgs {
		if strings.Contains(m, sub) {
			return true
		}
	}
	return false
}

// The trace-pruned tier on NON-MONIC input (Ferratica-peu9 audit). HISTORICAL: the earlier
// monic-only invariant refuted true subsets, so FactorUnivariateQ returned the reducible
// 6x^2+5x+1 for (2x+1)(3x+1)prod_{i<=17}(x-i) while the certified factorization (which alone used
// the lc-normalized invariant) found every linear factor. Ferratica-86wt made the
// lc-normalized invariant the only one, so the legacy path now agrees with the certified one;
// TestNonMonicTracePrunedRecombination (factorization_nonmonic_trace_test.go) covers the legacy
// path and the whole family. This test keeps the certified-API view of the same inputs.
func TestFactorUnivariateQCertifiedNonMonicTraceTier(t *testing.T) {
	for _, top := range []int64{17, 19} {
		f := cfPoly("x", map[int]int64{1: 2, 0: 1}).Mul(cfPoly("x", map[int]int64{1: 3, 0: 1}))
		for i := int64(1); i <= top; i++ {
			f = f.Mul(cfPoly("x", map[int]int64{1: 1, 0: -i}))
		}
		want := make([]int, top+2)
		for i := range want {
			want[i] = 1
		}
		rec := &cfTraceRecorder{}
		fs, cert, err := FactorUnivariateQCertifiedWithOptions(f, FactorizationOptions{Tracer: rec})
		if err != nil || !cert {
			t.Fatalf("top=%d: certified=%v err=%v", top, cert, err)
		}
		if !rec.saw("trace-pruned recombination found") {
			t.Fatalf("top=%d: the input did not reach the trace-pruned tier (%v)", top, rec.msgs)
		}
		if got := cfNonConstDegrees(fs); !cfIntsEqual(got, want) {
			t.Fatalf("top=%d: degrees %v, want %d linear factors", top, got, len(want))
		}
		if !cfSameRational(t, cfProduct(fs), f) {
			t.Fatalf("top=%d: product differs from the input", top)
		}
	}
	// prod_{k=2}^{20} (k x + 1): 19 linear factors over Q, all non-monic.
	f := NewPolyOverFieldConst(NewRationalOne())
	for k := int64(2); k <= 20; k++ {
		f = f.Mul(cfPoly("x", map[int]int64{1: k, 0: 1}))
	}
	want := make([]int, 19)
	for i := range want {
		want[i] = 1
	}
	cfCheckCertified(t, "prod(kx+1)", f, want)
}

// ---------------------------------------------------------------------------------------
// FactorOverNumberFieldCertified
// ---------------------------------------------------------------------------------------

// nfCoeff is sum_k cs[k] a^k as a rational function in "a".
func nfCoeff(cs ...int64) *RationalFunc {
	p := NewPolyZero()
	for k, c := range cs {
		if c == 0 {
			continue
		}
		term := NewPolyConst(big.NewRat(c, 1))
		if k > 0 {
			term = NewPolyMVTerm("a", k).Mul(term)
		}
		p = p.Add(term)
	}
	return NewRationalFunc(p, NewPolyConst(big.NewRat(1, 1)))
}

// nfPoly builds sum_e coeffs[e](a) x^e.
func nfPoly(coeffs map[int][]int64) *PolyOverField {
	out := NewPolyOverFieldZero()
	for e, cs := range coeffs {
		c := nfCoeff(cs...)
		if c.IsZero() {
			continue
		}
		if e == 0 {
			out = out.Add(NewPolyOverFieldConst(c))
		} else {
			out = out.Add(NewPolyOverFieldMonomial("x", c, e))
		}
	}
	return &PolyOverField{Var: "x", Head: out.Head, Const: out.Const}
}

func nfCheck(t *testing.T, label string, f, minPoly *PolyOverField, wantDegs []int) []*PolyOverField {
	t.Helper()
	fs, cert, err := FactorOverNumberFieldCertified(f, minPoly, "a", "x")
	if err != nil {
		t.Fatalf("%s: %v", label, err)
	}
	if !cert {
		t.Fatalf("%s: not certified (%v)", label, fs)
	}
	if got := cfNonConstDegrees(fs); !cfIntsEqual(got, wantDegs) {
		t.Fatalf("%s: degrees %v, want %v (%v)", label, got, wantDegs, fs)
	}
	// The product of the monic factors is f / lc(f) in K: check that f is divisible by it.
	prod := cfProduct(fs)
	q, rem, err := PolyDivideInKFull(f, prod, minPoly, "a", "x")
	if err != nil || q == nil || (rem != nil && !rem.IsZero()) || q.Degree() != 0 {
		t.Fatalf("%s: product of the factors does not divide f exactly (rem=%v err=%v)", label, rem, err)
	}
	return fs
}

func TestFactorOverNumberFieldCertified(t *testing.T) {
	sqrt2 := cfPoly("a", map[int]int64{2: 1, 0: -2})
	gaussI := cfPoly("a", map[int]int64{2: 1, 0: 1})

	// (x^2 - 8)(x - 3) over Q(sqrt 2): x^2 - 8 = (x - 2a)(x + 2a). The historic route returns the
	// reducible x^2 - 8 here (its shift fallback runs only when nothing split).
	f := nfPoly(map[int][]int64{2: {1}, 0: {-8}}).Mul(nfPoly(map[int][]int64{1: {1}, 0: {-3}}))
	nfCheck(t, "(x^2-8)(x-3) / Q(sqrt2)", f, sqrt2, []int{1, 1, 1})

	// (x - i)(x + i)(x - i - 1) over Q(i).
	xmi := nfPoly(map[int][]int64{1: {1}, 0: {0, -1}})
	xpi := nfPoly(map[int][]int64{1: {1}, 0: {0, 1}})
	xmi1 := nfPoly(map[int][]int64{1: {1}, 0: {-1, -1}})
	nfCheck(t, "(x-i)(x+i)(x-i-1)", xmi.Mul(xpi).Mul(xmi1), gaussI, []int{1, 1, 1})
	// (x - i)^2 (x + i)(x - i - 1): multiplicities by exact division.
	nfCheck(t, "(x-i)^2(x+i)(x-i-1)", xmi.Mul(xmi).Mul(xpi).Mul(xmi1), gaussI, []int{1, 1, 1, 1})

	// (x^18 - i)(x - 1) over Q(i): the norm contains x^36 + 1, which the historic rational
	// factorization leaves unfactored; x^18 - i splits into degrees 2, 4, 12.
	x18mi := nfPoly(map[int][]int64{18: {1}, 0: {0, -1}})
	nfCheck(t, "(x^18-i)(x-1)", x18mi.Mul(nfPoly(map[int][]int64{1: {1}, 0: {-1}})), gaussI, []int{1, 2, 4, 12})

	// A polynomial over Q that stays irreducible over Q(sqrt 2): x^2 - 3.
	nfCheck(t, "x^2-3 / Q(sqrt2)", nfPoly(map[int][]int64{2: {1}, 0: {-3}}), sqrt2, []int{2})
	// ... and the residue-field shape of the Hess code: y^3 - x over Q[x]/(x^2+1).
	nfCheck(t, "x^3 - a / Q(i)", nfPoly(map[int][]int64{3: {1}, 0: {0, -1}}), gaussI, []int{1, 2})

	// A reducible "minimal polynomial" is not a field: never certified.
	if _, cert, err := FactorOverNumberFieldCertified(nfPoly(map[int][]int64{2: {1}, 0: {-1}}),
		cfPoly("a", map[int]int64{2: 1, 0: -1}), "a", "x"); err != nil || cert {
		t.Errorf("reducible minPoly: certified=%v err=%v, want an uncertified answer", cert, err)
	}
}
