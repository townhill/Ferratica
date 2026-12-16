package algebraic

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the parametric full-residue-divisor reduction (Ferratica-i53a): the integrals
// (a+b x^3)^(1/3)/(c+d x^3)^2 over Q(a,b,c,d) and their sub-families, certified non-elementary by
// reducing the specialized problem at a good integer point of the parameters (Trager Ch.6 §6.3,
// printed pp.283-284).

// i53aFixture is one parametric integrand run through Hermite reduction and the residue
// polynomial exactly as IntegrateWithField does (computeResiduePolynomialWithRamification).
type i53aFixture struct {
	f, h, A     *AlgebraicFunction
	basis       *IntegralBasis
	DPrime, den *polynomial.PolyOverField
	Rz          *polynomial.PolyOverField
	D           *polynomial.DiffOperator
	field       *polynomial.DifferentialField
}

func i53aC(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

func i53aV(name string) *polynomial.PolyMV { return polynomial.NewPolyVar(name) }

// i53aLin builds  lo + hi*x^3  where lo and hi are polynomials in the parameters.
func i53aLin(lo, hi *polynomial.PolyMV) *polynomial.PolyMV {
	x := i53aV("x")
	return lo.Add(hi.Mul(x).Mul(x).Mul(x))
}

// i53aCubic builds  numer * y / den^2  on y^3 = M.
func i53aCubic(t *testing.T, M, numer, den *polynomial.PolyMV) *i53aFixture {
	t.Helper()
	ext := lbk5Extension(M, 3)
	coef := polynomial.NewRationalFunc(numer, den.Mul(den))
	f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", coef, 1), ext)
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	D := polynomial.CreateBaseDiffOperator("x")
	field := polynomial.NewDifferentialField("x")
	_, h, err := HermiteReduce(f, basis, D)
	if err != nil {
		t.Fatalf("hermite: %v", err)
	}
	coords, _ := getCoordinates(h, basis, polynomial.NoOpTracer{})
	pole, _, err := prepareHermiteData(coords, "x")
	if err != nil {
		t.Fatalf("pole denominator: %v", err)
	}
	dRat := polynomial.NewRationalFunc(polyOverFieldToPolyMV(pole), polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := h.Scale(dRat)
	DPrime, Rz, _, err := computeResiduePolynomialWithRamification(A, pole, basis, D, field)
	if err != nil {
		t.Fatalf("residue polynomial: %v", err)
	}
	return &i53aFixture{f: f, h: h, A: A, basis: basis, DPrime: DPrime, den: pole, Rz: Rz, D: D, field: field}
}

func (fx *i53aFixture) input() parametricResidueInput {
	return parametricResidueInput{A: fx.A, DPrime: fx.DPrime, den: fx.den, Rz: fx.Rz, f: fx.h, basis: fx.basis, D: fx.D, field: fx.field}
}

// i53aGeneral is (a+b x^3)^(1/3)/(c+d x^3)^2, or with the numerator M when four3 (the 4/3 power).
func i53aGeneral(t *testing.T, four3 bool) *i53aFixture {
	M := i53aLin(i53aV("a"), i53aV("b"))
	numer := i53aC(1)
	if four3 {
		numer = M
	}
	return i53aCubic(t, M, numer, i53aLin(i53aV("c"), i53aV("d")))
}

func i53aTrialsText(scan *parametricReductionScan) string {
	var b strings.Builder
	for _, tr := range scan.Trials {
		switch tr.Status {
		case parametricSigmaGood:
			fmt.Fprintf(&b, "  (%s) GOOD orders:%s certified=%v %s\n", tr.Rendered, parametricOrdersText(tr.Orders), tr.Certificate != nil, tr.Reason)
		case parametricSigmaNoModel:
			fmt.Fprintf(&b, "  (%s) no-model: %s\n", tr.Rendered, tr.Reason)
		default:
			fmt.Fprintf(&b, "  (%s) bad: %s\n", tr.Rendered, tr.Reason)
		}
	}
	return b.String()
}

// i53aSubfamilies are the sub-families of the general integrand: one, two and four parameters.
func i53aSubfamilies(t *testing.T) []struct {
	name   string
	params []string
	fx     *i53aFixture
} {
	x3M := i53aLin(i53aC(1), i53aC(1)) // 1 + x^3
	return []struct {
		name   string
		params []string
		fx     *i53aFixture
	}{
		{"(a+b*x^3)^(1/3)/(c+d*x^3)^2", []string{"a", "b", "c", "d"}, i53aGeneral(t, false)},
		{"(a+b*x^3)^(4/3)/(c+d*x^3)^2", []string{"a", "b", "c", "d"}, i53aGeneral(t, true)},
		{"(1+x^3)^(1/3)/(c+d*x^3)^2", []string{"c", "d"}, i53aCubic(t, x3M, i53aC(1), i53aLin(i53aV("c"), i53aV("d")))},
		{"(1+x^3)^(1/3)/(1+d*x^3)^2", []string{"d"}, i53aCubic(t, x3M, i53aC(1), i53aLin(i53aC(1), i53aV("d")))},
	}
}

// i53aOrderAt returns the order recorded at (prime, direction), or 0.
func i53aOrderAt(orders []PlaceReductionOrder, p int64, dir int) int64 {
	for _, o := range orders {
		if o.Prime == p && o.Direction == dir {
			return o.Order
		}
	}
	return 0
}

// i53aTrialAt returns the first trial whose sigma agrees with want on every named parameter, or nil.
func i53aTrialAt(scan *parametricReductionScan, want map[string]int) *parametricReductionTrial {
	for i := range scan.Trials {
		match := true
		for k, v := range want {
			if scan.Trials[i].Sigma[k] != v {
				match = false
			}
		}
		if match {
			return &scan.Trials[i]
		}
	}
	return nil
}

// TestParametricPlaceReduction_CertifiesCubicFamily is the headline: the core verdict of
// IntegrateLogPart (the typed error, before any special-function replacement) on the parametric
// integrals (a+b x^3)^(p/3)/(c+d x^3)^2 and their 2- and 1-parameter sub-families is the certified
// non-elementary mixed residue-lattice error, produced by the reduction at an integer specialization.
// The orders at the certifying sigma are those of the independent Python oracle (same Trager
// reduction, different code): (a,b,c,d) = (1,2,2,1): 6@307, 26@439; (1,1,1,3): 6@307, 13@439.
func TestParametricPlaceReduction_CertifiesCubicFamily(t *testing.T) {
	type want struct {
		sigma  map[string]int
		orders map[int64]int64 // prime -> order at direction 0
	}
	oracleGeneral := want{map[string]int{"a": 1, "b": 2, "c": 2, "d": 1}, map[int64]int64{307: 6, 439: 26}}
	oracleD3 := want{nil, map[int64]int64{307: 6, 439: 13}}
	wants := []want{oracleGeneral, oracleGeneral, {map[string]int{"c": 1, "d": 3}, oracleD3.orders}, {map[string]int{"d": 3}, oracleD3.orders}}
	for i, tc := range i53aSubfamilies(t) {
		tc, w := tc, wants[i]
		t.Run(tc.name, func(t *testing.T) {
			_, err := IntegrateLogPart(tc.fx.h, tc.fx.basis, tc.fx.D, tc.fx.field, nil)
			var nonElem *NonElementaryLogPartError
			if !errors.As(err, &nonElem) {
				t.Fatalf("IntegrateLogPart: want the certified non-elementary error, got %v", err)
			}
			if nonElem.Status != "certified_non_elementary_mixed_residue_lattice" {
				t.Fatalf("status = %q, want certified_non_elementary_mixed_residue_lattice", nonElem.Status)
			}
			cert := nonElem.MixedResidueCertificate
			if cert == nil {
				t.Fatalf("certificate missing from the error")
			}
			if !twoPrimeOrdersForceNonTorsion(cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ) {
				t.Errorf("certificate orders %d@%d, %d@%d are not actually incompatible", cert.OrderP, cert.PrimeP, cert.OrderQ, cert.PrimeQ)
			}
			// A good specialization carries the specialized proof back (Trager §6.3), so the
			// certificate is marked as a proof and attachTypedLogPartProof lets it cross.
			if cert.Proof != ResidueDivisorProofParametricSpecialization || !cert.provesNonElementary() {
				t.Errorf("certificate Proof = %q, want %q", cert.Proof, ResidueDivisorProofParametricSpecialization)
			}
			// The Description names sigma, both primes with their orders, and the §6.3 argument.
			sigmaText := "sigma = ("
			for j, name := range tc.params {
				if j > 0 {
					sigmaText += ", "
				}
				sigmaText += fmt.Sprintf("%s=%d", name, w.sigma[name])
			}
			for _, frag := range []string{
				sigmaText,
				fmt.Sprintf("order %d in E(F_%d)", cert.OrderP, cert.PrimeP),
				fmt.Sprintf("order %d in E(F_%d)", cert.OrderQ, cert.PrimeQ),
				"§6.3", "group homomorphism", "NON-ELEMENTARY", "FULL residue divisors",
			} {
				if !strings.Contains(cert.Description, frag) {
					t.Errorf("certificate description lacks %q:\n%s", frag, cert.Description)
				}
			}
			// The orders at the certifying sigma match the independent oracle.
			scan := scanParametricPlaceReduction(tc.fx.input())
			if scan.Certificate == nil {
				t.Fatalf("scan found no certificate: %s", scan.Decline)
			}
			tr := i53aTrialAt(scan, w.sigma)
			if tr == nil || tr.Certificate == nil {
				t.Fatalf("expected the certifying sigma %v; trials:\n%s", w.sigma, i53aTrialsText(scan))
			}
			for p, ord := range w.orders {
				if got := i53aOrderAt(tr.Orders, p, 0); got != ord {
					t.Errorf("sigma %v: order at %d = %d, oracle says %d\n%s", w.sigma, p, got, ord, i53aTrialsText(scan))
				}
			}
		})
	}
}

// TestParametricPlaceReduction_OracleOrdersAtFurtherSigma checks the orders at the other sigma of the
// independent oracle table, (a,b,c,d) = (2,1,1,3): 19@643, 28@997 and (1,2,1,3): 6@307, 13@439, each
// of which certifies on its own.
func TestParametricPlaceReduction_OracleOrdersAtFurtherSigma(t *testing.T) {
	fx := i53aGeneral(t, false)
	ctx, why := newParametricReductionContext(fx.input())
	if ctx == nil {
		t.Fatalf("context: %s", why)
	}
	cases := []struct {
		sigma  map[string]int
		orders map[int64]int64
	}{
		{map[string]int{"a": 2, "b": 1, "c": 1, "d": 3}, map[int64]int64{643: 19, 997: 28}},
		{map[string]int{"a": 1, "b": 2, "c": 1, "d": 3}, map[int64]int64{307: 6, 439: 13}},
	}
	for _, tc := range cases {
		spec, status, reason := ctx.specialize(tc.sigma)
		if status != parametricSigmaGood {
			t.Fatalf("sigma %v: status %v: %s", tc.sigma, status, reason)
		}
		tr := parametricReductionTrial{Sigma: tc.sigma}
		ctx.tryGoodSigma(spec, &tr)
		if tr.Certificate == nil {
			t.Errorf("sigma %v did not certify (orders:%s)", tc.sigma, parametricOrdersText(tr.Orders))
		}
		for p, ord := range tc.orders {
			if got := i53aOrderAt(tr.Orders, p, 0); got != ord {
				t.Errorf("sigma %v: order at %d = %d, oracle says %d (orders:%s)", tc.sigma, p, got, ord, parametricOrdersText(tr.Orders))
			}
		}
	}
}

// TestParametricPlaceReduction_ShellOrderMatchesPrediction pins the sigma sequence of the general
// integrand: (1,1,1,1) bad (den and M share roots), (1,1,1,2) good but ad = 2bc is TORSION (orders 2,
// no certificate), (1,1,2,1) 2ad = bc gives zero residues (G4), (1,1,2,2) bad, ... and (1,2,2,1) the
// first certifying point.
func TestParametricPlaceReduction_ShellOrderMatchesPrediction(t *testing.T) {
	scan := scanParametricPlaceReduction(i53aGeneral(t, false).input())
	if scan.Certificate == nil {
		t.Fatalf("no certificate: %s", scan.Decline)
	}
	type step struct {
		sigma  [4]int
		status parametricSigmaStatus
		frag   string
	}
	want := []step{
		{[4]int{1, 1, 1, 1}, parametricSigmaBad, "G3"},
		{[4]int{1, 1, 1, 2}, parametricSigmaGood, ""},
		{[4]int{1, 1, 2, 1}, parametricSigmaBad, "G4"},
		{[4]int{1, 1, 2, 2}, parametricSigmaBad, "G3"},
		{[4]int{1, 2, 1, 1}, parametricSigmaBad, "G4"},
		{[4]int{1, 2, 1, 2}, parametricSigmaBad, "G3"},
		{[4]int{1, 2, 2, 1}, parametricSigmaGood, ""},
	}
	if len(scan.Trials) != len(want) {
		t.Fatalf("%d trials, want %d:\n%s", len(scan.Trials), len(want), i53aTrialsText(scan))
	}
	for i, w := range want {
		tr := scan.Trials[i]
		got := [4]int{tr.Sigma["a"], tr.Sigma["b"], tr.Sigma["c"], tr.Sigma["d"]}
		if got != w.sigma || tr.Status != w.status || !strings.Contains(tr.Reason, w.frag) {
			t.Errorf("trial %d = %v status %v %q; want %v status %v containing %q", i, got, tr.Status, tr.Reason, w.sigma, w.status, w.frag)
		}
	}
	// (1,1,1,2) is a genuine 2-torsion point of the family (ad = 2bc): every order is exactly 2.
	tor := scan.Trials[1]
	if len(tor.Orders) < 8 {
		t.Fatalf("only %d orders at the torsion sigma", len(tor.Orders))
	}
	for _, o := range tor.Orders {
		if o.Order != 2 {
			t.Errorf("torsion sigma: prime %d direction %d order %d, want 2", o.Prime, o.Direction, o.Order)
		}
	}
}

// TestParametricPlaceReduction_TorsionControlIsNotCertified is the soundness control:
// (a+b x^3)^(1/3)/(a+2b x^3)^2 has c = a, d = 2b, so ad = 2bc IDENTICALLY and the residue divisor is
// 2-torsion at every specialization. No sigma may certify, and every usable prime at every tried
// sigma must give order exactly 2 (the prime-to-p part of a torsion order survives good reduction).
func TestParametricPlaceReduction_TorsionControlIsNotCertified(t *testing.T) {
	M := i53aLin(i53aV("a"), i53aV("b"))
	den := i53aLin(i53aV("a"), i53aC(2).Mul(i53aV("b")))
	fx := i53aCubic(t, M, i53aC(1), den)
	scan := scanParametricPlaceReduction(fx.input())
	t.Logf("control:\n%s", i53aTrialsText(scan))
	if scan.Certificate != nil {
		t.Fatalf("a 2-torsion family was certified NON-torsion: %s", scan.Certificate.Description)
	}
	if !strings.Contains(scan.Decline, "search budget") {
		t.Errorf("decline = %q, want the documented search budget", scan.Decline)
	}
	goodCount := 0
	for _, tr := range scan.Trials {
		if tr.Status != parametricSigmaGood {
			continue
		}
		goodCount++
		if len(tr.Orders) < 8 {
			t.Errorf("sigma (%s): only %d orders recorded, the control means nothing", tr.Rendered, len(tr.Orders))
		}
		for _, o := range tr.Orders {
			if o.Order != 2 {
				t.Errorf("sigma (%s): prime %d direction %d has order %d, want exactly 2", tr.Rendered, o.Prime, o.Direction, o.Order)
			}
		}
	}
	if goodCount != parametricReductionGoodBudget {
		t.Errorf("%d good sigma tried, want the full budget of %d", goodCount, parametricReductionGoodBudget)
	}
	// The core verdict keeps its uncertified decline.
	_, err := IntegrateLogPart(fx.h, fx.basis, fx.D, fx.field, nil)
	var nonElem *NonElementaryLogPartError
	if errors.As(err, &nonElem) &&
		(nonElem.MixedResidueCertificate != nil || strings.HasPrefix(nonElem.Status, "certified_non_elementary")) {
		t.Fatalf("IntegrateLogPart certified the 2-torsion control non-elementary: status %q: %v", nonElem.Status, err)
	}
}

// TestParametricPlaceReduction_GoodSigmaPredicate exercises G1-G6 directly on the general integrand.
func TestParametricPlaceReduction_GoodSigmaPredicate(t *testing.T) {
	fx := i53aGeneral(t, false)
	ctx, why := newParametricReductionContext(fx.input())
	if ctx == nil {
		t.Fatalf("context: %s", why)
	}
	if got := strings.Join(ctx.gen.params, ","); got != "a,b,c,d" {
		t.Fatalf("parameters = %s", got)
	}
	if ctx.gen.zPower != 9 || ctx.gen.rzDeg != 18 || ctx.gen.gcdDegDenM != 3 || len(ctx.gen.shape) != 1 || ctx.gen.shape[3] != 3 {
		t.Fatalf("generic invariants: zPower=%d deg=%d gcd=%d shape=%v; want z^9 * (cubic)^3 of degree 18 with a degree-3 branch part",
			ctx.gen.zPower, ctx.gen.rzDeg, ctx.gen.gcdDegDenM, ctx.gen.shape)
	}
	mpBefore := fx.basis.Extension.MinimalPoly.String()
	sig := func(a, b, c, d int) map[string]int { return map[string]int{"a": a, "b": b, "c": c, "d": d} }
	rejected := []struct {
		name  string
		sigma map[string]int
		frag  string
	}{
		{"ad = bc: den and M share their roots", sig(1, 1, 1, 1), "squarefree"},
		{"ad = bc, other scale", sig(1, 2, 2, 4), "squarefree"},
		{"2ad = bc: the residues vanish", sig(1, 1, 2, 1), "G4"},
		{"c = 0 kills the pole denominator", sig(1, 1, 0, 1), "G3"},
		{"b = 0: the radicand loses its degree", sig(1, 0, 1, 1), "G2"},
		{"a = 0: the radicand x^3 is not squarefree", sig(0, 1, 1, 2), "G2"},
		{"d = 0: the pole denominator loses its degree", sig(1, 1, 1, 0), "G3"},
	}
	for _, tc := range rejected {
		_, status, reason := ctx.specialize(tc.sigma)
		if status == parametricSigmaGood {
			t.Errorf("%s: sigma %v accepted", tc.name, tc.sigma)
			continue
		}
		if !strings.Contains(reason, tc.frag) {
			t.Errorf("%s: sigma %v rejected for %q, want a reason containing %q", tc.name, tc.sigma, reason, tc.frag)
		}
	}
	for _, sigma := range []map[string]int{sig(1, 2, 2, 1), sig(1, 1, 1, 2), sig(2, 1, 1, 3)} {
		spec, status, reason := ctx.specialize(sigma)
		if status != parametricSigmaGood || spec == nil {
			t.Fatalf("sigma %v rejected: status %v %q", sigma, status, reason)
		}
		// The specialization is a copy: the generic data are untouched.
		if spec.Basis.Extension == fx.basis.Extension || spec.Basis.Extension.MinimalPoly == fx.basis.Extension.MinimalPoly {
			t.Errorf("sigma %v: the specialized basis shares its extension with the generic one", sigma)
		}
		if !polynomial.PolyOverFieldHasRationalCoeffs(spec.Rz) || spec.Rz.Degree() != 18 ||
			!polynomial.PolyOverFieldHasRationalCoeffs(spec.Den) || spec.Den.Degree() != 6 {
			t.Errorf("sigma %v: specialized R or den is not a rational polynomial of the generic degree", sigma)
		}
	}
	if after := fx.basis.Extension.MinimalPoly.String(); after != mpBefore {
		t.Errorf("the generic minimal polynomial was mutated: %s -> %s", mpBefore, after)
	}
}

// TestParametricPlaceReduction_CoefficientDenominatorRule: a coefficient denominator that vanishes at
// sigma, or a polynomial denominator that loses x-degree there, rejects the point (G1).
func TestParametricPlaceReduction_CoefficientDenominatorRule(t *testing.T) {
	a, x := i53aV("a"), i53aV("x")
	subs := func(v int64) map[string]*polynomial.RationalFunc {
		return map[string]*polynomial.RationalFunc{"a": polynomial.NewRationalConst(big.NewRat(v, 1))}
	}
	// x/(a-1): the denominator is a nonzero constant except at a = 1.
	rf := polynomial.NewRationalFunc(x, a.Sub(i53aC(1)))
	if _, why := specializeRationalFuncParams(rf, subs(1), "x"); !strings.Contains(why, "vanishes") {
		t.Errorf("a = 1 must make the denominator vanish, got %q", why)
	}
	if got, why := specializeRationalFuncParams(rf, subs(3), "x"); why != "" || got == nil {
		t.Errorf("a = 3 must be accepted, got %v %q", got, why)
	}
	// 1/(a*x - 1): at a = 0 the denominator is the nonzero constant -1, but it lost its x-degree.
	rf2 := polynomial.NewRationalFunc(i53aC(1), a.Mul(x).Sub(i53aC(1)))
	if _, why := specializeRationalFuncParams(rf2, subs(0), "x"); !strings.Contains(why, "x-degree") {
		t.Errorf("a = 0 must be rejected for losing the x-degree, got %q", why)
	}
	if _, why := specializeRationalFuncParams(rf2, subs(2), "x"); why != "" {
		t.Errorf("a = 2 must be accepted, got %q", why)
	}
	// A polynomial whose leading coefficient vanishes is rejected when the degree must be kept.
	p := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalFunc(a, i53aC(1)), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne()))
	if _, why := specializePolyOverFieldParams(p, subs(0), "x", true); !strings.Contains(why, "degree drops") {
		t.Errorf("a = 0 must drop the degree of a*x^2 + 1, got %q", why)
	}
	if got, why := specializePolyOverFieldParams(p, subs(2), "x", true); why != "" || got.Degree() != 2 {
		t.Errorf("a = 2 must keep the degree, got %v %q", got, why)
	}
}

// TestParametricPlaceReduction_ShellEnumeration pins the sigma enumeration: shells of max-norm T,
// lexicographic inside a shell, and the single empty point for no parameters.
func TestParametricPlaceReduction_ShellEnumeration(t *testing.T) {
	collect := func(n, T int) string {
		var parts []string
		parametricForEachShellPoint(n, T, func(pt []int) bool {
			parts = append(parts, fmt.Sprint(pt))
			return false
		})
		return strings.Join(parts, " ")
	}
	if got := collect(2, 1); got != "[1 1]" {
		t.Errorf("shell 1 of n=2: %s", got)
	}
	if got := collect(2, 2); got != "[1 2] [2 1] [2 2]" {
		t.Errorf("shell 2 of n=2: %s", got)
	}
	if got := collect(4, 2); strings.Count(got, "[") != 15 || !strings.HasPrefix(got, "[1 1 1 2] [1 1 2 1] [1 1 2 2]") {
		t.Errorf("shell 2 of n=4 (want 2^4-1 = 15 points, lexicographic): %s", got)
	}
	if got := collect(0, 1); got != "[]" {
		t.Errorf("n=0 shell 1: %s", got)
	}
}

// TestParametricPlaceReduction_RationalResidueIsUntouched: the parametric route is for parametric
// coefficients only; a rational R never enters it.
func TestParametricPlaceReduction_RationalResidueIsUntouched(t *testing.T) {
	fx := lbk5Cubic(t, 3, false)
	if residuePolynomialHasParameterCoefficients(fx.Rz, fx.field) {
		t.Fatalf("a rational residue polynomial was classified as parametric")
	}
	if cert, ok := parametricPlaceReductionFallback(fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, fx.Rz); ok || cert != nil {
		t.Fatalf("the parametric fallback fired on a rational residue polynomial")
	}
	general := i53aGeneral(t, false)
	if !residuePolynomialHasParameterCoefficients(general.Rz, general.field) {
		t.Fatalf("a parametric residue polynomial was classified as rational")
	}
}
