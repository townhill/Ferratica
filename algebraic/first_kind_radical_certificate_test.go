package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for the direct first-kind certificate on pure radical curves (Ferratica-orelk,
// algebraic/first_kind_radical_certificate.go).
//
// Worked check from the bead. On y^3 = x^4 + x + 1 (n = 3, m = 4, one place over x = infinity,
// e = 3) the integrand 1/f^(1/3) is y^2/f: c_2 = 1/f divides f^1 at the finite places, and at
// infinity 3(-4 + 1) + 2*4 + 1 = 0 <= 0 (order exactly 0). The holomorphic basis there is
// {y^2/f, y/f, x*y/f} (genus 3). The exact control (4x^3 + 1)/(3 f^(2/3)) = D(f^(1/3)) has a pole
// at infinity and must decline.

// fkPow returns p^k.
func fkPow(p *polynomial.PolyMV, k int) *polynomial.PolyMV {
	out := polyConst(1)
	for i := 0; i < k; i++ {
		out = out.Mul(p)
	}
	return out
}

// fkTerm builds num(x) * y^pow / den(x) on ext.
func fkTerm(ext *AlgebraicExtension, num, den *polynomial.PolyMV, pow int) *AlgebraicFunction {
	return holoMonomialOverD(ext, num, den, pow)
}

var (
	fkQuartic = holoPolyX(1, 1, 0, 0, 1)                   // x^4 + x + 1
	fkQuintic = holoPolyX(1, 1, 0, 0, 0, 1)                // x^5 + x + 1
	fkNonic   = holoPolyX(1, 1, 0, 0, 0, 0, 0, 0, 0, 1)    // x^9 + x + 1
	fkCubic   = holoPolyX(1, 1, 0, 1)                      // x^3 + x + 1
	fkFermat3 = holoPolyX(1, 0, 0, 1)                      // x^3 + 1
	fkFermat4 = holoPolyX(1, 0, 0, 0, 1)                   // x^4 + 1
	fkX       = holoPolyX(0, 1)                            // x
	fkExact   = holoPolyX(1, 0, 0, 4)                      // 4x^3 + 1
	fkXSq     = holoPolyX(0, 0, 1)                         // x^2
	fkShifted = holoPolyX(-2, 1)                           // x - 2
	fkTwoQuar = holoPolyX(2, 2, 0, 0, 2)                   // 2x^4 + 2x + 2
	fkRepeat  = holoPolyX(0, 0, 1).Mul(holoPolyX(1, 1))    // x^2 (x + 1)
	fkRepeat2 = holoPolyX(0, 0, 0, 1).Mul(holoPolyX(1, 1)) // x^3 (x + 1)
)

type fkCase struct {
	name     string
	radicand *polynomial.PolyMV
	n        int
	omega    func(ext *AlgebraicExtension) *AlgebraicFunction
}

// TestFirstKindRadical_CertifiesHolomorphicDifferentials: every differential below is holomorphic
// at every place and nonzero. The exact order of each term at infinity and the place count are
// pinned, so a change to the place data of Prop 3.7.3 shows up here.
func TestFirstKindRadical_CertifiesHolomorphicDifferentials(t *testing.T) {
	cases := []struct {
		fkCase
		k            int   // radicand power
		places       int   // R = gcd(n, k*m)
		ordersAtInfy []int // exact order of each term at every place over x = infinity
	}{
		// y^3 = x^4 + x + 1, the bead's curve: its whole holomorphic basis, and a combination.
		{fkCase{"1/f^(1/3) = y^2/f on y^3=x^4+x+1", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuartic, 2)
		}}, 1, 1, []int{0}},
		{fkCase{"y/f on y^3=x^4+x+1", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuartic, 1)
		}}, 1, 1, []int{4}},
		{fkCase{"x*y/f on y^3=x^4+x+1", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkX, fkQuartic, 1)
		}}, 1, 1, []int{1}},
		{fkCase{"(2x*y + 5*y^2)/f on y^3=x^4+x+1", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, holoPolyX(0, 2), fkQuartic, 1).Add(fkTerm(e, polyConst(5), fkQuartic, 2))
		}}, 1, 1, []int{1, 0}},
		// Other degrees and indices (the bead's other two integrands).
		{fkCase{"1/f^(1/3) on y^3=x^5+x+1", fkQuintic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuintic, 2)
		}}, 1, 1, []int{1}},
		{fkCase{"1/f^(1/4) on y^4=x^9+x+1", fkNonic, 4, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkNonic, 3)
		}}, 1, 1, []int{4}},
		{fkCase{"x/f^(1/4) on y^4=x^9+x+1", fkNonic, 4, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkX, fkNonic, 3)
		}}, 1, 1, []int{0}},
		// Several places over infinity: gcd(n, m) = 2, 3, 4.
		{fkCase{"dx/y on y^2=x^4+1", fkFermat4, 2, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkFermat4, 1)
		}}, 1, 2, []int{0}},
		{fkCase{"dx/y^2 on the Fermat cubic y^3=x^3+1", fkFermat3, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkFermat3, 1)
		}}, 1, 3, []int{0}},
		{fkCase{"dx/y^3 on the Fermat quartic y^4=x^4+1", fkFermat4, 4, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkFermat4, 1)
		}}, 1, 4, []int{1}},
		// The builder's model of f^(2/3): y^3 = f^2 (k = 2, gcd(3, 2) = 1).
		{fkCase{"1/f^(2/3) = y^2/f^2 on y^3=f^2, f=x^4+x+1", fkPow(fkQuartic, 2), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkPow(fkQuartic, 2), 2)
		}}, 2, 1, []int{4}},
		{fkCase{"x/f^(2/3) on y^3=f^2, f=x^4+x+1", fkPow(fkQuartic, 2), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkX, fkPow(fkQuartic, 2), 2)
		}}, 2, 1, []int{1}},
		{fkCase{"1/f^(2/3) on y^3=f^2, f=x^3+x+1 (genus 1, three places at infinity)", fkPow(fkCubic, 2), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkPow(fkCubic, 2), 2)
		}}, 2, 3, []int{0}},
		// A non-monic radicand: y^3 = 2(x^4+x+1).
		{fkCase{"y^2/(2f) on y^3=2(x^4+x+1)", fkTwoQuar, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkTwoQuar, 2)
		}}, 1, 1, []int{0}},
	}
	D := polynomial.CreateBaseDiffOperator("x")
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := lbk5Extension(tc.radicand, tc.n)
			omega := tc.omega(ext)
			cert, why := certifyFirstKindRadicalWithReason(omega, D, nil)
			if cert == nil {
				t.Fatalf("declined: %s", why)
			}
			if c2, ok := CertifyFirstKindRadical(omega, D, nil); !ok || c2 == nil {
				t.Fatalf("exported entry point disagrees with the reasoned one")
			}
			if cert.N != tc.n || cert.RadicandPower != tc.k || cert.InfinitePlaces != tc.places ||
				cert.InfinityRamification != tc.n/tc.places {
				t.Fatalf("model data n=%d k=%d R=%d e=%d, want n=%d k=%d R=%d e=%d",
					cert.N, cert.RadicandPower, cert.InfinitePlaces, cert.InfinityRamification,
					tc.n, tc.k, tc.places, tc.n/tc.places)
			}
			if len(cert.Terms) != len(tc.ordersAtInfy) {
				t.Fatalf("%d terms, want %d", len(cert.Terms), len(tc.ordersAtInfy))
			}
			for i, term := range cert.Terms {
				if term.OrderAtInfinity != tc.ordersAtInfy[i] {
					t.Errorf("term y^%d: order at infinity %d, want %d", term.Power, term.OrderAtInfinity, tc.ordersAtInfy[i])
				}
				if term.MinOrderOverRadicandRoots < 0 {
					t.Errorf("term y^%d: negative order bound %d over the roots of f", term.Power, term.MinOrderOverRadicandRoots)
				}
			}
			for _, needle := range []string{"holomorphic at every place and nonzero", "Stichtenoth Prop 3.7.3", "Trager Ch.5 p.273"} {
				if !strings.Contains(cert.Description, needle) {
					t.Errorf("description lacks %q: %s", needle, cert.Description)
				}
			}
			// Independent oracle: the residue-polynomial + Newton-polygon certificate (a different
			// method, sufficient only) agrees wherever its hypotheses admit the model: a squarefree
			// denominator (so k = 1) and its size budget.
			if tc.k != 1 {
				return
			}
			if basis, err := ComputeIntegralBasis(ext); err == nil && basis != nil {
				if hc, hwhy := certifyHolomorphicRemainderWithReason(omega, basis, D); hc == nil &&
					!strings.Contains(hwhy, "budget") {
					t.Errorf("the holomorphic-remainder certificate disagrees: %s", hwhy)
				}
			}
		})
	}
}

// TestFirstKindRadical_Declines pins WHICH check refuses each differential that is not (or not
// provably) holomorphic, or whose curve or coefficients are out of scope.
func TestFirstKindRadical_Declines(t *testing.T) {
	aVar := polynomial.NewPolyVar("a")
	cases := []struct {
		fkCase
		prefix string
	}{
		// The exact control D(f^(1/3)) = (4x^3+1)/(3 f^(2/3)), on both models of f^(2/3).
		{fkCase{"exact (4x^3+1)/(3f^(2/3)) on y^3=f^2", fkPow(fkQuartic, 2), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkExact, fkPow(fkQuartic, 2).Mul(polyConst(3)), 2)
		}}, "check 2"},
		{fkCase{"exact (4x^3+1)y/(3f) on y^3=f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkExact, fkQuartic.Mul(polyConst(3)), 1)
		}}, "check 2"},
		// Zero residues everywhere but a double pole at infinity (second kind).
		{fkCase{"x^2/f^(2/3) on y^3=f^2", fkPow(fkQuartic, 2), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkXSq, fkPow(fkQuartic, 2), 2)
		}}, "check 2"},
		{fkCase{"x^2*y/f on y^3=f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkXSq, fkQuartic, 1)
		}}, "check 2"},
		// Simple poles at the four places over infinity (third kind).
		{fkCase{"1/f^(1/4) on y^4=x^4+x+1", fkQuartic, 4, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuartic, 3)
		}}, "check 2"},
		// x dx/y^2 on the Fermat cubic is elementary (Chebyshev), with a pole at infinity.
		{fkCase{"x*y/f on y^3=x^3+1", fkFermat3, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, fkX, fkFermat3, 1)
		}}, "check 2"},
		{fkCase{"the constant 1 on y^3=f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), polyConst(1), 0)
		}}, "check 2"},
		// Finite poles.
		{fkCase{"pole at the unramified point x=2", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuartic.Mul(fkShifted), 2)
		}}, "check 1"},
		{fkCase{"double pole over the roots of f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkPow(fkQuartic, 2), 2)
		}}, "check 1"},
		{fkCase{"c_0 = 1/f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkQuartic, 0)
		}}, "check 1"},
		{fkCase{"omega = 0", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), e)
		}}, "check 3"},
		// Out-of-scope curves.
		{fkCase{"repeated radicand factor y^3=x^2(x+1)", fkRepeat, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkRepeat, 2)
		}}, "model"},
		{fkCase{"repeated radicand factor y^3=x^3(x+1)", fkRepeat2, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkRepeat2, 2)
		}}, "model"},
		{fkCase{"gcd(n,k)=2: y^4=(x^3+x+1)^2", fkPow(fkCubic, 2), 4, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), fkPow(fkCubic, 2), 3)
		}}, "model"},
		{fkCase{"radicand with a parameter y^3=x^4+a", holoPolyX(0, 0, 0, 0, 1).Add(aVar), 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, polyConst(1), holoPolyX(0, 0, 0, 0, 1).Add(aVar), 2)
		}}, "model"},
		// Out-of-scope coefficients.
		{fkCase{"parameter in the coefficient a*y^2/f", fkQuartic, 3, func(e *AlgebraicExtension) *AlgebraicFunction {
			return fkTerm(e, aVar, fkQuartic, 2)
		}}, "scope"},
	}
	D := polynomial.CreateBaseDiffOperator("x")
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := lbk5Extension(tc.radicand, tc.n)
			omega := tc.omega(ext)
			cert, why := certifyFirstKindRadicalWithReason(omega, D, nil)
			if cert != nil {
				t.Fatalf("certified a differential that must decline: %s", cert.Description)
			}
			if _, ok := CertifyFirstKindRadical(omega, D, nil); ok {
				t.Fatalf("exported entry point certified it")
			}
			if !strings.HasPrefix(why, tc.prefix) {
				t.Fatalf("declined with %q, want a %q decline", why, tc.prefix)
			}
		})
	}
}

// TestFirstKindRadical_ModelAndDerivationScope: a minimal polynomial that is not a pure radical
// and a derivation other than d/dx decline before any valuation is read.
func TestFirstKindRadical_ModelAndDerivationScope(t *testing.T) {
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	// y^3 + x*y - (x^4 + 1): not a pure radical.
	xRF := polynomial.NewRationalFunc(fkX, polyConst(1))
	mp := polynomial.NewPolyOverFieldMonomial("y", one, 3).
		Add(polynomial.NewPolyOverFieldMonomial("y", xRF, 1)).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(holoPolyX(-1, 0, 0, 0, -1), polyConst(1))))
	ext := NewAlgebraicExtension(mp, "x", "y")
	omega := fkTerm(ext, polyConst(1), fkQuartic, 2)
	if cert, why := certifyFirstKindRadicalWithReason(omega, polynomial.CreateBaseDiffOperator("x"), nil); cert != nil ||
		!strings.HasPrefix(why, "model") {
		t.Fatalf("non-pure model: cert=%v why=%q", cert != nil, why)
	}

	pure := lbk5Extension(fkQuartic, 3)
	good := fkTerm(pure, polyConst(1), fkQuartic, 2)
	D2 := &polynomial.DiffOperator{VarDeriv: map[string]*polynomial.RationalFunc{
		"x": polynomial.NewRationalConst(big.NewRat(2, 1)),
	}}
	if cert, why := certifyFirstKindRadicalWithReason(good, D2, nil); cert != nil || !strings.HasPrefix(why, "scope") {
		t.Fatalf("D(x) = 2: cert=%v why=%q", cert != nil, why)
	}
	D3 := polynomial.CreateBaseDiffOperator("x")
	D3.VarDeriv["t"] = polynomial.NewRationalConst(big.NewRat(1, 1))
	if cert, why := certifyFirstKindRadicalWithReason(good, D3, nil); cert != nil || !strings.HasPrefix(why, "scope") {
		t.Fatalf("a second non-constant generator: cert=%v why=%q", cert != nil, why)
	}
	if cert, why := certifyFirstKindRadicalWithReason(good, polynomial.CreateBaseDiffOperator("x"), nil); cert == nil {
		t.Fatalf("control: the plain derivation must certify, declined: %s", why)
	}
}

// TestFirstKindRadical_CoreResultCarriesTheCertificate: IntegrateWithField returns a typed proof
// that survives the algebraic -> polynomial boundary, both on the residue-free path (basis built)
// and where the integral-basis guard refuses the model (y^4 = x^9 + x + 1, model size 36 > 32).
func TestFirstKindRadical_CoreResultCarriesTheCertificate(t *testing.T) {
	cases := []struct {
		name      string
		radicand  *polynomial.PolyMV
		n         int
		withBasis bool
	}{
		{"1/f^(1/3) on y^3=x^4+x+1 (residue-free path)", fkQuartic, 3, true},
		{"1/f^(1/4) on y^4=x^9+x+1 (basis guard refuses the model)", fkNonic, 4, false},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			ext := lbk5Extension(tc.radicand, tc.n)
			f := fkTerm(ext, polyConst(1), tc.radicand, tc.n-1) // 1/y = y^(n-1)/f
			var basis *IntegralBasis
			if tc.withBasis {
				var err error
				if basis, err = ComputeIntegralBasis(ext); err != nil {
					t.Fatalf("basis: %v", err)
				}
			} else if _, err := ComputeIntegralBasis(ext); err == nil {
				t.Fatalf("the integral-basis guard now admits this model; pick a larger one for this case")
			}
			res, err := IntegrateWithField(f, basis, polynomial.CreateBaseDiffOperator("x"), nil)
			if err != nil || res == nil {
				t.Fatalf("IntegrateWithField: res=%v err=%v", res, err)
			}
			if res.IsElementary {
				t.Fatalf("a non-elementary integral was reported elementary")
			}
			if res.Certificate == nil || res.Certificate.FirstKindRadical == nil {
				t.Fatalf("no first-kind certificate on the core result: %+v", res.Certificate)
			}
			if !res.Certificate.provesNonElementary() {
				t.Fatalf("provesNonElementary rejects the first-kind certificate")
			}
			if reason := certifiedNonElementaryReason(res); !strings.Contains(reason, "first-kind differential") {
				t.Fatalf("reason %q does not name the certificate", reason)
			}
			if sem := certifiedNonElementarySemantics(res); sem != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("semantics %q, want proved_non_elementary", sem)
			}
		})
	}
}

// TestFirstKindRadical_EndToEnd goes through the public API (a stage test alone does not prove
// reachability): the bead's integrands and variations print the proved verdict with the trace of
// THIS certificate, and the controls keep their answers.
func TestFirstKindRadical_EndToEnd(t *testing.T) {
	// status is the service's classification: a proof with a nonzero elementary part g (here the
	// infinite-place reduction's v = 3xy/7, leaving h' = y - D(v)) is IntegrationStatusPartial by
	// classifyIntegrationOutcome's existing rule, and still prints the proved verdict.
	proved := []struct {
		expr   string
		status polynomial.IntegrationStatus
	}{
		// The bead (Ferratica-orelk).
		{"1/(1+x+x^4)^(1/3)", polynomial.IntegrationStatusNonElementary},
		{"1/(1+x+x^5)^(1/3)", polynomial.IntegrationStatusNonElementary},
		{"1/(1+x+x^9)^(1/4)", polynomial.IntegrationStatusNonElementary},
		{"1/(1+x+x^4)^(2/3)", polynomial.IntegrationStatusNonElementary},
		{"x/(1+x+x^4)^(2/3)", polynomial.IntegrationStatusNonElementary},
		// Variations: another index, a numerator, a genus-1 curve with three places at
		// infinity, and a remainder left by the infinite-place reduction.
		{"1/(1+x+x^7)^(1/5)", polynomial.IntegrationStatusNonElementary},
		{"x/(1+x+x^9)^(1/4)", polynomial.IntegrationStatusNonElementary},
		{"1/(x^3+x+1)^(2/3)", polynomial.IntegrationStatusNonElementary},
		{"(1+x+x^4)^(1/3)", polynomial.IntegrationStatusPartial},
	}
	for _, tc := range proved {
		expr := tc.expr
		want := tc.status
		t.Run(expr, func(t *testing.T) {
			tr := &holoTraceCollector{}
			out, err := polynomial.IntegrateString(expr, "x", tr)
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if out != "Non-elementary integral" {
				t.Fatalf("printed %q, want the proved verdict", out)
			}
			if tr.find("Certified verdict|certified non-elementary (first-kind differential)") == "" ||
				tr.find("First-kind differential|") == "" {
				t.Fatalf("the verdict did not come from the first-kind certificate; trace: %v", tr.steps)
			}
			outcome, err := polynomial.IntegrateExpr(expr, "x", nil)
			if err != nil || outcome == nil {
				t.Fatalf("IntegrateExpr: %v", err)
			}
			if outcome.Status != want {
				t.Fatalf("status %q semantics %q, want status %q", outcome.Status, outcome.Semantics, want)
			}
			if want == polynomial.IntegrationStatusNonElementary &&
				outcome.Semantics != polynomial.IntegrationSemanticProvedNonElementary {
				t.Fatalf("semantics %q, want proved_non_elementary", outcome.Semantics)
			}
			if outcome.ExactResult == nil || !strings.Contains(outcome.ExactResult.NonElementaryReason,
				"certified non-elementary (first-kind differential)") {
				t.Fatalf("the outcome does not carry the first-kind proof: %+v", outcome.ExactResult)
			}
		})
	}

	t.Run("exact control keeps its elementary answer", func(t *testing.T) {
		tr := &holoTraceCollector{}
		out, err := polynomial.IntegrateString("(4*x^3+1)/(3*(1+x+x^4)^(2/3))", "x", tr)
		if err != nil {
			t.Fatalf("IntegrateString: %v", err)
		}
		if out != "cbrt(1 + x + x^4)" {
			t.Fatalf("printed %q, want cbrt(1 + x + x^4)", out)
		}
		if tr.find("First-kind differential|") != "" {
			t.Fatalf("the first-kind certificate fired on an exact differential")
		}
	})
	t.Run("second-kind differential is not certified by this certificate", func(t *testing.T) {
		tr := &holoTraceCollector{}
		out, err := polynomial.IntegrateString("x^2/(1+x+x^4)^(2/3)", "x", tr)
		if err != nil {
			t.Fatalf("IntegrateString: %v", err)
		}
		if tr.find("First-kind differential|") != "" ||
			tr.find("Certified verdict|certified non-elementary (first-kind differential)") != "" {
			t.Fatalf("the first-kind certificate fired on a differential with a pole at infinity (printed %q)", out)
		}
		t.Logf("x^2/(1+x+x^4)^(2/3) -> %s", out)
	})
}
