package polynomial

import (
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-resle: RUBI 3.3 rows 508-512, (g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^k with
// k in {3/2, 1/2, -1/2, -3/2, n}, took about 5.5 minutes each and ended undecided. The exact core
// proves in 0.1-0.6 s that the coefficient of (g+h*x)^m has no Risch DE solution (Bronstein
// Thm 5.9.1, pp.160-161), but the after-core pipeline honoured only the primitive Theorem 5.8.1
// obstruction, so parallel-Risch Phase 4 searched for an elementary antiderivative (451 of 458 s in
// one extactic Darboux determinant). For the radical rows the Risch DE lives over k0(y), y^2 = Z,
// and RischDEGeneral's algebraic branch dropped the proof (and cannot always give one: its coupled
// branch also answers "no" after a failed search). The quadratic basis split is now certified
// (rde_quadratic_split_certificate.go), and a Theorem 5.9.1 certificate WITH its Risch DE proof
// skips the parallel-Risch searches.

var rubi33LogPowerParams = []string{"a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q"}

func TestHyperexponentialObstructionHonouredResle(t *testing.T) {
	withN := []string{"a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p", "q"}
	for _, tc := range []struct {
		expr   string
		params []string
		proved bool // hasProvedHyperexponentialObstruction
		split  bool // the Risch DE proof is the certified quadratic basis split
		elem   bool // the core integrates it
	}{
		// The reported rows (RUBI 3.3 lines 508, 509) and their siblings 510-512, as the harness runs them.
		{"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^(3/2)", rubi33LogPowerParams, true, true, false},
		{"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^(1/2)", rubi33LogPowerParams, true, true, false},
		{"(g+h*x)^m/(a+b*log(c*(d*(e+f*x)^p)^q))^(1/2)", rubi33LogPowerParams, true, true, false},
		{"(g+h*x)^m/(a+b*log(c*(d*(e+f*x)^p)^q))^(3/2)", rubi33LogPowerParams, true, true, false},
		// (a+b*L)^n is a second hyperexponential monomial: a Chapter 6 proof, no radical.
		{"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^n", withN, true, false, false},
		// Numeric members of the family: x^m*sqrt(log(x)) is an erfi integral after u = log(x).
		{"(x+1)^m*sqrt(1+log(x))", []string{"m"}, true, true, false},
		{"x^m*sqrt(log(x))", []string{"m"}, true, true, false},
		{"(x+1)^m*sqrt(log(x+2))^3", []string{"m"}, true, true, false},
		{"exp(x)*sqrt(log(x))", nil, true, true, false},
		{"exp(x)*sqrt(x)", nil, true, true, false}, // k0 = Q(x), Z = x of order -1 at infinity
		// Elementary controls: derivatives of (x+1)^m*sqrt(log(x+1)) and exp(x)*sqrt(log(x)).
		{"(x+1)^(m-1)*(m*sqrt(log(x+1))+1/(2*sqrt(log(x+1))))", []string{"m"}, false, false, true},
		{"exp(x)*(sqrt(log(x))+1/(2*x*sqrt(log(x))))", nil, false, false, true},
		// exp(sqrt(x)): Dt/t = 1/(2*sqrt(x)) involves the radical. The equation over the radical is decided by
		// restriction of scalars (Ferratica-cwp38); u = sqrt(x) gives 2*exp(u)/u, an Ei.
		{"exp(sqrt(x))/x", nil, true, false, false},
		// Its elementary neighbours: 2*exp(sqrt(x)) and the derivative of exp(sqrt(x))/x.
		{"exp(sqrt(x))/sqrt(x)", nil, false, false, true},
		{"exp(sqrt(x))*(1/(2*x*sqrt(x))-1/x^2)", nil, false, false, true},
		// 1+x^2 and 1+log(x)^2 have EVEN order at infinity; their squarefree factor of odd
		// multiplicity proves them non-squares (Ferratica-37wae).
		{"exp(x)*sqrt(1+x^2)", nil, true, true, false},
		{"exp(x)*sqrt(1+log(x)^2)", nil, true, true, false},
		{"exp(x)/sqrt(1-x^2)", nil, true, true, false},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		core, err := integrateExprExactCore(tc.expr, "x", opts, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("exact core for %q: %v", tc.expr, err)
		}
		r := core.Result
		proved := r.hasProvedHyperexponentialObstruction(core.Field)
		if proved != tc.proved {
			t.Errorf("%q: proved obstruction %v, want %v (certificate %v)", tc.expr, proved, tc.proved, r.NonElementaryCertificate)
		}
		if r.IsElementary != tc.elem {
			t.Errorf("%q: core IsElementary %v, want %v", tc.expr, r.IsElementary, tc.elem)
		}
		if tc.proved && proved {
			if got := r.NonElementaryCertificate.Inner.Step == quadraticSplitNoSolutionStep; got != tc.split {
				t.Errorf("%q: inner proof %q, quadratic split %v", tc.expr, r.NonElementaryCertificate.Inner.Step, tc.split)
			}
			// Only the parallel-Risch skip reads it: the printed verdict does not change.
			if strings.TrimSpace(r.NonElementaryReason) != "" || r.hasPrimitiveLimitedIntegrationObstruction() {
				t.Errorf("%q: the certificate changed the verdict (reason %q)", tc.expr, r.NonElementaryReason)
			}
		}
	}
}

// Over a constant field with algebraic constants the builder's monomial check is not trusted
// (Ferratica-j41ys): with i^2 = -1 it accepts t = exp(i*arctan(a*x)) as a hyperexponential
// monomial although t = (1+i*a*x)/sqrt(1+a^2*x^2) is algebraic, and the core's Theorem 5.9.1
// certificate then claims a proof for RUBI 5.3.6 rows whose antiderivatives are elementary
// (e^(i*arctan(a*x)): asinh(a*x)/a + i*sqrt(1+a^2*x^2)/a). Such a certificate is never honoured.
// Only the predicate is pinned here, not the core's verdict, which j41ys will change.
func TestHyperexponentialObstructionNeedsNoAlgebraicConstantsResle(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
	}{
		{"e^(i*arctan(a*x))*x", []string{"a", "e"}},
		{"e^(i*arctan(a*x))", []string{"a", "e"}},
		{"e^(3*i*arctan(a*x))/x^2", []string{"a", "e"}},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		core, err := integrateExprExactCore(tc.expr, "x", opts, nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("exact core for %q: %v", tc.expr, err)
		}
		if core.Result.hasProvedHyperexponentialObstruction(core.Field) {
			t.Errorf("%q: honoured a certificate over a field with algebraic constants (%v)", tc.expr, core.Result.NonElementaryCertificate)
		}
	}
	// No field, no proof.
	cert := withInner(newNoSolution(hyperexpPolynomialStep, "Theorem 5.9.1, pp.160-161", "test"),
		newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202", "test"))
	if (&IntegrationResult{NonElementaryCertificate: cert}).hasProvedHyperexponentialObstruction(nil) {
		t.Error("honoured a certificate without the core's field")
	}
	if !(&IntegrationResult{NonElementaryCertificate: cert}).hasProvedHyperexponentialObstruction(&DifferentialField{BaseVar: "x"}) {
		t.Error("refused a complete certificate over a field without algebraic constants")
	}
}

// quadraticRadicalBasisCertified is a proof that 1, y is a k0-basis: Z of odd order at infinity in
// the top transcendental generator of a purely transcendental k0 (Bronstein Thm 4.3.1(iii), p.115),
// or with a squarefree factor of odd multiplicity there. Anything else proves nothing and must decline.
func TestQuadraticRadicalBasisCertifiedResle(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want bool
	}{
		{"sqrt(log(x))", true},      // Z = t, order -1 in t
		{"sqrt(x)", true},           // k0 = Q(x), order -1 in x
		{"sqrt(x^3+1)", true},       // order -3
		{"sqrt(exp(x)+1)", true},    // Z = t + 1 over an exponential
		{"sqrt(x^2+1)", true},       // order -2, squarefree of positive degree (37wae)
		{"sqrt(1-x^2)", true},       // the conic of exp(x)/sqrt(1-x^2)
		{"sqrt(log(x)^2+1)", true},  // order -2 in t, squarefree in t
		{"sqrt(sqrt(x)+1)", false},  // k0 has an algebraic generator
	} {
		parsed, errs := parser.Parse(tc.expr)
		if len(errs) > 0 {
			t.Fatalf("parse %q: %v", tc.expr, errs)
		}
		b := NewFieldBuilder("x")
		if _, err := b.BuildNormalized(parsed); err != nil {
			t.Fatalf("build %q: %v", tc.expr, err)
		}
		top := b.Field.GetTopVariable()
		ext := b.Field.GetExtension(top)
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			t.Fatalf("%q: top generator %q is not algebraic", tc.expr, top)
		}
		mp := normalizePolyOverFieldInput(ext.MinimalPoly)
		Z := mp.Const.Neg()
		if got := quadraticRadicalBasisCertified(b.Field, b.Field.DerivOp, mp, top, Z); got != tc.want {
			t.Errorf("%q: basis certified %v, want %v (%s^2 = %v)", tc.expr, got, tc.want, top, Z)
		}
		// A different radicand is never accepted for this generator.
		if quadraticRadicalBasisCertified(b.Field, b.Field.DerivOp, mp, top, Z.Add(rationalOne)) {
			t.Errorf("%q: accepted a radicand that is not the generator's", tc.expr)
		}
	}
}

// The split certificate needs a PROVED component negative: a solution, a missing result or an
// uncertified "no" (a failed search) yields no certificate.
func TestQuadraticSplitNoSolutionNeedsComponentProofResle(t *testing.T) {
	parsed, _ := parser.Parse("sqrt(log(x))")
	b := NewFieldBuilder("x")
	if _, err := b.BuildNormalized(parsed); err != nil {
		t.Fatal(err)
	}
	top := b.Field.GetTopVariable()
	mp := normalizePolyOverFieldInput(b.Field.GetExtension(top).MinimalPoly)
	Z := mp.Const.Neg()
	inner := newNoSolution("SPDE (Bronstein p.203)", "Theorem 6.4.1, p.202", "test")
	for _, tc := range []struct {
		name string
		comp *RischDEResultRational
		want bool
	}{
		{"proved negative", &RischDEResultRational{HasSolution: false, Certificate: inner}, true},
		{"uncertified negative", &RischDEResultRational{HasSolution: false}, false},
		{"solution", &RischDEResultRational{HasSolution: true, Y: rationalOne, Certificate: inner}, false},
		{"no result", nil, false},
	} {
		cert := quadraticSplitNoSolution(b.Field, b.Field.DerivOp, mp, top, Z, 1, rationalOne, rationalOne, tc.comp)
		if (cert != nil) != tc.want {
			t.Errorf("%s: certificate %v, want present %v", tc.name, cert, tc.want)
		}
		if cert != nil && (cert.Step != quadraticSplitNoSolutionStep || cert.Inner != inner) {
			t.Errorf("%s: certificate %v does not wrap the component proof", tc.name, cert)
		}
	}
}

// rubi33LogPowerBoundedKey names the end-to-end case for the process-isolated guard (BLRunBounded).
const rubi33LogPowerBoundedKey = "rubi33-log-power-resle"

func init() { BLRegisterSubprocCase(rubi33LogPowerBoundedKey, checkRubi33LogPowerRowsResle) }

// The reported rows end to end: still undecided (no answer is gained or lost), and quick. The
// certified obstruction is not shipped as the verdict here (Ferratica-37wae): the radicand
// carries two dependent-log constants, whose values may be related. About
// 2.5 s and 4.9 s after the fix, 458 s and about 330 s before; the bound only catches the old cost.
func TestRubi33LogPowerRowsDecideQuicklyResle(t *testing.T) {
	BLRunBounded(t, rubi33LogPowerBoundedKey, parallelLoadTimeout(90*time.Second))
}

func checkRubi33LogPowerRowsResle(t *testing.T) {
	for _, expr := range []string{
		"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^(1/2)",
		"(g+h*x)^m*(a+b*log(c*(d*(e+f*x)^p)^q))^(3/2)",
	} {
		answer, err := IntegrateStringWithParams(expr, "x", rubi33LogPowerParams)
		if err != nil {
			t.Fatalf("%q: %v", expr, err)
		}
		if answer != UndecidedIntegralText {
			t.Errorf("%q: got %q, want %q", expr, answer, UndecidedIntegralText)
		}
	}
}
