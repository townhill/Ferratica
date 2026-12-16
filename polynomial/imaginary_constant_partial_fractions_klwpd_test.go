package polynomial

import (
	"errors"
	"os"
	"strings"
	"testing"
	"time"
)

// Ferratica-klwpd: squarefree factorization and partial fractions over K = Q(i)(params)
// (integrate_imaginary_partial_fractions.go).
//
// THE DEFECT, measured before the fix. With i an indeterminate, a pole multiplicity that exists
// only modulo i^2+1 is invisible: (1+i*u)*(1+u^2) = i*(u-i)^2*(u+i) over Q(i) is squarefree as a
// polynomial in i, so Hermite reduction leaves a double pole and the residue polynomial is
// degenerate at i^2 = -1 (a root z = 0 whose logarithm argument is a multiple of i^2+1):
//
//	int (1+i*x^3)/(1+x^6) dx
//	  -> (-i/3)*log(1+x*i) + Sum_{z: 1296 z^4 - 432 i z^3 + (108 i^2 - 36) z^2 + (-12 i^3 - 12 i) z + i^4+2 i^2+1 = 0} ...
//	int sqrt(x)/((1+i*x)*(1+x^2)) dx  -> Sum_{z: (16 i^8 + ...) z^6 + ... = 0} z*log(...)   (Decline)
//	int sqrt(x)/(x+i)^2 dx            -> "Non-elementary integral"                           (wrong)

// klwpdPFRow is one integrand over Q(i)(params)(x) with the optional parameter list.
type klwpdPFRow struct {
	expr   string
	params []string
}

// assertKlwpdPFRow integrates the row through the public string API and requires an elementary
// answer that differentiates back to the integrand under the complex numeric verifier.
func assertKlwpdPFRow(t *testing.T, row klwpdPFRow) {
	t.Helper()
	start := time.Now()
	tr := &klwpdTracer{}
	got, err := IntegrateStringWithParams(row.expr, "x", row.params, tr)
	elapsed := time.Since(start)
	t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
	if elapsed > 10*time.Second {
		t.Logf("SLOW: %v", elapsed)
	}
	if err != nil {
		t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
	}
	if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
		t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
	}
	if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v != renderedMatch {
		t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", row.expr, v, got)
	}
	oddParityRenderedNegativeControl(t, row.expr, got)
}

// Plain-variable algebraic integrands: the genus-0 curve y^2 = linear is pulled back to a rational
// function of t over Q(i)(params), whose squarefree structure over K the base case must take.
var klwpdPFAlgebraicRows = []klwpdPFRow{
	{"(1+i*x)*sqrt(x)/(1+x^2)^2", nil},
	{"sqrt(x)/((1+i*x)*(1+x^2))", nil},
	{"sqrt(c+d*x)/((a+i*a*x)*(1+x^2))", []string{"a", "c", "d"}},
	{"sqrt(c+d*x)/((a+i*a*x)^2*(1+x^2))", []string{"a", "c", "d"}},
	// pure powers of a single linear factor over K (the pieces of the decomposition)
	{"sqrt(x)/(x+i)^2", nil},
	{"sqrt(x)/(x+i)^3", nil},
	// mirror image (the multiple factor is the conjugate one) and a numerator that vanishes at it
	{"sqrt(x)/((1-i*x)*(1+x^2))", nil},
	{"(x-i)*sqrt(x)/((1+i*x)*(1+x^2))", nil},
	// parameters in the radicand and in the pole
	{"sqrt(d*x)/((a+i*a*x)*(1+x^2))", []string{"a", "d"}},
	// a power of the radical in the denominator, a cube root, a quadratic radicand with two roots
	{"1/((1+i*x)*(1+x^2)*sqrt(x))", nil},
	{"x^2*(1+i*x)/((1+x^2)^2*sqrt(x))", nil},
	{"x^(1/3)/((1+i*x)*(1+x^2))", nil},
	{"sqrt(x^2+x)/((1+i*x)*(1+x^2))", nil},
}

func TestImaginaryPartialFractionsAlgebraicRowsKlwpd(t *testing.T) {
	for _, row := range klwpdPFAlgebraicRows {
		row := row
		t.Run(row.expr, func(t *testing.T) { assertKlwpdPFRow(t, row) })
	}
}

// Rational integrands over Q(i)(params)(x): the same defect in the base case itself.
var klwpdPFRationalRows = []klwpdPFRow{
	{"(1+i*x^3)/(1+x^6)", nil},
	{"3*x^3*(1+i*(x^3-2))/(1+(x^3-2)^2)", nil},
	{"1/((1+i*x)*(1+x^2))", nil},
	{"1/((1-i*x)*(1+x^2))", nil},
	{"(1+i*x)/(1+x^2)^2", nil},
	{"x/((1+i*x)^2*(1+x^2))", nil},
	{"(2+x)/((1+i*x)^2*(1+x^2)*(x-3))", nil},
	{"(x^2+1)/((a+i*a*x)*(1+x^2)^2)", []string{"a"}},
	{"(b+x)/((a+i*a*x)*(1+x^2))", []string{"a", "b"}},
}

func TestImaginaryPartialFractionsRationalRowsKlwpd(t *testing.T) {
	for _, row := range klwpdPFRationalRows {
		row := row
		t.Run(row.expr, func(t *testing.T) { assertKlwpdPFRow(t, row) })
	}
}

// The step fires exactly when the structure over K differs from the free-i one: the target
// integrands run it, i-free integrands and integrands whose multiplicities are already visible
// (explicit powers of (x+i)) do not.
func TestImaginaryPartialFractionsGatingKlwpd(t *testing.T) {
	const stepTitle = "Squarefree partial fractions over Q(i)"
	for _, tc := range []struct {
		expr   string
		params []string
		want   bool
	}{
		{"1/((1+i*x)*(1+x^2))", nil, true},
		{"(1+i*x^3)/(1+x^6)", nil, true},
		// sqrt(x)/(x+i)^2 and sqrt(x)/((1+i*x)*(1+x^2)) are answered by the pre-core rationalization
		// tryIntegrateLinearRadicalOverImaginaryUnit (whose image integration runs without a tracer), so
		// they are checked by TestImaginaryPartialFractionsSqrtRowsMatchKlwpd instead.
		// i-free: the step must not run (zero behaviour change without i)
		{"1/((1+x)*(1+x^2))", nil, false},
		{"1/((x+1)^2*(x^2+1))", nil, false},
		{"sqrt(x)/((1+x)*(1+x^2))", nil, false},
		{"sqrt(d*x)/(1+x^2)", []string{"d"}, false},
		// i present but already visible to the free-i arithmetic: explicit squares / simple poles
		{"1/((x+i)^2*(x-i))", nil, false},
		{"1/(x-i)", nil, false},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			tr := &klwpdTracer{}
			v := "x"
			if strings.Contains(tc.expr, "u") {
				v = "u"
			}
			got, err := IntegrateStringWithParams(tc.expr, v, tc.params, tr)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", tc.expr, err)
			}
			if saw := tr.saw(stepTitle); saw != tc.want {
				t.Errorf("%q: partial-fraction step fired = %v, want %v (answer %.200s)", tc.expr, saw, tc.want, got)
			}
			if verdict := verifyRenderedAnswerNumeric(tc.expr, got, v); verdict == renderedMismatch {
				t.Errorf("%q: numeric verdict Mismatch, answer %s", tc.expr, got)
			}
		})
	}
}

// The square-root rows of the gating table, now answered by the rationalization route: the answer must be
// a numeric Match with i = sqrt(-1) (and an 11/10 copy must not be).
func TestImaginaryPartialFractionsSqrtRowsMatchKlwpd(t *testing.T) {
	for _, expr := range []string{"sqrt(x)/(x+i)^2", "sqrt(x)/((1+i*x)*(1+x^2))"} {
		got, err := IntegrateString(expr, "x")
		if err != nil || strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
			t.Fatalf("%q: expected an elementary answer, got %q (err %v)", expr, got, err)
		}
		if v := verifyRenderedAnswerNumeric(expr, got, "x"); v != renderedMatch {
			t.Fatalf("%q: answer %q does not verify (%v)", expr, got, v)
		}
		if v := verifyRenderedAnswerNumeric(expr, "(11/10)*("+got+")", "x"); v == renderedMatch {
			t.Fatalf("%q: an 11/10 copy of the answer verified", expr)
		}
	}
}

// klwpdKPoly builds a PolyOverField in x from a PolyMV over x, i and the parameters.
func klwpdKPoly(p *PolyMV) *PolyOverField { return PolyMVToPolyOverField(p, "x") }

// TestKSquarefreeLayersOverImaginaryUnitKlwpd: a(1+ix)(1+x^2) = a*i*(x-i)^2*(x+i) in Q(i)(a)[x]:
// the K-squarefree factorization has the simple layer x+i and the double layer x-i, although
// with i an indeterminate the polynomial is squarefree (free gcd with its derivative is trivial).
func TestKSquarefreeLayersOverImaginaryUnitKlwpd(t *testing.T) {
	field := klwpdImaginaryField(t)
	k := newKArith(field, "x")
	if k == nil {
		t.Fatalf("newKArith returned nil for a field with the imaginary unit")
	}
	x, i, a := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a")
	den := klwpdKPoly(a.Mul(polyOne.Add(i.Mul(x))).Mul(polyOne.Add(x.Mul(x))))

	// free view: squarefree, gcd(den, den') trivial
	dDen, err := den.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate: %v", err)
	}
	if g, gerr := PolyGCD(den, dDen); gerr != nil || g.Degree() != 0 {
		t.Fatalf("free-i gcd(den, den') = %v (err %v), want a unit: the defect needs i free to hide the double factor", g, gerr)
	}
	// K view: the gcd with the derivative is x - i
	denK, err := k.canon(den)
	if err != nil {
		t.Fatalf("canon: %v", err)
	}
	dK, _ := k.deriv(denK)
	gK, err := k.gcd(denK, dK)
	if err != nil || gK.Degree() != 1 {
		t.Fatalf("K gcd(den, den') = %v (err %v), want degree 1 (x - i)", gK, err)
	}
	needed, err := k.imaginaryDecompositionNeeded(klwpdKPoly(polyOne), den)
	if err != nil || !needed {
		t.Fatalf("imaginaryDecompositionNeeded = %v (err %v), want true", needed, err)
	}

	denM, lead, err := k.monic(denK)
	if err != nil {
		t.Fatalf("monic: %v", err)
	}
	layers, err := k.squarefreeLayers(denM)
	if err != nil {
		t.Fatalf("squarefreeLayers: %v", err)
	}
	want := map[int]*PolyMV{1: x.Add(i), 2: x.Sub(i)}
	if len(layers) != 2 {
		t.Fatalf("layers = %d, want 2 (x+i with multiplicity 1, x-i with multiplicity 2)", len(layers))
	}
	for _, l := range layers {
		w := want[l.mult]
		if w == nil {
			t.Fatalf("unexpected layer multiplicity %d", l.mult)
		}
		wp, _ := k.canon(klwpdKPoly(w))
		d, _ := k.sub(l.base, wp)
		if !d.IsZero() {
			t.Errorf("layer of multiplicity %d is %v, want %v", l.mult, l.base, wp)
		}
	}
	// leading coefficient a*i
	diff, derr := ReduceRationalFuncModuloField(lead.Sub(NewRationalFunc(a.Mul(i), polyOne)), field)
	if derr != nil || diff == nil || !diff.IsZero() {
		t.Errorf("leading coefficient %v, want a*i (difference %v, err %v)", lead, diff, derr)
	}
}

func polyOverFieldOne() *PolyOverField { return NewPolyOverFieldConst(NewRationalOne()) }

// TestKRationalDecompositionKlwpd: the decomposition of the module header: lowest terms over K,
// partial fractions by squarefree layers, the certificate, and the property that makes the pieces
// safe for the free-i core (each denominator is a FREE power of a base that is squarefree in the
// free-i view, so its free gcd with its derivative has degree (k-1)*deg base).
func TestKRationalDecompositionKlwpd(t *testing.T) {
	field := klwpdImaginaryField(t)
	k := newKArith(field, "x")
	x, i, a := NewPolyVar("x"), NewPolyVar("i"), NewPolyVar("a")
	xx1 := polyOne.Add(x.Mul(x))
	onePlusIx := polyOne.Add(i.Mul(x))

	type dcase struct {
		name     string
		num, den *PolyMV
		pieces   int
		polyPart bool
	}
	for _, tc := range []dcase{
		// a(1+ix)(1+x^2) in the denominator: layers x+i, (x-i)^2
		{"1/((1+ix)(1+x^2))", polyOne, onePlusIx.Mul(xx1), 2, false},
		// the numerator 1+ix^3 shares the factor x+i with 1+x^6: lowest terms first, then one squarefree layer
		{"(1+ix^3)/(1+x^6)", polyOne.Add(i.Mul(x).Mul(x).Mul(x)), polyOne.Add(x.Mul(x).Mul(x).Mul(x).Mul(x).Mul(x)), 1, false},
		// improper: polynomial part
		{"x^3/((1+ix)(1+x^2))", x.Mul(x).Mul(x), onePlusIx.Mul(xx1), 2, true},
		// parameters
		{"(a+x)/(a(1+ix)^2(1+x^2))", a.Add(x), a.Mul(onePlusIx).Mul(onePlusIx).Mul(xx1), 2, false},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			num, den := klwpdKPoly(tc.num), klwpdKPoly(tc.den)
			needed, err := k.imaginaryDecompositionNeeded(num, den)
			if err != nil || !needed {
				t.Fatalf("imaginaryDecompositionNeeded = %v (err %v), want true", needed, err)
			}
			dec, err := k.decomposeRationalOverK(num, den)
			if err != nil {
				t.Fatalf("decomposeRationalOverK: %v", err)
			}
			if got := len(dec.pieces); got != tc.pieces {
				t.Errorf("pieces = %d, want %d", got, tc.pieces)
			}
			if has := dec.poly != nil && !dec.poly.IsZero(); has != tc.polyPart {
				t.Errorf("polynomial part present = %v, want %v", has, tc.polyPart)
			}
			for _, p := range dec.pieces {
				dp, derr := p.den.Differentiate()
				if derr != nil {
					t.Fatalf("Differentiate: %v", derr)
				}
				g, gerr := PolyGCD(p.den, dp)
				if gerr != nil {
					t.Fatalf("PolyGCD: %v", gerr)
				}
				if want := (p.mult - 1) * p.base.Degree(); g.Degree() != want {
					t.Errorf("piece with base %v^%d: free gcd(den, den') has degree %d, want %d "+
						"(the free-i core must see the multiplicity)", p.base, p.mult, g.Degree(), want)
				}
				// the base is squarefree over K and coprime to the numerator over K
				dBase, _ := k.deriv(p.base)
				if gb, _ := k.gcd(p.base, dBase); gb.Degree() != 0 {
					t.Errorf("base %v is not squarefree over K", p.base)
				}
				if gn, _ := k.gcd(p.base, p.num); gn.Degree() != 0 {
					t.Errorf("numerator %v shares a factor with base %v over K", p.num, p.base)
				}
				if p.num.Degree() >= p.den.Degree() {
					t.Errorf("piece is not proper: deg num %d >= deg den %d", p.num.Degree(), p.den.Degree())
				}
			}
		})
	}

	t.Run("tampered decomposition fails the certificate", func(t *testing.T) {
		num, den := klwpdKPoly(polyOne), klwpdKPoly(onePlusIx.Mul(xx1))
		dec, err := k.decomposeRationalOverK(num, den)
		if err != nil || len(dec.pieces) == 0 {
			t.Fatalf("decompose: %v (%d pieces)", err, len(dec.pieces))
		}
		numK, _ := k.canon(num)
		denK, _ := k.canon(den)
		g := polyOverFieldOne()
		if err := k.certifyKDecomposition(num, den, g, numK, denK, dec, nil); err != nil {
			t.Fatalf("untampered decomposition fails its certificate: %v", err)
		}
		bad := &kRationalDecomposition{poly: dec.poly, pieces: append([]kRationalPiece(nil), dec.pieces...)}
		bad.pieces[0].num = bad.pieces[0].num.Add(polyOverFieldOne())
		if err := k.certifyKDecomposition(num, den, g, numK, denK, bad, nil); err == nil {
			t.Fatalf("a tampered piece passed the certificate")
		}
	})
}

// TestTryIntegrateRationalOverImaginaryUnitDeclinesKlwpd: every failure of the step is
// "not handled" (ok = false), never an answer or a verdict.
func TestTryIntegrateRationalOverImaginaryUnitDeclinesKlwpd(t *testing.T) {
	field := klwpdImaginaryField(t)
	x, i := NewPolyVar("x"), NewPolyVar("i")
	xx1 := polyOne.Add(x.Mul(x))
	num := klwpdKPoly(polyOne)
	den := klwpdKPoly(polyOne.Add(i.Mul(x)).Mul(xx1))
	ok := func(num, den *PolyOverField) (*IntegrationResult, error) {
		return &IntegrationResult{IsElementary: true,
			RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: polyOverFieldOne()}, nil
	}
	if _, handled := tryIntegrateRationalOverImaginaryUnit(num, den, field, nil, ok); !handled {
		t.Fatalf("control: the step should be handled for 1/((1+ix)(1+x^2))")
	}
	t.Run("piece integrator error", func(t *testing.T) {
		boom := func(num, den *PolyOverField) (*IntegrationResult, error) { return nil, errors.New("boom") }
		if res, handled := tryIntegrateRationalOverImaginaryUnit(num, den, field, nil, boom); handled || res != nil {
			t.Fatalf("an erroring piece must decline, got handled=%v", handled)
		}
	})
	t.Run("non-elementary piece", func(t *testing.T) {
		bad := func(num, den *PolyOverField) (*IntegrationResult, error) {
			return &IntegrationResult{IsElementary: false}, nil
		}
		if _, handled := tryIntegrateRationalOverImaginaryUnit(num, den, field, nil, bad); handled {
			t.Fatalf("a non-elementary piece must decline")
		}
	})
	t.Run("no imaginary unit in the constants", func(t *testing.T) {
		plain := NewDifferentialField("x")
		if _, handled := tryIntegrateRationalOverImaginaryUnit(num, den, plain, nil, ok); handled {
			t.Fatalf("a field without sqrt(-1) must decline")
		}
	})
	t.Run("i-free integrand", func(t *testing.T) {
		d := klwpdKPoly(polyOne.Add(x).Mul(xx1))
		if _, handled := tryIntegrateRationalOverImaginaryUnit(num, d, field, nil, ok); handled {
			t.Fatalf("an integrand that does not mention i must decline")
		}
	})
	t.Run("degree above the work guard", func(t *testing.T) {
		big := polyOne
		for j := 0; j <= imaginaryCancelMaxDegree; j++ {
			big = big.Mul(polyOne.Add(i.Mul(x)))
		}
		if _, handled := tryIntegrateRationalOverImaginaryUnit(num, klwpdKPoly(big), field, nil, ok); handled {
			t.Fatalf("a denominator above imaginaryCancelMaxDegree must decline")
		}
	})
}

// imaginaryPFRubiRow is a RUBI 4.3.2.1 row (test_suites/rubi_generated/
// rubi_4_trig_functions_4_3_tangent_4_3_2_1_a_b_tan_m_c_d_tan_n_test.go, file line in `line`).
type imaginaryPFRubiRow struct {
	expr, rubi string
	params     []string
	line       int
}

// checkImaginaryPFRubiRows: each row is equivalent to RUBI's answer under the harness
// (RubiResultEquivalent) and not a Mismatch under the complex numeric verifier.
func checkImaginaryPFRubiRows(t *testing.T, rows []imaginaryPFRubiRow) {
	t.Helper()
	for _, row := range rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.expr, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("line %d: %v answer=%.200s", row.line, elapsed.Round(time.Millisecond), got)
			if elapsed > 10*time.Second {
				t.Logf("SLOW: %v", elapsed)
			}
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.expr, got)
			}
			if !RubiResultEquivalent(row.expr, "x", got, row.rubi) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.expr, got, row.rubi)
			}
			if v := verifyRenderedAnswerNumeric(row.expr, got, "x"); v == renderedMismatch {
				t.Fatalf("%q: numeric verdict Mismatch\nanswer: %s", row.expr, got)
			}
		})
	}
}

// TestImaginaryPartialFractionsRubiRowsKlwpd: tangent rows whose chart image is an algebraic or
// rational integrand over Q(i)(params) with a pole multiplicity hidden modulo i^2+1. Before the
// fix they printed degenerate root sums, "Non-elementary integral" or an error.
func TestImaginaryPartialFractionsRubiRowsKlwpd(t *testing.T) {
	checkImaginaryPFRubiRows(t, imaginaryPFRubiRows)
}

// TestImaginaryTangentFallbackKlwpd: RUBI 4.3.2.1 rows (a+i*a*tan)^m (c+d*tan)^n with integer
// powers. The hyperexponential route (change of monomial theta = (i-t)/(i+t)) gives up on them
// (residue-resultant coefficient-work budget; on some "Non-elementary integral"), and the
// tangent substitution over K = Q(i)(params) with squarefree partial fractions modulo i^2+1
// finishes them (integrateTangentPhaseOverImaginaryUnit, the fallback of Integrate).
func TestImaginaryTangentFallbackKlwpd(t *testing.T) {
	checkImaginaryPFRubiRows(t, imaginaryPFTangentRows)
}

// TestImaginaryTangentFallbackSlowKlwpd: the heaviest integer-power row (minutes under load).
func TestImaginaryTangentFallbackSlowKlwpd(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("set BL_SLOW_TESTS=1 to run the slow tangent fallback rows")
	}
	checkImaginaryPFRubiRows(t, imaginaryPFTangentSlowRows)
}

// TestImaginaryTangentPlainStillMatchesKlwpd: integrands the hyperexponential route already finishes
// are unchanged by the fallback, and plain rational functions of tan with i stay free of
// degenerate root sums (the 7fec family).
func TestImaginaryTangentPlainStillMatchesKlwpd(t *testing.T) {
	for _, row := range []klwpdPFRow{
		{"1/(tan(x)-i)", nil},
		{"1/(tan(x)+i)", nil},
		{"tan(x)/(tan(x)-i)^2", nil},
		{"1/(1+i*tan(x))^2", nil},
		{"(2+tan(x))/((1+i*tan(x))*(1+tan(x)^2))", nil},
	} {
		row := row
		t.Run(row.expr, func(t *testing.T) { assertKlwpdPFRow(t, row) })
	}
}

var imaginaryPFRubiRows = []imaginaryPFRubiRow{
	{"(d*tan(e+f*x))^(7/2)/(a+i*a*tan(e+f*x))",
		"(5/4-7/4*i)*d^(7/2)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2))+(-5/4+7/4*i)*d^(7/2)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2))+(5/8+7/8*i)*d^(7/2)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2))+(-5/8-7/8*i)*d^(7/2)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2))+5/2*d^3*sqrt(d*tan(e+f*x))/(a*f)-7/6*i*d^2*(d*tan(e+f*x))^(3/2)/(a*f)-1/2*d*(d*tan(e+f*x))^(5/2)/(f*(a+i*a*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 184},
	{"(d*tan(e+f*x))^(5/2)/(a+i*a*tan(e+f*x))",
		"(-3/4-5/4*i)*d^(5/2)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2))+(3/4+5/4*i)*d^(5/2)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2))+(3/8-5/8*i)*d^(5/2)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2))+(-3/8+5/8*i)*d^(5/2)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2))-5/2*i*d^2*sqrt(d*tan(e+f*x))/(a*f)-1/2*d*(d*tan(e+f*x))^(3/2)/(f*(a+i*a*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 185},
	{"sqrt(d*tan(e+f*x))/(a+i*a*tan(e+f*x))",
		"1/2*(-1)^(3/4)*arctan((-1)^(3/4)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/(a*f)+1/2*i*sqrt(d*tan(e+f*x))/(f*(a+i*a*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 187},
	{"1/(sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x)))",
		"(-3/4+1/4*i)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2)*sqrt(d))+(3/4-1/4*i)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a*f*sqrt(2)*sqrt(d))+(-3/8-1/8*i)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2)*sqrt(d))+(3/8+1/8*i)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a*f*sqrt(2)*sqrt(d))+1/2*sqrt(d*tan(e+f*x))/(d*f*(a+i*a*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 188},
	{"(d*tan(e+f*x))^(9/2)/(a+i*a*tan(e+f*x))^2",
		"(-49/16-45/16*i)*d^(9/2)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^2*f*sqrt(2))+(49/16+45/16*i)*d^(9/2)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^2*f*sqrt(2))+(49/32-45/32*i)*d^(9/2)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^2*f*sqrt(2))+(-49/32+45/32*i)*d^(9/2)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^2*f*sqrt(2))-45/8*i*d^4*sqrt(d*tan(e+f*x))/(a^2*f)-49/24*d^3*(d*tan(e+f*x))^(3/2)/(a^2*f)+9/8*i*d^2*(d*tan(e+f*x))^(5/2)/(a^2*f*(1+i*tan(e+f*x)))-1/4*d*(d*tan(e+f*x))^(7/2)/(f*(a+i*a*tan(e+f*x))^2)",
		[]string{"a", "d", "e", "f"}, 191},
	{"(d*tan(e+f*x))^(5/2)/(a+i*a*tan(e+f*x))^2",
		"(9/16+5/16*i)*d^(5/2)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^2*f*sqrt(2))+(-9/16-5/16*i)*d^(5/2)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^2*f*sqrt(2))+(-9/32+5/32*i)*d^(5/2)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^2*f*sqrt(2))+(9/32-5/32*i)*d^(5/2)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^2*f*sqrt(2))+5/8*i*d^2*sqrt(d*tan(e+f*x))/(a^2*f*(1+i*tan(e+f*x)))-1/4*d*(d*tan(e+f*x))^(3/2)/(f*(a+i*a*tan(e+f*x))^2)",
		[]string{"a", "d", "e", "f"}, 193},
	{"sqrt(d*tan(e+f*x))/(a+i*a*tan(e+f*x))^2",
		"(-1/16+3/16*i)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/(a^2*f*sqrt(2))+(1/16-3/16*i)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))*sqrt(d)/(a^2*f*sqrt(2))+(1/32+3/32*i)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))*sqrt(d)/(a^2*f*sqrt(2))+(-1/32-3/32*i)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))*sqrt(d)/(a^2*f*sqrt(2))+1/8*i*sqrt(d*tan(e+f*x))/(a^2*f*(1+i*tan(e+f*x)))+1/4*i*sqrt(d*tan(e+f*x))/(f*(a+i*a*tan(e+f*x))^2)",
		[]string{"a", "d", "e", "f"}, 195},
	{"(d*tan(e+f*x))^(9/2)/(a+i*a*tan(e+f*x))^3",
		"(7/4+15/8*i)*d^(9/2)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^3*f*sqrt(2))+(-7/4-15/8*i)*d^(9/2)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^3*f*sqrt(2))+(-7/8+15/16*i)*d^(9/2)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^3*f*sqrt(2))+(7/8-15/16*i)*d^(9/2)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^3*f*sqrt(2))+15/4*i*d^4*sqrt(d*tan(e+f*x))/(a^3*f)-1/6*d*(d*tan(e+f*x))^(7/2)/(f*(a+i*a*tan(e+f*x))^3)+5/12*i*d^2*(d*tan(e+f*x))^(5/2)/(a*f*(a+i*a*tan(e+f*x))^2)+7/6*d^3*(d*tan(e+f*x))^(3/2)/(f*(a^3+i*a^3*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 199},
	{"1/(sqrt(d*tan(e+f*x))*(a+i*a*tan(e+f*x))^3)",
		"(-7/16+5/16*i)*arctan(1-sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^3*f*sqrt(2)*sqrt(d))+(7/16-5/16*i)*arctan(1+sqrt(2)*sqrt(d*tan(e+f*x))/sqrt(d))/(a^3*f*sqrt(2)*sqrt(d))+(-7/32-5/32*i)*log(sqrt(d)-sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^3*f*sqrt(2)*sqrt(d))+(7/32+5/32*i)*log(sqrt(d)+sqrt(2)*sqrt(d*tan(e+f*x))+sqrt(d)*tan(e+f*x))/(a^3*f*sqrt(2)*sqrt(d))+1/6*sqrt(d*tan(e+f*x))/(d*f*(a+i*a*tan(e+f*x))^3)+1/3*sqrt(d*tan(e+f*x))/(a*d*f*(a+i*a*tan(e+f*x))^2)+5/8*sqrt(d*tan(e+f*x))/(d*f*(a^3+i*a^3*tan(e+f*x)))",
		[]string{"a", "d", "e", "f"}, 204},
	{"tan(c+d*x)^(2/3)/(a+i*a*tan(c+d*x))",
		"-1/12*arctan(sqrt(3)-2*tan(c+d*x)^(1/3))/(a*d)+1/12*arctan(sqrt(3)+2*tan(c+d*x)^(1/3))/(a*d)+1/6*arctan(tan(c+d*x)^(1/3))/(a*d)-1/6*i*log(1+tan(c+d*x)^(2/3))/(a*d)+1/12*i*log(1-tan(c+d*x)^(2/3)+tan(c+d*x)^(4/3))/(a*d)+1/2*i*arctan((1-2*tan(c+d*x)^(2/3))/sqrt(3))/(a*d*sqrt(3))+1/8*log(1-sqrt(3)*tan(c+d*x)^(1/3)+tan(c+d*x)^(2/3))/(a*d*sqrt(3))-1/8*log(1+sqrt(3)*tan(c+d*x)^(1/3)+tan(c+d*x)^(2/3))/(a*d*sqrt(3))+1/2*i*tan(c+d*x)^(2/3)/(d*(a+i*a*tan(c+d*x)))",
		[]string{"a", "c", "d"}, 256},
	{"sqrt(a+i*a*tan(c+d*x))/sqrt(cot(c+d*x))",
		"-2*(-1)^(3/4)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/d+(-1-i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/d",
		[]string{"a", "c", "d"}, 721},
	{"sqrt(a+i*a*tan(c+d*x))/cot(c+d*x)^(3/2)",
		"-(-1)^(1/4)*arctan((-1)^(3/4)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/d+(-1+i)*atanh((1+i)*sqrt(a)*sqrt(tan(c+d*x))/sqrt(a+i*a*tan(c+d*x)))*sqrt(a)*sqrt(cot(c+d*x))*sqrt(tan(c+d*x))/d+sqrt(a+i*a*tan(c+d*x))/(d*sqrt(cot(c+d*x)))",
		[]string{"a", "c", "d"}, 722},
	{"1/(sqrt(a+i*a*tan(e+f*x))*(c+d*tan(e+f*x))^(3/2))",
		"-i*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))/((c-i*d)^(3/2)*f*sqrt(2)*sqrt(a))+(-1)/((i*c-d)*f*sqrt(a+i*a*tan(e+f*x))*sqrt(c+d*tan(e+f*x)))+(c-3*i*d)*d*sqrt(a+i*a*tan(e+f*x))/(a*(c-i*d)*(c+i*d)^2*f*sqrt(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1088},
	{"(a+i*a*tan(e+f*x))^(5/2)/(c+d*tan(e+f*x))^(5/2)",
		"-4*i*a^(5/2)*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))*sqrt(2)/((c-i*d)^(5/2)*f)+4*i*a^2*sqrt(a+i*a*tan(e+f*x))/((c-i*d)^2*f*sqrt(c+d*tan(e+f*x)))-2/3*a*(a+i*a*tan(e+f*x))^(3/2)/((i*c+d)*f*(c+d*tan(e+f*x))^(3/2))",
		[]string{"a", "c", "d", "e", "f"}, 1091},
	{"sqrt(a+i*a*tan(e+f*x))/(c+d*tan(e+f*x))^(5/2)",
		"-i*atanh(sqrt(2)*sqrt(a)*sqrt(c+d*tan(e+f*x))/(sqrt(c-i*d)*sqrt(a+i*a*tan(e+f*x))))*sqrt(2)*sqrt(a)/((c-i*d)^(5/2)*f)-2/3*(5*c+i*d)*d*sqrt(a+i*a*tan(e+f*x))/((c^2+d^2)^2*f*sqrt(c+d*tan(e+f*x)))-2/3*d*sqrt(a+i*a*tan(e+f*x))/((c^2+d^2)*f*(c+d*tan(e+f*x))^(3/2))",
		[]string{"a", "c", "d", "e", "f"}, 1093},
}

var imaginaryPFTangentRows = []imaginaryPFRubiRow{
	{"(a+i*a*tan(e+f*x))^3/(c+d*tan(e+f*x))^2",
		"4*a^3*x/(c-i*d)^2+i*a^3*log(cos(e+f*x))/(d^2*f)-a^3*(i*c-d)*(c-3*i*d)*log(c*cos(e+f*x)+d*sin(e+f*x))/((c-i*d)^2*d^2*f)+(c+i*d)*(a^3+i*a^3*tan(e+f*x))/((c-i*d)*d*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1013},
	{"(a+i*a*tan(e+f*x))^2/(c+d*tan(e+f*x))^2",
		"2*a^2*x/(c-i*d)^2-2*i*a^2*log(c*cos(e+f*x)+d*sin(e+f*x))/((c-i*d)^2*f)+a^2*(i*c-d)/(d*(i*c+d)*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1014},
	{"(a+i*a*tan(e+f*x))/(c+d*tan(e+f*x))^2",
		"a*x/(c-i*d)^2-i*a*log(c*cos(e+f*x)+d*sin(e+f*x))/((c-i*d)^2*f)-a/((i*c+d)*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1015},
	{"(a+i*a*tan(e+f*x))^3/(c+d*tan(e+f*x))^3",
		"4*a^3*x/(c-i*d)^3-4*a^3*log(c*cos(e+f*x)+d*sin(e+f*x))/((i*c+d)^3*f)-1/2*a*(a+i*a*tan(e+f*x))^2/((i*c+d)*f*(c+d*tan(e+f*x))^2)+2*a^3*(c+i*d)/((c-i*d)^2*d*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1019},
	{"(a+i*a*tan(e+f*x))^2/(c+d*tan(e+f*x))^3",
		"2*a^2*x/(c-i*d)^3-2*a^2*log(c*cos(e+f*x)+d*sin(e+f*x))/((i*c+d)^3*f)+1/2*a^2*(i*c-d)/(d*(i*c+d)*f*(c+d*tan(e+f*x))^2)+2*i*a^2/((c-i*d)^2*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1020},
	{"(a+i*a*tan(e+f*x))/(c+d*tan(e+f*x))^3",
		"a*x/(c-i*d)^3-a*log(c*cos(e+f*x)+d*sin(e+f*x))/((i*c+d)^3*f)-1/2*a/((i*c+d)*f*(c+d*tan(e+f*x))^2)+i*a/((c-i*d)^2*f*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1021},
}

var imaginaryPFTangentSlowRows = []imaginaryPFRubiRow{
	{"1/((a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x))^2)",
		"1/8*(c^5+5*i*c^4*d-10*c^3*d^2-10*i*c^2*d^3-35*c*d^4+25*i*d^5)*x/(a^3*(c-i*d)^2*(c+i*d)^5)+(5*c-3*i*d)*d^4*log(c*cos(e+f*x)+d*sin(e+f*x))/(a^3*(i*c-d)^5*(c-i*d)^2*f)+1/8*d*(c^3+5*i*c^2*d-11*c*d^2+25*i*d^3)/(a^3*(c-i*d)*(c+i*d)^4*f*(c+d*tan(e+f*x)))+(-1/6)/((i*c-d)*f*(a+i*a*tan(e+f*x))^3*(c+d*tan(e+f*x)))+1/24*(3*i*c-11*d)/(a*(c+i*d)^2*f*(a+i*a*tan(e+f*x))^2*(c+d*tan(e+f*x)))+1/8*(c^2+5*i*c*d-12*d^2)/((i*c-d)^3*f*(a^3+i*a^3*tan(e+f*x))*(c+d*tan(e+f*x)))",
		[]string{"a", "c", "d", "e", "f"}, 1018},
}
