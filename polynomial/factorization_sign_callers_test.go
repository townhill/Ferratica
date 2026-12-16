package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-4r0j, caller audit. FactorUnivariateQ now returns [kappa?, factors...] with
// the sign and content of the input as a SEPARATE constant factor at index 0 (see
// factorization_sign_test.go). Three callers counted that constant with len(factors) and were
// changed to count NON-CONSTANT factors; each has a targeted test here, plus the REPL/standalone
// string round trip.

// --- splitting_field_data (algebraic_toolkits.go, splittingFieldDataFields) -------------------

// The "irreducible quadratic" test used to be len(factors) == 1 && factors[0].Degree() == 2. Under
// the exact-product convention FactorUnivariateQ(-x^2+7) = [-1, x^2-7] (len 2), which would have
// turned a correct answer into "splitting_field_data currently supports ...". The same test already
// failed for every NON-PRIMITIVE quadratic (2x^2-14 = [2, x^2-7]).
func TestSplittingFieldDataQuadraticSignAndContent(t *testing.T) {
	for _, tc := range []struct {
		poly    string
		wantDeg string // substring of the result; "" means the polynomial must split over Q
	}{
		{"x^2-7", "degree = 2"},
		{"-x^2+7", "degree = 2"},
		{"2*x^2-14", "degree = 2"},
		{"-(1/3)*x^2+2", "degree = 2"},
		{"-3*x^2+6", "degree = 2"},
		{"x^2+1", "degree = 2"},
		{"-x^2-1", "degree = 2"},
		// Reducible controls (already worked): they split over Q.
		{"-(x-1)*(x-2)", ""},
		{"2*(x-1)*(x-2)", ""},
		{"-(x-1)", ""},
	} {
		got, err := SplittingFieldDataString(tc.poly)
		if err != nil {
			t.Errorf("SplittingFieldDataString(%q): %v", tc.poly, err)
			continue
		}
		if tc.wantDeg != "" {
			if !strings.Contains(got, tc.wantDeg) || !strings.Contains(got, "irreducible quadratics split after adjoining one root") {
				t.Errorf("SplittingFieldDataString(%q) = %q, want an irreducible-quadratic answer (%q)", tc.poly, got, tc.wantDeg)
			}
			continue
		}
		if !strings.Contains(got, "polynomial already splits over Q") {
			t.Errorf("SplittingFieldDataString(%q) = %q, want 'polynomial already splits over Q'", tc.poly, got)
		}
	}

	// An irreducible cubic is still outside the supported cases, with either sign: the count of
	// non-constant factors must not make it look like a quadratic.
	for _, poly := range []string{"x^3-2", "-x^3+2"} {
		if got, err := SplittingFieldDataString(poly); err == nil {
			t.Errorf("SplittingFieldDataString(%q) = %q, want the unsupported-polynomial error", poly, got)
		}
	}
}

// --- splitLogPartContent (residue_reduce.go) ---------------------------------------------------

func sgnLogPart(arg *PolyOverField) LogPart {
	return LogPart{CoeffPoly: cfPoly("z", map[int]int64{1: 1, 0: -1}), ArgPoly: arg}
}

// sgnLogArgs formats the arguments of the log parts.
func sgnLogArgs(parts []LogPart) []string {
	out := make([]string, len(parts))
	for i, lp := range parts {
		out[i] = lp.ArgPoly.String()
	}
	return out
}

// The log-argument split must key on the number of NON-CONSTANT factors. Under the exact-product
// convention a single irreducible argument with negative leading coefficient factors as [-1, g]
// (len 2); counting len(factors) would have "split" log(-x^3+2) into the single log(x^3-2).
// A single irreducible argument must instead reach the content-stripping code below the split,
// which leaves it alone; arguments with two or more irreducible factors still split.
func TestSplitLogPartContentCountsNonConstantFactors(t *testing.T) {
	x := func(c int64) *PolyOverField { return nmLin(1, c) }

	// Single irreducible argument: left whole, with its sign (as before this bead).
	for name, arg := range map[string]*PolyOverField{
		"-x^3+2":   cfPoly("x", map[int]int64{3: -1, 0: 2}),
		"x^3-2":    cfPoly("x", map[int]int64{3: 1, 0: -2}),
		"-x^5+x+3": cfPoly("x", map[int]int64{5: -1, 1: 1, 0: 3}),
		"-7x^4+2":  cfPoly("x", map[int]int64{4: -7, 0: 2}),
	} {
		out := splitLogPartContent([]LogPart{sgnLogPart(arg)}, nil)
		if len(out) != 1 || !cfSameRational(t, out[0].ArgPoly, arg) {
			t.Errorf("%s: a single irreducible argument must stay unsplit and unchanged, got %v", name, sgnLogArgs(out))
		}
	}

	// A non-primitive single irreducible argument keeps its content-stripping behaviour: the
	// integer content is dropped (it changes the antiderivative by a constant only).
	{
		arg := cfPoly("x", map[int]int64{3: 2, 0: -4})
		out := splitLogPartContent([]LogPart{sgnLogPart(arg)}, nil)
		want := cfPoly("x", map[int]int64{3: 1, 0: -2})
		if len(out) != 1 || !cfSameRational(t, out[0].ArgPoly, want) {
			t.Errorf("2x^3-4: want the single primitive part x^3-2, got %v", sgnLogArgs(out))
		}
	}

	// Two or more irreducible factors still split, with either sign of the argument.
	prod := x(0).Mul(x(1)).Mul(x(2))
	for name, arg := range map[string]*PolyOverField{
		"x(x+1)(x+2)":        prod,
		"-x(x+1)(x+2)":       sgnNeg(prod),
		"2x(x+1)(x+2)":       sgnRat(2, 1).Mul(prod),
		"-(x^2+1)(x-3)(x+5)": sgnNeg(cfPoly("x", map[int]int64{2: 1, 0: 1}).Mul(x(-3)).Mul(x(5))),
	} {
		out := splitLogPartContent([]LogPart{sgnLogPart(arg)}, nil)
		if len(out) < 2 {
			t.Errorf("%s: a reducible argument must split into its factors, got %v", name, sgnLogArgs(out))
			continue
		}
		// The split pieces multiply back to the argument up to a nonzero constant.
		pieces := make([]*PolyOverField, len(out))
		for i, lp := range out {
			pieces[i] = lp.ArgPoly
		}
		if !nmNonzeroConstantMultiple(cfProduct(pieces), arg) {
			t.Errorf("%s: split pieces %v do not multiply back to the argument up to a constant", name, sgnLogArgs(out))
		}
	}
}

// End to end: integrands whose log argument has a negative leading coefficient or splits into
// several irreducible factors must integrate to something that differentiates back.
func TestLogPartSplitNegativeLeadingCoefficientIntegrals(t *testing.T) {
	for _, integrand := range []string{
		"3*x^2/(x^3-2)",
		"3*x^2/(2-x^3)",
		"(4*x^3+1)/(x^4+x-3)",
		"(4*x^3+1)/(3-x-x^4)",
		"(3*x^2+6*x+2)/(x*(x+1)*(x+2))",
		"(3*x^2+6*x+2)/(-x*(x+1)*(x+2))",
	} {
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			t.Errorf("IntegrateString(%q): %v", integrand, err)
			continue
		}
		ver := VerifyByDifferentiation(integrand, got, "x")
		if ver == nil || ver.IsSkipped() {
			t.Errorf("IntegrateString(%q) = %q: verification skipped (%v)", integrand, got, ver)
			continue
		}
		if !ver.Valid {
			t.Errorf("IntegrateString(%q) = %q does not differentiate back: %s", integrand, got, ver.Details)
		}
	}
}

// --- factorOverTowerWithShift: the squarefree-norm "irreducible norm is a decision" shortcut ---

// sgnCubicTower is the one-level tower a^3 = 2, Q(cbrt 2), dimension 3 (ODD, so the
// norm of a negative constant is negative).
func sgnCubicTower() *NestedAlgebraicExtension {
	ext := NewNestedAlgebraicExtension()
	ext.AllowShiftedFactorization = true
	one := NewRationalOne()
	ext.AddLevel("a", NewPolyOverFieldMonomial("a", one, 3).
		Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-2, 1)))))
	return ext
}

// The shortcut `len(normFactors) == 1 && normF.Degree() == deg(f)*dim` read an IRREDUCIBLE norm
// as one factor. Under the exact-product convention a negative-lc irreducible norm comes back as
// [-1, N] (and a non-primitive one already came back as [c, N]), which would miss the shortcut
// and pay for every remaining shift. f = x^2 - a over Q(a), a^3 = 2, is irreducible (a is no
// square in Q(cbrt 2): its norm 2 is no square in Q); computeTowerNorm returns +-(x^6 - 2) for it
// (irreducible by Eisenstein at 2, degree 2*3 = 6), and the SIGN depends on f: at shift 0 the norm
// of x^2 - a is -x^6 + 2 (so the factor list is [-1, x^6-2]) while that of -x^2 + a is x^6 - 2.
//
// The answer alone cannot tell the two code versions apart (a missed shortcut at shift 0 is
// usually caught at shift 1, where the norm's sign has flipped), so the test asserts the COST:
// the tower-norm work spent (ext.WorkSpent, coefficient bits of every norm computed) must be
// exactly that of the single unshifted norm, i.e. the shortcut fired at shift 0.
func TestFactorOverTowerWithShiftIrreducibleNormSignAndContent(t *testing.T) {
	a := primShiftRF("a")
	sq := func(c int64) *PolyOverField { // c * x^2
		return NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(c, 1)), 2)
	}
	aConst := NewPolyOverFieldConst(a)
	twoA := aConst.Mul(sgnRat(2, 1))

	for _, tc := range []struct {
		name string
		f    *PolyOverField
	}{
		{"x^2-a (norm -x^6+2, negative lc)", sq(1).Add(sgnNegOverTower(aConst))},
		{"-x^2+a (norm x^6-2, positive lc)", sq(-1).Add(aConst)},
		{"2x^2-2a (norm -8x^6+16, negative non-primitive)", sq(2).Add(sgnNegOverTower(twoA))},
		{"-2x^2+2a (norm 8x^6-16, positive non-primitive)", sq(-2).Add(twoA)},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			norm0, err := computeTowerNormWithBudget(tc.f, sgnCubicTower(), "x")
			if err != nil || norm0 == nil {
				t.Fatalf("shift-0 norm: %v, %v", norm0, err)
			}
			wantSpent := polyOverFieldCoefficientBits(norm0, 0)

			ext := sgnCubicTower()
			out, shift, ok := factorOverTowerWithShift(tc.f, ext, "x")
			if !ok {
				t.Fatalf("irreducible-norm shortcut missed: factorOverTowerWithShift returned ok=false")
			}
			if shift != 0 || len(out) != 1 || out[0] != tc.f {
				t.Errorf("want ([f], shift 0), got %v shift %d", out, shift)
			}
			if got := ext.WorkSpent(); got != wantSpent {
				t.Errorf("tower-norm work spent = %d bits, want %d (exactly the shift-0 norm): the shortcut did not fire at shift 0", got, wantSpent)
			}
		})
	}

	// Reducible control: (x-a)(x-2a) has the squarefree norm (x^3-2)(x^3-16): two norm factors,
	// two tower factors, with either sign of lc.
	lin1 := nmLin(1, 0).Add(sgnNegOverTower(aConst)) // x - a
	lin2 := nmLin(1, 0).Add(sgnNegOverTower(twoA))   // x - 2a
	for name, f := range map[string]*PolyOverField{
		"(x-a)(x-2a)":  lin1.Mul(lin2),
		"-(x-a)(x-2a)": sgnNeg(lin1.Mul(lin2)),
	} {
		ext := sgnCubicTower()
		out, _, ok := factorOverTowerWithShift(f, ext, "x")
		if !ok || len(out) != 2 {
			t.Errorf("%s: want 2 tower factors, got ok=%v factors=%v", name, ok, out)
		}
	}
}

// sgnNegOverTower is -p for a polynomial whose coefficients live in the tower field.
func sgnNegOverTower(p *PolyOverField) *PolyOverField {
	return p.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(-1, 1))))
}

// --- REPL / standalone strings -----------------------------------------------------------------

// FactorString now prints a product whose value is the input polynomial: parse the printed
// product back and compare it with the parsed input exactly.
func TestFactorStringProductIsInput(t *testing.T) {
	for _, expr := range []string{
		"-x^3+2",
		"-(x-1)*(x-2)*(x-3)*(x-4)",
		"(2*x+1)^2*(3*x+1)^2",
		"-(x-1)^2*(x-2)",
		"-(1/2)*(x-1)*(x-2)*(x-3)",
		"(-2*x+1)*(3*x-1)*(x-5)",
		"1-8*x^3",
		"-x^2+7",
		"x^3-2",
	} {
		in, err := parseStandalonePoly(expr, "x")
		if err != nil {
			t.Fatalf("parse %q: %v", expr, err)
		}
		out, err := FactorString(expr, "x")
		if err != nil {
			t.Errorf("FactorString(%q): %v", expr, err)
			continue
		}
		back, err := parseStandalonePoly(out, "x")
		if err != nil {
			t.Errorf("FactorString(%q) = %q does not parse back: %v", expr, out, err)
			continue
		}
		if !cfSameRational(t, back, in) {
			t.Errorf("FactorString(%q) = %q has value %v, want %v", expr, out, back, in)
		}
	}

	// The sign is visible: -x^3+2 prints a negative constant factor next to x^3 - 2.
	if out, err := FactorString("-x^3+2", "x"); err != nil || !strings.Contains(out, "x^3 - 2") || !strings.Contains(out, "-") {
		t.Errorf("FactorString(-x^3+2) = %q, %v: want a product carrying the sign next to x^3 - 2", out, err)
	}
}
