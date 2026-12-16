package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-kqm3. This is the transcendental-parameter twin of the a69e swell in
// special_polynomial_numberfield_gcd_test.go.
//
//	int((1-x^2)/((1+2*a*x+x^2)*sqrt(1+2*a*x+2*b*x^2+2*a*x^3+x^4)), x)   never returned
//
// The route is
//
//	algebraic.integrateQuadraticPolynomial -> RischDEGeneralFromRF -> RischDEGeneral
//	  -> ...WithPredictedDenominator -> RischDERationalWithField
//	    -> WeakNormalizerWithField -> SpecialPolynomialWithField
//	      -> PolyGCDModuloField -> PolyGCD                  <- grinds forever
//
// SpecialPolynomialWithField wants one bit of information, deg gcd(p, Dp) > 0, and the answer is
// no: p is squarefree, D is the base derivation D(x)=1, so the gcd is a unit. PolyGCDModuloField
// falls straight through to PolyGCD when the field carries no ALGEBRAIC constant, and here the
// coefficients involve the transcendental PARAMETERS a and b instead. PolyGCD is the monic
// Euclidean algorithm, which removes no content, so over K = Q(a, b) the remainder sequence
// compounds:
//
//	deg x  |  monomials in (a,b)  |  coefficient bits
//	   6   |          4           |          11
//	   5   |          4           |          17
//	   4   |          5           |          27
//	   3   |         15           |         133
//	   2   |        280           |       9,679
//	   1   |      8,669           |   1,813,309
//
// It reaches the degree-1 remainder in about 40 seconds and never returns. A subresultant PRS
// answers the same question in tens of milliseconds, which is what PolyGCD now dispatches to when
// a coefficient is a non-constant rational function.

// kqm3Param builds the coefficient c0 + c1*a + c2*b + c3*a^2 + c4*a*b over Q(a, b).
func kqm3Param(c0, c1, c2, c3, c4 int64) *RationalFunc {
	num := NewPolyConst(big.NewRat(c0, 1))
	add := func(coeff int64, vars ...string) {
		if coeff == 0 {
			return
		}
		term := NewPolyConst(big.NewRat(coeff, 1))
		for _, v := range vars {
			term = term.Mul(NewPolyVar(v))
		}
		num = num.Add(term)
	}
	add(c1, "a")
	add(c2, "b")
	add(c3, "a", "a")
	add(c4, "a", "b")
	return NewRationalFunc(num, NewPolyConst(big.NewRat(1, 1)))
}

// kqm3Operand rebuilds the degree-6 p that SpecialPolynomialWithField was handed:
//
//	p = (1 + 2*a*x + x^2) * (1 + 2*a*x + 2*b*x^2 + 2*a*x^3 + x^4)
//	  = x^6 + 4a*x^5 + (4a^2+2b+1)*x^4 + (4b+4)a*x^3 + (4a^2+2b+1)*x^2 + 4a*x + 1
func kqm3Operand() *PolyOverField {
	//                                    const  a   b   a^2  a*b
	coeffs := map[int][5]int64{
		6: {1, 0, 0, 0, 0},
		5: {0, 4, 0, 0, 0},
		4: {1, 0, 2, 4, 0},
		3: {0, 4, 0, 0, 4},
		2: {1, 0, 2, 4, 0},
		1: {0, 4, 0, 0, 0},
		0: {1, 0, 0, 0, 0},
	}
	c := coeffs[0]
	p := NewPolyOverFieldConst(kqm3Param(c[0], c[1], c[2], c[3], c[4]))
	for d, c := range coeffs {
		if d == 0 {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("x", kqm3Param(c[0], c[1], c[2], c[3], c[4]), d))
	}
	return p
}

// TestKQM3_ParametricGCDTerminatesOnTheHangingOperands is the reproduction AND the fix's target.
// Before the fix this never returned; after it, it settles in tens of milliseconds. The 60s bound
// leaves three orders of magnitude of headroom, so it discriminates "fixed" from "swelling" rather
// than measuring machine speed.
func TestKQM3_ParametricGCDTerminatesOnTheHangingOperands(t *testing.T) {
	p := kqm3Operand()
	if p.Degree() != 6 {
		t.Fatalf("operand degree = %d, want 6", p.Degree())
	}
	if !polyOverFieldHasParametricCoefficients(p) {
		t.Fatal("operand no longer carries symbolic parameters; reproduction is stale")
	}
	Dp, err := p.Differentiate()
	if err != nil {
		t.Fatalf("Differentiate: %v", err)
	}
	if Dp.Degree() != 5 {
		t.Fatalf("derivative degree = %d, want 5", Dp.Degree())
	}

	type res struct {
		g   *PolyOverField
		err error
	}
	ch := make(chan res, 1)
	go func() {
		g, err := PolyGCD(p, Dp)
		ch <- res{g, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("PolyGCD: %v", r.err)
		}
		if r.g == nil {
			t.Fatal("PolyGCD returned nil")
		}
		// p is squarefree over Q(a, b) -- its two factors are coprime for generic a, b -- so the
		// gcd with p' is a unit. This is the verdict SpecialPolynomialWithField consumes.
		if r.g.Degree() != 0 {
			t.Fatalf("gcd(p, p') degree = %d, want 0 (gcd = %s)", r.g.Degree(), r.g)
		}
	case <-time.After(loadbudget.Scale(60 * time.Second)):
		t.Fatal("PolyGCD did not finish in 60s on the degree-6/5 operands over Q(a, b): the swell is back")
	}
}

// TestKQM3_SpecialPolynomialVerdictOnTheHangingOperands checks the consumer, not just the
// primitive. Under the base derivation D(x)=1 a squarefree p has gcd(p, Dp) = 1, so the correct
// verdict is "not special"; before the fix this call never returned one.
func TestKQM3_SpecialPolynomialVerdictOnTheHangingOperands(t *testing.T) {
	p := kqm3Operand()
	D := CreateBaseDiffOperator("x")

	type res struct {
		special bool
		err     error
	}
	ch := make(chan res, 1)
	go func() {
		s, err := SpecialPolynomialWithField(p, D, nil)
		ch <- res{s, err}
	}()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("SpecialPolynomialWithField: %v", r.err)
		}
		if r.special {
			t.Fatal("p reported special under the base derivation D(x)=1; a squarefree p is normal there")
		}
	case <-time.After(loadbudget.Scale(60 * time.Second)):
		t.Fatal("SpecialPolynomialWithField did not finish in 60s: the swell is back")
	}
}

// TestKQM3_ParametricGCDFamily covers the general family rather than the single reported operand:
// other palindromic radicands, different parameter counts, coefficients with real denominators,
// and -- crucially -- cases whose gcd is NOT 1, so the test cannot be satisfied by a route that
// always answers "coprime".
func TestKQM3_ParametricGCDFamily(t *testing.T) {
	pv := func(s string) *PolyOverField {
		p, err := BuildPolyOverField(mustParseExpr(t, s), "x")
		if err != nil {
			t.Fatalf("BuildPolyOverField(%q): %v", s, err)
		}
		return p
	}

	cases := []struct {
		name      string
		a, b      string
		wantDeg   int
		wantExact string // "" = check degree only
	}{
		{
			// The reported shape with the parameters carried symbolically.
			name:    "reported_palindromic_sextic_and_derivative",
			a:       "x^6 + 4*a*x^5 + (4*a^2+2*b+1)*x^4 + (4*b+4)*a*x^3 + (4*a^2+2*b+1)*x^2 + 4*a*x + 1",
			b:       "6*x^5 + 20*a*x^4 + (16*a^2+8*b+4)*x^3 + (12*b+12)*a*x^2 + (8*a^2+4*b+2)*x + 4*a",
			wantDeg: 0,
		},
		{
			// Same family, different palindromic quartic: the plain radicand and its derivative.
			name:    "palindromic_quartic_and_derivative",
			a:       "x^4 + 2*a*x^3 + 2*b*x^2 + 2*a*x + 1",
			b:       "4*x^3 + 6*a*x^2 + 4*b*x + 2*a",
			wantDeg: 0,
		},
		{
			// One parameter only, still a rational function field.
			name:    "single_parameter_squarefree",
			a:       "x^5 + a*x^3 + x + 1",
			b:       "5*x^4 + 3*a*x^2 + 1",
			wantDeg: 0,
		},
		{
			// Three parameters, to show the dispatch is not tied to arity two.
			name:    "three_parameters_squarefree",
			a:       "x^4 + a*x^3 + b*x^2 + c*x + 1",
			b:       "4*x^3 + 3*a*x^2 + 2*b*x + c",
			wantDeg: 0,
		},
		{
			// NON-TRIVIAL gcd: both inputs share x^2 + a. A route that always returns 1 fails here.
			name:      "shared_parametric_quadratic_factor",
			a:         "(x^2 + a)*(x + b)",
			b:         "(x^2 + a)*(x - b)",
			wantDeg:   2,
			wantExact: "x^2 + a",
		},
		{
			// NON-TRIVIAL gcd with a repeated factor, i.e. a genuinely non-squarefree input:
			// gcd((x+a)^2*(x+b), (x+a)*(x+b)) = (x+a)*(x+b).
			name:    "repeated_parametric_linear_factor",
			a:       "(x + a)^2*(x + b)",
			b:       "(x + a)*(x + b)",
			wantDeg: 2,
		},
		{
			// A squarefree p whose gcd with its own derivative must still be 1 even though p has a
			// repeated-looking parametric shape.
			name:    "parametric_biquadratic_squarefree",
			a:       "x^4 + 2*a*x^2 + b",
			b:       "4*x^3 + 4*a*x",
			wantDeg: 0,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			a, b := pv(tc.a), pv(tc.b)
			if !polyOverFieldHasParametricCoefficients(a) && !polyOverFieldHasParametricCoefficients(b) {
				t.Fatal("case carries no symbolic parameter, so it does not exercise the parametric route")
			}

			type res struct {
				g   *PolyOverField
				err error
			}
			ch := make(chan res, 1)
			go func() {
				g, err := PolyGCD(a, b)
				ch <- res{g, err}
			}()
			select {
			case r := <-ch:
				if r.err != nil {
					t.Fatalf("PolyGCD: %v", r.err)
				}
				if r.g.Degree() != tc.wantDeg {
					t.Fatalf("gcd degree = %d, want %d (gcd = %s)", r.g.Degree(), tc.wantDeg, r.g)
				}
				// A gcd must divide both inputs whatever unit it is spelled with.
				if tc.wantDeg > 0 {
					if !polyOverFieldDivides(a, r.g) {
						t.Fatalf("gcd %s does not divide the first input", r.g)
					}
					if !polyOverFieldDivides(b, r.g) {
						t.Fatalf("gcd %s does not divide the second input", r.g)
					}
				}
				if tc.wantExact != "" {
					want := pv(tc.wantExact)
					if !r.g.Sub(want).IsZero() {
						t.Fatalf("gcd = %s, want %s", r.g, want)
					}
				}
			case <-time.After(loadbudget.Scale(60 * time.Second)):
				t.Fatalf("PolyGCD did not finish in 60s on %s", tc.name)
			}
		})
	}
}

// TestKQM3_ConstantCoefficientGCDUnchanged pins the other side of the dispatch. Inputs with
// ordinary rational coefficients must not take the subresultant route at all, and must keep
// answering exactly as before.
func TestKQM3_ConstantCoefficientGCDUnchanged(t *testing.T) {
	pv := func(s string) *PolyOverField {
		p, err := BuildPolyOverField(mustParseExpr(t, s), "x")
		if err != nil {
			t.Fatalf("BuildPolyOverField(%q): %v", s, err)
		}
		return p
	}

	cases := []struct {
		name    string
		a, b    string
		wantGCD string
	}{
		{"shared_linear_factor", "x^2 - 1", "x^2 + 2*x + 1", "x + 1"},
		{"coprime", "x^2 + 1", "x^2 - 1", "1"},
		{"repeated_root", "x^3 - 3*x + 2", "3*x^2 - 3", "x - 1"},
		{"identical", "x^2 + 3*x + 2", "x^2 + 3*x + 2", "x^2 + 3*x + 2"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			a, b := pv(tc.a), pv(tc.b)
			if polyOverFieldHasParametricCoefficients(a) || polyOverFieldHasParametricCoefficients(b) {
				t.Fatal("case unexpectedly classified as parametric; the dispatch predicate is wrong")
			}
			g, err := PolyGCD(a, b)
			if err != nil {
				t.Fatalf("PolyGCD: %v", err)
			}
			// gcd is defined up to a unit, so compare monic forms.
			gotMonic, err := normalizeGCDForExactDivision(g)
			if err != nil {
				t.Fatalf("normalize got: %v", err)
			}
			wantMonic, err := normalizeGCDForExactDivision(pv(tc.wantGCD))
			if err != nil {
				t.Fatalf("normalize want: %v", err)
			}
			if !gotMonic.Sub(wantMonic).IsZero() {
				t.Fatalf("gcd = %s, want %s", gotMonic, wantMonic)
			}
		})
	}
}

// TestKQM3_SpecialPolynomialStillDetectsSpecialUnderMonomialDerivation guards the contract the
// speedup must not break. The shortcut "a squarefree p is never special" is true only for the base
// derivation; under a monomial derivation a squarefree irreducible CAN be special, and
// SpecialPolynomialWithField must still say so. If the fix had replaced the gcd with that shortcut
// rather than with a faster gcd, this is the test that would catch it.
func TestKQM3_SpecialPolynomialStillDetectsSpecialUnderMonomialDerivation(t *testing.T) {
	// D(t) = t^2 + 1, the hypertangent monomial. p = t^2 + 1 is squarefree and special:
	// D(p) = 2*t*(t^2+1), so gcd(p, Dp) = t^2 + 1, of degree 2.
	D := CreateHypertangentDiffOperator("t", rationalOne)
	tVar := NewPolyOverFieldVar("t")
	tSquaredPlusOne := tVar.Mul(tVar).Add(NewPolyOverFieldConst(rationalOne))

	special, err := SpecialPolynomialWithField(tSquaredPlusOne, D, nil)
	if err != nil {
		t.Fatalf("SpecialPolynomialWithField(t^2+1): %v", err)
	}
	if !special {
		t.Fatal("t^2+1 must be special under the hypertangent derivation D(t)=t^2+1")
	}

	// t - 1 is squarefree and NOT special under the same derivation: D(t-1) = t^2+1, which is
	// coprime to t-1.
	tMinusOne := tVar.Sub(NewPolyOverFieldConst(rationalOne))
	special, err = SpecialPolynomialWithField(tMinusOne, D, nil)
	if err != nil {
		t.Fatalf("SpecialPolynomialWithField(t-1): %v", err)
	}
	if special {
		t.Fatal("t-1 must not be special under the hypertangent derivation")
	}
}
