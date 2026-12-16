package polynomial

// Ferratica-1e4im: RUBI batch 11 (4.1.9 parametric) rows
// {sin^2..4, cos^2..3, sec^1..3}(x)/(a+b*sin(x)+c*sin(x)^2) failed with "ResidueReduce: both
// field and integral-domain subresultant PRS failed ... coefficient-work budget". Their base-case
// denominator (u^2-1)*(a*(1+u^2)^2 + 2*b*u*(1+u^2) + 4*c*u^2) over Q(a,b,c) needs PRS steps of
// 2e6-2e7 term products on the content-normalized pair (0.25-2 s); integrateBaseCase now retries
// once there (residueReduceEscalated) after the pole-root sum declines.

import (
	"errors"
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// e4imPoly builds a polynomial in u1 whose coefficients may have parametric denominators.
func e4imPoly(t *testing.T, s string) *PolyOverField {
	t.Helper()
	expr, errs := parser.Parse(s)
	if len(errs) != 0 {
		t.Fatalf("parse %q: %v", s, errs)
	}
	rf, err := NewFieldBuilder("u1").BuildNormalized(expr)
	if err != nil || rf == nil || polyMVDependsOnVar(rf.Den, "u1") {
		t.Fatalf("%q is not a polynomial in u1: %v %v", s, rf, err)
	}
	return PolyMVToPolyOverField(rf.Num, "u1").Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, rf.Den)))
}

func e4imHasPolynomialCoefficients(p *PolyOverField) bool {
	if p.Const != nil && !p.Const.Den.IsOne() {
		return false
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && !term.Coeff.Den.IsOne() {
			return false
		}
	}
	return true
}

// The sec(x)^2 row's ResidueReduce input (the denominator made monic, the numerator over
// a*((a+c)^2-b^2)): the normalized pair has polynomial coefficients and a/den = kappa*a0/den0.
func TestResidueContentNormalizationScalesExactly1e4im(t *testing.T) {
	den := e4imPoly(t, "u1^6 + (2*b/a)*u1^5 + ((a+4*c)/a)*u1^4 - ((a+4*c)/a)*u1^2 - (2*b/a)*u1 - 1")
	num := e4imPoly(t, "((2*c*a - 2*b^2 + 2*c^2)*u1^4 - 4*c*b*u1^3 + 4*c*b*u1 - 2*c*a + 2*b^2 - 2*c^2)/(a^3 + 2*c*a^2 + (c^2 - b^2)*a)")
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"u1": NewRationalOne()}}

	a0, den0, kappa, ok := residueContentNormalization(num, den, D, nil)
	if !ok {
		t.Fatal("the parametric content was not normalized")
	}
	if !e4imHasPolynomialCoefficients(a0) || !e4imHasPolynomialCoefficients(den0) {
		t.Fatalf("normalized pair keeps coefficient denominators: a0=%v den0=%v", a0, den0)
	}
	// a/den = kappa * a0/den0  <=>  a*den0 = kappa*a0*den.
	if diff := num.Mul(den0).Sub(a0.Mul(den).Mul(NewPolyOverFieldConst(kappa))); !diff.IsZero() {
		t.Fatalf("a*den0 - kappa*a0*den = %v, want 0 (kappa = %v)", diff, kappa)
	}
}

// The normalization divides only by contents made of free parameters.
func TestResidueContentNormalizationRequiresFreeParameters1e4im(t *testing.T) {
	plainD := &DiffOperator{VarDeriv: map[string]*RationalFunc{"u1": NewRationalOne()}}
	for _, tc := range []struct {
		name     string
		num, den string
		D        *DiffOperator
		field    *DifferentialField
	}{
		{
			name: "content with a nonzero derivative",
			num:  "x*u1 + x", den: "u1^2 + 1",
			D: &DiffOperator{VarDeriv: map[string]*RationalFunc{"u1": NewRationalOne(), "x": NewRationalOne()}},
		},
		{
			name: "content in an algebraic constant generator",
			num:  "w*u1 + w", den: "u1^2 + 1",
			D:     plainD,
			field: &DifferentialField{BaseVar: "u1", ConstField: &ConstantFieldSpec{ConstVar: "w"}},
		},
		{
			name: "content in a tower extension variable",
			num:  "t1*u1 + t1", den: "u1^2 + 1",
			D:     plainD,
			field: &DifferentialField{BaseVar: "x", Extensions: []*Extension{{Var: "t1"}}},
		},
		{
			name: "primitive pair",
			num:  "a*u1 + b", den: "u1^2 + c",
			D: plainD,
		},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			num, den := e4imPoly(t, tc.num), e4imPoly(t, tc.den)
			a0, den0, kappa, ok := residueContentNormalization(num, den, tc.D, tc.field)
			if ok || a0 != num || den0 != den || !kappa.IsOne() {
				t.Fatalf("normalized=%v kappa=%v, want the pair returned unchanged", ok, kappa)
			}
		})
	}
}

// Σ_{w-3=0} w*log(t-w), scaled by kappa = 2, is Σ_{z: z/2-3=0} z*log(t-z/2): residue 6, argument t-3.
func TestScaleResidueLogPartsRescalesTheResidueVariable1e4im(t *testing.T) {
	coeff := parsePolyOverField(t, "w - 3", "w")
	arg := parsePolyOverField(t, "u1 - w", "u1")
	parts := []LogPart{{CoeffPoly: coeff, ArgPoly: arg}}
	kappa := NewRationalConst(big.NewRat(2, 1))

	scaled, err := scaleResidueLogParts(parts, kappa)
	if err != nil {
		t.Fatal(err)
	}
	q := normalizePolyOverFieldInput(scaled[0].CoeffPoly)
	if q.Degree() != 1 {
		t.Fatalf("residue polynomial %v, want degree 1", q)
	}
	root := q.Const.Neg().Div(q.LeadingCoeff())
	if !root.Sub(NewRationalConst(big.NewRat(6, 1))).IsZero() {
		t.Fatalf("residue %v, want 6", root)
	}
	argAtRoot := substituteVarInPolyOverFieldCoeffs(scaled[0].ArgPoly, q.Var, root)
	if diff := argAtRoot.Sub(parsePolyOverField(t, "u1 - 3", "u1")); !diff.IsZero() {
		t.Fatalf("log argument at the residue = %v, want u1 - 3", argAtRoot)
	}
	if scaled[0].RootCoeffPoly != nil {
		t.Fatalf("rescaled part carries RootCoeffPoly %v; it must be an ordinary root sum", scaled[0].RootCoeffPoly)
	}
	if parts[0].CoeffPoly != coeff || parts[0].ArgPoly != arg {
		t.Fatal("scaleResidueLogParts modified its input")
	}
	// The rescale once set Var on the shared canonical zero, and a later integration in another
	// variable then panicked with "incompatible field variables".
	if z := NewPolyOverFieldZero(); z.Var != "" || z.Head != nil {
		t.Fatalf("the shared zero polynomial was mutated: Var=%q", z.Var)
	}
	if _, err := scaleResidueLogParts([]LogPart{{CoeffPoly: coeff, ArgPoly: arg, IsArctan: true}}, kappa); err == nil {
		t.Fatal("an arctan part was rescaled")
	}
}

// Only a work-budget overrun is retried; any other failure is returned as it is.
func TestResidueReduceEscalatedPassesThroughOtherFailures1e4im(t *testing.T) {
	num := parsePolyOverField(t, "1", "u1")
	den := parsePolyOverField(t, "u1^2 + 1", "u1")
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"u1": NewRationalOne()}}
	other := errors.New("subresultant (integral domain): leading coefficient has non-trivial denominator")
	parts, _, err := residueReduceEscalated(num, den, D, nil, other, nil)
	if err != other || parts != nil {
		t.Fatalf("got parts=%v err=%v, want the original failure unchanged", parts, err)
	}
}

// End to end: each row integrates, and the rendered answer (rational part plus root sums over
// Q(a,b,c)) matches the integrand at complex samples of both signs; the same answer scaled by
// 101/100 does not (negative control).
func TestTrigTrinomialBatch11RowsIntegrate1e4im(t *testing.T) {
	rows := []struct {
		integrand string
		slow      bool
	}{
		// sec(x)^2 needs the content normalization: unnormalized, its PRS took 4m47s.
		{"sec(x)^2/(a+b*sin(x)+c*sin(x)^2)", false},
		{"tan(x)/(a+b*sin(x)+c*sin(x)^2)", false},
		// The rest of RUBI 4.1.9 batch 11's failing rows and the family around them.
		{"sin(x)^4/(a+b*sin(x)+c*sin(x)^2)", true},
		{"sin(x)^3/(a+b*sin(x)+c*sin(x)^2)", true},
		{"sin(x)^2/(a+b*sin(x)+c*sin(x)^2)", true},
		{"cos(x)^4/(a+b*sin(x)+c*sin(x)^2)", true},
		{"cos(x)^3/(a+b*sin(x)+c*sin(x)^2)", true},
		{"cos(x)^2/(a+b*sin(x)+c*sin(x)^2)", true},
		{"sec(x)/(a+b*sin(x)+c*sin(x)^2)", true},
		{"sec(x)^3/(a+b*sin(x)+c*sin(x)^2)", true},
		{"sec(x)^4/(a+b*sin(x)+c*sin(x)^2)", true},
	}
	slowOK := os.Getenv("BL_SLOW_TESTS") == "1"
	for _, row := range rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			if row.slow && !slowOK {
				t.Skip("set BL_SLOW_TESTS=1 for the whole family")
			}
			got, err := IntegrateStringWithParams(row.integrand, "x", []string{"a", "b", "c"})
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.integrand, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", row.integrand, got)
			}
			if v := verifyRenderedAnswerNumeric(row.integrand, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %.400s", row.integrand, v, got)
			}
			if v := verifyRenderedAnswerNumeric(row.integrand, "(101/100)*("+got+")", "x"); v == renderedMatch {
				t.Fatalf("%q: the verifier accepted the answer scaled by 101/100", row.integrand)
			}
		})
	}
}
