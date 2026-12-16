package polynomial

import (
	"fmt"
	"math/rand"
	"runtime"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
	"ferratica/parser"
)

// Ferratica-90ddx: the point proof of D(f) != 0 over a tower WITHOUT algebraic generators, the
// case s = 0 of the lemma in algebraic_tower_point_proof.go. IsConstantUnderFieldDerivation used to form
// the whole symbolic derivative of f there. On RUBI 3.2.1 line 85 the li fallback asks "is f/D(li u)
// constant?" of residuals of coefficient weight 3,000-6,000 over Q(10 params)(x)(theta)(t), 3-40 s per
// question, 147 of the row's 157 s.

type transcendentalStep90ddx struct {
	kind string // "log": name = log(arg); "exp": name = exp(arg); "primitive": D(name) = arg
	arg  string
	name string
}

func transcendentalTower90ddx(t *testing.T, steps ...transcendentalStep90ddx) *DifferentialField {
	t.Helper()
	field := NewDifferentialField("x")
	for _, s := range steps {
		var err error
		arg := mustParseRational(t, s.arg)
		switch s.kind {
		case "log":
			err = field.AddLogExtension(arg, s.name)
		case "exp":
			err = field.AddExpExtension(arg, s.name)
		default:
			err = field.AddPrimitiveExtension(arg, s.name)
		}
		if err != nil {
			t.Fatalf("adding %+v: %v", s, err)
		}
	}
	field.SyncDerivationFromExtensions()
	if fieldHasAlgebraicExtension(field) {
		t.Fatal("the test tower must have no algebraic generator")
	}
	return field
}

type transcendentalCase90ddx struct {
	name        string
	field       func(*testing.T) *DifferentialField
	constants   []string // zero derivative, some only after the chain rule cancels
	nonconstant []string // D(f) != 0, and the point proof must find it
}

var transcendentalCases90ddx = []transcendentalCase90ddx{
	{
		// D(t3) = 2/x and D(s) = 2*x, so t3 - 2*t1 and s - x^2 are constants that are not visibly ones: the
		// point proof must never call them nonconstant. The field rightly refuses such dependent primitives
		// (AddPrimitiveExtension), so the two derivatives are set on the derivation by hand; the point proof
		// and the plain test read nothing else.
		name: "logarithms with a hidden constant",
		field: func(t *testing.T) *DifferentialField {
			field := transcendentalTower90ddx(t,
				transcendentalStep90ddx{kind: "log", arg: "x", name: "t1"},
				transcendentalStep90ddx{kind: "log", arg: "x + 1", name: "t2"},
			)
			field.DerivOp.VarDeriv["t3"] = mustParseRational(t, "2/x")
			field.DerivOp.VarDeriv["s"] = mustParseRational(t, "2*x")
			return field
		},
		constants: []string{
			"7", "a", "a/b", "(a*x + a)/(x + 1)", "t3 - 2*t1", "a*(t3 - 2*t1)^2", "(t3 - 2*t1 + 1)/(t3 - 2*t1 - 1)",
			"s - x^2", "(s - x^2)*(t3 - 2*t1)",
		},
		nonconstant: []string{
			"x", "t1", "t2", "t1/t2", "t1 - t2", "t3 - t1", "(t3 - 2*t1)/x", "s", "s - x",
			// The shape of the li fallback's questions on the row: 1/((f+g*x)^2*(A+B*t)^2) over D(li(u)).
			"1/((f + g*x)^2*(A + B*t1)^2)", "t1/((f + g*x)^2*(A + B*t1)^2)",
		},
	},
	{
		name: "exponential over a logarithm",
		field: func(t *testing.T) *DifferentialField {
			return transcendentalTower90ddx(t,
				transcendentalStep90ddx{kind: "log", arg: "(a + b*x)/(c + d*x)", name: "t1"},
				transcendentalStep90ddx{kind: "exp", arg: "x^2", name: "th"},
			)
		},
		constants:   []string{"3", "n", "(b*c - a*d)/(c*d)", "th/th"},
		nonconstant: []string{"th", "t1*th", "th/(x*t1)", "(A + B*t1)*th", "n*t1 + th", "(c + d*x)*t1/((a + b*x)*th)"},
	},
	{
		// A parameter enters the derivative of a generator: it must get a value at the point too. (Not "t":
		// mustParseRational reads t as its polynomial variable.)
		name: "parameter in a derivative",
		field: func(t *testing.T) *DifferentialField {
			return transcendentalTower90ddx(t, transcendentalStep90ddx{kind: "primitive", arg: "n*(b*c - a*d)/((a + b*x)*(c + d*x))", name: "L"})
		},
		constants:   []string{"n", "A/B", "(A + B*n)/(A - B*n)"},
		nonconstant: []string{"L", "A + B*L", "1/(A + B*L)^2", "x/(A + B*L)", "1/((f + g*x)^2*(A + B*L)^2)"},
	},
}

// parseNonzero90ddx is mustParseRational for random sums, which can cancel to 0: ok is false for zero.
func parseNonzero90ddx(t *testing.T, text string) (*RationalFunc, bool) {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 {
		t.Fatalf("parse %q failed: %v", text, errs)
	}
	poly, err := BuildPolyOverField(parsed, "t")
	if err != nil {
		t.Fatalf("BuildPolyOverField(%q) failed: %v", text, err)
	}
	if poly.IsZero() {
		return nil, false
	}
	if poly.Const == nil {
		t.Fatalf("expression %q is not a rational function", text)
	}
	return poly.Const, !poly.Const.IsZero()
}

// exactlyConstant90ddx is the plain test the transcendental branch of IsConstantUnderFieldDerivation ran.
func exactlyConstant90ddx(f *RationalFunc, field *DifferentialField) bool {
	return IsConstantWithDerivation(f, field.DerivOp)
}

func TestTranscendentalTowerPointProof90ddx(t *testing.T) {
	for _, tc := range transcendentalCases90ddx {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			for _, text := range tc.constants {
				f := mustParseRational(t, text)
				if provesDerivativeNonzeroOverTranscendentalTower(f, field) {
					t.Errorf("%s is constant in the field, but D != 0 was claimed", text)
				}
				if !exactlyConstant90ddx(f, field) {
					t.Errorf("the exact test calls %s nonconstant: the case is wrong", text)
				}
				if !IsConstantUnderFieldDerivation(f, field) {
					t.Errorf("IsConstantUnderFieldDerivation(%s) = false, want true", text)
				}
			}
			for _, text := range tc.nonconstant {
				f := mustParseRational(t, text)
				if !provesDerivativeNonzeroOverTranscendentalTower(f, field) {
					t.Errorf("D(%s) != 0 was not proved", text)
				}
				if exactlyConstant90ddx(f, field) {
					t.Errorf("the exact test calls %s constant: the case is wrong", text)
				}
				if IsConstantUnderFieldDerivation(f, field) {
					t.Errorf("IsConstantUnderFieldDerivation(%s) = true, want false", text)
				}
			}
		})
	}
}

// Pseudo-random elements of every tower: a claim of the point proof must agree with the exact test, and the
// constants built from constants must never be claimed.
func TestTranscendentalTowerPointProofAgreesWithExactTest90ddx(t *testing.T) {
	const samplesPerTower = 40
	for _, tc := range transcendentalCases90ddx {
		t.Run(tc.name, func(t *testing.T) {
			field := tc.field(t)
			rng := rand.New(rand.NewSource(90))
			atoms := append(append([]string(nil), tc.constants...), tc.nonconstant[:min(4, len(tc.nonconstant))]...)
			pick := func(from []string) string { return fmt.Sprintf("(%s)", from[rng.Intn(len(from))]) }
			claimed := 0
			for i := 0; i < samplesPerTower; i++ {
				text := fmt.Sprintf("%s*%s + %d*%s", pick(atoms), pick(atoms), rng.Intn(7)-3, pick(atoms))
				f, ok := parseNonzero90ddx(t, text)
				if !ok || !provesDerivativeNonzeroOverTranscendentalTower(f, field) {
					continue
				}
				claimed++
				if exactlyConstant90ddx(f, field) {
					t.Fatalf("%s: D != 0 was claimed, the exact test says constant", text)
				}
			}
			if claimed == 0 {
				t.Fatalf("the point proof decided none of %d samples", samplesPerTower)
			}
			for i := 0; i < samplesPerTower; i++ {
				text := fmt.Sprintf("%s*%s + %d*%s", pick(tc.constants), pick(tc.constants), rng.Intn(7)-3, pick(tc.constants))
				if f, ok := parseNonzero90ddx(t, text); ok && provesDerivativeNonzeroOverTranscendentalTower(f, field) {
					t.Fatalf("%s is built from constants, but D != 0 was claimed", text)
				}
			}
		})
	}
}

// A tower with an algebraic generator belongs to provesDerivativeNonzeroOverAlgebraicTower, whose point
// must respect the relations; nil inputs are declined.
func TestTranscendentalTowerPointProofDeclines90ddx(t *testing.T) {
	if provesDerivativeNonzeroOverTranscendentalTower(nil, NewDifferentialField("x")) ||
		provesDerivativeNonzeroOverTranscendentalTower(rationalOne, nil) {
		t.Error("a nil element or field must be declined")
	}
	algebraic := tower8rv3v(t, towerStep8rv3v{name: "y1", relation: "x + 1", degree: 2}, towerStep8rv3v{name: "t2", deriv: "1/(x*y1)"})
	for _, text := range []string{"y1", "t2", "x", "y1^2 - x"} {
		if provesDerivativeNonzeroOverTranscendentalTower(mustParseRational(t, text), algebraic) {
			t.Errorf("%s over an algebraic tower: the transcendental point proof must decline", text)
		}
	}
	constants := tower8rv3v(t, towerStep8rv3v{name: "c", constant: "c^2 - 2"})
	if provesDerivativeNonzeroOverTranscendentalTower(mustParseRational(t, "x*(c^2 - 2)"), constants) {
		t.Error("x*(c^2 - 2) = 0 over Q(sqrt 2): the transcendental point proof must decline a tower with algebraic constants")
	}
}

// End to end: RUBI 3.2.1 lines 84-86 (RUBI: Unintegrable). The ALLOCATION ceiling is what fails without
// the fix, since machine load does not change it. The verdict is the core's residue-criterion proof
// (Bronstein Thm 5.6.1(ii), Ferratica-i4zj5); before that bead these rows printed "Undecided".
type rowCase90ddx struct {
	line      int
	integrand string
	maxGiB    float64
}

var rows90ddx = []rowCase90ddx{
	{line: 84, integrand: "1/((f+g*x)*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", maxGiB: 20},   // 5.0, 8 s; 53, 71 s before
	{line: 85, integrand: "1/((f+g*x)^2*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", maxGiB: 30}, // 8.1, 13 s; 131, 229 s before
	{line: 86, integrand: "1/((f+g*x)^3*(A+B*log(e*((a+b*x)/(c+d*x))^n))^2)", maxGiB: 40}, // 10.1, 15 s; over 183, 400 s before
}

var params90ddx = []string{"A", "B", "a", "b", "c", "d", "e", "f", "g", "n"}

// bound90ddx is a last-resort hang bound, not a speed assertion.
const bound90ddx = 120 * time.Second

func init() {
	for _, row := range rows90ddx {
		BLRegisterSubprocCase(blPolySubprocKey("90ddx", fmt.Sprint(row.line)), func(t *testing.T) { checkRow90ddx(t, row) })
	}
}

func checkRow90ddx(t *testing.T, row rowCase90ddx) {
	t.Helper()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	got, err := IntegrateStringWithParams(row.integrand, "x", params90ddx)
	runtime.ReadMemStats(&after)
	if err != nil {
		t.Fatalf("%s: %v", row.integrand, err)
	}
	gib := float64(after.TotalAlloc-before.TotalAlloc) / (1 << 30)
	t.Logf("RUBI 3.2.1 line %d: %.2f GiB allocated, %q", row.line, gib, got)
	if row.maxGiB > 0 && gib > row.maxGiB {
		t.Fatalf("%s allocated %.1f GiB, above the %.0f GiB ceiling: the special-function fallbacks are forming "+
			"the symbolic derivative to learn that f/D(candidate) is not constant again", row.integrand, gib, row.maxGiB)
	}
	if got != "Non-elementary integral" {
		t.Fatalf("%s: got %q, want the proved verdict (RUBI: Unintegrable; residue criterion, Ferratica-i4zj5)", row.integrand, got)
	}
}

func TestLogQuotientPowerRowsFinish90ddx(t *testing.T) {
	for _, row := range rows90ddx {
		t.Run(fmt.Sprint(row.line), func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("90ddx", fmt.Sprint(row.line)), loadbudget.Scale(bound90ddx))
		})
	}
}

// TestTranscendentalTowerPointProofSparseHighDegree90ddx: the point proof must stay cheap where the plain
// test is cheap, a sparse f of high degree. Evaluating x^30000 at a rational point by 30000 big.Rat
// multiplications ran a gcd of numbers up to 47,000 bits at every step: 15-31 s and 0.7-1.3 GiB per
// case here, where the symbolic derivative of x^30000 takes microseconds (review of PR #417). The bound
// is on bytes allocated, which a loaded machine does not change.
func TestTranscendentalTowerPointProofSparseHighDegree90ddx(t *testing.T) {
	const maxBytes = 64 << 20
	fields := map[string]func(*testing.T) *DifferentialField{
		"Q(x)": func(*testing.T) *DifferentialField { return NewDifferentialField("x") },
		"Q(x)(log x)": func(t *testing.T) *DifferentialField {
			return transcendentalTower90ddx(t, transcendentalStep90ddx{kind: "log", arg: "x", name: "t1"})
		},
	}
	cases := []struct {
		field, f string
		constant bool
	}{
		{"Q(x)", "x^30000", false},
		{"Q(x)", "1/x^30000", false},
		{"Q(x)", "x^30000 + x", false},
		{"Q(x)", "(x^30000 + 1)/(x^29999 - 2)", false},
		{"Q(x)", "a^30000*b^20000", true},
		{"Q(x)(log x)", "x^20000*t1^3", false},
		{"Q(x)(log x)", "t1^25000 + a*x", false},
		{"Q(x)(log x)", "a/(b^30000 + 1)", true},
	}
	for _, c := range cases {
		t.Run(c.field+" "+c.f, func(t *testing.T) {
			field := fields[c.field](t)
			f := mustParseRational(t, c.f)
			var before, after runtime.MemStats
			runtime.ReadMemStats(&before)
			got := IsConstantUnderFieldDerivation(f, field)
			runtime.ReadMemStats(&after)
			if got != c.constant {
				t.Fatalf("IsConstantUnderFieldDerivation(%s) = %v, want %v", c.f, got, c.constant)
			}
			if want := exactlyConstant90ddx(f, field); got != want {
				t.Fatalf("IsConstantUnderFieldDerivation(%s) = %v, the plain test says %v", c.f, got, want)
			}
			if allocated := after.TotalAlloc - before.TotalAlloc; allocated > maxBytes {
				t.Fatalf("IsConstantUnderFieldDerivation(%s) allocated %d MiB, ceiling %d MiB", c.f, allocated>>20, maxBytes>>20)
			}
		})
	}
}
