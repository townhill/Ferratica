package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-qt94p: the residue criterion recomputed at the actual values of logarithms of
// positive rationals (residue_criterion_log_constants.go).
func TestLogConstantResidueWitnessShippedqt94p(t *testing.T) {
	proof := []string{"Theorem 5.6.1(ii)", "coprime base", "Hermite-Lindemann"}
	requireProvedVerdict(t, []gapVerdictCase{
		{"1/((x+1)*(log(x)+log(2))*(log(x)+log(3)))", proof, "the reported case: residue x/((x+1)*(log 3 - log 2))"},
		{"1/((x+1)*(log(x)+log(3))*(log(x)+log(2)))", proof, "factors swapped"},
		{"1/((x+1)*(log(x)^2+(log(2)+log(3))*log(x)+log(2)*log(3)))", proof, "denominator expanded"},
		{"1/((x+1)*(log(x)+log(3/2))*(log(x)+log(5)))", proof, "a rational argument: three logarithms in the base"},
		{"1/((x+1)*(log(x)+log(2))*(log(x)+log(3))*(log(x)+log(5)))", proof, "three poles: a product of differences"},
		// One constant, which is transcendental: the proof for an indeterminate stands and there is no witness.
		{"1/((x+1)*(log(x)+log(2)))+1/((x+1)*(log(x)-log(2)))", []string{"Theorem 5.6.1(ii)"}, "poles at -log 2 and log 2"},
	})
}

// No witness: a repeated pole at the values (the constants written two ways), a negative argument
// (Log(-2) = log 2 + i*pi), and elementary integrands keep their answers.
func TestLogConstantResidueWitnessDeclinesqt94p(t *testing.T) {
	for _, tc := range []struct{ integrand, note string }{
		{"1/((x+1)*(log(x)+log(6))*(log(x)+log(2)+log(3)))", "log 6 = log 2 + log 3: a double pole at the values"},
		{"1/((x+1)*(log(x)+log(-2))*(log(x)+log(3)))", "a logarithm of a negative number"},
	} {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s (%s): %v", tc.integrand, tc.note, err)
			continue
		}
		if got == nonElementaryText {
			t.Errorf("%s (%s): got the proved verdict; the witness must decline", tc.integrand, tc.note)
		}
	}
	for _, tc := range []struct{ integrand, want string }{
		{"1/(x*(log(x)+log(2))*(log(x)+log(3)))", "log(log(3) + log(x))"},
		{"1/(x*(log(x)+log(2)))", "log("},
	} {
		got, err := IntegrateString(tc.integrand, "x")
		if err != nil {
			t.Errorf("%s: %v", tc.integrand, err)
			continue
		}
		if !strings.Contains(got, tc.want) || got == nonElementaryText {
			t.Errorf("%s: got %q, want an answer containing %q", tc.integrand, got, tc.want)
		}
	}
}

// log 4 = 2*log 2 is one constant c for the builder, so the double pole is read as one and the proof needs no witness: after
// Hermite reduction 1/((x+1)*(log(x)+2*c)^2) has the residue x/(x+1)^2, and c is transcendental (Lindemann), so that the
// proof for an indeterminate c stands (Ferratica-s180n).
func TestDoublePoleAtOneLogConstantIsProvedWithoutWitness(t *testing.T) {
	for _, integrand := range []string{
		"1/((x+1)*(log(x)+log(4))*(log(x)+2*log(2)))",
		"1/((x+1)*(log(x)+log(4))^2)",
		"1/((x+1)*(log(x)+log(2))^2)",
	} {
		outcome, err := IntegrateExpr(integrand, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil || outcome == nil || outcome.Status != IntegrationStatusNonElementary || outcome.Certificate == nil {
			t.Errorf("%s: got %+v, %v; want a proof", integrand, outcome, err)
			continue
		}
		if reason := outcome.Certificate.Reason; !strings.Contains(reason, "Theorem 5.6.1(ii)") || strings.Contains(reason, "coprime base") {
			t.Errorf("%s: the reason is %q, want the residue criterion without a witness", integrand, reason)
		}
	}
	// The same shape with an elementary integral keeps its answer.
	got, err := IntegrateString("1/(x*(log(x)+log(4))*(log(x)+2*log(2)))", "x")
	if err != nil || got == nonElementaryText || !strings.Contains(got, "log(") {
		t.Errorf("1/(x*(log(x)+log(4))^2): got %q, %v", got, err)
	}
}

func TestCoprimeBaseqt94p(t *testing.T) {
	for _, tc := range []struct {
		in   []int64
		want []int64
	}{
		{[]int64{4, 2}, []int64{2}},
		{[]int64{6, 2, 3}, []int64{2, 3}},
		{[]int64{12, 18}, []int64{2, 3}},
		{[]int64{3, 2, 5, 1}, []int64{2, 3, 5}},
		{[]int64{30, 42}, []int64{5, 6, 7}},
	} {
		var ns []*big.Int
		for _, n := range tc.in {
			ns = append(ns, big.NewInt(n))
		}
		got := coprimeBase(ns)
		if len(got) != len(tc.want) {
			t.Errorf("%v: got %v, want %v", tc.in, got, tc.want)
			continue
		}
		for i := range got {
			if got[i].Int64() != tc.want[i] {
				t.Errorf("%v: got %v, want %v", tc.in, got, tc.want)
				break
			}
		}
	}
}

// Nonvanishing at the values Log b_j: numbers, one logarithm, affine forms and products of such
// are decided; a nonlinear irreducible polynomial in two logarithms is not (Schanuel).
func TestPrimeLogPolynomialNonzeroqt94p(t *testing.T) {
	poly := func(text string) *PolyMV {
		t.Helper()
		p, err := parseStandalonePolyMV(text, "a")
		if err != nil {
			t.Fatalf("parse %q: %v", text, err)
		}
		return p
	}
	lv := &primeLogValues{vars: map[string]bool{"a": true, "b": true, "c": true}}
	for _, tc := range []struct {
		p    string
		want bool
	}{
		{"3", true},
		{"a^2 - 2", true},
		{"a - b", true},
		{"a - b + 1", true},
		{"(a - b)^2", true},
		{"(a - b)*(a + 2*b - 1)", true},
		{"(a - b - c)^2", true},
		{"a*b - 1", false},
		{"a^2 + b^2 - 1", false},
		{"x*(a - b) + a*b - 1", true},
		{"x*(a*b - 1)", false},
	} {
		if got := provablyNonzeroAtLogValues(poly(tc.p), lv); got != tc.want {
			t.Errorf("%s: got %v, want %v", tc.p, got, tc.want)
		}
	}
	// The affine candidates supply factors the decompositions do not split.
	withForms := newPrimeLogValues(lv.vars, map[string]*PolyMV{"c1": poly("a"), "c2": poly("b"), "c3": poly("c")})
	cubic := poly("(a - b)*(a - c)*(b - c)")
	if !provablyNonzeroAtLogValues(cubic, withForms) {
		t.Error("(a - b)(a - c)(b - c): the pairwise differences must divide it out")
	}
}

// The registry records the argument of each Log r constant the builder makes.
func TestLogOfRationalRecordedqt94p(t *testing.T) {
	reg := NewParameterRegistry()
	reg.noteLogOfRational("c1", big.NewRat(3, 2))
	if _, ok := reg.logOfRationalArg("c1"); ok {
		t.Error("a name that is not a builder constant must not be recorded")
	}
	reg.noteBuilderConstant("c1")
	reg.noteLogOfRational("c1", big.NewRat(3, 2))
	if r, ok := reg.logOfRationalArg("c1"); !ok || r.Cmp(big.NewRat(3, 2)) != 0 {
		t.Errorf("c1: got %v, %v; want 3/2", r, ok)
	}
}
