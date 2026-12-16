package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestBuildLLLRecombinationLattice_BasicShape(t *testing.T) {
	u := polyIntFromIntsForLLL(2, 1) // x + 2
	modulus := big.NewInt(25)

	basis, err := buildLLLRecombinationLattice(u, modulus, 3)
	if err != nil {
		t.Fatalf("buildLLLRecombinationLattice returned error: %v", err)
	}
	if len(basis) != 3 {
		t.Fatalf("expected 3 basis rows, got %d", len(basis))
	}
	for i := range basis {
		if len(basis[i]) != 3 {
			t.Fatalf("expected row length 3, got %d at row %d", len(basis[i]), i)
		}
	}

	// Row order: u, x*u, p^k.
	want0 := []int64{2, 1, 0}
	want1 := []int64{0, 2, 1}
	want2 := []int64{25, 0, 0}
	assertIntRowEquals(t, basis[0], want0)
	assertIntRowEquals(t, basis[1], want1)
	assertIntRowEquals(t, basis[2], want2)
}

func TestTryRecombineByLLL_FindsFactor(t *testing.T) {
	// remaining = (x^2+1)(x^2+3)
	f1 := polyIntFromIntsForLLL(1, 0, 1)
	f2 := polyIntFromIntsForLLL(3, 0, 1)
	remaining := mulPolyInt(f1, f2)
	lifted := []*PolyInt{f1, f2}
	modulus := big.NewInt(169) // 13^2
	maxCoeffBound := new(big.Int).Mul(landauBound(remaining), big.NewInt(2))

	cand, quotient, ok := tryRecombineByLLL(remaining, lifted, modulus, maxCoeffBound, NoOpTracer{})
	if !ok {
		t.Fatalf("expected LLL recombination to find a candidate factor")
	}
	if cand == nil || cand.Degree() <= 0 || cand.Degree() >= remaining.Degree() {
		t.Fatalf("invalid candidate factor: %v", cand)
	}
	if quotient == nil || quotient.Degree() <= 0 || quotient.Degree() >= remaining.Degree() {
		t.Fatalf("invalid quotient: %v", quotient)
	}
	prod := mulPolyInt(cand, quotient)
	if !polyIntEqual(prod, remaining) {
		t.Fatalf("candidate*quotient does not reconstruct remaining polynomial")
	}
}

func TestShortVectorCandidateForDimensionReportsBoundedLLLMetrics(t *testing.T) {
	u := polyIntFromIntsForLLL(2, 1) // x + 2
	modulus := big.NewInt(25)

	cand, report, ok := shortVectorCandidateForDimensionWithReducer(u, modulus, 3, boundedExactIntLLLReducer{maxBits: lllRecombinationMaxBits})
	if !ok || cand == nil {
		t.Fatalf("expected a candidate, got ok=%v report=%+v", ok, report)
	}
	if report.Status != "candidate" {
		t.Fatalf("status=%q want candidate (report=%+v)", report.Status, report)
	}
	if report.Reduction.Reducer != "bounded_exact" {
		t.Fatalf("reducer=%q want bounded_exact", report.Reduction.Reducer)
	}
	if report.LatticeDimension != 3 || report.LatticeColumns != 3 {
		t.Fatalf("unexpected lattice shape: %+v", report)
	}
	if report.Reduction.InputMaxBits == 0 {
		t.Fatalf("expected input bit metrics, got %+v", report)
	}
}

func TestShortVectorCandidateForDimensionReportsLLLGuard(t *testing.T) {
	u := &PolyInt{Coeffs: []*big.Int{
		new(big.Int).Lsh(big.NewInt(1), 50),
		big.NewInt(1),
	}}
	modulus := big.NewInt(1)

	_, report, ok := shortVectorCandidateForDimensionWithReducer(u, modulus, 3, boundedExactIntLLLReducer{maxBits: 30})
	if ok {
		t.Fatalf("expected bounded reducer to decline, got report=%+v", report)
	}
	if report.Status != "reduction_error" || !report.Reduction.GuardTripped {
		t.Fatalf("expected guard-tripped reduction_error, got %+v", report)
	}
	if !strings.Contains(report.Error, "gram-schmidt coefficient exceeded") {
		t.Fatalf("expected gram-schmidt guard error, got %+v", report)
	}
}

func TestShortVectorCandidateForDimensionTraceIncludesMetrics(t *testing.T) {
	u := polyIntFromIntsForLLL(2, 1) // x + 2
	tracer := &lllMetricCaptureTracer{}

	shortVectorCandidateForDimensionWithTracer(u, big.NewInt(25), 3, tracer)

	joined := strings.Join(tracer.progress, "\n")
	for _, want := range []string{
		"LLL recombination",
		"reducer=bounded_exact",
		"rows=3",
		"cols=3",
		"input_max_bits=",
		"status=candidate",
	} {
		if !strings.Contains(joined, want) {
			t.Fatalf("trace missing %q:\n%s", want, joined)
		}
	}
}

type lllMetricCaptureTracer struct {
	progress []string
}

func (t *lllMetricCaptureTracer) AddStep(title, description, formula string) {}
func (t *lllMetricCaptureTracer) PushSection(title string)                   {}
func (t *lllMetricCaptureTracer) PopSection()                                {}
func (t *lllMetricCaptureTracer) SetIntegrationVar(v string)                 {}
func (t *lllMetricCaptureTracer) GetIntegrationVar() string                  { return "x" }
func (t *lllMetricCaptureTracer) Progress(message string) {
	t.progress = append(t.progress, message)
}

func polyIntFromIntsForLLL(coeffs ...int64) *PolyInt {
	out := make([]*big.Int, len(coeffs))
	for i := range coeffs {
		out[i] = big.NewInt(coeffs[i])
	}
	return &PolyInt{Coeffs: out}
}

func polyIntEqual(a, b *PolyInt) bool {
	if a == nil || b == nil {
		return a == b
	}
	na := normalizePrimitivePolyInt(polyIntFromCoeffVector(a.Coeffs))
	nb := normalizePrimitivePolyInt(polyIntFromCoeffVector(b.Coeffs))
	if na == nil || nb == nil {
		return na == nb
	}
	if len(na.Coeffs) != len(nb.Coeffs) {
		return false
	}
	for i := range na.Coeffs {
		if na.Coeffs[i].Cmp(nb.Coeffs[i]) != 0 {
			return false
		}
	}
	return true
}

func assertIntRowEquals(t *testing.T, got []*big.Int, want []int64) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("row length mismatch: got=%d want=%d", len(got), len(want))
	}
	for i := range want {
		if got[i].Cmp(big.NewInt(want[i])) != 0 {
			t.Fatalf("row[%d]=%s want=%d", i, got[i].String(), want[i])
		}
	}
}
