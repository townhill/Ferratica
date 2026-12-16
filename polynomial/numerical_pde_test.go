package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestHeatBackwardDifference_SourceExample(t *testing.T) {
	f, err := compileNumericFunction1D("sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	res, err := heatBackwardDifference(f, 1, 0.5, 1, 10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if math.Abs(res.H-0.1) > 1e-12 || math.Abs(res.K-0.01) > 1e-12 || math.Abs(res.Lambda-1) > 1e-12 {
		t.Fatalf("unexpected mesh parameters: %#v", res)
	}
	want := []float64{0, 0.00289802, 0.00551236, 0.00758711, 0.00891918, 0.00937818, 0.00891918, 0.00758711, 0.00551236, 0.00289802, 0}
	final := res.W[len(res.W)-1]
	if len(final) != len(want) {
		t.Fatalf("unexpected final row length: got %d want %d", len(final), len(want))
	}
	for i := range want {
		if math.Abs(final[i]-want[i]) > 5e-7 {
			t.Fatalf("final row mismatch at i=%d: got %.8f want %.8f", i, final[i], want[i])
		}
	}
}

func TestHeatForwardDifference_SourceExample(t *testing.T) {
	f, err := compileNumericFunction1D("sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	res, err := heatForwardDifference(f, 1, 0.5, 1, 10, 1000)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if math.Abs(res.H-0.1) > 1e-12 || math.Abs(res.K-0.0005) > 1e-12 || math.Abs(res.Lambda-0.05) > 1e-12 {
		t.Fatalf("unexpected mesh parameters: %#v", res)
	}
	want := []float64{0, 0.00228652, 0.00434922, 0.00598619, 0.00703719, 0.00739934, 0.00703719, 0.00598619, 0.00434922, 0.00228652, 0}
	final := res.W[len(res.W)-1]
	if len(final) != len(want) {
		t.Fatalf("unexpected final row length: got %d want %d", len(final), len(want))
	}
	for i := range want {
		if math.Abs(final[i]-want[i]) > 5e-7 {
			t.Fatalf("final row mismatch at i=%d: got %.8f want %.8f", i, final[i], want[i])
		}
	}
}

func TestHeatForwardString_SourceExample(t *testing.T) {
	out, err := HeatForwardString("sin(pi*x)", "1", "0.5", "1", "10", "1000", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "lambda=0.05") {
		t.Fatalf("unexpected lambda output: %q", out)
	}
	if !strings.Contains(compact, "0.00739934") {
		t.Fatalf("expected source example final value in output: %q", out)
	}
}

func TestHeatForwardDifference_RejectsSmallM(t *testing.T) {
	f, err := compileNumericFunction1D("x", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	_, err = heatForwardDifference(f, 1, 0.5, 1, 1, 10)
	if err == nil || !strings.Contains(err.Error(), "at least 2") {
		t.Fatalf("expected m bound error, got %v", err)
	}
}

func TestHeatBackwardString_SourceExample(t *testing.T) {
	out, err := HeatBackwardString("sin(pi*x)", "1", "0.5", "1", "10", "50", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "lambda=1") {
		t.Fatalf("unexpected lambda output: %q", out)
	}
	if !strings.Contains(compact, "0.00937818") {
		t.Fatalf("expected source example final value in output: %q", out)
	}
}

func TestHeatCrankNicolson_SourceExample(t *testing.T) {
	f, err := compileNumericFunction1D("sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	res, err := heatCrankNicolson(f, 1, 0.5, 1, 10, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if math.Abs(res.H-0.1) > 1e-12 || math.Abs(res.K-0.01) > 1e-12 || math.Abs(res.Lambda-1) > 1e-12 {
		t.Fatalf("unexpected mesh parameters: %#v", res)
	}
	want := []float64{0, 0.00230512, 0.00438461, 0.00603489, 0.00709444, 0.00745954, 0.00709444, 0.00603489, 0.00438461, 0.00230512, 0}
	final := res.W[len(res.W)-1]
	if len(final) != len(want) {
		t.Fatalf("unexpected final row length: got %d want %d", len(final), len(want))
	}
	for i := range want {
		if math.Abs(final[i]-want[i]) > 5e-7 {
			t.Fatalf("final row mismatch at i=%d: got %.8f want %.8f", i, final[i], want[i])
		}
	}
}

func TestHeatCrankNicolsonString_SourceExample(t *testing.T) {
	out, err := HeatCrankNicolsonString("sin(pi*x)", "1", "0.5", "1", "10", "50", 8)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "lambda=1") {
		t.Fatalf("unexpected lambda output: %q", out)
	}
	if !strings.Contains(compact, "0.00745954") {
		t.Fatalf("expected source example final value in output: %q", out)
	}
}

func TestHeatCrankNicolson_RejectsSmallM(t *testing.T) {
	f, err := compileNumericFunction1D("x", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	_, err = heatCrankNicolson(f, 1, 0.5, 1, 2, 10)
	if err == nil || !strings.Contains(err.Error(), "at least 3") {
		t.Fatalf("expected m bound error, got %v", err)
	}
}

func TestWaveEquationFiniteDifference_SourceExample(t *testing.T) {
	f, err := compileNumericFunction1D("sin(pi*x)", "x")
	if err != nil {
		t.Fatalf("compile initial displacement: %v", err)
	}
	g, err := compileNumericFunction1D("0", "x")
	if err != nil {
		t.Fatalf("compile initial velocity: %v", err)
	}
	res, err := waveEquationFiniteDifference(f, g, 1, 1, 2, 10, 20)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if math.Abs(res.H-0.1) > 1e-12 || math.Abs(res.K-0.05) > 1e-12 || math.Abs(res.Lambda-1) > 1e-12 {
		t.Fatalf("unexpected mesh parameters: %#v", res)
	}
	want := []float64{0, 0.3090169944, 0.5877852523, 0.8090169944, 0.9510565163, 1, 0.9510565163, 0.8090169944, 0.5877852523, 0.3090169944, 0}
	final := res.W[len(res.W)-1]
	if len(final) != len(want) {
		t.Fatalf("unexpected final row length: got %d want %d", len(final), len(want))
	}
	for i := range want {
		if math.Abs(final[i]-want[i]) > 5e-10 {
			t.Fatalf("final row mismatch at i=%d: got %.10f want %.10f", i, final[i], want[i])
		}
	}
}

func TestWaveEquationFDString_SourceExample(t *testing.T) {
	out, err := WaveEquationFDString("sin(pi*x)", "0", "1", "1", "2", "10", "20", 10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "lambda=1") {
		t.Fatalf("unexpected lambda output: %q", out)
	}
	if !strings.Contains(compact, "0.3090169944") {
		t.Fatalf("expected source example value in output: %q", out)
	}
}

func TestWaveEquationFiniteDifference_RejectsSmallN(t *testing.T) {
	f, err := compileNumericFunction1D("x", "x")
	if err != nil {
		t.Fatalf("compile initial displacement: %v", err)
	}
	g, err := compileNumericFunction1D("0", "x")
	if err != nil {
		t.Fatalf("compile initial velocity: %v", err)
	}
	_, err = waveEquationFiniteDifference(f, g, 1, 1, 2, 10, 1)
	if err == nil || !strings.Contains(err.Error(), "at least 2") {
		t.Fatalf("expected N bound error, got %v", err)
	}
}

func TestHeatBackwardDifference_RejectsSmallM(t *testing.T) {
	f, err := compileNumericFunction1D("x", "x")
	if err != nil {
		t.Fatalf("compile initial condition: %v", err)
	}
	_, err = heatBackwardDifference(f, 1, 0.5, 1, 2, 10)
	if err == nil || !strings.Contains(err.Error(), "at least 3") {
		t.Fatalf("expected m bound error, got %v", err)
	}
}

func TestFiniteElementPDE_LinearExactSolutionOnSquare(t *testing.T) {
	p, err := compileNumericFunction2D("1", "x", "y")
	if err != nil {
		t.Fatalf("compile p: %v", err)
	}
	q, err := compileNumericFunction2D("1", "x", "y")
	if err != nil {
		t.Fatalf("compile q: %v", err)
	}
	r, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile r: %v", err)
	}
	f, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	g, err := compileNumericFunction2D("x+y", "x", "y")
	if err != nil {
		t.Fatalf("compile g: %v", err)
	}
	g1, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile g1: %v", err)
	}
	g2, err := compileNumericFunction2D("1", "x", "y")
	if err != nil {
		t.Fatalf("compile g2: %v", err)
	}

	nodes := [][2]float64{{0, 0}, {1, 0}, {1, 1}, {0, 1}, {0.5, 0.5}}
	triangles := [][3]int{{1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {4, 1, 5}}
	s1Nodes := []int{1, 2, 4}
	s2Edges := [][2]int{{2, 3}, {3, 4}}

	res, err := finiteElementPDE(p, q, r, f, g, g1, g2, nodes, triangles, s1Nodes, s2Edges)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if len(res.Gamma) != len(nodes) {
		t.Fatalf("unexpected gamma length: got %d want %d", len(res.Gamma), len(nodes))
	}
	if math.Abs(res.Gamma[4]-1.0) > 1e-8 {
		t.Fatalf("unexpected interior node value: got %.10f want 1", res.Gamma[4])
	}
	if len(res.A) != 2 || len(res.A[0]) != 2 || len(res.B) != 2 {
		t.Fatalf("unexpected assembled system size: A=%dx%d b=%d", len(res.A), len(res.A[0]), len(res.B))
	}
}

func TestFiniteElementPDEString_LinearExactSolutionOnSquare(t *testing.T) {
	out, err := FiniteElementPDEString(
		"1", "1", "0", "0", "x+y", "0", "1",
		"[[0,0],[1,0],[1,1],[0,1],[0.5,0.5]]",
		"[[1,2,5],[2,3,5],[3,4,5],[4,1,5]]",
		"[1,2,4]",
		"[[2,3],[3,4]]",
		8,
	)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "gamma=[0,1,2,1,1]") {
		t.Fatalf("unexpected gamma output: %q", out)
	}
	if !strings.Contains(compact, "basis=") || !strings.Contains(compact, "A=") || !strings.Contains(compact, "b=") {
		t.Fatalf("unexpected FEM output: %q", out)
	}
}

func TestFiniteElementPDEString_AllDirichletAllowsEmptyS2Edges(t *testing.T) {
	out, err := FiniteElementPDEString(
		"1", "0", "0", "1", "0", "0", "0",
		"[[0,0],[1,0],[0,1]]",
		"[[1,2,3]]",
		"[1,2,3]",
		"[]",
		8,
	)
	if err != nil {
		t.Fatalf("documented all-Dirichlet example should accept empty s2 edge list: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "gamma=[0,0,0]") {
		t.Fatalf("unexpected gamma output: %q", out)
	}
	if !strings.Contains(compact, "A=[]") || !strings.Contains(compact, "b=[]") {
		t.Fatalf("expected empty assembled unknown system for all Dirichlet nodes: %q", out)
	}
}

func TestPoissonFiniteDifference_SourceExample1(t *testing.T) {
	f, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	gLeft, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile left boundary: %v", err)
	}
	gRight, err := compileNumericFunction2D("200*y", "x", "y")
	if err != nil {
		t.Fatalf("compile right boundary: %v", err)
	}
	gBottom, err := compileNumericFunction2D("0", "x", "y")
	if err != nil {
		t.Fatalf("compile bottom boundary: %v", err)
	}
	gTop, err := compileNumericFunction2D("200*x", "x", "y")
	if err != nil {
		t.Fatalf("compile top boundary: %v", err)
	}
	res, err := poissonFiniteDifference(f, gLeft, gRight, gBottom, gTop, 0, 0.5, 0, 0.5, 4, 4, 1e-12, 200)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	wantInterior := map[[2]int]float64{
		{1, 3}: 18.75,
		{2, 3}: 37.50,
		{3, 3}: 56.25,
		{1, 2}: 12.50,
		{2, 2}: 25.00,
		{3, 2}: 37.50,
		{1, 1}: 6.25,
		{2, 1}: 12.50,
		{3, 1}: 18.75,
	}
	for ij, want := range wantInterior {
		got := res.W[ij[1]][ij[0]]
		if math.Abs(got-want) > 1e-8 {
			t.Fatalf("unexpected w_%d,%d: got %.10f want %.10f", ij[0], ij[1], got, want)
		}
	}
}

func TestPoissonFDString_SourceExample1(t *testing.T) {
	out, err := PoissonFDString("0", "0", "200*y", "0", "200*x", "0", "0.5", "0", "0.5", "4", "4", 8, "1e-12", "200")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "lambda=1") || !strings.Contains(compact, "18.75") || !strings.Contains(compact, "56.25") {
		t.Fatalf("unexpected Poisson output: %q", out)
	}
}
