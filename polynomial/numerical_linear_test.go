package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestIterativeRefinementString_SourceExample(t *testing.T) {
	res, err := iterativeRefinementSolve(
		[][]float64{
			{3.3330, 15920, -10.333},
			{2.2220, 16.710, 9.6120},
			{1.5611, 5.1791, 1.6852},
		},
		[]float64{15913, 28.544, 8.4254},
		1e-5,
		5,
		5,
	)
	if err != nil {
		t.Fatalf("iterativeRefinementSolve returned error: %v", err)
	}
	want := []float64{1, 1, 1}
	for i := range want {
		if math.Abs(res.Solution[i]-want[i]) > 2e-5 {
			t.Fatalf("solution[%d] = %.8f, want %.8f", i, res.Solution[i], want[i])
		}
	}
	if res.Condition < 1e3 {
		t.Fatalf("condition estimate = %.6f, want a large ill-conditioning estimate", res.Condition)
	}
	if res.Iterations < 2 || res.Iterations > 3 {
		t.Fatalf("unexpected iteration count: %d", res.Iterations)
	}
}

func TestIterativeRefinementString_OutputShape(t *testing.T) {
	out, err := IterativeRefinementString("[[4,1],[2,3]]", "[1,1]", 6, "1e-8", "4", "6")
	if err != nil {
		t.Fatalf("IterativeRefinementString returned error: %v", err)
	}
	for _, token := range []string{"x = [", "r = [", "y = [", "cond = ", "digits = 6", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestConjugateGradientString_SourceExample(t *testing.T) {
	res, err := conjugateGradientSolve(
		[][]float64{
			{4, 3, 0},
			{3, 4, -1},
			{0, -1, 4},
		},
		[]float64{24, 30, -24},
		[]float64{0, 0, 0},
		1e-8,
		10,
	)
	if err != nil {
		t.Fatalf("conjugateGradientSolve returned error: %v", err)
	}
	want := []float64{3, 4, -5}
	for i := range want {
		if math.Abs(res.Solution[i]-want[i]) > 1e-7 {
			t.Fatalf("solution[%d] = %.10f, want %.10f", i, res.Solution[i], want[i])
		}
	}
	if res.Iterations != 3 {
		t.Fatalf("iterations = %d, want 3", res.Iterations)
	}
	if l2Norm(res.Residual) > 1e-7 {
		t.Fatalf("residual norm = %.10g, want < 1e-7", l2Norm(res.Residual))
	}
}

func TestPreconditionedConjugateGradientString_SourceIllustration(t *testing.T) {
	A := [][]float64{
		{0.2, 0.1, 1, 1, 0},
		{0.1, 4, -1, 1, -1},
		{1, -1, 60, 0, -2},
		{1, 1, 0, 8, 4},
		{0, -1, -2, 4, 700},
	}
	Cinv := [][]float64{
		{2.2360679775, 0, 0, 0, 0},
		{0, 0.5, 0, 0, 0},
		{0, 0, 0.1290994449, 0, 0},
		{0, 0, 0, 0.3535533906, 0},
		{0, 0, 0, 0, 0.0377964473},
	}
	b := []float64{1, 2, 3, 4, 5}
	x0 := []float64{0, 0, 0, 0, 0}
	pcg, err := preconditionedConjugateGradientSolve(A, b, Cinv, x0, 1e-2, 10)
	if err != nil {
		t.Fatalf("preconditionedConjugateGradientSolve returned error: %v", err)
	}
	cg, err := conjugateGradientSolve(A, b, x0, 1e-2, 20)
	if err != nil {
		t.Fatalf("conjugateGradientSolve returned error: %v", err)
	}
	exact, err := solveLinearSystemFloat(A, b)
	if err != nil {
		t.Fatalf("solveLinearSystemFloat returned error: %v", err)
	}
	if pcg.Iterations >= cg.Iterations {
		t.Fatalf("pcg iterations = %d, cg iterations = %d; want preconditioning improvement", pcg.Iterations, cg.Iterations)
	}
	if infNorm(subVectors(pcg.Solution, exact)) > 2e-2 {
		t.Fatalf("pcg solution error = %.10g, want <= 2e-2", infNorm(subVectors(pcg.Solution, exact)))
	}
	if infNorm(pcg.Residual) > 2e-2 {
		t.Fatalf("pcg residual inf-norm = %.10g, want <= 2e-2", infNorm(pcg.Residual))
	}
}

func TestConjugateGradientString_OutputShape(t *testing.T) {
	out, err := ConjugateGradientString(
		"[[4,3,0],[3,4,-1],[0,-1,4]]",
		"[24,30,-24]",
		"[0,0,0]",
		6,
		"1e-8",
		"10",
	)
	if err != nil {
		t.Fatalf("ConjugateGradientString returned error: %v", err)
	}
	for _, token := range []string{"x = [", "r = [", "iterations = 3"} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestJacobiIterationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{10, -1, 2, 0},
		{-1, 11, -1, 3},
		{2, -1, 10, -1},
		{0, 3, -1, 8},
	}
	b := []float64{6, 25, -11, 15}
	x0 := []float64{0, 0, 0, 0}
	res, err := jacobiIterationSolve(A, b, x0, 1e-3, 25)
	if err != nil {
		t.Fatalf("jacobiIterationSolve returned error: %v", err)
	}
	want := []float64{1, 2, -1, 1}
	for i := range want {
		if math.Abs(res.Solution[i]-want[i]) > 2e-3 {
			t.Fatalf("solution[%d] = %.8f, want %.8f", i, res.Solution[i], want[i])
		}
	}
	if res.Iterations <= 0 || res.Iterations > 25 {
		t.Fatalf("unexpected iteration count: %d", res.Iterations)
	}
	if infNorm(res.Residual) > 5e-2 {
		t.Fatalf("residual inf-norm = %.10g, want <= 5e-2", infNorm(res.Residual))
	}
}

func TestGaussSeidelIterationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{10, -1, 2, 0},
		{-1, 11, -1, 3},
		{2, -1, 10, -1},
		{0, 3, -1, 8},
	}
	b := []float64{6, 25, -11, 15}
	x0 := []float64{0, 0, 0, 0}
	res, err := gaussSeidelIterationSolve(A, b, x0, 1e-3, 10)
	if err != nil {
		t.Fatalf("gaussSeidelIterationSolve returned error: %v", err)
	}
	want := []float64{1, 2, -1, 1}
	for i := range want {
		if math.Abs(res.Solution[i]-want[i]) > 2e-3 {
			t.Fatalf("solution[%d] = %.8f, want %.8f", i, res.Solution[i], want[i])
		}
	}
	if res.Iterations > 10 {
		t.Fatalf("unexpected iteration count: %d", res.Iterations)
	}
}

func TestSORString_SourceExample(t *testing.T) {
	A := [][]float64{
		{4, 3, 0},
		{3, 4, -1},
		{0, -1, 4},
	}
	b := []float64{24, 30, -24}
	x0 := []float64{1, 1, 1}
	sor, err := sorSolve(A, b, x0, 1.25, 1e-3, 25)
	if err != nil {
		t.Fatalf("sorSolve returned error: %v", err)
	}
	gs, err := gaussSeidelIterationSolve(A, b, x0, 1e-3, 50)
	if err != nil {
		t.Fatalf("gaussSeidelIterationSolve returned error: %v", err)
	}
	want := []float64{3, 4, -5}
	for i := range want {
		if math.Abs(sor.Solution[i]-want[i]) > 2e-3 {
			t.Fatalf("sor solution[%d] = %.8f, want %.8f", i, sor.Solution[i], want[i])
		}
	}
	if sor.Iterations >= gs.Iterations {
		t.Fatalf("sor iterations = %d, gs iterations = %d; want acceleration", sor.Iterations, gs.Iterations)
	}
}

func TestJacobiIterationString_OutputShape(t *testing.T) {
	out, err := JacobiIterationString(
		"[[10,-1,2,0],[-1,11,-1,3],[2,-1,10,-1],[0,3,-1,8]]",
		"[6,25,-11,15]",
		"[0,0,0,0]",
		6,
		"1e-3",
		"25",
	)
	if err != nil {
		t.Fatalf("JacobiIterationString returned error: %v", err)
	}
	for _, token := range []string{"x = [", "r = [", "iterations = "} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}

func TestGaussianEliminationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{1, 1, 0, 3},
		{2, 1, -1, 1},
		{3, -1, -1, 2},
		{-1, 2, 3, -1},
	}
	b := []float64{8, 7, 14, -7}
	res, err := gaussianEliminationSolveVariant(A, b, "none")
	if err != nil {
		t.Fatalf("gaussianEliminationSolveVariant returned error: %v", err)
	}
	want := []float64{3, -1, 0, 2}
	for i := range want {
		if math.Abs(res.Solution[i]-want[i]) > 1e-9 {
			t.Fatalf("solution[%d] = %.12f, want %.12f", i, res.Solution[i], want[i])
		}
	}
}

func TestGaussianEliminationPivoting_RowSwap(t *testing.T) {
	A := [][]float64{
		{0, 2},
		{1, 1},
	}
	b := []float64{4, 3}
	pp, err := gaussianEliminationSolveVariant(A, b, "partial")
	if err != nil {
		t.Fatalf("partial pivoting returned error: %v", err)
	}
	spp, err := gaussianEliminationSolveVariant(A, b, "scaled")
	if err != nil {
		t.Fatalf("scaled partial pivoting returned error: %v", err)
	}
	want := []float64{1, 2}
	for i := range want {
		if math.Abs(pp.Solution[i]-want[i]) > 1e-9 {
			t.Fatalf("pp solution[%d] = %.12f, want %.12f", i, pp.Solution[i], want[i])
		}
		if math.Abs(spp.Solution[i]-want[i]) > 1e-9 {
			t.Fatalf("spp solution[%d] = %.12f, want %.12f", i, spp.Solution[i], want[i])
		}
	}
	if pp.Perm[0] != 1 || spp.Perm[0] != 1 {
		t.Fatalf("expected first row swap, got pp=%v spp=%v", pp.Perm, spp.Perm)
	}
}

func TestLUFactorizationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{1, 1, 0, 3},
		{2, 1, -1, 1},
		{3, -1, -1, 2},
		{-1, 2, 3, -1},
	}
	res, err := luFactorizationSolve(A, []string{"[8,7,14,-7]"})
	if err != nil {
		t.Fatalf("luFactorizationSolve returned error: %v", err)
	}
	wantL := [][]float64{
		{1, 0, 0, 0},
		{2, 1, 0, 0},
		{3, 4, 1, 0},
		{-1, -3, 0, 1},
	}
	wantU := [][]float64{
		{1, 1, 0, 3},
		{0, -1, -1, -5},
		{0, 0, 3, 13},
		{0, 0, 0, -13},
	}
	for i := range wantL {
		for j := range wantL[i] {
			if math.Abs(res.L[i][j]-wantL[i][j]) > 1e-9 {
				t.Fatalf("L[%d][%d] = %.12f, want %.12f", i, j, res.L[i][j], wantL[i][j])
			}
			if math.Abs(res.U[i][j]-wantU[i][j]) > 1e-9 {
				t.Fatalf("U[%d][%d] = %.12f, want %.12f", i, j, res.U[i][j], wantU[i][j])
			}
		}
	}
	wantX := []float64{3, -1, 0, 2}
	for i := range wantX {
		if math.Abs(res.Solution[i]-wantX[i]) > 1e-9 {
			t.Fatalf("solution[%d] = %.12f, want %.12f", i, res.Solution[i], wantX[i])
		}
	}
}

func TestLDLTFactorizationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{4, -1, 1},
		{-1, 4.25, 2.75},
		{1, 2.75, 3.5},
	}
	res, err := ldltFactorizationSolve(A, nil)
	if err != nil {
		t.Fatalf("ldltFactorizationSolve returned error: %v", err)
	}
	wantL := [][]float64{
		{1, 0, 0},
		{-0.25, 1, 0},
		{0.25, 0.75, 1},
	}
	wantD := []float64{4, 4, 1}
	for i := range wantL {
		for j := range wantL[i] {
			if math.Abs(res.L[i][j]-wantL[i][j]) > 1e-9 {
				t.Fatalf("L[%d][%d] = %.12f, want %.12f", i, j, res.L[i][j], wantL[i][j])
			}
		}
		if math.Abs(res.D[i]-wantD[i]) > 1e-9 {
			t.Fatalf("D[%d] = %.12f, want %.12f", i, res.D[i], wantD[i])
		}
	}
}

func TestCholeskyFactorizationString_SourceExample(t *testing.T) {
	A := [][]float64{
		{4, -1, 1},
		{-1, 4.25, 2.75},
		{1, 2.75, 3.5},
	}
	res, err := choleskyFactorizationSolve(A, nil)
	if err != nil {
		t.Fatalf("choleskyFactorizationSolve returned error: %v", err)
	}
	wantL := [][]float64{
		{2, 0, 0},
		{-0.5, 2, 0},
		{0.5, 1.5, 1},
	}
	for i := range wantL {
		for j := range wantL[i] {
			if math.Abs(res.L[i][j]-wantL[i][j]) > 1e-9 {
				t.Fatalf("L[%d][%d] = %.12f, want %.12f", i, j, res.L[i][j], wantL[i][j])
			}
		}
	}
}

func TestCroutTridiagonalString_SourceExample(t *testing.T) {
	A := [][]float64{
		{2, -1, 0, 0},
		{-1, 2, -1, 0},
		{0, -1, 2, -1},
		{0, 0, -1, 2},
	}
	b := []float64{1, 0, 0, 1}
	res, err := croutTridiagonalSolve(A, b)
	if err != nil {
		t.Fatalf("croutTridiagonalSolve returned error: %v", err)
	}
	wantX := []float64{1, 1, 1, 1}
	for i := range wantX {
		if math.Abs(res.Solution[i]-wantX[i]) > 1e-9 {
			t.Fatalf("solution[%d] = %.12f, want %.12f", i, res.Solution[i], wantX[i])
		}
	}
	if math.Abs(res.L[1][1]-1.5) > 1e-9 || math.Abs(res.U[2][3]+0.75) > 1e-9 {
		t.Fatalf("unexpected Crout factors: L=%v U=%v", res.L, res.U)
	}
}

func TestGaussianEliminationString_OutputShape(t *testing.T) {
	out, err := GaussianEliminationPPString("[[0,2],[1,1]]", "[4,3]", 6)
	if err != nil {
		t.Fatalf("GaussianEliminationPPString returned error: %v", err)
	}
	for _, token := range []string{"NROW = [2, 1]", "U = [[1, 1]", "x = [1, 2]"} {
		if !strings.Contains(out, token) {
			t.Fatalf("output %q missing token %q", out, token)
		}
	}
}
