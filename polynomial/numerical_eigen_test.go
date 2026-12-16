package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestPowerMethodString_SourceExample(t *testing.T) {
	out, err := PowerMethodString("[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", 6, "1e-6", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "mu=6.") && !strings.Contains(compact, "mu=6,") && !strings.Contains(compact, "mu=6}") {
		t.Fatalf("unexpected eigenvalue output: %q", out)
	}
	if !strings.Contains(compact, "x=[1,0.714") {
		t.Fatalf("unexpected eigenvector output: %q", out)
	}
}

func TestSymmetricPowerMethodString_SourceExample(t *testing.T) {
	out, err := SymmetricPowerMethodString("[[4,-1,1],[-1,3,-2],[1,-2,3]]", "[1,0,0]", 6, "1e-6", "50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "mu=5.999") && !strings.Contains(compact, "mu=6") {
		t.Fatalf("unexpected eigenvalue output: %q", out)
	}
	if !strings.Contains(compact, "x=[0.577") && !strings.Contains(compact, "x=[0.578") {
		t.Fatalf("unexpected eigenvector output: %q", out)
	}
}

func TestInversePowerMethodString_SourceExample(t *testing.T) {
	out, err := InversePowerMethodString("[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", 6, "1e-6", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "mu=6.") && !strings.Contains(compact, "mu=6,") && !strings.Contains(compact, "mu=6}") {
		t.Fatalf("unexpected eigenvalue output: %q", out)
	}
	if !strings.Contains(compact, "x=[1,0.714") {
		t.Fatalf("unexpected eigenvector output: %q", out)
	}
}

func TestSymmetricPowerMethodString_RejectsNonsymmetricMatrix(t *testing.T) {
	_, err := SymmetricPowerMethodString("[[1,2],[3,4]]", "[1,0]", 6)
	if err == nil || !strings.Contains(err.Error(), "symmetric matrix") {
		t.Fatalf("expected symmetric-matrix error, got %v", err)
	}
}

func TestPowerMethodAitkenString_SourceExample(t *testing.T) {
	out, err := PowerMethodAitkenString("[[-4,14,0],[-5,13,0],[-1,0,2]]", "[1,1,1]", 6, "1e-6", "20")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "mu_hat=6") {
		t.Fatalf("unexpected accelerated eigenvalue output: %q", out)
	}
	if !strings.Contains(compact, "x=[1,0.714") {
		t.Fatalf("unexpected eigenvector output: %q", out)
	}
}

func TestSymmetricPowerMethodAitkenString_SourceExample(t *testing.T) {
	out, err := SymmetricPowerMethodAitkenString("[[4,-1,1],[-1,3,-2],[1,-2,3]]", "[1,0,0]", 6, "1e-6", "50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "mu_hat=6") {
		t.Fatalf("unexpected accelerated eigenvalue output: %q", out)
	}
	if !strings.Contains(compact, "x=[0.577") && !strings.Contains(compact, "x=[0.578") {
		t.Fatalf("unexpected eigenvector output: %q", out)
	}
}

func TestHouseholderTridiagonalSymmetric_ProducesSymmetricTridiagonal(t *testing.T) {
	A := [][]float64{
		{12, 10, 4},
		{10, 8, -5},
		{4, -5, 3},
	}
	T, err := householderTridiagonalSymmetric(A)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !isSymmetricNumericMatrix(T, 1e-10) {
		t.Fatalf("result is not symmetric: %#v", T)
	}
	for i := range T {
		for j := range T[i] {
			if absIntEigenTest(i-j) > 1 && math.Abs(T[i][j]) > 1e-8 {
				t.Fatalf("entry (%d,%d) should be zero, got %g", i, j, T[i][j])
			}
		}
	}
}

func TestQREigenvaluesSymmetric_SourceExample(t *testing.T) {
	A := [][]float64{
		{3, 1, 0},
		{1, 3, 1},
		{0, 1, 3},
	}
	res, err := qrEigenvaluesSymmetric(A, 1e-8, 50)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{4.4142, 3.0, 1.5858}
	if len(res.Eigenvalues) != len(want) {
		t.Fatalf("unexpected eigenvalue count: %#v", res.Eigenvalues)
	}
	for i := range want {
		if math.Abs(res.Eigenvalues[i]-want[i]) > 5e-3 {
			t.Fatalf("eigenvalue %d mismatch: got %v want approx %v", i, res.Eigenvalues, want)
		}
	}
}

func TestQREigenvaluesString_SourceExample(t *testing.T) {
	out, err := QREigenvaluesString("[[3,1,0],[1,3,1],[0,1,3]]", 6, "1e-8", "50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "eigenvalues=[4.414") || !strings.Contains(compact, "1.585") {
		t.Fatalf("unexpected qr_eigenvalues output: %q", out)
	}
}

func TestSVDString_SourceExample(t *testing.T) {
	A := [][]float64{
		{1, 0, 1},
		{0, 1, 0},
		{0, 1, 1},
		{0, 1, 0},
		{1, 1, 0},
	}
	res, err := singularValueDecomposition(A, 1e-10, 200)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := []float64{math.Sqrt(5), math.Sqrt(2), 1}
	for i := range want {
		if math.Abs(res.SingularValues[i]-want[i]) > 1e-5 {
			t.Fatalf("singular value %d mismatch: got %#v want approx %#v", i, res.SingularValues, want)
		}
	}
	if !isOrthogonalNumericMatrix(res.U, 1e-6) {
		t.Fatalf("U is not orthogonal")
	}
	if !isOrthogonalNumericMatrix(numericTranspose(res.Vt), 1e-6) {
		t.Fatalf("V is not orthogonal")
	}
	recon := numericMatrixMul(numericMatrixMul(res.U, res.S), res.Vt)
	if !numericMatrixApproxEqual(recon, A, 1e-5) {
		t.Fatalf("USV^t does not reconstruct A: got %#v", recon)
	}
}

func TestSVDString_SourceExampleOutput(t *testing.T) {
	out, err := SVDString("[[1,0,1],[0,1,0],[0,1,1],[0,1,0],[1,1,0]]", 6, "1e-10", "200")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "singular_values=[2.236") || !strings.Contains(compact, "1.414") {
		t.Fatalf("unexpected svd output: %q", out)
	}
}

func absIntEigenTest(v int) int {
	if v < 0 {
		return -v
	}
	return v
}

func isOrthogonalNumericMatrix(A [][]float64, tol float64) bool {
	AT := numericTranspose(A)
	prod := numericMatrixMul(AT, A)
	for i := range prod {
		for j := range prod[i] {
			want := 0.0
			if i == j {
				want = 1
			}
			if math.Abs(prod[i][j]-want) > tol {
				return false
			}
		}
	}
	return true
}

func numericMatrixApproxEqual(A, B [][]float64, tol float64) bool {
	if len(A) != len(B) {
		return false
	}
	for i := range A {
		if len(A[i]) != len(B[i]) {
			return false
		}
		for j := range A[i] {
			if math.Abs(A[i][j]-B[i][j]) > tol {
				return false
			}
		}
	}
	return true
}
