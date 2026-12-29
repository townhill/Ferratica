package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

func complexProduct(A, B [][]complex128) [][]complex128 {
	out := make([][]complex128, len(A))
	for i := range A {
		out[i] = make([]complex128, len(B[0]))
		for j := range out[i] {
			for k := range B {
				out[i][j] += A[i][k] * B[k][j]
			}
		}
	}
	return out
}

func unitMatrix(n int) [][]complex128 {
	out := make([][]complex128, n)
	for i := range out {
		out[i] = make([]complex128, n)
		out[i][i] = 1
	}
	return out
}

// expSeries is exp(t*A) by the power series.
func expSeries(A [][]complex128, t complex128) [][]complex128 {
	sum, term := unitMatrix(len(A)), unitMatrix(len(A))
	for k := 1; k < 120; k++ {
		term = complexProduct(term, A)
		for i := range term {
			for j := range term {
				term[i][j] *= t / complex(float64(k), 0)
				sum[i][j] += term[i][j]
			}
		}
	}
	return sum
}

var matrixFunctionPoint = map[string]complex128{"a": 0.7, "b": -0.4, "c": 1.3, "d": 0.9, "k": 1.7, "w": 1.1, "x": 0.6}

func compareMatrices(t *testing.T, name string, got [][]string, point map[string]complex128, want [][]complex128) {
	t.Helper()
	for i, row := range exTestGrid(t, got, point) {
		for j, z := range row {
			if cmplx.Abs(z-want[i][j]) > 1e-8*(1+cmplx.Abs(want[i][j])) {
				t.Errorf("%s: entry (%d,%d) = %s is %v, want %v", name, i, j, got[i][j], z, want[i][j])
			}
		}
	}
}

var matrixFunctionInputs = []string{
	"[[3]]",
	"[[1,2],[2,1]]",
	"[[1,2],[3,4]]",
	"[[2,1],[0,2]]",
	"[[0,w],[-w,0]]",
	"[[0,1],[-k,0]]",
	"[[a,b],[c,d]]",
	"[[a,1],[0,b]]",
	"[[a,1,0],[0,a,1],[0,0,a]]",
	"[[1/2,1/3,0],[0,1/2,5],[1,0,0]]",
	"[[2,1,0,0],[0,2,1,0],[0,0,2,1],[0,0,0,2]]",
	"[[0,1,1,0],[-1,0,0,1],[0,0,0,1],[0,0,-1,0]]",
	"[[1,1,1,0],[-2,1,0,1],[0,0,1,1],[0,0,-2,1]]",
	"[[1,1,1,0,0,0],[-2,1,0,1,0,0],[0,0,1,1,1,0],[0,0,-2,1,0,1],[0,0,0,0,1,1],[0,0,0,0,-2,1]]",
	"[[1,3,1,0],[2,1,0,1],[0,0,1,3],[0,0,2,1]]",
	"[[sqrt(2),1],[0,-sqrt(2)]]",
	"[[1,i],[i,1]]",
	"[[sin(x),1],[1,cos(x)]]",
	"[[2,1,0],[1,2,0],[3,1,5]]",
}

func TestMatrixExponential(t *testing.T) {
	for _, matrix := range matrixFunctionInputs {
		res, err := MatrixExpString(matrix, "t")
		if err != nil {
			if matrix == "[[1/2,1/3,0],[0,1/2,5],[1,0,0]]" && strings.Contains(err.Error(), "degree 3") {
				continue
			}
			t.Errorf("%s: %v", matrix, err)
			continue
		}
		rows, err := parseSymbolicMatrix(matrix)
		if err != nil {
			t.Fatal(err)
		}
		A := exTestGrid(t, rows, matrixFunctionPoint)
		for _, at := range []complex128{0, 0.8, -1.3} {
			point := map[string]complex128{"t": at}
			for name, value := range matrixFunctionPoint {
				point[name] = value
			}
			compareMatrices(t, matrix, res.Matrix, point, expSeries(A, at))
		}
	}
}

func TestMatrixPower(t *testing.T) {
	for _, matrix := range append(matrixFunctionInputs, "[[0,1,0],[0,0,0],[0,0,2]]", "[[1,2],[2,4]]", "[[0,1,2],[0,0,1],[0,0,0]]", "[[-1,1],[0,-1]]") {
		res, err := MatrixPowerString(matrix, "n")
		if err != nil {
			if strings.Contains(err.Error(), "degree 3") {
				continue
			}
			t.Errorf("%s: %v", matrix, err)
			continue
		}
		rows, err := parseSymbolicMatrix(matrix)
		if err != nil {
			t.Fatal(err)
		}
		A := exTestGrid(t, rows, matrixFunctionPoint)
		first := 0
		for _, condition := range res.Conditions {
			if n, ok := strings.CutPrefix(condition, "n >= "); ok {
				first = int(n[0] - '0')
			}
		}
		power := unitMatrix(len(A))
		for n := 0; n <= 6; n++ {
			if n >= first {
				point := map[string]complex128{"n": complex(float64(n), 0)}
				for name, value := range matrixFunctionPoint {
					point[name] = value
				}
				compareMatrices(t, matrix, res.Matrix, point, power)
			}
			power = complexProduct(power, A)
		}
	}
}

func TestMatrixFunctionForms(t *testing.T) {
	for _, tc := range [][3]string{
		{"[[0,1],[-1,0]]", "[[cos(t), sin(t)], [-sin(t), cos(t)]]", ""},
		{"[[0,1],[0,0]]", "[[1, t], [0, 1]]", ""},
		{"[[2,1],[0,2]]", "[[exp(2*t), t*exp(2*t)], [0, exp(2*t)]]", ""},
		{"[[0,w],[-w,0]]", "[[cos(t*w), sin(t*w)], [-sin(t*w), cos(t*w)]]", "w != 0"},
	} {
		res, err := MatrixExpString(tc[0], "t")
		if err != nil || formatStringMatrix(res.Matrix) != tc[1] || strings.Join(res.Conditions, ", ") != tc[2] {
			t.Errorf("%s: %+v, %v", tc[0], res, err)
		}
	}
	for _, tc := range []struct{ expr, want, conditions string }{
		{"[[1,1],[0,1]]^n", "[[1, n], [0, 1]]", ""},
		{"[[0,1],[0,0]]^m", "[[0, 0], [0, 0]]", "m >= 2"},
		{"[[1,1],[0,1]]^(2*k+1)*[0,1]", "[2*k+1, 1]", ""},
	} {
		res, err := CalculateListsString(tc.expr)
		if err != nil || res == nil || res.Text != tc.want || strings.Join(res.Conditions, ", ") != tc.conditions {
			t.Errorf("%s: %+v, %v", tc.expr, res, err)
		}
	}
	for expr, reason := range map[string]string{
		"exp([[0,1],[-1,0]])":          "matrixexp",
		"[[1,2],[3,4]]^(1/2)":          "whole number",
		"[[1,2,3],[1,2,3]]^n":          "square",
		"[[1,2,3],[4,5,6],[7,8,10]]^n": "degree 3",
	} {
		if res, err := CalculateListsString(expr); err == nil || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %+v, %v; want a reason with %q", expr, res, err, reason)
		}
	}
	for _, tc := range [][2]string{{"[[t,1],[0,1]]", "t"}, {"[[1,2,3],[1,2,3]]", "t"}, {"[[1,2],[3,4]]", "2"}} {
		if res, err := MatrixExpString(tc[0], tc[1]); err == nil {
			t.Errorf("%s, %s: %+v", tc[0], tc[1], res)
		}
	}
	// log(4) - 2*log(2) is 0, which is not seen by its form.
	if res, err := MatrixExpString("[[log(4),1],[0,2*log(2)]]", "t"); err == nil {
		t.Errorf("equal eigenvalues taken for different ones: %+v", res)
	}
}
