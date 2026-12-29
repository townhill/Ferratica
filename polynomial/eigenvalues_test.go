package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"slices"
	"strconv"
	"strings"
	"testing"
)

func numericEigenvaluesOf(t *testing.T, matrix string, digits int) *NumericEigenvalues {
	t.Helper()
	res, err := MatrixEigenvaluesNumeric(matrix, digits)
	if err != nil {
		t.Fatalf("%.80s: %v", matrix, err)
	}
	return res
}

func eigenvalueNumber(t *testing.T, v NumericEigenvalue) complex128 {
	t.Helper()
	z, ok := dfEvaluate(v.Value, nil)
	if !ok {
		t.Fatalf("%q does not read back", v.Value)
	}
	return z
}

func TestEigenvaluesCertified(t *testing.T) {
	for _, tc := range []struct {
		matrix string
		want   map[string]int
	}{
		{"[[2,1,0],[0,2,0],[0,0,3]]", map[string]int{"2.0000": 2, "3.0000": 1}},
		{"[[0,1],[-1,0]]", map[string]int{"1.0000*i": 1, "-1.0000*i": 1}},
		{"[[0,0],[0,0]]", map[string]int{"0": 2}},
		{"[[1/2,1],[-1,1/2]]", map[string]int{"0.50000 + 1.0000*i": 1, "0.50000 - 1.0000*i": 1}},
		{"[[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,0,0]]", map[string]int{"1.0000": 1, "-1.0000": 1, "1.0000*i": 1, "-1.0000*i": 1}},
		{"[[1000000,0],[0,1/1000000000]]", map[string]int{"1.0000*10^(6)": 1, "1.0000*10^(-9)": 1}},
	} {
		res := numericEigenvaluesOf(t, tc.matrix, 5)
		if len(res.Values) != len(tc.want) || res.Method != eigenCertifiedMethod {
			t.Errorf("%s: %+v", tc.matrix, res)
			continue
		}
		for _, v := range res.Values {
			if tc.want[v.Value] != v.Multiplicity || v.Certain < 5 {
				t.Errorf("%s: unexpected %+v", tc.matrix, v)
			}
		}
	}
}

// TestEigenvaluesTwoWays compares the certified roots with the QR iteration.
func TestEigenvaluesTwoWays(t *testing.T) {
	r := rand.New(rand.NewSource(4))
	for _, n := range []int{1, 2, 3, 5, 8, 14, 20} {
		A := randomRatios(r, n, n, 3)
		exact := numericEigenvaluesOf(t, ratMatrixText(A), 20)
		if exact.Method != eigenCertifiedMethod {
			t.Fatalf("order %d: %s", n, exact.Method)
		}
		M := make([][]complex128, n)
		for i := range A {
			for _, q := range A[i] {
				x, _ := q.Float64()
				M[i] = append(M[i], complex(x, 0))
			}
		}
		values, _, err := complexEigenvalues(M)
		if err != nil {
			t.Fatal(err)
		}
		for _, v := range exact.Values {
			z, nearest := eigenvalueNumber(t, v), math.Inf(1)
			for _, w := range values {
				nearest = math.Min(nearest, cmplx.Abs(w-z))
			}
			if nearest > 1e-9*(1+cmplx.Abs(z)) {
				t.Errorf("order %d: %s is %g away from the nearest QR value", n, v.Value, nearest)
			}
		}
		for _, w := range values {
			if residual := eigenResidual(M, w); residual > 1e-12 {
				t.Errorf("order %d: residual %g of %v", n, residual, w)
			}
		}
	}
}

func TestEigenvaluesOfOtherNumbers(t *testing.T) {
	for matrix, want := range map[string][]complex128{
		"[[sqrt(2),1],[0,i]]":                                 {complex(math.Sqrt2, 0), 1i},
		"[[pi,1],[1,pi]]":                                     {math.Pi + 1, math.Pi - 1},
		"[[0,sqrt(3)],[-sqrt(3),0]]":                          {complex(0, math.Sqrt(3)), complex(0, -math.Sqrt(3))},
		"[[cos(1),sin(1),0],[-sin(1),cos(1),0],[0,0,exp(1)]]": {math.E, cmplx.Exp(1i), cmplx.Exp(-1i)},
	} {
		res := numericEigenvaluesOf(t, matrix, 12)
		if len(res.Values) != len(want) || res.Method != eigenQRMethod {
			t.Errorf("%s: %+v", matrix, res)
			continue
		}
		for i, v := range res.Values {
			if z := eigenvalueNumber(t, v); cmplx.Abs(z-want[i]) > 1e-10 || v.Residual == nil || *v.Residual > 1e-13 {
				t.Errorf("%s: %+v, want %v", matrix, v, want[i])
			}
		}
	}
	for matrix, digits := range map[string]int{"[[a,1],[0,2]]": 10, "[[sqrt(2),1],[0,1]]": 40} {
		if res, err := MatrixEigenvaluesNumeric(matrix, digits); err == nil {
			t.Errorf("%s with %d digits: %+v", matrix, digits, res)
		}
	}
}

func TestEigenvaluesExactForms(t *testing.T) {
	for matrix, want := range map[string]string{
		"[[a,b],[c,x]]":                             "(a + x + sqrt(a^2 - 2*a*x + 4*b*c + x^2))/(2); (a + x - sqrt(a^2 - 2*a*x + 4*b*c + x^2))/(2)",
		"[[1,2],[3,4]]":                             "(5 + sqrt(33))/2; (5 - sqrt(33))/2",
		"[[1,2,3],[4,5,6],[7,8,9]]":                 "(15 + sqrt(297))/2; (15 - sqrt(297))/2; 0",
		"[[2,1,0,0],[0,2,0,0],[0,0,3,1],[0,0,0,3]]": "2; 3",
	} {
		if got, err := MatrixEigenvaluesExact(matrix); err != nil || strings.Join(got, "; ") != want {
			t.Errorf("%s: %q, %v; want %q", matrix, got, err, want)
		}
	}
	matrix := ratMatrixText(randomRatios(rand.New(rand.NewSource(5)), 8, 8, 1))
	got, err := MatrixEigenvaluesExact(matrix)
	numeric := numericEigenvaluesOf(t, matrix, 15).Values
	if err != nil || len(got) != 8 || len(numeric) != 8 {
		t.Fatalf("order 8: %v, %v, and %d decimal values", got, err, len(numeric))
	}
	for _, root := range got { // each is another one of the decimal values
		exact, ok := digitsComplexValue(root, "x", nil, 15)
		if !ok {
			t.Fatalf("%s has no value", root)
		}
		re, _ := exact.re.Float64()
		im, _ := exact.im.Float64()
		value := complex(re, im)
		at := slices.IndexFunc(numeric, func(n NumericEigenvalue) bool {
			re, _ := strconv.ParseFloat(n.Real, 64)
			im, _ := strconv.ParseFloat(n.Imag, 64)
			return cmplx.Abs(value-complex(re, im)) < 1e-9*(1+cmplx.Abs(value))
		})
		if at < 0 {
			t.Fatalf("%s = %v is no eigenvalue of %v", root, value, numeric)
		}
		numeric = slices.Delete(numeric, at, at+1)
	}
	// The roots of a polynomial of degree 5 with a symbol have no exact form.
	matrix = "[[0,0,0,0,1],[1,0,0,0,a],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]]"
	if got, err := MatrixEigenvaluesExact(matrix); err == nil || !strings.Contains(err.Error(), "lambda^5") {
		t.Errorf("order 5 with a symbol: %v, %v", got, err)
	}
}

func TestSquarefreeParts(t *testing.T) {
	linear := func(root int64) []*big.Rat { return []*big.Rat{big.NewRat(-root, 1), big.NewRat(1, 1)} }
	p := []*big.Rat{big.NewRat(1, 1)}
	for _, root := range []int64{1, 2, 2, 5, 5, 5, 5, -3} {
		p = dsRPMul(p, linear(root))
	}
	parts := ratSquarefreeParts(p)
	want := [][]*big.Rat{dsRPMul(linear(1), linear(-3)), linear(2), {big.NewRat(1, 1)}, linear(5)}
	if len(parts) != len(want) {
		t.Fatalf("%d parts", len(parts))
	}
	for i := range want {
		if !dsRPEqual(dsRPMonic(parts[i]), want[i]) {
			t.Errorf("part %d is %v", i+1, parts[i])
		}
	}
}

func TestQREigenvaluesGeneral(t *testing.T) {
	for matrix, want := range map[string]string{
		"[[0,1],[-1,0]]":            "[1*i, -1*i]",
		"[[2,1],[0,5]]":             "[5, 2]",
		"[[3,1,0],[1,3,1],[0,1,3]]": "4.41421",
	} {
		got, err := QREigenvaluesString(matrix, 6)
		if err != nil || !strings.Contains(strings.ReplaceAll(strings.ReplaceAll(got, "0 + ", ""), "0 - ", "-"), want) {
			t.Errorf("%s: %q, %v", matrix, got, err)
		}
	}
}
