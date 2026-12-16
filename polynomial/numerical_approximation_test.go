package polynomial

import (
	"math"
	"strings"
	"testing"
)

func TestOrthogonalLeastSquaresBasis_LegendreStyle(t *testing.T) {
	one, err := compileNumericFunction1D("1", "x")
	if err != nil {
		t.Fatalf("compile weight: %v", err)
	}
	f, err := compileNumericFunction1D("0", "x")
	if err != nil {
		t.Fatalf("compile f: %v", err)
	}
	res, err := orthogonalLeastSquaresApproximation(f, one, -1, 1, 3, 1e-10)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	want := [][]float64{
		{1},
		{0, 1},
		{-1.0 / 3.0, 0, 1},
		{0, -3.0 / 5.0, 0, 1},
	}
	if len(res.BasisCoeffs) != len(want) {
		t.Fatalf("unexpected basis length: got %d want %d", len(res.BasisCoeffs), len(want))
	}
	for i := range want {
		if len(res.BasisCoeffs[i]) != len(want[i]) {
			t.Fatalf("basis[%d] length mismatch: got %d want %d", i, len(res.BasisCoeffs[i]), len(want[i]))
		}
		for j := range want[i] {
			if math.Abs(res.BasisCoeffs[i][j]-want[i][j]) > 2e-8 {
				t.Fatalf("basis[%d][%d] mismatch: got %.10f want %.10f", i, j, res.BasisCoeffs[i][j], want[i][j])
			}
		}
	}
}

func TestOrthogonalLeastSquaresString_SourceExample(t *testing.T) {
	out, err := OrthogonalLeastSquaresString("sin(pi*x)", "0", "1", "2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "basis=[1,x-0.5") {
		t.Fatalf("unexpected basis output: %q", out)
	}
	if !strings.Contains(compact, "a=[0.63662,0,-4.122512]") {
		t.Fatalf("unexpected amplitudes output: %q", out)
	}
	if !strings.Contains(compact, "p=-4.122512*x^2+4.122512*x-0.050465") {
		t.Fatalf("unexpected polynomial output: %q", out)
	}
}

func TestDiscreteLeastSquaresString_SourceExample(t *testing.T) {
	out, err := DiscreteLeastSquaresString("[0,0.25,0.5,0.75,1]", "[1.0000,1.2840,1.6487,2.1170,2.7183]", "2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, tok := range []string{
		"a=[1.005137,0.864183,0.843657]",
		"E=0.000274",
		"P=0.843657*x^2+0.864183*x+1.005137",
	} {
		if !strings.Contains(compact, tok) {
			t.Fatalf("expected token %q in %q", tok, out)
		}
	}
}

func TestChebyshevPolynomialString_Basic(t *testing.T) {
	out, err := ChebyshevPolynomialString("4", false)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); compact != "8*x^4-8*x^2+1" {
		t.Fatalf("unexpected T4: %q", out)
	}

	out, err = ChebyshevPolynomialString("4", true)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if compact := strings.ReplaceAll(out, " ", ""); compact != "x^4-x^2+1/8" {
		t.Fatalf("unexpected monic T4: %q", out)
	}
}

func TestChebyshevEconomizeString_SourceIllustration(t *testing.T) {
	out, err := ChebyshevEconomizeString("1+x+x^2/2+x^3/6+x^4/24", "0.05", "0.023")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=(1/6)*x^3+(13/24)*x^2+x+191/192") {
		t.Fatalf("unexpected economized polynomial: %q", out)
	}
	if !strings.Contains(compact, "total_error=677/24000") {
		t.Fatalf("unexpected total error bound: %q", out)
	}
}

func TestChebyshevEconomizeString_WithoutBaseErrorContinues(t *testing.T) {
	out, err := ChebyshevEconomizeString("1+x+x^2/2+x^3/6+x^4/24", "0.05")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=(13/24)*x^2+(9/8)*x+191/192") {
		t.Fatalf("unexpected reduced polynomial: %q", out)
	}
	if !strings.Contains(compact, "step_bounds=[1/192,1/24]") {
		t.Fatalf("unexpected step bounds: %q", out)
	}
}

func TestPadeApproximationString_SourceExample(t *testing.T) {
	out, err := PadeApproximationString("exp(-x)", "3", "2")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "p=-(1/60)*x^3+(3/20)*x^2-(3/5)*x+1") {
		t.Fatalf("unexpected Padé numerator: %q", out)
	}
	if !strings.Contains(compact, "q=(1/20)*x^2+(2/5)*x+1") {
		t.Fatalf("unexpected Padé denominator: %q", out)
	}
}

func TestChebyshevRationalApproximationString_SourceExample(t *testing.T) {
	out, err := ChebyshevRationalApproximationString("exp(-x)", "3", "2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, tok := range []string{"pT=", "qT=", "rT=(", "T_3(x)", "x^2"} {
		if !strings.Contains(compact, tok) {
			t.Fatalf("expected token %q in %q", tok, out)
		}
	}

	f, err := compileNumericFunction1D("exp(-x)", "x")
	if err != nil {
		t.Fatalf("compileNumericFunction1D: %v", err)
	}
	res, err := chebyshevRationalApproximation(f, 3, 2, 1e-10)
	if err != nil {
		t.Fatalf("chebyshevRationalApproximation: %v", err)
	}
	maxErr := 0.0
	for i := 1; i <= 5; i++ {
		x := 0.2 * float64(i)
		fv, err := f(x)
		if err != nil {
			t.Fatalf("f(%v): %v", x, err)
		}
		den := evalPolyFloat(res.DenominatorPower, x)
		if math.Abs(den) <= 1e-12 {
			t.Fatalf("denominator vanished at x=%v", x)
		}
		rv := evalPolyFloat(res.NumeratorPower, x) / den
		if errVal := math.Abs(fv - rv); errVal > maxErr {
			maxErr = errVal
		}
	}
	if maxErr > 1e-4 {
		t.Fatalf("unexpected approximation error: got %.9g want <= 1e-4", maxErr)
	}
}

func TestTrigLeastSquaresString_ExactCosineMode(t *testing.T) {
	out, err := TrigLeastSquaresString("cos(2*x)", "2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	if !strings.Contains(compact, "a=[0,0,1]") {
		t.Fatalf("unexpected cosine coefficients: %q", out)
	}
	if !strings.Contains(compact, "S=cos(2*(x))") {
		t.Fatalf("unexpected trigonometric approximation: %q", out)
	}
}

func TestTrigLeastSquaresDiscreteString_SourceExample(t *testing.T) {
	out, err := TrigLeastSquaresDiscreteString("2*x^2-9", "-pi", "pi", "3", "2", 6)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	compact := strings.ReplaceAll(out, " ", "")
	for _, tok := range []string{
		"a=[-4.109446,-8.772982,2.924327]",
		"b=[0]",
	} {
		if !strings.Contains(compact, tok) {
			t.Fatalf("expected token %q in %q", tok, out)
		}
	}
}
