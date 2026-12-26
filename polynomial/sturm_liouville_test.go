package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"strings"
	"testing"
)

func TestSturmLiouvilleSolveString_Legendre(t *testing.T) {
	got, err := SturmLiouvilleSolveString(
		"-(diff((1-x^2)*diff(y(x), x), x))",
		"1",
		"[regular, regular]",
		"x",
		"-1",
		"1",
	)
	if err != nil {
		t.Fatalf("SturmLiouvilleSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Legendre",
		"eigenvalues = n*(n+1)",
		"normalization = int(P_n(x)^2, x, -1, 1) = 2/(2*n+1)",
		"suggested_expansion = fourier_legendre(f, x, N)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestSturmLiouvilleSolveString_FourierBessel(t *testing.T) {
	got, err := SturmLiouvilleSolveString(
		"-(diff(x*diff(y(x), x), x)) + (nu^2/x)*y(x)",
		"x",
		"[regular, dirichlet]",
		"x",
		"0",
		"1",
	)
	if err != nil {
		t.Fatalf("SturmLiouvilleSolveString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Bessel",
		"order = nu",
		"eigenvalues = (besselj_zero(nu, n)/(1))^2",
		"suggested_expansion = fourier_bessel(f, x, N, nu)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestFourierLegendreString_PolynomialClosure(t *testing.T) {
	got, err := FourierLegendreString("x^2", "x", "2")
	if err != nil {
		t.Fatalf("FourierLegendreString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Legendre",
		"coeff_0 = 1/3",
		"coeff_1 = 0",
		"coeff_2 = 2/3",
		"partial_sum_2 = x^2",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

func TestOrthogonalExpandString_BesselFormula(t *testing.T) {
	got, err := OrthogonalExpandString("exp(x)", "bessel(0)", "x", "0", "1", "2")
	if err != nil {
		t.Fatalf("OrthogonalExpandString returned error: %v", err)
	}
	for _, want := range []string{
		"family = Fourier-Bessel",
		"basis_1 = BesselJ(0, ((besselj_zero(0, 1))/(1))*x)",
		"coeff_1_formula = (1/((1^2/2)*BesselJ(1, besselj_zero(0, 1))^2))*defint(x*(exp(x))*(BesselJ(0, ((besselj_zero(0, 1))/(1))*x)), x, 0, 1)",
		"partial_sum_2 =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("missing %q in output:\n%s", want, got)
		}
	}
}

// besselFormulaValue evaluates a printed Fourier-Bessel formula in float64 without the engine:
// math.Jn, the zeros of J_n by bisection and Simpson's rule for defint.
func besselFormulaValue(t *testing.T, e ast.Expr, vars map[string]float64) float64 {
	t.Helper()
	val := func(e ast.Expr) float64 { return besselFormulaValue(t, e, vars) }
	switch n := e.(type) {
	case *ast.NumberLiteral:
		v, _ := n.Value.Float64()
		return v
	case *ast.Symbol:
		if v, ok := vars[n.Name]; ok {
			return v
		}
	case *ast.UnaryExpr:
		return -val(n.Expr)
	case *ast.BinaryExpr:
		x, y := val(n.Left), val(n.Right)
		switch n.Op {
		case ast.BinaryAdd:
			return x + y
		case ast.BinarySub:
			return x - y
		case ast.BinaryMul:
			return x * y
		case ast.BinaryDiv:
			return x / y
		case ast.BinaryPow:
			return math.Pow(x, y)
		}
	case *ast.CallExpr:
		switch n.Callee.Name {
		case "BesselJ":
			return math.Jn(int(val(n.Args[0])), val(n.Args[1]))
		case "besselj_zero":
			order, left := int(val(n.Args[0])), int(val(n.Args[1]))
			for x := 0.5; ; x += 0.1 {
				if math.Jn(order, x)*math.Jn(order, x+0.1) < 0 {
					if left--; left == 0 {
						lo, hi := x, x+0.1
						for i := 0; i < 60; i++ {
							if mid := (lo + hi) / 2; math.Jn(order, lo)*math.Jn(order, mid) <= 0 {
								hi = mid
							} else {
								lo = mid
							}
						}
						return lo
					}
				}
			}
		case "defint":
			name, lo, hi := n.Args[1].(*ast.Symbol).Name, val(n.Args[2]), val(n.Args[3])
			const steps = 400
			sum := 0.0
			for i := 0; i <= steps; i++ {
				w := 2.0 + 2*float64(i%2)
				if i == 0 || i == steps {
					w = 1
				}
				sum += w * besselFormulaValue(t, n.Args[0], map[string]float64{name: lo + (hi-lo)*float64(i)/steps})
			}
			return sum * (hi - lo) / (3 * steps)
		}
	}
	t.Fatalf("cannot evaluate %s", ast.Format(e))
	return 0
}

// besselOutputField parses the line "name = ..." of an expansion.
func besselOutputField(t *testing.T, out, name string) ast.Expr {
	t.Helper()
	for _, line := range strings.Split(out, "\n") {
		if text, ok := strings.CutPrefix(line, name+" = "); ok {
			e, err := parseStandaloneExpr(text)
			if err != nil {
				t.Fatalf("%s: %v", line, err)
			}
			return e
		}
	}
	t.Fatalf("no field %s in\n%s", name, out)
	return nil
}

func TestFourierBesselCoefficientValues(t *testing.T) {
	for f, want := range map[string][2]float64{
		"1":       {1.601974697, -1.064799258},
		"r*(r-1)": {-0.323502838, 0.208466362},
	} {
		out, err := FourierBesselString(f, "r", "2")
		if err != nil {
			t.Fatal(err)
		}
		for i, w := range want {
			for _, name := range []string{"coeff_%d_formula", "coeff_%d"} {
				name = fmt.Sprintf(name, i+1)
				if got := besselFormulaValue(t, besselOutputField(t, out, name), nil); math.Abs(got-w) > 1e-8 {
					t.Errorf("fourier_bessel(%s): %s is %.10f, want %.9f", f, name, got, w)
				}
			}
		}
	}
}

// TestOrthogonalExpandBesselReproducesBasis: the coefficients of a basis function are 1 and 0, so
// the partial sum is the function itself and the printed norm is the integral it stands for. The
// intervals include right endpoints that need parentheses before "^2".
func TestOrthogonalExpandBesselReproducesBasis(t *testing.T) {
	for _, upper := range []struct {
		text  string
		value float64
	}{{"1", 1}, {"2", 2}, {"3/2", 1.5}, {"1/2", 0.5}, {"1+1/4", 1.25}} {
		for order := 0; order <= 2; order++ {
			f := fmt.Sprintf("BesselJ(%d, besselj_zero(%d, 2)*x/(%s))", order, order, upper.text)
			out, err := OrthogonalExpandString(f, fmt.Sprintf("bessel(%d)", order), "x", "0", upper.text, "2")
			if err != nil {
				t.Fatal(err)
			}
			for name, want := range map[string]float64{"coeff_1_formula": 0, "coeff_2_formula": 1} {
				if got := besselFormulaValue(t, besselOutputField(t, out, name), nil); math.Abs(got-want) > 1e-8 {
					t.Errorf("%s on [0, %s]: %s is %.10f, want %g", f, upper.text, name, got, want)
				}
			}
			at := map[string]float64{"x": 0.3 * upper.value, "n": 2}
			basis := besselFormulaValue(t, besselOutputField(t, out, "basis_2"), at)
			if sum := besselFormulaValue(t, besselOutputField(t, out, "partial_sum_2"), at); math.Abs(sum-basis) > 1e-8 {
				t.Errorf("%s on [0, %s]: partial sum %.10f, function %.10f", f, upper.text, sum, basis)
			}
			square := fmt.Sprintf("defint(x*(%s)^2, x, 0, %s)", f, upper.text)
			e, err := parseStandaloneExpr(square)
			if err != nil {
				t.Fatal(err)
			}
			norm := besselFormulaValue(t, besselOutputField(t, out, "normalization"), at)
			if want := besselFormulaValue(t, e, at); math.Abs(norm-want) > 1e-8 {
				t.Errorf("%s on [0, %s]: norm %.10f, integral %.10f", f, upper.text, norm, want)
			}
		}
	}
}

// TestSturmLiouvilleBesselNormalization: the norm on [0, 3/2] is ((3/2)^2/2)*J_1(j_n)^2.
func TestSturmLiouvilleBesselNormalization(t *testing.T) {
	for upper, want := range map[string]string{
		"2":   "j_n*x/2)^2, x, 0, 2) = (2^2/2)*",
		"3/2": "j_n*x/(3/2))^2, x, 0, 3/2) = ((3/2)^2/2)*",
	} {
		got, err := SturmLiouvilleSolveString("-(diff(x*diff(y(x), x), x))", "x", "[regular, dirichlet]", "x", "0", upper)
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(got, want) {
			t.Errorf("missing %q in output:\n%s", want, got)
		}
	}
}
