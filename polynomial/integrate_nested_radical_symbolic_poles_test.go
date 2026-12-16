package polynomial

import (
	"math/cmplx"
	"testing"
)

// Ferratica-qxosg: nested radicals of the biquadratic split beside symbolic poles. The core did not finish on the
// parametric rows, and the numeric one was declined.
func TestNestedBiquadraticSymbolicPoles(t *testing.T) {
	for _, c := range []b09Case{
		{"sqrt(1/x+sqrt(1/x^2+a))/((c+d*x)*(e1+f*x))", "a,c,d,e1,f"},
		{"sqrt(1/x+sqrt(1/x^2+a))/((c+d*x)*(e1+f*x)*(g+h*x))", "a,c,d,e1,f,g,h"},
		{"sqrt(-x+sqrt(x)*sqrt(1+x))/((2+x)*sqrt(1+x))", ""},
		{"sqrt(-x+sqrt(x)*sqrt(1+x))/((c+x)*sqrt(1+x))", "c"},
		{"sqrt(x^2+sqrt(1+x^4))/((x^2+c)*sqrt(1+x^4))", "c"},
	} {
		t.Run(c.integrand, func(t *testing.T) {
			out, err := IntegrateExpr(c.integrand, "x", c.options())
			if err != nil {
				t.Fatal(err)
			}
			b09CheckAnswer(t, c, out, nestedBiquadraticMethod)
			if containsNamedSpecialFunction(out.Formatted) {
				t.Fatalf("an elementary integral became %s", out.Formatted)
			}
		})
	}
}

// w^2 = N/D is a conic when the factors of N*D with odd multiplicity have degree at most 2 in all.
func TestNestedBiquadraticGenusZero(t *testing.T) {
	n := &nrbTower{variable: "x"}
	for radicand, want := range map[string]bool{
		"a+b*x+c*x^2":               true,
		"(1+z*x)/x":                 true,
		"x/(1+x)^2":                 true,
		"(a+x)^3*(b+x)/(c+x)^2":     true, // (a+x)*(b+x) up to squares
		"(a+b*x^2)/x":               false,
		"x^3+z":                     false,
		"(a+x)*(b+x)/(c+x)":         false,
		"1/((1+x)*(2+x)*(3+x)*x^2)": false,
		"1/(x^2+z)":                 true,
		"a":                         true,
	} {
		if got := n.genusZero(mustParseRational(t, radicand)); got != want {
			t.Errorf("genusZero(%s) = %v, want %v", radicand, got, want)
		}
	}
}

func TestNestedBiquadraticModuloConstantRoots(t *testing.T) {
	for _, tc := range []struct{ in, want string }{ // want "" for a decline
		{"a*x+b", "a*x+b"},
		{"(x-sqrt(-c))*(x+sqrt(-c))", "x^2+c"},
		{"2*c+2*z*sqrt(-c)+(x-sqrt(-c))*(-4*sqrt(-c)+2*z)-2*(x-sqrt(-c))^2", "-2*x^2+2*z*x"},
		{"sqrt(a)^3*sqrt(a)*x+sqrt(b)^2", "a^2*x+b"},
		{"sqrt(a)*sqrt(b)*x", ""},
		{"x-sqrt(c)", ""},
		{"sqrt(x)^2", ""},
		{"sqrt(1+sqrt(c))^2*x", ""},
		{"x*sin(c)", ""},
	} {
		got, ok := nrbModuloConstantRoots(mustParseExpr(t, tc.in), "x")
		if ok != (tc.want != "") {
			t.Errorf("%s: ok = %v", tc.in, ok)
		} else if ok && !got.Sub(mustParseRational(t, tc.want)).Simplify().IsZero() {
			t.Errorf("%s = %v, want %s", tc.in, got, tc.want)
		}
	}
}

// The listed roots are the roots of the polynomial, all of them, at a parameter point.
func TestNestedBiquadraticRootSumRoots(t *testing.T) {
	env := map[string]complex128{"a": 1.3 + 0.2i, "b": 0.7 - 0.4i, "c": 2.1}
	for _, tc := range []struct {
		poly  string
		roots int // 0 for a decline
	}{
		{"a*z^2+b*z+c", 2},
		{"a*z^4+b*z^2+c", 4},
		{"(8192*a^2+16384)*z^4+256*z^2+1", 4},
		{"z^4+a*z+1", 0},
		{"z^4+z^3+1", 0},
		{"z^3-a", 0},
		{"a*z+1", 0},
	} {
		roots, ok := nrbRootSumRoots(numericRootSumBlock{zVar: "z", rootPoly: mustParseExpr(t, tc.poly)})
		if ok != (tc.roots > 0) || len(roots) != tc.roots {
			t.Errorf("%s: %d roots, ok = %v", tc.poly, len(roots), ok)
			continue
		}
		seen := []complex128{}
		for _, r := range roots {
			v, err := cdEval(r, "x", env)
			if err != nil {
				t.Fatal(err)
			}
			at, err := cdEval(substituteSymbolAST(mustParseExpr(t, tc.poly), "z", r), "x", env)
			if err != nil || cmplx.Abs(at.v) > 1e-10 {
				t.Errorf("%s at the root %s: %v %v", tc.poly, sfbpKey(r), at.v, err)
			}
			for _, w := range seen {
				if cmplx.Abs(w-v.v) < 1e-6 {
					t.Errorf("%s: the root %v is listed twice", tc.poly, w)
				}
			}
			seen = append(seen, v.v)
		}
	}
}

// expandQuadraticRootSums keeps its text, and a block it declines stays declined.
func TestExpandRootSums(t *testing.T) {
	// Σ z*log(x-z) over a*z^2+b has the derivative Σ z/(x-z) = x*p'(x)/p(x)-2.
	quadratic, ok := expandQuadraticRootSums("x + Σ_{z: a*z^2 + b = 0} z*log(x - z)")
	if !ok {
		t.Fatal("the quadratic sum is declined")
	}
	if ver := verifyHypergeometricAnswerByComplexAD("1+2*a*x^2/(a*x^2+b)-2", quadratic, "x"); !ver.Certifies() {
		t.Fatalf("%s: %s", quadratic, ver.Details)
	}
	if _, ok := expandQuadraticRootSums("Σ_{z: z^4 + a*z^2 + 1 = 0} z*log(x - z)"); ok {
		t.Error("a quartic is not a quadratic")
	}
	for _, sum := range []string{"Σ_{z: z^2 + sqrt(2)*z + 1 = 0} z*log(x - z)", "Σ_{z: z^2 + i*z + log(2) = 0} z*log(x - z)"} {
		want, ok := expandQuadraticRootSums(sum)
		if got, okN := expandRootSums(sum, nrbRootSumRoots); !ok || !okN || got != want {
			t.Errorf("%s: a quadratic with a coefficient outside Q(params) must expand as before, got %q", sum, got)
		}
	}
	quartic, ok := expandRootSums("Σ_{z: z^4 + a*z^2 + 1 = 0} z*log(x - z)", nrbRootSumRoots)
	if !ok {
		t.Fatal("the biquadratic sum is declined")
	}
	// The sum over the roots of z*log(x-z) has the derivative sum z/(x-z) = x*p'(x)/p(x) - 4.
	p := "(x*(4*x^3+2*a*x)/(x^4+a*x^2+1)-4)"
	if ver := verifyHypergeometricAnswerByComplexAD(p, quartic, "x"); !ver.Certifies() {
		t.Fatalf("%s: %s", quartic, ver.Details)
	}
}

// Full column rank at a point refutes the system over Q(params), but only when every symbol is a declared free parameter.
func TestInconsistentOverFreeParameters(t *testing.T) {
	matrix := func(rows ...[]string) *RFMatrix {
		m := NewRFMatrix(len(rows), len(rows[0]))
		for i, row := range rows {
			for j, e := range row {
				if e != "0" { // mustParseRational does not read a zero
					m.Set(i, j, mustParseRational(t, e))
				}
			}
		}
		return m
	}
	field := NewFieldBuilderWithParams("x", []string{"a", "b", "s"}).Field
	for _, tc := range []struct {
		name string
		aug  *RFMatrix
		want bool
	}{
		{"a*y = 1, b*y = 2", matrix([]string{"a", "1"}, []string{"b", "2"}), true},
		{"a*y = b, a^2*y = a*b", matrix([]string{"a", "b"}, []string{"a^2", "a*b"}), false},
		{"0*y = 0, 0*y = 1: rank 1 of 2 columns decides nothing here", matrix([]string{"0", "0"}, []string{"0", "1"}), false},
		{"an entry with the base variable", matrix([]string{"a", "1"}, []string{"x", "2"}), false},
		{"an undeclared symbol", matrix([]string{"a", "1"}, []string{"k", "2"}), false},
	} {
		if got := inconsistentOverFreeParameters(tc.aug, "x", field); got != tc.want {
			t.Errorf("%s: %v, want %v", tc.name, got, tc.want)
		}
	}
	// s*y = 1, a*y = s is inconsistent for a free s and solvable (y = 1/s) when s^2 = a, or when the builder's s is 2*a and
	// the second row reads 2*a*y = 1.
	aug := matrix([]string{"s", "1"}, []string{"a", "s"})
	if !inconsistentOverFreeParameters(aug, "x", field) {
		t.Error("with s free the system is inconsistent")
	}
	withRoot := NewFieldBuilderWithParams("x", []string{"a", "b"}).Field
	minPoly := NewPolyOverFieldMonomial("s", NewRationalOne(), 2).Sub(NewPolyOverFieldConst(mustParseRational(t, "a")))
	if err := withRoot.AddAlgebraicExtension(minPoly, "s"); err != nil {
		t.Fatal(err)
	}
	if inconsistentOverFreeParameters(aug, "x", withRoot) {
		t.Error("with s^2 = a the system has the solution y = 1/s")
	}
	builderConstant := NewFieldBuilderWithParams("x", []string{"a", "s"}).Field
	builderConstant.FreeParameters.noteBuilderConstant("s")
	if inconsistentOverFreeParameters(matrix([]string{"s", "1"}, []string{"2*a", "1"}), "x", builderConstant) {
		t.Error("with the builder constant s = 2*a the system has the solution y = 1/s")
	}
	if inconsistentOverFreeParameters(aug, "x", nil) || inconsistentOverFreeParameters(nil, "x", field) {
		t.Error("no field or no system decides nothing")
	}
}
