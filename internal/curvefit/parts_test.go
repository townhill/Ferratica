package curvefit

import (
	"math"
	"math/rand"
	"reflect"
	"slices"
	"testing"
)

func TestCertainDigitsText(t *testing.T) {
	for _, tc := range []struct {
		v, bound float64
		want     string
	}{
		{3.01004580123, 4e-9, "3.01004580"}, {-0.7011379641, 4e-10, "-0.701137964"}, {212, 0.4, "212"}, {212, 4e-3, "212.00"},
		{123456, 400, "1.23*10^5"}, {1.25e-7, 4e-10, "1.25*10^-7"}, {-4.26e-41, 4e-43, "-4.3*10^-41"}, {0.000012347, 4e-9, "0.00001235"},
		{1e-17, 1e-15, "0"}, {0, 0, "0"}, {9.9996, 4e-4, "10.00"}, {3, math.Inf(1), "0"}, {0.5, 0, "0.50000000000000000"},
	} {
		if got := certainDigits(tc.v, tc.bound); got != tc.want {
			t.Errorf("certainDigits(%v, %v) = %s, want %s", tc.v, tc.bound, got, tc.want)
		}
	}
}

func TestSubstituteText(t *testing.T) {
	for _, tc := range []struct {
		model, values, want string
	}{
		{"a*exp(-k*x)", "3.0100,0.70", "3.0100*exp(-0.70*x)"},
		{"a*exp(-k*x)", "-3.0100,-0.70", "-3.0100*exp(0.70*x)"},
		{"a+k*x", "-1.0,-2.50", "-1.0 - 2.50*x"},
		{"a-k*x^2", "1.0,-2.50", "1.0 + 2.50*x^2"},
		{"x^a*k^2+k^3", "-1.0,-2.0", "x^(-1.0)*2.0^2 - 2.0^3"},
		{"x^a/k", "1.2*10^-7,3.4*10^9", "x^(1.2*10^-7)/(3.4*10^9)"},
		{"x^a/k", "3/2,7/3", "x^(3/2)/(7/3)"},
		{"gamma(a)*a+gamma*k", "1.5,2.5", "gamma(1.5)*1.5 + gamma*2.5"},
	} {
		values := splitComma(tc.values)
		if got := substituteText(tc.model, []string{"a", "k"}, values); got != tc.want {
			t.Errorf("%s with %s: %s, want %s", tc.model, tc.values, got, tc.want)
		}
	}
	// A function and a parameter of one name.
	if got := substituteText("gamma(x)*gamma", []string{"gamma"}, []string{"2.5"}); got != "gamma(x)*2.5" {
		t.Errorf("gamma(x)*gamma: %s", got)
	}
}

func splitComma(s string) []string {
	for i := range s {
		if s[i] == ',' {
			return []string{s[:i], s[i+1:]}
		}
	}
	return []string{s}
}

// TestRoles: the units of the parameters, as exponents of those of x and of the values.
func TestRoles(t *testing.T) {
	for _, tc := range []struct {
		model, name string
		want        role
	}{
		{"a*exp(-k*x)", "k", role{exponents: []float64{-1, 0}, known: true}},
		{"a*exp(-k*x)", "a", role{exponents: []float64{0, 1}, known: true}},
		{"L/(1+exp(-k*(x-m)))", "m", role{exponents: []float64{1, 0}, known: true}},
		{"L/(1+exp(-k*(x-m)))", "k", role{exponents: []float64{-1, 0}, known: true}},
		{"L/(1+exp(-k*(x-m)))", "L", role{exponents: []float64{0, 1}, known: true}},
		{"a*exp(-(x-m)^2/(2*s^2))", "s", role{exponents: []float64{1, 0}, known: true}},
		{"a*sin(w*x+p)+c", "w", role{exponents: []float64{-1, 0}, known: true, periodic: true}},
		{"a*sin(w*x+p)+c", "p", role{exponents: []float64{0, 0}, known: true, periodic: true}},
		{"a*sin(w*x+p)+c", "c", role{exponents: []float64{0, 1}, known: true}},
		{"a*x/(b+x)", "b", role{exponents: []float64{1, 0}, known: true}},
		{"a*x^b", "b", role{exponents: []float64{0, 0}, known: true}},
		{"a*exp(-c*x^2)", "c", role{exponents: []float64{-2, 0}, known: true}},
		{"sqrt(a*x+b)", "b", role{exponents: []float64{0, 2}, known: true}},
	} {
		names := []string{"a", "b", "c", "k", "m", "p", "s", "w", "L"}
		got := rolesOf(tc.model, []string{"x"}, names)[slices.Index(names, tc.name)]
		if !reflect.DeepEqual(got, tc.want) {
			t.Errorf("%s in %s: %+v, want %+v", tc.name, tc.model, got, tc.want)
		}
	}
}

func TestSeparable(t *testing.T) {
	points := [][]float64{{1, 2}, {2, 3}, {3, 5}, {4, 4}, {5, 1}}
	for _, tc := range []struct {
		model, parameters string
		fixed             map[string]float64
		linear            []int
	}{
		{"a*sin(w*x+p)+c", "a,w,p,c", nil, []int{0, 3}},
		{"a*exp(-k*x)+b*exp(-c*x)", "a,k,b,c", nil, []int{0, 2}},
		{"a*exp(-k*x)+b*exp(-c*x)", "a,k,b,c", map[string]float64{"a": 1}, []int{2}},
		{"a*x/(b+x)", "a,b", nil, []int{0}},
		{"exp(a+b*x)", "a,b", nil, nil},
	} {
		m, err := newModel(inX(tc.model, tc.parameters, points))
		if err != nil {
			t.Fatal(err)
		}
		if linear, others := m.separable(tc.fixed); !slices.Equal(linear, tc.linear) || len(linear)+len(others) != len(m.Parameters) {
			t.Errorf("%s: %v enter linearly, want %v; others %v", tc.model, linear, tc.linear, others)
		}
	}
}

func TestLinearAlgebra(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	a := newColumns(12, 4)
	for j := range a {
		for i := range a[j] {
			a[j][i] = rng.NormFloat64()
		}
	}
	for i := range a[3] { // nearly dependent on the others
		a[3][i] = a[0][i] - 2*a[1][i] + 1e-9*a[3][i]
	}
	f := orthogonalize(a)
	for j := range a {
		for k := range a {
			want := 0.0
			if j == k {
				want = 1
			}
			if !near(dot(f.q[j], f.q[k]), want, 1e-15*4) {
				t.Errorf("columns %d and %d of Q: %v", j, k, dot(f.q[j], f.q[k]))
			}
		}
		for i := range a[j] {
			v := 0.0
			for k := range a {
				v += f.q[k][i] * f.r[k][j] * f.scale[j]
			}
			if !near(v, a[j][i], 1e-14) {
				t.Errorf("QRD differs from the matrix by %v", v-a[j][i])
			}
		}
	}
	sigma, v := singularValues(f.r)
	for k := range sigma { // |R v| = sigma
		image := make([]float64, 4)
		for i := range image {
			for j := range image {
				image[i] += f.r[i][j] * v[k][j]
			}
		}
		if !near(norm(image), sigma[k], 1e-15) {
			t.Errorf("singular value %v, but |R v| = %v", sigma[k], norm(image))
		}
	}
	if least := slices.Min(sigma); least > 1e-8 || least < 1e-11 {
		t.Errorf("the smallest singular value is %v", least)
	}
	lambda, vectors := symmetricEigen([][]float64{{2, 1, 0}, {1, 2, 1}, {0, 1, 2}})
	for k, l := range lambda {
		w := vectors[k]
		for i, got := range []float64{2*w[0] + w[1], w[0] + 2*w[1] + w[2], w[1] + 2*w[2]} {
			if !near(got, l*w[i], 1e-14) {
				t.Errorf("eigenvalue %v: %v", l, w)
			}
		}
	}
	slices.Sort(lambda)
	if !near(lambda[0], 2-math.Sqrt2, 1e-14) || !near(lambda[2], 2+math.Sqrt2, 1e-14) {
		t.Errorf("eigenvalues %v", lambda)
	}
	for _, scale := range []float64{1e-300, 1e-160, 1, 1e160, 1e300} {
		if got := norm([]float64{3 * scale, 0, -4 * scale}); !near(got/scale, 5, 1e-14) {
			t.Errorf("the length of (3, 0, -4)*%v is %v", scale, got)
		}
	}
	if got := dot([]float64{1e16, 1, -1e16}, []float64{1, 1, 1}); got != 1 {
		t.Errorf("the compensated sum of 1e16 + 1 - 1e16 is %v", got)
	}
}
