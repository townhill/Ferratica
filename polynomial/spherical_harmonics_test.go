package polynomial

import (
	"strings"
	"testing"
)

func TestHarmonicDimensionString(t *testing.T) {
	got, err := HarmonicDimensionString("3", "3")
	if err != nil {
		t.Fatalf("HarmonicDimensionString returned error: %v", err)
	}
	for _, want := range []string{
		"homogeneous_polynomial_dimension = 10",
		"harmonic_dimension = 7",
		"binomial(n+k-1,k) - binomial(n+k-3,k-2)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HarmonicDimensionString("4", "2")
	if err != nil {
		t.Fatalf("HarmonicDimensionString S1 returned error: %v", err)
	}
	if !strings.Contains(got, "harmonic_dimension = 2") {
		t.Fatalf("expected S1 degree dimension 2, got:\n%s", got)
	}
}

func TestHarmonicPolynomialDataString(t *testing.T) {
	got, err := HarmonicPolynomialDataString("x^2 - y^2", "[x,y]")
	if err != nil {
		t.Fatalf("HarmonicPolynomialDataString returned error: %v", err)
	}
	for _, want := range []string{
		"is_polynomial = true",
		"is_homogeneous = true",
		"is_harmonic = true",
		"degree = 2",
		"sphere_restriction = spherical harmonic of degree 2 on S^(1)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = HarmonicPolynomialDataString("x^2 + y^2", "[x,y]")
	if err != nil {
		t.Fatalf("HarmonicPolynomialDataString nonharmonic returned error: %v", err)
	}
	if !strings.Contains(got, "is_harmonic = false") {
		t.Fatalf("expected nonharmonic diagnostic, got:\n%s", got)
	}
}

func TestSphericalHarmonicString(t *testing.T) {
	cases := []struct {
		name string
		args []string
		want []string
	}{
		{
			name: "constant mode",
			args: []string{"0", "0", "theta", "phi"},
			want: []string{"sqrt(1/(4*pi))"},
		},
		{
			name: "zonal first mode",
			args: []string{"1", "0", "theta", "phi"},
			want: []string{"sqrt(3/(4*pi))", "cos(theta)"},
		},
		{
			name: "order one mode",
			args: []string{"1", "1", "theta", "phi"},
			want: []string{"sqrt(3/(8*pi))", "cos(theta)^2", "exp(i*phi)"},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := SphericalHarmonicString(tc.args[0], tc.args[1], tc.args[2:]...)
			if err != nil {
				t.Fatalf("SphericalHarmonicString returned error: %v", err)
			}
			for _, want := range tc.want {
				if !containsIgnoringSpaces(got, want) {
					t.Fatalf("expected %q in %q", want, got)
				}
			}
		})
	}
}

func TestSphericalHarmonicDataString(t *testing.T) {
	got, err := SphericalHarmonicDataString("2", "-1")
	if err != nil {
		t.Fatalf("SphericalHarmonicDataString returned error: %v", err)
	}
	for _, want := range []string{
		"degree_space_dimension = 5",
		"laplace_beltrami_eigenvalue = -6",
		"orthogonality =",
		"addition_theorem =",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestSphericalAdditionAndFunkHeckeStrings(t *testing.T) {
	orth, err := SphericalOrthogonalityString("2", "3")
	if err != nil {
		t.Fatalf("SphericalOrthogonalityString returned error: %v", err)
	}
	for _, want := range []string{"dimension = c_{k,n} = 5", "delta_{k,k'}*delta_{j,j'}"} {
		if !strings.Contains(orth, want) {
			t.Fatalf("expected %q in orthogonality output:\n%s", want, orth)
		}
	}

	action, err := SphericalOrthogonalActionString("2", "3")
	if err != nil {
		t.Fatalf("SphericalOrthogonalActionString returned error: %v", err)
	}
	for _, want := range []string{"O*O^T = I", "A^k(O) is an orthogonal", "preserves each degree-k harmonic subspace"} {
		if !strings.Contains(action, want) {
			t.Fatalf("expected %q in action output:\n%s", want, action)
		}
	}

	addition, err := SphericalAdditionTheoremString("2")
	if err != nil {
		t.Fatalf("SphericalAdditionTheoremString returned error: %v", err)
	}
	for _, want := range []string{"5/(4*pi)", "P_2(cos_gamma)", "cos(theta)*cos(theta0)"} {
		if !strings.Contains(addition, want) {
			t.Fatalf("expected %q in addition theorem output:\n%s", want, addition)
		}
	}

	funk, err := FunkHeckeFormulaString("2", "3")
	if err != nil {
		t.Fatalf("FunkHeckeFormulaString returned error: %v", err)
	}
	for _, want := range []string{"lambda_2", "C_2^(1/2)", "omega_2"} {
		if !strings.Contains(funk, want) {
			t.Fatalf("expected %q in Funk-Hecke output:\n%s", want, funk)
		}
	}
}

func TestSphericalPoissonDirichletAndFourierStrings(t *testing.T) {
	poisson, err := SphericalPoissonKernelString("3")
	if err != nil {
		t.Fatalf("SphericalPoissonKernelString returned error: %v", err)
	}
	for _, want := range []string{"Poisson kernel", "zonal_harmonic_k", "C_k^(1/2)"} {
		if !strings.Contains(poisson, want) {
			t.Fatalf("expected %q in Poisson output:\n%s", want, poisson)
		}
	}

	disk, err := SphericalPoissonKernelString("2")
	if err != nil {
		t.Fatalf("SphericalPoissonKernelString disk returned error: %v", err)
	}
	if !strings.Contains(disk, "1 + 2*sum") {
		t.Fatalf("expected disk Fourier series in output:\n%s", disk)
	}

	dirichlet, err := SphericalDirichletFormulaString("3")
	if err != nil {
		t.Fatalf("SphericalDirichletFormulaString returned error: %v", err)
	}
	if !strings.Contains(dirichlet, "harmonic inside the ball") {
		t.Fatalf("expected harmonic property in output:\n%s", dirichlet)
	}

	fourier, err := SphericalFourierTransformFormulaString("2", "3")
	if err != nil {
		t.Fatalf("SphericalFourierTransformFormulaString returned error: %v", err)
	}
	for _, want := range []string{"F0(|y|)*S_k(eta)", "J_(2 - 1 + 3/2)", "2*pi*i^2"} {
		if !strings.Contains(fourier, want) {
			t.Fatalf("expected %q in spherical Fourier output:\n%s", want, fourier)
		}
	}

	gaussian, err := SphericalGaussianFourierEigenString("3")
	if err != nil {
		t.Fatalf("SphericalGaussianFourierEigenString returned error: %v", err)
	}
	if !strings.Contains(gaussian, "i^3*exp(-pi*|y|^2)*S_3(y)") {
		t.Fatalf("expected Gaussian Fourier eigenidentity, got:\n%s", gaussian)
	}
}

func TestSU2RepresentationDataString(t *testing.T) {
	got, err := SU2RepresentationDataString("3/2")
	if err != nil {
		t.Fatalf("SU2RepresentationDataString returned error: %v", err)
	}
	for _, want := range []string{
		"group = SU(2)",
		"dimension = 4",
		"half_integer = true",
		"JacobiP",
		"SO(3)",
	} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}
