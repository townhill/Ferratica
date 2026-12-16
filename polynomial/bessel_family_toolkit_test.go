package polynomial

import (
	"strings"
	"testing"
)

func TestBesselFamilyDataString(t *testing.T) {
	got, err := BesselFamilyDataString("H1", "nu", "z")
	if err != nil {
		t.Fatalf("BesselFamilyDataString(H1) returned error: %v", err)
	}
	for _, want := range []string{"HankelH1(nu, z)", "connection_hankel", "wronskians", "NIST DLMF 10.2"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}

	got, err = BesselFamilyDataString("K", "nu", "z")
	if err != nil {
		t.Fatalf("BesselFamilyDataString(K) returned error: %v", err)
	}
	for _, want := range []string{"modified", "BesselK(nu,z)", "derivative_K", "10.25"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in output:\n%s", want, got)
		}
	}
}

func TestBesselAsymptoticZeroSphericalKelvinAndTransform(t *testing.T) {
	got, err := BesselAsymptoticString("J", "nu", "z")
	if err != nil {
		t.Fatalf("BesselAsymptoticString returned error: %v", err)
	}
	if !strings.Contains(got, "sqrt(2/(pi*z))*cos") || !strings.Contains(got, "a_k(nu)") {
		t.Fatalf("unexpected Bessel asymptotic output:\n%s", got)
	}

	got, err = BesselZeroDataString("Y", "nu")
	if err != nil {
		t.Fatalf("BesselZeroDataString returned error: %v", err)
	}
	if !strings.Contains(got, "y_{nu,n}") || !strings.Contains(got, "interlace") {
		t.Fatalf("unexpected Bessel zero output:\n%s", got)
	}

	got, err = SphericalBesselDataString("j", "n", "z")
	if err != nil {
		t.Fatalf("SphericalBesselDataString returned error: %v", err)
	}
	if !strings.Contains(got, "SphericalBesselJ(n,z)") || !strings.Contains(got, "BesselJ(n+1/2,z)") {
		t.Fatalf("unexpected spherical Bessel output:\n%s", got)
	}

	got, err = KelvinFunctionDataString("all", "nu", "x")
	if err != nil {
		t.Fatalf("KelvinFunctionDataString returned error: %v", err)
	}
	if !strings.Contains(got, "KelvinBer") || !strings.Contains(got, "fourth_order_real_ode") {
		t.Fatalf("unexpected Kelvin output:\n%s", got)
	}

	got, err = HankelTransformDataString("nu")
	if err != nil {
		t.Fatalf("HankelTransformDataString returned error: %v", err)
	}
	if !strings.Contains(got, "BesselJ(nu,x*y)") || !strings.Contains(got, "inverse") {
		t.Fatalf("unexpected Hankel transform output:\n%s", got)
	}
}

func TestDifferentiateBesselYAndHankel(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want []string
	}{
		{"BesselY(a,x)", []string{"BesselY(a - 1, x)", "BesselY(a + 1, x)"}},
		{"HankelH1(a,x)", []string{"HankelH1(a - 1, x)", "HankelH1(a + 1, x)"}},
		{"HankelH2(a,x)", []string{"HankelH2(a - 1, x)", "HankelH2(a + 1, x)"}},
	} {
		got, err := DifferentiateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("DifferentiateString(%s) returned error: %v", tc.expr, err)
		}
		for _, want := range tc.want {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in derivative %q", want, got)
			}
		}
	}
}
