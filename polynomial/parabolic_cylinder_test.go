package polynomial

import (
	"strings"
	"testing"
)

func TestParabolicCylinderDataString(t *testing.T) {
	got, err := ParabolicCylinderDataString()
	if err != nil {
		t.Fatalf("ParabolicCylinderDataString returned error: %v", err)
	}
	for _, want := range []string{"ParabolicCylinderU", "ParabolicCylinderV", "ParabolicCylinderD", "ParabolicCylinderW"} {
		if !strings.Contains(got, want) {
			t.Fatalf("summary output missing %q:\n%s", want, got)
		}
	}

	cases := []struct {
		name  string
		args  []string
		wants []string
	}{
		{
			name:  "U",
			args:  []string{"U", "a", "z"},
			wants: []string{"canonical = ParabolicCylinderU", "HypergeometricU", "WhittakerW", "erfc", "BesselK"},
		},
		{
			name:  "D",
			args:  []string{"D", "nu", "z"},
			wants: []string{"canonical = ParabolicCylinderD", "D_nu(z)=ParabolicCylinderU(-1/2-nu,z)", "HermiteHe"},
		},
		{
			name:  "W",
			args:  []string{"W", "a", "x"},
			wants: []string{"canonical = ParabolicCylinderW", "w'' + (x^2/4 - a)*w = 0", "BesselJ", "W(a,-x)"},
		},
	}
	for _, tc := range cases {
		got, err := ParabolicCylinderDataString(tc.args...)
		if err != nil {
			t.Fatalf("ParabolicCylinderDataString(%s) returned error: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("%s data output missing %q:\n%s", tc.name, want, got)
			}
		}
	}
}

func TestParabolicCylinderRegistryAndIdentity(t *testing.T) {
	got, err := SpecialFunctionRegistryString("pcfu")
	if err != nil {
		t.Fatalf("SpecialFunctionRegistryString(pcfu) returned error: %v", err)
	}
	for _, want := range []string{"canonical = ParabolicCylinderU", "w'' - (z^2/4 + a)*w = 0", "HypergeometricU"} {
		if !strings.Contains(got, want) {
			t.Fatalf("registry output missing %q:\n%s", want, got)
		}
	}

	got, err = SpecialFunctionIdentityString("ParabolicCylinderU", "asymptotic")
	if err != nil {
		t.Fatalf("SpecialFunctionIdentityString returned error: %v", err)
	}
	for _, want := range []string{"U(a,z) ~ exp(-z^2/4)", "source"} {
		if !strings.Contains(got, want) {
			t.Fatalf("identity output missing %q:\n%s", want, got)
		}
	}
}

func TestParabolicCylinderDerivativeHooks(t *testing.T) {
	cases := []struct {
		expr  string
		wants []string
	}{
		{"ParabolicCylinderU(a,x)", []string{"ParabolicCylinderU(a,x)", "ParabolicCylinderU(a+1,x)", "(-x)/2"}},
		{"ParabolicCylinderV(a,x)", []string{"ParabolicCylinderV(a+1,x)", "x/2*ParabolicCylinderV(a,x)"}},
		{"ParabolicCylinderD(nu,x)", []string{"ParabolicCylinderD(nu,x)", "ParabolicCylinderD(nu+1,x)", "x/2"}},
		{"ParabolicCylinderW(a,x)", []string{"ParabolicCylinderWPrime(a,x)"}},
	}
	for _, tc := range cases {
		got, err := DifferentiateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("DifferentiateString(%s) returned error: %v", tc.expr, err)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tc.wants {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("derivative of %s missing %q:\n%s", tc.expr, want, got)
			}
		}
	}
}

func TestParabolicCylinderODERecognition(t *testing.T) {
	got, err := SpecialODEFamilyString("parabolic_cylinder")
	if err != nil {
		t.Fatalf("SpecialODEFamilyString returned error: %v", err)
	}
	for _, want := range []string{"Parabolic cylinder differential equation", "ParabolicCylinderU(a,z)", "ParabolicCylinderW(a,z)"} {
		if !strings.Contains(got, want) {
			t.Fatalf("family output missing %q:\n%s", want, got)
		}
	}

	got, err = ODEClassifyString("diff(y(x),x,2)-(x^2/4+a)*y(x)", "y", "x")
	if err != nil {
		t.Fatalf("ODEClassifyString U/V equation returned error: %v", err)
	}
	for _, want := range []string{"type = parabolic_cylinder", "ParabolicCylinderU(a,x)", "solution = not_requested"} {
		if !strings.Contains(got, want) {
			t.Fatalf("U/V ODE classification missing %q:\n%s", want, got)
		}
	}

	got, err = ODEClassifyString("diff(y(x),x,2)+(x^2/4-a)*y(x)", "y", "x")
	if err != nil {
		t.Fatalf("ODEClassifyString W equation returned error: %v", err)
	}
	for _, want := range []string{"type = parabolic_cylinder", "ParabolicCylinderW(a,x)", "solution = not_requested"} {
		if !strings.Contains(got, want) {
			t.Fatalf("W ODE classification missing %q:\n%s", want, got)
		}
	}
}
