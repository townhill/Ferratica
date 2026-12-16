package polynomial

import (
	"strings"
	"testing"
)

func TestStruveLommelAngerDataString(t *testing.T) {
	cases := []struct {
		name  string
		call  func() (string, error)
		wants []string
	}{
		{"struve", func() (string, error) { return StruveFamilyDataString("H") }, []string{"canonical = StruveH", "w'' + (1/z)*w'", "Gamma(nu+1/2)", "BesselY"}},
		{"modified", func() (string, error) { return StruveFamilyDataString("L") }, []string{"canonical = ModifiedStruveL", "ModifiedStruveL(nu,z)", "BesselI", "sinh"}},
		{"lommel", func() (string, error) { return LommelFamilyDataString("s") }, []string{"canonical = LommelSmallS", "z^(mu-1)", "BesselJ", "AngerJ"}},
		{"anger", func() (string, error) { return AngerWeberFamilyDataString("J") }, []string{"canonical = AngerJ", "sin(pi*nu)", "BesselJ", "AssociatedAngerWeberA"}},
		{"weber", func() (string, error) { return AngerWeberFamilyDataString("E") }, []string{"canonical = WeberE", "cos(pi*nu)", "BesselY", "StruveH"}},
	}
	for _, tc := range cases {
		got, err := tc.call()
		if err != nil {
			t.Fatalf("%s data returned error: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("%s data missing %q:\n%s", tc.name, want, got)
			}
		}
	}
}

func TestStruveLommelAngerDerivativeHooks(t *testing.T) {
	cases := []struct {
		expr  string
		wants []string
	}{
		{"StruveH(nu,x)", []string{"StruveH(nu-1,x)", "StruveH(nu+1,x)", "gamma(nu+3/2)"}},
		{"ModifiedStruveL(nu,x)", []string{"ModifiedStruveL(nu-1,x)", "ModifiedStruveL(nu+1,x)", "gamma(nu+3/2)"}},
		{"AngerJ(nu,x)", []string{"AngerJ(nu-1,x)", "AngerJ(nu+1,x)"}},
		{"WeberE(nu,x)", []string{"WeberE(nu-1,x)", "WeberE(nu+1,x)"}},
		{"LommelSmallS(mu,nu,x)", []string{"LommelSmallSPrime(mu,nu,x)"}},
		{"AssociatedAngerWeberA(nu,x)", []string{"AssociatedAngerWeberAPrime(nu,x)"}},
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

func TestStruveLommelAngerSpecialODEFamilies(t *testing.T) {
	cases := []struct {
		name  string
		wants []string
	}{
		{"struve", []string{"Struve and modified Struve", "StruveH(nu,z)", "ModifiedStruveL(nu,z)"}},
		{"lommel", []string{"Lommel inhomogeneous Bessel equation", "LommelSmallS(mu,nu,z)", "BesselY"}},
		{"anger_weber", []string{"Anger-Weber", "AngerJ(nu,z)", "WeberE(nu,z)"}},
	}
	for _, tc := range cases {
		got, err := SpecialODEFamilyString(tc.name)
		if err != nil {
			t.Fatalf("SpecialODEFamilyString(%s) returned error: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("family %s missing %q:\n%s", tc.name, want, got)
			}
		}
	}
}
