package polynomial

import (
	"strings"
	"testing"
)

func TestSpecialFunctionRegistryString(t *testing.T) {
	got, err := SpecialFunctionRegistryString()
	if err != nil {
		t.Fatalf("SpecialFunctionRegistryString returned error: %v", err)
	}
	for _, want := range []string{"NIST special-function identity registry", "BesselJ", "Hypergeometric2F1", "MeijerG", "Gamma", "GammaInc", "Erf", "VoigtU"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in registry output:\n%s", want, got)
		}
	}

	got, err = SpecialFunctionRegistryString("hyp2f1")
	if err != nil {
		t.Fatalf("SpecialFunctionRegistryString(hyp2f1) returned error: %v", err)
	}
	for _, want := range []string{"canonical = Hypergeometric2F1", "z*(1-z)*w''", "a*b/c"} {
		if !strings.Contains(got, want) {
			t.Fatalf("expected %q in Hypergeometric2F1 output:\n%s", want, got)
		}
	}
}

func TestSpecialFunctionRegistryGammaErrorFamilies(t *testing.T) {
	cases := []struct {
		name  string
		wants []string
	}{
		{"Gamma", []string{"canonical = Gamma", "Gamma(z+1)=z*Gamma(z)", "residue (-1)^n/n!"}},
		{"Digamma", []string{"canonical = Digamma", "Digamma(z+1)=Digamma(z)+1/z", "PolyGamma(1,z)"}},
		{"Beta", []string{"canonical = Beta", "Gamma(a)*Gamma(b)/Gamma(a+b)", "int_0^1"}},
		{"GammaInc", []string{"canonical = GammaInc", "d/dz GammaInc(a,z)", "GammaInc(0,z)=E1(z)"}},
		{"IncompleteBeta", []string{"canonical = IncompleteBeta", "2F1", "d/dx IncompleteBeta"}},
		{"ExpIntegralE", []string{"canonical = ExpIntegralE", "E_p(z)=z^(p-1)*GammaInc", "d/dz E_p(z)=-E_(p-1)(z)"}},
		{"Erf", []string{"canonical = Erf", "d/dz erf(z)", "FaddeevaW"}},
		{"Fresnel", []string{"canonical = Fresnel", "FresnelC", "erf"}},
		{"DawsonF", []string{"canonical = DawsonF", "1-2*z*DawsonF(z)", "entire"}},
		{"VoigtU", []string{"canonical = VoigtU", "VoigtU(x,t)+i*VoigtV(x,t)", "erfc"}},
		{"QGamma", []string{"canonical = QGamma", "Gamma_q(z+1)", "q-shifted"}},
	}
	for _, tc := range cases {
		got, err := SpecialFunctionRegistryString(tc.name)
		if err != nil {
			t.Fatalf("SpecialFunctionRegistryString(%s) returned error: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in %s output:\n%s", want, tc.name, got)
			}
		}
	}
}

func TestSpecialFunctionDerivativeGammaErrorFamilies(t *testing.T) {
	cases := []struct {
		expr  string
		wants []string
	}{
		{"GammaInc(a,x)", []string{"-exp(-x)*exp(log(x)*a-log(x))"}},
		{"gamma(a,x)", []string{"exp(-x)*exp(log(x)*a-log(x))"}},
		{"IncompleteBeta(a,b,x)", []string{"exp(log(1-x)*b-log(1-x))*exp(log(x)*a-log(x))"}},
		{"RegularizedIncompleteBeta(a,b,x)", []string{"/Beta(a,b)"}},
		{"ExpIntegralE(p,x)", []string{"-ExpIntegralE(p-1,x)"}},
		{"E1(x)", []string{"-exp(-x)/x"}},
		{"Ein(x)", []string{"(1-exp(-x))/x"}},
		{"Ci(x)", []string{"1-tan((1/2)*x)^2", "x*tan((1/2)*x)^2+x"}},
		{"FresnelC(x)", []string{"cos((1/2)*x^2*pi)"}},
		{"FresnelS(x)", []string{"sin((1/2)*x^2*pi)"}},
		{"DawsonF(x)", []string{"1-2*x*DawsonF(x)"}},
		{"erfi(x)", []string{"2*exp(x^2)", "/sqrt(pi)"}},
		{"Beta(x,y)", []string{"Beta(x,y)", "Digamma(x)-Digamma(x+y)"}},
	}
	for _, tc := range cases {
		got, err := DifferentiateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("DifferentiateString(%s) returned error: %v", tc.expr, err)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tc.wants {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("expected derivative of %s to contain %q, got %q", tc.expr, want, got)
			}
		}
	}
}

func TestSpecialFunctionRegistryZetaRelatedFamilies(t *testing.T) {
	cases := []struct {
		name  string
		wants []string
	}{
		{"Zeta", []string{"canonical = Zeta", "Zeta(s)=sum", "Zeta(s)=PolyLog(s,1)"}},
		{"HurwitzZeta", []string{"canonical = HurwitzZeta", "HurwitzZeta(s,a)=sum", "d/da HurwitzZeta"}},
		{"PolyLog", []string{"canonical = PolyLog", "PolyLog(s,z)=sum", "PolyLog(s,1)=Zeta(s)"}},
		{"PeriodicZeta", []string{"canonical = PeriodicZeta", "PeriodicZeta(x,s)=sum", "PolyLog(s,exp"}},
		{"LerchPhi", []string{"canonical = LerchPhi", "LerchPhi(z,s,a)=sum", "PolyLog(s,z)=z*LerchPhi"}},
		{"DirichletL", []string{"canonical = DirichletL", "DirichletL(s,chi)=sum", "HurwitzZeta(s,r/k)"}},
	}
	for _, tc := range cases {
		got, err := SpecialFunctionRegistryString(tc.name)
		if err != nil {
			t.Fatalf("SpecialFunctionRegistryString(%s) returned error: %v", tc.name, err)
		}
		for _, want := range tc.wants {
			if !strings.Contains(got, want) {
				t.Fatalf("expected %q in %s output:\n%s", want, tc.name, got)
			}
		}
	}
}

func TestSpecialFunctionDerivativeZetaRelatedFamilies(t *testing.T) {
	cases := []struct {
		expr  string
		wants []string
	}{
		{"zeta(x)", []string{"ZetaPrime(x)"}},
		{"HurwitzZeta(2,x)", []string{"-2*HurwitzZeta(3,x)"}},
		{"PolyLog(3,x)", []string{"PolyLog(2,x)/x"}},
		{"LerchPhi(x,3,a)", []string{"LerchPhi(x,2,a)", "a*LerchPhi(x,3,a)", "/x"}},
		{"DirichletL(x,chi)", []string{"DirichletLPrime(x,chi)"}},
	}
	for _, tc := range cases {
		got, err := DifferentiateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("DifferentiateString(%s) returned error: %v", tc.expr, err)
		}
		compact := strings.ReplaceAll(got, " ", "")
		for _, want := range tc.wants {
			if !strings.Contains(compact, strings.ReplaceAll(want, " ", "")) {
				t.Fatalf("expected derivative of %s to contain %q, got %q", tc.expr, want, got)
			}
		}
	}
}

func TestSpecialFunctionIdentityAndAliases(t *testing.T) {
	got, err := SpecialFunctionIdentityString("BesselJ", "derivative")
	if err != nil {
		t.Fatalf("SpecialFunctionIdentityString returned error: %v", err)
	}
	if !strings.Contains(got, "d/dz J_nu(z)") || !strings.Contains(got, "BesselJ") {
		t.Fatalf("unexpected derivative identity output:\n%s", got)
	}

	got, err = SpecialFunctionAliasesString("meijer_g")
	if err != nil {
		t.Fatalf("SpecialFunctionAliasesString returned error: %v", err)
	}
	if !strings.Contains(got, "canonical = MeijerG") || !strings.Contains(got, "meijerg") {
		t.Fatalf("unexpected alias output:\n%s", got)
	}
}

func TestSpecialFunctionRegistryCanonicalizesOutput(t *testing.T) {
	got, err := DifferentiateString("hankel_h1(a,x)", "x")
	if err != nil {
		t.Fatalf("DifferentiateString returned error: %v", err)
	}
	if !strings.Contains(got, "HankelH1(a - 1, x)") || !strings.Contains(got, "HankelH1(a + 1, x)") {
		t.Fatalf("expected registry-canonical Hankel output, got %q", got)
	}
}
