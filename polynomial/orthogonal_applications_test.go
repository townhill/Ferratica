package polynomial

import (
	"strings"
	"testing"
)

func TestOrthogonalApplicationsConnectionAndLinearization(t *testing.T) {
	out, err := JacobiConnectionCoeffString("3", "1", "alpha", "beta", "gamma", "delta")
	if err != nil {
		t.Fatalf("JacobiConnectionCoeffString error: %v", err)
	}
	for _, want := range []string{"coefficient_c_3_1", "3F2(-3+1", "Lemma 7.1.1"} {
		if !strings.Contains(out, want) {
			t.Fatalf("JacobiConnectionCoeffString missing %q in:\n%s", want, out)
		}
	}

	out, err = GegenbauerConnectionString("4", "lambda", "mu")
	if err != nil {
		t.Fatalf("GegenbauerConnectionString error: %v", err)
	}
	for _, want := range []string{"expanded_n_4", "C_4^mu(x)", "C_2^mu(x)", "C_0^mu(x)", "Theorem 7.1.4'"} {
		if !strings.Contains(out, want) {
			t.Fatalf("GegenbauerConnectionString missing %q in:\n%s", want, out)
		}
	}

	out, err = LaguerreConnectionString("3", "beta", "alpha")
	if err != nil {
		t.Fatalf("LaguerreConnectionString error: %v", err)
	}
	for _, want := range []string{"expanded_n_3", "L_0^alpha(x)", "L_3^alpha(x)", "(7.1.3)"} {
		if !strings.Contains(out, want) {
			t.Fatalf("LaguerreConnectionString missing %q in:\n%s", want, out)
		}
	}

	out, err = HermiteLinearizationString("2", "3")
	if err != nil {
		t.Fatalf("HermiteLinearizationString error: %v", err)
	}
	for _, want := range []string{"H_2(x)*H_3(x)", "H_5(x)", "12*H_3(x)", "24*H_1(x)"} {
		if !strings.Contains(out, want) {
			t.Fatalf("HermiteLinearizationString missing %q in:\n%s", want, out)
		}
	}
}

func TestOrthogonalApplicationsPositivityAndWilsonData(t *testing.T) {
	call := func(fn func() (string, error)) string {
		t.Helper()
		s, err := fn()
		if err != nil {
			t.Fatalf("unexpected error: %v", err)
		}
		return s
	}
	checks := []struct {
		name string
		got  string
		want []string
	}{
		{
			name: "WilsonRecurrenceDataString",
			got:  call(func() (string, error) { return WilsonRecurrenceDataString("a", "b", "c", "d") }),
			want: []string{"family = Wilson polynomials", "A_n =", "C_n =", "(3.8.1)-(3.8.3)"},
		},
		{
			name: "UltrasphericalPositiveSumString",
			got:  call(func() (string, error) { return UltrasphericalPositiveSumString("n", "nu", "x") }),
			want: []string{"Kogbetliantz", "positivity = sum >= 0", "Corollary 7.6.4"},
		},
		{
			name: "VietorisInequalityDataString",
			got:  call(VietorisInequalityDataString),
			want: []string{"Vietoris", "c_{2k}=c_{2k+1}", "sigma_n(x)"},
		},
		{
			name: "TuranTheoremDataString",
			got:  call(TuranTheoremDataString),
			want: []string{"Turan", "positivity transfer", "Theorem 7.5.1"},
		},
		{
			name: "AperyZeta3DataString",
			got:  call(AperyZeta3DataString),
			want: []string{"Beukers-Apery", "A_n+B_n*zeta(3)", "Theorem 7.7.2"},
		},
	}
	for _, tc := range checks {
		for _, want := range tc.want {
			if !strings.Contains(tc.got, want) {
				t.Fatalf("%s missing %q in:\n%s", tc.name, want, tc.got)
			}
		}
	}
}

func TestMatchingPolynomialString(t *testing.T) {
	out, err := MatchingPolynomialString("[(a,b),(b,c)]")
	if err != nil {
		t.Fatalf("MatchingPolynomialString path error: %v", err)
	}
	for _, want := range []string{"vertices = [a, b, c]", "p(G,1)=2", "alpha(G,x) = x^3 - 2*x"} {
		if !strings.Contains(out, want) {
			t.Fatalf("path matching polynomial missing %q in:\n%s", want, out)
		}
	}

	out, err = MatchingPolynomialString("[(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]")
	if err != nil {
		t.Fatalf("MatchingPolynomialString K4 error: %v", err)
	}
	for _, want := range []string{"p(G,2)=3", "alpha(G,x) = x^4 - 6*x^2 + 3", "complete_graph_relation"} {
		if !strings.Contains(out, want) {
			t.Fatalf("K4 matching polynomial missing %q in:\n%s", want, out)
		}
	}
}
