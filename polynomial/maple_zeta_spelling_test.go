package polynomial

import "testing"

// TestMapleZetaSpelling: Maple's Zeta(0, s, a) is the Hurwitz zeta(s, a) (casbench bench F 630); a derivative in
// s, Zeta(n, s, a) with n != 0, is left as written and stays unsupported.
func TestMapleZetaSpelling(t *testing.T) {
	for _, tc := range []struct{ in, want string }{
		{"x^2*Zeta(0,s,a+b*x)", "x^2*zeta(s, a + b*x)"},
		{"zeta(0, s, x) + ZETA(0, 2, x)", "zeta(s, x) + zeta(2, x)"},
	} {
		got, ok := rewriteMapleZetaSpelling(tc.in)
		if !ok || got != tc.want {
			t.Errorf("%s: got (%q, %v), want %q", tc.in, got, ok, tc.want)
		}
	}
	for _, in := range []string{"Zeta(1, s, x)", "Zeta(s, x)", "zeta(x)", "x^2"} {
		if got, ok := rewriteMapleZetaSpelling(in); ok {
			t.Errorf("%s: rewritten to %q, want it left as written", in, got)
		}
	}
	maple, err := IntegrateString("x^2*Zeta(0,s,a+b*x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	hurwitz, err := IntegrateString("x^2*zeta(s,a+b*x)", "x")
	if err != nil {
		t.Fatal(err)
	}
	if maple != hurwitz || maple == "" {
		t.Errorf("Zeta(0, s, a) integrates to %q, zeta(s, a) to %q", maple, hurwitz)
	}
	if _, err := IntegrateString("x*Zeta(1,s,x)", "x"); err == nil {
		t.Error("Zeta(1, s, x), a derivative in s, was integrated; want it declined")
	}
}
