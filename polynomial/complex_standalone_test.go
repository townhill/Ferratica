package polynomial

import (
	"strings"
	"testing"
)

func TestComplexStandalone_ModulusAndArgument(t *testing.T) {
	modulus, err := ModulusString("-1-i")
	if err != nil {
		t.Fatalf("unexpected modulus error: %v", err)
	}
	if modulus != "sqrt(2)" {
		t.Fatalf("unexpected modulus: %q", modulus)
	}

	arg, err := ComplexArgString("-1-i")
	if err != nil {
		t.Fatalf("unexpected arg error: %v", err)
	}
	if arg != "-3*pi/4" {
		t.Fatalf("unexpected principal argument: %q", arg)
	}
}

func TestComplexStandalone_PolarAndRoots(t *testing.T) {
	polar, err := PolarString("-1-i")
	if err != nil {
		t.Fatalf("unexpected polar error: %v", err)
	}
	if polar != "sqrt(2)*(cos(-3*pi/4) + i*sin(-3*pi/4))" {
		t.Fatalf("unexpected polar form: %q", polar)
	}

	root, err := RootString("i", "2")
	if err != nil {
		t.Fatalf("unexpected principal root error: %v", err)
	}
	if root != "cos(pi/4) + i*sin(pi/4)" {
		t.Fatalf("unexpected principal root: %q", root)
	}
}

func TestComplexStandalone_SymbolicCartesianForms(t *testing.T) {
	modulus, err := ModulusString("x+i")
	if err != nil {
		t.Fatalf("unexpected symbolic modulus error: %v", err)
	}
	if !matchesOneOfStandaloneForms(modulus, "sqrt(x^2+1)", "sqrt(x^2 + 1)") {
		t.Fatalf("unexpected symbolic modulus: %q", modulus)
	}

	arg, err := ComplexArgString("x+i*y")
	if err != nil {
		t.Fatalf("unexpected symbolic arg error: %v", err)
	}
	if arg != "Arg(x + i*y)" && arg != "Arg(x+i*y)" {
		t.Fatalf("unexpected symbolic arg: %q", arg)
	}

	polar, err := PolarString("x-i")
	if err != nil {
		t.Fatalf("unexpected symbolic polar error: %v", err)
	}
	if !strings.Contains(strings.ReplaceAll(polar, " ", ""), "sqrt(x^2+1)*(cos(Arg(x-i))+i*sin(Arg(x-i)))") {
		t.Fatalf("unexpected symbolic polar form: %q", polar)
	}
}

func TestComplexStandalone_PrincipalSqrtUsesAnalyticBranch(t *testing.T) {
	cases := []struct {
		name   string
		expr   string
		reWant []string
		imWant []string
	}{
		{name: "I", expr: "sqrt(i)", reWant: []string{"sqrt(2)/2", "sqrt(1/2)"}, imWant: []string{"sqrt(2)/2", "sqrt(1/2)"}},
		{name: "MinusI", expr: "sqrt(-i)", reWant: []string{"sqrt(2)/2", "sqrt(1/2)"}, imWant: []string{"-sqrt(2)/2", "-sqrt(1/2)"}},
		{name: "OnePlusI", expr: "sqrt(1+i)", reWant: []string{"sqrt((sqrt(2)+1)/2)", "sqrt((1/2)*sqrt(2)+1/2)", "sqrt((1/2)*sqrt(2) + 1/2)"}, imWant: []string{"sqrt((sqrt(2)-1)/2)", "sqrt((1/2)*sqrt(2)-1/2)", "sqrt((1/2)*sqrt(2) - 1/2)", "sqrt((1/2)*sqrt(2)-(1/2))", "sqrt((1/2)*sqrt(2) - (1/2))"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			re, err := ComplexRealPartString(tc.expr)
			if err != nil {
				t.Fatalf("unexpected real-part error: %v", err)
			}
			if !matchesOneOfStandaloneForms(re, tc.reWant...) {
				t.Fatalf("unexpected real part: got %q want one of %q", re, tc.reWant)
			}

			im, err := ComplexImagPartString(tc.expr)
			if err != nil {
				t.Fatalf("unexpected imag-part error: %v", err)
			}
			if !matchesOneOfStandaloneForms(im, tc.imWant...) {
				t.Fatalf("unexpected imag part: got %q want one of %q", im, tc.imWant)
			}
		})
	}
}

func matchesOneOfStandaloneForms(got string, wants ...string) bool {
	normGot := strings.ReplaceAll(got, " ", "")
	for _, want := range wants {
		if normGot == strings.ReplaceAll(want, " ", "") {
			return true
		}
	}
	return false
}

func TestComplexStandalone_RootsOfUnityOrdering(t *testing.T) {
	roots, err := RootsOfUnityString("4")
	if err != nil {
		t.Fatalf("unexpected roots of unity error: %v", err)
	}
	expected := []string{
		"cos(0) + i*sin(0)",
		"cos(pi/2) + i*sin(pi/2)",
		"cos(pi) + i*sin(pi)",
		"cos(3*pi/2) + i*sin(3*pi/2)",
	}
	for _, want := range expected {
		if !strings.Contains(roots, want) {
			t.Fatalf("unexpected roots of unity output %q missing %q", roots, want)
		}
	}
	if strings.Contains(roots, "1^(1/4)") {
		t.Fatalf("roots of unity should not keep a spurious radius factor: %q", roots)
	}
}
