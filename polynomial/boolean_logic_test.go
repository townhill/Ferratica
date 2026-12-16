package polynomial

import (
	"strings"
	"testing"
)

func TestBooleanTruthTableAndSAT(t *testing.T) {
	table, err := BooleanTruthTableString("p -> q")
	if err != nil {
		t.Fatalf("BooleanTruthTableString returned error: %v", err)
	}
	for _, want := range []string{
		"vars=[p, q]",
		"{p=false, q=false => true}",
		"{p=true, q=false => false}",
	} {
		if !strings.Contains(table, want) {
			t.Fatalf("truth table %q missing %q", table, want)
		}
	}

	sat, err := BooleanSATString("(p | q) & !p")
	if err != nil {
		t.Fatalf("BooleanSATString returned error: %v", err)
	}
	if sat != "true; witness={p=false, q=true}" {
		t.Fatalf("BooleanSATString returned %q", sat)
	}

	unsat, err := BooleanSATString("p & !p")
	if err != nil {
		t.Fatalf("BooleanSATString returned error for contradiction: %v", err)
	}
	if unsat != "false" {
		t.Fatalf("BooleanSATString returned %q, want false", unsat)
	}
}

func TestBooleanNormalForms(t *testing.T) {
	cnf, err := BooleanCNFString("p -> q")
	if err != nil {
		t.Fatalf("BooleanCNFString returned error: %v", err)
	}
	if cnf != "(!p | q)" {
		t.Fatalf("BooleanCNFString returned %q, want (!p | q)", cnf)
	}

	dnf, err := BooleanDNFString("p & q")
	if err != nil {
		t.Fatalf("BooleanDNFString returned error: %v", err)
	}
	if dnf != "(p & q)" {
		t.Fatalf("BooleanDNFString returned %q, want (p & q)", dnf)
	}

	xorDNF, err := BooleanDNFString("p xor q")
	if err != nil {
		t.Fatalf("BooleanDNFString returned error for xor: %v", err)
	}
	want := "(!p & q) | (p & !q)"
	if xorDNF != want {
		t.Fatalf("BooleanDNFString returned %q, want %q", xorDNF, want)
	}
}

func TestBooleanSemanticChecks(t *testing.T) {
	for name, tc := range map[string]struct {
		fn   func() (string, error)
		want string
	}{
		"tautology": {
			fn: func() (string, error) { return BooleanTautologyString("p | !p") }, want: "true",
		},
		"not_tautology": {
			fn: func() (string, error) { return BooleanTautologyString("p & q") }, want: "false",
		},
		"contradiction": {
			fn: func() (string, error) { return BooleanContradictionString("p & !p") }, want: "true",
		},
		"implies": {
			fn: func() (string, error) { return BooleanImpliesString("p & q", "p") }, want: "true",
		},
		"equivalent": {
			fn: func() (string, error) { return BooleanEquivalentString("p -> q", "!p | q") }, want: "true",
		},
	} {
		got, err := tc.fn()
		if err != nil {
			t.Fatalf("%s returned error: %v", name, err)
		}
		if got != tc.want {
			t.Fatalf("%s returned %q, want %q", name, got, tc.want)
		}
	}
}

func TestBooleanSimplify(t *testing.T) {
	for input, want := range map[string]string{
		"(p & true) | false": "p",
		"p | !p":             "true",
		"p & !p":             "false",
		"!!p":                "p",
		"p -> false":         "!p",
	} {
		got, err := BooleanSimplifyString(input)
		if err != nil {
			t.Fatalf("BooleanSimplifyString(%q) returned error: %v", input, err)
		}
		if got != want {
			t.Fatalf("BooleanSimplifyString(%q) returned %q, want %q", input, got, want)
		}
	}
}

func TestBooleanVariableLimit(t *testing.T) {
	_, err := BooleanSATString("v1|v2|v3|v4|v5|v6|v7|v8|v9|v10|v11")
	if err == nil || !strings.Contains(err.Error(), "at most") {
		t.Fatalf("BooleanSATString large formula error = %v, want variable-limit error", err)
	}
}
