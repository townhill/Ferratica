package cmd

import "testing"

func TestParseSimplifyArgsRepl_FunctionFormWithTrace(t *testing.T) {
	expr, varName, trace, matched, err := parseSimplifyArgsRepl("simplify((x^2-1)/(x-1), x, trace)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected simplify input to match")
	}
	if expr != "(x^2-1)/(x-1)" || varName != "x" || !trace {
		t.Fatalf("unexpected parse result: expr=%q var=%q trace=%v", expr, varName, trace)
	}
}

func TestParseSimplifyArgsRepl_AliasSpaceForm(t *testing.T) {
	expr, varName, trace, matched, err := parseSimplifyArgsRepl("simp (x^2-1)/(x-1)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !matched {
		t.Fatalf("expected simp input to match")
	}
	if expr != "(x^2-1)/(x-1)" || varName != "x" || trace {
		t.Fatalf("unexpected parse result: expr=%q var=%q trace=%v", expr, varName, trace)
	}
}

func TestParseSimplifyArgsRepl_NotMatchedForIntegralInput(t *testing.T) {
	_, _, _, matched, err := parseSimplifyArgsRepl("int(x^2, x)")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if matched {
		t.Fatalf("did not expect simplify parser to match integral input")
	}
}
