package cmd

import "testing"

func TestParseSetDecimalPlacesRepl(t *testing.T) {
	dp, handled, err := parseSetDecimalPlacesRepl("set decimal places = 50")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if dp != 50 {
		t.Fatalf("expected 50, got %d", dp)
	}
}

func TestParseSetDecimalPlacesRepl_AliasPrecision(t *testing.T) {
	dp, handled, err := parseSetDecimalPlacesRepl("set precision = 80")
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if dp != 80 {
		t.Fatalf("expected 80, got %d", dp)
	}
}

func TestParseSetDecimalPlacesRepl_Invalid(t *testing.T) {
	_, handled, err := parseSetDecimalPlacesRepl("set decimal places = 0")
	if !handled {
		t.Fatalf("expected command to be handled")
	}
	if err == nil {
		t.Fatalf("expected validation error")
	}
}
