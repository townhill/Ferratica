package polynomial

import (
	"strings"
	"testing"
)

func TestLegendrePString(t *testing.T) {
	got, err := LegendrePString("3", "x")
	if err != nil {
		t.Fatalf("LegendrePString returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "(5*x^3-3*x)/2", "x")
}

func TestAssociatedLegendreString(t *testing.T) {
	cases := []struct {
		name string
		args []string
		want string
	}{
		{name: "positive", args: []string{"2", "1", "x"}, want: "-3*x*sqrt(1-x^2)"},
		{name: "negative", args: []string{"1", "-1", "x"}, want: "(1/2)*sqrt(1-x^2)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := AssociatedLegendreString(tc.args[0], tc.args[1], tc.args[2])
			if err != nil {
				t.Fatalf("AssociatedLegendreString returned error: %v", err)
			}
			assertStandaloneEquivalent(t, got, tc.want, "x")
		})
	}
}

func TestLaguerreLString(t *testing.T) {
	got, err := LaguerreLString("3", "x")
	if err != nil {
		t.Fatalf("LaguerreLString returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "1 - 3*x + (3/2)*x^2 - (1/6)*x^3", "x")
}

func TestBesselJSeriesString(t *testing.T) {
	got, err := BesselJSeriesString("0", "x", "3")
	if err != nil {
		t.Fatalf("BesselJSeriesString returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "1 - x^2/4 + x^4/64 - x^6/2304", "x")

	symbolic, err := BesselJSeriesString("nu", "x", "1")
	if err != nil {
		t.Fatalf("BesselJSeriesString symbolic returned error: %v", err)
	}
	for _, want := range []string{"Gamma((nu)+1)", "((x)/2)^(nu+2)"} {
		if !containsIgnoringSpaces(symbolic, want) {
			t.Fatalf("expected symbolic BesselJ series to contain %q, got %q", want, symbolic)
		}
	}
}

func TestBesselYSeriesString(t *testing.T) {
	got, err := BesselYSeriesString("1", "x", "0")
	if err != nil {
		t.Fatalf("BesselYSeriesString returned error: %v", err)
	}
	assertStandaloneEquivalent(t, got, "-2/(pi*x) + (x/pi)*(log(x/2) - Digamma(1) - 1/2)", "x")

	neg, err := BesselYSeriesString("-1", "x", "0")
	if err != nil {
		t.Fatalf("BesselYSeriesString negative-order returned error: %v", err)
	}
	assertStandaloneEquivalent(t, neg, "-("+got+")", "x")
}

func assertStandaloneEquivalent(t *testing.T, got, want, variable string) {
	t.Helper()
	gotParsed, err := parseStandaloneExpr(got)
	if err != nil {
		t.Fatalf("failed to parse got expression %q: %v", got, err)
	}
	wantParsed, err := parseStandaloneExpr(want)
	if err != nil {
		t.Fatalf("failed to parse want expression %q: %v", want, err)
	}
	builder := NewFieldBuilder(variable)
	gotRF, err := builder.BuildNormalized(normalizeStandaloneExpr(gotParsed, variable))
	if err != nil {
		t.Fatalf("failed to build got expression %q: %v", got, err)
	}
	wantRF, err := builder.BuildNormalized(normalizeStandaloneExpr(wantParsed, variable))
	if err != nil {
		t.Fatalf("failed to build want expression %q: %v", want, err)
	}
	if !IsZeroInField(gotRF.Sub(wantRF), builder.Field) {
		t.Fatalf("expressions are not equivalent:\n got: %q\nwant: %q", got, want)
	}
}

func containsIgnoringSpaces(haystack, needle string) bool {
	return strings.Contains(strings.ReplaceAll(haystack, " ", ""), strings.ReplaceAll(needle, " ", ""))
}
