package polynomial

import (
	"ferratica/parser"
	"testing"
)

// Regression test: ∫ log(x)/x dx should include the 1/2 factor.
func TestIntegrateLogOverX(t *testing.T) {
	result, err := IntegrateString("log(x)/x", "x")
	if err != nil {
		t.Fatalf("IntegrateString(log(x)/x) error: %v", err)
	}

	const expected = "(1/2)*log(x)^2"
	if result != expected {
		t.Fatalf("IntegrateString(log(x)/x) = %q, want %q", result, expected)
	}
}

// Regression test: ∫ 1/(x*log(x)) dx = log(log(x)) (no spurious log(x) term).
func TestIntegrateInvXLogX(t *testing.T) {
	result, err := IntegrateString("1/(x*log(x))", "x")
	if err != nil {
		t.Fatalf("IntegrateString(1/(x*log(x))) error: %v", err)
	}

	const expected = "log(log(x))"
	if result != expected {
		t.Fatalf("IntegrateString(1/(x*log(x))) = %q, want %q", result, expected)
	}
}

// Regression test: residue reduction should not keep base-field content inside the log argument.
func TestResidueReduceStripsBaseContentFromLogArg(t *testing.T) {
	const expr = "(log(x)+1)/(x*log(x))"

	// Run the full integration to check the formatted result.
	formatted, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", expr, err)
	}

	acceptable := map[string]bool{
		"log(x) + log(log(x))": true,
		"log(log(x)) + log(x)": true,
	}
	if !acceptable[formatted] {
		t.Fatalf("IntegrateString(%q) = %q, expected a sum of log(x) and log(log(x))", expr, formatted)
	}

	// Inspect the internal log parts to ensure we never keep the combined argument x*t1.
	// (Depending on how the primitive part integrates, log(x) may appear either as a
	// separate log term or as the tower variable t1 in the rational part.)
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("Parse(%q) errors: %v", expr, errs)
	}
	builder := NewFieldBuilder("x")
	num, den, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("BuildFraction(%q) error: %v", expr, err)
	}
	result, err := Integrate(num, den, builder.Field)
	if err != nil {
		t.Fatalf("Integrate(%q) error: %v", expr, err)
	}

	// ApplyRiobooSimplification gives every term exactly one owner: a converted term moves
	// out of LogParts and into RealLogParts rather than being listed in both. So the
	// argument has to be looked for in whichever list owns it — checking only LogParts
	// would miss a converted log(log(x)) and, worse, would stop policing x*t1 there.
	var sawLog bool
	checkArg := func(arg string) {
		switch arg {
		case "t1":
			sawLog = true
		case "x*t1":
			t.Fatalf("unexpected combined log argument %q", arg)
		}
	}
	for _, lp := range result.LogParts {
		if lp.ArgPoly == nil {
			continue
		}
		checkArg(lp.ArgPoly.String())
	}
	for _, rl := range result.RealLogParts {
		if rl == nil || rl.Arg == nil || rl.IsArctan || rl.IsArcsin {
			continue
		}
		arg := rl.Arg.String()
		if rl.Arg.Den != nil && rl.Arg.Den.IsOne() && rl.Arg.Num != nil {
			arg = rl.Arg.Num.String()
		}
		checkArg(arg)
	}
	if !sawLog {
		t.Fatalf("missing expected log(log(x)) log part (t1); LogParts=%v RealLogParts=%v",
			result.LogParts, result.RealLogParts)
	}
}
