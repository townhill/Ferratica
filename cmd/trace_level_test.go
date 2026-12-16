package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// trace=debug (steps-mode spec F9, Ferratica-ducgu): the REPL int(...) trace argument and the
// CLI --trace flag both accept a debug level, which adds progress lines and unchanged pipeline stages.
func TestReplTraceDebugArgumentDucgu(t *testing.T) {
	for _, tc := range []struct {
		input             string
		trace, debug, def bool
	}{
		{"int(x, x, trace)", true, false, false},
		{"int(x, x, trace=debug)", true, true, false},
		{"int(x, x, TRACE = Debug)", true, true, false},
		{"int(x, x, 0, 1, trace=debug)", true, true, true},
		{"int(x, x, 0, 1, trace)", true, false, true},
		{"int(x, x)", false, false, false},
	} {
		req, err := parseIntegralArgsRepl(tc.input)
		if err != nil {
			t.Fatalf("%s: %v", tc.input, err)
		}
		if req.EnableTrace != tc.trace || req.TraceDebug != tc.debug || req.HasBounds != tc.def {
			t.Errorf("%s: got trace=%v debug=%v bounds=%v", tc.input, req.EnableTrace, req.TraceDebug, req.HasBounds)
		}
	}
	for _, bad := range []string{"int(x, x, trace=verbose)", "int(x, x, debug)", "int(x, x, 0, 1, trace=)"} {
		if _, err := parseIntegralArgsRepl(bad); err == nil {
			t.Errorf("%s: want an error", bad)
		}
	}
}

func TestConsoleTracerForLevelDucgu(t *testing.T) {
	for _, level := range []string{"", "off", "false"} {
		if tr, err := consoleTracerForLevel(level); tr != nil || err != nil {
			t.Errorf("%q: want no tracer, got %v %v", level, tr, err)
		}
	}
	for _, level := range []string{"on", "true", "debug", "DEBUG"} {
		tr, err := consoleTracerForLevel(level)
		if err != nil {
			t.Fatalf("%q: %v", level, err)
		}
		if _, ok := tr.(*polynomial.RichConsoleTracer); !ok {
			t.Errorf("%q: want a console tracer, got %T", level, tr)
		}
	}
	if _, err := consoleTracerForLevel("verbose"); err == nil || !strings.Contains(err.Error(), "debug") {
		t.Errorf("an unknown level must be rejected, got %v", err)
	}
}

// The debug tracer prints progress lines; the default one does not.
func TestTraceDebugLevelPrintsProgressDucgu(t *testing.T) {
	quiet := captureStdoutRepl(t, func() {
		_, _ = polynomial.IntegrateStringWithRenderMode("1/(x^3-1)", "x", polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, polynomial.NewConsoleTracer())
	})
	loud := captureStdoutRepl(t, func() {
		_, _ = polynomial.IntegrateStringWithRenderMode("1/(x^3-1)", "x", polynomial.AlgebraicLogDisplayExplicit, polynomial.OutputSyntaxText, polynomial.NewDebugConsoleTracer())
	})
	if strings.Contains(quiet, "⏳") || !strings.Contains(loud, "⏳") {
		t.Errorf("progress lines: default has %v, debug has %v", strings.Contains(quiet, "⏳"), strings.Contains(loud, "⏳"))
	}
}
