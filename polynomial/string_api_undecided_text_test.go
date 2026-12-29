package polynomial

// "Non-elementary integral" is a VERDICT (CLAUDE.md: declining is not a proof). The CLI and REPL
// already printed UndecidedIntegralText for a decline (publicIntegrationText, Ferratica-nx6h,
// -dru4); the library string APIs returned outcome.Formatted raw, so IntegrateString and
// IntegrateStringWithParams printed the sentinel for every decline too, e.g.
// (1/x+x)/sqrt((x-2)*((a-b)*x+a+b)^3) with params a, b (status partial, no certificate). The routes
// inside this package that test the sentinel call integrateStringSentinel /
// integrateStringWithParamsSentinel, which keep it.

import (
	goast "go/ast"
	"go/parser"
	"go/token"
	"os"
	"strings"
	"testing"
)

func TestStringAPIsSeparateVerdictsFromDeclines(t *testing.T) {
	const sentinel = "Non-elementary integral"
	for _, tc := range []struct {
		integrand string
		params    []string
		proved    bool // false: an undecided decline (unsupported, or partial without a certificate)
	}{
		{"x^x", nil, true}, // decided hyperexponential Risch DE (power_tower_rde.go, Ferratica-fgvm3)
		{"exp(exp(x))", nil, true},
		{"log(log(x))", nil, true},
		{"erf(FresnelC(x))", nil, false},
		{"exp(exp(x))/x", nil, true}, // decided since mz37d (PR #236): exp-of-exp towers under factors
		{"erf(FresnelS(x))", nil, false},
		{"x^x*log(x)", nil, true},          // Risch DE Dv + (log(x)+1)*v = log(x) over Q(x, log(x))
		{"x^x*(log(x^2)/2+1)", nil, false}, // an exact derivative for x > 0 only
		{"x^x", []string{"a"}, true},
		{"x^x+a", []string{"a"}, true}, // decided verdict carried over K(x) terms (Ferratica-qxvo9)
		{"x^x/a", []string{"a"}, true}, // and over constant factors
		{"exp(exp(x))/(a*x)", []string{"a"}, true},
		{"a*erf(FresnelC(x))", []string{"a"}, false},
		{"a*x^x*log(x)", []string{"a"}, true},
		{"a*x^x*(log(x^2)/2+1)", []string{"a"}, false},
	} {
		opts := DefaultIntegrateOptions()
		opts.Params = tc.params
		out, err := IntegrateExpr(tc.integrand, "x", opts)
		if err != nil {
			t.Fatalf("%s %v: %v", tc.integrand, tc.params, err)
		}
		if strings.TrimSpace(out.Formatted) != sentinel {
			t.Fatalf("%s %v: expected no antiderivative, got %q (pick another row)", tc.integrand, tc.params, out.Formatted)
		}
		if decided := out.Status == IntegrationStatusNonElementary; decided != tc.proved {
			t.Fatalf("%s %v: status %q semantics %q, want proved=%v (pick another row)", tc.integrand, tc.params, out.Status, out.Semantics, tc.proved)
		}
		want := UndecidedIntegralText
		if tc.proved {
			want = sentinel
		}

		var pub, internal string
		if tc.params == nil {
			pub, err = IntegrateString(tc.integrand, "x")
			if err == nil {
				internal, err = integrateStringSentinel(tc.integrand, "x")
			}
		} else {
			pub, err = IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err == nil {
				internal, err = integrateStringWithParamsSentinel(tc.integrand, "x", tc.params)
			}
		}
		if err != nil {
			t.Fatalf("%s %v: %v", tc.integrand, tc.params, err)
		}
		if pub != want {
			t.Errorf("%s %v: public string API printed %q, want %q", tc.integrand, tc.params, pub, want)
		}
		if !IsNoElementaryAnswerOutput(pub) {
			t.Errorf("%s %v: IsNoElementaryAnswerOutput must recognise %q", tc.integrand, tc.params, pub)
		}
		// The internal routes keep the sentinel for proved and undecided outcomes alike.
		if internal != sentinel {
			t.Errorf("%s %v: internal string API returned %q, want the sentinel %q", tc.integrand, tc.params, internal, sentinel)
		}
		if tc.params == nil {
			disp, err := IntegrateStringWithDisplayMode(tc.integrand, "x", AlgebraicLogDisplayCanonical)
			if err != nil {
				t.Fatalf("%s: %v", tc.integrand, err)
			}
			if disp != want {
				t.Errorf("%s: IntegrateStringWithDisplayMode printed %q, want %q", tc.integrand, disp, want)
			}
		}
	}
}

// An antiderivative is printed identically by the public and the internal string APIs: only the
// no-formula text differs.
func TestStringAPIsLeaveAnswersUnchanged(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"x*exp(x)", nil},
		{"1/(x^2+1)", nil},
		{"x/sqrt(x^2+1)", nil},
		{"exp(x)/x", nil}, // a certified special-function answer, Ei(x)
		{"1/(a*x+b)", []string{"a", "b"}},
		{"x*exp(a*x)", []string{"a"}},
	} {
		var pub, internal string
		var err error
		if tc.params == nil {
			pub, err = IntegrateString(tc.integrand, "x")
			if err == nil {
				internal, err = integrateStringSentinel(tc.integrand, "x")
			}
		} else {
			pub, err = IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err == nil {
				internal, err = integrateStringWithParamsSentinel(tc.integrand, "x", tc.params)
			}
		}
		if err != nil {
			t.Fatalf("%s %v: %v", tc.integrand, tc.params, err)
		}
		if IsNoElementaryAnswerOutput(pub) {
			t.Fatalf("%s %v: expected an antiderivative, got %q", tc.integrand, tc.params, pub)
		}
		if pub != internal {
			t.Errorf("%s %v: public %q differs from internal %q", tc.integrand, tc.params, pub, internal)
		}
	}
}

// Structural guard: the package's own code never calls (or takes the value of) a public string API.
// Those print UndecidedIntegralText for a decline, which a route's strings.Contains(res,
// "Non-elementary") check would read as a formula and splice into an answer. Routes call
// integrateStringSentinel / integrateStringWithParamsSentinel instead.
func TestInternalRoutesDoNotCallPublicStringAPIs(t *testing.T) {
	public := map[string]bool{
		"IntegrateString":                   true,
		"IntegrateStringWithParams":         true,
		"IntegrateStringWithDisplayMode":    true,
		"IntegrateStringWithRenderMode":     true,
		"IntegrateStringWithRenderModeNote": true,
	}
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	checked := 0
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := parser.ParseFile(fset, name, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", name, err)
		}
		checked++
		declared := map[*goast.Ident]bool{}
		for _, d := range file.Decls {
			if fd, ok := d.(*goast.FuncDecl); ok && fd.Recv == nil {
				declared[fd.Name] = true
			}
		}
		goast.Inspect(file, func(n goast.Node) bool {
			id, ok := n.(*goast.Ident)
			if ok && public[id.Name] && !declared[id] {
				t.Errorf("%s: uses the public %s; call integrateStringSentinel / integrateStringWithParamsSentinel (the sentinel is what routes test for)",
					fset.Position(id.Pos()), id.Name)
			}
			return true
		})
	}
	if checked < 100 {
		t.Fatalf("the guard scanned only %d files; is the working directory the package directory?", checked)
	}
}
