package cmd

import (
	"bytes"
	"encoding/json"
	"reflect"
	"strings"
	"testing"

	"github.com/spf13/cobra"
)

func TestCatalogueCoverage(t *testing.T) {
	registerCatalogue()
	t.Logf("%d registered names", len(replStandaloneCommands))
	for n := range replStandaloneCommands {
		c, _, err := rootCmd.Find([]string{n})
		if err != nil || c == rootCmd || c.Flags().Lookup("output") == nil {
			t.Errorf("%s missing JSON route: %v", n, err)
		}
		name, _, ok, e := parseStandaloneCallRepl(n + "()")
		if !ok || e != nil || name != n {
			t.Errorf("cannot parse %s: %v", n, e)
		}
	}
}

func TestCatalogueStream(t *testing.T) {
	c := &cobra.Command{}
	var b bytes.Buffer
	c.SetIn(strings.NewReader("gradient(x*y,[x,y])\nunknown(x)\ndiff(x^2,x,trace)\ndivisors(6)"))
	c.SetOut(&b)
	if err := streamCatalogue(c); err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(b.String()), "\n")
	if len(lines) != 4 {
		t.Fatal(b.String())
	}
	var got [4]algebraJSON
	for i, s := range lines {
		if err := json.Unmarshal([]byte(s), &got[i]); err != nil {
			t.Fatal(err)
		}
	}
	if !reflect.DeepEqual(got[0].Value, []any{"y", "x"}) || got[1].Status != "error" || len(got[2].Trace) == 0 || got[3].Status != "ok" {
		t.Fatal(b.String())
	}
}

func TestCatalogueValues(t *testing.T) {
	for input, want := range map[string]any{
		"[[1/2, f(x,y)], [true, 9007199254740993]]": []any{[]any{"1/2", "f(x,y)"}, []any{true, "9007199254740993"}},
		"[]": []any{}, "false": false, "x = y": "x = y",
	} {
		if got := catalogueValue(input); !reflect.DeepEqual(got, want) {
			t.Errorf("%s: %#v", input, got)
		}
	}
}

func TestCatalogueIntegral(t *testing.T) {
	for _, input := range []string{"int(x,x)", "int(x,x,steps)", "int(x,x,trace)", "int(x,x,0,1)"} {
		var out algebraJSON
		if err := evaluateCatalogue(input, &out); err != nil || out.Result == "" {
			t.Fatalf("%s: %v %+v", input, err, out)
		}
		if strings.Contains(input, "steps") && out.Steps == "" {
			t.Error("missing steps")
		}
		if !strings.Contains(input, "0,1") && (out.Integration == nil || out.Integration.Status != "antiderivative") {
			t.Error("missing outcome", input)
		}
	}
}

func TestCatalogueHandlers(t *testing.T) {
	// A usage error is a valid response to an empty argument list.
	// A registered name falling through the dispatch switch is not.
	for n := range replStandaloneCommands {
		if n == "int" {
			continue
		} // separate integral parser, tested above
		if _, handled, _ := dispatchStandalone(n, nil, "text", nil); !handled {
			t.Errorf("no handler for %s", n)
		}
	}
}

func TestCatalogueBindings(t *testing.T) {
	var out algebraJSON
	if err := evaluateCatalogue("solve([x^2-4],[x])", &out); err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(out.Solutions, []any{map[string]any{"x": "-2"}, map[string]any{"x": "2"}}) {
		t.Fatal(out.Solutions)
	}
}
