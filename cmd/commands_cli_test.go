package cmd

import (
	"encoding/json"
	"slices"
	"strings"
	"testing"

	"ferratica/internal/f64eval"
)

// TestCommandsListing: `commands` gives every subcommand of the tree with its flags, and every function of the
// evaluator with the numbers of arguments with which it does have a value.
func TestCommandsListing(t *testing.T) {
	registerCatalogue()
	output := commandsCmd.Flags().Lookup("output")
	defer func() { _ = output.Value.Set("text") }()
	run := func(syntax string) string {
		_ = output.Value.Set(syntax)
		var err error
		printed := captureStdoutRepl(t, func() { err = commandsCmd.RunE(commandsCmd, nil) })
		if err != nil {
			t.Fatal(err)
		}
		return printed
	}
	var reply struct {
		Version, Status string
		Commands        []commandJSON
		Functions       []functionJSON
	}
	if err := json.Unmarshal([]byte(run("json")), &reply); err != nil {
		t.Fatal(err)
	}
	if reply.Status != "ok" || reply.Version != buildVersion() {
		t.Errorf("status %q, version %q", reply.Status, reply.Version)
	}
	commands := map[string]commandJSON{}
	for _, c := range reply.Commands {
		commands[c.Name] = c
	}
	text := run("text")
	for _, c := range rootCmd.Commands() {
		got, ok := commands[c.Name()]
		if !ok || got.Summary != c.Short || got.Hidden != c.Hidden || got.Flags == nil {
			t.Errorf("%s is listed as %+v", c.Name(), got)
		}
		for _, name := range got.Flags {
			if c.Flags().Lookup(name) == nil {
				t.Errorf("%s has no flag %s", c.Name(), name)
			}
		}
		if listed := strings.Contains(text, "\n  "+c.Name()+" "); !c.Hidden && !listed {
			t.Errorf("the text leaves out %s", c.Name())
		}
	}
	if got := commands["diff"].Flags; !slices.Equal(got, []string{"assume", "output", "steps"}) {
		t.Errorf("the flags of diff are %v", got)
	}
	if got := commands["integrate"].Aliases; !slices.Equal(got, []string{"int"}) {
		t.Errorf("the aliases of integrate are %v", got)
	}
	arguments := map[string]string{}
	for _, f := range reply.Functions {
		b, _ := json.Marshal(f.Arguments)
		arguments[f.Name] = string(b)
	}
	for name, want := range map[string]string{"sin": "[1]", "besselj": "[2]", "max": `"any"`, "gamma": "[1,2]", "hypergeometric": "[3]",
		"besselj_zero": "[2]", "appellf1": "[6]", "lambert_w": "[1]", "omega": "[2]"} {
		if arguments[name] != want {
			t.Errorf("%s takes %s arguments, want %s", name, arguments[name], want)
		}
	}
	if want := len(f64eval.Functions()) + len(f64eval.FurtherNames()); len(arguments) != want {
		t.Errorf("%d functions, want %d", len(arguments), want)
	}
	if err := commandsCmd.Flags().Set("output", "xml"); err != nil {
		t.Fatal(err)
	}
	if err := commandsCmd.RunE(commandsCmd, nil); err == nil {
		t.Error("--output xml is accepted")
	}
}
