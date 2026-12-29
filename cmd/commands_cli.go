package cmd

import (
	"fmt"
	"slices"
	"strings"

	"ferratica/internal/f64eval"

	"github.com/spf13/cobra"
	"github.com/spf13/pflag"
)

// `commands` says what this program can do: its subcommands, read from the command tree, and the functions
// of an expression, read from the table of the evaluator. A frontend asks it once at its start.

type commandsJSON struct {
	Version   string         `json:"version"`
	Status    string         `json:"status"`
	Commands  []commandJSON  `json:"commands"`
	Functions []functionJSON `json:"functions"`
}

type commandJSON struct {
	Name    string   `json:"name"`
	Aliases []string `json:"aliases,omitempty"`
	Summary string   `json:"summary"`
	Flags   []string `json:"flags"`
	// Hidden is true for the subcommands of the REPL catalogue (catalogue.go), which --help leaves out.
	Hidden bool `json:"hidden,omitempty"`
}

type functionJSON struct {
	Name string `json:"name"`
	// Arguments is the list of the numbers of arguments, or "any".
	Arguments any `json:"arguments"`
}

var commandsCmd = &cobra.Command{
	Use:   "commands",
	Short: "List the subcommands with their flags, and the functions of an expression",
	Long: `Lists what this program can do, without a calculation.

--output json prints one JSON object: version, status ("ok"), and
  commands          every subcommand: name, aliases (absent for none), summary (its short help), flags
                    (their long names, without --help, which each has), and "hidden": true for one that
                    --help does not list. Those run one REPL operation, as call does
  functions         the functions that compile evaluates in an expression: name, in lower case, and
                    arguments, the list of the numbers of arguments it takes, or "any". evalf evaluates
                    them too, and more: also binomial(n, k), atan2(y, x) and zeta(s). Case does not
                    matter in a name, with one exception: with two arguments, gamma(s, z) is the lower
                    incomplete gamma function for the integrator, and evalf and compile read only
                    Gamma(s, z) and gammainc(s, z), the upper one
piecewise(value, condition, ..., otherwise) is not among the functions, nor are names without a value that
only the integrator or diff knows; a name that no command knows is a function without a definition for diff.
Text output lists the subcommands of --help, and then the functions.`,
	Args: cobra.NoArgs,
	RunE: func(cmd *cobra.Command, _ []string) error {
		output, _ := cmd.Flags().GetString("output")
		out := commandsJSON{Version: buildVersion(), Status: "ok", Commands: subcommands(cmd.Root()), Functions: expressionFunctions()}
		switch strings.ToLower(strings.TrimSpace(output)) {
		case "json":
			return newStdoutJSONEncoder().Encode(out)
		case "text":
			fmt.Print(commandsText(out))
			return nil
		}
		return fmt.Errorf("--output takes text or json, got %q", output)
	},
}

func init() {
	commandsCmd.Flags().String("output", "text", "Output syntax: text|json")
	rootCmd.AddCommand(commandsCmd)
}

// subcommands are the commands below root, in the order of the help: by name.
func subcommands(root *cobra.Command) []commandJSON {
	var out []commandJSON
	for _, c := range root.Commands() {
		one := commandJSON{Name: c.Name(), Aliases: c.Aliases, Summary: c.Short, Flags: []string{}, Hidden: c.Hidden}
		c.Flags().VisitAll(func(f *pflag.Flag) {
			if f.Name != "help" && !f.Hidden {
				one.Flags = append(one.Flags, f.Name)
			}
		})
		out = append(out, one)
	}
	slices.SortFunc(out, func(a, b commandJSON) int { return strings.Compare(a.Name, b.Name) })
	return out
}

func expressionFunctions() []functionJSON {
	var out []functionJSON
	for _, f := range f64eval.Signatures() {
		one := functionJSON{Name: f.Name, Arguments: "any"}
		if f.Arguments != nil {
			one.Arguments = f.Arguments
		}
		out = append(out, one)
	}
	return out
}

func commandsText(out commandsJSON) string {
	var b strings.Builder
	b.WriteString("Commands:\n")
	hidden := 0
	for _, c := range out.Commands {
		if c.Hidden {
			hidden++
			continue
		}
		fmt.Fprintf(&b, "  %-16s %s\n", c.Name, c.Summary)
		if len(c.Aliases) > 0 {
			fmt.Fprintf(&b, "  %-16s   aliases: %s\n", "", strings.Join(c.Aliases, ", "))
		}
		if len(c.Flags) > 0 {
			fmt.Fprintf(&b, "  %-16s   --%s\n", "", strings.Join(c.Flags, " --"))
		}
	}
	if hidden > 0 {
		fmt.Fprintf(&b, "  and %d operations of the REPL: see call --list\n", hidden)
	}
	b.WriteString("\nFunctions, with the numbers of arguments:\n")
	for _, f := range out.Functions {
		arguments := "any"
		if counts, ok := f.Arguments.([]int); ok {
			arguments = strings.Trim(strings.ReplaceAll(fmt.Sprint(counts), " ", " or "), "[]")
		}
		fmt.Fprintf(&b, "  %-22s %s\n", f.Name, arguments)
	}
	return b.String()
}
