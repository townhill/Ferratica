package cmd

import (
	"fmt"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// Functions by cases, piecewise(value, condition, ..., otherwise), are read by every command, because
// the parser reads them, but only the commands below compute with them. Any other command declines such an
// input here, with one message, before its own code meets a function it does not know.

// casesCommands are the commands of the shell that compute with functions by cases. integrate and
// evalf do too, and do not come here (they are not algebra commands).
var casesCommands = map[string]bool{
	"compile": true, "defint": true, "diff": true, "limit": true, "nintegrate": true, "simplify": true, "subs": true,
	"call": true, // judged by the command it calls (casesReplCommands)
}

// casesReplCommands are the standalone calls of the REPL that do. The settings and the text conversions
// among them take the expression as it is.
var casesReplCommands = map[string]bool{
	"defint": true, "diff": true, "from_latex": true, "int": true, "latex": true, "limit": true,
	"parse_latex": true, "simplify": true, "subs": true,
}

func casesDeclinedError(name string) error {
	return fmt.Errorf("%s does not take functions by cases (piecewise)", name)
}

// casesDeclinedBy is the refusal of a command for the texts it is given, or nil.
func casesDeclinedBy(name string, texts ...string) error {
	if casesCommands[name] || casesReplCommands[name] {
		return nil // each call of the REPL is also a command of its own
	}
	return refuseCases(name, texts)
}

func casesDeclinedByRepl(name string, args []string) error {
	if casesReplCommands[name] {
		return nil
	}
	return refuseCases(name, args)
}

func refuseCases(name string, texts []string) error {
	for _, text := range texts {
		if polynomial.HoldsCasesString(text) {
			return casesDeclinedError(name)
		}
	}
	return nil
}

// declineCases judges the arguments and the text flags of a command. A flag that names a file is judged
// where it is read (matrixFlag).
func declineCases(cmd *cobra.Command, args []string) error {
	texts := append([]string(nil), args...)
	for _, flag := range []string{"matrix", "rhs", "start", "interval"} {
		if text, err := cmd.Flags().GetString(flag); err == nil {
			texts = append(texts, text)
		}
	}
	if conditions, err := cmd.Flags().GetStringArray("ic"); err == nil {
		texts = append(texts, conditions...)
	}
	return casesDeclinedBy(cmd.Name(), texts...)
}
