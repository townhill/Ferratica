package cmd

import (
	"os"

	"github.com/spf13/cobra"
)

var rootCmd = &cobra.Command{
	Use:   "ferratica",
	Short: "A computer algebra system for symbolic integration",
	Long: `Ferratica implements the Risch algorithm for computing
symbolic integrals in closed form.

Use 'ferratica integrate' to compute integrals, or
'ferratica repl' for an interactive session.

The algebra operations are also subcommands, one problem per process: expand,
factor, simplify, solve, dsolve, laplace, ilaplace, ztrans, apart, limit,
series, gcd, resultant, factorint, groebner and others listed below. Each takes --output json and then
prints one JSON object; 'ferratica evalf' evaluates any result.`,
}

func init() {
	rootCmd.Version = buildVersion()
	rootCmd.SetVersionTemplate("{{.Version}}\n")
}

// Execute runs the root command and handles errors.
func Execute() {
	if err := rootCmd.Execute(); err != nil {
		os.Exit(1)
	}
}
