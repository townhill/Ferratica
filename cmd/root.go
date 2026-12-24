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

Use 'ferratica integrate' (or 'int' for short) to compute integrals, or
'ferratica repl' for an interactive session.

The algebra operations are also subcommands, one problem per process: expand,
factor, simplify, solve, dsolve, laplace, ilaplace, ztrans, iztrans, hilbert,
apart, limit, series, gcd, resultant, factorint, groebner and others listed
below. Each takes --output json and then prints one JSON object;
'ferratica evalf' evaluates any result, 'ferratica compile'
evaluates an expression in float64 at many points, and 'ferratica fit'
fits the parameters of a model to points. nsolve, nintegrate and ndsolve solve
equations, integrals and differential equations numerically.

Use call 'name(arg, ...)' --output json for any standalone REPL operation.
Use call --list for the full catalogue, or repl --output json for one call per line.

Expressions from files. Any expression argument of any subcommand may be written
@path, which stands for the contents of that file, or @-, which reads standard
input (once per command). No expression starts with @, so this changes the
meaning of nothing else. It is the way to pass an expression longer than the
system's limit on one argument (128 KiB on Linux):
  ferratica subs @tree.txt "a=2*sin(b)" > result.txt
  ferratica evalf @result.txt --eval-points points.json
  ferratica expand "(x+y+z+w)^32" | ferratica evalf @- --eval-points p.json`,
}

func init() {
	rootCmd.Version = buildVersion()
	rootCmd.SetVersionTemplate("{{.Version}}\n")
}

// Execute runs the root command and handles errors.
func Execute() {
	registerCatalogue()
	if err := rootCmd.Execute(); err != nil {
		os.Exit(1)
	}
}
