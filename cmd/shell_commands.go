package cmd

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"ferratica/internal/program"
	"ferratica/polynomial"

	"github.com/spf13/cobra"
	"github.com/spf13/pflag"
)

// The commands as the language of the shell (internal/program) sees them: those of the catalogue, and beside them the subcommands of
// the program that the catalogue does not have, such as det, sum and matrixexp.

// shellEngine is the program.Engine of the shell and of the command run.
type shellEngine struct{}

// commandsWithFiles read a file of points or data, so the shell does not have them.
var commandsWithFiles = map[string]bool{"compile": true, "fit": true, "call": true}

// languageWords are the words of the shell and of its language.
var languageWords = func() map[string]string {
	words := map[string]string{}
	for _, w := range strings.Fields("for from to by in do end while if then elif else local and or not") {
		words[w] = "it is a word of the language"
	}
	for _, w := range strings.Fields("quit exit q help mode output settings simp clear definitions load") {
		words[w] = "it is a word of the shell"
	}
	for _, w := range strings.Fields("true false oo inf infinity undefined") {
		words[w] = "it is a value"
	}
	for _, w := range strings.Fields("table map select length listsum listproduct isprime iseven isodd") {
		words[w] = "it is a function of the engine"
	}
	return words
}()

func (shellEngine) IsCommand(name string) bool {
	return replStandaloneCommands[name] || name == "simplify" || isShellOnlyCommand(name)
}

// isShellOnlyCommand reports a subcommand that the catalogue does not have.
func isShellOnlyCommand(name string) bool {
	_, ok := algebraCommands[name]
	return ok && !replStandaloneCommands[name] && !commandsWithFiles[name] && name != "simplify"
}

func (e shellEngine) Reserved(name string) string {
	switch lower := strings.ToLower(name); {
	case polynomial.IsEngineConstant(name):
		return "it is a constant of the engine"
	case languageWords[name] != "":
		return languageWords[name]
	case polynomial.IsEngineFunction(name):
		return "it is a function of the engine"
	case e.IsCommand(lower) || algebraCommands[lower].Command != nil:
		return "it is a command"
	}
	return ""
}

func (shellEngine) ReadFile(name, from string) (string, string, error) {
	if from != "" && !filepath.IsAbs(name) {
		name = filepath.Join(filepath.Dir(from), name)
	}
	text, err := os.ReadFile(name)
	if err != nil {
		return "", "", err
	}
	return string(text), name, nil
}

// Simplify is the command simplify.
func (shellEngine) Simplify(_ context.Context, expr string) (string, []string, error) {
	var out algebraJSON
	if err := runShellCommand("simplify", []string{expr}, &out); err != nil {
		return "", nil, err
	}
	conditions, _ := out.Conditions.([]string)
	return out.Result, conditions, nil
}

// Run runs one command. The detail is its algebraJSON.
func (shellEngine) Run(_ context.Context, name string, args []string) (program.Answer, error) {
	out := algebraJSON{Status: "ok", Version: buildVersion()}
	err := evaluateShellCommand(name, args, &out)
	conditions, _ := out.Conditions.([]string)
	answer := program.Answer{Result: out.Result, Conditions: conditions, Detail: &out}
	if err == nil && out.Integration != nil && out.Integration.Status != "antiderivative" {
		return answer, &program.NoExpression{Text: out.Result}
	}
	return answer, err
}

// evaluateShellCommand runs a command of the catalogue or a subcommand.
func evaluateShellCommand(name string, args []string, out *algebraJSON) error {
	if name == "simplify" {
		return simplifyCall(args, out)
	}
	if isShellOnlyCommand(name) || solvesEquations(name, args) {
		return runShellCommand(name, args, out)
	}
	return evaluateCatalogue(name+"("+strings.Join(args, ", ")+")", out)
}

// simplifyCall is simplify(expr[, var[, trace]]). The variable has no effect on the result, and there is no trace here.
func simplifyCall(args []string, out *algebraJSON) error {
	expr, _, _, _, err := parseSimplifyArgsRepl("simplify(" + strings.Join(args, ", ") + ")")
	if err != nil {
		return errAlgebraInput{err}
	}
	return runShellCommand("simplify", []string{expr}, out)
}

// solvesEquations reports a solve of equations, which is that of the subcommand. That of the catalogue takes a list of polynomials.
func solvesEquations(name string, args []string) bool {
	if name != "solve" || len(args) == 0 {
		return false
	}
	return !strings.HasPrefix(args[0], "[") && !strings.HasPrefix(args[0], "{") || strings.Contains(args[0], "=")
}

// shellOnlyCall reads a line that is a call of a subcommand which the catalogue does not have.
func shellOnlyCall(input string) (name string, args []string, ok bool) {
	open := strings.IndexByte(input, '(')
	if open <= 0 || matchingParenIndex(input, open) != len(input)-1 {
		return "", nil, false
	}
	name = strings.ToLower(strings.TrimSpace(input[:open]))
	args, err := splitTopLevelCSVArgs(input[open+1 : len(input)-1])
	if err != nil || !isShellOnlyCommand(name) && !solvesEquations(name, args) {
		return "", nil, false
	}
	return name, args, true
}

var flagInUse = regexp.MustCompile(`--([a-z][a-z-]*)`)

// runShellCommand runs a subcommand on the arguments of a call. The arguments that the subcommand takes as flags follow the others,
// in the order of its usage line: matrixexp(A, t) is matrixexp --matrix A --var t.
func runShellCommand(name string, args []string, out *algebraJSON) error {
	c, ok := algebraCommands[name]
	if !ok {
		return badInput("there is no command %s", name)
	}
	out.Command = name
	for _, a := range args {
		if a == "-" || strings.HasPrefix(a, "@") {
			return badInput("%s: a call of the shell takes expressions, not %q", name, a)
		}
	}
	var flags []string
	for _, m := range flagInUse.FindAllStringSubmatch(c.Use, -1) {
		if c.Flags().Lookup(m[1]) != nil {
			flags = append(flags, m[1])
		}
	}
	positional := args
	if name == "solve" && len(args) == 2 && strings.HasPrefix(args[0], "[") {
		// solve([x+y=1, x-y=3], [x, y]) is solve "x+y=1" "x-y=3" --vars x,y.
		equations, err := splitTopLevelCSVArgs(insideBrackets(args[0]))
		if err != nil {
			return errAlgebraInput{err}
		}
		positional, args, flags = equations, append(equations, args[1]), []string{"vars"}
	} else if c.maxArgs >= 0 && len(args) > c.maxArgs {
		positional = args[:c.maxArgs]
	}
	given := args[len(positional):]
	if len(positional) < c.minArgs || len(given) > len(flags) {
		return badInput("usage: %s", shellUsage(name))
	}
	run, err := withOwnFlags(c.Command)
	if err != nil {
		return err
	}
	for i, value := range given {
		if flags[i] == "vars" {
			value = insideBrackets(value)
		}
		if err := run.Flags().Set(flags[i], value); err != nil {
			return badInput("%s: %v", name, err)
		}
	}
	beginExprArgs(run)
	err = answerAlgebra(run, positional, c.op, out)
	if err == nil {
		attachLaTeX(name, out)
	}
	out.Arguments = args
	return err
}

// withOwnFlags is a subcommand with flags of its own at their defaults, for one call: a call that Ctrl-C left behind may still read
// those of the last.
func withOwnFlags(c *cobra.Command) (*cobra.Command, error) {
	own := &cobra.Command{Use: c.Use}
	var err error
	c.Flags().VisitAll(func(f *pflag.Flag) {
		switch f.Value.Type() {
		case "string":
			own.Flags().StringP(f.Name, f.Shorthand, f.DefValue, f.Usage)
		case "stringArray":
			own.Flags().StringArrayP(f.Name, f.Shorthand, nil, f.Usage)
		case "bool":
			own.Flags().BoolP(f.Name, f.Shorthand, f.DefValue == "true", f.Usage)
		case "int":
			value, e := strconv.Atoi(f.DefValue)
			err = errors.Join(err, e)
			own.Flags().IntP(f.Name, f.Shorthand, value, f.Usage)
		case "duration":
			value, e := time.ParseDuration(f.DefValue)
			err = errors.Join(err, e)
			own.Flags().DurationP(f.Name, f.Shorthand, value, f.Usage)
		default:
			err = errors.Join(err, fmt.Errorf("internal error: the flag --%s of %s has the type %s", f.Name, c.Name(), f.Value.Type()))
		}
	})
	return own, err
}

func insideBrackets(list string) string {
	list = strings.TrimSpace(list)
	if strings.HasPrefix(list, "[") && strings.HasSuffix(list, "]") {
		return list[1 : len(list)-1]
	}
	return list
}

// shellUsage is how a command is called in the shell: that of its help, or of its usage line.
func shellUsage(name string) string {
	if replStandaloneCommands[name] {
		if e, ok := replCommandHelpRegistry[name]; ok && e.Usage != "" {
			return e.Usage
		}
		if e, ok := replCommandHelpEntries[name]; ok && e.Usage != "" {
			return e.Usage
		}
		if e, ok := autogeneratedCommandHelpEntry(name); ok {
			return e.Usage
		}
		return name + "(...)"
	}
	c, ok := algebraCommands[name]
	if !ok {
		return name + "(...)"
	}
	var parts []string
	for _, field := range strings.Fields(c.Use)[1:] {
		field = strings.Trim(field, "[]")
		if strings.HasPrefix(field, "--") {
			parts = append(parts, strings.TrimLeft(field, "-"))
		} else if len(parts) == 0 || !strings.Contains(c.Use, "--"+parts[len(parts)-1]+" ") {
			parts = append(parts, field)
		}
	}
	return name + "(" + strings.Join(parts, ", ") + ")"
}

// ---- which arguments are names ----

// variablePlaces are the places of the variables of the main commands. The others have them from their usage.
var variablePlaces = map[string][]int{
	"int": {1}, "defint": {1}, "limit": {1}, "sum": {1}, "product": {1}, "solve": {1}, "nsolve": {1}, "dsolve": {1, 2}, "rsolve": {1, 2}, "ndsolve": {1, 2},
	"subs": {1}, "substitute": {1}, "taylor": {1}, "series": {1}, "simplify": {1}, "apart": {1}, "diff": {1, 2, 3, 4, 5, 6, 7, 8, 9},
	"laplace": {1, 2}, "ilaplace": {1, 2}, "inverse_laplace": {1, 2}, "fourier": {1, 2}, "ifourier": {1, 2}, "inverse_fourier": {1, 2},
	"mellin": {1, 2}, "inverse_mellin": {1, 2}, "hilbert": {1, 2}, "ztrans": {1, 2}, "iztrans": {1, 2},
	"charpoly": {1}, "matrixexp": {1}, "discriminant": {1}, "gcd": {2}, "resultant": {2},
	"assume": {0, 1}, "multint": {1, 4, 7, 10}, "nintegrate": {1, 4, 7, 10},
}

// variableParameters are names of parameters in a usage that stand for variables.
var variableParameters = map[string]bool{"var": true, "vars": true, "variable": true, "variables": true, "tvar": true, "xvar": true, "yvar": true, "coords": true}

// expressionParameters are names of a first parameter that is an expression: one letter behind it is then its variable.
var expressionParameters = map[string]bool{"expr": true, "expression": true, "f": true, "g": true, "h": true, "u": true, "ode": true, "poly": true, "p": true,
	"term": true, "f(x)": true, "f(z)": true, "f(t)": true, "integrand": true, "field": true, "a_n": true, "f_n": true, "seq": true}

var listOfNames = regexp.MustCompile(`^\[?\s*[A-Za-z_]\w*(\s*,\s*[A-Za-z_]\w*)*\s*\]?$`)

func (shellEngine) Variables(name string, args []string) []int {
	places, known := variablePlaces[name]
	if name == "assume" {
		return places[:min(len(args), len(places))] // x > 0 is about x
	}
	if !known {
		places = placesInUsage(shellUsage(name))
	}
	var out []int
	for _, at := range places {
		if at < len(args) && listOfNames.MatchString(args[at]) {
			out = append(out, at)
		}
	}
	return out
}

func placesInUsage(usage string) []int {
	parameters := usageParameters(usage)
	if len(parameters) == 0 {
		return nil
	}
	ofExpression := expressionParameters[strings.ToLower(parameters[0])]
	ofSequence := slices.Contains([]string{"term", "a_n", "f_n", "seq"}, parameters[0])
	var out []int
	for i, p := range parameters {
		lower := strings.ToLower(p)
		letter := len(p) == 1 && (strings.Contains("xyztskuw", p) || p == "n" && ofSequence)
		if variableParameters[lower] || i > 0 && ofExpression && letter {
			out = append(out, i)
		}
	}
	return out
}

// usageParameters are the parameters in the first form of a usage, without the brackets of lists and optional ones.
func usageParameters(usage string) []string {
	open := strings.IndexByte(usage, '(')
	if open < 0 {
		return nil
	}
	end := matchingParenIndex(usage, open)
	if end < 0 {
		return nil
	}
	inside := strings.ReplaceAll(usage[open+1:end], "[,", ",")
	depth, start := 0, 0
	var out []string
	add := func(p string) { out = append(out, strings.Trim(p, " []")) }
	for i, r := range inside {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
		case ',':
			if depth == 0 {
				add(inside[start:i])
				start = i + 1
			}
		}
	}
	add(inside[start:])
	return out
}

// IsOption reports a word that the usage of the command offers: trace, steps, or one of j|y|h1.
func (shellEngine) IsOption(name, arg string) bool {
	if arg == "trace" || arg == "steps" {
		return true
	}
	for _, p := range usageParameters(shellUsage(name)) {
		if strings.Contains(p, "|") && slices.Contains(strings.Split(p, "|"), arg) {
			return true
		}
	}
	return false
}

// shellError is the error of a statement as the shell prints it, with its place when that is in a file or in a block.
func shellError(err error) string {
	at := new(program.Error)
	if !errors.As(err, &at) || at.Pos.File == "" && at.Pos.Line <= 1 {
		return err.Error()
	}
	return fmt.Sprintf("%s: %s", at.Pos, at.Error())
}
