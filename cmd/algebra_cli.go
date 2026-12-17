package cmd

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"strconv"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

// Scriptable command-line access to the algebra operations of the REPL: one subcommand per
// operation, each with --output json printing exactly one JSON object, in the conventions of
// 'integrate --output json'. Every subcommand goes through runAlgebraCommand, so the status rules,
// the timing and the handling of "--" are the same everywhere.

// algebraJSON is the object every algebra subcommand prints with --output json.
type algebraJSON struct {
	Input          any     `json:"input"`
	Status         string  `json:"status"` // ok, unsupported or error
	Result         string  `json:"result"`
	Error          string  `json:"error,omitempty"`
	Unit           string  `json:"unit,omitempty"`
	Factors        any     `json:"factors,omitempty"`
	Solutions      any     `json:"solutions,omitempty"`
	Parameters     any     `json:"parameters,omitempty"`
	Constants      any     `json:"constants,omitempty"`
	Family         string  `json:"family,omitempty"`
	Basis          any     `json:"basis,omitempty"`
	Terms          *int    `json:"terms,omitempty"`
	ElapsedSeconds float64 `json:"elapsed_seconds"`
	Version        string  `json:"version"`
}

type factorJSON struct {
	Factor       string `json:"factor"`
	Multiplicity int    `json:"multiplicity"`
}

// errAlgebraInput marks an input the program cannot read (status "error", exit status 1). Any
// other failure of an operation means the program declines the problem (status "unsupported").
type errAlgebraInput struct{ err error }

func (e errAlgebraInput) Error() string { return e.err.Error() }

func badInput(format string, a ...any) error {
	return errAlgebraInput{fmt.Errorf(format, a...)}
}

// algebraOp runs one operation on its positional arguments and fills out.Result and the
// structured fields.
type algebraOp func(cmd *cobra.Command, args []string, out *algebraJSON) error

// newAlgebraCommand registers a subcommand. minArgs/maxArgs bound the positional arguments
// (maxArgs < 0: no upper bound).
func newAlgebraCommand(use, short, long string, minArgs, maxArgs int, op algebraOp) *cobra.Command {
	c := &cobra.Command{
		Use:   use,
		Short: short,
		Long: short + ".\n\n" + long + `

--output json prints one JSON object: input, status ("ok", "unsupported" when the program
declines the problem, "error" when it cannot read the input), result, elapsed_seconds, version,
and the structured fields of the operation. The exit status is 1 only for status "error".
An expression that starts with a minus sign goes after "--"; flags may still follow it.`,
		Args:          cobra.ArbitraryArgs,
		SilenceUsage:  true,
		SilenceErrors: true,
		RunE: func(cmd *cobra.Command, args []string) error {
			return runAlgebraCommand(cmd, args, minArgs, maxArgs, op)
		},
	}
	c.Flags().String("output", "text", "Output syntax: text|json")
	rootCmd.AddCommand(c)
	return c
}

var algebraFlagLike = regexp.MustCompile(`^--[a-z]`)

// splitFlagsAfterDash is flagsAfterDash for any number of positional arguments: after "--", the
// first argument is always positional, and from the first later argument that looks like a long
// flag on, the arguments are parsed as flags.
func splitFlagsAfterDash(cmd *cobra.Command, args []string) ([]string, error) {
	if cmd.ArgsLenAtDash() < 0 {
		return args, nil
	}
	for i := 1; i < len(args); i++ {
		if !algebraFlagLike.MatchString(args[i]) {
			continue
		}
		if err := cmd.Flags().Parse(args[i:]); err != nil {
			return nil, err
		}
		if extra := cmd.Flags().Args(); len(extra) > 0 {
			return nil, fmt.Errorf("unexpected argument %q after the flags", extra[0])
		}
		return args[:i], nil
	}
	return args, nil
}

func runAlgebraCommand(cmd *cobra.Command, args []string, minArgs, maxArgs int, op algebraOp) error {
	out := algebraJSON{Version: buildVersion()}
	var runErr error
	args, runErr = splitFlagsAfterDash(cmd, args)
	if len(args) == 1 {
		out.Input = args[0]
	} else {
		out.Input = args
	}
	output, _ := cmd.Flags().GetString("output")
	jsonOutput := strings.EqualFold(strings.TrimSpace(output), "json")
	if runErr == nil && !jsonOutput && !strings.EqualFold(strings.TrimSpace(output), "text") {
		runErr = fmt.Errorf("--output takes text or json, got %q", output)
	}
	if runErr == nil && (len(args) < minArgs || (maxArgs >= 0 && len(args) > maxArgs)) {
		runErr = fmt.Errorf("usage: %s %s", rootCmd.Name(), cmd.Use)
	}
	if runErr != nil {
		runErr = errAlgebraInput{runErr}
	}
	started := time.Now()
	if runErr == nil {
		runErr = guardedAlgebraOp(op, cmd, args, &out)
	}
	out.ElapsedSeconds = time.Since(started).Seconds()

	var inputErr errAlgebraInput
	switch {
	case runErr == nil:
		out.Status = "ok"
	case errors.As(runErr, &inputErr):
		out.Status, out.Error, out.Result = "error", oneLine(runErr.Error()), ""
	default:
		out.Status, out.Error, out.Result = "unsupported", oneLine(runErr.Error()), ""
	}
	if jsonOutput {
		if err := newStdoutJSONEncoder().Encode(out); err != nil {
			return err
		}
	} else {
		switch out.Status {
		case "ok":
			fmt.Println(out.Result)
		case "unsupported":
			fmt.Println("unsupported: " + out.Error)
		default:
			fmt.Fprintln(cmd.ErrOrStderr(), "Error: "+out.Error)
		}
	}
	if out.Status == "error" {
		return runErr // exit status 1; the message is already printed
	}
	return nil
}

// guardedAlgebraOp turns a panic of the operation into an input-independent error report instead
// of a stack trace on stderr and no JSON.
func guardedAlgebraOp(op algebraOp, cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("internal error: %v", r)
		}
	}()
	return op(cmd, args, out)
}

func oneLine(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

// needExpr and needVar validate the arguments before the operation runs, so that an unreadable
// input is an input error and whatever fails later is a declined problem.
func needExpr(args ...string) error {
	for _, a := range args {
		if err := polynomial.CheckExpressionString(a); err != nil {
			return badInput("cannot read %q: %v", a, err)
		}
	}
	return nil
}

func needVar(args ...string) error {
	for _, a := range args {
		if !polynomial.IsIdentifierString(a) || a == "e" || a == "pi" || a == "i" {
			return badInput("%q is not a variable name", a)
		}
	}
	return nil
}

// evalfReadable normalises what the string APIs print into text the parser and evalf read.
func limitResultText(s string) string {
	switch strings.TrimSpace(s) {
	case "Infinity", "+Infinity":
		return "oo"
	case "-Infinity":
		return "-oo"
	case "Does not exist":
		return "undefined"
	}
	return s
}

func init() {
	newAlgebraCommand("expand [expression]", "Expand an expression into a flat sum of terms",
		`Products are distributed over sums and integer powers are multiplied out, in every symbol at
once; "terms" is the number of terms of the sum.
  ferratica expand "(x+y+z)^6" --output json`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			text, n, err := polynomial.ExpandFlatString(args[0])
			out.Result, out.Terms = text, &n
			return err
		})

	factorCmd := newAlgebraCommand("factor [expression]", "Factor a polynomial or rational function over the rationals",
		`The factors are irreducible over Q, in any number of symbols. "unit" is the constant factor
and "factors" lists each irreducible factor with its multiplicity (negative in a denominator).
--complex factors a univariate polynomial over Q(i) instead.
  ferratica factor "x^6-y^6" --output json`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			if overQi, _ := cmd.Flags().GetBool("complex"); overQi {
				res, err := polynomial.FactorGaussianString(args[0])
				if err != nil {
					return err
				}
				return fillFactors(out, res)
			}
			res, err := polynomial.FactorExprString(args[0])
			if err != nil {
				return err
			}
			return fillFactors(out, res)
		})
	factorCmd.Flags().Bool("complex", false, "Factor over Q(i)")

	simplifyCmd := newAlgebraCommand("simplify [expression]", "Simplify an expression",
		`The base variable is chosen automatically. --assume states an assumption on a symbol, in the
syntax of the REPL's assume, and may be repeated:
  ferratica simplify "sqrt(x^2)" --assume "x > 0"`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			assumptions, _ := cmd.Flags().GetStringArray("assume")
			if len(assumptions) > 0 {
				defer polynomial.ClearAssumptionsString()
			}
			for _, a := range assumptions {
				if _, err := polynomial.AssumeString(a); err != nil {
					return badInput("--assume %q: %v", a, err)
				}
			}
			res, err := polynomial.SimplifyAutoString(args[0])
			out.Result = res
			return err
		})
	simplifyCmd.Flags().StringArray("assume", nil, `Assumption such as "x > 0" (repeatable)`)

	newAlgebraCommand("trigsimp [expression]", "Simplify with the trigonometric identities",
		`  ferratica trigsimp "2*sin(x)*cos(x)"`,
		1, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			variable, err := optionalVariable(args, 1)
			if err != nil {
				return err
			}
			if err := needExpr(args[0]); err != nil {
				return err
			}
			out.Result, err = polynomial.TrigSimplifyString(args[0], variable)
			return err
		})

	newAlgebraCommand(`solve ["lhs = rhs"] [x]`, "Solve an equation for one unknown",
		`"solutions" lists the solutions. An equation with infinitely many solutions gets its general
solution, with the integer parameter named in "parameters":
  ferratica solve "cos(x) = 1/2" x
An expression without "=" is solved as expression = 0.`,
		2, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needVar(args[1]); err != nil {
				return err
			}
			sides := strings.Split(args[0], "=")
			if len(sides) > 2 {
				return badInput("more than one = in %q", args[0])
			}
			if err := needExpr(sides...); err != nil {
				return err
			}
			res, err := polynomial.SolveEquationString(args[0], args[1])
			if err != nil {
				return err
			}
			out.Solutions, out.Parameters = res.Solutions, res.Parameters
			out.Result = "[" + strings.Join(res.Solutions, ", ") + "]"
			return nil
		})

	newAlgebraCommand("laplace [expression] [t] [s]", "Laplace transform",
		`  ferratica laplace "exp(-2*t)*sin(3*t)" t s`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			out.Result, err = polynomial.LaplaceString(args[0], args[1], args[2])
			return err
		})

	newAlgebraCommand("ilaplace [expression] [s] [t]", "Inverse Laplace transform",
		`  ferratica ilaplace "1/(s^2+1)" s t`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			out.Result, err = polynomial.InverseLaplaceString(args[0], args[1], args[2])
			return err
		})

	newAlgebraCommand("ztrans [expression] [n] [z]", "Unilateral Z-transform",
		`The sum over n >= 0 of f(n) * z^(-n), as a rational function of z (valid outside the largest
pole). The sequence may be any sum of products of: constants, powers of n, exponentials a^n,
exp(a*n), sinh and cosh of a multiple of n, and sin and cos of b*n + c. Anything else is
declined with status "unsupported"; the result is never an unevaluated transform.
  ferratica ztrans "n" n z --output json
  ferratica ztrans "n^2*2^n + 3*cos(b*n)" n z`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1], args[2])); err != nil {
				return errAlgebraInput{err}
			}
			if strings.TrimSpace(args[1]) == strings.TrimSpace(args[2]) {
				return badInput("the index and the transform variable are both %q", args[1])
			}
			if symbols, _, symErr := polynomial.ExprSymbolsString(args[0]); symErr == nil {
				for _, sym := range symbols {
					if sym == strings.TrimSpace(args[2]) {
						return badInput("the sequence already contains the transform variable %q", sym)
					}
				}
			}
			out.Result, err = polynomial.ZTransformString(args[0], args[1], args[2])
			return err
		})

	dsolveCmd := newAlgebraCommand(`dsolve ["equation"] [y] [t]`, "Solve an ordinary differential equation",
		`Solves the equation for the function y of t. Derivatives are written y', y'' (or
diff(y(t), t) and diff(y(t), t, 2)); an expression without "=" is solved as expression = 0.
"result" is the solution y(t) as an expression in t, without "y(t) =".
  ferratica dsolve "y' = -2*y" y t --ic "y(0) = 1" --output json
--ic gives an initial condition, y(t0) = value or y'(t0) = value, and is repeated for an
equation of higher order:
  ferratica dsolve "y'' + y = 0" y t --ic "y(0) = 1" --ic "y'(0) = 0"
Without --ic the result is the general solution, and "constants" names its arbitrary constants
(C1, C2). "solutions" lists the solution, or each branch when there are several, and "family" is
the class that was recognised.
The classes are those of the REPL's dsolve: first-order linear, separable, exact, Bernoulli and
homogeneous equations, and linear equations with constant coefficients of order one and two. A
separable or exact equation is solved for y from its implicit solution; when that fails, or the
equation is outside these classes, the status is "unsupported". Every solution printed was
substituted into the equation and into the conditions and checked numerically at several points.`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needVar(args[1], args[2]); err != nil {
				return err
			}
			dependent, variable := strings.TrimSpace(args[1]), strings.TrimSpace(args[2])
			if dependent == variable {
				return badInput("the function and its variable are both %q", dependent)
			}
			if err := polynomial.CheckODEString(args[0], dependent, variable); err != nil {
				return badInput("cannot read %q: %v", args[0], err)
			}
			raw, _ := cmd.Flags().GetStringArray("ic")
			conditions := make([]polynomial.ODECondition, 0, len(raw))
			for _, c := range raw {
				cond, err := polynomial.ParseODEConditionString(c, dependent)
				if err != nil {
					return badInput("--ic: %v", err)
				}
				conditions = append(conditions, cond)
			}
			res, err := polynomial.DSolveExplicitString(args[0], dependent, variable, conditions)
			if err != nil {
				return err
			}
			constants := res.Constants
			if constants == nil {
				constants = []string{}
			}
			out.Solutions, out.Constants, out.Family = res.Solutions, constants, res.Type
			if len(res.Solutions) == 1 {
				out.Result = res.Solutions[0]
			} else {
				out.Result = "[" + strings.Join(res.Solutions, ", ") + "]"
			}
			return nil
		})
	dsolveCmd.Flags().StringArray("ic", nil, `Initial condition such as "y(0) = 1" or "y'(0) = 0" (repeatable)`)

	newAlgebraCommand("apart [expression] [x]", "Partial fraction decomposition",
		`  ferratica apart "x/(x^2-1)" x`,
		1, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			variable, err := optionalVariable(args, 1)
			if err != nil {
				return err
			}
			if err := needExpr(args[0]); err != nil {
				return err
			}
			out.Result, err = polynomial.ApartString(args[0], variable)
			return err
		})

	newAlgebraCommand("limit [expression] [x] [point]", "Limit of an expression",
		`The point may be oo or -oo. An infinite limit prints as oo or -oo, and a limit that does not
exist as undefined.
  ferratica limit "(1+1/x)^x" x oo`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0]), needVar(args[1]), needLimitPoint(args[2])); err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.LimitString(args[0], args[1], args[2])
			out.Result = limitResultText(res)
			return err
		})

	newAlgebraCommand("series [expression] [x] [point] [order]", "Truncated series expansion",
		`The result is the series up to and including (x - point)^order, without an order term.
  ferratica series "exp(x)" x 0 6`,
		4, 4, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0], args[2]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			if n, convErr := strconv.Atoi(strings.TrimSpace(args[3])); convErr != nil || n < 0 {
				return badInput("the order %q is not a nonnegative integer", args[3])
			}
			out.Result, err = polynomial.SeriesExprString(args[0], args[1], args[2], args[3])
			return err
		})

	newAlgebraCommand("gcd [p] [q] [x]", "Greatest common divisor of two polynomials",
		`Multivariate over Q, primitive with a positive leading term. With a variable the gcd is taken
in that variable over the field of the other symbols.
  ferratica gcd "(x^2-1)*(x+2)" "(x+1)*(x+2)^2"`,
		2, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			variable := ""
			if len(args) == 3 {
				if err := needVar(args[2]); err != nil {
					return err
				}
				variable = args[2]
			}
			if err := needExpr(args[0], args[1]); err != nil {
				return err
			}
			out.Result, err = polynomial.GCDExprString(args[0], args[1], variable)
			return err
		})

	newAlgebraCommand("resultant [p] [q] [x]", "Resultant of two polynomials with respect to a variable",
		`  ferratica resultant "x^2+a*x+1" "x^2+b*x+1" x`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0], args[1]), needVar(args[2])); err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.ResultantString(args[0], args[1], args[2])
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})

	newAlgebraCommand("discriminant [p] [x]", "Discriminant of a polynomial with respect to a variable",
		`  ferratica discriminant "x^2+b*x+c" x`,
		2, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			res, err := polynomial.DiscriminantString(args[0], args[1])
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})

	newAlgebraCommand("diff [expression] [x]", "Derivative of an expression",
		`Differentiates by the chain rule on the expression as written; the result is not simplified
beyond removing zeros and ones.
  ferratica diff "x*sin(x)" x`,
		2, 2, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := errors.Join(needExpr(args[0]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			out.Result, err = polynomial.DiffExprString(args[0], args[1])
			return err
		})

	newAlgebraCommand(`subs [expression] ["a=value"]...`, "Substitute expressions for symbols",
		`All substitutions are made at once; the result is not simplified.
  ferratica subs "x^2+a" "a=2*sin(b)"`,
		2, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) (err error) {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			bindings := map[string]string{}
			for _, b := range args[1:] {
				name, value, found := strings.Cut(b, "=")
				name = strings.TrimSpace(name)
				if !found || !polynomial.IsIdentifierString(name) {
					return badInput("substitution %q is not of the form name=expression", b)
				}
				if err := needExpr(value); err != nil {
					return err
				}
				bindings[name] = value
			}
			out.Result, err = polynomial.SubsExprString(args[0], bindings)
			return err
		})

	newAlgebraCommand("factorint [n]", "Prime factorization of an integer",
		`"factors" lists each prime with its multiplicity.
  ferratica factorint 1000000007000000063
  ferratica factorint 632459103267572196107100983820469021721602147490918660274601
Small factors are removed first (trial division, Pollard p-1 and rho, Fermat); what is left is
split by a self-initialising quadratic sieve, whose cost depends on the size of the number and
not on that of its smallest factor: about 2 seconds for a product of two 30-digit primes, half a
minute at 70 digits. A composite of more than 72 digits with no factor the first methods find is
declined with status "unsupported".
Each factor is proved prime when it is below 2^63, and otherwise passed a strong probable-prime
test (Fermat, Miller-Rabin to fixed bases, Lehmann, and Baillie-PSW); the product of the factors
is checked against n before anything is printed.`,
		1, 1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args[0]); err != nil {
				return err
			}
			res, err := polynomial.FactorIntString(args[0])
			if err != nil {
				return err
			}
			// "p^k * q": split the prime powers for the structured list.
			out.Result = strings.ReplaceAll(res, " * ", "*")
			var factors []factorJSON
			for _, p := range strings.Split(out.Result, "*") {
				prime, power, _ := strings.Cut(p, "^")
				m := 1
				if power != "" {
					if m, err = strconv.Atoi(power); err != nil {
						return fmt.Errorf("unexpected factor %q", p)
					}
				}
				factors = append(factors, factorJSON{Factor: prime, Multiplicity: m})
			}
			out.Factors = factors
			return nil
		})

	groebnerCmd := newAlgebraCommand("groebner [p1] [p2]... --vars x,y,z", "Reduced Groebner basis of a polynomial ideal",
		`"basis" lists the reduced Groebner basis, each polynomial monic and fully expanded, by
increasing leading monomial. The order is degrevlex (default), deglex or lex, with the variables
ranked as given in --vars; --modulus p computes over GF(p) instead of the rationals.
  ferratica groebner "x^2+y^2-2" "x-y" --vars x,y`,
		1, -1, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			varsFlag, _ := cmd.Flags().GetString("vars")
			order, _ := cmd.Flags().GetString("order")
			modulusFlag, _ := cmd.Flags().GetString("modulus")
			var vars []string
			for _, v := range strings.Split(varsFlag, ",") {
				if v = strings.TrimSpace(v); v != "" {
					vars = append(vars, v)
				}
			}
			if len(vars) == 0 {
				return badInput("--vars is required, for example --vars x,y,z")
			}
			if err := errors.Join(needVar(vars...), needExpr(args...)); err != nil {
				return errAlgebraInput{err}
			}
			switch strings.ToLower(strings.TrimSpace(order)) {
			case "degrevlex", "grevlex", "deglex", "grlex", "lex":
			default:
				return badInput("--order takes degrevlex, deglex or lex, got %q", order)
			}
			var modulus *big.Int
			if modulusFlag != "" {
				var ok bool
				if modulus, ok = new(big.Int).SetString(strings.TrimSpace(modulusFlag), 10); !ok || modulus.Sign() <= 0 {
					return badInput("--modulus takes a prime, got %q", modulusFlag)
				}
			}
			basis, err := polynomial.GroebnerBasisStrings(args, vars, order, modulus)
			if err != nil {
				return err
			}
			out.Basis = basis
			out.Result = "[" + strings.Join(basis, ", ") + "]"
			return nil
		})
	groebnerCmd.Flags().String("vars", "", "The variables, in ranking order: x,y,z")
	groebnerCmd.Flags().String("order", "degrevlex", "Monomial order: degrevlex|deglex|lex")
	groebnerCmd.Flags().String("modulus", "", "Compute over GF(p) for this prime p")

	newAlgebraCommand("sum [expression] [k] [lo] [hi]", "Closed form of a sum",
		`The sum of the expression for k from lo to hi, both inclusive, by Gosper's algorithm.
  ferratica sum "k^2" k 1 n`,
		4, 4, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := errors.Join(needExpr(args[0], args[2], args[3]), needVar(args[1])); err != nil {
				return errAlgebraInput{err}
			}
			// S with S(k+1) - S(k) = term, so the sum is S(hi + 1) - S(lo).
			anti, ok, err := polynomial.GosperSummationString(args[0], args[1])
			if err != nil {
				return err
			}
			if !ok {
				return fmt.Errorf("no closed form found by Gosper's algorithm")
			}
			upper, err := polynomial.SubsExprString(anti, map[string]string{args[1]: "(" + args[3] + ") + 1"})
			if err != nil {
				return err
			}
			lower, err := polynomial.SubsExprString(anti, map[string]string{args[1]: args[2]})
			if err != nil {
				return err
			}
			out.Result = expandedOr("(" + upper + ") - (" + lower + ")")
			return nil
		})

	newAlgebraCommand("diophantine [a] [b] [c]", "Integer solutions of a*x + b*y = c",
		`"solutions" holds x and y, in that order, in terms of the integer parameter.
  ferratica diophantine 3 5 1`,
		3, 3, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			if err := needExpr(args...); err != nil {
				return err
			}
			res, err := polynomial.LinearDiophantineString(args[0], args[1], args[2])
			if err != nil && strings.Contains(err.Error(), "no solution") {
				out.Solutions, out.Parameters, out.Result = []string{}, []string{}, "[]"
				return nil
			}
			if err != nil {
				return err
			}
			// "x = 2 + (5)*k, y = -1 - (3)*k, k in Z"
			parts := strings.Split(res, ", ")
			if len(parts) != 3 || !strings.HasPrefix(parts[0], "x = ") || !strings.HasPrefix(parts[1], "y = ") {
				return fmt.Errorf("%s", res)
			}
			out.Solutions = []string{strings.TrimPrefix(parts[0], "x = "), strings.TrimPrefix(parts[1], "y = ")}
			out.Parameters = []string{strings.TrimSuffix(parts[2], " in Z")}
			out.Result = "[" + strings.Join(out.Solutions.([]string), ", ") + "]"
			return nil
		})

	eigenCmd := newAlgebraCommand("eigenvalues --matrix MATRIX", "Eigenvalues of a symbolic matrix",
		`"solutions" lists the distinct eigenvalues, the roots of the characteristic polynomial.
  ferratica eigenvalues --matrix "[[a,b],[c,x]]"`,
		0, 0, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			matrix, err := matrixFlag(cmd, out)
			if err != nil {
				return err
			}
			const unknown = "eigenvalueUnknown"
			charpoly, err := polynomial.MatrixCharpolyString(matrix, unknown)
			if err != nil {
				return err
			}
			res, err := polynomial.SolveEquationString(charpoly, unknown)
			if err != nil {
				return err
			}
			out.Solutions = res.Solutions
			out.Result = "[" + strings.Join(res.Solutions, ", ") + "]"
			return nil
		})
	eigenCmd.Flags().String("matrix", "", `The matrix, as rows: "[[a,b],[c,d]]"`)

	detCmd := newAlgebraCommand("det --matrix MATRIX", "Determinant of a symbolic matrix",
		`  ferratica det --matrix "[[a,b],[c,x]]"`,
		0, 0, func(cmd *cobra.Command, args []string, out *algebraJSON) error {
			matrix, err := matrixFlag(cmd, out)
			if err != nil {
				return err
			}
			res, err := polynomial.MatrixDetString(matrix)
			if err != nil {
				return err
			}
			out.Result = expandedOr(res)
			return nil
		})
	detCmd.Flags().String("matrix", "", `The matrix, as rows: "[[a,b],[c,d]]"`)
}

func fillFactors(out *algebraJSON, res *polynomial.FactorResult) error {
	out.Result, out.Unit = res.Text, res.Unit
	factors := make([]factorJSON, len(res.Factors))
	for i, f := range res.Factors {
		factors[i] = factorJSON{Factor: f.Factor, Multiplicity: f.Multiplicity}
	}
	out.Factors = factors
	return nil
}

// optionalVariable reads the variable at args[at], or picks x.
func optionalVariable(args []string, at int) (string, error) {
	if len(args) <= at {
		return "x", nil
	}
	return args[at], needVar(args[at])
}

func needLimitPoint(point string) error {
	switch strings.TrimSpace(point) {
	case "oo", "+oo", "-oo", "inf", "-inf", "infinity", "-infinity":
		return nil
	}
	return needExpr(point)
}

// expandedOr prints a polynomial result as a flat expanded sum; a result that is not readable as
// an expression is returned as it is.
func expandedOr(s string) string {
	if text, _, err := polynomial.ExpandFlatString(s); err == nil {
		return text
	}
	return s
}

func matrixFlag(cmd *cobra.Command, out *algebraJSON) (string, error) {
	matrix, _ := cmd.Flags().GetString("matrix")
	out.Input = matrix
	if !strings.HasPrefix(strings.TrimSpace(matrix), "[[") {
		return "", badInput(`--matrix takes rows such as "[[a,b],[c,d]]", got %q`, matrix)
	}
	return matrix, nil
}
