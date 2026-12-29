package cmd

import (
	"errors"
	"fmt"
	"regexp"
	"strconv"
	"strings"
	"time"

	"ferratica/polynomial"

	"github.com/spf13/cobra"
)

var evalfPointsFlag string
var evalfVariableFlag string
var evalfDigitsFlag int
var evalfOutputFlag string

// maxEvalfDigits is the largest --digits.
const maxEvalfDigits = 10000

// evalfJSON is the object `evalf` prints.
type evalfJSON struct {
	Command string `json:"command"`
	Input   string `json:"input"`
	// Status is "ok" when some value was found, or when each failure is that the expression has no value there (a pole,
	// an infinite number); "unsupported" when no value could be computed; "error" for input that cannot be read, a symbol
	// without a number included.
	Status string `json:"status"`
	// Result is the value in the syntax of the input, when there is one point and all digits of it are certain.
	Result string `json:"result"`
	// Values has one entry per point, in order; one entry without --eval-points.
	Values []evalAnswerJSON `json:"values"`
	// Error is the reason of a status that is not "ok".
	Error          string  `json:"error,omitempty"`
	ElapsedSeconds float64 `json:"elapsed_seconds"`
	Version        string  `json:"version"`
}

var evalfCmd = &cobra.Command{
	Use:   "evalf [expression] [--digits N] [--eval-points FILE]",
	Short: "Evaluate an expression numerically, to any number of digits",
	Long: `Evaluate an expression and print one JSON object with a value, or an error, for each point:
  ferratica evalf "exp(pi*sqrt(163))" --digits 40
Without --digits, 25 digits are printed.

A value is {"re": ..., "im": ..., "digits": n}. The first n of the printed digits of both parts are
certain: every error of the evaluation is bounded, and the precision is raised until the digits
are known. n may be smaller than --digits, and never counts a digit that is not known. It is 0 where
no bound was found: a value that is too close to 0 at every precision and that 'simplify'
does not prove to be 0, for instance. A part that is exactly 0 is "0.0".
A list gives {"list": [value, ...]}, and a matrix a list of lists. Operations on lists are calculated
exactly first ([[1,2],[3,4]]*[5,6], see 'simplify --help'); at a point where that value does not hold,
they are calculated with the numbers of the point: rank([[x]]) is 0 at x = 0. {"error": ...} is the reason that
there is no value: the expression has none at the point (a pole, a division by 0, an infinite
number), or it could not be computed.

"status" is "ok" when a value was found, or when the expression has none at any point;
"unsupported" when no value could be computed; "error" for input that cannot be read, or a symbol
without a number. "error" then has the reason, and for "error" the exit status is 1.
"result" is the value in the syntax of the input, when there is one and all its digits are certain.

An expression with symbols needs --eval-points, a JSON list of points:
  [{"x": "1/3", "a": "sqrt(2)"}, {"x": ["0.1", "-2"], "a": 0.5}]
A coordinate in quotes is the exact number that it writes, a decimal number, a fraction or an expression
without symbols; ["re", "im"] is a complex one. A number without quotes is the 64-bit number nearest to it.

The expression may be anything 'integrate' prints, sums over roots included:
  ferratica evalf "Σ_{z: z^2 + 1 = 0} z*log(x - z)" --eval-points points.json

A line that also shows the integral, as the REPL prints it, is accepted too: the leading
"∫ f dx = " is dropped, and its variable is taken as --variable when that flag is not
given. An expression that begins with a minus sign goes after "--", like the integrand of
'integrate'.

The points file, the form of the values and the conventions of every function are those of
'integrate --eval-points' (see 'ferratica integrate --help'). Every symbol of the
expression must be bound by each point. --variable names the symbol that varies between the
points; the roots of a sum over roots are then isolated once per set of the other values.
Besides them, re(z), im(z), arg(z) and conj(z), also written conjugate(z), are the parts of a complex
number: arg(z) is in (-pi, pi], and arg(0) has no value. floor(z) and ceil(z) are those of the real
part: floor(1.9+5*i) is 1. sign, heaviside, round, trunc, frac, mod, max and min of several numbers, and
the conditions < and <= have no value where a number is not real.

Further special functions, each on its principal branch, and under every spelling of its name
(airy_ai and AiryAi, elliptic_f and EllipticF):
  Catalan (Catalan's constant; catalan(n) with an argument is the Catalan number, which evalf does not read),
  Cl_2(x) and Ti_2(x), the functions of Clausen and the integral of arctan(t)/t, harmonic(x), beta(a,b),
  lambertw(n,z), the branch n, with lambertw(z) = lambertw(0,z),
  erfinv(x) and inverfc(x) for real x in the range of erf and erfc,
  airy_ai, airy_bi, airy_ai_prime and airy_bi_prime, struve_h(nu,x),
  legendre_p(n,x), hermite_h(n,x), chebyshev_t(n,x), chebyshev_u(n,x), laguerre_l(n,x), laguerre_l(n,a,x),
  gegenbauer_c(n,a,x) and jacobi_p(n,a,b,x), for any degree n.
The elliptic integrals and functions take the parameter m = k^2, not the modulus k: EllipticK(m), EllipticE(m),
EllipticF(phi,m), EllipticE(phi,m), EllipticPi(n,m), EllipticPi(n,phi,m), jacobi_sn(u,m), jacobi_cn(u,m), jacobi_dn(u,m).
diff takes the same parameter. Only the formula sheet elliptic_integral_data is written in the modulus.

` + exprFileHelp + `
  ferratica subs @tree.txt "a=2*sin(b)" > result.txt
  ferratica evalf @result.txt --eval-points points.json`,
	Args: func(cmd *cobra.Command, args []string) error {
		if cmd.ArgsLenAtDash() >= 0 && len(args) >= 1 {
			return nil // flags may follow the expression after "--": RunE reads them (flagsAfterDash)
		}
		return cobra.ExactArgs(1)(cmd, args)
	},
	RunE: func(cmd *cobra.Command, args []string) error {
		args, err := flagsAfterDash(cmd, args)
		if err != nil {
			return err
		}
		if len(args) != 1 {
			return fmt.Errorf("evalf takes one expression, got %d arguments", len(args))
		}
		cmd.SilenceUsage = true
		if !strings.EqualFold(strings.TrimSpace(evalfOutputFlag), "json") {
			return fmt.Errorf("--output takes json, got %q: evalf prints JSON only", evalfOutputFlag)
		}
		out := evalfJSON{Command: cmd.Name(), Input: args[0], Values: []evalAnswerJSON{}, Version: buildVersion()}
		started := time.Now()
		// unreadable prints the object with the status "error" and makes the exit status 1.
		unreadable := func(err error) error {
			out.Status, out.Error = "error", err.Error()
			out.ElapsedSeconds = time.Since(started).Seconds()
			if err := newStdoutJSONEncoder().Encode(out); err != nil {
				return err
			}
			return err
		}
		if evalfDigitsFlag < 1 || evalfDigitsFlag > maxEvalfDigits {
			return unreadable(fmt.Errorf("--digits takes a number from 1 to %d, got %d", maxEvalfDigits, evalfDigitsFlag))
		}
		points := []evalPoint{{}}
		if evalfPointsFlag != "" {
			if points, err = readEvalPoints(evalfPointsFlag); err != nil {
				return unreadable(err)
			}
		}
		beginExprArgs(cmd)
		text, err := exprArgText(cmd, args[0])
		if err != nil {
			return unreadable(err)
		}
		expr, variable := stripIntegralPrefix(text)
		if evalfVariableFlag != "" {
			variable = evalfVariableFlag
		}
		calculated, err := polynomial.CalculateListsString(expr) // 2*[1,2] is a list (list_args.go)
		if err != nil {
			out.Status, out.Error = "unsupported", oneLine(err.Error())
			out.ElapsedSeconds = time.Since(started).Seconds()
			return newStdoutJSONEncoder().Encode(out)
		}
		var entry evalEntry
		if calculated != nil {
			entry = newListEvalEntry(expr, variable, calculated) // evalf_lists.go
		} else {
			entry = newEvalEntry(expr, variable)
		}
		var tally evalTally
		out.Values, tally = entry.evaluateAll(points, evalfDigitsFlag)
		switch {
		case tally.found > 0 || tally.declined+tally.unreadable == 0:
			out.Status = "ok"
			if len(out.Values) == 1 {
				out.Result = evalResultText(out.Values[0], evalfDigitsFlag)
			}
		case tally.unreadable > 0:
			reason := tally.unreadableFor
			if evalfPointsFlag == "" && strings.HasPrefix(reason, "unbound symbol") {
				reason += ": --eval-points gives the symbols their numbers"
			}
			return unreadable(errors.New(reason))
		default:
			out.Status, out.Error = "unsupported", tally.declinedFor
		}
		out.ElapsedSeconds = time.Since(started).Seconds()
		return newStdoutJSONEncoder().Encode(out)
	},
}

// evalResultText is a value in the syntax of expressions, or "" when fewer digits of it than asked for are certain.
func evalResultText(v evalAnswerJSON, digits int) string {
	if v.List != nil {
		entries := make([]string, len(*v.List))
		for i, entry := range *v.List {
			if entries[i] = evalResultText(entry, digits); entries[i] == "" {
				return ""
			}
		}
		return "[" + strings.Join(entries, ", ") + "]"
	}
	if v.Error != "" || *v.Digits < digits {
		return ""
	}
	part := func(number string) string {
		mantissa, exponent, _ := strings.Cut(number, "e")
		if n, err := strconv.Atoi(exponent); err == nil && n != 0 {
			return fmt.Sprintf("%s*10^(%d)", mantissa, n)
		}
		return mantissa
	}
	switch im, negative := strings.CutPrefix(v.Im, "-"); {
	case v.Im == "0.0":
		return part(v.Re)
	case v.Re == "0.0":
		return part(v.Im) + "*i"
	case negative:
		return part(v.Re) + " - " + part(im) + "*i"
	}
	return part(v.Re) + " + " + part(v.Im) + "*i"
}

// integralPrefix is the "∫ f dx = " that the REPL prints before an answer (as 'integrate' did in text mode
// before Ferratica-w7ilj, so saved output of older versions still reads). The integrand
// is matched lazily, so the first " d<var> = " ends it: an answer may itself contain " = " (a sum over roots).
var integralPrefix = regexp.MustCompile(`^\s*∫ .*? d([A-Za-z_][A-Za-z_0-9]*) = `)

// stripIntegralPrefix returns the answer of such a line and its variable; an input without
// the prefix is returned unchanged with no variable.
func stripIntegralPrefix(input string) (expr, variable string) {
	m := integralPrefix.FindStringSubmatchIndex(input)
	if m == nil {
		return input, ""
	}
	return input[m[1]:], input[m[2]:m[3]]
}

func init() {
	evalfCmd.Flags().IntVar(&evalfDigitsFlag, "digits", evalValueDigits, fmt.Sprintf("How many digits to print, from 1 to %d", maxEvalfDigits))
	evalfCmd.Flags().StringVar(&evalfPointsFlag, "eval-points", "", "JSON file of points; needed for an expression with symbols")
	evalfCmd.Flags().StringVar(&evalfOutputFlag, "output", "json", "Output format: json")
	evalfCmd.Flags().StringVar(&evalfVariableFlag, "variable", "", "The symbol that varies between the points")
	rootCmd.AddCommand(evalfCmd)
}
