package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// Ferratica-gfzjs: eventually_constant and the discrete metric. "False" is certified or it
// is an error; the exact comparison of the constant with the target is branch-aware; and the
// limit engine is not reached for the nonsmooth functions it does not terminate on.

type gfzjsEventualRow struct {
	seq, target string
	// constant, equals: "true", "false", or "undecided" (an error from eventually_constant).
	constant, equals string
	// discrete: converges in the discrete metric: "true", "false" or "undecided". Empty means
	// "same as equals".
	discrete string
}

func gfzjsRunEventualRows(t *testing.T, rows []gfzjsEventualRow) {
	t.Helper()
	for _, tc := range rows {
		tc := tc
		gfzjsWithin(t, 120*time.Second, "eventually_constant("+tc.seq+", n, "+tc.target+")", func() {
			var got string
			var err error
			if tc.target == "" {
				got, err = EventuallyConstantString(tc.seq, "n")
			} else {
				got, err = EventuallyConstantString(tc.seq, "n", tc.target)
			}
			undecided := tc.constant == "undecided" || tc.equals == "undecided"
			if tc.constant == "undecided" && tc.equals != "undecided" && tc.target != "" {
				// Eventual constancy is open, but equality with the target is decided: the object
				// has no eventually_constant field.
				if err != nil || strings.Contains(got, "eventually_constant =") || !strings.Contains(got, "equals_target = "+tc.equals) {
					t.Errorf("eventually_constant(%s, n, %s) = %q, %v; want equals_target = %s and no eventually_constant field", tc.seq, tc.target, got, err, tc.equals)
				}
			} else if undecided {
				if err == nil {
					t.Errorf("eventually_constant(%s, n, %s) = %q; want an undecided error", tc.seq, tc.target, got)
				}
				if strings.Contains(got, "eventually_constant = false") || strings.Contains(got, "equals_target = false") {
					t.Errorf("eventually_constant(%s, n, %s) printed a negative verdict %q", tc.seq, tc.target, got)
				}
			} else if err != nil || !strings.Contains(got, "eventually_constant = "+tc.constant) ||
				(tc.target != "" && !strings.Contains(got, "equals_target = "+tc.equals)) {
				t.Errorf("eventually_constant(%s, n, %s) = %q, %v; want eventually_constant = %s, equals_target = %s", tc.seq, tc.target, got, err, tc.constant, tc.equals)
			}
			if tc.target == "" {
				return
			}
			want := tc.discrete
			if want == "" {
				want = tc.equals
			}
			disc, derr := MetricSequenceConvergesString(tc.seq, "discrete", tc.target, "n")
			if want == "undecided" {
				if derr == nil || strings.Contains(disc, "converges") {
					t.Errorf("metric_sequence_converges(%s, discrete, %s, n) = %q, %v; want an undecided error", tc.seq, tc.target, disc, derr)
				}
				return
			}
			if derr != nil || !packqObjectHasField(disc, "converges", want) {
				t.Errorf("metric_sequence_converges(%s, discrete, %s, n) = %q, %v; want converges = %s", tc.seq, tc.target, disc, derr, want)
			}
		})
	}
}

// Constants, formulas that cancel to a constant, and formulas certified not eventually constant.
func TestGfzjsEventuallyConstantAndDiscreteMetric(t *testing.T) {
	gfzjsRunEventualRows(t, []gfzjsEventualRow{
		{"5", "5", "true", "true", ""},
		{"5", "7", "true", "false", ""},
		{"4/2", "2", "true", "true", ""},
		{"sqrt(2)/2", "1/sqrt(2)", "true", "true", ""},
		{"sqrt(2)/2", "1", "true", "false", ""},
		{"exp(1)", "e", "true", "true", ""},
		{"pi", "pi", "true", "true", ""},
		{"pi", "3", "true", "false", ""},
		{"pi", "e", "true", "false", ""},
		{"sqrt(3)*sqrt(3) - 3", "0", "true", "true", ""},
		// The formula depends on n but cancels to a constant.
		{"sin(n)^2+cos(n)^2", "1", "true", "true", ""},
		{"(n+1)/(n+1)", "1", "true", "true", ""},
		{"n/n", "2", "true", "false", ""},
		{"sqrt(2)*sqrt(3)*n/n", "sqrt(6)", "true", "true", ""},
		{"abs(n)/n", "1", "true", "true", ""},
		{"abs(n)-n", "0", "true", "true", ""},
		{"sign(1/n)", "1", "true", "true", ""},
		{"sgn(n)", "1", "true", "true", ""},
		// A sign known only beyond a Cauchy root bound is still an identity for all large n.
		{"sign(n-5)", "1", "true", "true", ""},
		{"sign(5-n)", "-1", "true", "true", ""},
		{"abs(n-5)-n", "-5", "true", "true", ""},
		{"abs(n-5)", "0", "false", "false", ""},
		{"sign(1/n)", "0", "true", "false", ""},
		// Certified not eventually constant: a nonconstant rational function, or a sequence
		// that does not converge.
		{"1/n", "0", "false", "false", ""},
		{"n", "0", "false", "false", ""},
		{"(n^2+1)/(n+1)", "0", "false", "false", ""},
		{"n^2", "0", "false", "false", ""},
		{"(-1)^n", "0", "false", "false", ""},
		{"abs(n)", "0", "false", "false", ""},
		{"abs(1/n)", "0", "false", "false", ""},
		{"abs(-n)", "0", "false", "false", ""},
		// A formula with a parameter may be constant at a particular value of it, and floor(1/n)
		// is 0 from n = 2 on: neither is decided, so neither is "false".
		{"a*n/(n+1)", "0", "undecided", "undecided", ""},
		{"floor(1/n)", "0", "undecided", "undecided", ""},
		{"sin(n)", "0", "undecided", "undecided", ""},
		{"abs(sin(n))", "0", "undecided", "undecided", ""},
	})
}

// Formulas beyond the first certificate: subsequences, bounded trigonometric arguments, the integer
// identities, rational bases whose sign is known only beyond a root bound.
func TestGfzjsEventuallyConstantExtendedCertificates(t *testing.T) {
	rows := []gfzjsEventualRow{
		// The integer identities make these constant.
		{"sin(pi*n)", "0", "true", "true", ""},
		{"sin(pi*n)", "1", "true", "false", ""},
		{"sin(2*pi*n)+cos(2*pi*n)", "1", "true", "true", ""},
		// An eventually constant sequence has eventually constant subsequences.
		{"(-1)^n/n", "0", "false", "false", ""},
		{"cos(pi*n)/n", "0", "false", "false", ""},
		{"cos(pi*n)*(1+1/n)", "0", "false", "false", ""},
		{"(-1)^n*n", "0", "false", "false", ""},
		// Constants other than rationals are divided out.
		{"atan(n)*2/pi", "1", "false", "false", ""},
		{"2*pi*exp(-n)", "0", "false", "false", ""},
		// sin, tan and cos of an argument whose limit lies where they are injective.
		{"sin(1/n)", "0", "false", "false", ""},
		{"sin(1/n)", "1", "false", "false", ""},
		{"tan(1/n)", "0", "false", "false", ""},
		{"sin(1/sqrt(n))", "0", "false", "false", ""},
		{"cos(1+1/n)", "0", "false", "false", ""},
		{"sin(1-1/n)", "0", "false", "false", ""},
		// A base that is positive only for n > 1, known from its Cauchy root bound.
		{"(1-1/n)^n", "0", "false", "false", ""},
		{"(1-1/n)^n", "exp(-1)", "false", "false", ""},
		{"(n-1)/n * (1+1/n)^n", "0", "false", "false", ""},
		{"sqrt(n-5)", "0", "false", "false", ""},
		{"sqrt(n^2-1)-n", "0", "false", "false", ""},
		{"log(n-1)", "0", "false", "false", ""},
		{"n^(1/n)*(n-1)/n", "1", "false", "false", ""},
		{"(n/(n+1))^n", "0", "false", "false", ""},
		{"2^(1/(n-3))", "1", "false", "false", ""},
		{"exp(1/(n-1))", "1", "false", "false", ""},
	}
	gfzjsRunEventualRows(t, rows)
}

// The textbook sequences that converge but are never eventually equal to their limit: certified by
// the logarithmico-exponential argument (Hardy), not defaulted. They were "false" by default in the
// baseline and an undecided error in the first fix.
func TestGfzjsEventuallyConstantExpLogCertificate(t *testing.T) {
	rows := []gfzjsEventualRow{}
	for _, c := range [][2]string{
		{"exp(-n)", "0"},
		{"(1/2)^n", "0"},
		{"1/2^n", "0"},
		{"2^(-n)", "0"},
		{"2^n", "0"},
		{"1/sqrt(n)", "0"},
		{"n^(1/3)", "0"},
		{"sqrt(n+1)-sqrt(n)", "0"},
		{"(1+1/n)^n", "0"},
		{"(1+1/n)^n", "exp(1)"},
		{"(3^n+2^n)^(1/n)", "3"},
		{"n^(1/n)", "1"},
		{"n*exp(-n)", "0"},
		{"log(1+1/n)", "0"},
		{"log(n)", "0"},
		{"n^n", "0"},
		{"exp(1/n)", "1"},
		// Injective functions of such formulas.
		{"atan(n)", "pi/2"},
		{"tanh(n)", "1"},
		{"sinh(n)", "0"},
		{"atan(1/n)", "0"},
		{"3+exp(-n)", "3"},
		{"2*exp(-n)", "0"},
		{"-exp(-n)", "0"},
		{"1/exp(n)", "0"},
		{"pi+exp(-n)", "pi"},
		{"exp(-n)+exp(-2*n)", "0"},
		{"6^n - 2^n*3^n + exp(-n)", "0"},
	} {
		rows = append(rows, gfzjsEventualRow{c[0], c[1], "false", "false", ""})
	}
	gfzjsRunEventualRows(t, rows)

	// Without a target.
	for _, seq := range []string{"exp(-n)", "(1/2)^n", "1/sqrt(n)", "(1+1/n)^n", "(3^n+2^n)^(1/n)", "atan(n)"} {
		got, err := EventuallyConstantString(seq, "n")
		if err != nil || !strings.Contains(got, "eventually_constant = false") {
			t.Errorf("eventually_constant(%s, n) = %q, %v; want eventually_constant = false", seq, got, err)
		}
	}
}

// A convergent sequence whose limit differs from the target is refuted by the limit, even when its
// eventual constancy is not decided; if the limit equals the target, only an exact argument
// decides.
func TestGfzjsDiscreteMetricRefutedByTheLimit(t *testing.T) {
	gfzjsRunEventualRows(t, []gfzjsEventualRow{
		// cos(1/n) is not peeled (its argument tends to 0, outside the interval (1/10, 3) where
		// cos is injective): eventual constancy is undecided, but its limit 1 differs from 0, so it
		// cannot be eventually 0.
		{"cos(1/n)", "0", "undecided", "false", "false"},
		{"cos(1/n)", "1", "undecided", "undecided", "undecided"},
		// n*sin(1/n) is a function of 1/n analytic at 0, which no certificate here covers; the
		// limit 1 differs from 2, but not from 1.
		{"n*sin(1/n)", "2", "undecided", "false", "false"},
		{"n*sin(1/n)", "1", "undecided", "undecided", "undecided"},
	})
}

// A radical or logarithm with a base that is not known to be positive makes the simplifier's merge
// an identity only up to the unwinding number: the simplified value is never compared with the
// target, so the wrong positive verdicts of the first fix cannot happen.
func TestGfzjsEventualConstancyIsBranchAware(t *testing.T) {
	gfzjsRunEventualRows(t, []gfzjsEventualRow{
		// sqrt(-2)*sqrt(-3) = -sqrt(6) on the principal branches. With n/n the formula only cancels
		// to a constant: unsafe, not decided either way.
		{"sqrt(-2)*sqrt(-3)*n/n", "sqrt(6)", "undecided", "undecided", ""},
		{"sqrt(-2)*sqrt(-3)*n/n", "-sqrt(6)", "undecided", "undecided", ""},
		{"sqrt(-2)*sqrt(-3)", "sqrt(6)", "true", "undecided", ""},
		{"exp(1000)*sqrt(-2)*sqrt(-3)", "exp(1000)*sqrt(6)", "true", "undecided", ""},
		{"exp(-1000)*sqrt(-2)*sqrt(-3)", "exp(-1000)*sqrt(6)", "true", "undecided", ""},
		{"log(exp(a))", "a", "true", "undecided", ""},
		{"sqrt(a)*sqrt(b)*n/n", "sqrt(a*b)", "undecided", "undecided", ""},
		// Safe merges are accepted.
		{"exp(1000)*sqrt(2)*sqrt(3)", "exp(1000)*sqrt(6)", "true", "true", ""},
		{"sqrt(-1)*sqrt(-1)", "-1", "true", "true", ""},
		// The value is -1, but sqrt(-1) is outside the interval evaluator: undecided, not "true".
		{"sqrt(-1)*sqrt(-1)", "1", "true", "undecided", ""},
		{"sqrt(n)*sqrt(n)/n", "1", "true", "true", ""},
		{"sqrt(n)*sqrt(n+1)*n/n", "0", "false", "false", ""},
	})
	// The displayed sequence is the original when the simplifier would change the value.
	got, err := EventuallyConstantString("sqrt(-1)*sqrt(-1)", "n", "-1")
	if err != nil || strings.Contains(got, "sequence = 1,") || !strings.Contains(got, "equals_target = true") {
		t.Errorf("eventually_constant(sqrt(-1)*sqrt(-1), n, -1) = %q, %v; the displayed sequence must not be the merged 1", got, err)
	}
}

// The limit engine does not terminate on abs, sign and floor (limit(abs(x), x, 5) hangs on the
// baseline too); eventual-constancy decisions never reach it for those, so they answer at once.
func TestGfzjsEventualConstancyDoesNotReachNonterminatingLimits(t *testing.T) {
	for _, seq := range []string{"abs(n)", "abs(1/n)", "sign(1/n)", "abs(n)-n", "abs(n)/n", "floor(1/n)", "abs(sin(n))", "abs(n-5)", "sign(n-5)"} {
		seq := seq
		gfzjsWithin(t, 60*time.Second, "eventually_constant("+seq+", n)", func() {
			EventuallyConstantString(seq, "n")
		})
		gfzjsWithin(t, 60*time.Second, "metric_sequence_converges("+seq+", discrete, 1, n)", func() {
			MetricSequenceConvergesString(seq, "discrete", "1", "n")
		})
	}
	// The slow case of the review: a limit-engine call of 16 s that the certificate makes unneeded.
	start := time.Now()
	got, err := EventuallyConstantString("(3^n+2^n)^(1/n)", "n")
	if err != nil || !strings.Contains(got, "eventually_constant = false") {
		t.Errorf("eventually_constant((3^n+2^n)^(1/n), n) = %q, %v", got, err)
	}
	if elapsed := time.Since(start); elapsed > 5*time.Second {
		t.Errorf("eventually_constant((3^n+2^n)^(1/n), n) took %v; the exp-log certificate needs no limit", elapsed)
	}
}

func TestGfzjsSequenceHelpers(t *testing.T) {
	parse := func(s string) string {
		out, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatal(err)
		}
		return formatExpr(sequenceResolveSigns(out, "n"))
	}
	for in, want := range map[string]string{
		"abs(n)":            "n",
		"abs(1/n)":          "1/n",
		"abs(-n)":           "n",
		"sign(1/n)":         "1",
		"sgn(-n)":           "-1",
		"abs(n)/n":          "n/n",
		"abs(n-5)":          "n - 5",
		"abs(5-n)":          "-((5 - n))",
		"sign(n-5)":         "1",
		"sign(5-n)":         "-1",
		"abs(n-5)+abs(5-n)": "n - 5 + -((5 - n))",
		"abs(sin(n))":       "abs(sin(n))",
		"abs(exp(n-5))":     "exp(n - 5)",
		"sign(n+exp(n))":    "1",
	} {
		if got := parse(in); got != want {
			t.Errorf("sequenceResolveSigns(%s) = %s; want %s", in, got, want)
		}
	}

	for _, tc := range []struct {
		expr string
		in   bool
	}{
		{"exp(-n)", true},
		{"(1/2)^n", true},
		{"1/sqrt(n)", true},
		{"(1+1/n)^n", true},
		{"n^(1/n)", true},
		{"(3^n+2^n)^(1/n)", true},
		{"log(1+1/n)", true},
		{"pi*n+exp(-n)", true},
		{"sqrt(n+1)-sqrt(n)", true},
		// Not in the class: sign of a base or denominator unknown (a pole or branch point on
		// (0, infinity)), a negative base, oscillation, a parameter, a nonsmooth function.
		{"sqrt(5-n)", false},
		{"log(1-n)", false},
		{"1/(n*(1-n)*0)", false},
		{"(-2)^n", false},
		{"(-1)^n", false},
		{"sin(n)", false},
		{"a*exp(-n)", false},
		{"abs(n-5)", false},
		{"floor(1/n)", false},
		{"1/(n-5)", true},
		{"sqrt(n-5)", true},
		{"log(n-5)", true},
		{"(1-1/n)^n", true},
		{"n^(1/2)/(1-n)", true},
		{"1/(n^2-4*n+4)", true},
	} {
		parsed, err := parseStandaloneExpr(tc.expr)
		if err != nil {
			t.Fatal(err)
		}
		if got, _ := sequenceInExpLogClass(parsed, "n"); got != tc.in {
			t.Errorf("sequenceInExpLogClass(%s) = %v; want %v", tc.expr, got, tc.in)
		}
	}

	for in, want := range map[string]string{
		"atan(n)":         "n",
		"3+exp(-n)":       "n",
		"-exp(-n)":        "n",
		"2*tanh(1/n)":     "n",
		"5-1/n":           "n",
		"2^(n+1)":         "n",
		"sqrt(n+1)":       "n",
		"(n+1)^3":         "n",
		"atan(exp(-n))+1": "n",
		"(1+1/n)^n":       "(1 + 1/n)^n",
		"sin(n)":          "sin(n)",
		"n/(n+1)":         "n/(n + 1)",
		"exp(n)+exp(-n)":  "exp(n) + exp(-n)",
	} {
		parsed, err := parseStandaloneExpr(in)
		if err != nil {
			t.Fatal(err)
		}
		core, _ := sequencePeelInjective(parsed, "n")
		if got := formatExpr(core); got != want {
			t.Errorf("sequencePeelInjective(%s) = %s; want %s", in, got, want)
		}
	}
}

// The certificate agrees with brute force: a formula it calls nonconstant takes different float64
// values at integers, and formulas that are constant on a tail never get a "false".
func TestGfzjsExpLogCertificateAgreesWithEvaluation(t *testing.T) {
	for _, seq := range []string{"exp(-n)", "(1/2)^n", "1/sqrt(n)", "(1+1/n)^n", "n^(1/n)", "atan(n)", "log(1+1/n)"} {
		parsed, _ := parseStandaloneExpr(seq)
		first, ok1 := constantNumericValue(parsed, map[string]complex128{"n": 20})
		second, ok2 := constantNumericValue(parsed, map[string]complex128{"n": 21})
		if !ok1 || !ok2 || first == second {
			t.Errorf("%s: expected distinct float values at 20 and 21", seq)
		}
	}
	// Constant formulas that merely look n-dependent are never certified nonconstant.
	for _, seq := range []string{"exp(n)*exp(-n)", "exp(log(n))/n", "log(n^2)-2*log(n)", "sqrt(n)*sqrt(n)/n", "2^n/2^n", "4^n/(2^n*2^n)", "(n+1)^2-n^2-2*n"} {
		out, err := decideEventual(seq, "n", nil)
		if err != nil {
			t.Fatal(err)
		}
		if out.constant == triNo {
			t.Errorf("decideEventual(%s) = not constant, but the formula is constant (%s)", seq, out.reason)
		}
	}
}

// The sign a rational function takes beyond its Cauchy root bound is the sign at every point
// beyond the bound, computed here in exact rational arithmetic.
func TestGfzjsRationalFunctionSignBeyondRootBound(t *testing.T) {
	for _, text := range []string{
		"n-5", "5-n", "1-1/n", "1/n-1", "(n-1)/(n+2)", "(n-100)*(n+50)/(n^2+1)", "n^3-6*n^2+11*n-6",
		"(2*n-7)/(3-n)", "1/(n^2-4*n+4)", "(n^2-10*n+25)/(n^3-1000)", "-3/(n-1/2)", "n^2-1000000",
		"(n-1)^2*(n-2)^3/(n+3)", "1/1000-1/n", "(n-7)/(n-7000)",
	} {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		f, ok := seqASTRationalFunction(parsed, "n")
		if !ok {
			t.Errorf("%s: not read as a rational function", text)
			continue
		}
		sign, threshold, ok := seqRatFuncSignBeyond(f)
		if !ok || sign == 0 {
			t.Errorf("%s: no sign claimed (ok=%v)", text, ok)
			continue
		}
		evalAt := func(p seqPoly, x *big.Rat) *big.Rat {
			sum := new(big.Rat)
			for i := len(p) - 1; i >= 0; i-- {
				sum.Mul(sum, x)
				sum.Add(sum, p[i])
			}
			return sum
		}
		for _, offset := range []*big.Rat{big.NewRat(1, 1000), big.NewRat(1, 1), big.NewRat(37, 3), big.NewRat(1000, 1)} {
			x := new(big.Rat).Add(threshold, offset)
			num, den := evalAt(f.num, x), evalAt(f.den, x)
			if num.Sign() == 0 || den.Sign() == 0 || num.Sign()*den.Sign() != sign {
				t.Errorf("%s: claimed sign %d beyond %s, but num/den = %s/%s at %s", text, sign, threshold.RatString(), num.RatString(), den.RatString(), x.RatString())
			}
		}
	}
	// Not rational functions: another symbol, a function, a fractional power, a zero denominator.
	for _, text := range []string{"a*n", "sin(n)", "n^(1/2)", "1/(n-n)", "exp(n)", "n^100"} {
		parsed, _ := parseStandaloneExpr(text)
		if f, ok := seqASTRationalFunction(parsed, "n"); ok {
			if _, _, signed := seqRatFuncSignBeyond(f); signed {
				t.Errorf("%s: unexpectedly read as a signed rational function", text)
			}
		}
	}
}

// The class threshold of a sign claim: the points where an exp-log formula is evaluated lie beyond
// it, where the formula is analytic.
func TestGfzjsExpLogClassThreshold(t *testing.T) {
	for text, want := range map[string]string{
		"exp(-n)":            "0",
		"(1+1/n)^n":          "0",
		"(1-1/n)^n":          "2",
		"sqrt(n-5)":          "6",
		"log(n-100)":         "101",
		"1/(n-3)":            "4",
		"1/n+1/(n-3)":        "4",
		"sqrt(n-5)+1/(n-20)": "21",
	} {
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		ok, threshold := sequenceInExpLogClass(parsed, "n")
		if !ok || threshold.RatString() != want {
			t.Errorf("sequenceInExpLogClass(%s) = %v, threshold %v; want threshold %s", text, ok, threshold, want)
		}
	}
}
