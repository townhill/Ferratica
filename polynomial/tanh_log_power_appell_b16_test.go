package polynomial

import (
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

// RUBI batch 16, tanh/coth of a + b*log(x) to a symbolic power (integrate_hyperbolic_log_power.go):
// the eight rows answered by x*F1(1/(2b); -p, p; 1+1/(2b); W, -W) with W = exp(2a) x^(2b), and the
// symbolic-exponent extension of the binomial product builder (binomialSymbolicNS) behind them.

var hyperbolicLogPowerB16Rows = []struct {
	integrand string
	params    []string
	expected  string
}{
	{"tanh(a+b*log(x))^p", []string{"a", "b", "p"}, "x*(-1+e^(2*a)*x^(2*b))^p*AppellF1(1/2/b,-p,p,1/2*(2+1/b),e^(2*a)*x^(2*b),-e^(2*a)*x^(2*b))/(1-e^(2*a)*x^(2*b))^p"},
	{"tanh(a+log(x))^p", []string{"a", "p"}, "x*(-1+e^(2*a)*x^2)^p*AppellF1(1/2,-p,p,3/2,e^(2*a)*x^2,-e^(2*a)*x^2)/(1-e^(2*a)*x^2)^p"},
	{"tanh(a+2*log(x))^p", []string{"a", "p"}, "x*(-1+e^(2*a)*x^4)^p*AppellF1(1/4,-p,p,5/4,e^(2*a)*x^4,-e^(2*a)*x^4)/(1-e^(2*a)*x^4)^p"},
	{"tanh(a+3*log(x))^p", []string{"a", "p"}, "x*(-1+e^(2*a)*x^6)^p*AppellF1(1/6,-p,p,7/6,e^(2*a)*x^6,-e^(2*a)*x^6)/(1-e^(2*a)*x^6)^p"},
	{"coth(a+b*log(x))^p", []string{"a", "b", "p"}, "x*(-1-e^(2*a)*x^(2*b))^p*AppellF1(1/2/b,p,-p,1/2*(2+1/b),e^(2*a)*x^(2*b),-e^(2*a)*x^(2*b))/(1+e^(2*a)*x^(2*b))^p"},
	{"coth(a+log(x))^p", []string{"a", "p"}, "x*(-1-e^(2*a)*x^2)^p*AppellF1(1/2,p,-p,3/2,e^(2*a)*x^2,-e^(2*a)*x^2)/(1+e^(2*a)*x^2)^p"},
	{"coth(a+2*log(x))^p", []string{"a", "p"}, "x*(-1-e^(2*a)*x^4)^p*AppellF1(1/4,p,-p,5/4,e^(2*a)*x^4,-e^(2*a)*x^4)/(1+e^(2*a)*x^4)^p"},
	{"coth(a+3*log(x))^p", []string{"a", "p"}, "x*(-1-e^(2*a)*x^6)^p*AppellF1(1/6,p,-p,7/6,e^(2*a)*x^6,-e^(2*a)*x^6)/(1+e^(2*a)*x^6)^p"},
}

func b16Rat(n int64) *big.Rat { return big.NewRat(n, 1) }

func parseRatB16(t *testing.T, text string) *big.Rat {
	t.Helper()
	r, ok := evalNumericRationalConstant(mustParseExpr(t, text))
	if !ok {
		t.Fatalf("%q is not a rational constant", text)
	}
	return r
}

// evalB16 evaluates a text expression with forward-mode complex AD at x, returning value and d/dx.
func evalB16(t *testing.T, text string, env map[string]complex128, x complex128) cdual {
	t.Helper()
	full := map[string]complex128{"x": x}
	for k, v := range env {
		full[k] = v
	}
	v, err := cdEval(mustParseExpr(t, text), "x", full)
	if err != nil {
		t.Fatalf("cdEval(%q) at x=%v: %v", text, x, err)
	}
	return v
}

func TestHyperbolicLogPowerAppellB16_RowsIntegrateToCertifiedAppellF1(t *testing.T) {
	for _, row := range hyperbolicLogPowerB16Rows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			got, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams: %v", err)
			}
			if !strings.Contains(got, "AppellF1(") {
				t.Fatalf("no AppellF1 in the answer: %q", got)
			}
			for _, bad := range []string{"Undecided", "Non-elementary", "Unsupported"} {
				if strings.Contains(got, bad) {
					t.Fatalf("answer reports %q: %q", bad, got)
				}
			}
			if !RubiResultEquivalent(row.integrand, "x", got, row.expected) {
				t.Errorf("answer %q is not RUBI-equivalent to %q", got, row.expected)
			}
			// The derivative of the answer is the integrand at both parameter sets of the verifier.
			if v := verifyHypergeometricAnswerByComplexAD(row.integrand, got, "x"); v == nil || !v.Certifies() {
				t.Errorf("complex AD does not certify %q: %+v", got, v)
			}
		})
	}
}

// The rows reach the route through the service, tagged as the hyperbolic-of-log route.
func TestHyperbolicLogPowerAppellB16_ServiceMethodAndCertificate(t *testing.T) {
	out, err := IntegrateExpr("tanh(a+b*log(x))^p", "x", &IntegrateOptions{
		Params: []string{"a", "b", "p"}, AllowSplit: true, AllowHeuristics: true, Verify: true,
	})
	if err != nil || out == nil {
		t.Fatalf("IntegrateExpr: %v", err)
	}
	if out.Status != IntegrationStatusSuccess || out.Certificate == nil ||
		out.Certificate.Method != "appell-f1-hyperbolic-log-power" || !out.Certificate.Verified {
		t.Fatalf("unexpected outcome: status=%v cert=%+v", out.Status, out.Certificate)
	}
	if out.Semantics != IntegrationSemanticCertifiedSpecialFunction {
		t.Errorf("semantics = %v, want certified special function", out.Semantics)
	}
}

// The exact unit claims of the file comment, at a = 0.3, b = 0.7, p = 0.4:
//   - U = tanh(theta)^p / ((W-1)^p (W+1)^(-p)) has zero derivative AND is identically 1 (K = 0
//     because Im(W-1) = Im(W+1)); likewise for coth;
//   - Lemma B's prefactor (W-1)^p/(1-W)^p also has zero derivative but is NOT 1: it is
//     exp(+-i pi p) on the two half planes Im W > 0 and Im W < 0.
func TestHyperbolicLogPowerAppellB16_UnitIsTrivialAndLemmaBPrefactorIsNot(t *testing.T) {
	env := map[string]complex128{"a": 0.3, "b": 0.7, "p": 0.4}
	const w = "exp(2*a)*x^(2*b)"
	tanhUnit := "tanh(a+b*log(x))^p/((" + w + "-1)^p*(" + w + "+1)^(-p))"
	cothUnit := "coth(a+b*log(x))^p/((1-" + w + ")^(-p)*(-1-" + w + ")^p)"
	prefactor := "(" + w + "-1)^p/(1-" + w + ")^p"
	var above, below int
	for _, r := range []float64{0.3, 0.9, 1.4, 2.5} {
		for _, phi := range []float64{0.3, 1.1, 2.0, 2.9, -0.3, -1.1, -2.0, -2.9} {
			x := cmplx.Rect(r, phi)
			for name, text := range map[string]string{"tanh": tanhUnit, "coth": cothUnit} {
				u := evalB16(t, text, env, x)
				if cmplx.Abs(u.v-1) > 1e-9 {
					t.Errorf("%s unit at x=%v is %v, want 1", name, x, u.v)
				}
				if cmplx.Abs(u.d) > 1e-8 {
					t.Errorf("%s unit derivative at x=%v is %v, want 0", name, x, u.d)
				}
			}
			pf := evalB16(t, prefactor, env, x)
			if cmplx.Abs(pf.d) > 1e-8 {
				t.Errorf("Lemma B prefactor derivative at x=%v is %v, want 0", x, pf.d)
			}
			side := imag(evalB16(t, w, env, x).v)
			if side == 0 {
				continue
			}
			want := cmplx.Exp(complex(0, math.Copysign(math.Pi*0.4, side)))
			if cmplx.Abs(pf.v-want) > 1e-9 {
				t.Errorf("Lemma B prefactor at x=%v (Im W=%.3g) is %v, want %v", x, side, pf.v, want)
			}
			if side > 0 {
				above++
			} else {
				below++
			}
		}
	}
	if above == 0 || below == 0 {
		t.Fatalf("grid missed a half plane (above=%d below=%d)", above, below)
	}
}

// Declines: the route must not touch these (they belong to other routes, or are not of the form).
func TestHyperbolicLogPowerAppellB16_Declines(t *testing.T) {
	for _, text := range []string{
		"tanh(a+b*x)^p",                     // linear, not log: owned by other routes
		"tanh(a+b*log(x))^2",                // integer power is elementary
		"tanh(a+b*log(x))^(-3)",             // integer power
		"tanh(a+b*log(x))",                  // bare tanh, exponent 1
		"tanh(log(x)^2)^p",                  // log squared
		"tanh(a+b*log(x)*x)^p",              // log(x) times x
		"tanh(a+b*log(2*x))^p",              // log of a scaled variable
		"tanh(a)^p",                         // no log(x) at all
		"tanh(a+log(x)-log(x))^p",           // slope cancels to zero
		"tanh(a+b*log(x))^p*sin(x)",         // an extra x-dependent factor
		"tanh(a+log(x))^p*tanh(a+log(x))^q", // two hyperbolic factors
		"sinh(a+b*log(x))^p",                // not tanh/coth
		"x^2*tanh(a+b*log(x))^(p-p+2)",      // an integer exponent in disguise
	} {
		text := text
		t.Run(text, func(t *testing.T) {
			if in, ok := matchHyperbolicLogPowerIntegrand(mustParseExpr(t, text), "x"); ok {
				t.Fatalf("matched %q: %+v", text, in)
			}
			if ans, _, ok := appellF1HyperbolicLogPowerCandidate(mustParseExpr(t, text), "x"); ok {
				t.Fatalf("candidate answered %q: %q", text, ans)
			}
		})
	}
	// m+1 = 0 matches (the matcher reads the product) but the builder declines: s = 0 is the pole of
	// Lemma A.
	for _, text := range []string{"tanh(a+b*log(x))^p/x", "coth(a+2*log(x))^p/x", "x^(-3)*tanh(a+log(x))^p"} {
		if ans, _, ok := appellF1HyperbolicLogPowerCandidate(mustParseExpr(t, text), "x"); ok {
			t.Errorf("candidate answered %q at a pole of Lemma A: %q", text, ans)
		}
	}
	// End to end, the route does not claim tanh(a+b*x)^p or an integer power of tanh(a+b*log(x)).
	for _, text := range []string{"tanh(a+b*x)^p", "tanh(a+b*log(x))^2"} {
		out, err := IntegrateExpr(text, "x", &IntegrateOptions{
			Params: []string{"a", "b", "p"}, AllowSplit: true, AllowHeuristics: true, Verify: true,
		})
		if err != nil {
			continue // an error is not a claim by this route
		}
		if out != nil && out.Certificate != nil && out.Certificate.Method == "appell-f1-hyperbolic-log-power" {
			t.Errorf("%s claimed by the hyperbolic-of-log route: %q", text, out.Formatted)
		}
	}
}

// The matcher accepts the families it advertises, with the exponent n = 2*slope numeric when it is a
// nonzero integer and symbolic otherwise.
func TestHyperbolicLogPowerAppellB16_MatcherExponentKinds(t *testing.T) {
	cases := []struct {
		text    string
		wantN   int64  // 0 when symbolic
		wantSym string // "" when numeric
	}{
		{"tanh(a+log(x))^p", 2, ""},
		{"coth(a+3*log(x))^p", 6, ""},
		{"tanh(a-log(x))^p", -2, ""},
		{"tanh(log(x))^p", 2, ""},
		{"tanh(a+b*log(x))^p", 0, "2*b"},
		{"tanh(a+log(x)/4)^p", 0, "1/2"},
		{"x^2*tanh(a+b*log(x))^(1/3)", 0, "2*b"},
	}
	for _, tc := range cases {
		in, ok := matchHyperbolicLogPowerIntegrand(mustParseExpr(t, tc.text), "x")
		if !ok {
			t.Errorf("%s: not matched", tc.text)
			continue
		}
		if in.n != tc.wantN {
			t.Errorf("%s: n = %d, want %d", tc.text, in.n, tc.wantN)
		}
		if tc.wantSym == "" && in.nSym != nil {
			t.Errorf("%s: nSym = %s, want numeric n", tc.text, formatExpr(in.nSym))
		}
		if tc.wantSym != "" && (in.nSym == nil || strings.ReplaceAll(formatExpr(in.nSym), " ", "") != tc.wantSym) {
			t.Errorf("%s: nSym = %v, want %s", tc.text, in.nSym, tc.wantSym)
		}
		if len(in.bases) != 2 || len(in.units) != 0 {
			t.Errorf("%s: want two bases and no unit, got %d and %d", tc.text, len(in.bases), len(in.units))
		}
	}
}

// Families around the rows: x^m with symbolic m, a negative slope, a rational power, sqrt(coth).
func TestHyperbolicLogPowerAppellB16_RelativesAreCertified(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"x^2*tanh(a+b*log(x))^p", []string{"a", "b", "p"}},
		{"x^q*coth(a+b*log(x))^p", []string{"a", "b", "p", "q"}},
		{"tanh(a-b*log(x))^p", []string{"a", "b", "p"}},
		{"tanh(a+log(x))^(1/3)", []string{"a"}},
		{"sqrt(coth(a+2*log(x)))", []string{"a"}},
		{"tanh(log(x))^p", []string{"p"}},
		{"tanh(a+log(x)/4)^p", []string{"a", "p"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			ans, ver, ok := appellF1HyperbolicLogPowerCandidate(mustParseExpr(t, tc.integrand), "x")
			if !ok || !strings.Contains(ans, "AppellF1(") {
				t.Fatalf("not answered: ok=%v ans=%q ver=%+v", ok, ans, ver)
			}
			if ver == nil || !ver.Certifies() {
				t.Fatalf("not certified: %+v", ver)
			}
			// Independent re-check against the integrand text.
			if v := verifyHypergeometricAnswerByComplexAD(tc.integrand, ans, "x"); !v.Certifies() {
				t.Errorf("re-verification failed: %+v", v)
			}
		})
	}
}

// symbolicNProductB16 is C * (x^(2b) - 1)^p (x^(2b) + 1)^(-p) as a binomialProductIntegrand with the
// symbolic exponent n = 2*b, built by hand (no matcher reads such bases).
func symbolicNProductB16(t *testing.T) *binomialProductIntegrand {
	t.Helper()
	in := &binomialProductIntegrand{cRat: b16Rat(1), m: b16Rat(0), nSym: mustParseExpr(t, "2*b")}
	in.bases = []*binomialFactor{
		{base: mustParseExpr(t, "x^(2*b)-1"), a: mustParseExpr(t, "-1"), b: mustParseExpr(t, "1"),
			aRat: b16Rat(-1), bRat: b16Rat(1), pSym: mustParseExpr(t, "p")},
		{base: mustParseExpr(t, "1+x^(2*b)"), a: mustParseExpr(t, "1"), b: mustParseExpr(t, "1"),
			aRat: b16Rat(1), bRat: b16Rat(1), pSym: mustParseExpr(t, "-p")},
	}
	return in
}

// The symbolic-n builder at b = 1 equals the numeric-n builder on (x^2-1)^p (x^2+1)^(-p), as
// functions: the answers are compared at complex points with p = 0.4 (substituting b = 1 into the
// symbolic answer), and both are certified against the same integrand.
func TestBinomialHypergeometricSymbolicN_AgreesWithNumericNAtB1(t *testing.T) {
	symIn := symbolicNProductB16(t)
	symExpr := mustParseExpr(t, "(x^(2*b)-1)^p*(x^(2*b)+1)^(-p)")
	symAnswer, ver, ok := appellF1CandidateFromIntegrand(symIn, symExpr, "x")
	if !ok || ver == nil || !ver.Certifies() {
		t.Fatalf("symbolic-n builder: ok=%v ver=%+v answer=%q", ok, ver, symAnswer)
	}
	if !strings.Contains(symAnswer, "AppellF1(1/(2*b)") {
		t.Errorf("s = 1/(2*b) expected in the answer: %q", symAnswer)
	}
	numExpr := mustParseExpr(t, "(x^2-1)^p*(x^2+1)^(-p)")
	numAnswer, ver, ok := appellF1BinomialProductCandidate(numExpr, "x")
	if !ok || ver == nil || !ver.Certifies() {
		t.Fatalf("numeric-n builder: ok=%v ver=%+v answer=%q", ok, ver, numAnswer)
	}
	symAST, numAST := mustParseExpr(t, symAnswer), mustParseExpr(t, numAnswer)
	env := map[string]complex128{"b": 1, "p": 0.4}
	for _, x := range []complex128{complex(0.3, 0.1), complex(-0.4, 0.1), complex(0.5, -0.2), complex(0.2, 0.35), complex(-0.6, -0.15)} {
		full := func(extra map[string]complex128) map[string]complex128 {
			m := map[string]complex128{"x": x}
			for k, v := range extra {
				m[k] = v
			}
			return m
		}
		sv, err1 := cdEval(symAST, "x", full(env))
		nv, err2 := cdEval(numAST, "x", full(map[string]complex128{"p": 0.4}))
		if err1 != nil || err2 != nil {
			t.Fatalf("eval at %v: %v / %v", x, err1, err2)
		}
		if cmplx.Abs(sv.v-nv.v) > 1e-10*(1+cmplx.Abs(nv.v)) || cmplx.Abs(sv.d-nv.d) > 1e-10*(1+cmplx.Abs(nv.d)) {
			t.Errorf("x=%v: symbolic-n (%v, %v) != numeric-n (%v, %v)", x, sv.v, sv.d, nv.v, nv.d)
		}
	}
}

// binomialSymbolicNS: s and s+1 as quotients of exact affine forms, the rational literal for a
// constant n, and a decline when n or m+1 is the zero form or s is a constant nonpositive integer.
func TestBinomialSymbolicNS_ExponentArithmetic(t *testing.T) {
	mk := func(m, n string, mSym string) *binomialProductIntegrand {
		in := &binomialProductIntegrand{cRat: b16Rat(1), m: parseRatB16(t, m), nSym: mustParseExpr(t, n)}
		if mSym != "" {
			in.mSym = mustParseExpr(t, mSym)
		}
		return in
	}
	cases := []struct {
		name         string
		in           *binomialProductIntegrand
		wantS, wantG string // "" means decline
	}{
		{"m=0, n=2b", mk("0", "2*b", ""), "1/(2*b)", "(1+2*b)/(2*b)"},
		{"m=2, n=2b", mk("2", "2*b", ""), "3/(2*b)", "(3+2*b)/(2*b)"},
		{"m=q (symbolic), n=2b", mk("0", "2*b", "q"), "(1+q)/(2*b)", "(1+2*b+q)/(2*b)"},
		{"constant n=1/2, m=0", mk("0", "1/2", ""), "2", "3"},
		{"constant n=-1/2, m=0", mk("0", "-1/2", ""), "-2", ""}, // s = -2: ga = -1 is a pole
		{"constant n=1/3, m=-1", mk("-1", "1/3", ""), "", ""},   // m+1 = 0
		{"zero n", mk("0", "b-b", ""), "", ""},
	}
	for _, tc := range cases {
		s, g, ok := binomialSymbolicNS(tc.in)
		if tc.wantS == "" || tc.wantG == "" {
			if ok {
				t.Errorf("%s: want a decline, got s=%s s+1=%s", tc.name, formatExpr(s), formatExpr(g))
			}
			continue
		}
		if !ok {
			t.Errorf("%s: declined", tc.name)
			continue
		}
		if got := strings.ReplaceAll(formatExpr(s), " ", ""); got != tc.wantS {
			t.Errorf("%s: s = %s, want %s", tc.name, got, tc.wantS)
		}
		if got := strings.ReplaceAll(formatExpr(g), " ", ""); got != tc.wantG {
			t.Errorf("%s: s+1 = %s, want %s", tc.name, got, tc.wantG)
		}
	}
}

// A numeric-n product never reaches the symbolic-n helpers: they are inert for nSym == nil.
func TestBinomialSymbolicNS_NumericNIsUntouched(t *testing.T) {
	in, ok := matchBinomialProductIntegrand(mustParseExpr(t, "(x^2-1)^p*(x^2+1)^(-p)"), "x")
	if ok && in.nSym != nil {
		t.Fatalf("matchBinomialProductIntegrand must never set nSym, got %s", formatExpr(in.nSym))
	}
	if _, _, ok := binomialSymbolicNS(&binomialProductIntegrand{cRat: b16Rat(1), m: b16Rat(0), n: 2}); ok {
		t.Error("binomialSymbolicNS must decline when nSym is unset")
	}
	if _, ok := binomialS(&binomialProductIntegrand{cRat: b16Rat(1), m: b16Rat(0), nSym: mustParseExpr(t, "2*b")}); ok {
		t.Error("binomialS must decline a symbolic n")
	}
}
