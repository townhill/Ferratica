package polynomial

import (
	"math/big"
	"testing"
	"time"

	"ferratica/parser"
)

// Regression for Ferratica-g7vy: int(cos(1/4*pi+1/2*x)^4, x) HUNG and (with verification
// disabled) returned a WRONG antiderivative. Root cause: the exact even-power trig reduction
// (tryIntegrateTrigEvenPowerReduction) extracted the affine argument's scale via detectAffineTrigArg,
// which only accepts a RATIONAL offset and so rejected a symbolic phase like pi/4. Phase-shifted
// even powers then fell through to the Weierstrass/hypertangent path, which produced a wrong secular
// term (wrong chain-rule factor); the wrong result then hung the secondary verifier on a
// super-polynomial GCD reconciling incommensurate sub-angles.
//
// The fix (affineTrigRationalScale) extracts the rational scale b by differentiation, accepting ANY
// variable-free offset (symbolic constants included), so the correct reduction handles every affine
// argument. These tests assert: no hang, and the derivative of the returned primitive equals the
// integrand (checked by central finite differences, independent of the symbolic differentiator).

func fdEvalNumeric(t *testing.T, exprStr string, x *big.Rat) (*big.Float, bool) {
	t.Helper()
	a, errs := parser.Parse(exprStr)
	if len(errs) > 0 || a == nil {
		return nil, false
	}
	const prec = uint(280)
	eps := new(big.Float).SetPrec(prec).SetFloat64(1e-70)
	sub := substituteSymbolAST(cloneExprAST(a), "x", ratToAST(x))
	v, err := evalNumericExpr(sub, prec, eps)
	if err != nil || v == nil {
		return nil, false
	}
	return v, true
}

// Ferratica-2hdo/xfts: this helper runs INSIDE the child process, so it calls the
// integrator directly. The previous version raced an unjoined goroutine against time.After, and
// on expiry the worker was neither cancelled nor joined -- IntegrateString's TimeLimit is
// cooperative and cannot interrupt a single exact operation -- so it kept consuming CPU beside
// every later subtest. The bound now lives in BLRunBounded, which kills the process.
func assertIntegralDerivativeMatches(t *testing.T, integrand string) {
	t.Helper()
	result, err := IntegrateString(integrand, "x", NoOpTracer{})
	if err != nil {
		t.Fatalf("IntegrateString(%q) error: %v", integrand, err)
	}
	if result == "" || IsNoElementaryAnswerOutput(result) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, result)
	}
	// Central finite difference of the returned primitive vs the integrand at several points.
	checked := 0
	for _, p := range []*big.Rat{big.NewRat(37, 100), big.NewRat(-29, 40), big.NewRat(91, 80), big.NewRat(13, 50)} {
		h := big.NewRat(1, 1000000)
		fp, ok1 := fdEvalNumeric(t, result, new(big.Rat).Add(p, h))
		fm, ok2 := fdEvalNumeric(t, result, new(big.Rat).Sub(p, h))
		ig, ok3 := fdEvalNumeric(t, integrand, p)
		if !ok1 || !ok2 || !ok3 {
			continue
		}
		fd := new(big.Float).Quo(new(big.Float).Sub(fp, fm), new(big.Float).SetFloat64(2.0/1000000))
		if new(big.Float).Abs(new(big.Float).Sub(fd, ig)).Cmp(big.NewFloat(1e-4)) > 0 {
			t.Fatalf("%q: WRONG primitive — d/dx(result)=%.8f but integrand=%.8f at x=%s\n  result=%s",
				integrand, fd, ig, p.RatString(), result)
		}
		checked++
	}
	if checked == 0 {
		t.Fatalf("%q: could not finite-difference-check the result %q", integrand, result)
	}
}

// trigAffineEvenPowerCases is shared by the registration and the tests, so a row cannot drift
// between them. The reported case is row 0.
var trigAffineEvenPowerCases = []string{
	"cos(1/4*pi+1/2*x)^4", // the reported integral
	"cos(1/4*pi+x)^4",
	"cos(1/4*pi+1/2*x)^2",
	"cos(1/4*pi+1/2*x)^6",
	"sin(pi/3+2*x)^4",
	"sin(1/6*pi+x)^2",
	"tan(pi/6+x)^2",
	"cos(2+x)^4",      // rational symbolic-free offset
	"cos(1/4*pi-x)^4", // negative scale with phase
	"cos(x)^4",        // baseline: no phase
	"cos(x/2)^4",      // baseline: scale, no phase
}

func init() {
	for _, expr := range trigAffineEvenPowerCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("trig-affine-even-power", expr), func(t *testing.T) {
			assertIntegralDerivativeMatches(t, expr)
		})
	}
}

func trigAffineEvenPowerBounded(t *testing.T, expr string) {
	t.Helper()
	BLRunBounded(t, blPolySubprocKey("trig-affine-even-power", expr),
		parallelLoadTimeout(120*time.Second))
}

// TestTrigAffineEvenPower_ReportedCase is the exact reported integral.
func TestTrigAffineEvenPower_ReportedCase(t *testing.T) {
	trigAffineEvenPowerBounded(t, trigAffineEvenPowerCases[0])
}

// TestTrigAffineEvenPower_Family covers the general family: sin/cos/tan to an even power of an
// affine argument a + b*x with a symbolic (pi-based) or rational phase and various scales -- plus
// the no-phase and no-scale baselines that already worked.
func TestTrigAffineEvenPower_Family(t *testing.T) {
	for _, c := range trigAffineEvenPowerCases[1:] {
		c := c
		t.Run(c, func(t *testing.T) { trigAffineEvenPowerBounded(t, c) })
	}
}
