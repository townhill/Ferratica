package algebraic_test

// Regression for the RUBI-audit cubic-root internal-error family (Ferratica-eqbc):
// elementary cubic-root algebraic integrals reached logarithmic-part construction, failed
// the exact derivative verification gate, and declined with "constructed logarithmic part
// failed exact derivative verification".
//
// Two shared algorithmic gaps were closed:
//
//  1. DIVISOR-SUM LOG TERMS (kDivisorSumLogTermL1): the residue divisor of an irreducible
//     orbit P(z) can contain places over denominator primes that stay NONLINEAR over
//     K = Q[z]/(P) (e.g. x²+x+1 over K = Q(3^(1/3)) for ∫dx/((x³−1)(x³+2)^(1/3)) — the
//     correct argument is y − 27z²·x, cutting all three points y = 3^(1/3)·x at once).
//     The single-K-rational-place ladder could not see those places; the divisor-sum
//     construction computes the residue branch gcd_y(F, A − z·D') in L = K[x]/(q) and
//     imposes deg(q) exact K-linear vanishing conditions per block. Every emitted term is
//     accepted ONLY after the exact function-field trace verification reproduces the
//     reduced remainder (the in-pipeline certificate).
//
//  2. SUPERELLIPTIC GENUS-0 PARAMETERIZATION (parameterizeSuperellipticGenusZero): for
//     y^n = c·(x−a)^(n−1)·(x−b) the curve is rational via s = y/(x−a), and correct log
//     arguments (e.g. (y+x−1)/(y−x+1) for ∫((x−1)²(x+1))^(1/3)/x² dx) have poles at a
//     SINGLE infinite place — unreachable by polynomial candidate spans. The whole reduced
//     differential is integrated exactly as a rational function of s instead.
//
// The numeric derivative check below is supporting evidence on top of those exact
// in-pipeline certificates: results may contain RootSum-expanded complex log coefficients
// (e.g. (−1±√−3)/2·cbrt(1/81)), so the evaluator works over complex128 and compares
// d/dx Re F(x) against the (real) integrand away from branch points.

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"math/rand"
	"os"
	"strings"
	"testing"
	"time"

	"ferratica/algebraic"
	"ferratica/ast"
	"ferratica/parser"
	"ferratica/polynomial"
)

func evalComplexExpr(e ast.Expr, x complex128) (complex128, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		v, _ := new(big.Float).SetRat(n.Value).Float64()
		return complex(v, 0), nil
	case *ast.Symbol:
		switch strings.ToLower(n.Name) {
		case "x":
			return x, nil
		case "pi":
			return complex(math.Pi, 0), nil
		case "e":
			return complex(math.E, 0), nil
		}
		return 0, fmt.Errorf("unknown symbol %q", n.Name)
	case *ast.UnaryExpr:
		v, err := evalComplexExpr(n.Expr, x)
		if err != nil {
			return 0, err
		}
		if n.Op == ast.UnaryMinus {
			return -v, nil
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := evalComplexExpr(n.Left, x)
		if err != nil {
			return 0, err
		}
		r, err := evalComplexExpr(n.Right, x)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l + r, nil
		case ast.BinarySub:
			return l - r, nil
		case ast.BinaryMul:
			return l * r, nil
		case ast.BinaryDiv:
			return l / r, nil
		case ast.BinaryPow:
			return cmplx.Pow(l, r), nil
		}
		return 0, fmt.Errorf("unsupported binary op")
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 {
			return 0, fmt.Errorf("unsupported call")
		}
		v, err := evalComplexExpr(n.Args[0], x)
		if err != nil {
			return 0, err
		}
		switch strings.ToLower(n.Callee.Name) {
		case "log", "ln":
			return cmplx.Log(v), nil
		case "sqrt":
			return cmplx.Sqrt(v), nil
		case "cbrt":
			// Real branch on the positive real axis; sample ranges keep radicands there.
			return cmplx.Pow(v, complex(1.0/3.0, 0)), nil
		case "arctan", "atan":
			return cmplx.Atan(v), nil
		case "exp":
			return cmplx.Exp(v), nil
		case "sin":
			return cmplx.Sin(v), nil
		case "cos":
			return cmplx.Cos(v), nil
		case "tan":
			return cmplx.Tan(v), nil
		case "sec":
			return 1 / cmplx.Cos(v), nil
		case "csc":
			return 1 / cmplx.Sin(v), nil
		case "cot":
			return cmplx.Cos(v) / cmplx.Sin(v), nil
		case "arcsin", "asin":
			return cmplx.Asin(v), nil
		case "arccos", "acos":
			return cmplx.Acos(v), nil
		case "atanh", "arctanh":
			return cmplx.Atanh(v), nil
		case "asinh", "arcsinh":
			return cmplx.Asinh(v), nil
		case "floor":
			if math.Abs(imag(v)) > 1e-12 {
				return 0, fmt.Errorf("floor of complex value")
			}
			return complex(math.Floor(real(v)), 0), nil
		}
		return 0, fmt.Errorf("unsupported function %q", n.Callee.Name)
	}
	return 0, fmt.Errorf("unsupported node %T", e)
}

// assertCubicRootAntiderivativeInChild integrates and numerically checks d/dx Re F = f on [lo, hi],
// skipping non-smooth samples (branch crossings) via the second difference.
//
// CHILD-ONLY BY CONSTRUCTION (Ferratica-3xyw). It calls polynomial.IntegrateString
// SYNCHRONOUSLY and that call is NOT bounded: IntegrateExpr runs with IntegrateOptions.TimeLimit
// zero, and even when set that limit is cooperative and cannot interrupt a single exact operation.
// The mandatory gate runs `go test -timeout 0`, so a direct caller would hang the whole gate
// forever on a non-terminating integrand.
//
// Every caller must therefore go through algebraic.BLRunBounded, which runs this in a re-executed
// test binary and KILLS the child at the bound. The guard below enforces that structurally, so the
// hybrid state this replaced -- some callers isolated, some not -- cannot silently return.
func assertCubicRootAntiderivativeInChild(t *testing.T, integrand string, lo, hi float64) {
	t.Helper()
	if os.Getenv("BL_SUBPROC_CASE") == "" {
		t.Fatalf("assertCubicRootAntiderivativeInChild called outside the process-isolated guard "+
			"(integrand %q): route it through algebraic.BLRunBounded, or it can hang the gate "+
			"forever under -timeout 0", integrand)
	}
	res, err := polynomial.IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%q: errored: %v", integrand, err)
	}
	if strings.TrimSpace(res) == "" || polynomial.IsNoElementaryAnswerOutput(res) {
		t.Fatalf("%q: expected an elementary primitive, got %q", integrand, res)
	}

	fAST, e1 := parser.Parse(integrand)
	FAST, e2 := parser.Parse(res)
	if len(e1) > 0 || len(e2) > 0 || fAST == nil || FAST == nil {
		t.Fatalf("%q: could not parse integrand or result %q", integrand, res)
	}
	F := func(xv float64) (float64, bool) {
		v, err := evalComplexExpr(FAST, complex(xv, 0))
		if err != nil || math.IsNaN(real(v)) || math.IsInf(real(v), 0) {
			return 0, false
		}
		return real(v), true
	}
	rng := rand.New(rand.NewSource(42))
	const h = 1e-6
	matched := 0
	for tries := 0; tries < 400 && matched < 25; tries++ {
		xv := lo + (hi-lo)*rng.Float64()
		fm, ok1 := F(xv - h)
		f0, ok2 := F(xv)
		fp, ok3 := F(xv + h)
		if !ok1 || !ok2 || !ok3 {
			continue
		}
		if math.Abs(fp-2*f0+fm) > 1e-4 {
			continue // branch crossing / pole: skip, never a rejection
		}
		iv, err := evalComplexExpr(fAST, complex(xv, 0))
		if err != nil || math.Abs(imag(iv)) > 1e-9 || math.IsNaN(real(iv)) {
			continue
		}
		d1 := (fp - fm) / (2 * h)
		if math.Abs(d1-real(iv)) > 1e-4*(1+math.Abs(real(iv))) {
			t.Fatalf("%q: derivative mismatch at x=%v: dF=%v f=%v (result %s)", integrand, xv, d1, real(iv), res)
		}
		matched++
	}
	if matched < 25 {
		t.Fatalf("%q: too few valid numeric samples (%d) for result %s", integrand, matched, res)
	}
}

type cubicRootCase struct {
	integrand string
	lo, hi    float64
}

func cubicRootDivisorSumCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"1/((-1+x^3)*(2+x^3)^(1/3))", 1.5, 4},                  // RUBI audit (Timofeev #313)
		{"1/((3*x+3*x^2+x^3)*(3+3*x+3*x^2+x^3)^(1/3))", 0.5, 4}, // RUBI audit (Timofeev #318), x -> x+1 shift
		{"1/((x^3-8)*(x^3+1)^(1/3))", 2.5, 6},                   // family variation, pole at x=2
	}
}

func quarticRootDivisorSumCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"1/((1+x^4)*(2+x^4)^(1/4))", -4, 4}, // RUBI audit (Timofeev #56 shape)
	}
}

func superellipticGenusZeroCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"((-1+x)^2*(1+x))^(1/3)/x^2", 1.2, 4}, // RUBI audit (Timofeev #227)
		{"1/((-1+x)^2*(1+x))^(1/3)", 1.2, 5},   // RUBI audit (Timofeev #225)
		{"1/(9+3*x-5*x^2+x^3)^(1/3)", 3.5, 7},  // RUBI audit (Timofeev #231): radicand (x-3)^2(x+1)
		{"((x+2)^2*(x-1))^(1/3)/x^2", 1.2, 5},  // family variation
	}
}

func hyperellipticConjugatePairCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"(-8-8*x-x^2-3*x^3+7*x^4+4*x^5+2*x^6)/((-1+2*x^2)^2*sqrt(1+2*x^2+4*x^3+x^4))", 1.2, 3},
	}
}

// hyperellipticIrrationalOrbitCorpus (Ferratica-kdpkl): on y² = M(x) the integrand is
// (1/c)·d/dx log((a + c·b·y)/(a − c·b·y)) with c² ∈ Q not a square, so its residues are the
// conjugate pair ±1/c over the pole prime a² − c²·b²·M, which stays irreducible over Q. Every
// case but the genus-1 control ended undecided before the sole-orbit divisor-sum rescue was
// opened to degree-2 curves. The comment on each case gives (M; a; b; c²).
func hyperellipticIrrationalOrbitCorpus() []cubicRootCase {
	return []cubicRootCase{
		// The reported integrand: genus 2, answer −arctan(x·sqrt(x^6+1)/(x^4−x^2+1)).
		{"(2*x^4-2*x^2-1)/((2*x^4+1)*sqrt(x^6+1))", 0.3, 4},                                            // x^6+1; x^4−x^2+1; x; −1
		{"(4*x^4-4*x^2-2)/((x^4+3*x^2-1)*sqrt(x^6+1))", 0.7, 4},                                        // same curve, real pair: c² = 2
		{"(x^6+5*x^4-4*x)/((x^5+x^4+2*x^2+2)*sqrt(x^5+1))", 0.3, 4},                                    // x^5+1 (one place at ∞); x^2+1; 1; −1
		{"(-x^7+10*x^4-6*x^2)/((x^6-3*x^5+4*x^3+1)*sqrt(x^5+1))", 0.3, 4},                              // x^5+1; x^3+2; 1; 3
		{"(6*x^5-5*x^3-12*x^2+1)/((2*x^6+2*x^3+x+3)*sqrt(x^6+x+2))", 0.3, 4},                           // x^6+x+2; x^3+1; 1; −1
		{"(2*x^9-3*x^4-13*x^3-12*x^2)/((2*x^8+4*x^7+3*x^6+2*x^3+8*x^2+10*x+4)*sqrt(x^6+x+2))", 0.3, 4}, // x^6+x+2; x^3; x+1; −2
		{"(6*x^8-8*x^3-2)/((2*x^8+2*x^5+x^2+1)*sqrt(x^8+1))", 0.3, 4},                                  // genus 3: x^8+1; x^4+x; 1; −1
		{"(-x^4+6*x^2-4*x)/((x^4+x^3+4*x^2+5)*sqrt(x^3+1))", 0.3, 4},                                   // genus-1 control: x^3+1; x^2+2; 1; −1
	}
}

// cubicRootCorpora maps each corpus name to its cases. Parent and process-isolated child resolve
// cases from this same table, so only a key crosses the process boundary.
func cubicRootCorpora() map[string][]cubicRootCase {
	return map[string][]cubicRootCase{
		"cubicroot-divisorsum":           cubicRootDivisorSumCorpus(),
		"quarticroot-divisorsum":         quarticRootDivisorSumCorpus(),
		"superelliptic-genus0":           superellipticGenusZeroCorpus(),
		"hyperelliptic-atanh":            hyperellipticConjugatePairCorpus(),
		"hyperelliptic-irrational-orbit": hyperellipticIrrationalOrbitCorpus(),
		"charlwood-ibp":                  charlwoodPrimitiveCofactorCorpus(),
		"charlwood-trig-odd":             charlwoodTrigOddCofactorCorpus(),
	}
}

func init() {
	for corpus, cases := range cubicRootCorpora() {
		for _, tc := range cases {
			tc := tc
			algebraic.BLRegisterSubprocCase(corpus+"/"+tc.integrand, func(t *testing.T) {
				assertCubicRootAntiderivativeInChild(t, tc.integrand, tc.lo, tc.hi)
			})
		}
	}
}

// runCubicRootCorpus runs every case of a corpus under the process-isolated hang bound. The bound
// is a LAST-RESORT non-termination guard, not a performance assertion: observed costs are seconds.
func runCubicRootCorpus(t *testing.T, corpus string) {
	t.Helper()
	cases := cubicRootCorpora()[corpus]
	if len(cases) == 0 {
		t.Fatalf("corpus %q is empty: the test would pass vacuously", corpus)
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			algebraic.BLRunBounded(t, corpus+"/"+tc.integrand, 300*time.Second)
		})
	}
}

// TestCubicRootLogPart_DivisorSumFamily: sole-orbit residue divisors with places over
// nonlinear primes of K, realized by the divisor-sum construction (trace-verified).
func TestCubicRootLogPart_DivisorSumFamily(t *testing.T) {
	runCubicRootCorpus(t, "cubicroot-divisorsum")
}

// TestQuarticRootLogPart_DivisorSumFamily: the n=4 analogue of the divisor-sum family
// (Ferratica-b3ph). For int dx/((1+x^4)(2+x^4)^(1/4)) on y^4 = x^4+2 the residue orbit is
// z^4 = -1/256, K = Q[z]/(z^4+1/256) = Q(zeta_8), and the pole prime x^4+1 SPLITS COMPLETELY over
// K -- the block builder factors primes over K (FactorOverNumberField) and the sole-orbit
// divisor-sum rescue on the typed-decline path assembles the verified term
// Sum_{z^4=-1/256} z*log((x^4+2)^(1/4) - 64z^3x).
func TestQuarticRootLogPart_DivisorSumFamily(t *testing.T) {
	runCubicRootCorpus(t, "quarticroot-divisorsum")
}

// TestCubicRootLogPart_SuperellipticGenusZeroFamily: y^3 = c*(x-a)^2*(x-b) rational curves
// integrated by the superelliptic parameterization s = y/(x-a).
func TestCubicRootLogPart_SuperellipticGenusZeroFamily(t *testing.T) {
	runCubicRootCorpus(t, "superelliptic-genus0")
}

// TestHyperellipticConjugatePairAtanh (Ferratica-34en, RUBI Hearn #13):
// int(-8-8x-x^2-3x^3+7x^4+4x^5+2x^6)/((-1+2x^2)^2*sqrt(x^4+4x^3+2x^2+1)) dx. Three stacked fixes:
// (1) FactorOverNumberField's verification division now runs IN K (plain division rejected
// the valid residue-field branch factorization (y-2x-1/2)(y+2x+1/2) of the pole prime 2x^2-1);
// (2) branch-aware residue divisors then place the +-5/2 residues on the correct conjugate
// branches; (3) hyperellipticConjugatePairGenerator constructs the combined-divisor
// generator u = (N+Dy)/(N-Dy) from the norm equation N^2-D^2M = c*q^n via a Hensel-lifted
// branch root and a rational nullspace -- self-certified exactly (norm equation, branch
// separation, infinity balance) and re-verified by the exact completion against h. The
// emitted D matches RUBI's atanh denominator 2+37x^2+31x^3 exactly.
func TestHyperellipticConjugatePairAtanh(t *testing.T) {
	runCubicRootCorpus(t, "hyperelliptic-atanh")
}

// TestHyperellipticIrrationalResidueOrbit (Ferratica-kdpkl): a conjugate irrational
// residue pair over a Q-irreducible pole prime on y² = M, genus 1 to 3. The log term comes from
// the sole-orbit divisor-sum rescue (Trager Ch.5 §5.3) and is accepted by exact differentiation.
func TestHyperellipticIrrationalResidueOrbit(t *testing.T) {
	runCubicRootCorpus(t, "hyperelliptic-irrational-orbit")
}
