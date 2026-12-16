package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

func cuberootQuotientFDVerify(t *testing.T, answer, integrand string) (float64, int) {
	t.Helper()
	fa, e1 := parser.Parse(answer)
	ga, e2 := parser.Parse(integrand)
	if len(e1) > 0 || len(e2) > 0 || fa == nil || ga == nil {
		return 1e9, 0
	}
	const h = 1e-6
	worst, n := 0.0, 0
	for _, p := range [][2]float64{{0.5, 0.3}, {0.9, 0.25}, {1.3, 0.4}, {2.0, 0.2}, {0.2, 0.5}, {0.7, 0.35}} {
		x := complex(p[0], p[1])
		fp, o1 := cevalRadicalSum(fa, x+complex(h, 0))
		fm, o2 := cevalRadicalSum(fa, x-complex(h, 0))
		g, o3 := cevalRadicalSum(ga, x)
		if !o1 || !o2 || !o3 {
			continue
		}
		d := (fp - fm) / complex(2*h, 0)
		if e := cmplx.Abs(d - g); e > worst {
			worst = e
		}
		n++
	}
	return worst, n
}

// TestChebyshevCubeRootQuotientNoHang is the regression for Ferratica-0965: (1+x)^(1/3)/x
// (a binomial differential, Chebyshev case 2) hung because the symbolic verifier built an
// arctan primitive over the cube-root tower and blew up. Degree-≥3 radical results are now verified
// by a branch-safe off-axis complex finite difference instead.
var chebyshevCubeRootQuotientCases = []string{
	"(1+x)^(1/3)/x", "(1+x^2)^(1/3)/x", "(1+x^3)^(1/3)/x",
	"(1+x)^(1/3)/x^2", "1/(x^2*(1+x)^(1/3))", "(2+x)^(1/3)/x",
}

// Ferratica-2hdo/xfts: process isolation replaces an unjoined goroutine raced against
// time.After. Only PASS/FAIL crosses the process boundary, so each ROW is registered as its own
// case and each subtest becomes a single bounded call. The bound is a LAST-RESORT HANG BOUND,
// not a performance assertion.
// The original goroutine swallowed panics with a bare recover, which turned a panic into a
// timeout rather than a failure. In the child a panic fails the case directly, which is the same
// outcome reported honestly.
func init() {
	for _, expr := range chebyshevCubeRootQuotientCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("chebyshev-cuberoot-quotient", expr), func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("expected an elementary primitive for %q, got %q", expr, got)
			}
			worst, n := cuberootQuotientFDVerify(t, got, expr)
			if n < 4 || worst > 1e-6 {
				t.Fatalf("primitive for %q did not verify (worst %.2e, n=%d): %q", expr, worst, n, got)
			}
		})
	}
}

func TestChebyshevCubeRootQuotientNoHang(t *testing.T) {
	for _, expr := range chebyshevCubeRootQuotientCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("chebyshev-cuberoot-quotient", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}
func TestChebyshevSpecialFunctionCandidatesPreserved(t *testing.T) {
	cases := map[string]string{
		"x^(1/15)*(1-x)^(1/20)": "IncompleteBeta",
		"x^(1/3)/sqrt(1+x^2)":   "Hypergeometric",
		"x*exp(x^3)":            "Hypergeometric1F1",
	}
	for expr, want := range cases {
		expr, want := expr, want
		t.Run(expr, func(t *testing.T) {
			got, _ := IntegrateString(expr, "x", NoOpTracer{})
			if !strings.Contains(got, want) {
				t.Fatalf("expected %s closed form for %q, got %q", want, expr, got)
			}
		})
	}
}
