package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-uv3l) pins two formerly-wrong "Non-elementary
// integral" verdicts for R(x, sqrt(quadratic)):
//
//   - Gap 1: non-monic UNBOUNDED quadratic radicands with a linear term, e.g.
//     x/sqrt(2*x^2-2*x-1), fell through every routing gate and were declined
//     even though the standard reduction x/sqrt(Q) = Q'/(4a)/sqrt(Q) + k/sqrt(Q)
//     is elementary for any nondegenerate quadratic.
//   - Gap 2: quadratic radicands whose leading coefficient carries a
//     TRANSCENDENTAL source constant ('e', Euler's constant) declined because
//     the field builder's internal constant renaming broke the symbolic Euler
//     candidate's back-substitution to the source spelling.
func TestNonMonicQuadraticRadicalRational(t *testing.T) {
	cases := []string{
		"x/sqrt(-1-2*x+2*x^2)",    // uv3l reproducer
		"x/sqrt(-1-2*x+5*x^2)",    // different non-monic leading coefficient
		"x/sqrt(2*x^2+2*x+1)",     // non-monic, negative discriminant sibling
		"(1+x)/sqrt(3*x^2-2*x-1)", // affine numerator variation
		"x/sqrt(x^2-1)",           // monic control
		"x/sqrt(x^2+x+1)",         // monic control
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(expr, "x")
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") {
					t.Fatalf("IntegrateString(%q) returned error: %s", expr, got)
				}
				if IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got: %s", expr, got)
				}
				ver := VerifyByDifferentiation(expr, got, "x")
				if ver == nil || !ver.Valid {
					t.Fatalf("VerifyByDifferentiation failed for %q -> %q: %#v", expr, got, ver)
				}
			case <-time.After(parallelLoadTimeout(30 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>30s)", expr)
			}
		})
	}
}

func TestNonMonicQuadraticRadicalEulerConstantCoefficient(t *testing.T) {
	cases := []string{
		"x/sqrt(-1-2*x+2*e*x^2)", // e parses as Euler's constant; uv3l gap 2
	}
	for _, expr := range cases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(expr, "x")
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") {
					t.Fatalf("IntegrateString(%q) returned error: %s", expr, got)
				}
				if IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got: %s", expr, got)
				}
				ver := VerifyByDifferentiation(expr, got, "x")
				if ver == nil || !ver.Valid {
					t.Fatalf("VerifyByDifferentiation failed for %q -> %q: %#v", expr, got, ver)
				}
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("IntegrateString(%q) hung (>60s)", expr)
			}
		})
	}
}

func TestNonMonicQuadraticRadicalHearnParametric(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"r/sqrt(-alpha^2-2*k*r+2*e*r^2)", []string{"alpha", "k"}}, // original user-reported line
		{"1/sqrt(-alpha^2-2*k*r+2*e*r^2)", []string{"alpha", "k"}},
	}
	for _, c := range cases {
		c := c
		t.Run(c.expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateStringWithParams(c.expr, "r", c.params)
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case got := <-done:
				if strings.HasPrefix(got, "ERR:") {
					t.Fatalf("IntegrateStringWithParams(%q) returned error: %s", c.expr, got)
				}
				if strings.TrimSpace(got) == "" {
					t.Fatalf("IntegrateStringWithParams(%q) returned empty result", c.expr)
				}
				if IsNoElementaryAnswerOutput(got) {
					t.Fatalf("expected an elementary primitive for %q, got: %s", c.expr, got)
				}
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("IntegrateStringWithParams(%q) hung (>60s)", c.expr)
			}
		})
	}
}
