package polynomial

import (
	"strings"
	"testing"
	"time"
)

// Regression (Ferratica-wdwa): ∫cos(x)·cos(2x)·sin(3x)/(−5+4·sin²x)^(5/2) dx ran
// unbounded (>16 min; it truncated every full RUBI audit at exactly this Timofeev test).
// Root cause: the Weierstrass image of the half-integer trig radical is an algebraic
// extension whose minimal polynomial has RATIONAL-FUNCTION coefficients in the tan-half
// generator (y4² + (5u1⁴−6u1²+5)/(u1⁴+2u1²+1)); parallelRischFieldHasRadicalFunction only
// recognized polynomial minimal-poly coefficients depending on the BASE variable, so the
// parallel-Risch heuristic ran its per-piece Simplify whose multivariate primitive-PRS GCD
// ground through coefficient-swollen pseudo-remainders for minutes per call. Fixed by (a)
// walking minimal-poly coefficient numerators/denominators for base- OR tower-variable
// dependence, (b) declining the whole parallel-Risch pipeline on radical-function fields
// (they are owned by the radical candidates and the exact algebraic core), and (c) a
// wall-clock deadline inside the multivariate GCD (expiry bails to the conservative
// GCD = 1, never a wrong divisor).
func TestTrigMultiAngleRadicalReportedCase_NoHang(t *testing.T) {
	expr := "cos(x)*cos(2*x)*sin(3*x)/(-5+4*sin(x)^2)^(5/2)"
	done := make(chan string, 1)
	go func() {
		got, err := IntegrateString(expr, "x", NoOpTracer{})
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- got
	}()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" || strings.HasPrefix(got, "ERR:") || isNonElementaryOutputString(got) {
			t.Fatalf("IntegrateString(%q) did not return an elementary primitive: %q", expr, got)
		}
	case <-time.After(parallelLoadTimeout(60 * time.Second)):
		t.Fatalf("IntegrateString(%q) did not terminate within the no-hang budget", expr)
	}
}

// The same family with a plain half-integer power and a two-angle variant: both must stay
// inside the no-hang budget regardless of the eventual elementary/non-elementary verdict.
func TestTrigMultiAngleRadicalFamily_NoHang(t *testing.T) {
	for _, expr := range []string{
		"cos(x)*cos(2*x)/(2-5*sin(x)^2)^(3/2)",
		"sin(5*x)/(5*cos(x)^2+9*sin(x)^2)^(5/2)",
		// Panicked the whole audit binary before evalAtInfinity declined typed
		// (big.Rat division by zero on a non-constant leading coefficient at infinity).
		"(-cos(2*x)+2*tan(x)^2)/(cos(x)^2*(tan(x)*tan(2*x))^(3/2))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			done := make(chan string, 1)
			go func() {
				got, err := IntegrateString(expr, "x", NoOpTracer{})
				if err != nil {
					done <- "ERR:" + err.Error()
					return
				}
				done <- got
			}()
			select {
			case <-done:
			case <-time.After(parallelLoadTimeout(60 * time.Second)):
				t.Fatalf("IntegrateString(%q) did not terminate within the no-hang budget", expr)
			}
		})
	}
}

// A ninth-root radical of a rational function: a single dense conversion inside one GCD
// pseudo-remainder round ran unbounded until the GCD wall deadline reached into
// polyMVToDense (Ferratica-wdwa). Slow but bounded (~100s unloaded).
func TestNinthRootRationalRadical_NoHang(t *testing.T) {
	expr := "((2+x^2)/x^2)^(7/9)/(2+x^2)^(3/2)"
	done := make(chan string, 1)
	go func() {
		got, err := IntegrateString(expr, "x", NoOpTracer{})
		if err != nil {
			done <- "ERR:" + err.Error()
			return
		}
		done <- got
	}()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" {
			t.Fatalf("IntegrateString(%q) returned an empty result", expr)
		}
	case <-time.After(parallelLoadTimeout(240 * time.Second)):
		t.Fatalf("IntegrateString(%q) did not terminate within the no-hang budget", expr)
	}
}
