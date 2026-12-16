package polynomial

import (
	"fmt"
	"testing"
	"time"
)

func init() {
	BLRegisterSubprocCase("quadratic-power-origin-pole", func(t *testing.T) {
		for _, expr := range []string{
			"(a+b*x^2)^p*(c+d*x^2)^q/x^2",
			"(a+b*x^2)^p*(c+d*x^2)^q/x^3",
			"(a+b*x^2)^p*(c+d*x^2)^q/x^4",
			"(a+b*(x-1)^2)^p*(c+d*(x-1)^2)^q/(x-1)^2",
		} {
			got, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "p", "q"})
			if err != nil {
				t.Fatalf("%s: got %q, err %v", expr, got, err)
			}
			// Termination is the point of this test. Since Ferratica-cgs9b the Appell F1
			// fallback admits symbolic exponents, so the members with s = (m+1)/n outside
			// {0,-1,-2,...} (/x^2 and /x^4) come back as certified F1 antiderivatives rather than
			// as the bare verdict. Since Ferratica-cetwy /x^3 (s = -1) does too, through
			// the three-linear F1 candidate on the image (a+b*u)^p*(c+d*u)^q/u^2 of u = x^2; the
			// shifted base still declines.
			assertNonElementaryOrCertifiedAppellF1(t, expr, got)
		}
	})
}

func TestQuadraticPowerOriginPoleTerminates(t *testing.T) {
	BLRunBounded(t, "quadratic-power-origin-pole", 60*time.Second)
}

// Integer resonance can put the solution degree arbitrarily above the old
// degree-plus-two heuristic. These equations have unique polynomial solutions
// of odd degree n; the homogeneous solution (1+x^2)^(n/2) is not rational.
func TestRischDERationalBaseBoundIntegerResonance(t *testing.T) {
	for _, n := range []int{7, 9, 13} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			f := mustParseRational(t, fmt.Sprintf("-%d*x/(1+x^2)", n))
			g := mustParseRational(t, "1/(1+x^2)")
			D := CreateBaseDiffOperator("x")
			got, err := RischDERational(convertPolyMVToPolyOverField(f.Num, "x"), convertPolyMVToPolyOverField(f.Den, "x"), convertPolyMVToPolyOverField(g.Num, "x"), convertPolyMVToPolyOverField(g.Den, "x"), D, "x")
			if err != nil || got == nil || !got.HasSolution {
				t.Fatalf("n=%d: %v, %v", n, got, err)
			}
			y, err := PolyOverFieldToRationalFuncMultivariate(got.Y)
			if err != nil {
				t.Fatal(err)
			}
			if got.Y.Degree() != n || !D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify().IsZero() {
				t.Fatalf("invalid degree-%d solution: %s", n, y)
			}
		})
	}
}

func TestRischDERationalBaseBoundConstantIdentity(t *testing.T) {
	for _, tc := range []struct {
		f, g string
		want bool
	}{
		{"p*x/(1+x^2)", "3*p*x/(1+x^2)", true},
		{"p*x/(1+x^2)", "(p*x+1)/(1+x^2)", false},
	} {
		f, g := mustParseRational(t, tc.f), mustParseRational(t, tc.g)
		D := CreateBaseDiffOperator("x")
		got, err := RischDERational(convertPolyMVToPolyOverField(f.Num, "x"), convertPolyMVToPolyOverField(f.Den, "x"), convertPolyMVToPolyOverField(g.Num, "x"), convertPolyMVToPolyOverField(g.Den, "x"), D, "x")
		if err != nil || got == nil || got.HasSolution != tc.want {
			t.Fatalf("%+v: got %v, err %v", tc, got, err)
		}
		if tc.want {
			y, err := PolyOverFieldToRationalFuncMultivariate(got.Y)
			if err != nil || !D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify().IsZero() {
				t.Fatalf("invalid constant solution: %v", got)
			}
		}
	}
}
