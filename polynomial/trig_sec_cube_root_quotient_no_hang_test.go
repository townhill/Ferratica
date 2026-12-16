package polynomial

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

// RUBI 4.5.2.1 rows (a+b sec(e+f x))^(m/3)/(c+d sec(e+f x))^(n/3), all `Unintegrable` in RUBI, hung a serial
// run of the batch-13 suite: 300+ GB in 11 minutes on (a+b*sec)^(2/3)/(c+d*sec)^(2/3). Two routes ground on
// them:
//
//   - the half-angle chart t = tan(theta/2): its image carries (1+t^2)^(-1) besides the two cube-root
//     binomials, the AppellF1 builder declines three binomials, and the chart then sent the image through the
//     full pipeline (oddParityIntegratePart now declines instead);
//   - the exact core on the original integrand: the Trager App. A.1 isotypic split built its descended radicand
//     Q' from Squarefree's layers as returned, and over Q(params) the unit Squarefree leaves on a layer is
//     compensated in its element 0 (1/(a-b)^162 for one sec row), so Q' carried huge parameter denominators
//     and constructMinimalPolyNthRoot / AddAlgebraicExtension never finished. radicalCompositumSplitRadicand
//     now makes every layer monic (Q = lc(Q) prod m_j^j exactly), and the rows end in 3-25 s.
//
// Every row must terminate within the hang bound, and any answer other than a decline must be certified by
// complex AD (a decline is "not handled", never a verdict, so nothing else is pinned).
var secCubeRootQuotientNoHangCases = []string{
	"(a+b*sec(e+f*x))^(1/3)/(c+d*sec(e+f*x))^(1/3)",
	"(a+b*sec(e+f*x))^(1/3)/(c+d*sec(e+f*x))^(4/3)",
	"(a+b*sec(e+f*x))^(1/3)/(c+d*sec(e+f*x))^(7/3)",
	"(a+b*sec(e+f*x))^(2/3)/(c+d*sec(e+f*x))^(2/3)",
	"(a+b*sec(e+f*x))^(2/3)/(c+d*sec(e+f*x))^(5/3)",
	"(a+b*sec(e+f*x))^(2/3)/(c+d*sec(e+f*x))^(8/3)",
	"(a+b*sec(e+f*x))^(4/3)/(c+d*sec(e+f*x))^(4/3)",
	"(a+b*sec(e+f*x))^(4/3)/(c+d*sec(e+f*x))^(7/3)",
	"(a+b*sec(e+f*x))^(4/3)/(c+d*sec(e+f*x))^(10/3)",
	// variations: the csc twin and a numeric slope
	"(a+b*csc(e+f*x))^(2/3)/(c+d*csc(e+f*x))^(2/3)",
	"(a+b*sec(2*x+1))^(1/3)/(c+d*sec(2*x+1))^(1/3)",
}

func init() {
	for _, expr := range secCubeRootQuotientNoHangCases {
		expr := expr
		BLRegisterSubprocCase(blPolySubprocKey("sec-cube-root-quotient-no-hang", expr), func(t *testing.T) {
			start := time.Now()
			res, err := IntegrateStringWithParams(expr, "x", []string{"a", "b", "c", "d", "e", "f"})
			t.Logf("%v", time.Since(start).Round(time.Millisecond))
			res = strings.TrimSpace(res)
			if err != nil || res == "" || IsNoElementaryAnswerOutput(res) {
				return // clean decline
			}
			if ver := verifyHypergeometricAnswerByComplexAD(expr, res, "x"); !ver.Certifies() {
				t.Fatalf("%s: answer not certified (%s): %s", expr, describeVerificationState(ver), res)
			}
		})
	}
}

func TestSecCubeRootQuotientNoHang(t *testing.T) {
	for _, expr := range secCubeRootQuotientNoHangCases {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			BLRunBounded(t, blPolySubprocKey("sec-cube-root-quotient-no-hang", expr),
				parallelLoadTimeout(120*time.Second))
		})
	}
}

// TestRadicalCompositumSplitRadicandMonicLayers pins the split Q = s0^L * Q' with monic layers
// (Ferratica-dubei): the identity is exact, Q' has content lc(Q), and no parameter denominator
// leaks into Q' from the unit Squarefree leaves on a non-monic layer.
func TestRadicalCompositumSplitRadicandMonicLayers(t *testing.T) {
	x := NewPolyVar("x")
	a := NewPolyVar("a")
	b := NewPolyVar("b")
	c := func(n int64) *PolyMV { return NewPolyConst(big.NewRat(n, 1)) }
	pow := func(p *PolyMV, n int) *PolyMV {
		out := c(1)
		for i := 0; i < n; i++ {
			out = out.Mul(p)
		}
		return out
	}
	x2 := x.Mul(x)
	cases := []struct {
		name string
		Q    *PolyMV
		L    int
	}{
		// the shape of the RUBI 4.5.2.1 radicand: a non-monic parametric layer of high multiplicity
		{"((a-b)x^2+a+b)^7 (x^2-1)^2, L=6", pow(a.Sub(b).Mul(x2).Add(a).Add(b), 7).Mul(pow(x2.Sub(c(1)), 2)), 6},
		{"((a-b)x^2+a+b)^13 (x^2+1)^4 (x^2-1)^5, L=6",
			pow(a.Sub(b).Mul(x2).Add(a).Add(b), 13).Mul(pow(x2.Add(c(1)), 4)).Mul(pow(x2.Sub(c(1)), 5)), 6},
		{"(a x+1)^8, L=3", pow(a.Mul(x).Add(c(1)), 8), 3},
		{"(b x^2+a)^5 (x+a), L=2", pow(b.Mul(x2).Add(a), 5).Mul(x.Add(a)), 2},
		// numeric variation
		{"(2x+1)^7 (3x-1)^2, L=6", pow(c(2).Mul(x).Add(c(1)), 7).Mul(pow(c(3).Mul(x).Sub(c(1)), 2)), 6},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Q, err := PolyMVToPolyOverFieldSafe(tc.Q, "x")
			if err != nil {
				t.Fatal(err)
			}
			s0, Qprime, isConstant, ok, reason := radicalCompositumSplitRadicand(Q, tc.L)
			if !ok {
				t.Fatalf("split declined: %s", reason)
			}
			if isConstant {
				t.Fatalf("unexpected constant radicand")
			}
			if d := PolyPow(s0, tc.L).Mul(Qprime).Sub(Q); !d.IsZero() {
				t.Fatalf("s0^L * Q' != Q: difference %s", d.String())
			}
			if !rationalFuncEqual(Qprime.LeadingCoeff(), Q.LeadingCoeff()) {
				t.Fatalf("lc(Q') = %s, want lc(Q) = %s", Qprime.LeadingCoeff().String(), Q.LeadingCoeff().String())
			}
			if !rationalFuncEqual(s0.LeadingCoeff(), NewRationalOne()) {
				t.Fatalf("s0 is not monic: lc = %s", s0.LeadingCoeff().String())
			}
			coeffs := []*RationalFunc{Qprime.Const}
			for term := Qprime.Head; term != nil; term = term.Next {
				coeffs = append(coeffs, term.Coeff)
			}
			for _, co := range coeffs {
				if co != nil && !co.Den.IsConstant() {
					t.Fatalf("parameter denominator leaked into Q': coefficient %s", co.String())
				}
			}
		})
	}
}
