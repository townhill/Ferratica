package algebraic

import (
	"testing"
	"time"

	"ferratica/parser"
	"ferratica/polynomial"
)

func vr98dPOF(t *testing.T, src, v string) *polynomial.PolyOverField {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q: %v", src, errs)
	}
	p, err := polynomial.BuildPolyOverField(e, v)
	if err != nil || p == nil {
		t.Fatalf("BuildPolyOverField(%q, %s): %v", src, v, err)
	}
	return p
}

// normInK is the same polynomial as AlgebraicFunction.Norm reduced into K = Q[z]/(P): elements with
// and without z, an integral element with denominators (the exact division by L^n), and the degree-6
// element of the vr98d integrand, where the old norm alone took ~1 s at l = 2 and 50 s at l = 6
// (Ferratica-vr98d).
func TestNormInKMatchesNorm(t *testing.T) {
	cases := []struct {
		name, M, u, P string
	}{
		{"Norm(y) on y^3 = x", "y^3 - x", "y", "z - 1"},
		{"a general element on y^3 = x", "y^3 - x", "1 + y + x*y^2", "z - 1"},
		{"y - 1 on the Fermat cubic", "y^3 - x^3 - 1", "y - 1", "z - 1"},
		{"an integral element with a denominator", "y^3 - x^2", "y^2/x", "z - 1"},
		{"z in the coefficients, K = Q(sqrt 2)", "y^3 - x", "z*y + 1", "z^2 - 2"},
		{"z and a denominator, K = Q(sqrt 2)", "y^3 - x^2", "z*y^2/x + (x - z)*y + 3", "z^2 - 2"},
		{"the vr98d element (K of degree 6)", "y^6 + 4*x^5 - 20*x^4 + 25*x^3 + 10*x^2 - 20*x - 8",
			"(-15*z^5/(16*x^3 - 56*x^2 + 32*x + 32))*y^4 + (-1/(4*x^2 - 6*x - 4))*y^3 + (5/8)*z^3", "5*z^6 - 1"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := NewAlgebraicExtension(vr98dPOF(t, tc.M, "y"), "x", "y")
			u := vr98dPOF(t, tc.u, "y")
			k := &kArith{P: vr98dPOF(t, tc.P, "z"), zVar: "z"}
			start := time.Now()
			got, status := k.normInK(u, ext)
			elapsed := time.Since(start)
			if status != normComputed {
				t.Fatalf("normInK status %v", status)
			}
			old, err := NewAlgebraicFunction(u, ext).Norm()
			if err != nil || old == nil || !old.Den.IsOne() {
				t.Fatalf("reference norm: %v, %v", old, err)
			}
			want, ok := k.polyMVToKx(old.Num, "x")
			if !ok {
				t.Fatal("reference norm not in K[x]")
			}
			if k.kxDeg(got) != k.kxDeg(want) {
				t.Fatalf("degree %d, want %d", k.kxDeg(got), k.kxDeg(want))
			}
			for i := 0; i <= k.kxDeg(want); i++ {
				if !k.isZero(k.sub(k.kxAt(got, i), k.kxAt(want, i))) {
					t.Fatalf("coefficient of x^%d: %v, want %v", i, k.kxAt(got, i), k.kxAt(want, i))
				}
			}
			t.Logf("deg %d in %v", k.kxDeg(got), elapsed)
		})
	}
}

// normInK reports a norm with finite poles (u not integral: Norm(y/(x+1)) = x/(x+1)^3 on y^3 = x),
// which the filters cannot judge, and declines a minimal polynomial that is not monic, where
// normForJudging keeps AlgebraicFunction.Norm.
func TestNormInKDeclines(t *testing.T) {
	k := &kArith{P: vr98dPOF(t, "z - 1", "z"), zVar: "z"}
	ext := NewAlgebraicExtension(vr98dPOF(t, "y^3 - x", "y"), "x", "y")
	if _, status := k.normInK(vr98dPOF(t, "y/(x+1)", "y"), ext); status != normHasPoles {
		t.Fatalf("a norm with a finite pole must report it, got status %v", status)
	}
	if _, ok := k.normForJudging(vr98dPOF(t, "y/(x+1)", "y"), ext); ok {
		t.Fatal("a norm with a finite pole cannot be judged")
	}
	notMonic := NewAlgebraicExtension(vr98dPOF(t, "2*y^2 - x", "y"), "x", "y")
	if _, status := k.normInK(vr98dPOF(t, "y + 1", "y"), notMonic); status != normUnsupported {
		t.Fatalf("a non-monic minimal polynomial must decline, got status %v", status)
	}
}

// The candidate span's valuation at infinity from the memoized norm valuation of each basis element
// equals valuationAtInfinitePlace of the candidate b·x^j itself (Norm(x^j·b) = x^(j·n)·Norm(b)), on
// curves with one and with several places over infinity, ramified and unramified.
func TestBasisNormValuationsMatchCandidateValuations(t *testing.T) {
	for _, M := range []string{
		"y^6 + 4*x^5 - 20*x^4 + 25*x^3 + 10*x^2 - 20*x - 8", // y^6 = (1+2x)^2 (2-x)^3, one place over ∞
		"y^3 - x^3 - 1",       // the Fermat cubic, three places over ∞
		"y^3 - x^2",           // one ramified place over ∞
		"y^4 - x^3*(x + 1)^2", // Schultz's Example 7.7 curve
	} {
		ext := NewAlgebraicExtension(vr98dPOF(t, M, "y"), "x", "y")
		basis, err := ComputeIntegralBasis(ext)
		if err != nil || basis == nil {
			t.Fatalf("%s: integral basis: %v", M, err)
		}
		infPl := InfinitePlace(ext)
		memo := basisNormValuations{}
		for _, b := range basis.Elements {
			if b == nil || b.Rep == nil || b.Rep.IsZero() {
				continue
			}
			for j := 0; j <= 6; j++ {
				xj := vr98dPOF(t, "x^"+string(rune('0'+j)), "y")
				want, werr := valuationAtInfinitePlace(b.Scale(xj.Const), infPl, basis)
				got, gerr := memo.candidateValuation(b, j, infPl, basis)
				if (werr == nil) != (gerr == nil) || got != want {
					t.Fatalf("%s: b = %s, j = %d: memo %d (%v), direct %d (%v)", M, b.Rep, j, got, gerr, want, werr)
				}
			}
		}
	}
}

// A parameter in the coefficients keeps the PRS (normUnsupported), so parametric curves are unchanged.
func TestNormInKKeepsParametricCurvesOnThePRS(t *testing.T) {
	k := &kArith{P: vr98dPOF(t, "z - 1", "z"), zVar: "z"}
	ext := NewAlgebraicExtension(vr98dPOF(t, "y^3 - a*x - b", "y"), "x", "y")
	if _, status := k.normInK(vr98dPOF(t, "y + 1", "y"), ext); status != normUnsupported {
		t.Fatalf("a parametric curve must keep the PRS, got status %v", status)
	}
	if _, ok := k.normForJudging(vr98dPOF(t, "y + 1", "y"), ext); !ok {
		t.Fatal("the fallback norm of y + 1 on y^3 = a*x + b must be judged")
	}
}
