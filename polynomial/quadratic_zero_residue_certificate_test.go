package polynomial

// Tests for quadratic_zero_residue_certificate.go (Ferratica-f8t8).

import (
	"testing"
	"time"

	"ferratica/parser"
)

func zeroResidueTestRF(t *testing.T, expr string, params []string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	rf, err := NewFieldBuilderWithParams("x", params).BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	return rf
}

func TestAntiInvariantQuadraticIntegral(t *testing.T) {
	abcdef := []string{"a", "b", "c", "d", "e", "f"}
	R := "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)"
	cases := []struct {
		name       string
		Q, C       string
		params     []string
		decided    bool
		elementary bool
		wantB      string // when elementary
	}{
		{"elliptic first kind, odd degree", "x^3+1", "1/(x^3+1)", nil, true, false, ""},
		{"genus 2 first kind", "x^5+1", "1/(x^5+1)", nil, true, false, ""},
		{"second kind, zero residue at infinity", "x^4+1", "x^2/(x^4+1)", nil, true, false, ""},
		{"exact: d(x*y), numeric", "x^4+1", "((x^4+1)+x*2*x^3)/(x^4+1)", nil, true, true, "x"},
		{"exact: d(y/x^2)... pole at a non-root is not certified", "x^3+2", "1/(x*(x^3+2))", nil, false, false, ""},
		{"nonzero residue at infinity is not certified", "x^2+1", "1/(x^2+1)", nil, false, false, ""},
		{"as7d line 114", R, "1/((a+b*x^2)^2*(c+d*x^2)*(e+f*x^2))", abcdef, true, false, ""},
		{"as7d line 109", R, "1/((a+b*x^2)^2*(e+f*x^2)^2)", abcdef, true, false, ""},
		{"exact: d(x*w), parametric", R, "1+x*((2*b*x)/(a+b*x^2)+(2*d*x)/(c+d*x^2)+(2*f*x)/(e+f*x^2))/2", abcdef, true, true, "x"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Qrf := zeroResidueTestRF(t, tc.Q, tc.params)
			Q, err := PolyMVToPolyOverFieldSafe(Qrf.Num, "x")
			if err != nil {
				t.Fatal(err)
			}
			Q = scalePolyOverField(Q, NewRationalFunc(polyOne, Qrf.Den))
			C := zeroResidueTestRF(t, tc.C, tc.params)
			type out struct {
				B                   *RationalFunc
				elementary, decided bool
				reason              string
			}
			r := sqrtCompositumWithTimeout(t, 60*time.Second, func() out {
				B, el, dec, why := antiInvariantQuadraticIntegral(C, Q, "x")
				return out{B, el, dec, why}
			})
			if r.decided != tc.decided {
				t.Fatalf("decided=%v, want %v (reason: %s)", r.decided, tc.decided, r.reason)
			}
			if !r.decided {
				return
			}
			if r.elementary != tc.elementary {
				t.Fatalf("elementary=%v, want %v (reason: %s)", r.elementary, tc.elementary, r.reason)
			}
			if tc.elementary {
				want := zeroResidueTestRF(t, tc.wantB, tc.params)
				if d := r.B.Sub(want).Simplify(); !d.IsZero() {
					t.Fatalf("B = %s, want %s", r.B.String(), want.String())
				}
			} else if r.reason == "" {
				t.Fatalf("a certified non-elementary verdict must carry its reason")
			}
		})
	}
}
