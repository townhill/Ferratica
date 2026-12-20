package polynomial

// One notation for cube roots (Ferratica-2je1n, Ferratica-h65e2): cbrt is the
// principal root, the Cardano emitter prints the real cube root of a negative radicand r as
// -cbrt(-r), and the acceptance gate reads every cbrt as principal.

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

func cardano2je1nCubic(a, b, c *big.Rat) *PolyOverField {
	p := NewPolyOverFieldMonomial("z", NewRationalOne(), 3)
	for exp, coeff := range map[int]*big.Rat{2: a, 1: b, 0: c} {
		if coeff.Sign() == 0 {
			continue
		}
		if exp == 0 {
			p = p.Add(NewPolyOverFieldConst(NewRationalConst(coeff)))
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("z", NewRationalConst(coeff), exp))
	}
	return p
}

// Every printed root of z^3 + a z^2 + b z + c must be a root under the PRINCIPAL reading of cbrt
// and sqrt (the 256-bit evaluator, which has no real-root reading), and the three must be distinct
// where the cubic is squarefree. Covers one real root with radicand signs (+,+), (+,-), (-,-),
// three real roots (complex-conjugate radicands), p = 0 with a shift, and binomials of both signs.
func TestCardanoRootsAreRootsUnderPrincipalCbrt2je1n(t *testing.T) {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	cases := []struct {
		name    string
		a, b, c *big.Rat
	}{
		{"residue cubic of 1/(x^3-x+1)^2 shape: radicands (+,-)", r(0, 1), r(3, 23), r(-216, 12167)},
		{"z^3+3z+2: radicands (+,-)", r(0, 1), r(3, 1), r(2, 1)},
		{"z^3+3z-2: radicands (+,-), positive root", r(0, 1), r(3, 1), r(-2, 1)},
		{"z^3-z+1: radicands (-,-)", r(0, 1), r(-1, 1), r(1, 1)},
		{"z^3-z-1: radicands (+,+)", r(0, 1), r(-1, 1), r(-1, 1)},
		{"z^3+z+1", r(0, 1), r(1, 1), r(1, 1)},
		{"with a z^2 term, (-,-)", r(10, 1), r(-7, 2), r(5, 3)},
		{"with a z^2 term, (+,-)", r(-2, 1), r(5, 1), r(7, 1)},
		{"three real roots", r(0, 1), r(-3, 1), r(1, 1)},
		{"three real roots, shifted", r(1, 1), r(-2, 1), r(-1, 1)},
		{"p = 0 with a shift, negative radicand", r(3, 1), r(3, 1), r(3, 1)},
		{"p = 0 with a shift, positive radicand", r(3, 1), r(3, 1), r(-1, 1)},
		{"binomial z^3+2", r(0, 1), r(0, 1), r(2, 1)},
		{"binomial z^3-2", r(0, 1), r(0, 1), r(-2, 1)},
		{"binomial z^3+1/11664", r(0, 1), r(0, 1), r(1, 11664)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res := BuildExactRootExpressions(cardano2je1nCubic(tc.a, tc.b, tc.c))
			if !res.Supported || len(res.Roots) != 3 {
				t.Fatalf("unsupported: %+v", res)
			}
			af, _ := tc.a.Float64()
			bf, _ := tc.b.Float64()
			cf, _ := tc.c.Float64()
			vals := make([]complex128, 0, 3)
			for _, root := range res.Roots {
				z, ok := erEvalConstantExpr(root.Expr)
				if !ok {
					t.Fatalf("root %q does not evaluate", root.Expr)
				}
				scale := 1 + cmplx.Abs(z*z*z) + cmplx.Abs(complex(af, 0)*z*z) + cmplx.Abs(complex(bf, 0)*z) + cmplx.Abs(complex(cf, 0))
				if res := cmplx.Abs(z*z*z + complex(af, 0)*z*z + complex(bf, 0)*z + complex(cf, 0)); res > 1e-10*scale {
					t.Errorf("%q = %v is not a root under the principal reading (residual %g)", root.Expr, z, res)
				}
				if root.RealPart != "" {
					re, okRe := erEvalConstantExpr(root.RealPart)
					im, okIm := erEvalConstantExpr(root.ImagPart)
					if !okRe || !okIm || cmplx.Abs(complex(real(re), real(im))-z) > 1e-10*(1+cmplx.Abs(z)) ||
						imag(re) != 0 || imag(im) != 0 {
						t.Errorf("RealPart/ImagPart of %q are not its real and imaginary parts: %v, %v vs %v", root.Expr, re, im, z)
					}
				}
				vals = append(vals, z)
			}
			for i := 0; i < 3; i++ {
				for j := i + 1; j < 3; j++ {
					if cmplx.Abs(vals[i]-vals[j]) < 1e-8 {
						t.Errorf("roots %d and %d coincide: %v", i, j, vals)
					}
				}
			}
		})
	}
}

func TestRatPlusSqrtSign2je1n(t *testing.T) {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	for _, tc := range []struct {
		a    *big.Rat
		sgn  int
		d    *big.Rat
		want int
	}{
		{r(1, 1), 1, r(2, 1), 1}, {r(1, 1), -1, r(2, 1), -1}, {r(-1, 1), 1, r(2, 1), 1}, {r(-1, 1), -1, r(2, 1), -1},
		{r(2, 1), -1, r(3, 1), 1}, {r(-2, 1), 1, r(3, 1), -1}, {r(2, 1), -1, r(4, 1), 0}, {r(-2, 1), 1, r(4, 1), 0},
		{r(0, 1), 1, r(5, 1), 1}, {r(0, 1), -1, r(5, 1), -1}, {r(-3, 1), -1, r(0, 1), -1}, {r(0, 1), 1, r(0, 1), 0},
		{r(108, 12167), -1, r(429411888, 1801152661463), -1},
	} {
		if got := ratPlusSqrtSign(tc.a, tc.sgn, tc.d); got != tc.want {
			t.Errorf("sign(%s %+d*sqrt(%s)) = %d, want %d", tc.a.RatString(), tc.sgn, tc.d.RatString(), got, tc.want)
		}
	}
}

// The old print of Cardano's real root, cbrt(A + sqrt(B)) + cbrt(A - sqrt(B)) with a negative
// radicand, is not a root under the principal reading, and the gate must now say so; the new print
// passes. R is the real root of z^3 + 3z + 2, so x*(R^3 + 3R + 3) is an antiderivative of 1 only
// if R is a root.
func TestGateRefutesCardanoRootWithPrincipalCbrtOfNegative2je1n(t *testing.T) {
	const oldRoot = "(cbrt(-1 + sqrt(2)) + cbrt(-1 - sqrt(2)))"
	const newRoot = "(cbrt(-1 + sqrt(2)) - cbrt(1 + sqrt(2)))"
	answer := func(root string) string { return "x*(" + root + "^3 + 3*" + root + " + 3)" }
	if refuted, d := preExactIndependentRefutation("1", answer(newRoot), "x", nil); refuted {
		t.Fatalf("the principal-form root was refuted: %s", d)
	}
	if refuted, _ := preExactIndependentRefutation("1", answer(oldRoot), "x", nil); !refuted {
		t.Fatalf("cbrt of a negative constant read as the real root: the old print must be refuted")
	}
	if v := verifyAntiderivativeNumericVerdict("1", answer(oldRoot), "x", nil); v == numericDerivativePass {
		t.Fatalf("the real-sample numeric verifier passed the old print")
	}
}

// End to end: the printed answers differentiate to their integrands as printed (the gate reads
// cbrt as principal only), and no cbrt has an argument that is a negative real constant.
func TestIntegrateCubicLogPartsPrintPrincipalCubeRoots2je1n(t *testing.T) {
	for _, integrand := range []string{
		"1/(x^3-x+1)^2",           // radicands (+,-): was verified=true and wrong as printed
		"(3*x^2+2*x+1)/(x^3-2)^2", // radicands (-,-)
		"(x+1)/(x^3-5)^2",
		"(4*x^2-7*x-10)/(2*x^4+3*x^3-3*x^2+x)", // h65e2 witness abbasi:106717
		"1/(x^3-x-1)^2",
		"1/(x^3+2*x-3/2)",
		// Controls.
		"1/(x^3-2)", "1/(x^3+x+1)", "1/(x^3-3*x+1)", "x/(x^3-2)^2", "1/(x^3+2)^2", "1/(x^3+1)",
	} {
		t.Run(integrand, func(t *testing.T) {
			out, err := IntegrateString(integrand, "x")
			if err != nil || strings.TrimSpace(out) == "" {
				t.Fatalf("no answer: %q, %v", out, err)
			}
			if refuted, d := preExactIndependentRefutation(integrand, out, "x", nil); refuted {
				t.Fatalf("answer refuted as printed: %s\n  %s", d, out)
			}
			if v := verifyAntiderivativeNumericVerdict(integrand, out, "x", nil); v == numericDerivativeFail {
				t.Fatalf("answer numerically refuted as printed:\n  %s", out)
			}
		})
	}
}
