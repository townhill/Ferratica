package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func poleSupportVar(name string) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(polynomial.NewPolyVar(name), polynomial.NewPolyConst(big.NewRat(1, 1)))
}

func poleSupportInt(n int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(n, 1))
}

func poleSupportPow(r *polynomial.RationalFunc, n int) *polynomial.RationalFunc {
	out := polynomial.NewRationalOne()
	for i := 0; i < n; i++ {
		out = out.Mul(r)
	}
	return out
}

// The specialisation proves support away from the discriminant and never proves its absence.
func TestSpecializationProvesUnramifiedSupport(t *testing.T) {
	x, a, b, c := poleSupportVar("x"), poleSupportVar("a"), poleSupportVar("b"), poleSupportVar("c")
	one := polynomial.NewRationalOne()
	cases := []struct {
		name      string
		den, disc *polynomial.RationalFunc
		want      bool
	}{
		{"second factor off the discriminant", x.Add(a).Mul(x.Add(b)), x.Add(a), true},
		{"coprime linear factors", x.Add(a), x.Add(b), true},
		{"repeated factor off the discriminant", poleSupportPow(x.Add(a), 2).Mul(poleSupportPow(x.Mul(x).Add(b), 3)), x.Add(a).Mul(x.Add(c)), true},
		{"parametric leading coefficient", a.Mul(x).Add(one).Mul(b.Mul(x).Add(c)), a.Mul(x).Add(one), true},
		{"supported on the discriminant", poleSupportPow(x.Add(a), 2), x.Add(a).Mul(x.Add(c)), false},
		{"power of the whole discriminant", poleSupportPow(x.Add(a).Mul(x.Add(c)), 3), x.Add(a).Mul(x.Add(c)), false},
		{"no parameters: left to the exact test", x.Mul(x.Add(one)), x, false},
		{"denominator free of the base variable", a.Add(b), x.Add(a), false},
		{"discriminant free of the base variable", x.Add(a), a.Add(b), false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got := specializationProvesUnramifiedSupport(tc.den.Num, tc.disc.Num, "x")
			if got != tc.want {
				t.Fatalf("specializationProvesUnramifiedSupport(%s, %s) = %v, want %v", tc.den, tc.disc, got, tc.want)
			}
		})
	}
}

// The predicate gives the same answers over a parametric constant field as the exact strip
// alone: the fast path only ever adds a proof of "true".
func TestFinitePoleRoutingParametricSupport(t *testing.T) {
	x, a, b, c := poleSupportVar("x"), poleSupportVar("a"), poleSupportVar("b"), poleSupportVar("c")
	one := polynomial.NewRationalOne()
	// y^2 = (x+a)*(x+b): the discriminant is supported on x = -a and x = -b.
	ext := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 2).
			Sub(polynomial.NewPolyOverFieldConst(x.Add(a).Mul(x.Add(b)))),
		"x",
		"y",
	)
	cases := []struct {
		name string
		den  *polynomial.RationalFunc
		want bool
	}{
		{"one branch point", x.Add(a), false},
		{"both branch points, repeated", poleSupportPow(x.Add(a), 2).Mul(x.Add(b)), false},
		{"a pole off the branch locus", x.Add(c), true},
		{"branch point times an unramified pole", x.Add(a).Mul(x.Add(c)), true},
		{"unramified pole of higher order", poleSupportPow(x.Add(a), 3).Mul(poleSupportPow(x.Add(c), 2)), true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one.Div(tc.den), 1), ext)
			if got := hasFiniteUnramifiedBaseCoefficientPoles(f, nil); got != tc.want {
				t.Fatalf("hasFiniteUnramifiedBaseCoefficientPoles(y/(%s)) = %v, want %v", tc.den, got, tc.want)
			}
		})
	}
}

// Ferratica-2bt70: the Mobius image of RUBI 1.2.1.4
// (d+e*x)^(5/2)*(f+g*x)^(5/2)/(a*d*e+(c*d^2+a*e^2)*x+c*d*e*x^2)^(5/2) has the model
// y^2 = v^2*(A*v^2+B)/(g*v^2-e)^2 and a coefficient denominator (A*v^2+B)^3*(g*v^2-e), with A and B
// in Q[a,c,d,e,f,g]. The factor g*v^2-e is off the discriminant 4*v^2*(A*v^2+B). The exact strip
// took 768 s on it; the specialisation must prove the support, so the strip is never entered.
func TestFinitePoleRoutingReportedSixParameterDenominator(t *testing.T) {
	v := poleSupportVar("v")
	a, c, d, e, f, g := poleSupportVar("a"), poleSupportVar("c"), poleSupportVar("d"),
		poleSupportVar("e"), poleSupportVar("f"), poleSupportVar("g")
	one := polynomial.NewRationalOne()
	// A = (g*f*e^2 - g^2*d*e)*a + (g*f*d^2 - f^2*d*e)*c, B = (g*d*e^2 - f*e^3)*a + (f*d^2*e - g*d^3)*c.
	A := g.Mul(f).Mul(e).Mul(e).Sub(g.Mul(g).Mul(d).Mul(e)).Mul(a).
		Add(g.Mul(f).Mul(d).Mul(d).Sub(f.Mul(f).Mul(d).Mul(e)).Mul(c))
	B := g.Mul(d).Mul(e).Mul(e).Sub(f.Mul(e).Mul(e).Mul(e)).Mul(a).
		Add(f.Mul(d).Mul(d).Mul(e).Sub(g.Mul(d).Mul(d).Mul(d)).Mul(c))
	quartic := v.Mul(v).Mul(A.Mul(v).Mul(v).Add(B))
	offLocus := g.Mul(v).Mul(v).Sub(e)
	radicand := quartic.Div(poleSupportPow(offLocus, 2))
	ext := NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(radicand)),
		"v",
		"y",
	)
	disc, err := polynomial.ComputeDiscriminant(ext.MinimalPoly)
	if err != nil || disc == nil || disc.Num == nil {
		t.Fatalf("discriminant: %v", err)
	}
	den := poleSupportPow(A.Mul(v).Mul(v).Add(B), 3).Mul(offLocus)
	if !specializationProvesUnramifiedSupport(den.Num, disc.Num, "v") {
		t.Fatal("the specialisation did not prove the g*v^2-e support; the exact strip would run for minutes")
	}
	h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", poleSupportInt(2).Div(den), 1), ext)
	if !hasFiniteUnramifiedBaseCoefficientPoles(h, nil) {
		t.Fatal("the reported denominator was not classified as carrying unramified support")
	}
	// The same denominator without the off-locus factor is supported on the discriminant only.
	// The specialisation cannot prove that, and the exact strip decides it.
	onLocus := poleSupportPow(A.Mul(v).Mul(v).Add(B), 2)
	if specializationProvesUnramifiedSupport(onLocus.Num, disc.Num, "v") {
		t.Fatal("the specialisation claimed support off the discriminant for (A*v^2+B)^2")
	}
}
