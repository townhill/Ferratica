package algebraic

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for hyperelliptic_infinity_torsion.go (bead Ferratica-qjoq): the infinity-divisor
// logarithm on y^2 = q(x) for a radicand with SYMBOLIC coefficients in Q(c).

type hyperTraceCollector struct{ steps []string }

func (t *hyperTraceCollector) AddStep(title, description, formula string) {
	t.steps = append(t.steps, title+"|"+description)
}
func (t *hyperTraceCollector) PushSection(string)       {}
func (t *hyperTraceCollector) PopSection()              {}
func (t *hyperTraceCollector) SetIntegrationVar(string) {}
func (t *hyperTraceCollector) GetIntegrationVar() string {
	return "x"
}
func (t *hyperTraceCollector) Progress(string) {}

func (t *hyperTraceCollector) has(title string) bool {
	for _, s := range t.steps {
		if strings.HasPrefix(s, title+"|") {
			return true
		}
	}
	return false
}

func polyConst(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }

// hyperPoly builds sum coeff_i * x^e_i * c^k_i from (coeff, xExp, cExp) triples.
func hyperPoly(terms ...[3]int64) *polynomial.PolyMV {
	x, c := polynomial.NewPolyVar("x"), polynomial.NewPolyVar("c")
	out := polyConst(0)
	for _, tm := range terms {
		term := polyConst(tm[0])
		for i := int64(0); i < tm[1]; i++ {
			term = term.Mul(x)
		}
		for i := int64(0); i < tm[2]; i++ {
			term = term.Mul(c)
		}
		out = out.Add(term)
	}
	return out
}

func hyperRF(p *polynomial.PolyMV) *polynomial.RationalFunc {
	return polynomial.NewRationalFunc(p, polyConst(1))
}

// hyperFixture builds y^2 = q over Q(c)(x) and its integral basis.
func hyperFixture(t *testing.T, q *polynomial.PolyMV) (*AlgebraicExtension, *IntegralBasis, *polynomial.DiffOperator) {
	t.Helper()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	minPoly := polynomial.NewPolyOverFieldMonomial("y", one, 2).
		Add(polynomial.NewPolyOverFieldConst(hyperRF(q).Neg()))
	ext := NewAlgebraicExtension(minPoly, "x", "y")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatalf("basis: %v", err)
	}
	return ext, basis, polynomial.CreateBaseDiffOperator("x")
}

// hyperDifferential builds h0 + C*y for h0, C in Q(c)(x).
func hyperDifferential(t *testing.T, ext *AlgebraicExtension, h0, C *polynomial.RationalFunc) *AlgebraicFunction {
	t.Helper()
	rep := polynomial.NewPolyOverFieldMonomial("y", C, 1)
	if h0 != nil && !h0.IsZero() {
		rep = rep.Add(polynomial.NewPolyOverFieldConst(h0))
	}
	return NewAlgebraicFunction(rep, ext)
}

// requireExactAntiderivative differentiates RationalPart + sum c_i log(v_i) exactly and compares it
// with the integrand.
func requireExactAntiderivative(t *testing.T, res *IntegrationResult, f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) {
	t.Helper()
	dRat, err := res.RationalPart.Deriv(D)
	if err != nil {
		t.Fatalf("D(rational part): %v", err)
	}
	total := dRat
	for i := range res.LogTerms {
		d, ok, lerr := logTermDerivative(res.LogTerms[i], basis, D)
		if lerr != nil || !ok || d == nil {
			t.Fatalf("term %d dlog unsupported: ok=%v err=%v", i, ok, lerr)
		}
		total = total.Add(d)
	}
	minusOne := polynomial.NewRationalConst(big.NewRat(-1, 1))
	if !algebraicFunctionIsZero(total.Add(f.Scale(minusOne))) {
		t.Fatalf("the result does not differentiate back to the integrand")
	}
}

// TestHyperellipticInfinityTorsion_ParametricElementary: the whole algebraic pipeline
// (Hermite reduction, log part, the typed infinity-residue decline, then the new attempt) answers
// C/y for a parametric radicand whose Pell solution has coefficients in Q(c), and the exact total
// derivative equals the integrand.
func TestHyperellipticInfinityTorsion_ParametricElementary(t *testing.T) {
	cases := []struct {
		name  string
		q     *polynomial.PolyMV
		num   *polynomial.PolyMV // integrand = num / y
		kappa string
	}{
		{"x^2/sqrt(x^6+c^3)", hyperPoly([3]int64{1, 6, 0}, [3]int64{1, 0, 3}), hyperPoly([3]int64{1, 2, 0}), "1/3"},
		{"3x^2/sqrt(x^6+c^3)", hyperPoly([3]int64{1, 6, 0}, [3]int64{1, 0, 3}), hyperPoly([3]int64{3, 2, 0}), "1"},
		{"x/sqrt(x^4-c^2)", hyperPoly([3]int64{1, 4, 0}, [3]int64{-1, 0, 2}), hyperPoly([3]int64{1, 1, 0}), "1/2"},
		{"x^3/sqrt(x^8+c^4)", hyperPoly([3]int64{1, 8, 0}, [3]int64{1, 0, 4}), hyperPoly([3]int64{1, 3, 0}), "1/4"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext, basis, D := hyperFixture(t, tc.q)
			yInv, err := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(1, 1)), 1), ext).Inv()
			if err != nil {
				t.Fatal(err)
			}
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(hyperRF(tc.num)), ext).Mul(yInv)
			tr := &hyperTraceCollector{}
			res, err := IntegrateWithFieldTraced(f, basis, D, nil, tr)
			if err != nil {
				t.Fatalf("expected an answer, got: %v", err)
			}
			if res == nil || !res.IsElementary || len(res.LogTerms) != 1 {
				t.Fatalf("expected an elementary result with one logarithm, got %+v", res)
			}
			if got := res.LogTerms[0].Coeff.String(); got != tc.kappa {
				t.Logf("log coefficient printed as %s (expected %s)", got, tc.kappa)
			}
			requireExactAntiderivative(t, res, f, basis, D)
			if !tr.has("Hyperelliptic infinity divisor") {
				t.Fatalf("the new attempt did not produce the answer; trace: %v", tr.steps)
			}
		})
	}
}

// TestHyperellipticInfinityTorsion_ParametricNonElementary: a first-kind remainder after the
// residue-matched logarithm is subtracted gives a CERTIFIED non-elementary verdict that carries the
// new certificate (so the polynomial layer threads its reason and semantics).
func TestHyperellipticInfinityTorsion_ParametricNonElementary(t *testing.T) {
	for _, num := range []*polynomial.PolyMV{
		hyperPoly([3]int64{1, 2, 0}, [3]int64{1, 0, 0}),                    // x^2 + 1
		hyperPoly([3]int64{1, 2, 0}, [3]int64{1, 0, 1}),                    // x^2 + c
		hyperPoly([3]int64{2, 2, 0}, [3]int64{1, 1, 0}, [3]int64{1, 0, 0}), // 2x^2 + x + 1
	} {
		ext, basis, D := hyperFixture(t, hyperPoly([3]int64{1, 6, 0}, [3]int64{1, 0, 3}))
		yInv, err := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(1, 1)), 1), ext).Inv()
		if err != nil {
			t.Fatal(err)
		}
		f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(hyperRF(num)), ext).Mul(yInv)
		res, err := IntegrateWithFieldTraced(f, basis, D, nil, &hyperTraceCollector{})
		if err != nil {
			t.Fatalf("expected a verdict, got: %v", err)
		}
		if res == nil || res.IsElementary {
			t.Fatalf("(%s)/y over y^2 = x^6+c^3 is not elementary, got %+v", num.String(), res)
		}
		if res.Certificate == nil || res.Certificate.HyperellipticInfinityDivisor == nil {
			t.Fatalf("missing the hyperelliptic infinity-divisor certificate: %+v", res.Certificate)
		}
		if !strings.Contains(res.Certificate.Reason, "hyperelliptic infinity divisor") {
			t.Fatalf("reason %q does not name the route", res.Certificate.Reason)
		}
		if certifiedNonElementaryReason(res) == "" ||
			certifiedNonElementarySemantics(res) != polynomial.IntegrationSemanticProvedNonElementary {
			t.Fatalf("the verdict is not threaded to the polynomial layer as PROVED")
		}
	}
}

// TestHyperellipticInfinityTorsion_YZeroPartIsRationalOnly calls the attempt directly on
// h = h0 + C*y: a y^0 part with a rational integral is added to the answer, and the total is
// verified exactly; a y^0 part with a logarithmic integral makes the attempt DECLINE.
func TestHyperellipticInfinityTorsion_YZeroPartIsRationalOnly(t *testing.T) {
	q := hyperPoly([3]int64{1, 6, 0}, [3]int64{1, 0, 3})
	ext, basis, D := hyperFixture(t, q)
	qrf := hyperRF(q)
	C := hyperRF(hyperPoly([3]int64{1, 2, 0})).Div(qrf) // x^2/(x^6+c^3): C*y = x^2/y
	zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
	x := hyperRF(hyperPoly([3]int64{1, 1, 0}))
	cc := hyperRF(hyperPoly([3]int64{1, 0, 1}))

	one := hyperRF(polyConst(1))
	xSqPlusC := x.Mul(x).Add(cc)
	// y^0 parts whose integral is a rational function.
	rationalOK := []*polynomial.RationalFunc{
		x.Mul(x).Simplify(),                      // x^2
		one.Div(x.Mul(x)).Simplify(),             // 1/x^2
		x.Div(xSqPlusC.Mul(xSqPlusC)).Simplify(), // x/(x^2+c)^2
	}
	for i, h0 := range rationalOK {
		h := hyperDifferential(t, ext, h0, C)
		res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil)
		if !ok || res == nil || !res.IsElementary {
			t.Fatalf("h0 #%d (%s): expected an elementary result", i, h0.String())
		}
		requireExactAntiderivative(t, res, h, basis, D)
	}
	// y^0 parts whose integral has a logarithmic or arctangent part.
	logH0 := []*polynomial.RationalFunc{
		one.Div(x).Simplify(),        // 1/x
		one.Div(xSqPlusC).Simplify(), // 1/(x^2+c)
		cc.Div(xSqPlusC).Simplify(),  // c/(x^2+c)
	}
	for i, h0 := range logH0 {
		h := hyperDifferential(t, ext, h0, C)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatalf("h0 #%d (%s) has a logarithmic integral: the attempt must decline", i, h0.String())
		}
	}
}

// TestHyperellipticInfinityTorsion_Declines pins the guards: each case is outside the contract or
// lacks a construction, and gives (nil, false) so the caller continues as before.
func TestHyperellipticInfinityTorsion_Declines(t *testing.T) {
	x2 := hyperPoly([3]int64{1, 2, 0})
	q6 := hyperPoly([3]int64{1, 6, 0}, [3]int64{1, 0, 3})

	t.Run("parameter is not a constant", func(t *testing.T) {
		ext, basis, D := hyperFixture(t, q6)
		D = D.Clone()
		D.VarDeriv["c"] = polynomial.NewRationalOne() // D(c) = 1: c is not a constant
		h := hyperDifferential(t, ext, nil, hyperRF(x2).Div(hyperRF(q6)))
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("a non-constant parameter must decline")
		}
	})
	t.Run("D(x) is not 1", func(t *testing.T) {
		ext, basis, D := hyperFixture(t, q6)
		D = D.Clone()
		D.VarDeriv["x"] = hyperRF(polyConst(2))
		h := hyperDifferential(t, ext, nil, hyperRF(x2).Div(hyperRF(q6)))
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("a derivation with D(x) != 1 must decline")
		}
	})
	t.Run("degree-2 radicand", func(t *testing.T) {
		q2 := hyperPoly([3]int64{1, 2, 0}, [3]int64{1, 0, 1})
		ext, basis, D := hyperFixture(t, q2)
		h := hyperDifferential(t, ext, nil, hyperRF(hyperPoly([3]int64{1, 1, 0})).Div(hyperRF(q2)))
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("genus 0 is outside the contract of the torsion decision")
		}
	})
	t.Run("leading coefficient not a square", func(t *testing.T) {
		q := hyperPoly([3]int64{2, 6, 0}, [3]int64{2, 0, 3})
		ext, basis, D := hyperFixture(t, q)
		h := hyperDifferential(t, ext, nil, hyperRF(x2).Div(hyperRF(q)))
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("sqrt(lc) outside K must decline, never answer or refute")
		}
	})
	t.Run("a finite residue that is not certified zero", func(t *testing.T) {
		ext, basis, D := hyperFixture(t, q6)
		// C has a pole at x^2 + 1, which is not a root of q.
		C := hyperRF(polyConst(1)).Div(hyperRF(hyperPoly([3]int64{1, 2, 0}, [3]int64{1, 0, 0})).Mul(hyperRF(q6)))
		h := hyperDifferential(t, ext, nil, C)
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("a pole outside the roots of q must decline")
		}
	})
	t.Run("no y^1 part", func(t *testing.T) {
		ext, basis, D := hyperFixture(t, q6)
		h := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(hyperRF(x2)), ext)
		zero := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext)
		if res, ok := tryHyperellipticInfinityTorsionOutcome(zero, h, basis, D, nil, nil); ok || res != nil {
			t.Fatal("no y^1 part must decline")
		}
	})
	t.Run("nil inputs", func(t *testing.T) {
		if res, ok := tryHyperellipticInfinityTorsionOutcome(nil, nil, nil, nil, nil, nil); ok || res != nil {
			t.Fatal("nil inputs must decline")
		}
	})
}
