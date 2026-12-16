package algebraic

import (
	"errors"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-l50rt: the pole-diversion retry runs the polynomial route on the remainder the
// first pass diverted, from the state the first pass recorded (poleRetrySeed), instead of running
// the whole router again. The router's outcome is unchanged; what goes is the repeated Hermite
// reduction and logarithmic part, which on RUBI 4.3.4 line 50 repeated a five-node residue
// interpolation over Q(a,b,c).

// l50rtTitleTracer records step and section titles.
type l50rtTitleTracer struct{ titles []string }

func (r *l50rtTitleTracer) AddStep(title, description, formula string) {
	r.titles = append(r.titles, title)
}
func (r *l50rtTitleTracer) PushSection(title string)  { r.titles = append(r.titles, title) }
func (r *l50rtTitleTracer) PopSection()               {}
func (r *l50rtTitleTracer) SetIntegrationVar(string)  {}
func (r *l50rtTitleTracer) GetIntegrationVar() string { return "x" }
func (r *l50rtTitleTracer) Progress(string)           {}

func (r *l50rtTitleTracer) count(title string) int {
	n := 0
	for _, t := range r.titles {
		if t == title {
			n++
		}
	}
	return n
}

// l50rtQuadratic is y^2 = radicand.
func l50rtQuadratic(radicand *polynomial.RationalFunc) *AlgebraicExtension {
	one := polynomial.NewRationalOne()
	return NewAlgebraicExtension(
		polynomial.NewPolyOverFieldMonomial("y", one, 2).Sub(polynomial.NewPolyOverFieldConst(radicand)),
		"x", "y")
}

// l50rtElement is c1*y + c0.
func l50rtElement(ext *AlgebraicExtension, c1, c0 *polynomial.RationalFunc) *AlgebraicFunction {
	return NewAlgebraicFunction(
		polynomial.NewPolyOverFieldMonomial("y", c1, 1).Add(polynomial.NewPolyOverFieldConst(c0)), ext)
}

// l50rtRetryAllowedTitles are the only steps the retry may trace: the polynomial route's discard
// and the retry's own declines. Hermite reduction, the infinite-place reduction and the
// logarithmic part belong to the first pass.
var l50rtRetryAllowedTitles = map[string]bool{"Polynomial part": true, "Pole-diversion retry": true}

func l50rtCheckRetryTrace(t *testing.T, tr *l50rtTitleTracer) {
	t.Helper()
	for _, title := range tr.titles {
		if !l50rtRetryAllowedTitles[title] {
			t.Fatalf("the retry traced %q (all: %q): it repeats first-pass work", title, tr.titles)
		}
	}
}

// The remainders on which the retry is what answers. The Charlwood integrands
// x*log(x+sqrt(1-x^2))/sqrt(1-x^2) and log(1+x*sqrt(1+x^2)) reach the algebraic integrator with
// y·(log u)' (Ferratica-gpe6, commit 2a5b6a82a), whose residues form one conjugate orbit over
// an irreducible pole prime. Since Ferratica-kdpkl the sole-orbit divisor-sum rescue of the
// logarithmic part admits degree-2 curves and answers those in the first pass. A sum of two or three
// such terms has as many residue orbits, so the rescue does not apply and the logarithmic part
// declines. Each curve has genus 0, so the integral is elementary, and the polynomial route on the
// recorded remainder finds it; the router returns that answer after one Hermite reduction.
//
// On y^2 = 1 - x^2, y·(log(x + c·y))' = ((1+c^2)·x·y - c)/((1+c^2)·x^2 - c^2), with residues
// ±1/sqrt(1+c^2). On y^2 = x^2 + 1, y·(log(x + c·y))' = ((1-c^2)·x·y - c)/((1-c^2)·x^2 - c^2), with
// residues ±1/sqrt(1-c^2).
func TestPoleDiversionRetryAnswersFromTheRecordedRemainder(t *testing.T) {
	x := poleSupportVar("x")
	one := polynomial.NewRationalOne()
	x2 := x.Mul(x)
	circle := l50rtQuadratic(one.Sub(x2)) // y^2 = 1 - x^2
	hyperbola := l50rtQuadratic(x2.Add(one))
	rat := func(n, d int64) *polynomial.RationalFunc { return poleSupportInt(n).Div(poleSupportInt(d)) }
	// logDerivSum is the sum over cs of y·(log(x + c·y))' on y^2 = 1 + sign·x^2.
	logDerivSum := func(ext *AlgebraicExtension, sign int64, cs ...*polynomial.RationalFunc) *AlgebraicFunction {
		c1, c0 := polynomial.NewRationalZero(), polynomial.NewRationalZero()
		for _, c := range cs {
			k := one.Sub(poleSupportInt(sign).Mul(c).Mul(c))
			den := k.Mul(x2).Sub(c.Mul(c))
			c1, c0 = c1.Add(k.Mul(x).Div(den)), c0.Sub(c.Div(den))
		}
		return l50rtElement(ext, c1, c0)
	}
	cases := []struct {
		name string
		f    *AlgebraicFunction
	}{
		{"c = 1, 2 on y^2 = 1-x^2", logDerivSum(circle, -1, rat(1, 1), rat(2, 1))},
		{"c = 1, 1/2 on y^2 = 1-x^2", logDerivSum(circle, -1, rat(1, 1), rat(1, 2))},
		{"c = 1, -2 on y^2 = 1-x^2", logDerivSum(circle, -1, rat(1, 1), rat(-2, 1))},
		{"c = 2, 3 on y^2 = 1-x^2", logDerivSum(circle, -1, rat(2, 1), rat(3, 1))},
		{"c = 1, 2, 3 on y^2 = 1-x^2", logDerivSum(circle, -1, rat(1, 1), rat(2, 1), rat(3, 1))},
		{"c = 2, 3 on y^2 = x^2+1", logDerivSum(hyperbola, 1, rat(2, 1), rat(3, 1))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := tc.f.Extension
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			field := polynomial.NewDifferentialField("x")
			D := field.DerivOp

			var seed poleRetrySeed
			firstTrace := &l50rtTitleTracer{}
			first, firstErr := integrateWithFieldTracedRouted(tc.f, basis, D, field, firstTrace, &seed)
			if firstErr == nil && first != nil && first.IsElementary {
				t.Fatal("the first pass answered, so the retry is never reached: the fixture no longer tests it")
			}
			if !seed.diverted {
				t.Fatal("the first pass did not divert the remainder: the fixture no longer tests the retry")
			}
			if !poleDiversionCouldApply(tc.f, basis, field) {
				t.Fatal("the router would not run the retry for this integrand")
			}

			retryTrace := &l50rtTitleTracer{}
			retry, err := retryDivertedRemainder(&seed, retryTrace)
			if err != nil || retry == nil || !retry.IsElementary {
				t.Fatalf("retry: %+v, err %v; want the polynomial route's answer", retry, err)
			}
			if !verifyIntegrationResultExactly(tc.f, retry, basis, D, field) {
				t.Fatalf("the retry's answer does not differentiate back to f: %+v", retry)
			}
			l50rtCheckRetryTrace(t, retryTrace)

			wholeTrace := &l50rtTitleTracer{}
			whole, wholeErr := integrateWithFieldTracedWhole(tc.f, basis, D, field, wholeTrace)
			if wholeErr != nil || whole == nil || !whole.IsElementary {
				t.Fatalf("router: %+v, err %v; want the retry's answer", whole, wholeErr)
			}
			if !verifyIntegrationResultExactly(tc.f, whole, basis, D, field) {
				t.Fatalf("the router's answer does not differentiate back to f: %+v", whole)
			}
			if got, want := wholeTrace.count("Hermite reduction"), firstTrace.count("Hermite reduction"); got != want || want != 1 {
				t.Fatalf("the router ran Hermite reduction %d times, the first pass %d: want once in each", got, want)
			}
		})
	}
}

// A remainder the first pass does not divert leaves the seed empty, and the retry declines
// without doing anything: it would repeat the first pass step for step. 1/y on y^2 = x^3 + 1 has
// coefficient poles only at the branch points (ramified), and y on y^2 = x^3 + 1 has none.
func TestPoleDiversionRetryRepeatsFirstPassWithoutDiversion(t *testing.T) {
	x := poleSupportVar("x")
	one := polynomial.NewRationalOne()
	zero := polynomial.NewRationalZero()
	cubic := l50rtQuadratic(x.Mul(x).Mul(x).Add(one))
	cases := []struct {
		name string
		f    *AlgebraicFunction
	}{
		{"1/y on y^2 = x^3+1", l50rtElement(cubic, one.Div(x.Mul(x).Mul(x).Add(one)), zero)},
		{"x/y on y^2 = x^3+1", l50rtElement(cubic, x.Div(x.Mul(x).Mul(x).Add(one)), zero)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			basis, err := ComputeIntegralBasis(tc.f.Extension)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			field := polynomial.NewDifferentialField("x")
			var seed poleRetrySeed
			first, firstErr := integrateWithFieldTracedRouted(tc.f, basis, field.DerivOp, field, nil, &seed)
			if seed.diverted {
				t.Fatal("the first pass diverted a remainder with no unramified finite pole")
			}
			retryTrace := &l50rtTitleTracer{}
			if _, err := retryDivertedRemainder(&seed, retryTrace); !errors.Is(err, errPoleRetryRepeatsFirstPass) {
				t.Fatalf("retry: err = %v, want errPoleRetryRepeatsFirstPass", err)
			}
			if len(retryTrace.titles) != 0 {
				t.Fatalf("the retry traced %q with nothing recorded", retryTrace.titles)
			}
			l50rtCheckRouterKeepsFirstPass(t, tc.f, basis, field, first, firstErr)
		})
	}
}

// The line-50 shape with numbers: x^2/((p(x))^(3/2) (1+x^2)) with p = alpha + beta x^2 + gamma x^4
// and p(i) != 0, i.e. x^2*y/(p^2 (1+x^2)) on y^2 = p. Hermite reduction removes the poles at the
// roots of p (branch points); the remainder keeps simple poles at x = ±i, which are unramified, so
// the first pass diverts it. The polynomial route on it returns nothing that verifies, and the
// retry declines after that route alone, where it used to run the logarithmic part a second time.
func TestPoleDiversionRetryDeclinesAfterThePolynomialRouteAlone(t *testing.T) {
	x := poleSupportVar("x")
	one := polynomial.NewRationalOne()
	zero := polynomial.NewRationalZero()
	x2 := x.Mul(x)
	quartic := func(alpha, beta, gamma int64) *polynomial.RationalFunc {
		return poleSupportInt(alpha).Add(poleSupportInt(beta).Mul(x2)).Add(poleSupportInt(gamma).Mul(x2).Mul(x2))
	}
	cases := []struct {
		name  string
		p     *polynomial.RationalFunc
		numer *polynomial.RationalFunc
	}{
		{"x^2/((2+x^2+x^4)^(3/2)(1+x^2))", quartic(2, 1, 1), x2},
		{"x^2/((3+x^2+2x^4)^(3/2)(1+x^2))", quartic(3, 1, 2), x2},
		{"1/((2+x^2+x^4)^(3/2)(1+x^2))", quartic(2, 1, 1), one},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			ext := l50rtQuadratic(tc.p)
			f := l50rtElement(ext, tc.numer.Div(tc.p.Mul(tc.p).Mul(x2.Add(one))), zero)
			basis, err := ComputeIntegralBasis(ext)
			if err != nil {
				t.Fatalf("ComputeIntegralBasis: %v", err)
			}
			field := polynomial.NewDifferentialField("x")
			var seed poleRetrySeed
			first, firstErr := integrateWithFieldTracedRouted(f, basis, field.DerivOp, field, nil, &seed)
			if firstErr == nil && first != nil && first.IsElementary {
				t.Fatal("the first pass answered, so the retry is never reached: the fixture no longer tests it")
			}
			if !seed.diverted {
				t.Fatal("the first pass did not divert the remainder: the fixture no longer tests the retry")
			}
			retryTrace := &l50rtTitleTracer{}
			retry, err := retryDivertedRemainder(&seed, retryTrace)
			if err == nil && retry != nil && retry.IsElementary {
				if !verifyIntegrationResultExactly(f, retry, basis, field.DerivOp, field) {
					t.Fatalf("the retry's answer does not differentiate back to f: %+v", retry)
				}
				t.Fatalf("the polynomial route answered %+v: the fixture no longer tests the decline", retry)
			}
			if !errors.Is(err, errPoleRetryRepeatsFirstPass) {
				t.Fatalf("retry: err = %v, want errPoleRetryRepeatsFirstPass", err)
			}
			l50rtCheckRetryTrace(t, retryTrace)
			l50rtCheckRouterKeepsFirstPass(t, f, basis, field, first, firstErr)
		})
	}
}

// l50rtCheckRouterKeepsFirstPass: when the retry declines, the router returns the first pass's
// outcome (its error, or its result's elementarity and certificate), and runs Hermite reduction
// as often as the first pass alone.
func l50rtCheckRouterKeepsFirstPass(t *testing.T, f *AlgebraicFunction, basis *IntegralBasis, field *polynomial.DifferentialField, first *IntegrationResult, firstErr error) {
	t.Helper()
	firstTrace := &l50rtTitleTracer{}
	if _, err := integrateWithFieldTracedRouted(f, basis, field.DerivOp, field, firstTrace, nil); (err == nil) != (firstErr == nil) {
		t.Fatalf("the first pass is not repeatable: err %v, then %v", firstErr, err)
	}
	wholeTrace := &l50rtTitleTracer{}
	whole, wholeErr := integrateWithFieldTracedWhole(f, basis, field.DerivOp, field, wholeTrace)
	if errors.Is(wholeErr, errPoleRetryRepeatsFirstPass) || errors.Is(wholeErr, errPoleRetryCannotDiffer) {
		t.Fatalf("the retry's decline leaked out of the router: %v", wholeErr)
	}
	if (firstErr == nil) != (wholeErr == nil) || (firstErr != nil && firstErr.Error() != wholeErr.Error()) {
		t.Fatalf("router error %v, first pass error %v", wholeErr, firstErr)
	}
	if (first == nil) != (whole == nil) {
		t.Fatalf("router result %+v, first pass result %+v", whole, first)
	}
	if first != nil {
		if first.IsElementary != whole.IsElementary ||
			first.Certificate.provesNonElementary() != whole.Certificate.provesNonElementary() {
			t.Fatalf("router result %+v, first pass result %+v", whole, first)
		}
	}
	if got, want := wholeTrace.count("Hermite reduction"), firstTrace.count("Hermite reduction"); got != want {
		t.Fatalf("the router ran Hermite reduction %d times, the first pass %d", got, want)
	}
}
