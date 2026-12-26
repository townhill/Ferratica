package algebraic

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-l50jz: θ = exp(s) with s algebraic over Q(x). An algebraic part Σ B_i·w_i beside
// the logarithms must be removed by (S_exp2) (Bronstein 1990, p.151) over k = Q(x)(s) first.
//
// With g = x² + e^s and y² = g: Dy = (x + s'·e^s/2)/y and D log((y−x)/(y+x)) = (x·s' − 2)/y.
func TestMixedExponentialAlgebraicPartOverAlgebraicBase(t *testing.T) {
	// quadratic returns (alg + logScale·(x·s' − 2))/sqrt(x²+e^s) for s = sqrt(x²+c).
	quadratic := func(alg, logScale, c string) string {
		s := "sqrt(x^2+" + c + ")"
		num := fmt.Sprintf("%s+(%s)*(x^2/S-2)", alg, logScale)
		return "(" + strings.ReplaceAll(num, "S", s) + ")/sqrt(x^2+exp(" + s + "))"
	}
	const dy = "x+x*exp(S)/(2*S)"
	for _, tc := range []struct{ name, expr string }{
		{"reported", "(x+x*exp(sqrt(x^2+1))/(2*sqrt(x^2+1))+x^2/sqrt(x^2+1)-2)/sqrt(x^2+exp(sqrt(x^2+1)))"},
		{"c = 2", quadratic(dy, "1", "2")},
		{"c = 1/4", quadratic(dy, "1", "1/4")},
		{"scaled parts", quadratic("3*("+dy+")", "-5/2", "1")},
		// D(1/y) = −Dg/(2·g·y): Hermite reduction at the normal place g = 0 comes first.
		{"pole at a normal place", quadratic("-("+dy+")/(x^2+exp(S))", "1", "1")},
		{"every kind of pole", quadratic("-("+dy+")/(x^2+exp(S))+x^2+exp(S)+x*("+dy+")", "2/3", "3")},
		// D(x·y) = (g + x·Dg/2)/y.
		{"coefficient x", quadratic("x^2+exp(S)+x*("+dy+")", "1", "1")},
		// D(s·y) = (s'·g + s·Dg/2)/y.
		{"coefficient s", quadratic("x/S*(x^2+exp(S))+S*("+dy+")", "1", "1")},
		// D(e^s·y) = e^s·(s'·g + Dg/2)/y and D(e^(−s)·y) = e^(−s)·(−s'·g + Dg/2)/y.
		{"coefficient exp(s)", quadratic("exp(S)*(x/S*(x^2+exp(S))+"+dy+")", "1", "1")},
		{"pole at the zero fibre", quadratic("(-x/S*(x^2+exp(S))+"+dy+")/exp(S)", "1", "1")},
		// y³ = x³ + e^s: D(y²) = 2/3·Dg/y and the trace logarithm (x·s' − 3)/y.
		{"cube root", "(2*x^2+2*x*exp(sqrt(x^2+1))/(3*sqrt(x^2+1))+x^2/sqrt(x^2+1)-3)/(x^3+exp(sqrt(x^2+1)))^(1/3)"},
		// The same with D(1/y) = −Dg/(3·g·y): Hermite reduction on a field the hang guard declines.
		{"cube root with a normal pole", "(-(3*x^2+x*exp(sqrt(x^2+1))/sqrt(x^2+1))/(3*(x^3+exp(sqrt(x^2+1))))+x^2/sqrt(x^2+1)-3)/(x^3+exp(sqrt(x^2+1)))^(1/3)"},
		{"cube root in the exponent", "(x+2*x*exp((x^2+1)^(1/3))/(6*(x^2+1)^(2/3))+2*x^2/(3*(x^2+1)^(2/3))-2)/sqrt(x^2+exp((x^2+1)^(1/3)))"},
		{"two radicals in the exponent", "(x+(x/sqrt(x^2+1)+x/sqrt(x^2+2))*exp(sqrt(x^2+1)+sqrt(x^2+2))/2+x^2/sqrt(x^2+1)+x^2/sqrt(x^2+2)-2)/sqrt(x^2+exp(sqrt(x^2+1)+sqrt(x^2+2)))"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
				o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField {
				t.Fatalf("want an exactly certified antiderivative, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
			if !strings.Contains(o.Formatted, "log(") {
				t.Fatalf("the logarithm is missing: %s", o.Formatted)
			}
		})
	}
}

// Over an algebraic k the step proves nothing when it fails: no answer and no verdict.
func TestMixedExponentialAlgebraicBaseDeclinesStayUndecided(t *testing.T) {
	for _, expr := range []string{
		// The reported integrand with −2 changed to −1, then with the algebraic part changed.
		"(x+x*exp(sqrt(x^2+1))/(2*sqrt(x^2+1))+x^2/sqrt(x^2+1)-1)/sqrt(x^2+exp(sqrt(x^2+1)))",
		"(x+x*exp(sqrt(x^2+1))/(3*sqrt(x^2+1))+x^2/sqrt(x^2+1)-2)/sqrt(x^2+exp(sqrt(x^2+1)))",
	} {
		o := mlcIntegrate(t, expr)
		if o.Status == polynomial.IntegrationStatusSuccess || o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: want undecided, got %s/%s: %s", expr, o.Status, o.Semantics, o.Formatted)
		}
	}
}

// The algebraic part is printed without the common factors that Hermite reduction introduces: they
// vanish at real x and would put a removable singularity into 1/y.
func TestMixedExponentialAlgebraicPartHasNoSpuriousFactor(t *testing.T) {
	s := "sqrt(x^2+1)"
	o := mlcIntegrate(t, "(-(x+x*exp("+s+")/(2*"+s+"))/(x^2+exp("+s+"))+x^2/"+s+"-2)/sqrt(x^2+exp("+s+"))")
	if o.Status != polynomial.IntegrationStatusSuccess || strings.Contains(o.Formatted, "x^4") {
		t.Fatalf("want 1/y plus a logarithm in lowest terms, got %s: %s", o.Status, o.Formatted)
	}
}

// solve inverts γ ↦ γ' + F·γ on k = Q(x)(s). F and γ have both coordinates, so an exchanged row and
// column or a wrong coordinate order fails here.
func TestMixedAlgebraicBaseSolve(t *testing.T) {
	x, s, one := sfVar("x"), sfVar("s"), polynomial.NewRationalOne()
	for _, tc := range []struct {
		name     string
		radicand *polynomial.RationalFunc
	}{
		{"field", x.Mul(x).Add(one)},
		{"reducible relation", x.Mul(x)}, // Q(x) × Q(x): the identity holds in both components
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext, field := adjoinedTower(t, tc.radicand, nil, nil, s)
			b := newMixedAlgebraicBase(ext, field.DerivOp, field)
			if b == nil || b.degree != 2 {
				t.Fatalf("want a base of degree 2, got %+v", b)
			}
			F := x.Add(s.Div(x))
			want := one.Div(x).Add(x.Mul(s))
			g := field.DerivOp.DerivRationalFunc(want).Add(F.Mul(want))
			got, ok := b.solve(F, g)
			if !ok || !mixedVanishesInField(field.DerivOp.DerivRationalFunc(got).Add(F.Mul(got)).Sub(g), b.field) {
				t.Fatalf("no verified solution: %v, %v", got, ok)
			}
			// γ' + x·γ = 1 has no solution in Q(x)(s) (Gaussian integral).
			if got, ok := b.solve(x, one); ok {
				t.Fatalf("solved γ' + x·γ = 1: %v", got)
			}
			// The exceptional order 2000 would need about 4000 unknowns.
			if _, ok := b.solve(polynomial.NewRationalFuncFromInt(-2000).Div(x), one.Add(s)); ok {
				t.Fatal("the bound on the unknowns did not decline")
			}
		})
	}
}

// (x² + 1)/s² = 1 and x² + 1 − s² = 0 only by the relation of s.
func TestMixedAlgebraicBaseCanonical(t *testing.T) {
	x, s, theta, one := sfVar("x"), sfVar("s"), sfVar("theta"), polynomial.NewRationalOne()
	r := x.Mul(x).Add(one)
	ext, field := adjoinedTower(t, r, nil, nil, s)
	b := newMixedAlgebraicBase(ext, field.DerivOp, field)
	if b == nil {
		t.Fatal("no base")
	}
	hidden := r.Sub(s.Mul(s))
	got, ok := b.canonical(hidden.Div(theta).Add(r.Div(s.Mul(s))), "theta")
	if !ok || !got.Sub(one).Simplify().IsZero() {
		t.Fatalf("want 1, got %v, %v", got, ok)
	}
	if got, ok := b.canonical(one.Div(hidden.Mul(theta).Add(hidden)), "theta"); ok {
		t.Fatalf("accepted a denominator that is zero in k: %v", got)
	}
}

// A logarithm below θ is outside the scope of the solver over Q(x).
func TestMixedAlgebraicBaseDeclinesTranscendentalPrefix(t *testing.T) {
	x, s, u := sfVar("x"), sfVar("s"), sfVar("u")
	ext, field := adjoinedTower(t, x.Mul(x).Add(polynomial.NewRationalOne()),
		map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	if b := newMixedAlgebraicBase(ext, field.DerivOp, field); b != nil {
		t.Fatalf("accepted a logarithm below θ: %+v", b)
	}
}
