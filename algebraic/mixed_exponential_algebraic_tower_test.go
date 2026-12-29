package algebraic

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// mixedTowerSum returns D(B·y + c·log((y−x)/(y+x))) for y² = g = x² + e^h, with dh = h' and dB = B':
//
//	Dy = (x + h'·e^h/2)/y   and   D log((y−x)/(y+x)) = (x·h' − 2)/y.
func mixedTowerSum(h, dh, B, dB, c string) string {
	return fmt.Sprintf("((%s)*(x^2+exp(%s))+(%s)*(x+(%s)*exp(%s)/2)+(%s)*(x*(%s)-2))/sqrt(x^2+exp(%s))", dB, h, B, dh, h, c, dh, h)
}

func requireCertifiedLogAnswer(t *testing.T, expr string) {
	t.Helper()
	o := mlcIntegrate(t, expr)
	if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
		o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField {
		t.Fatalf("want an exactly certified antiderivative, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
	}
	if !strings.Contains(o.Formatted, "log(") {
		t.Fatalf("the logarithm is missing: %s", o.Formatted)
	}
}

// Ferratica-wmv7q: an algebraic part beside a logarithm when k has a logarithm or an
// exponential as well as a radical below θ = exp(h).
func TestMixedExponentialAlgebraicPartOverMixedTower(t *testing.T) {
	const (
		s      = "sqrt(x^2+1)"
		h, dh  = s + "+log(x)^2", "x/" + s + "+2*log(x)/x"
		hc     = "(x^2+1)^(1/3)+log(x)^2"
		dhc    = "2*x/(3*(x^2+1)^(2/3))+2*log(x)/x"
		u      = "log(x+" + s + ")"
		hl, dl = "sqrt(log(x)+1)+x", "1/(2*x*sqrt(log(x)+1))+1"
	)
	for _, tc := range []struct{ name, expr string }{
		{"reported", "(x+exp(" + h + ")*(x/(2*" + s + ")+log(x)/x)+x^2/" + s + "+2*log(x)-2)/sqrt(x^2+exp(" + h + "))"},
		{"scaled parts", mixedTowerSum(h, dh, "3", "0", "-5/2")},
		{"coefficient x", mixedTowerSum(h, dh, "x", "1", "1")},
		{"coefficient s", mixedTowerSum(h, dh, s, "x/"+s, "1")},
		{"coefficient log(x)", mixedTowerSum(h, dh, "log(x)", "1/x", "1")},
		{"coefficient s*log(x)", mixedTowerSum(h, dh, s+"*log(x)", "x*log(x)/"+s+"+"+s+"/x", "2/3")},
		// D(1/y) = −(x + h'·e^h/2)/(g·y): Hermite reduction at the normal place g = 0 comes first.
		{"pole at a normal place", "(-(x+(" + dh + ")*exp(" + h + ")/2)/(x^2+exp(" + h + "))+x*(" + dh + ")-2)/sqrt(x^2+exp(" + h + "))"},
		{"product in the exponent", mixedTowerSum(s+"*log(x)", "x*log(x)/"+s+"+"+s+"/x", "1", "0", "1")},
		{"logarithm of the radical", mixedTowerSum(u+"^2", "2*"+u+"/"+s, "1", "0", "1")},
		{"exponential beside the radical", mixedTowerSum(s+"+exp(x)", "x/"+s+"+exp(x)", "1", "0", "1")},
		{"radical of the logarithm", mixedTowerSum(hl, dl, "1", "0", "1")},
		{"cube root beside the logarithm", mixedTowerSum(hc, dhc, "1", "0", "1")},
		// log(x) occurs in the coefficients only, so the builder may adjoin it after θ.
		{"logarithm above theta", mixedTowerSum(s, "x/"+s, "log(x)", "1/x", "1")},
		// y³ = x³ + e^h: D(y²) = 2·(3x² + h'·e^h)/(3y) and the trace logarithm (x·h' − 3)/y.
		{"cube root", "((2/3)*(3*x^2+(" + dh + ")*exp(" + h + "))+x*(" + dh + ")-3)/(x^3+exp(" + h + "))^(1/3)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			requireCertifiedLogAnswer(t, tc.expr)
		})
	}
}

// Near misses of the reported integrand. The case proves nothing over such a k: no answer, no verdict.
func TestMixedExponentialMixedTowerDeclinesStayUndecided(t *testing.T) {
	const s, e = "sqrt(x^2+1)", "exp(sqrt(x^2+1)+log(x)^2)"
	for name, expr := range map[string]string{
		"logarithm":      "(x+" + e + "*(x/(2*" + s + ")+log(x)/x)+x^2/" + s + "+2*log(x)-1)/sqrt(x^2+" + e + ")",
		"algebraic part": "(x+" + e + "*(x/(3*" + s + ")+log(x)/x)+x^2/" + s + "+2*log(x)-2)/sqrt(x^2+" + e + ")",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			o := mlcIntegrate(t, expr)
			if o.Status == polynomial.IntegrationStatusSuccess || o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
				t.Errorf("want undecided, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// solve inverts γ ↦ γ' + F·γ on k = Q(x)(s, u), s² = x²+1, u = log(x).
func TestMixedAlgebraicBaseSolveOverTower(t *testing.T) {
	x, s, u, one := sfVar("x"), sfVar("s"), sfVar("u"), polynomial.NewRationalOne()
	ext, field := adjoinedTower(t, x.Mul(x).Add(one), map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	b := newMixedAlgebraicBase(ext, field.DerivOp, field)
	if b == nil || len(b.field.Extensions) != 2 {
		t.Fatalf("want k = Q(x)(s, u), got %+v", b)
	}
	operator := func(F, v *polynomial.RationalFunc) *polynomial.RationalFunc {
		return field.DerivOp.DerivRationalFunc(v).Add(F.Mul(v))
	}
	half := one.Div(polynomial.NewRationalFuncFromInt(2))
	F := field.DerivOp.DerivRationalFunc(s.Add(u.Mul(u))).Mul(half) // h'/2
	for name, want := range map[string]*polynomial.RationalFunc{
		"constant":             one,
		"both generators":      s.Mul(u).Add(one.Div(x)),
		"denominator with u":   one.Div(u.Add(x)),
		"solution without u":   s.Add(x),
		"inverse of a radical": one.Div(s),
	} {
		g := operator(F, want)
		got, ok := b.solve(F, g)
		if !ok || !mixedVanishesInField(got.Sub(want), b.field) {
			t.Errorf("%s: got %v, %v, want %v", name, got, ok, want)
		}
	}
	// The solution needs u although the equation does not contain it: γ = x·log(x).
	F, g := one.Div(x).Neg(), one
	if got, ok := b.solve(F, g); !ok || !mixedVanishesInField(operator(F, got).Sub(g), b.field) {
		t.Errorf("γ' − γ/x = 1: got %v, %v", got, ok)
	}
	// γ' + γ = u has the solution exp(−x)·∫ e^x·log(x), which is not in k (Ei).
	if got, ok := b.solve(one, u); ok {
		t.Errorf("solved γ' + γ = log(x): %v", got)
	}
}

// The order of independent generators is a choice of the builder. k may use a generator the builder
// adjoined after θ when it does not depend on θ, and never one that does.
func TestMixedGeneratorsBelowTheta(t *testing.T) {
	x, s, one := sfVar("x"), sfVar("s"), polynomial.NewRationalOne()
	for _, tc := range []struct {
		name    string
		operand *polynomial.RationalFunc
		want    bool
	}{
		{"independent of theta", x, true},
		{"logarithm of 1 + theta", one.Add(sfVar("theta")), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext, field := adjoinedTower(t, x.Mul(x).Add(one), nil, nil, s)
			d := field.DerivOp.DerivRationalFunc(tc.operand).Div(tc.operand).Simplify()
			field.DerivOp.VarDeriv["v"] = d
			n := len(field.Extensions) // s, theta, y
			y := field.Extensions[n-1]
			field.Extensions = append(append([]*polynomial.Extension{}, field.Extensions[:n-1]...),
				&polynomial.Extension{Var: "v", Type: polynomial.ExtensionLog, Operand: tc.operand, Deriv: d}, y)
			before := mixedExpFieldName(field)
			b := newMixedAlgebraicBase(ext, field.DerivOp, mixedGeneratorsBelowTheta(ext, field))
			if b == nil {
				t.Fatal("no base")
			}
			if got := b.field.GetExtension("v") != nil; got != tc.want {
				t.Errorf("v in k = %v, want %v", got, tc.want)
			}
			if after := mixedExpFieldName(field); after != before {
				t.Errorf("the caller's field changed from %s to %s", before, after)
			}
		})
	}
}
