package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// D log((y−b)/(y+b)) = (b·Dη − 2·Db)/y for y² = b² + exp(η), and the n-th root trace
// (x·Dη − n)/y for y^n = x^n + exp(η).
func TestMixedAlgebraicPrefixFibreLogs(t *testing.T) {
	for _, tc := range []struct{ name, expr string }{
		// Ferratica-x7dmh: a radical and a logarithm or an exponential below θ.
		{"log and radical", "(x^2/sqrt(x^2+1)+2*log(x)-2)/sqrt(x^2+exp(sqrt(x^2+1)+log(x)^2))"},
		{"scaled sheet", "(x^2/sqrt(x^2+1)+2*log(x)-2)/sqrt(2*x^2+exp(sqrt(x^2+1)+log(x)^2))"},
		{"exponential and radical", "(x*exp(x)+x^2/sqrt(x^2+1)-2)/sqrt(x^2+exp(exp(x)+sqrt(x^2+1)))"},
		{"product", "(sqrt(x)*log(x)/2+sqrt(x)-2)/sqrt(x^2+exp(sqrt(x)*log(x)))"},
		{"radical over the logarithm", "(x*(1+1/x)/(2*sqrt(x+log(x)))-2)/sqrt(x^2+exp(sqrt(x+log(x))))"},
		{"sheet with the radical", "(x^2-2*sqrt(x^2+1)-2*x^2/sqrt(x^2+1))/sqrt(x^2*(x^2+1)+exp(sqrt(x^2+1)))"},
		{"normal fibre", "((x^2/sqrt(x^2+1)+2*log(x))*exp(sqrt(x^2+1)+log(x)^2)-2*(1+exp(sqrt(x^2+1)+log(x)^2)))/(sqrt(1+exp(sqrt(x^2+1)+log(x)^2))*(1+exp(sqrt(x^2+1)+log(x)^2)-x^2))"},
		// Ferratica-dg5h2: degrees whose product passes the compositum hang guard.
		{"cube root", "(x^2/sqrt(x^2+1)-3)/(x^3+exp(sqrt(x^2+1)))^(1/3)"},
		{"cube root squared", "x*(x^2/sqrt(x^2+1)-3)/(x^3+exp(sqrt(x^2+1)))^(2/3)"},
		{"scaled cube root", "(x^2/sqrt(x^2+1)-3)/(2*x^3+exp(sqrt(x^2+1)))^(1/3)"},
		{"fourth root", "(x^2/sqrt(x^2+1)-4)/(x^4+exp(sqrt(x^2+1)))^(1/4)"},
		{"fifth root", "(x^2/sqrt(x^2+1)-5)/(x^5+exp(sqrt(x^2+1)))^(1/5)"},
		{"two radicals in the exponent", "(x^2/sqrt(x^2+1)+x^2/sqrt(x^2+2)-2)/sqrt(x^2+exp(sqrt(x^2+1)+sqrt(x^2+2)))"},
		{"cube root in the exponent", "(4*x^2/(3*(x^2+1)^(1/3))-2)/sqrt(x^2+exp((x^2+1)^(2/3)))"},
		{"both", "(x^2/sqrt(x^2+1)+2*log(x)-3)/(x^3+exp(sqrt(x^2+1)+log(x)^2))^(1/3)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			o := mlcIntegrate(t, tc.expr)
			if o.Status != polynomial.IntegrationStatusSuccess || o.Semantics != polynomial.IntegrationSemanticProvedElementary ||
				o.ExactResult == nil || !o.ExactResult.CertifiedInFunctionField || !strings.Contains(o.Formatted, "log(") {
				t.Fatalf("want an exactly certified logarithm, got %s/%s: %s", o.Status, o.Semantics, o.Formatted)
			}
		})
	}
}

// The constructions prove nothing when they fail: neither an answer nor a verdict may appear.
func TestMixedAlgebraicPrefixDeclinesStayUndecided(t *testing.T) {
	for _, expr := range []string{
		"(x^2/sqrt(x^2+1)-1)/(x^3+exp(sqrt(x^2+1)))^(1/3)",
		"(x^2/sqrt(x^2+1)+2*log(x)-1)/sqrt(x^2+exp(sqrt(x^2+1)+log(x)^2))",
	} {
		o := mlcIntegrate(t, expr)
		if o.Status == polynomial.IntegrationStatusSuccess || o.Semantics == polynomial.IntegrationSemanticProvedNonElementary {
			t.Errorf("%s: want undecided, got %s/%s: %s", expr, o.Status, o.Semantics, o.Formatted)
		}
	}
}

// adjoinedTower builds Q(x)(s) with s² = r, then the logarithms of logs, then θ = exp(η).
func adjoinedTower(t *testing.T, r *polynomial.RationalFunc, logs map[string]*polynomial.RationalFunc, order []string,
	eta *polynomial.RationalFunc) (*AlgebraicExtension, *polynomial.DifferentialField) {
	t.Helper()
	field := polynomial.NewDifferentialField("x")
	if err := field.AddAlgebraicExtension(sfQuadraticExtension(r, "x", "s").MinimalPoly, "s"); err != nil {
		t.Fatal(err)
	}
	// Adjoined by hand: AddLogExtension and AddExpExtension reject the dependent generators that the
	// certificate must reject on its own.
	adjoin := func(kind polynomial.ExtensionType, name string, operand, deriv *polynomial.RationalFunc) {
		field.Extensions = append(field.Extensions, &polynomial.Extension{Var: name, Type: kind, Operand: operand, Deriv: deriv})
		field.DerivOp.VarDeriv[name] = deriv
	}
	for _, name := range order {
		adjoin(polynomial.ExtensionLog, name, logs[name], field.DerivOp.DerivRationalFunc(logs[name]).Div(logs[name]).Simplify())
	}
	adjoin(polynomial.ExtensionExp, "theta", eta, sfVar("theta").Mul(field.DerivOp.DerivRationalFunc(eta)).Simplify())
	x := sfVar("x")
	ext := sfQuadraticExtension(x.Mul(x).Add(sfVar("theta")), "theta", "y")
	if err := field.AddAlgebraicExtension(ext.MinimalPoly, ext.ExtVar); err != nil {
		t.Fatal(err)
	}
	return ext, field
}

func TestMixedAlgebraicPrefixNeedsIndependentMonomials(t *testing.T) {
	x, s, u, v := sfVar("x"), sfVar("s"), sfVar("u"), sfVar("v")
	r := x.Mul(x).Add(polynomial.NewRationalOne())
	for _, tc := range []struct {
		name     string
		radicand *polynomial.RationalFunc
		logs     map[string]*polynomial.RationalFunc
		order    []string
		eta      *polynomial.RationalFunc
		want     bool
	}{
		{"radical and logarithm", r, map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)), true},
		{"independent logarithms", r, map[string]*polynomial.RationalFunc{"u": x, "v": x.Add(s)}, []string{"u", "v"}, s.Add(u.Mul(v)), true},
		// log(s) = log(x²+1)/2 up to a constant, which only s² = x²+1 shows.
		{"dependent logarithms", r, map[string]*polynomial.RationalFunc{"u": s, "v": r}, []string{"u", "v"}, s.Add(u.Mul(u)), false},
		// (s+x)(s−x) = 1, so the two logarithms add up to a constant.
		{"logarithms of inverse units", r, map[string]*polynomial.RationalFunc{"u": s.Add(x), "v": s.Sub(x)}, []string{"u", "v"}, s.Add(u.Mul(u)), false},
		// exp(2u) = x² up to a constant factor: θ is algebraic over the prefix.
		{"exponential of a logarithm", r, map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, u.Add(u), false},
		// s² = x² is a product of two fields. On one of them s−x = 0.
		{"reducible radical", x.Mul(x), map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext, field := adjoinedTower(t, tc.radicand, tc.logs, tc.order, tc.eta)
			if _, _, ok := mixedAlgebraicPrefix(ext, field.DerivOp, field); ok != tc.want {
				t.Fatalf("certified = %v, want %v", ok, tc.want)
			}
		})
	}
}

func TestMixedAlgebraicPrefixRejectsBadInput(t *testing.T) {
	x, s, u, theta := sfVar("x"), sfVar("s"), sfVar("u"), sfVar("theta")
	r := x.Mul(x).Add(polynomial.NewRationalOne())
	ext, field := adjoinedTower(t, r, map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, s.Add(u.Mul(u)))
	g, g0 := x.Mul(x).Add(theta), x.Mul(x)
	D := field.DerivOp
	one := polynomial.NewRationalOne()
	if !mixedAlgebraicFibreDefined(ext, D, field, g, g0, []*polynomial.RationalFunc{one.Div(s.Sub(u))}) {
		t.Error("s−log(x) is a unit of the certified field")
	}
	for name, den := range map[string]*polynomial.RationalFunc{
		"zero modulo the relation": s.Mul(s).Sub(r),
		"undeclared parameter":     s.Sub(sfVar("a")),
	} {
		if mixedAlgebraicFibreDefined(ext, D, field, g, g0, []*polynomial.RationalFunc{one.Div(den)}) {
			t.Errorf("accepted a coefficient with denominator: %s", name)
		}
	}
	// A derivation that is not the one log(x) forces.
	field.DerivOp.VarDeriv["u"] = one
	if _, _, ok := mixedAlgebraicPrefix(ext, field.DerivOp, field); ok {
		t.Error("accepted D(log x) = 1")
	}
}

// 2·Ds/s − Dr/r = 0 for s² = r holds only by the relation of s. Over a certified prefix it reduces to
// zero. With u = log(r) and v = log(s) in the tower the generators are dependent as functions, and the
// relation must not be used: it would make 2v−u a constant that the formal ring takes for a new one.
func TestMixedReduceLowerNeedsTheCertificate(t *testing.T) {
	x, s, u := sfVar("x"), sfVar("s"), sfVar("u")
	r := x.Mul(x).Add(polynomial.NewRationalOne())
	for _, tc := range []struct {
		name      string
		logs      map[string]*polynomial.RationalFunc
		order     []string
		certified bool
	}{
		{"independent", map[string]*polynomial.RationalFunc{"u": x}, []string{"u"}, true},
		{"dependent", map[string]*polynomial.RationalFunc{"u": r, "v": s}, []string{"u", "v"}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ext, field := adjoinedTower(t, r, tc.logs, tc.order, s.Add(u.Mul(u)))
			two := polynomial.NewRationalFuncFromInt(2)
			e := two.Mul(x).Div(s.Mul(s)).Sub(two.Mul(x).Div(r)).Simplify()
			if e.IsZero() {
				t.Fatal("the test element must be zero only modulo the relation")
			}
			got, ok := mixedReduceLower(e, ext, field.DerivOp, field)
			if !ok {
				t.Fatal("declined")
			}
			if got.IsZero() != tc.certified {
				t.Errorf("reduced to zero = %v, want %v", got.IsZero(), tc.certified)
			}
		})
	}
}
