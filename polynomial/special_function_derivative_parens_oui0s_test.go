package polynomial

import (
	"math"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Ferratica-oui0s: the special-function rules of computeDerivative glued the text of
// their arguments into larger expressions. astToString is precedence-blind and the rules did not
// group a compound argument that became a factor, base or denominator, so
//
//	D Hypergeometric2F1((1+sqrt(2))/2, (1-sqrt(2))/2, 1/2, x)
//
// carried the coefficient "(1 + sqrt(2)/2*1 - sqrt(2)/2/(1/2))" instead of a*b/c (DLMF 15.5.1).
// The tests below pin the mathematics, not the text: a derivative must evaluate to the intended
// formula whatever shape its arguments take.

func oui0sParse(t *testing.T, s string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(s)
	if len(errs) > 0 || e == nil {
		t.Fatalf("parse %q failed: %v", s, errs)
	}
	return e
}

// ---------------------------------------------------------------------------------------------
// Gauss 2F1 and Appell F1, against the independent real-parameter evaluators.
// ---------------------------------------------------------------------------------------------

func TestHypergeometric2F1DerivativeGroupsParameters_oui0s(t *testing.T) {
	sq2 := math.Sqrt2
	type tc struct {
		name    string
		expr    string
		params  map[string]float64
		a, b, c float64
		// z(x) and z'(x); nil means z = x.
		z func(x float64) (float64, float64)
	}
	twoXSq := func(x float64) (float64, float64) { return 2 * x * x, 4 * x }
	cases := []tc{
		{name: "irrational sums and differences", expr: "Hypergeometric2F1((1+sqrt(2))/2, (1-sqrt(2))/2, 1/2, x)",
			a: (1 + sq2) / 2, b: (1 - sq2) / 2, c: 0.5},
		{name: "sum a, difference b", expr: "Hypergeometric2F1(p+q, r-s, c, x)",
			params: map[string]float64{"p": 0.3, "q": 0.45, "r": 1.1, "s": 0.35, "c": 2.3}, a: 0.75, b: 0.75, c: 2.3},
		{name: "negated a and b, c = a-1", expr: "Hypergeometric2F1(-a, -b, a-1, x)",
			params: map[string]float64{"a": 2.5, "b": 1.3}, a: -2.5, b: -1.3, c: 1.5},
		{name: "c = a-1 with plain a and b", expr: "Hypergeometric2F1(a, b, a-1, x)",
			params: map[string]float64{"a": 2.5, "b": 1.3}, a: 2.5, b: 1.3, c: 1.5},
		{name: "c a difference", expr: "Hypergeometric2F1(a, b, p-q, x)",
			params: map[string]float64{"a": 0.6, "b": 1.7, "p": 3.2, "q": 0.45}, a: 0.6, b: 1.7, c: 2.75},
		{name: "quotient a, sum c", expr: "Hypergeometric2F1(a/b, b, (a+b)/2, x)",
			params: map[string]float64{"a": 0.9, "b": 1.4}, a: 0.9 / 1.4, b: 1.4, c: 1.15},
		{name: "products and powers", expr: "Hypergeometric2F1(a*b, b^2, a*b+1, x)",
			params: map[string]float64{"a": 0.4, "b": 1.5}, a: 0.6, b: 2.25, c: 1.6},
		{name: "rational literals", expr: "Hypergeometric2F1(1/2, 1/3, 5/6, x)",
			a: 0.5, b: 1.0 / 3, c: 5.0 / 6},
		{name: "negative literals", expr: "Hypergeometric2F1(-1/2, -3/2, 7/2, x)",
			a: -0.5, b: -1.5, c: 3.5},
		{name: "chain rule through z = 2*x^2", expr: "Hypergeometric2F1(p+q, r-s, c, 2*x^2)",
			params: map[string]float64{"p": 0.3, "q": 0.45, "r": 1.1, "s": 0.35, "c": 2.3}, a: 0.75, b: 0.75, c: 2.3, z: twoXSq},
		{name: "compound parameters and chain rule", expr: "Hypergeometric2F1(-(p+q), (1-sqrt(2))/2, p-q+2, 2*x^2)",
			params: map[string]float64{"p": 0.3, "q": 0.45}, a: -0.75, b: (1 - sq2) / 2, c: 1.85, z: twoXSq},
	}
	for _, tt := range cases {
		t.Run(tt.name, func(t *testing.T) {
			d := computeDerivative(oui0sParse(t, tt.expr), "x")
			if d == "" {
				t.Fatalf("no derivative for %s", tt.expr)
			}
			de := oui0sParse(t, d)
			for _, x := range []float64{0.3, -0.25, 0.4} {
				z, dz := x, 1.0
				if tt.z != nil {
					z, dz = tt.z(x)
				}
				// Independent oracle: (a*b/c) F(a+1,b+1;c+1;z) z' with F the principal-branch
				// cmplxHyp2F1 (DLMF 15.2.1, 15.5.1).
				F, _, ok := cmplxHyp2F1(tt.a+1, tt.b+1, tt.c+1, complex(z, 0))
				if !ok {
					t.Fatalf("oracle declined F(%v,%v;%v;%v)", tt.a+1, tt.b+1, tt.c+1, z)
				}
				want := complex(tt.a*tt.b/tt.c*dz, 0) * F
				env := map[string]complex128{"x": complex(x, 0)}
				for k, v := range tt.params {
					env[k] = complex(v, 0)
				}
				got, err := cdEval(de, "x", env)
				if err != nil {
					t.Fatalf("derivative %q did not evaluate at x=%v: %v", d, x, err)
				}
				if r := relDiff(got.v, want); r > 1e-11 {
					t.Errorf("x=%v: derivative text %q evaluates to %v, want (a*b/c)*F(a+1,b+1;c+1;z)*z' = %v (rel %.3g)", x, d, got.v, want, r)
				}
			}
		})
	}
}

// The shape for atomic parameters is unchanged: only compound parameters are grouped.
func TestHypergeometric2F1DerivativeAtomicShape_oui0s(t *testing.T) {
	got := computeDerivative(oui0sParse(t, "Hypergeometric2F1(a,b,c,x)"), "x")
	if want := "(a*b/c)*Hypergeometric2F1(a+1,b+1,c+1,x)"; got != want {
		t.Errorf("atomic parameters: got %q, want %q", got, want)
	}
}

func TestAppellF1DerivativeGroupsParameters_oui0s(t *testing.T) {
	sq2 := math.Sqrt2
	type tc struct {
		name       string
		expr       string
		params     map[string]float64
		al, be, bp float64
		// X(x), X'(x), Y(x), Y'(x)
		xy func(x float64) (X, dX, Y, dY float64)
	}
	lin := func(x float64) (float64, float64, float64, float64) { return 0.3 * x, 0.3, -0.2 * x * x, -0.4 * x }
	cases := []tc{
		{name: "sum alpha, negated beta, difference beta'", expr: "AppellF1(p+q, -a, r-s, p+q+1, 0.3*x, -0.2*x^2)",
			params: map[string]float64{"p": 0.3, "q": 0.45, "a": 0.4, "r": 1.1, "s": 0.35}, al: 0.75, be: -0.4, bp: 0.75, xy: lin},
		{name: "irrational parameters", expr: "AppellF1((1+sqrt(2))/2, (1-sqrt(2))/2, 2/3, (1+sqrt(2))/2+1, 0.3*x, -0.2*x^2)",
			al: (1 + sq2) / 2, be: (1 - sq2) / 2, bp: 2.0 / 3, xy: lin},
		{name: "quotient and product parameters", expr: "AppellF1(a/b, a*b, b-a, a/b+1, 0.3*x, -0.2*x^2)",
			params: map[string]float64{"a": 0.9, "b": 1.4}, al: 0.9 / 1.4, be: 1.26, bp: 0.5, xy: lin},
		{name: "rational literals", expr: "AppellF1(1/3, -1/3, 2, 4/3, 0.3*x, -0.2*x^2)",
			al: 1.0 / 3, be: -1.0 / 3, bp: 2, xy: lin},
	}
	for _, tt := range cases {
		t.Run(tt.name, func(t *testing.T) {
			d := computeDerivative(oui0sParse(t, tt.expr), "x")
			if d == "" {
				t.Fatalf("no derivative for %s", tt.expr)
			}
			de := oui0sParse(t, d)
			for _, x := range []float64{0.3, -0.25, 0.4} {
				X, dX, Y, dY := tt.xy(x)
				// Independent oracle: the termwise-differentiated series of NIST 16.13.1
				// (cmplxAppellF1Grad) with the chain rule applied by hand.
				_, fx, fy, ok := cmplxAppellF1Grad(tt.al, tt.be, tt.bp, complex(X, 0), complex(Y, 0))
				if !ok {
					t.Fatalf("oracle declined at X=%v Y=%v", X, Y)
				}
				want := fx*complex(dX, 0) + fy*complex(dY, 0)
				env := map[string]complex128{"x": complex(x, 0)}
				for k, v := range tt.params {
					env[k] = complex(v, 0)
				}
				got, err := cdEval(de, "x", env)
				if err != nil {
					t.Fatalf("derivative %q did not evaluate at x=%v: %v", d, x, err)
				}
				if r := relDiff(got.v, want); r > 1e-11 {
					t.Errorf("x=%v: derivative text %q evaluates to %v, want %v (rel %.3g)", x, d, got.v, want, r)
				}
			}
		})
	}
}

// ---------------------------------------------------------------------------------------------
// Single-argument special functions: the square of a compound argument.
// ---------------------------------------------------------------------------------------------

// erf(2*x) used to differentiate to 2/sqrt(pi)*exp(-2*x^2)*2 and erf(x^3) to exp(-x^3^2): the
// square u^2 of the argument was grouped by scanning the text for a top-level + or -.
func TestSingleArgumentSpecialDerivativeGroupsSquare_oui0s(t *testing.T) {
	exprs := []string{
		"erf(2*x)", "erf(x^3)", "erf(x/3)", "erf(a*x)", "erf(-x)",
		"erfc(2*x)", "erfc(x^3)", "erfi(2*x)", "erfi(x^3)", "erfi(a*x+1)",
		"fresnels(2*x)", "fresnelc(x^3)", "fresnels(a*x)",
		"arcsin(x/3)", "arcsin(x^2/4)", "arccos(x/3)", "arctan(2*x)", "arctan(x^2)", "arctan(x/a)",
		"arctanh(x/3)", "arctanh(x^2/4)",
	}
	pts := []complex128{complex(0.4, 0.3), complex(-0.5, 0.35), complex(0.3, -0.4)}
	for _, s := range exprs {
		fe := oui0sParse(t, s)
		d := computeDerivative(fe, "x")
		if d == "" {
			t.Errorf("%s: no derivative", s)
			continue
		}
		de := oui0sParse(t, d)
		for _, x := range pts {
			env := map[string]complex128{"x": x, "a": complex(1.7, 0)}
			want, err := cdEval(fe, "x", env)
			if err != nil {
				t.Fatalf("%s at %v: %v", s, x, err)
			}
			got, err := cdEval(de, "x", env)
			if err != nil {
				t.Fatalf("%s: derivative %q did not evaluate at %v: %v", s, d, x, err)
			}
			if r := relDiff(got.v, want.d); r > 1e-10 {
				t.Errorf("%s at x=%v: derivative %q gives %v, AD gives %v (rel %.3g)", s, x, d, got.v, want.d, r)
			}
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Rules without a numeric evaluator: compare the derivative text with the intended formula,
// written fully parenthesised, over a skeleton in which every special function is an opaque but
// deterministic function of its arguments. A misplaced or missing parenthesis changes the
// arithmetic skeleton and so the value.
// ---------------------------------------------------------------------------------------------

func oui0sOpaque(name string, args []float64) float64 {
	h := 0.0
	for _, c := range strings.ToLower(name) {
		h = math.Mod(h*31+float64(c), 997)
	}
	s := h / 97
	for i, a := range args {
		s += float64(i+1) * a * 0.61
	}
	return 1.5 + math.Sin(s)
}

func oui0sEval(e ast.Expr, env map[string]float64) (float64, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		f, _ := n.Value.Float64()
		return f, nil
	case *ast.Symbol:
		if n.Name == "pi" {
			return math.Pi, nil
		}
		v, ok := env[n.Name]
		if !ok {
			return 0, &oui0sError{"unbound symbol " + n.Name}
		}
		return v, nil
	case *ast.UnaryExpr:
		v, err := oui0sEval(n.Expr, env)
		if n.Op == ast.UnaryMinus {
			return -v, err
		}
		return v, err
	case *ast.BinaryExpr:
		l, err := oui0sEval(n.Left, env)
		if err != nil {
			return 0, err
		}
		r, err := oui0sEval(n.Right, env)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l + r, nil
		case ast.BinarySub:
			return l - r, nil
		case ast.BinaryMul:
			return l * r, nil
		case ast.BinaryDiv:
			return l / r, nil
		default:
			return math.Pow(l, r), nil
		}
	case *ast.CallExpr:
		args := make([]float64, len(n.Args))
		for i, a := range n.Args {
			v, err := oui0sEval(a, env)
			if err != nil {
				return 0, err
			}
			args[i] = v
		}
		switch strings.ToLower(n.Callee.Name) {
		case "sqrt":
			return math.Sqrt(args[0]), nil
		case "sin":
			return math.Sin(args[0]), nil
		case "cos":
			return math.Cos(args[0]), nil
		case "exp":
			return math.Exp(args[0]), nil
		}
		return oui0sOpaque(n.Callee.Name, args), nil
	}
	return 0, &oui0sError{"unsupported node"}
}

type oui0sError struct{ msg string }

func (e *oui0sError) Error() string { return e.msg }

func TestSpecialFunctionDerivativeRulesGroupCompoundArguments_oui0s(t *testing.T) {
	const sigma = "(sqrt(pi)*Gamma(nu+3/2))"
	cases := []struct{ name, expr, want string }{
		// Struve family: the term (z/2)^nu has z as a factor.
		{"StruveH(nu, x+1)", "StruveH(nu, x+1)", "(StruveH(nu-1,x+1)-StruveH(nu+1,x+1)+((x+1)/2)^nu/" + sigma + ")/2"},
		{"StruveH(nu, 2*x+1)", "StruveH(nu, 2*x+1)", "2*((StruveH(nu-1,2*x+1)-StruveH(nu+1,2*x+1)+((2*x+1)/2)^nu/" + sigma + ")/2)"},
		{"StruveK(nu, x+1)", "StruveK(nu, x+1)", "(StruveH(nu-1,x+1)-StruveH(nu+1,x+1)+((x+1)/2)^nu/" + sigma + "-BesselY(nu-1,x+1)+BesselY(nu+1,x+1))/2"},
		{"StruveL(nu, x+1)", "StruveL(nu, x+1)", "(ModifiedStruveL(nu-1,x+1)+ModifiedStruveL(nu+1,x+1)+((x+1)/2)^nu/" + sigma + ")/2"},
		{"StruveM(nu, x+1)", "StruveM(nu, x+1)", "(ModifiedStruveL(nu-1,x+1)+ModifiedStruveL(nu+1,x+1)+((x+1)/2)^nu/" + sigma + "-BesselI(nu-1,x+1)-BesselI(nu+1,x+1))/2"},
		// astToString dropped the precedence of a product: (x+1)*x printed as "x + 1*x".
		{"GammaInc(a, (x+1)*x)", "GammaInc(a, (x+1)*x)", "(2*x+1)*(-((x+1)*x)^(a-1)*exp(-((x+1)*x)))"},
		// Capital Gamma(a, z) is the upper incomplete function, small gamma(a, z) the lower (NIST 8.8.13, 8.8.14).
		{"Gamma(a, (x+1)*x)", "Gamma(a, (x+1)*x)", "(2*x+1)*(-((x+1)*x)^(a-1)*exp(-((x+1)*x)))"},
		{"gamma(a, (x+1)*x)", "gamma(a, (x+1)*x)", "(2*x+1)*(((x+1)*x)^(a-1)*exp(-((x+1)*x)))"},
		{"BetaInc(a, b, (x+1)/2)", "BetaInc(a, b, (x+1)/2)", "(1/2)*(((x+1)/2)^(a-1)*(1-((x+1)/2))^(b-1))"},
		{"Beta(p+q, x+1)", "Beta(p+q, x+1)", "Beta(p+q,x+1)*(digamma(x+1)-digamma((p+q)+(x+1)))"},
		{"PolyLog(s, 2*x)", "PolyLog(s, 2*x)", "2*(PolyLog(s-1,2*x)/(2*x))"},
		{"HurwitzZeta(s, x+1)", "HurwitzZeta(s, x+1)", "-(s)*HurwitzZeta(s+1,x+1)"},
		{"ExpIntegralE(nu, x+1)", "ExpIntegralE(nu, x+1)", "-ExpIntegralE(nu-1,x+1)"},
		{"ParabolicCylinderU(nu, 2*x)", "ParabolicCylinderU(nu, 2*x)", "2*(-(2*x)/2*ParabolicCylinderU(nu,2*x)-(nu+1/2)*ParabolicCylinderU(nu+1,2*x))"},

		// Elliptic integrals and Jacobi functions: k is a base, a factor and a denominator.
		{"EllipticK(x+1)", "EllipticK(x+1)", "(EllipticE(x+1)-(1-(x+1)^2)*EllipticK(x+1))/((x+1)*(1-(x+1)^2))"},
		{"EllipticK(2*x)", "EllipticK(2*x)", "2*((EllipticE(2*x)-(1-(2*x)^2)*EllipticK(2*x))/((2*x)*(1-(2*x)^2)))"},
		{"EllipticE(x+1)", "EllipticE(x+1)", "(EllipticE(x+1)-EllipticK(x+1))/(x+1)"},
		{"EllipticE(x, p+q)", "EllipticE(x, p+q)", "sqrt(1-(p+q)^2*sin(x)^2)"},
		{"EllipticF(x, p+q)", "EllipticF(x, p+q)", "1/sqrt(1-(p+q)^2*sin(x)^2)"},
		{"EllipticPi(x, p+q, r-s)", "EllipticPi(x, p+q, r-s)", "1/((1-(p+q)^2*sin(x)^2)*sqrt(1-(r-s)^2*sin(x)^2))"},
		{"JacobiDN(x, p+q)", "JacobiDN(x, p+q)", "-(p+q)^2*JacobiSN(x,p+q)*JacobiCN(x,p+q)"},
		{"JacobiDN(x, -p)", "JacobiDN(x, -p)", "-(-p)^2*JacobiSN(x,-p)*JacobiCN(x,-p)"},

		// Orthogonal polynomials: x is a factor and a base in the Chebyshev U and Legendre rules.
		{"ChebyshevU(n, x+1)", "ChebyshevU(n, x+1)", "((n+1)*ChebyshevT(n+1,x+1)-(x+1)*ChebyshevU(n,x+1))/((x+1)^2-1)"},
		{"ChebyshevU(n, 2*x+1)", "ChebyshevU(n, 2*x+1)", "2*(((n+1)*ChebyshevT(n+1,2*x+1)-(2*x+1)*ChebyshevU(n,2*x+1))/((2*x+1)^2-1))"},
		{"LegendreP(n, x+1)", "LegendreP(n, x+1)", "n*(LegendreP(n-1,x+1)-(x+1)*LegendreP(n,x+1))/(1-(x+1)^2)"},
		{"LegendreP(n, 2*x+1)", "LegendreP(n, 2*x+1)", "2*(n*(LegendreP(n-1,2*x+1)-(2*x+1)*LegendreP(n,2*x+1))/(1-(2*x+1)^2))"},
		{"ChebyshevT(n, 2*x+1)", "ChebyshevT(n, 2*x+1)", "2*(n*ChebyshevU(n-1,2*x+1))"},
		{"HermiteH(n, 2*x+1)", "HermiteH(n, 2*x+1)", "2*(2*n*HermiteH(n-1,2*x+1))"},
		{"JacobiP(n, p-q, r-s, x)", "JacobiP(n, p-q, r-s, x)", "(1/2)*(n+(p-q)+(r-s)+1)*JacobiP(n-1,(p-q)+1,(r-s)+1,x)"},
		{"JacobiP(n, -p, -q, x)", "JacobiP(n, -p, -q, x)", "(1/2)*(n+(-p)+(-q)+1)*JacobiP(n-1,(-p)+1,(-q)+1,x)"},
		{"GegenbauerC(n, p-q, x)", "GegenbauerC(n, p-q, x)", "2*(p-q)*GegenbauerC(n-1,(p-q)+1,x)"},
		{"LaguerreL(n, p-q, x)", "LaguerreL(n, p-q, x)", "-LaguerreL(n-1,(p-q)+1,x)"},

		// PolyGamma: a two-argument call as the argument printed as "" under astToString.
		{"PolyGamma(m, 2*x+1)", "PolyGamma(m, 2*x+1)", "2*PolyGamma(m+1,2*x+1)"},
		{"PolyGamma(1, ChebyshevT(3, x))", "PolyGamma(1, ChebyshevT(3, x))", "(3*ChebyshevU(2,x))*PolyGamma(2,ChebyshevT(3,x))"},
	}
	params := map[string]float64{"p": 0.3, "q": 0.45, "r": 1.1, "s": 0.35, "a": 1.3, "b": 2.1, "n": 3, "m": 2, "nu": 0.7}
	for _, tt := range cases {
		t.Run(tt.name, func(t *testing.T) {
			d := computeDerivative(oui0sParse(t, tt.expr), "x")
			if d == "" {
				t.Fatalf("no derivative for %s", tt.expr)
			}
			de, errs := parser.Parse(d)
			if len(errs) > 0 || de == nil {
				t.Fatalf("derivative text %q does not parse: %v", d, errs)
			}
			we := oui0sParse(t, tt.want)
			for _, x := range []float64{0.3, 0.55} {
				env := map[string]float64{"x": x}
				for k, v := range params {
					env[k] = v
				}
				got, err := oui0sEval(de, env)
				if err != nil {
					t.Fatalf("derivative text %q: %v", d, err)
				}
				want, err := oui0sEval(we, env)
				if err != nil {
					t.Fatalf("expected text %q: %v", tt.want, err)
				}
				if math.IsNaN(want) || math.IsInf(want, 0) {
					t.Fatalf("expected text %q is not finite at x=%v", tt.want, x)
				}
				// A NaN or infinite value must fail: every comparison with NaN is false.
				if math.IsNaN(got) || math.IsInf(got, 0) || math.Abs(got-want) > 1e-9*math.Max(1, math.Abs(want)) {
					t.Errorf("x=%v: derivative text %q evaluates to %v, want %v (from %q)", x, d, got, want, tt.want)
				}
			}
		})
	}
}

// ---------------------------------------------------------------------------------------------
// The two renderers, as properties of the AST.
// ---------------------------------------------------------------------------------------------

// derivArgText must parse back to the tree it was printed from, and derivOperandText must be a
// single operand under *, / and ^ whatever the tree is.
func TestDerivTextRenderersRoundTrip_oui0s(t *testing.T) {
	exprs := []string{
		"a", "3", "-3", "1/2", "-1/2", "-a", "a+b", "a-b", "a-(b-c)", "a/(b*c)", "a/b/c", "(a+b)*c", "a*(b+c)",
		"a^b", "(a+b)^c", "a^(b+c)", "(-a)^2", "-(a+b)", "-a-b", "(1+sqrt(2))/2", "(1-sqrt(2))/2",
		"Hypergeometric2F1(a, b, c, x)", "f(a, b)", "sqrt(2)", "x^(1/2)", "(1/2)^x", "2^(-x)",
		"1+2*i", "(1+2*i)*a", "a/(1+2*i)",
	}
	for _, s := range exprs {
		e := oui0sParse(t, s)
		arg := derivArgText(e)
		back, errs := parser.Parse(arg)
		if len(errs) > 0 || back == nil {
			t.Errorf("%q: derivArgText %q does not parse: %v", s, arg, errs)
			continue
		}
		if ast.Format(back) != ast.Format(e) {
			t.Errorf("%q: derivArgText %q reparses as %s, want %s", s, arg, ast.Format(back), ast.Format(e))
		}
		op := derivOperandText(e)
		for _, probe := range []struct {
			text  string
			build func(x ast.Expr) ast.Expr
		}{
			{"2*" + op, func(x ast.Expr) ast.Expr { return ast.NewMul(oui0sParse(t, "2"), x) }},
			{op + "*2", func(x ast.Expr) ast.Expr { return ast.NewMul(x, oui0sParse(t, "2")) }},
			{"2/" + op, func(x ast.Expr) ast.Expr { return ast.NewDiv(oui0sParse(t, "2"), x) }},
			{op + "/2", func(x ast.Expr) ast.Expr { return ast.NewDiv(x, oui0sParse(t, "2")) }},
			{op + "^2", func(x ast.Expr) ast.Expr { return ast.NewPower(x, oui0sParse(t, "2")) }},
			{"-" + op, func(x ast.Expr) ast.Expr { return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: x} }},
		} {
			got, errs := parser.Parse(probe.text)
			if len(errs) > 0 || got == nil {
				t.Errorf("%q: operand context %q does not parse: %v", s, probe.text, errs)
				continue
			}
			want := probe.build(e)
			if ast.Format(got) != ast.Format(want) {
				t.Errorf("%q: operand context %q parses as %s, want %s", s, probe.text, ast.Format(got), ast.Format(want))
			}
		}
	}
}
