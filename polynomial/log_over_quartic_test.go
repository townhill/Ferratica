package polynomial

import (
	"fmt"
	"strings"
	"testing"

	"ferratica/ast"
)

func TestHearn256LogOverQuarticBinomialAnswers(t *testing.T) {
	for _, expr := range []string{"log(x)/(2+x^4)", "(1+x^3)*log(x)/(2+x^4)"} {
		res, err := IntegrateStringWithParams(expr, "x", nil)
		if err != nil {
			t.Fatalf("%q: %v", expr, err)
		}
		if !verifyHypergeometricAnswerByComplexAD(expr, res, "x").Certifies() {
			t.Fatalf("%q: answer not certified: %s", expr, res)
		}
		if ok, why := lpRealAxisAccept(expr, res, "x"); !ok {
			t.Errorf("%q: real axis check: %s", expr, why)
		}
		if verifyHypergeometricAnswerByComplexAD(expr, "(11/10)*("+res+")", "x").Certifies() {
			t.Errorf("%q: tampered answer certified", expr)
		}
	}
}

// Differentiate the printed dilogarithms on their analytic branches, and compare
// rational coefficients of logarithms in Q(i,r)(x), r^4=-a. Distinct log
// arguments stay distinct; no product or quotient law for logs is needed.
func quarticLogDerivativeZero(t *testing.T, expr, answer string, a int) bool {
	t.Helper()
	parse := func(s string) ast.Expr {
		e, err := parseStandaloneExpr(s)
		if err != nil {
			t.Fatal(err)
		}
		return e
	}
	derivative := computeDerivative(parse(answer), "x")
	if derivative == "" {
		t.Fatal("could not differentiate " + answer)
	}
	diff := ast.NewSub(parse(derivative), parse(expr))
	field := NewDifferentialField("x")
	atoms := map[string]*RationalFunc{}
	relation := fmt.Sprintf("r^4+%d", a)
	if a == 1 {
		// The principal fourth root of -1 squares to i.
		relation = "r^2-j"
	}
	for _, root := range []struct{ text, name, relation string }{
		{"sqrt(-1)", "j", "j^2+1"},
		{fmt.Sprintf("(-%d)^(1/4)", a), "r", relation},
	} {
		if err := field.AddAlgebraicConstant(mustParseRational(t, root.relation).Num, root.name, 0); err != nil {
			t.Fatal(err)
		}
		atoms[formatExpr(parse(root.text))] = NewRationalFunc(NewPolyVar(root.name), polyOne)
	}
	tower := newConstantTower(field)
	logs := map[string]*RationalFunc{}
	for _, call := range collectNonSqrtCalls(diff) {
		key := formatExpr(call)
		if atoms[key] != nil {
			continue
		}
		if len(call.Args) != 1 || !strings.EqualFold(call.Callee.Name, "log") {
			t.Fatalf("unexpected derivative atom %s", key)
		}
		arg, ok := buildKXRationalNode(call.Args[0], "x", nil, atoms, nil)
		if !ok {
			t.Fatalf("unrepresented log argument %s", key)
		}
		arg, ok = tower.normalize(arg)
		if !ok {
			t.Fatalf("could not reduce argument %s", key)
		}
		k := arg.String()
		if logs[k] == nil {
			logs[k] = NewRationalFunc(NewPolyVar(fmt.Sprintf("L%d", len(logs))), polyOne)
		}
		atoms[key] = logs[k]
	}
	residual, ok := buildKXRationalNode(diff, "x", nil, atoms, nil)
	if !ok {
		t.Fatalf("could not read differentiated result %s", formatExpr(diff))
	}
	residual, ok = tower.normalize(residual)
	if !ok {
		t.Fatal("could not reduce differential")
	}
	return residual.IsZero()
}

func BenchmarkLogQuarticPostCore(b *testing.B) {
	for b.Loop() {
		out, err := IntegrateExpr("(1+x^3)*log(x)/(2+x^4)", "x", nil)
		if err != nil || out == nil || out.Status != IntegrationStatusSuccess {
			b.Fatalf("integration failed: %v, %v", out, err)
		}
	}
}

// Exercise the exact remainder that the recursive by-parts route used to pass
// to Phase 4. Adding D(V log x) to its negative gives V' log x, so a
// negative here matters only if the coefficient solver actually decided it.
func quarticCofactor(t testing.TB) string {
	t.Helper()
	v, ok := integrateStringWithStructuralWork("(1+x^3)/(2+x^4)", "x", newIntegrationRouteWork())
	if !ok {
		t.Fatal("could not integrate the rational cofactor")
	}
	return v
}

func TestPrimitiveObstructionForQuarticRemainder(t *testing.T) {
	v := quarticCofactor(t)
	for _, tc := range []struct {
		expr       string
		obstructed bool
	}{
		{"(" + v + ")/x", true},
		{"(1+x^3)*log(x)/(2+x^4)", true},
		// The leading coefficient of log(x) below is a logarithmic
		// derivative in the base field: its primitive is log(x)^2/2.
		{"log(x)/x", false},
	} {
		core, err := integrateExprExactCore(tc.expr, "x", DefaultIntegrateOptions(), nil)
		if err != nil || core == nil || core.Result == nil {
			t.Fatalf("exact core for %q: %v", tc.expr, err)
		}
		if core.Result.hasPrimitiveLimitedIntegrationObstruction() != tc.obstructed {
			t.Fatalf("%q: unexpected obstruction %v", tc.expr, core.Result.NonElementaryCertificate)
		}
		if !tc.obstructed && !core.Result.IsElementary {
			t.Fatalf("lost elementary primitive for %q", tc.expr)
		}
	}
}

func BenchmarkLogQuarticByPartsRemainder(b *testing.B) {
	expr := "(" + quarticCofactor(b) + ")/x"
	for b.Loop() {
		opts := DefaultIntegrateOptions()
		opts.nestedWork = true
		out, err := IntegrateExpr(expr, "x", opts)
		if err != nil || out == nil || !out.ExactResult.hasPrimitiveLimitedIntegrationObstruction() {
			b.Fatalf("missing coefficient obstruction: %v, %v", out, err)
		}
	}
}
