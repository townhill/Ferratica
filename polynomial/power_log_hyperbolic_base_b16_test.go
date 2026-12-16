package polynomial

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/parser"
)

// RUBI batch 16: cosh(x)^x*(log(cosh(x))+x*tanh(x)) printed Undecided while x^x*(log(x)+1) gave x^x.
// The builder left cosh(x) as an indeterminate with derivative 0 (the hyperbolic rewrite runs
// later), so log(cosh(x)) was classified as the CONSTANT clog1 and the power cosh(x)^x became
// exp(x*clog1) with D = t*clog1, dropping the x*tanh(x) term. buildLog now builds a log argument
// that mentions the variable through a hyperbolic call from the exp definitions
// (expandBaseVarHyperbolicCalls), so log(cosh(x)) is a logarithmic monomial of E = exp(x) with
// D = tanh(x) = (E^2-1)/(E^2+1).

// powerLogHyperbolicRows are integrands of the form u^v*(log(u)+v*u'/u) = D(u^v), with the
// antiderivative u^v. Each is checked through the public string API, so the whole pipeline (pre-exact
// routes, builder, exact core, formatter, verification) is covered.
var powerLogHyperbolicRows = []struct {
	integrand string
	expected  string
}{
	{"cosh(x)^x*(log(cosh(x))+x*tanh(x))", "cosh(x)^x"},
	{"cosh(2*x)^x*(log(cosh(2*x))+2*x*tanh(2*x))", "cosh(2*x)^x"},
	{"sinh(x)^x*(log(sinh(x))+x*coth(x))", "sinh(x)^x"},
	{"tanh(x)^x*(log(tanh(x))+x*(1-tanh(x)^2)/tanh(x))", "tanh(x)^x"},
	{"x^x*(log(x)+1)", "x^x"},
	{"sin(x)^x*(log(sin(x))+x*cot(x))", "sin(x)^x"},
}

func TestPowerWithHyperbolicBaseIntegratesB16(t *testing.T) {
	for _, row := range powerLogHyperbolicRows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateString(row.integrand, "x")
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("no answer for %q: %s", row.integrand, answer)
			}
			t.Logf("answer: %s", answer)
			if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
				t.Fatalf("answer for %q is not equivalent to %s\nanswer: %s", row.integrand, row.expected, answer)
			}
			if got := verifyRenderedAnswerNumeric(row.integrand, answer, "x"); got == renderedMismatch {
				t.Fatalf("numeric verifier refutes the answer for %q: %s", row.integrand, answer)
			}
			// Negative control: the verifier must reject a wrong copy of the answer.
			if got := verifyRenderedAnswerNumeric(row.integrand, "(11/10)*("+answer+")", "x"); got == renderedMatch {
				t.Fatalf("negative control: an 11/10 copy of the answer for %q is a Match", row.integrand)
			}
		})
	}
}

// The exact core, called on the builder's tower after the hyperbolic rewrite, finds the integral as
// the top exponential monomial itself: ∫ D(t3) dx = t3 with t3 = exp(x*log(cosh x)), the
// hyperexponential case of Bronstein Ch. 5 §5.9.
func TestPowerWithHyperbolicBaseCoreFindsTopMonomialB16(t *testing.T) {
	for _, src := range []string{
		"cosh(x)^x*(log(cosh(x))+x*tanh(x))",
		"x^x*(log(x)+1)",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			parsed, errs := parser.Parse(src)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			builder := NewFieldBuilderWithParams("x", nil)
			fNum, fDen, err := builder.BuildFraction(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			fNum, fDen, field := rewriteHyperbolicPhase(fNum, fDen, builder.Field, new(map[string]string), NoOpTracer{})
			res, err := Integrate(fNum, fDen, field)
			if err != nil || res == nil {
				t.Fatalf("integrate: res=%v err=%v", res, err)
			}
			top := field.GetTopVariable()
			if top == "" || field.Extensions[len(field.Extensions)-1].Type != ExtensionExp {
				t.Fatalf("top monomial %q is not exponential: %+v", top, field.Extensions)
			}
			if !res.IsElementary {
				t.Fatalf("core reports a non-elementary integral for %s", src)
			}
			if got := strings.TrimSpace(FormatIntegrationResult(res, top)); got != top {
				t.Fatalf("core result = %q, want the top monomial %q", got, top)
			}
		})
	}
}

// For a log whose argument mentions the variable through a hyperbolic call, the field gets a
// logarithmic extension with the right derivation, not a constant.
func TestBuilderLogOfHyperbolicIsLogarithmicMonomialB16(t *testing.T) {
	// wantDeriv is D(log u) written in the exp generator E = exp(x).
	oneRF := rationalOne
	cases := []struct {
		src       string
		wantDeriv func(e *RationalFunc) *RationalFunc
	}{
		{"log(cosh(x))", func(e *RationalFunc) *RationalFunc { // tanh x
			e2 := e.Mul(e)
			return e2.Sub(oneRF).Div(e2.Add(oneRF))
		}},
		{"log(sinh(x))", func(e *RationalFunc) *RationalFunc { // coth x
			e2 := e.Mul(e)
			return e2.Add(oneRF).Div(e2.Sub(oneRF))
		}},
		{"log(cosh(2*x))", func(e *RationalFunc) *RationalFunc { // 2 tanh 2x
			e4 := e.Mul(e).Mul(e).Mul(e)
			return e4.Sub(oneRF).Div(e4.Add(oneRF)).Mul(NewRationalConst(big.NewRat(2, 1)))
		}},
		{"log(sech(x))", func(e *RationalFunc) *RationalFunc { // -tanh x
			e2 := e.Mul(e)
			return e2.Sub(oneRF).Div(e2.Add(oneRF)).Neg()
		}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.src, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.src)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			builder := NewFieldBuilderWithParams("x", nil)
			rf, err := builder.Build(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			if len(builder.Field.DerivOp.ConstantVars) != 0 {
				t.Fatalf("log of a hyperbolic call minted constants %v", builder.Field.DerivOp.ConstantVars)
			}
			if IsConstantInField(rf, builder.Field) {
				t.Fatalf("%s was built as a constant: %s", tc.src, rf.String())
			}
			var expVar string
			var logExt *Extension
			for _, ext := range builder.Field.Extensions {
				switch ext.Type {
				case ExtensionExp:
					if expVar == "" {
						expVar = ext.Var
					}
				case ExtensionLog:
					logExt = ext
				}
			}
			if expVar == "" || logExt == nil {
				t.Fatalf("want an exp generator and a log extension, got %+v", builder.Field.Extensions)
			}
			if logExt.Deriv == nil || logExt.Deriv.IsZero() {
				t.Fatalf("log extension %s has derivative %v", logExt.Var, logExt.Deriv)
			}
			// D(log u) = Du/u for the actual operand.
			du := builder.Field.DerivOp.DerivRationalFunc(logExt.Operand)
			if !IsZeroInField(logExt.Deriv.Sub(du.Div(logExt.Operand)).Simplify(), builder.Field) {
				t.Fatalf("D(%s) = %s differs from Du/u = %s", logExt.Var, logExt.Deriv.String(), du.Div(logExt.Operand).String())
			}
			// And that value is the derivative of log(hyperbolic) written in E.
			want := tc.wantDeriv(NewRationalFunc(NewPolyVar(expVar), polyOne))
			if !IsZeroInField(logExt.Deriv.Sub(want).Simplify(), builder.Field) {
				t.Fatalf("D(%s) = %s, want %s", logExt.Var, logExt.Deriv.String(), want.String())
			}
		})
	}
}

// The rewrite must stay confined to arguments that depend on the variable: log(cosh(a)) for a free
// parameter a is a constant, and log(cosh(x)) next to a parameter still makes a log extension.
func TestBuilderLogOfParameterHyperbolicStaysConstantB16(t *testing.T) {
	parsed, errs := parser.Parse("log(cosh(a))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	builder := NewFieldBuilderWithParams("x", []string{"a"})
	rf, err := builder.Build(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	if !IsConstantInField(rf, builder.Field) {
		t.Fatalf("log(cosh(a)) must be constant in x, got %s", rf.String())
	}
	for _, ext := range builder.Field.Extensions {
		if ext.Type == ExtensionLog || ext.Type == ExtensionExp {
			t.Fatalf("log(cosh(a)) adjoined %s of type %v", ext.Var, ext.Type)
		}
	}
}

// None of exp(x*log(cosh(x))) = cosh(x)^x, log(cosh(x)), x*log(cosh(x)), log(x*cosh(x)) has an
// elementary antiderivative (log(cosh x) alone integrates to a dilogarithm). On the real tower the
// exact core returns "not elementary" in milliseconds; before the fix their constant tower made
// the verdict meaningless (log(cosh x) was the constant clog1). The core must neither error nor
// claim an antiderivative.
func TestHyperbolicLogTowerCoreDeclinesB16(t *testing.T) {
	for _, src := range []string{
		"exp(x*log(cosh(x)))",
		"cosh(x)^x",
		"log(cosh(x))",
		"x*log(cosh(x))",
		"log(x*cosh(x))",
		"log(1+tanh(x))",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			parsed, errs := parser.Parse(src)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			builder := NewFieldBuilderWithParams("x", nil)
			fNum, fDen, err := builder.BuildFraction(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			fNum, fDen, field := rewriteHyperbolicPhase(fNum, fDen, builder.Field, new(map[string]string), NoOpTracer{})
			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				t.Fatalf("integrate: %v", err)
			}
			if res != nil && res.IsElementary {
				t.Fatalf("core claims an elementary antiderivative of %s: %s", src, FormatIntegrationResult(res, field.GetTopVariable()))
			}
		})
	}
}

// Through the public string API the same integrands end without error and without a wrong answer:
// either no answer, or one that the numeric verifier confirms. cosh(x)^x is quick; the others spend
// 10-60 s in routes that run before and after the core (they did so before the fix too), so they
// run only under BL_SLOW_TESTS=1.
func TestPowerWithHyperbolicBaseStringAPIDeclinesB16(t *testing.T) {
	rows := []struct {
		src  string
		slow bool
	}{
		{"cosh(x)^x", false},
		{"exp(x*log(cosh(x)))", true},
		{"log(cosh(x))", true},
		{"x*log(cosh(x))", true},
		{"log(x*cosh(x))", true},
	}
	for _, row := range rows {
		row := row
		t.Run(row.src, func(t *testing.T) {
			if row.slow && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("set BL_SLOW_TESTS=1: 10-60 s of string-pipeline routes")
			}
			answer, err := IntegrateString(row.src, "x")
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				return
			}
			if got := verifyRenderedAnswerNumeric(row.src, answer, "x"); got != renderedMatch {
				t.Fatalf("answer %q for %q is not a verified antiderivative (verdict %v)", answer, row.src, got)
			}
		})
	}
}
