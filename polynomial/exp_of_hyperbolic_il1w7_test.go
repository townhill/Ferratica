package polynomial

import (
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-il1w7: IntegrateExpr("exp(n*cosh(x))*x", params [n]) reached the exact core,
// whose rational-base-case returned success with (1/2)*exp(n*cosh(x))*x^2. buildSymbolicHyperbolic
// leaves cosh(k*x) as an indeterminate with derivative 0 (RewriteHyperbolicToExponential replaces it
// later), and buildExp's constancy test read the operand n*cosh(x) as a constant, so exp(n*cosh(x))
// became the constant symbol cexp1, which the later rewrite never repairs. Only the final refutation
// veto withheld the answer. The same held for exp(2*cosh(x)), exp(n*sinh(x)), exp(cosh(x)),
// exp(x+cosh(x)) (split into exp(x) times a constant) and 2^cosh(x) = exp(cosh(x)*log(2)).
//
// buildExp now builds such an operand from the exp definitions (expandBaseVarHyperbolicCalls), so
// with E = exp(x) the operand b lies in k = Q(params)(x)(E) and exp(b) is an exponential monomial
// over k, Dt/t = Db (Bronstein, Symbolic Integration I, Def. 5.1.3, printed p.133; Thm 5.1.2, p.130).

// il1w7EPow returns E^k as a rational function in the generator named ev (k may be negative).
func il1w7EPow(ev string, k int) *RationalFunc {
	if k >= 0 {
		return NewRationalFunc(newPolyVarExp(ev, k), polyOne)
	}
	return NewRationalFunc(polyOne, newPolyVarExp(ev, -k))
}

func il1w7Const(num, den int64) *RationalFunc {
	return NewRationalConst(big.NewRat(num, den))
}

// TestBuilderExpOfHyperbolicIsExponentialMonomialIl1w7 checks the builder: exp of an operand that
// mentions x through a hyperbolic call is a non-constant element t with D(t)/t = D(operand), the
// derivative of the operand written in E = exp(x), and no exp constant is minted for it.
func TestBuilderExpOfHyperbolicIsExponentialMonomialIl1w7(t *testing.T) {
	n := NewRationalFunc(NewPolyVar("n"), polyOne)
	cases := []struct {
		src    string
		params []string
		// du is D(operand) written in E = exp(x); the generator is named ev.
		du func(ev string) *RationalFunc
	}{
		{"exp(n*cosh(x))", []string{"n"}, func(ev string) *RationalFunc { // n*sinh(x)
			return n.Mul(il1w7EPow(ev, 1).Sub(il1w7EPow(ev, -1))).Mul(il1w7Const(1, 2))
		}},
		{"exp(n*sinh(x))", []string{"n"}, func(ev string) *RationalFunc { // n*cosh(x)
			return n.Mul(il1w7EPow(ev, 1).Add(il1w7EPow(ev, -1))).Mul(il1w7Const(1, 2))
		}},
		{"exp(2*cosh(x))", nil, func(ev string) *RationalFunc { // 2*sinh(x)
			return il1w7EPow(ev, 1).Sub(il1w7EPow(ev, -1))
		}},
		{"exp(cosh(x))", nil, func(ev string) *RationalFunc { // sinh(x)
			return il1w7EPow(ev, 1).Sub(il1w7EPow(ev, -1)).Mul(il1w7Const(1, 2))
		}},
		{"exp(n*cosh(2*x))", []string{"n"}, func(ev string) *RationalFunc { // 2*n*sinh(2*x)
			return n.Mul(il1w7EPow(ev, 2).Sub(il1w7EPow(ev, -2)))
		}},
		{"exp(n*tanh(x))", []string{"n"}, func(ev string) *RationalFunc { // n*sech(x)^2 = 4nE^2/(E^2+1)^2
			den := il1w7EPow(ev, 2).Add(rationalOne)
			return n.Mul(il1w7EPow(ev, 2)).Mul(il1w7Const(4, 1)).Div(den.Mul(den))
		}},
		{"exp(x+cosh(x))", nil, func(ev string) *RationalFunc { // 1 + sinh(x)
			return rationalOne.Add(il1w7EPow(ev, 1).Sub(il1w7EPow(ev, -1)).Mul(il1w7Const(1, 2)))
		}},
		{"exp(x*cosh(x))", nil, func(ev string) *RationalFunc { // cosh(x) + x*sinh(x)
			x := NewRationalFunc(NewPolyVar("x"), polyOne)
			cosh := il1w7EPow(ev, 1).Add(il1w7EPow(ev, -1)).Mul(il1w7Const(1, 2))
			sinh := il1w7EPow(ev, 1).Sub(il1w7EPow(ev, -1)).Mul(il1w7Const(1, 2))
			return cosh.Add(x.Mul(sinh))
		}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.src, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.src)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			builder := NewFieldBuilderWithParams("x", tc.params)
			rf, err := builder.Build(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			field := builder.Field
			if IsConstantInField(rf, field) {
				t.Fatalf("%s was built as a constant: %s", tc.src, builder.FormatWithSubstitution(rf.String()))
			}
			isParam := map[string]bool{}
			for _, p := range tc.params {
				isParam[p] = true
			}
			for name := range field.DerivOp.ConstantVars {
				if !isParam[name] {
					t.Fatalf("%s minted the constant %s (%v)", tc.src, name, builder.VarToExpr[name])
				}
			}
			ev := ""
			for _, ext := range field.Extensions {
				if ext.Type == ExtensionExp && ext.Operand != nil && ext.Operand.String() == "x" {
					ev = ext.Var
				}
			}
			if ev == "" {
				t.Fatalf("%s: no generator E = exp(x) in %+v", tc.src, field.Extensions)
			}
			// D(exp(b))/exp(b) = Db for the true operand b (Def. 5.1.3).
			logDeriv := field.DerivOp.DerivRationalFunc(rf).Div(rf)
			want := tc.du(ev)
			if !IsZeroInField(logDeriv.Sub(want).Simplify(), field) {
				t.Fatalf("D(t)/t = %s, want %s", logDeriv.String(), want.String())
			}
		})
	}
}

// The expansion stays confined to operands that depend on the variable: exp(n*cosh(a)) for free
// parameters is a constant and adjoins no extension.
func TestBuilderExpOfParameterHyperbolicStaysConstantIl1w7(t *testing.T) {
	parsed, errs := parser.Parse("exp(n*cosh(a))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	builder := NewFieldBuilderWithParams("x", []string{"n", "a"})
	rf, err := builder.Build(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	if !IsConstantInField(rf, builder.Field) {
		t.Fatalf("exp(n*cosh(a)) must be constant in x, got %s", rf.String())
	}
	for _, ext := range builder.Field.Extensions {
		if ext.Type == ExtensionExp || ext.Type == ExtensionLog {
			t.Fatalf("exp(n*cosh(a)) adjoined %s of type %v", ext.Var, ext.Type)
		}
	}
}

// The generator keeps the operand as written for display, so answers read exp(n*sinh(x)) rather than
// exp(((exp(2*x) - 1)*n)/(2*exp(x))).
func TestBuilderExpOfHyperbolicDisplaysWrittenOperandIl1w7(t *testing.T) {
	for _, tc := range []struct{ src, want string }{
		{"exp(n*sinh(x))", "exp(n*sinh(x))"},
		{"exp(n*cosh(2+3*x))", "exp(n*cosh(2 + 3*x))"},
		{"exp(2*cosh(x))", "(exp(cosh(x)))^2"},
	} {
		parsed, errs := parser.Parse(tc.src)
		if len(errs) > 0 {
			t.Fatalf("parse: %v", errs)
		}
		builder := NewFieldBuilderWithParams("x", []string{"n"})
		rf, err := builder.Build(parsed)
		if err != nil {
			t.Fatalf("%s: build: %v", tc.src, err)
		}
		if got := builder.FormatWithSubstitution(rf.String()); got != tc.want {
			t.Errorf("%s displays as %q, want %q", tc.src, got, tc.want)
		}
	}
}

// il1w7NonElementaryRows have no elementary antiderivative. Each is f*exp(u) with f, u' in
// k = Q(params)(x)(E), E = exp(x), and by Liouville's theorem in the hyperexponential case
// (Bronstein Ch. 5 §5.9) it is elementary only if y' + u'y = f has a solution y in k:
//   - u = c*cosh(x) or c*sinh(x), f = x (or x*E for u = x+cosh(x), x^2 for cosh(2x)): u' has E-degree
//     +1 and -1 at the two ends, so the highest term of y' + u'y is (c/2)*y_b*E^(b+1) and the lowest
//     -(c/2)*y_a*E^(a-1); matching f forces a > b, impossible.
//   - f = tanh(x) with u = n*cosh(x), or coth(x) with u = n*sinh(x): f has a simple normal pole
//     (E^2+1, resp. E^2-1) where u' is regular, and a pole of y of order m gives y' a pole of order
//     m+1, never 1. These are Ei(n*cosh(x)) and Ei(n*sinh(x)).
var il1w7NonElementaryRows = []struct {
	integrand string
	params    []string
}{
	{"exp(n*cosh(x))*x", []string{"n"}},
	{"exp(2*cosh(x))*x", nil},
	{"exp(n*sinh(x))*x", []string{"n"}},
	{"exp(cosh(x))*x", nil},
	{"exp(n*cosh(x))*tanh(x)", []string{"n"}},
	{"exp(n*sinh(x))*coth(x)", []string{"n"}},
	{"exp(x+cosh(x))*x", nil},
	{"2^cosh(x)*x", nil},
	{"exp(n*cosh(2*x))*x^2", []string{"n"}},
}

// The exact core, called on the builder's tower after the hyperbolic rewrite, must not claim an
// elementary antiderivative of any of them. Before the fix it returned x^2*cexp1/2 for the first.
func TestExpOfHyperbolicCoreClaimsNoAntiderivativeIl1w7(t *testing.T) {
	for _, row := range il1w7NonElementaryRows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(row.integrand)
			if len(errs) > 0 {
				t.Fatalf("parse: %v", errs)
			}
			builder := NewFieldBuilderWithParams("x", row.params)
			fNum, fDen, err := builder.BuildFraction(parsed)
			if err != nil {
				t.Fatalf("build: %v", err)
			}
			fNum, fDen, field := rewriteHyperbolicPhase(fNum, fDen, builder.Field, new(map[string]string), NoOpTracer{})
			if len(field.Extensions) == 0 {
				t.Fatalf("%s was built over Q(x) with no extension: %s / %s", row.integrand, fNum.String(), fDen.String())
			}
			res, err := Integrate(fNum, fDen, field)
			if err != nil {
				return // a decline is acceptable; a claimed antiderivative is not
			}
			if res != nil && res.IsElementary {
				t.Fatalf("core claims an elementary antiderivative of %s: %s", row.integrand,
					builder.FormatWithSubstitution(FormatIntegrationResult(res, field.GetTopVariable())))
			}
		})
	}
}

// Through the public API no row ends in a success that is not certified: either no answer, or a
// (special-function) answer the complex-AD certificate confirms.
func TestExpOfHyperbolicPublicAPINoWrongSuccessIl1w7(t *testing.T) {
	for _, row := range il1w7NonElementaryRows {
		row := row
		t.Run(row.integrand, func(t *testing.T) {
			opts := DefaultIntegrateOptions()
			opts.Params = row.params
			out, err := IntegrateExpr(row.integrand, "x", opts)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if out.Status != IntegrationStatusSuccess {
				return
			}
			if ver := verifyHypergeometricAnswerByComplexAD(row.integrand, out.Formatted, "x"); !ver.Certifies() {
				t.Fatalf("success for %s with an uncertified answer %s (%s)", row.integrand, out.Formatted, ver.Details)
			}
			if semantics := out.Semantics; semantics == IntegrationSemanticProvedElementary {
				t.Fatalf("%s has no elementary antiderivative, yet the outcome is %v: %s", row.integrand, semantics, out.Formatted)
			}
		})
	}
}

// Elementary variations: each answer is certified against the integrand by complex AD, an 11/10 copy
// of it is not, and the display keeps the written exp operand.
func TestExpOfHyperbolicElementaryEndToEndIl1w7(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		want      string
	}{
		{"exp(n*sinh(x))*cosh(x)", []string{"n"}, "exp(n*sinh(x))"},
		{"exp(n*cosh(x))*sinh(x)*cosh(x)", []string{"n"}, "exp(n*cosh(x))"},
		{"exp(n*cosh(2*x))*sinh(2*x)", []string{"n"}, "cosh(2*x)"},
		{"exp(cosh(x))*(1+x*sinh(x))", nil, "exp(cosh(x))"},
		{"2^cosh(x)*sinh(x)", nil, "cosh(x)"},
		{"exp(x+cosh(x))*(1+sinh(x))", nil, "cosh(x)"},
		{"exp(n*cosh(a))*x", []string{"n", "a"}, "cosh(a)"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			answer, err := IntegrateStringWithParams(tc.integrand, "x", tc.params)
			if err != nil {
				t.Fatalf("error: %v", err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("no answer for %s: %s", tc.integrand, answer)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, answer, "x"); !ver.Certifies() {
				t.Fatalf("answer for %s not certified: %s (%s)", tc.integrand, answer, ver.Details)
			}
			if ver := verifyHypergeometricAnswerByComplexAD(tc.integrand, "(11/10)*("+answer+")", "x"); ver.Certifies() {
				t.Fatalf("negative control: an 11/10 copy of the answer for %s is certified", tc.integrand)
			}
			if !strings.Contains(answer, tc.want) {
				t.Errorf("answer for %s is %s, which lacks %s", tc.integrand, answer, tc.want)
			}
		})
	}
}
