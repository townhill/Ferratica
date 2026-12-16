package polynomial

import (
	"errors"
	"math/big"
	"regexp"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// Tests for Ferratica-klwpd: integrands in k(tan) with sqrt(-1) in k.
//
// THE DEFECT. IntegrateHypertangent (Bronstein 5.10, printed p.172) requires sqrt(-1) NOT in k and
// returns errHypertangentImaginaryConstant otherwise. That error propagated out of the dispatcher
// in Integrate and aborted the whole integration, so every integrand of the form
//
//	R(x, tan(c+d*x)) with i in the constant field        (e.g. a+i*a*tan(c+d*x))
//
// failed with "IntegrateHypertangent: precondition sqrt(-1) not in k is violated".
//
// THE SOURCE. Bronstein, Symbolic Integration I, section 5.10, printed p.166 (repo image
// Bronstein/Images/Chapter 5/page_182.png): "Note first that if the polynomial X^2+1 factors over
// k, then sqrt(-1) in k, so k(t) = k(theta) where theta = (sqrt(-1) - t)/(sqrt(-1) + t) is a
// hyperexponential monomial over k. Hence we can use the algorithm for integrating elements of
// hyperexponential extensions in this case." The dispatcher now does exactly that
// (integrateHypertangentOverImaginaryUnit).
//
// WHAT THESE TESTS CHECK. For every row: no error; not a non-elementary verdict; not a root-sum
// (the 7fec degenerate shape); and the answer differentiates back to the integrand under COMPLEX
// arithmetic. verifyAntiderivativeNumericVerdict abstains on i-containing integrands, so a real
// sample gate would certify nothing here. radicalSumComplexFDVerifies does not know symbolic
// parameters, so the parameters are bound to rationals (two independent bindings, one of each
// sign pattern) on both the integrand and the answer before it is called. A tamper control (the
// answer scaled by 11/10) must be REFUTED by the same checker, so a vacuous checker cannot pass.

type klwpdRow struct {
	expr   string
	params []string
	// rubi is the reference antiderivative from the RUBI corpus, or "" when none was given. It is
	// checked against the integrand with the same complex checker (it must pass, which validates
	// the checker on the parametric rows), and RubiResultEquivalent is logged for information.
	rubi string
}

var klwpdRows = []klwpdRow{
	{"a+i*a*tan(c+d*x)", []string{"a", "c", "d"}, "a*x-i*a*log(cos(c+d*x))/d"},
	{"sin(x)*(1+i*tan(x))", nil, ""},
	{"(c+d*x)/(a+i*a*tan(e+f*x))", []string{"a", "c", "d", "e", "f"},
		"-1/4*i*d*x/(a*f)+1/4*(c+d*x)^2/(a*d)+1/4*d/(f^2*(a+i*a*tan(e+f*x)))+1/2*i*(c+d*x)/(f*(a+i*a*tan(e+f*x)))"},
	{"(c+d*x)^2/(a+i*a*tan(e+f*x))", []string{"a", "c", "d", "e", "f"}, ""},
	{"(c+d*x)/(a+i*a*tan(e+f*x))^2", []string{"a", "c", "d", "e", "f"}, ""},
	{"sec(c+d*x)^2*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, "-1/2*i*(a+i*a*tan(c+d*x))^2/(a*d)"},
	{"sec(c+d*x)^4*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, ""},
	{"cos(c+d*x)^2*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, ""},
	{"cos(c+d*x)^3*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, ""},
	{"sec(c+d*x)*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, "a*atanh(sin(c+d*x))/d+i*a*sec(c+d*x)/d"},
	{"sec(c+d*x)^3*(a+i*a*tan(c+d*x))", []string{"a", "c", "d"}, ""},
	{"x/(1+i*tan(x))", nil, ""},
	{"tan(x)^2*(1+i*tan(x))", nil, ""},
}

// klwpdBindings are the numeric values given to the declared parameters. "e" is deliberately NOT
// bound: in this repository the symbol e is Euler's number in every evaluator, the integrand and the
// answer read it the same way, and any value of an opaque constant e is as good as Euler's number.
var klwpdBindings = []map[string]string{
	{"a": "3/2", "c": "2/5", "d": "7/10", "f": "4/5"},
	{"a": "-5/7", "c": "-1/3", "d": "11/10", "f": "-9/10"},
}

func klwpdBind(t *testing.T, src string, binding map[string]string) ast.Expr {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 || e == nil {
		t.Fatalf("could not parse %q: %v", src, errs)
	}
	for name, val := range binding {
		lit, lerrs := parser.Parse("(" + val + ")")
		if len(lerrs) > 0 || lit == nil {
			t.Fatalf("could not parse binding %s=%s", name, val)
		}
		e = substituteSymbolAST(e, name, lit)
	}
	return e
}

// klwpdComplexVerifies reports whether d/dx(answer) = integrand under complex arithmetic at every
// binding (radicalSumComplexFDVerifies requires every evaluated point to match and at least one to
// evaluate; the parameter-free rows use the single empty binding).
func klwpdComplexVerifies(t *testing.T, integrand, answer string, params []string) bool {
	t.Helper()
	bindings := klwpdBindings
	if len(params) == 0 {
		bindings = []map[string]string{{}}
	}
	for _, b := range bindings {
		if !radicalSumComplexFDVerifies(klwpdBind(t, answer, b), klwpdBind(t, integrand, b)) {
			return false
		}
	}
	return true
}

func TestHypertangentImaginaryUnitViaHyperexponentialMonomial(t *testing.T) {
	for _, row := range klwpdRows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			start := time.Now()
			var got string
			var err error
			if len(row.params) == 0 {
				got, err = IntegrateString(row.expr, "x")
			} else {
				got, err = IntegrateStringWithParams(row.expr, "x", row.params)
			}
			elapsed := time.Since(start)
			t.Logf("TIMING %.2fs  %s  ->  %s", elapsed.Seconds(), row.expr, got)
			if err != nil {
				t.Fatalf("%s is elementary and must integrate, got error: %v", row.expr, err)
			}
			if strings.TrimSpace(got) == "" || isNonElementaryOutputString(got) {
				t.Fatalf("%s is elementary and must integrate, got %q", row.expr, got)
			}
			if strings.Contains(got, "Σ_{") || strings.Contains(got, "Sum_{") {
				t.Fatalf("%s returned a root-sum, the degenerate shape of Ferratica-7fec: %q", row.expr, got)
			}
			if !klwpdComplexVerifies(t, row.expr, got, row.params) {
				t.Fatalf("%s: answer %q does not differentiate back to the integrand (complex AD)", row.expr, got)
			}
			// TAMPER CONTROL: the same checker must refute a scaled copy, otherwise "verifies"
			// above would be vacuous.
			if klwpdComplexVerifies(t, row.expr, "(11/10)*("+got+")", row.params) {
				t.Fatalf("%s: the checker accepted 11/10 times the answer, so it is not discriminating", row.expr)
			}
			if row.rubi != "" {
				if !klwpdComplexVerifies(t, row.expr, row.rubi, row.params) {
					t.Fatalf("%s: the RUBI reference %q failed the checker itself, so the checker is wrong", row.expr, row.rubi)
				}
				t.Logf("RubiResultEquivalent(%s) = %v", row.expr, RubiResultEquivalent(row.expr, "x", got, row.rubi))
			}
		})
	}
}

// klwpdTanField builds Q(i)(x)(t), t = tan(x), by hand: D(t) = (1+t^2)*D(x) = 1+t^2, so
// alpha = Dt/(t^2+1) = 1, and the constant field carries i (x^2+1). FieldBuilder is bypassed on
// purpose: IntegrateString answers integrands containing i through the pre-core AST rewrite
// tryIntegrateImaginaryTangentViaExponential (integrate_imaginary_tangent.go) before any tower is
// built, so only a direct call of Integrate on a hand-built field is guaranteed to reach the
// MonomialTypeHypertangent case, i.e. the new change of monomial.
func klwpdTanField() *DifferentialField {
	df := NewDifferentialField("x")
	tSquaredPlusOne := NewRationalFunc(NewPolyVar("t").Mul(NewPolyVar("t")).Add(polyOne), polyOne)
	df.Extensions = append(df.Extensions, &Extension{
		Var:     "t",
		Type:    ExtensionTan,
		Operand: NewRationalFunc(NewPolyVar("x"), polyOne),
		Deriv:   tSquaredPlusOne,
	})
	df.DerivOp.VarDeriv["t"] = tSquaredPlusOne
	df.ConstField = &ConstantFieldSpec{
		AlgebraicConstants: []*AlgebraicNumber{CreateImaginaryUnit("i")},
		ConstVar:           "i",
	}
	return df
}

// klwpdTracer records tracer steps so a test can assert which route actually ran.
type klwpdTracer struct{ steps []string }

func (c *klwpdTracer) AddStep(title, description, formula string) {
	c.steps = append(c.steps, title+"|"+description+"|"+formula)
}
func (c *klwpdTracer) PushSection(title string)   {}
func (c *klwpdTracer) PopSection()                {}
func (c *klwpdTracer) SetIntegrationVar(v string) {}
func (c *klwpdTracer) GetIntegrationVar() string  { return "x" }
func (c *klwpdTracer) Progress(message string)    {}

func (c *klwpdTracer) saw(substr string) bool {
	for _, s := range c.steps {
		if strings.Contains(s, substr) {
			return true
		}
	}
	return false
}

// klwpdTanFieldOver is klwpdTanField with t = tan(operand): D(t) = (1+t^2)*D(operand), so
// alpha = D(operand), which may be a rational constant or contain i.
func klwpdTanFieldOver(operand *RationalFunc) *DifferentialField {
	df := klwpdTanField()
	df.ConstField = &ConstantFieldSpec{
		AlgebraicConstants: []*AlgebraicNumber{CreateImaginaryUnit("i")},
		ConstVar:           "i",
	}
	dOperand := df.DerivOp.DerivRationalFunc(operand)
	tSquaredPlusOne := NewRationalFunc(NewPolyVar("t").Mul(NewPolyVar("t")).Add(polyOne), polyOne)
	deriv := tSquaredPlusOne.Mul(dOperand)
	df.Extensions[0].Operand = operand
	df.Extensions[0].Deriv = deriv
	df.DerivOp.VarDeriv["t"] = deriv
	return df
}

func klwpdIConst() *PolyOverField {
	return NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("i"), polyOne))
}

// TestImaginaryUnitTangentChangeOfMonomialThroughDispatcher exercises the dispatcher case directly
// (Integrate on a hand-built field, see klwpdTanField) for integrands in Q(i)(x)(tan x), and checks
// the mapped-back antiderivative three independent ways:
//
//  1. exact differentiation in the ORIGINAL field modulo i^2+1 (VerifyIntegrationResult must
//     certify), with a tamper control: a scaled copy must NOT certify;
//  2. the dispatcher actually took the new route (the result is elementary and has no error), which
//     before the fix was errHypertangentImaginaryConstant;
//  3. complex AD of the formatted answer with t = tan(x) against the integrand.
func TestImaginaryUnitTangentChangeOfMonomialThroughDispatcher(t *testing.T) {
	tVar := NewPolyOverFieldVar("t")
	one := NewPolyOverFieldConst(rationalOne)
	iC := klwpdIConst()
	for _, tc := range []struct {
		name     string
		num, den *PolyOverField
		integand string // the same integrand as text, t = tan(x)
	}{
		{"1/(t-i)", one, tVar.Sub(iC), "1/(tan(x)-i)"},
		{"1/(t+i)", one, tVar.Add(iC), "1/(tan(x)+i)"},
		{"1/(t-i)^2", one, tVar.Sub(iC).Mul(tVar.Sub(iC)), "1/(tan(x)-i)^2"},
		{"t/(t-i)", tVar, tVar.Sub(iC), "tan(x)/(tan(x)-i)"},
		{"1/(1+i*t)", one, one.Add(iC.Mul(tVar)), "1/(1+i*tan(x))"},
		{"t^2*(1+i*t)", tVar.Mul(tVar).Mul(one.Add(iC.Mul(tVar))), one, "tan(x)^2*(1+i*tan(x))"},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			field := klwpdTanField()
			start := time.Now()
			tracer := &klwpdTracer{}
			res, err := Integrate(tc.num, tc.den, field, tracer)
			t.Logf("TIMING %.2fs Integrate(%s)", time.Since(start).Seconds(), tc.name)
			if err != nil {
				t.Fatalf("Integrate must route sqrt(-1) in k to the hyperexponential change of monomial, got error: %v", err)
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("%s is elementary, got %+v", tc.name, res)
			}
			// (2) the new route ran (and certified its own mapped-back candidate).
			if !tracer.saw("Mapped-back antiderivative certified") {
				t.Fatalf("the change-of-monomial route did not run; steps: %v", tracer.steps)
			}
			// (1) exact check in the original field, plus tamper control.
			if vr := VerifyIntegrationResult(res, tc.num, tc.den, field, nil); !vr.Certifies() {
				t.Fatalf("exact differentiation did not certify the answer: %+v", vr)
			}
			tampered := *res
			tampered.RationalPartNum = res.RationalPartNum.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(11, 10))))
			tampered.LogParts = nil
			if len(res.LogParts) > 0 {
				for _, lp := range res.LogParts {
					lp2 := lp
					if lp.CoeffPoly != nil {
						lp2.CoeffPoly = lp.CoeffPoly.Mul(NewPolyOverFieldConst(NewRationalConst(big.NewRat(11, 10))))
					}
					tampered.LogParts = append(tampered.LogParts, lp2)
				}
			}
			if vr := VerifyIntegrationResult(&tampered, tc.num, tc.den, field, nil); vr.Certifies() {
				t.Fatalf("the exact check certified 11/10 times the answer, so it is not discriminating")
			}
			// (3) complex AD of the printed answer, t = tan(x).
			printed := FormatIntegrationResult(res, "t")
			ansAST, perrs := parser.Parse(printed)
			if len(perrs) > 0 || ansAST == nil {
				t.Fatalf("could not parse the printed answer %q: %v", printed, perrs)
			}
			tanAST, _ := parser.Parse("tan(x)")
			ansAST = substituteSymbolAST(ansAST, "t", tanAST)
			integrandAST, _ := parser.Parse(tc.integand)
			if !radicalSumComplexFDVerifies(ansAST, integrandAST) {
				t.Fatalf("printed answer %q does not differentiate back to %s", printed, tc.integand)
			}
			t.Logf("%s -> %s", tc.name, printed)
		})
	}
}

// TestImaginaryUnitTangentUndecidedIsNotNonElementary: an integrand over Q(i)(x)(tan x) with no
// elementary antiderivative, x*tan(x), must NEVER be reported as proved non-elementary by this
// route. The hyperexponential integrator's IsElementary=false carries no certified reason, so the
// route's contract (declining is not a proof) is the undecided encoding: IsElementary=false with no
// NonElementaryPart and no NonElementaryReason, or an error. It is also checked against the
// regression the change must not introduce: the old errHypertangentImaginaryConstant.
func TestImaginaryUnitTangentUndecidedIsNotNonElementary(t *testing.T) {
	field := klwpdTanField()
	xTimesT := NewPolyOverFieldVar("t").Mul(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	tracer := &klwpdTracer{}
	res, err := Integrate(xTimesT, NewPolyOverFieldConst(rationalOne), field, tracer)
	if !tracer.saw("Imaginary-Unit Tangent") {
		t.Fatalf("the change-of-monomial route did not run; steps: %v", tracer.steps)
	}
	if err != nil {
		if errors.Is(err, errHypertangentImaginaryConstant) {
			t.Fatalf("the dispatcher still aborts with the precondition error: %v", err)
		}
		t.Logf("x*tan(x) over Q(i): the hyperexponential integrator returned an error (a decline): %v", err)
		return
	}
	if res == nil {
		t.Fatal("nil result without error")
	}
	t.Logf("x*tan(x) over Q(i): IsElementary=%v NonElementaryReason=%q (undecided encoding)", res.IsElementary, res.NonElementaryReason)
	if res.IsElementary {
		// Acceptable only if the answer is genuinely verified, which x*tan(x) never is.
		t.Fatalf("x*tan(x) has no elementary antiderivative, but the route returned an elementary result: %+v", res)
	}
	if res.NonElementaryPart != nil || res.NonElementaryReason != "" {
		t.Fatalf("the route must not claim a proof of non-elementarity (no certified reason exists), got part=%v reason=%q",
			res.NonElementaryPart, res.NonElementaryReason)
	}
}

// TestImaginaryUnitGuardRemainsForDirectCallers: IntegrateHypertangent itself keeps declining with
// the typed precondition error (Bronstein p.172), because its last step presupposes t^2+1
// irreducible. Only the dispatcher routes around it.
func TestImaginaryUnitGuardRemainsForDirectCallers(t *testing.T) {
	field := klwpdTanField()
	_, err := IntegrateHypertangent(NewPolyOverFieldConst(rationalOne),
		NewPolyOverFieldVar("t").Sub(klwpdIConst()), field, "t")
	if !errors.Is(err, errHypertangentImaginaryConstant) {
		t.Fatalf("direct IntegrateHypertangent over Q(i) must keep its typed precondition error, got %v", err)
	}
}

// TestImaginaryUnitTangentMonomialMapIsADerivationIsomorphism checks the identity the whole route
// rests on, in the engine's own arithmetic and independently of the integrator:
//
//	theta = (i-t)/(i+t),  D theta = 2i*alpha*theta  when  D t = alpha*(t^2+1).
//
// For t = tan(x) (alpha = 1): the derivative of (i-t)/(i+t), computed with the field derivation and
// reduced modulo i^2+1, must equal 2i*theta.
func TestImaginaryUnitTangentMonomialMapIsADerivationIsomorphism(t *testing.T) {
	field := klwpdTanField()
	iRF := NewRationalFunc(NewPolyVar("i"), polyOne)
	tRF := NewRationalFunc(NewPolyVar("t"), polyOne)
	theta := iRF.Sub(tRF).Div(iRF.Add(tRF))
	dTheta := field.DerivOp.DerivRationalFunc(theta)
	want := NewRationalFuncFromInt(2).Mul(iRF).Mul(theta)
	diff, err := ReduceRationalFuncModuloField(dTheta.Sub(want), field)
	if err != nil {
		t.Fatalf("reduction failed: %v", err)
	}
	if !diff.Simplify().IsZero() {
		t.Fatalf("D((i-t)/(i+t)) != 2i*(i-t)/(i+t) modulo i^2+1; difference %s", diff.Simplify())
	}
	// Inverse map t = i(1-theta)/(1+theta) composed with theta(t) is the identity mod i^2+1.
	inv := iRF.Mul(rationalOne.Sub(theta)).Div(rationalOne.Add(theta))
	back, err := ReduceRationalFuncModuloField(inv.Sub(tRF), field)
	if err != nil {
		t.Fatalf("reduction failed: %v", err)
	}
	if !back.Simplify().IsZero() {
		t.Fatalf("i(1-theta)/(1+theta) != t modulo i^2+1; difference %s", back.Simplify())
	}
}

// TestImaginaryUnitTangentRootSumLogPartsMapBack covers the log-part mapping with RootSum
// coefficients: a residue polynomial of degree 2 whose ArgPoly depends on z, with a trace S != 0
// (so the compensating -n*S*log(t+i) term is non-trivial) and with S = 0 / a linear residue
// polynomial. The exact check in the original field (VerifyIntegrationResult) already runs inside
// the route; here the printed answer is ALSO checked by the independent branch-aware numeric
// root-sum verifier (verifyRenderedAnswerNumeric) with t = tan(x), and the 11/10-scaled copy must
// be a Mismatch, so a vacuous verifier cannot pass.
func TestImaginaryUnitTangentRootSumLogPartsMapBack(t *testing.T) {
	tVar := NewPolyOverFieldVar("t")
	one := NewPolyOverFieldConst(rationalOne)
	two := NewPolyOverFieldConst(NewRationalFuncFromInt(2))
	iC := klwpdIConst()
	t2 := tVar.Mul(tVar)
	tToken := regexp.MustCompile(`\bt\b`)
	for _, tc := range []struct {
		name, text string
		num, den   *PolyOverField
		wantSigma  bool // the answer must contain a RootSum (otherwise this case tests nothing new)
	}{
		{"1/((t-i)(t^2+2)) quadratic residue polynomial with trace 1", "1/((tan(x)-i)*(tan(x)^2+2))", one, tVar.Sub(iC).Mul(t2.Add(two)), true},
		{"1/(t^2+t+i) residue polynomial with nonzero trace", "1/(tan(x)^2+tan(x)+i)", one, t2.Add(tVar).Add(iC), true},
		{"1/(t^2+i*t+2) linear residue polynomials", "1/(tan(x)^2+i*tan(x)+2)", one, t2.Add(iC.Mul(tVar)).Add(two), false},
		{"t^2/(t+2+i) shifted linear residue polynomial", "tan(x)^2/(tan(x)+2+i)", t2, tVar.Add(two).Add(iC), false},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			field := klwpdTanField()
			tracer := &klwpdTracer{}
			res, err := Integrate(tc.num, tc.den, field, tracer)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("expected an elementary answer, got res=%+v err=%v", res, err)
			}
			if !tracer.saw("Mapped-back antiderivative certified") {
				t.Fatalf("the change-of-monomial route did not run; steps: %v", tracer.steps)
			}
			if vr := VerifyIntegrationResult(res, tc.num, tc.den, field, nil); !vr.Certifies() {
				t.Fatalf("exact differentiation did not certify the answer: %+v", vr)
			}
			printed := FormatIntegrationResult(res, "t")
			if tc.wantSigma && !strings.Contains(printed, "Σ_{") {
				t.Fatalf("expected a RootSum in %q", printed)
			}
			answer := tToken.ReplaceAllString(printed, "tan(x)")
			if v := verifyRenderedAnswerNumeric(tc.text, answer, "x"); v != renderedMatch {
				t.Fatalf("independent numeric verifier: %v for %q", v, answer)
			}
			if v := verifyRenderedAnswerNumeric(tc.text, "(11/10)*("+answer+")", "x"); v != renderedMismatch {
				t.Fatalf("tamper control: the verifier returned %v for 11/10 times the answer", v)
			}
		})
	}
}

// TestImaginaryUnitTangentAlphaVariants: the change of monomial must use alpha = Dt/(t^2+1) of the
// actual tangent, not alpha = 1. eta = D(theta)/theta = 2i*alpha; for t = tan(i*x), alpha = i and
// eta = 2i^2 = -2 only after reduction modulo i^2+1 (an unreduced eta would be read as a polynomial
// in i). Each case is checked exactly in the original field and by complex AD of the printed
// answer with t = tan(operand).
func TestImaginaryUnitTangentAlphaVariants(t *testing.T) {
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	iRF := NewRationalFunc(NewPolyVar("i"), polyOne)
	tVar := NewPolyOverFieldVar("t")
	one := NewPolyOverFieldConst(rationalOne)
	iC := klwpdIConst()
	for _, tc := range []struct {
		name     string
		operand  *RationalFunc
		text     string // the operand as text
		num, den *PolyOverField
		integand string // template with TAN for tan(operand)
	}{
		{"alpha=2", x.Mul(NewRationalFuncFromInt(2)), "2*x", one, tVar.Sub(iC), "1/(TAN-i)"},
		{"alpha=1/3", x.Div(NewRationalFuncFromInt(3)), "x/3", one, tVar.Sub(iC).Mul(tVar.Sub(iC)), "1/(TAN-i)^2"},
		{"alpha=i", iRF.Mul(x), "i*x", one, one.Add(iC.Mul(tVar)), "1/(1+i*TAN)"},
		{"alpha=-i", iRF.Neg().Mul(x), "-i*x", tVar, tVar.Add(iC), "TAN/(TAN+i)"},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			field := klwpdTanFieldOver(tc.operand)
			tracer := &klwpdTracer{}
			res, err := Integrate(tc.num, tc.den, field, tracer)
			if err != nil || res == nil || !res.IsElementary {
				t.Fatalf("expected an elementary answer, got res=%+v err=%v", res, err)
			}
			if !tracer.saw("Mapped-back antiderivative certified") {
				t.Fatalf("the change-of-monomial route did not run; steps: %v", tracer.steps)
			}
			if vr := VerifyIntegrationResult(res, tc.num, tc.den, field, nil); !vr.Certifies() {
				t.Fatalf("exact differentiation did not certify the answer: %+v", vr)
			}
			printed := FormatIntegrationResult(res, "t")
			ans, perrs := parser.Parse(printed)
			if len(perrs) > 0 || ans == nil {
				t.Fatalf("could not parse the printed answer %q", printed)
			}
			tanAST, _ := parser.Parse("tan(" + tc.text + ")")
			ans = substituteSymbolAST(ans, "t", tanAST)
			integrand, _ := parser.Parse(strings.ReplaceAll(tc.integand, "TAN", "tan("+tc.text+")"))
			if !radicalSumComplexFDVerifies(ans, integrand) {
				t.Fatalf("printed answer %q does not differentiate back to %s", printed, tc.integand)
			}
		})
	}
}
