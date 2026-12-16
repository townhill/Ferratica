package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// Regression tests for Ferratica-pqu2o (review findings P1, H1) and
// Ferratica-vtmhd (H2).
//
// SOURCE. Bronstein, Symbolic Integration I (2nd ed.), Ch. 5:
//   - IntegratePrimitive, printed p.160, and IntegrateHyperexponential, printed p.163 (with
//     Theorem 5.9.2): both always integrate h - Dg2 + r after ResidueReduce. beta = 1 only
//     guarantees that the remainder lies in k[t] (primitive) or k[t, 1/t] (hyperexponential); it
//     does not make it zero.
//   - Example 5.6.3, printed pp.153-154: S_i(alpha, t) need not be monic. For a non-monic S the
//     polynomial part of D(S)/S is D(lc_t S)/lc_t S (+ deg_t(S)*eta for Dt = eta*t), which is the
//     coefficient-field part of Dg2 these tests pin.

func pqu2oBuilder(t *testing.T, kind string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	var err error
	switch kind {
	case "exp":
		err = fb.Field.AddExpExtension(x, "t")
	case "log":
		err = fb.Field.AddLogExtension(x, "t")
	case "base", "auto":
	default:
		t.Fatalf("unknown tower %q", kind)
	}
	if err != nil {
		t.Fatalf("tower %s: %v", kind, err)
	}
	return fb
}

func pqu2oRF(t *testing.T, fb *FieldBuilder, src string) *RationalFunc {
	t.Helper()
	e, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	r, err := fb.Build(e)
	if err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return r
}

// pqu2oCore integrates src over the tower built by fb with the core Integrate and returns the
// result together with the integrand as a fraction in the top variable.
func pqu2oCore(t *testing.T, kind, src string) (*IntegrationResult, *PolyOverField, *PolyOverField, *DifferentialField, error) {
	t.Helper()
	fb := pqu2oBuilder(t, kind)
	f := pqu2oRF(t, fb, src)
	field := fb.Field
	v := field.GetTopVariable()
	fNum := PolyMVToPolyOverField(f.Num, v)
	fDen := PolyMVToPolyOverField(f.Den, v)
	res, err := Integrate(fNum, fDen, field)
	return res, fNum, fDen, field, err
}

// pqu2oExactlyVerified differentiates every part of res exactly in the tower and reports whether
// D(res) == fNum/fDen. Each RootSum is differentiated on its own by differentiateLogParts (exact
// traces over the residue algebra k[z]/(s): verification_quadratic.go for degree 2,
// verification_trace.go for degree >= 3, root substitution for degree 1) and every contribution
// is converted to a multivariate rational function BEFORE summing, because the log arguments of
// a lifted coefficient-field integral are polynomials in a lower variable (x) while the others
// are polynomials in t, and PolyOverField arithmetic across main variables is not meaningful.
func pqu2oExactlyVerified(t *testing.T, res *IntegrationResult, fNum, fDen *PolyOverField, field *DifferentialField) (bool, string) {
	t.Helper()
	if len(res.ExpLogParts) > 0 {
		return false, "result carries ExpLogParts, which this checker does not differentiate"
	}
	if res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero() {
		return false, "result carries a non-elementary part"
	}
	D := field.DerivOp
	frac := func(n, d *PolyOverField) (*RationalFunc, error) {
		rn, err := polyOverFieldToRationalFuncMultivariate(n)
		if err != nil {
			return nil, err
		}
		rd, err := polyOverFieldToRationalFuncMultivariate(d)
		if err != nil {
			return nil, err
		}
		return rn.Div(rd), nil
	}
	total := rationalZero
	if res.RationalPartNum != nil && !res.RationalPartNum.IsZero() {
		den := res.RationalPartDen
		if den == nil {
			den = NewPolyOverFieldConst(rationalOne)
		}
		g, err := frac(res.RationalPartNum, den)
		if err != nil {
			return false, err.Error()
		}
		total = total.Add(D.DerivRationalFunc(g))
	}
	for _, lp := range res.LogParts {
		if lp.IsArctan {
			return false, "arctan-flagged LogPart"
		}
		n, d, err := differentiateLogParts([]LogPart{lp}, D, field)
		if err != nil {
			return false, err.Error()
		}
		r, err := frac(n, d)
		if err != nil {
			return false, err.Error()
		}
		total = total.Add(r)
	}
	for _, parts := range [][]*RealLogTerm{res.RealLogParts} {
		n, d, err := differentiateRealLogParts(parts, D)
		if err != nil {
			return false, err.Error()
		}
		r, err := frac(n, d)
		if err != nil {
			return false, err.Error()
		}
		total = total.Add(r)
	}
	if len(res.ArctanParts) > 0 {
		n, d, err := differentiateArctanParts(res.ArctanParts, D)
		if err != nil {
			return false, err.Error()
		}
		r, err := frac(n, d)
		if err != nil {
			return false, err.Error()
		}
		total = total.Add(r)
	}
	f, err := frac(fNum, fDen)
	if err != nil {
		return false, err.Error()
	}
	diff := total.Sub(f)
	if diff.Num.IsZero() {
		return true, "D(result) = integrand"
	}
	return false, "residual D(result) - f = " + diff.Simplify().String()
}

// pqu2oRequireElementaryVerified asserts the core returns an elementary result whose exact
// derivative is the integrand.
func pqu2oRequireElementaryVerified(t *testing.T, kind, src string) *IntegrationResult {
	t.Helper()
	res, fNum, fDen, field, err := pqu2oCore(t, kind, src)
	if err != nil {
		t.Fatalf("%s: core returned error %v", src, err)
	}
	if res == nil || !res.IsElementary {
		t.Fatalf("%s: expected an elementary result, got %+v", src, res)
	}
	ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, field)
	if !ok {
		t.Fatalf("%s: elementary result is not an antiderivative: %s\nresult: %s",
			src, msg, FormatIntegrationResult(res, field.GetTopVariable()))
	}
	return res
}

// pqu2oRequireNoWrongPositive asserts the core never reports an elementary answer whose
// derivative differs from the integrand. A decline (error) or a non-elementary verdict is allowed
// only when allowNegative is set.
func pqu2oRequireNoWrongPositive(t *testing.T, kind, src string, allowNegative bool) {
	t.Helper()
	res, fNum, fDen, field, err := pqu2oCore(t, kind, src)
	if err != nil || res == nil {
		return
	}
	if !res.IsElementary {
		if !allowNegative {
			t.Fatalf("%s: unexpected non-elementary verdict", src)
		}
		return
	}
	ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, field)
	if !ok {
		t.Fatalf("%s: WRONG elementary answer: %s\nresult: %s", src, msg, FormatIntegrationResult(res, field.GetTopVariable()))
	}
}

// pqu2oBuilderWithLower builds Q(x)(lower)(top): a lower extension below the monomial under
// test, so the coefficient field k of the top monomial contains a non-elementary integrand.
func pqu2oBuilderWithLower(t *testing.T, lowerKind, lowerArg, topKind string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilder("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	lower := pqu2oRF(t, fb, lowerArg)
	var err error
	switch lowerKind {
	case "exp":
		err = fb.Field.AddExpExtension(lower, "u")
	case "log":
		err = fb.Field.AddLogExtension(lower, "u")
	default:
		t.Fatalf("unknown lower kind %q", lowerKind)
	}
	if err != nil {
		t.Fatalf("lower %s(%s): %v", lowerKind, lowerArg, err)
	}
	switch topKind {
	case "exp":
		err = fb.Field.AddExpExtension(x, "t")
	case "log":
		err = fb.Field.AddLogExtension(x, "t")
	default:
		t.Fatalf("unknown top kind %q", topKind)
	}
	if err != nil {
		t.Fatalf("top %s: %v", topKind, err)
	}
	return fb
}

func pqu2oIntegrateOver(t *testing.T, fb *FieldBuilder, src string) (*IntegrationResult, *PolyOverField, *PolyOverField, error) {
	t.Helper()
	f := pqu2oRF(t, fb, src)
	v := fb.Field.GetTopVariable()
	fNum := PolyMVToPolyOverField(f.Num, v)
	fDen := PolyMVToPolyOverField(f.Den, v)
	res, err := Integrate(fNum, fDen, fb.Field)
	return res, fNum, fDen, err
}

// The checker itself must reject the answers the core used to return; otherwise every positive
// below is vacuous.
func TestPqu2oExactCheckerRejectsDroppedCoefficientFieldTerm(t *testing.T) {
	fb := pqu2oBuilder(t, "exp")
	f := pqu2oRF(t, fb, "1/(t^2-t-1)")
	fNum := PolyMVToPolyOverField(f.Num, "t")
	fDen := PolyMVToPolyOverField(f.Den, "t")
	res, err := Integrate(fNum, fDen, fb.Field)
	if err != nil || res == nil || !res.IsElementary {
		t.Fatalf("expected an elementary result, got %+v, %v", res, err)
	}
	if ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field); !ok {
		t.Fatalf("correct answer rejected: %s", msg)
	}
	// Drop the coefficient-field term (-x): this is the pre-fix answer, residual +1.
	wrong := *res
	wrong.RationalPartNum = NewPolyOverFieldZero()
	wrong.RationalPartDen = NewPolyOverFieldConst(rationalOne)
	ok, msg := pqu2oExactlyVerified(t, &wrong, fNum, fDen, fb.Field)
	if ok {
		t.Fatalf("checker accepted the answer without its coefficient-field term")
	}
	if !strings.Contains(msg, "residual") {
		t.Fatalf("unexpected checker message %q", msg)
	}
}

// P1(a) and its family: t = log x, S(α, t) = u·t - α with non-monic u, so the polynomial part of
// Dg2 is Σ α·D(u)/u + (lc contributions of ResidueReduce's normalization) and is nonzero.
// For p(z) = z^2 - z - 1, d/dx Σ_α α log(u t - α) = (u' t + u/x)(u t + 2)/(u^2 t^2 - u t - 1).
func TestPqu2oPrimitiveNonMonicLogArgument(t *testing.T) {
	cases := []string{
		// P1(a) reproduction (u = x); the core used to return log x + RootSum, residual
		// (4x^2+6x-3)/(x(x^2+x-1)).
		"(t+1)*(x*t+2)/(x^2*t^2 - x*t - 1)",
		// u = x - 1
		"(t + (x-1)/x)*((x-1)*t+2)/((x-1)^2*t^2 - (x-1)*t - 1)",
		// u = x^2 + 1
		"(2*x*t + (x^2+1)/x)*((x^2+1)*t+2)/((x^2+1)^2*t^2 - (x^2+1)*t - 1)",
		// opposite sign of the dropped term: p(z) = z^2 + z - 1 (trace -1), u = x
		"(t+1)*(2 - x*t)/(x^2*t^2 + x*t - 1)",
		// residue polynomial of degree 3: p(z) = z^3 - z - 1, u = x
		"(t+1)*(2*x*t+3)/(x^3*t^3 - x*t - 1)",
		// complex-conjugate (arctan-type) residues: p(z) = z^2 + 1, u = x
		"-2*(t+1)/(x^2*t^2+1)",
		// P1(b): proper integrands in the pure-log tower, which took the fast path
		"(t*x^2+3*x*t+2*x+1)/(x*(x^2*t^2-x*t-1))",
		"4*(t+1)/(1-2*x^2*t^2)",
		// Book Example 5.6.2's elementary part, S monic after normalization (guard).
		"(1/x)*(t+2)/(t^2-t-1)",
	}
	for _, src := range cases {
		t.Run(src, func(t *testing.T) {
			pqu2oRequireElementaryVerified(t, "log", src)
		})
	}
}

// H1 and its family: t = exp x. For a log argument S of t-degree n,
// D(S)/S = n + D(lc S)/lc S + proper part, so h - Dg2 = -Σ α (n + D(lc S_α)/lc S_α) ∈ k.
func TestPqu2oHyperexponentialLogResidual(t *testing.T) {
	cases := []string{
		// H1 reproductions. Residuals were +1 and -1 respectively (exact signed checks).
		"1/(t^2-t-1)",
		"1/(1+t+t^2)",
		// lc 4(x-1): both the eta and the D(lc)/lc term were missing.
		"-2*(2*x*t-2*x+t^2-2*t)/(2*x^2-t^2)",
		// The core was off by the constant 8.
		"4*(t-1)*(2*t^2+3*t-1)*t/(t^4-4*t^2+1)",
		// d/dx Σ_{z^2-z-1} z log(u t - z) = (u'+u) t (u t + 2)/(u^2 t^2 - u t - 1), u = x, x-1, x^2+1
		"(1+x)*t*(x*t+2)/(x^2*t^2-x*t-1)",
		"x*t*((x-1)*t+2)/((x-1)^2*t^2-(x-1)*t-1)",
		"(x^2+2*x+1)*t*((x^2+1)*t+2)/((x^2+1)^2*t^2-(x^2+1)*t-1)",
		// opposite sign: p(z) = z^2 + z - 1, u = x
		"(1+x)*t*(2-x*t)/(x^2*t^2+x*t-1)",
		// degree 3: p(z) = z^3 - z - 1, u = x
		"(1+x)*t*(2*x*t+3)/(x^3*t^3-x*t-1)",
		// arctan-type: p(z) = z^2 + 1, u = x
		"-2*(1+x)*t/(x^2*t^2+1)",
		// zero coefficient-field part (residues ±1/2, monic arguments): regression guard
		"t/(t^2-1)",
	}
	for _, src := range cases {
		t.Run(src, func(t *testing.T) {
			pqu2oRequireElementaryVerified(t, "exp", src)
		})
	}
}

// H2: the polynomial part of an improper t^0 coefficient must be integrated (CoupledIntegrateTerm
// with n = 0, the Laurent fast path, and the residue-phase remainder all reach
// integrateForObstructionByResidues).
func TestPqu2oHyperexponentialPolynomialQuotientOfCoefficient(t *testing.T) {
	cases := []string{
		"(x+1)/x+1/t",          // was -1/t + log x, residual -1 (missing x)
		"(x+1)*t/(x*t+1)",      // = log(x t + 1)
		"(x^2+1)/x + x*t",      // missing x^2/2
		"(x^3+2*x+1)/x + 1/t",  // quotient of degree 2
		"(x^4+1)/(x*(x+1)) + t", // quotient of degree 2, two log residues
		"(x^3+x+1)/(x^2-2) + 1/t", // quotient of degree 1, irrational residues (RootSum)
		"(x^3+2*x+1)/(x^2+1) + t", // quotient of degree 1, complex residues (arctan-type)
	}
	for _, src := range cases {
		t.Run(src, func(t *testing.T) {
			pqu2oRequireElementaryVerified(t, "exp", src)
		})
	}
}

func TestPqu2oRischDEWithObstructionIntegratesPolynomialQuotient(t *testing.T) {
	cases := []string{
		"x+1/x",                 // review H2: Y = 0, logs = [log x], missing x^2/2
		"x^3 - 2*x + 1/x",       // quotient of degree 3
		"(x^4+1)/(x*(x+1))",     // quotient of degree 2 with two logs
		"x + 1/(x^2-2)",         // RootSum log part
		"(x^3+2*x+1)/(x^2+1)",   // complex residues
		"1 + (2*x+1)/(x^2+x+1)", // quotient of degree 0
	}
	for _, src := range cases {
		t.Run(src, func(t *testing.T) {
			fb := pqu2oBuilder(t, "base")
			g := pqu2oRF(t, fb, src)
			res, err := RischDEWithObstruction(rationalZero, g, fb.Field.DerivOp, fb.Field, "x")
			if err != nil {
				// A decline is allowed; a wrong answer is not.
				t.Logf("declined: %v", err)
				return
			}
			if res == nil || !res.IsElementary {
				t.Fatalf("expected an elementary obstruction result, got %+v", res)
			}
			ir := &IntegrationResult{
				RationalPartNum: NewPolyOverFieldConst(res.Y),
				RationalPartDen: NewPolyOverFieldConst(rationalOne),
				LogParts:        res.LogObstruction,
				IsElementary:    true,
			}
			fNum := PolyMVToPolyOverField(g.Num, "x")
			fDen := PolyMVToPolyOverField(g.Den, "x")
			if ok, msg := pqu2oExactlyVerified(t, ir, fNum, fDen, fb.Field); !ok {
				t.Fatalf("Y + log obstruction is not an antiderivative of %s: %s (Y = %s)", src, msg, res.Y)
			}
		})
	}
	// The review's exact reproduction must not decline.
	fb := pqu2oBuilder(t, "base")
	res, err := RischDEWithObstruction(rationalZero, pqu2oRF(t, fb, "x+1/x"), fb.Field.DerivOp, fb.Field, "x")
	if err != nil || res == nil {
		t.Fatalf("RischDEWithObstruction(0, x+1/x) declined: %v", err)
	}
	if diff := res.Y.Sub(pqu2oRF(t, fb, "x^2/2")); !diff.Num.IsZero() {
		t.Fatalf("expected Y = x^2/2, got %s", res.Y)
	}
}

// A non-elementary coefficient-field part must never be reported elementary: here the lower
// field contains exp(x^2) or 1/log(x), whose integrals are not elementary.
func TestPqu2oNonElementaryCoefficientFieldRemainderIsNotElementary(t *testing.T) {
	cases := []struct{ lowerKind, lowerArg, top, src string }{
		{"exp", "x^2", "exp", "1/(t^2-t-1) + u"},
		{"log", "x", "exp", "1/(t^2-t-1) + 1/u"},
		{"exp", "x^2", "log", "(t+1)*(x*t+2)/(x^2*t^2 - x*t - 1) + u"},
	}
	for _, c := range cases {
		t.Run(c.src+"/"+c.lowerKind+"("+c.lowerArg+")", func(t *testing.T) {
			fb := pqu2oBuilderWithLower(t, c.lowerKind, c.lowerArg, c.top)
			res, fNum, fDen, err := pqu2oIntegrateOver(t, fb, c.src)
			if err != nil || res == nil {
				t.Logf("declined: %v", err)
				return
			}
			if res.IsElementary {
				ok, msg := pqu2oExactlyVerified(t, res, fNum, fDen, fb.Field)
				t.Fatalf("non-elementary integrand reported elementary (verified=%v %s): %s",
					ok, msg, FormatIntegrationResult(res, "t"))
			}
		})
	}
}

// Public pipeline: each answer is either verified or the request is left undecided; never a
// wrong answer and never a false non-elementary verdict.
func TestPqu2oIntegrateExprNeverWrong(t *testing.T) {
	cases := []struct {
		src         string
		wantSuccess bool
	}{
		{"(log(x)+1)*(x*log(x)+2)/(x^2*log(x)^2 - x*log(x) - 1)", true},
		{"(log(x)*x^2+3*x*log(x)+2*x+1)/(x*(x^2*log(x)^2-x*log(x)-1))", true},
		{"4*(log(x)+1)/(1-2*x^2*log(x)^2)", true},
		{"1/(exp(2*x)-exp(x)-1)", true},
		{"-2*(2*x*exp(x)-2*x+exp(2*x)-2*exp(x))/(2*x^2-exp(2*x))", true},
		{"(x+1)*exp(x)/(x*exp(x)+1)", true},
		{"(x+1)/x + exp(-x)", true},
		{"(x^2+1)/x + x*exp(x)", true},
		{"1/(1+exp(x)+exp(2*x))", true},
	}
	for _, c := range cases {
		t.Run(c.src, func(t *testing.T) {
			out, err := IntegrateExpr(c.src, "x", nil)
			if err != nil {
				t.Fatalf("IntegrateExpr error: %v", err)
			}
			if out.Status == IntegrationStatusNonElementary || out.Semantics == IntegrationSemanticProvedNonElementary {
				t.Fatalf("false non-elementary verdict: %s", out.Formatted)
			}
			if out.Status == IntegrationStatusSuccess {
				if out.Certificate == nil || !out.Certificate.Verified {
					t.Fatalf("success without a verified certificate: %s", out.Formatted)
				}
			} else if c.wantSuccess {
				t.Fatalf("expected a verified answer, got status %s: %s", out.Status, out.Formatted)
			}
		})
	}
}

// Direct checks of logPartsDerivativePolynomialPart against hand-computed traces.
func TestPqu2oLogPartsDerivativePolynomialPartTraces(t *testing.T) {
	zPoly := func(t *testing.T, fb *FieldBuilder, src string) *PolyOverField {
		t.Helper()
		r := pqu2oRF(t, fb, src)
		return PolyMVToPolyOverField(r.Num, "z").Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, r.Den)))
	}
	tPoly := func(t *testing.T, fb *FieldBuilder, src string) *PolyOverField {
		t.Helper()
		r := pqu2oRF(t, fb, src)
		return PolyMVToPolyOverField(r.Num, "t").Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, r.Den)))
	}
	cases := []struct {
		name, tower, s, rootCoeff, arg, want string
	}{
		// t = log x, Σ_{α^2-α-1} α log(x t - α): Σ α·D(x)/x = 1/x.
		{"primitive non-monic", "log", "z^2-z-1", "", "x*t - z", "1/x"},
		// t = exp x, n = 1: Σ α (1 + 1/x) = 1 + 1/x.
		{"hyperexp non-monic", "exp", "z^2-z-1", "", "x*t - z", "1 + 1/x"},
		// generalized coefficient c(z) = 3z + 1: Σ (3α+1) = 2, so 2 (1 + 1/x).
		{"generalized coefficient", "exp", "z^2-2", "3*z+1", "x*t - z", "2 + 2/x"},
		// z-dependent leading coefficient: lc = (z+1) x, Σ α (1 + 1/x) over z^2 - 3 = 0 is 0.
		{"z-dependent lc, zero trace", "exp", "z^2-3", "", "(z+1)*x*t + 1", "0"},
		// lc = z + x depends on the root: Σ α (1 + 1/(α + x)) = 3 - x p'(-x)/(-p(-x)) with
		// p = z^2 - z - 1, i.e. (x^2 + 2x - 3)/(x^2 + x - 1).
		{"z-dependent lc", "exp", "z^2-z-1", "", "(z+x)*t + 1", "(x^2+2*x-3)/(x^2+x-1)"},
		// monic argument over t = exp x with Σα = 0: zero (regression guard).
		{"monic zero", "exp", "4*z^2-1", "", "t - 2*z", "0"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			fb := pqu2oBuilder(t, c.tower)
			lp := LogPart{CoeffPoly: zPoly(t, fb, c.s), ArgPoly: tPoly(t, fb, c.arg)}
			if c.rootCoeff != "" {
				lp.RootCoeffPoly = zPoly(t, fb, c.rootCoeff)
			}
			got, err := logPartsDerivativePolynomialPart([]LogPart{lp}, fb.Field.DerivOp, "t")
			if err != nil {
				t.Fatalf("unexpected decline: %v", err)
			}
			gotRF, err := polyOverFieldToRationalFuncMultivariate(got)
			if err != nil {
				t.Fatal(err)
			}
			if diff := gotRF.Sub(pqu2oRF(t, fb, c.want)); !diff.Num.IsZero() {
				t.Fatalf("polynomial part of Dg2 = %s, want %s", gotRF, c.want)
			}
		})
	}

	declines := []struct {
		name, s, arg string
	}{
		{"non-squarefree residue polynomial", "(z-1)^2", "x*t - z"},
		{"leading coefficient vanishes at a root", "z^2-1", "(z-1)*t + 1"},
	}
	for _, c := range declines {
		t.Run(c.name, func(t *testing.T) {
			fb := pqu2oBuilder(t, "exp")
			lp := LogPart{CoeffPoly: zPoly(t, fb, c.s), ArgPoly: tPoly(t, fb, c.arg)}
			if _, err := logPartsDerivativePolynomialPart([]LogPart{lp}, fb.Field.DerivOp, "t"); err == nil {
				t.Fatalf("expected a decline")
			}
		})
	}
	t.Run("arctan-flagged part declines", func(t *testing.T) {
		fb := pqu2oBuilder(t, "exp")
		lp := LogPart{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: tPoly(t, fb, "x*t"), IsArctan: true}
		if _, err := logPartsDerivativePolynomialPart([]LogPart{lp}, fb.Field.DerivOp, "t"); err == nil {
			t.Fatalf("expected a decline")
		}
	})
}
