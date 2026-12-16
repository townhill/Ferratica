package polynomial

// RUBI batch 15, second pass (Ferratica-egnyy): arcsec/arccsc by parts with the remainder's
// radical transported (integrate_inverse_secant_by_parts.go).

import (
	"math/big"
	"os"
	"strings"
	"testing"

	"ferratica/ast"
)

func rubiBatch15Row(t *testing.T, integrand, expected string, params []string) {
	t.Helper()
	got, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("integrate %s: %v", integrand, err)
	}
	if IsNoElementaryAnswerOutput(got) {
		t.Fatalf("integrate %s: %s (RUBI: %s)", integrand, got, expected)
	}
	if !RubiResultEquivalent(integrand, "x", got, expected) {
		t.Fatalf("integrate %s = %s, not equivalent to RUBI's %s", integrand, got, expected)
	}
}

func TestRubiBatch15SecantByParts(t *testing.T) {
	rows := []struct {
		integrand, expected string
		params              []string
		slow                bool
	}{
		{"(a+b*asec(c*x))/(d+e*x)^2", "-b*acsc(c*x)/(d*e)+(-a-b*asec(c*x))/(e*(d+e*x))-b*atanh((c^2*d+e/x)/(c*sqrt(c^2*d^2-e^2)*sqrt(1+(-1)/(c^2*x^2))))/(d*sqrt(c^2*d^2-e^2))", []string{"a", "b", "c", "d", "e"}, false},
		{"asec(a+b*x)/x^2", "-b*asec(a+b*x)/a-asec(a+b*x)/x+2*b*arctan(sqrt(1+a)*tan(1/2*asec(a+b*x))/sqrt(1-a))/(a*sqrt(1-a^2))", []string{"a", "b"}, false},
		{"acsc(a+b*x)/x^2", "-b*acsc(a+b*x)/a-acsc(a+b*x)/x-2*b*arctan((a-tan(1/2*acsc(a+b*x)))/sqrt(1-a^2))/(a*sqrt(1-a^2))", []string{"a", "b"}, false},
		{"x*(a+b*acsc(c*x))/(d+e*x^2)^2", "1/2*(-a-b*acsc(c*x))/(e*(d+e*x^2))-1/2*b*c*x*arctan(sqrt(-1+c^2*x^2))/(d*e*sqrt(c^2*x^2))+1/2*b*c*x*arctan(sqrt(e)*sqrt(-1+c^2*x^2)/sqrt(c^2*d+e))/(d*sqrt(e)*sqrt(c^2*d+e)*sqrt(c^2*x^2))", []string{"a", "b", "c", "d", "e"}, false},
		{"x^7*(a+b*asec(c*x))/sqrt(1-c^4*x^4)", "1/6*(1-c^4*x^4)^(3/2)*(a+b*asec(c*x))/c^8-1/18*b*(1+c^2*x^2)^(3/2)*sqrt(1-c^2*x^2)/(c^9*x*sqrt(1+(-1)/(c^2*x^2)))+1/30*b*(1+c^2*x^2)^(5/2)*sqrt(1-c^2*x^2)/(c^9*x*sqrt(1+(-1)/(c^2*x^2)))-1/3*b*atanh(sqrt(1+c^2*x^2))*sqrt(1-c^2*x^2)/(c^9*x*sqrt(1+(-1)/(c^2*x^2)))+1/3*b*sqrt(1-c^2*x^2)*sqrt(1+c^2*x^2)/(c^9*x*sqrt(1+(-1)/(c^2*x^2)))-1/2*(a+b*asec(c*x))*sqrt(1-c^4*x^4)/c^8", []string{"a", "b", "c"}, false},
		// G = 1/(1/sqrt(B))^5 + ...: the remainder needs the tidy-reduce-tidy normalization and the expanded
		// spelling of S before the closed-form route takes it.
		{"x^11*(a+b*acsc(c*x))/sqrt(1-c^4*x^4)", "1/3*(1-c^4*x^4)^(3/2)*(a+b*acsc(c*x))/c^12-1/10*(1-c^4*x^4)^(5/2)*(a+b*acsc(c*x))/c^12+7/90*b*(1+c^2*x^2)^(3/2)*sqrt(1-c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))-13/150*b*(1+c^2*x^2)^(5/2)*sqrt(1-c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))+3/70*b*(1+c^2*x^2)^(7/2)*sqrt(1-c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))-1/90*b*(1+c^2*x^2)^(9/2)*sqrt(1-c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))+4/15*b*atanh(sqrt(1+c^2*x^2))*sqrt(1-c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))-4/15*b*sqrt(1-c^2*x^2)*sqrt(1+c^2*x^2)/(c^13*x*sqrt(1+(-1)/(c^2*x^2)))-1/2*(a+b*acsc(c*x))*sqrt(1-c^4*x^4)/c^12", []string{"a", "b", "c"}, true},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) {
			if r.slow && os.Getenv("BL_SLOW_TESTS") != "1" {
				t.Skip("slow row; set BL_SLOW_TESTS=1")
			}
			rubiBatch15Row(t, r.integrand, r.expected, r.params)
		})
	}
}

// TestInverseSecantByPartsVariations: numeric members of the family get an answer (from this route, or
// from the core, which reads a numeric 1-1/(k*x)^2 radicand and reports "unsupported" with a formula
// because its verification is skipped), the answer is certified by complex AD against the integrand,
// and an 11/10 copy is not.
func TestInverseSecantByPartsVariations(t *testing.T) {
	for _, in := range []string{"asec(2*x+3)/x^2", "acsc(3*x-1)/x^3", "(1+asec(2*x))/(1+x)^2", "x*acsc(2*x)/(1+x^2)^2"} {
		out, err := IntegrateExpr(in, "x", DefaultIntegrateOptions())
		if err != nil || out == nil {
			t.Fatalf("%s: %v", in, err)
		}
		if outcomeHasNoAntiderivative(out) {
			t.Fatalf("%s: status %s (%s), want an answer", in, out.Status, out.Formatted)
		}
		if !verifyHypergeometricAnswerByComplexAD(in, out.Formatted, "x").Certifies() {
			t.Errorf("%s: %s is not certified by complex AD", in, out.Formatted)
		}
		if verifyHypergeometricAnswerByComplexAD(in, "("+out.Formatted+")*11/10", "x").Certifies() {
			t.Errorf("%s: a tampered copy is certified", in)
		}
	}
}

// TestInverseSecantSqrtPowerReduction: sqrt(B)^n = B^floor(n/2) * sqrt(B)^(n mod 2), exact because
// (B^(1/2))^2 = B; checked by exact zero tests of the differences.
func TestInverseSecantSqrtPowerReduction(t *testing.T) {
	for _, in := range []string{"sqrt(1-x^4)^5", "sqrt(1-x^4)^4", "x/sqrt(2+x)^3", "sqrt(1+x^2)^(-5)*x", "(1+sqrt(x)^3)^2"} {
		e := mustParseOrNil(in)
		if e == nil {
			t.Fatalf("parse %s", in)
		}
		out := strings.TrimSpace(formatExpr(inverseSecantReduceSqrtPowers(e)))
		if strings.Contains(out, ")^5") || strings.Contains(out, ")^3") || strings.Contains(out, ")^(-5)") {
			t.Errorf("%s -> %s still carries a sqrt power", in, out)
		}
		if !radicalStringIsZero("(" + in + ")-(" + out + ")") {
			t.Errorf("%s -> %s is not the same function", in, out)
		}
	}
}

// TestInverseSecantTransportRootSumText: a root-sum answer is not parser syntax; every sqrt(...) whose
// radicand is u^2 - 1 in the tower is replaced as text, and other radicals are left alone.
func TestInverseSecantTransportRootSumText(t *testing.T) {
	m := mustParseOrNil("(c*x)^2 - 1")
	in := "x/sqrt(x^2*c^2 - 1) + Σ_{z: z^2 + 4 = 0} z*log(sqrt(c^2*x^2 - 1) + z*sqrt(1 - c^4*x^4))"
	out, ok := inverseSecantTransport(in, m, "(c*x)*sqrt(1 - 1/(c*x)^2)", "x", []string{"c"})
	if !ok {
		t.Fatalf("no replacement in %s", in)
	}
	if strings.Count(out, "(c*x)*sqrt(1 - 1/(c*x)^2)") != 2 || !strings.Contains(out, "sqrt(1 - c^4*x^4)") {
		t.Fatalf("transport = %s", out)
	}
	if _, ok := inverseSecantTransport("x + sqrt(1 - x^2)", m, "(c*x)*sqrt(1 - 1/(c*x)^2)", "x", []string{"c"}); ok {
		t.Fatalf("an answer without sqrt(u^2-1) reported a replacement")
	}
}

// TestRubiBatch15DeclaredEParameterRadical: a radical of the DECLARED parameter e (RUBI 5.3.5) is
// reparametrized like any other parameter radical; it was skipped as Euler's number, sqrt(-e) was
// adjoined beside e's constant, and every row declined where the same integrand in f answered.
func TestRubiBatch15DeclaredEParameterRadical(t *testing.T) {
	rows := []struct{ integrand, expected string }{
		{"x*arctan(x*sqrt(-e)/sqrt(d+e*x^2))", "1/2*x^2*arctan(x*sqrt(-e)/sqrt(d+e*x^2))+1/4*d*atanh(x*sqrt(e)/sqrt(d+e*x^2))*sqrt(-e)/e^(3/2)+1/4*x*sqrt(d+e*x^2)/sqrt(-e)"},
		{"arctan(x*sqrt(-e)/sqrt(d+e*x^2))/x^2", "-arctan(x*sqrt(-e)/sqrt(d+e*x^2))/x-atanh(sqrt(d+e*x^2)/sqrt(d))*sqrt(-e)/sqrt(d)"},
		{"x^3*atanh(x*sqrt(e)/sqrt(d+e*x^2))", "-3/32*d^2*atanh(x*sqrt(e)/sqrt(d+e*x^2))/e^2+1/4*x^4*atanh(x*sqrt(e)/sqrt(d+e*x^2))+3/32*d*x*sqrt(d+e*x^2)/e^(3/2)-1/16*x^3*sqrt(d+e*x^2)/sqrt(e)"},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) { rubiBatch15Row(t, r.integrand, r.expected, []string{"d", "e"}) })
	}
	// Only a declared e is a candidate; undeclared, e stays the builder's Euler constant, and pi, i stay
	// reserved even when declared.
	parsed := mustParseOrNil("x*sqrt(-e)*sqrt(pi)")
	if got := parameterRadicalCandidates(parsed, "x", []string{"e", "pi"}); !got["e"] || got["pi"] {
		t.Fatalf("declared candidates = %v, want e and not pi", got)
	}
	if got := parameterRadicalCandidates(parsed, "x", nil); got["e"] || got["pi"] {
		t.Fatalf("undeclared candidates = %v, want neither e nor pi", got)
	}
}

// TestRubiBatch15ImaginaryUnitConjugateSplit: integrands rational in i over a + i*a*sinh(u)
// (integrate_imaginary_unit_conjugate_split.go). The core reads i as a free symbol, misses the square
// in a + i*a*sinh(u), and its Hermite reduction failed or left a residual.
func TestRubiBatch15ImaginaryUnitConjugateSplit(t *testing.T) {
	params := []string{"a", "c", "d", "e", "f"}
	rows := []struct{ integrand, expected string }{
		{"(e+f*x)*sinh(c+d*x)/(a+i*a*sinh(c+d*x))", "-i*e*x/a-1/2*i*f*x^2/a-2*i*f*log(cosh(1/4*i*pi+1/2*c+1/2*d*x))/(a*d^2)+i*(e+f*x)*tanh(1/4*i*pi+1/2*c+1/2*d*x)/(a*d)"},
		{"cosh(c+d*x)^2/((e+f*x)^2*(a+i*a*sinh(c+d*x)))", "(-1)/(a*f*(e+f*x))-i*d*Chi(d*e/f+d*x)*cosh(c-d*e/f)/(a*f^2)-i*d*Shi(d*e/f+d*x)*sinh(c-d*e/f)/(a*f^2)+i*sinh(c+d*x)/(a*f*(e+f*x))"},
		{"(e+f*x)*cosh(c+d*x)^3/(a+i*a*sinh(c+d*x))", "-1/4*i*f*x/(a*d)-f*cosh(c+d*x)/(a*d^2)+(e+f*x)*sinh(c+d*x)/(a*d)+1/4*i*f*cosh(c+d*x)*sinh(c+d*x)/(a*d^2)-1/2*i*(e+f*x)*sinh(c+d*x)^2/(a*d)"},
		{"(e+f*x)*sech(c+d*x)^2/(a+i*a*sinh(c+d*x))", "-1/6*i*f*arctan(sinh(c+d*x))/(a*d^2)-2/3*f*log(cosh(c+d*x))/(a*d^2)+1/6*f*sech(c+d*x)^2/(a*d^2)+1/3*i*(e+f*x)*sech(c+d*x)^3/(a*d)+2/3*(e+f*x)*tanh(c+d*x)/(a*d)-1/6*i*f*sech(c+d*x)*tanh(c+d*x)/(a*d^2)+1/3*(e+f*x)*sech(c+d*x)^2*tanh(c+d*x)/(a*d)"},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) { rubiBatch15Row(t, r.integrand, r.expected, params) })
	}
	// Numeric members, and the -i sign: certified by complex AD, an 11/10 copy is not.
	for _, in := range []string{"x*sinh(x)/(1+i*sinh(x))", "cosh(2*x)^2/((1+x)*(3-3*i*sinh(2*x)))", "(x+2)*cosh(x)^3/(2+2*i*sinh(x))"} {
		out, err := IntegrateExpr(in, "x", DefaultIntegrateOptions())
		if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
			t.Fatalf("%s: err=%v out=%+v", in, err, out)
		}
		if !verifyHypergeometricAnswerByComplexAD(in, out.Formatted, "x").Certifies() {
			t.Errorf("%s: %s is not certified by complex AD", in, out.Formatted)
		}
		if verifyHypergeometricAnswerByComplexAD(in, "("+out.Formatted+")*11/10", "x").Certifies() {
			t.Errorf("%s: a tampered copy is certified", in)
		}
	}
}

// TestConjugateSplitParts: p = p0 + i*p1 modulo i^2 + 1, i^2 = -1, i^3 = -i, i^4 = 1.
func TestConjugateSplitParts(t *testing.T) {
	iv := NewPolyVar("iU")
	x := NewPolyVar("x")
	// 1 + 2*iU*x + 3*iU^2 + 4*iU^3*x + 5*iU^4 = (1 - 3 + 5) + iU*(2*x - 4*x).
	p := NewPolyConst(big.NewRat(1, 1)).Add(iv.Mul(x).Mul(NewPolyConst(big.NewRat(2, 1)))).
		Add(iv.Mul(iv).Mul(NewPolyConst(big.NewRat(3, 1)))).
		Add(iv.Mul(iv).Mul(iv).Mul(x).Mul(NewPolyConst(big.NewRat(4, 1)))).
		Add(iv.Mul(iv).Mul(iv).Mul(iv).Mul(NewPolyConst(big.NewRat(5, 1))))
	p0, p1, ok := conjugateSplitParts(p, "iU")
	if !ok {
		t.Fatal("split failed")
	}
	if !p0.Sub(NewPolyConst(big.NewRat(3, 1))).IsZero() || !p1.Add(x.Mul(NewPolyConst(big.NewRat(2, 1)))).IsZero() {
		t.Fatalf("p0 = %v, p1 = %v; want 3 and -2*x", p0, p1)
	}
}

// TestRubiBatch15HyperbolicParity: rational functions of sinh(u), cosh(u) through A(S) + C*B(S), t = sinh(u)
// for the odd part and t = tanh(u/2) for the even part, each image integrated over the coprime factors of
// its denominator (integrate_hyperbolic_parity_substitution.go). The core's parametric residue resultant
// over E = exp(u) exceeded its work budget.
func TestRubiBatch15HyperbolicParity(t *testing.T) {
	params := []string{"a", "b", "c", "d"}
	rows := []struct{ integrand, expected string }{
		{"csch(c+d*x)*sech(c+d*x)^3/(a+b*sinh(c+d*x))", "-b^3*arctan(sinh(c+d*x))/((a^2+b^2)^2*d)-1/2*b*arctan(sinh(c+d*x))/((a^2+b^2)*d)-a*(a^2+2*b^2)*log(cosh(c+d*x))/((a^2+b^2)^2*d)+log(sinh(c+d*x))/(a*d)-b^4*log(a+b*sinh(c+d*x))/(a*(a^2+b^2)^2*d)+1/2*sech(c+d*x)^2*(a-b*sinh(c+d*x))/((a^2+b^2)*d)"},
		// Even in cosh: the half-angle image.
		{"csch(c+d*x)^3*sech(c+d*x)^2/(a+b*sinh(c+d*x))", "3/2*atanh(cosh(c+d*x))/(a*d)-b^2*atanh(cosh(c+d*x))/(a^3*d)+2*b^5*atanh((b-a*tanh(1/2*(c+d*x)))/sqrt(a^2+b^2))/(a^3*(a^2+b^2)^(3/2)*d)+b*coth(c+d*x)/(a^2*d)-3/2*sech(c+d*x)/(a*d)+b^2*sech(c+d*x)/(a^3*d)-1/2*csch(c+d*x)^2*sech(c+d*x)/(a*d)-b^3*sech(c+d*x)*(b+a*sinh(c+d*x))/(a^3*(a^2+b^2)*d)+b*tanh(c+d*x)/(a^2*d)"},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) { rubiBatch15Row(t, r.integrand, r.expected, params) })
	}
	// The route itself on numeric members, with a tamper control.
	for _, in := range []string{"csch(2*x)*sech(2*x)^3/(3+sinh(2*x))", "sech(x)^2/(sinh(x)*(2-sinh(x)))", "cosh(x)/(sinh(x)^2*(1+cosh(x)^2))"} {
		ans, _, ok := hyperbolicParityAnswer(in, "x", nil)
		if !ok {
			t.Fatalf("%s: the parity route declined", in)
		}
		if verifyRenderedAnswerNumeric(in, ans, "x") != renderedMatch && !verifyHypergeometricAnswerByComplexAD(in, ans, "x").Certifies() {
			t.Errorf("%s: %s is not confirmed", in, ans)
		}
		if verifyHypergeometricAnswerByComplexAD(in, "("+ans+")*11/10", "x").Certifies() {
			t.Errorf("%s: a tampered copy is certified", in)
		}
	}
}

// TestHyperbolicParityPieces: the image denominator splits over t, 1 + t^2 and 1 - t^2 by gcds alone,
// and the pieces add back to the image (exact zero test).
func TestHyperbolicParityPieces(t *testing.T) {
	img := mustParseOrNil("1/(x*(1+x^2)^2*(a+b*x))")
	pieces, ok := hyperbolicParityPieces(img, "x")
	if !ok || len(pieces) < 4 {
		t.Fatalf("pieces = %v, ok = %v", pieces, ok)
	}
	sum := ""
	for _, p := range pieces {
		sum += "+(" + formatExpr(p) + ")"
	}
	if !radicalStringIsZero("(" + formatExpr(img) + ")-(" + sum + ")") {
		t.Fatalf("pieces do not add back: %s", sum)
	}
	if _, ok := hyperbolicParityPieces(mustParseOrNil("1/(a+b*x)^3"), "x"); ok {
		t.Fatal("a single factor must not be split")
	}
}

// TestArcsecQuarticRootIBPPrincipalBranch: the arcsec-quartic-root-ibp primitive used D arcsec(x) =
// 1/(x*sqrt(x^2-1)), true only for x > 1, and was wrong for x < -1; the old builder derivative had the
// same blind spot, so verification agreed with it. The corrected primitive is confirmed on both
// half-planes, the old one is pinned as wrong at x = -2 + 0.1i, and a tampered copy is refuted.
func TestArcsecQuarticRootIBPPrincipalBranch(t *testing.T) {
	in := "x^3*arcsec(x)/sqrt(x^4-1)"
	got, ok := tryIntegrateArcsecQuarticRootIBP(mustParseOrNil(in), "x")
	if !ok {
		t.Fatal("route declined")
	}
	old := "(1/2)*sqrt(x^4-1)*arcsec(x) - (1/2)*sqrt(x^2+1) - (1/4)*log((sqrt(x^2+1)-1)/(sqrt(x^2+1)+1))"
	for _, z := range []complex128{2 + 0.1i, -2 + 0.1i, -3 - 0.2i, 0.5 + 1.5i} {
		v, err := verifyByComplexADAt(got, in, "x", nil, []complex128{z})
		if err != nil || v.checked != 1 || v.worst > 1e-9 {
			t.Errorf("x = %v: corrected primitive off by %.3g (err %v)", z, v.worst, err)
		}
	}
	if v, _ := verifyByComplexADAt(old, in, "x", nil, []complex128{-2 + 0.1i}); v.worst < 1e-2 {
		t.Errorf("the x > 1 primitive should be wrong at x = -2 + 0.1i, off by only %.3g", v.worst)
	}
	if ver := VerifyByDifferentiation(in, got, "x"); ver == nil || !ver.Valid || ver.IsSkipped() {
		t.Errorf("corrected primitive did not verify: %+v", ver)
	}
	if ver := VerifyByDifferentiation(in, "("+got+")*11/10", "x"); ver != nil && ver.Valid && !ver.IsSkipped() {
		t.Errorf("tampered primitive verified: %+v", ver)
	}
}

// TestVerificationOfArcsecAnswersWithDependentRadicals: asec(x)^4/x^5 and (-1+x^2)^(3/2)*asec(x)^2/x^5
// have answers in sqrt(x^2-1) and x/sqrt(x^2) that complex AD confirms to ~1e-13, but their float sweep
// cancels (x^7 against 21/4*sqrt(x^2-1)*x^6) and was read as a refutation. The component split now
// starts from the radical D arcsec uses, the guard counts distinct primitive calls, and the zero test
// adjoins arctan(x*sqrt(1-1/x^2)) beside asec(x) free: each occurring component verifies exactly, and a
// tampered answer is still refuted. Slow (the tampered answers' failing components are searched for
// witnesses); TestKnownEdgeGroups_44YWInverseTrigPowerIBP covers the exact verification in the gate.
func TestVerificationOfArcsecAnswersWithDependentRadicals(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("slow; set BL_SLOW_TESTS=1")
	}
	for _, in := range []string{"asec(x)^4/x^5", "(-1+x^2)^(3/2)*asec(x)^2/x^5"} {
		got, err := IntegrateString(in, "x")
		if err != nil || IsNoElementaryAnswerOutput(got) {
			t.Fatalf("%s: %s %v", in, got, err)
		}
		ver := VerifyByDifferentiation(in, got, "x")
		if ver == nil || !ver.Valid || ver.IsSkipped() || !strings.Contains(ver.Details, "exact") {
			t.Errorf("%s: not verified exactly: %+v", in, ver)
		}
		if bad := VerifyByDifferentiation(in, "("+got+")*11/10", "x"); bad != nil && bad.Valid && !bad.IsSkipped() {
			t.Errorf("%s: tampered answer verified: %+v", in, bad)
		}
	}
}

// TestVerificationFieldBuildCountsDistinctPrimitives: the structural guard counts distinct primitive
// calls, since the builder caches a call by its argument.
func TestVerificationFieldBuildCountsDistinctPrimitives(t *testing.T) {
	_, shape := verificationASTFieldBuildTooLarge(mustParseOrNil("asec(x)+asec(x)^2+asec(x)^3+x*asec(x)+sqrt(x^2-1)*asec(x)+asec(x)/x"), "x")
	if shape.PrimitiveCalls != 1 {
		t.Errorf("primitive calls = %d, want 1", shape.PrimitiveCalls)
	}
	_, shape = verificationASTFieldBuildTooLarge(mustParseOrNil("asec(x)+asec(2*x)+log(x+1)"), "x")
	if shape.PrimitiveCalls != 3 {
		t.Errorf("primitive calls = %d, want 3", shape.PrimitiveCalls)
	}
}

// TestAdjoinDependentPrimitivesForZeroTest: arctan(x*sqrt(1-1/x^2)) has the derivative of asec(x); an
// integration builder refuses it, a zero-test builder adjoins it free.
func TestAdjoinDependentPrimitivesForZeroTest(t *testing.T) {
	expr := mustParseOrNil("asec(x) + arctan(x*sqrt(1-1/x^2))")
	b := NewFieldBuilderWithParams("x", nil)
	if _, err := b.Build(expr); err == nil {
		t.Fatal("integration builder adjoined a dependent primitive")
	}
	b = NewFieldBuilderWithParams("x", nil)
	b.Field.AdjoinDependentPrimitivesForZeroTest = true
	if _, err := b.Build(expr); err != nil {
		t.Fatalf("zero-test builder refused: %v", err)
	}
}

// TestRubiBatch15MonomialCofactorHyperbolic: x times hyperbolic radicals whose terms are separately
// non-elementary but whose sum is x times an exact derivative (RUBI 6.1.6), by the monomial-cofactor
// reduction as a post-failure fallback (the pre-exact route covers circular trig only).
func TestRubiBatch15MonomialCofactorHyperbolic(t *testing.T) {
	got, err := IntegrateString("x/sinh(x)^(3/2)-x*sqrt(sinh(x))", "x")
	if err != nil || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("got %q err %v", got, err)
	}
	if !RubiResultEquivalent("x/sinh(x)^(3/2)-x*sqrt(sinh(x))", "x", got, "-2*x*cosh(x)/sqrt(sinh(x))+4*sqrt(sinh(x))") {
		t.Fatalf("%s is not equivalent to RUBI's answer", got)
	}
	// The coefficient predicate: x only inside sinh..csch.
	for in, want := range map[string]bool{"sqrt(sinh(x))": false, "cosh(2*x)/sinh(x)^(3/2)": false, "sqrt(x)": true, "sin(x)": true} {
		if got := monomialCofactorVariableOutsideHyperbolic(mustParseOrNil(in), "x"); got != want {
			t.Errorf("%s: outside = %v, want %v", in, got, want)
		}
	}
}

// TestRubiBatch15InverseOfTrigSlope: arcsin/arccos of sin/cos are sigma*u + kappa with sigma =
// cos(u)/sqrt(cos(u)^2) (or its sin/negated twins), sigma^2 = 1, both locally constant.
func TestRubiBatch15InverseOfTrigSlope(t *testing.T) {
	rubiBatch15Row(t, "x/arcsin(sin(x))", "arcsin(sin(x))+log(arcsin(sin(x)))*(-arcsin(sin(x))+x*sec(x)*sqrt(cos(x)^2))", nil)
	for _, in := range []string{"x^2*arccos(cos(2*x+1))", "arcsin(cos(x))^2", "arccos(sin(3*x))/x^2"} {
		out, err := IntegrateExpr(in, "x", DefaultIntegrateOptions())
		if err != nil || out == nil || outcomeHasNoAntiderivative(out) {
			t.Fatalf("%s: err=%v out=%+v", in, err, out)
		}
		if verifyRenderedAnswerNumeric(in, out.Formatted, "x") != renderedMatch && !verifyHypergeometricAnswerByComplexAD(in, out.Formatted, "x").Certifies() {
			t.Errorf("%s: %s is not confirmed", in, out.Formatted)
		}
		if verifyHypergeometricAnswerByComplexAD(in, "("+out.Formatted+")*11/10", "x").Certifies() {
			t.Errorf("%s: a tampered copy is certified", in)
		}
	}
	// The slope's sign: D arccos(cos(u)) = +sin(u)*u'/sqrt(sin(u)^2), D arcsin(cos(u)) = -sin(u)*u'/sqrt(sin(u)^2).
	for in, neg := range map[string]bool{"arcsin(sin(x))": false, "arccos(cos(x))": false, "arcsin(cos(x))": true, "arccos(sin(x))": true} {
		slope, unit, _, ok := inverseOfTrigSlope(mustParseOrNil(in), "x")
		if !ok || slope == nil || unit != 0 {
			t.Fatalf("%s: not recognized", in)
		}
		_, isNeg := slope.(*ast.UnaryExpr)
		if isNeg != neg {
			t.Errorf("%s: negative slope = %v, want %v", in, isNeg, neg)
		}
	}
}

// TestRubiBatch15LinearRadicalOffsetRoot: sinh(a+b*sqrt(c+d*x))/x pulls back to sinh(a+b*y)*2*y/(y^2-c),
// whose denominator splits only once c = s^2 (integrate_linear_radical_offset_root.go).
func TestRubiBatch15LinearRadicalOffsetRoot(t *testing.T) {
	rubiBatch15Row(t, "sinh(a+b*sqrt(c+d*x))/x",
		"-cosh(a+b*sqrt(c))*Shi(b*(sqrt(c)-sqrt(c+d*x)))+cosh(a-b*sqrt(c))*Shi(b*(sqrt(c)+sqrt(c+d*x)))+Chi(b*(sqrt(c)+sqrt(c+d*x)))*sinh(a-b*sqrt(c))+Chi(b*(sqrt(c)-sqrt(c+d*x)))*sinh(a+b*sqrt(c))",
		[]string{"a", "b", "c", "d"})
	// A numeric constant term is not a parameter: the route declines and leaves it to the others.
	if _, _, ok := linearRadicalOffsetRootCompute("sinh(1+sqrt(2+x))/x", "x", nil); ok {
		t.Fatal("a numeric offset must not be reparametrized")
	}
	ans, _, ok := linearRadicalOffsetRootCompute("cosh(sqrt(c+x))/x", "x", []string{"c"})
	if !ok {
		t.Fatal("route declined cosh(sqrt(c+x))/x")
	}
	if !verifyHypergeometricAnswerByComplexAD("cosh(sqrt(c+x))/x", ans, "x").Certifies() {
		t.Errorf("%s is not certified", ans)
	}
	if verifyHypergeometricAnswerByComplexAD("cosh(sqrt(c+x))/x", "("+ans+")*11/10", "x").Certifies() {
		t.Errorf("a tampered copy is certified")
	}
}

// TestRubiBatch15ParametricRadicalRealSampleFail: our arctan(a*x)/(c+d*x^2)^(9/2) answer writes a term as
// arctan(sqrt(c+d*x^2)/k)/k, k = sqrt((d-c*a^2)/a^2), real for every binding but NaN in the comparator's
// real-arithmetic samples when d < c*a^2; the exact instantiation certificate now decides it, and a
// tampered copy is still refused. Slow (the integration and two instantiation checks).
func TestRubiBatch15ParametricRadicalRealSampleFail(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") != "1" {
		t.Skip("slow; set BL_SLOW_TESTS=1")
	}
	in := "arctan(a*x)/(c+d*x^2)^(9/2)"
	got, err := IntegrateStringWithParams(in, "x", []string{"a", "c", "d"})
	if err != nil || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("got %q err %v", got, err)
	}
	if !rubiVerifiesIfCheap(in, got, "x") {
		t.Errorf("correct answer refused: %s", got)
	}
	if rubiVerifiesIfCheap(in, "("+got+")*11/10", "x") {
		t.Errorf("tampered answer accepted")
	}
}

// TestMergedRadicandDeclinesOddPrimitivePower: the merged-square-root transport declines a merged radicand
// with an odd power of a primitive monomial (its nested integration never finished on 46 RUBI 5.3 rows
// RUBI leaves unintegrable), and still takes the exponential/tangent radicands it was built for.
func TestMergedRadicandDeclinesOddPrimitivePower(t *testing.T) {
	for _, m := range []string{"arctan(a*x)^3/(c+a^2*c*x^2)", "arctan(a*x)*(c+a^2*c*x^2)", "log(x)/(1+x^2)", "arcsin(x)^5*(1-x^2)"} {
		if !mergedRadicandDeclines(mustParseOrNil(m), "x", extractSymbolicParams(mustParseOrNil(m), "x")) {
			t.Errorf("%q: not declined", m)
		}
	}
	for _, m := range []string{"(cos(x)+sin(x))/cos(x)", "1+tan(x)", "x+sin(x)"} {
		if mergedRadicandDeclines(mustParseOrNil(m), "x", extractSymbolicParams(mustParseOrNil(m), "x")) {
			t.Errorf("%q: declined", m)
		}
	}
}

// TestRubiBatch15InverseTrigWholeImage: terms out of the inverse-trig substitution's scope one by one
// (theta in a denominator against a trig power) whose sum is an exact derivative (RUBI 5.1.5). The
// scope guard declined them before the whole-image attempt that exists for exactly this case; now an
// image whose terms are theta powers times trig MONOMIALS (1 - sin(t)^2 read as cos(t)^2) gets the
// whole-image attempt, and trig sums or single out-of-scope terms still decline.
func TestRubiBatch15InverseTrigWholeImage(t *testing.T) {
	rows := []struct{ integrand, expected string }{
		{"1/((1-x^2)*arcsin(x)^2)-x/((1-x^2)^(3/2)*arcsin(x))", "(-1)/(arcsin(x)*sqrt(1-x^2))"},
		{"x*arcsin(x)^(3/2)/(1-x^2)^2-3/8*x/((1-x^2)*sqrt(arcsin(x)))", "1/2*arcsin(x)^(3/2)/(1-x^2)-3/4*x*sqrt(arcsin(x))/sqrt(1-x^2)"},
		{"(x*arcsin(x)+sqrt(1-x^2))/(arcsin(x)-x^2*arcsin(x))", "-1/2*log(1-x^2)+log(arcsin(x))"},
	}
	for _, r := range rows {
		r := r
		t.Run(r.integrand, func(t *testing.T) { rubiBatch15Row(t, r.integrand, r.expected, nil) })
	}
	// Pythagorean normalization: exact, and only where a + b = 0.
	for in, want := range map[string]string{"1 - sin(t)^2": "cos", "3*cos(t)^2 - 3": "sin", "2 - sin(t)^2": ""} {
		got := strings.TrimSpace(formatExpr(itsPythagorean(mustParseOrNil(in))))
		if !radicalStringIsZero("(" + in + ")-(" + got + ")") {
			t.Errorf("%s -> %s changed the value", in, got)
		}
		if want != "" && !strings.Contains(got, want+"(t)^2") {
			t.Errorf("%s -> %s, want a %s(t)^2 monomial", in, got, want)
		}
		if want == "" && got != strings.TrimSpace(formatExpr(mustParseOrNil(in))) {
			t.Errorf("%s -> %s, want it unchanged", in, got)
		}
	}
}
