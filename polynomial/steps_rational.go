package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// The rational case of steps mode (Bronstein Ch.2; Ferratica-k3wnj). In the derivation run
// integrateBaseCaseOpt hands the integrand to integrateRationalFunctionFaithful, which runs
// IntegrateRationalFunction in the book's order (box p.52) and records each step: HermiteReduce
// (quadratic version, box p.41), PolyDivide, IntRationalLogPart (ResidueReduceWithField, which
// records itself) and the real form (LogToReal, box p.69, with LogToAtan, box p.63). The shipped
// run has no recorder and never comes here: it keeps its CRT split and quadratic fast path.

// stepsFormatResult is FormatIntegrationResult, bound in init: a direct reference from the
// integrator would close an initialization cycle through rischDEGeneralFn.
var stepsFormatResult func(*IntegrationResult, string) string

func init() { stepsFormatResult = FormatIntegrationResult }

// integrateRationalFunctionFaithful integrates fNum/fDen (fDen not a constant) by the box p.52.
func integrateRationalFunctionFaithful(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer, rec *stepRecorder) (*IntegrationResult, error) {
	baseVar := field.BaseVar
	root := rec.Begin("rat", StepAlgorithm{Name: "IntegrateRationalFunction", Box: "Bronstein p.52"})
	defer rec.End(root)
	root.Why = fmt.Sprintf("the integrand is a rational function of %s, the bottom of the tower K(%s)", baseVar, baseVar)
	root.Justify = Justification{
		Theorem: "Hermite reduction (§2.2, p.41), Thm 2.5.1 (p.49) and Thm 2.4.1 (p.47)",
		Guarantees: "a complete algorithm for f in K(x): it returns g + ∫Q dx + Σ a·log S(a, x) with the constants " +
			"in the smallest possible extension of K (Thm 2.4.1(iii)); over K(x) it never reports non-elementary",
	}
	root.AddInput("f", FieldValue{Tower: polyFractionString(fNum, fDen)})
	root.AddWork("Order", "the book's: HermiteReduce, PolyDivide, IntRationalLogPart. The shipped run instead splits "+
		"the denominator into coprime powers first (CRT partial fractions, Thm 2.7.1, p.54); both answers are verified")

	if num, den, g := reducePolyFraction(fNum, fDen); g != nil {
		root.AddWork("f in lowest terms: divided by gcd(numerator, denominator)", g.String())
		fNum, fDen = num, den
	}

	hs := rec.Begin("rat.hermite", StepAlgorithm{Name: "HermiteReduce", Box: "Bronstein p.41 (quadratic version)"})
	hs.Why = "remove the multiple poles; what remains, h, has a squarefree denominator"
	hs.Justify = Justification{
		Theorem: "§2.2, p.41: if A/(1-m) = B·U·V' + C·V with deg B < deg V, then " +
			"∫A/(U·V^m) = B/V^(m-1) + ∫((1-m)·C - U·B')/(U·V^(m-1))",
		Guarantees: "f = dg/dx + h with h having a squarefree denominator; each pass lowers the power of one squarefree factor by one",
	}
	hs.AddInput("A", FieldValue{Tower: fNum.String()})
	hs.AddInput("D", FieldValue{Tower: fDen.String()})
	gNum, gDen, hNum, hDen, err := hermiteReduceStep(fNum, fDen, field.DerivOp, hs, tracer)
	if err != nil {
		rec.End(hs)
		return nil, fmt.Errorf("integrateBaseCase: Hermite reduction failed: %w", err)
	}
	hs.AddOutput("g", FieldValue{Tower: polyFractionString(gNum, gDen)})
	hs.AddOutput("h = A/D", FieldValue{Tower: polyFractionString(hNum, hDen)})
	rec.End(hs)

	ps := rec.Begin("rat.polydivide", StepAlgorithm{Name: "PolyDivide", Box: "Bronstein p.52, step 2"})
	ps.Why = "split h into a polynomial Q and a proper fraction R/denominator(h)"
	if num, den, g := reducePolyFraction(hNum, hDen); g != nil {
		ps.AddWork("numerator(h), denominator(h): h in lowest terms, divided by", g.String())
		hNum, hDen = num, den
	}
	ps.AddInput("numerator(h)", FieldValue{Tower: hNum.String()})
	ps.AddInput("denominator(h)", FieldValue{Tower: hDen.String()})
	Q, R, err := PolyDivide(hNum, hDen)
	if err != nil {
		rec.End(ps)
		return nil, fmt.Errorf("integrateBaseCase: polynomial division failed: %w", err)
	}
	ps.AddOutput("Q", FieldValue{Tower: Q.String()})
	ps.AddOutput("R", FieldValue{Tower: R.String()})
	rec.End(ps)

	result := &IntegrationResult{RationalPartNum: gNum, RationalPartDen: gDen, IsElementary: true}
	if !Q.IsZero() {
		polyRes, err := integratePolynomial(Q, baseVar, field.DerivOp)
		if err != nil {
			return nil, fmt.Errorf("integrateBaseCase: polynomial integration failed: %w", err)
		}
		root.AddWork("∫Q dx", strings.TrimSpace(stepsFormatResult(polyRes, baseVar)))
		result = combineIntegrationResults(result, polyRes)
	}
	if R.IsZero() {
		root.AddWork("R = 0, so there is no logarithmic part", "")
		root.AddOutput("∫f dx", FieldValue{Tower: strings.TrimSpace(stepsFormatResult(result, baseVar))})
		return result, nil
	}

	logParts, isElementary, err := ResidueReduceWithField(R, hDen, field.DerivOp, field, tracer)
	if err != nil {
		if errors.Is(err, errPolynomialCoefficientWorkBudget) {
			if splitParts, splitErr := logPartByParameterContentSplit(R, hDen, field, tracer); splitErr == nil {
				root.AddWork("the subresultant PRS exceeded its coefficient-work budget, so the logarithmic part is "+
					"the sum over the partial fraction with respect to the coprime factors that contain different parameters (Sec 1.3, pp.14-15)", "")
				logParts, isElementary, err = splitParts, true, nil
			} else if poleParts, poleErr := rationalLogPartByPoleRoots(R, hDen, field); poleErr == nil {
				root.AddWork("the subresultant PRS exceeded its coefficient-work budget, so the logarithmic part is "+
					"the certified squarefree pole-root sum (Thm 2.7.1, pp.54-55)", "")
				logParts, isElementary, err = poleParts, true, nil
			}
		}
		if err != nil {
			return nil, fmt.Errorf("integrateBaseCase: ResidueReduce failed: %w", err)
		}
	}
	result.LogParts = logParts
	result.IsElementary = isElementary

	if result.IsElementary && len(result.LogParts) > 0 {
		if err := applyRiobooSimplificationStep(result, baseVar, rec); err != nil {
			return nil, fmt.Errorf("integrateBaseCase: Rioboo simplification failed: %w", err)
		}
		for _, lp := range result.LogParts {
			recordFormatterLogToReal(rec, lp, baseVar)
		}
	}
	root.AddOutput("∫f dx", FieldValue{Tower: strings.TrimSpace(stepsFormatResult(result, baseVar))})
	return result, nil
}

// reducePolyFraction divides num and den by their gcd; g is nil when they are already coprime.
func reducePolyFraction(num, den *PolyOverField) (*PolyOverField, *PolyOverField, *PolyOverField) {
	if num == nil || den == nil || num.IsZero() || den.Degree() <= 0 {
		return num, den, nil
	}
	g, err := PolyGCD(num, den)
	if err != nil || g == nil || g.Degree() <= 0 {
		return num, den, nil
	}
	if monic, err := g.DivByCoeff(g.LeadingCoeff()); err == nil {
		g = monic
	}
	n, err1 := exactDividePolyOverField("steps lowest terms (numerator)", num, g)
	d, err2 := exactDividePolyOverField("steps lowest terms (denominator)", den, g)
	if err1 != nil || err2 != nil {
		return num, den, nil
	}
	return n, d, g
}

func polyFractionString(num, den *PolyOverField) string {
	if den == nil || den.IsOne() {
		return num.String()
	}
	return "(" + num.String() + ")/(" + den.String() + ")"
}

// beginLogToRealStep opens the LogToReal step for one pair (R(z), S(z, x)) of the log part.
func beginLogToRealStep(rec *stepRecorder, lp LogPart) *DerivationStep {
	s := rec.Begin("rat.real", StepAlgorithm{Name: "LogToReal", Box: "Bronstein p.69"})
	s.Why = "the roots of R(z) are not real, so the logarithms come in conjugate pairs; each pair is written as real functions"
	s.Justify = Justification{
		Theorem: "Thm 2.8.4, p.67 (proof pp.67-68)",
		Guarantees: "a conjugate pair u ± i·v contributes u·log(A^2 + B^2) + v·LogToAtan(A, B), a real function, " +
			"where S(u + i·v, x) = A + i·B; gcd(A, B) = 1 at every solution, so LogToAtan may run generically in u and v (p.68)",
	}
	s.AddInput("R(z)", FieldValue{Tower: lp.CoeffPoly.String()})
	s.AddInput("S(z, x)", FieldValue{Tower: lp.ArgPoly.String()})
	if a, b, c, ok := quadraticResidueConstCoeffs(lp.CoeffPoly); ok {
		P, Q := quadraticResidueRealImagParts(a, b, c)
		s.AddWork("R(u + i*v) = P + i*Q: P", P.String())
		s.AddWork("R(u + i*v) = P + i*Q: Q", Q.String())
	}
	return s
}

// beginLogToAtanStep opens the LogToAtan step; role says what it computes for its parent.
func beginLogToAtanStep(rec *stepRecorder, role string) *DerivationStep {
	s := rec.Begin("rat.real.atan", StepAlgorithm{Name: "LogToAtan", Box: "Bronstein p.63"})
	s.Why = role
	s.Justify = Justification{
		Theorem: "Thm 2.8.1, p.62 (Rioboo); termination p.63",
		Guarantees: "i·log((A + i·B)/(A - i·B)) has the derivative of a sum of 2·arctan(polynomial), so no new real " +
			"discontinuities appear; the classical Lemma 2.8.1 form arctan(B/A) jumps wherever A vanishes (compare (2.18) with (2.20), pp.60-64)",
	}
	return s
}

// quadraticResidueRealImagParts writes R(u + i·v) = P + i·Q for R(z) = a·z^2 + b·z + c ((2.23), p.66).
func quadraticResidueRealImagParts(a, b, c *big.Rat) (*PolyMV, *PolyMV) {
	u, v := NewPolyVar("u"), NewPolyVar("v")
	P := NewPolyConst(a).Mul(u.Mul(u).Sub(v.Mul(v))).Add(NewPolyConst(b).Mul(u)).Add(NewPolyConst(c))
	Q := v.Mul(NewPolyConst(new(big.Rat).Mul(big.NewRat(2, 1), a)).Mul(u).Add(NewPolyConst(b)))
	return P, Q
}

// recordFormatterLogToReal records LogToReal for a pair the integrator leaves as a sum over the roots
// of a quadratic R(z) and the formatter writes in real form when the answer is printed
// (tryRiobooArctanConversion, trySymbolicArctanConversion and trySymbolicArctanConversionGeneral in
// integrate_string_format.go). The values come from the routines those functions call:
// quadraticResidueConstCoeffs, extractZLinearPartsModQuadratic and LogToAtan with v numeric (v
// rational) or an indeterminate reduced by v^2 afterwards (v irrational, Thm 2.8.4, p.68). Nothing
// is recorded unless the formatter does write the pair in real form.
func recordFormatterLogToReal(rec *stepRecorder, lp LogPart, topVar string) {
	if rec == nil || lp.RootCoeffPoly != nil || lp.CoeffPoly == nil || lp.ArgPoly == nil {
		return
	}
	a, b, c, ok := quadraticResidueConstCoeffs(lp.CoeffPoly)
	if !ok {
		return
	}
	fourAC := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(a, c))
	negDisc := new(big.Rat).Sub(fourAC, new(big.Rat).Mul(b, b))
	if negDisc.Sign() <= 0 {
		return // real roots: no conjugate pairs
	}
	text := strings.TrimSpace(stepsFormatResult(&IntegrationResult{
		RationalPartNum: NewPolyOverFieldZero(),
		RationalPartDen: NewPolyOverFieldConst(rationalOne),
		LogParts:        []LogPart{lp},
		IsElementary:    true,
	}, topVar))
	if strings.Contains(text, "Σ") || !strings.Contains(text, "arctan") {
		return
	}
	P, Qs := extractZLinearPartsModQuadratic(lp.ArgPoly, a, b, c)
	if P == nil || Qs == nil {
		return
	}
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	u := new(big.Rat).Quo(new(big.Rat).Neg(b), twoA)
	v2 := new(big.Rat).Quo(negDisc, new(big.Rat).Mul(twoA, twoA))
	A := P.Mul(NewRationalConst(u)).Add(Qs).Simplify()

	s := beginLogToRealStep(rec, lp)
	defer rec.End(s)
	s.Deviation = "performed when the answer is written out (the formatter, integrate_string_format.go), not by the " +
		"integrator; the values below come from the same routines"
	s.AddWork("Q = v*(2*a*u + b) = 0 with v > 0 gives u = -b/(2*a)", u.RatString())
	s.AddWork("P(u, v) = 0 then gives v^2 = (4*a*c - b^2)/(4*a^2)", v2.RatString())
	s.AddWork("S(z, x) modulo R(z) = S1*z + S0: S1", P.String())
	s.AddWork("S(z, x) modulo R(z) = S1*z + S0: S0", Qs.String())
	s.AddWork("S(u + i*v, x) = A + i*B: A = S1*u + S0", A.String())
	s.AddWork("S(u + i*v, x) = A + i*B: B = v*S1", "v*("+P.String()+")")
	if u.Sign() != 0 {
		logArg := A.Mul(A).Add(P.Mul(P).Mul(NewRationalConst(v2))).Simplify()
		s.AddWork("u*log(A^2 + B^2)", "("+u.RatString()+")*log("+logArg.String()+")")
	}
	if vr := tryRatSqrt(v2); vr != nil {
		atan := beginLogToAtanStep(rec, "v*LogToAtan(A, B), with v = "+vr.RatString())
		vRF := NewRationalConst(vr)
		_, _ = riobooArctanTermsStep(A, P.Mul(vRF).Simplify(), topVar, NewRationalFuncFromInt(2).Mul(vRF).Simplify(), atan)
		rec.End(atan)
	} else {
		atan := beginLogToAtanStep(rec, "v*LogToAtan(A, B), run with v as an indeterminate and then v^2 = "+v2.RatString())
		if terms, err := riobooRadicalArctanTermsStep(P, A, topVar, v2, atan); err == nil {
			for k, t := range terms {
				atan.AddOutput(fmt.Sprintf("term %d with v^2 = %s", k+1, v2.RatString()), FieldValue{Tower: fmt.Sprintf(
					"(%s + (%s)*v)*arctan(%s + (%s)*v)", t.CoeffBase, t.CoeffRadical, t.ArgBase, t.ArgRadical)})
			}
		}
		renameStepVar(atan, riobooRadicalVar, "v")
		rec.End(atan)
	}
	s.AddOutput("real form", FieldValue{Tower: text})
}

// renameStepVar replaces an internal variable name in a step's recorded strings.
func renameStepVar(s *DerivationStep, from, to string) {
	if s == nil {
		return
	}
	for i := range s.Input {
		s.Input[i].Value.Tower = strings.ReplaceAll(s.Input[i].Value.Tower, from, to)
	}
	for i := range s.Work {
		s.Work[i].Value = strings.ReplaceAll(s.Work[i].Value, from, to)
	}
	for i := range s.Output {
		s.Output[i].Value.Tower = strings.ReplaceAll(s.Output[i].Value.Tower, from, to)
	}
}
