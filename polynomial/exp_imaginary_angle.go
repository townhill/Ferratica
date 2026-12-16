package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// Exponentials of imaginary multiples of arctangents and tangent angles (Ferratica-j41ys).
//
// THE DEFECT. The exponential structure check (checkExpDependencyStrategy3, tryRewriteExpWithStructure)
// looked only at the logarithms and exponentials of the tower. With √−1 in the constant field an
// arctangent is a logarithm and a tangent is an exponential, so exp(i*arctan(a*x)) was adjoined
// over Q(i)(x)(arctan(a*x)) as a hyperexponential MONOMIAL t with Dt/t = i*a/(1+a^2*x^2), although
// Dt/t = (1/2)*Dw/w with w = (1+i*a*x)/(1-i*a*x) is the logarithmic derivative of a K-radical:
// t = w^(1/2) = (1+i*a*x)/sqrt(1+a^2*x^2) is algebraic over C(x). Theorem 5.9.1 (printed p.160,
// Bronstein/Images/Chapter 5/page_176.png) needs "Dt/t is not a logarithmic derivative of a
// k-radical" (t a monomial, Theorem 5.1.2), so the core's Theorem 5.9.1 certificate for
// ∫exp(i*arctan(a*x))*x dx was false, and steps mode printed "proved not elementary" for 165
// RUBI 5.3.6 rows whose antiderivatives are elementary.
//
// SOURCES. Bronstein, Symbolic Integration I (2nd ed.), Ch. 9 (Bronstein/PDFs/9 Structure
// Theorems.pdf, printed page = PDF page + 268):
//   - Lemma 9.3.3, printed pp.286-288. Case 1c (p.287): for an arctangent t over k, Dt = Da/(a²+1),
//     θ = 2t√−1 satisfies Dθ = 2√−1·Da/(a²+1) = Db/b with b = (a−√−1)/(a+√−1) ∈ k(√−1)*, so θ is
//     a LOGARITHM over k(√−1). Case 1d (pp.287-288): for a tangent t, Dt = (t²+1)·Da,
//     θ = (√−1−t)/(√−1+t) satisfies Dθ/θ = D(2a√−1), so θ is an EXPONENTIAL over k(√−1).
//   - Theorem 9.3.1 (Risch), printed p.283, and Corollary 9.3.1(ii), p.284, eq. (9.9): over an
//     elementary extension K of C(x) with Const(K) = C, Db is the logarithmic derivative of a
//     K-radical iff Σ_{i∈L} r_i Dt_i + Σ_{i∈E} r_i Dt_i/t_i = Db has a solution r_i ∈ Q. The
//     algorithm on p.285: a solution makes t = exp(b) algebraic over K; no solution makes it a
//     monomial with Const(K(t)) = Const(K) (Theorem 5.1.2).
//
// When √−1 ∈ C, K is itself an elementary extension of C(x) in which (by Lemma 9.3.3, applied
// with k(√−1) = k) every arctangent t_j = arctan(u_j) is the logarithm θ_j = 2i·t_j of
// w_j = (1+i·u_j)/(1−i·u_j) (b above is −w_j, the same logarithm up to the constant iπ), and every
// tangent t_j = tan(a_j) contributes the exponential exp(2i·a_j) = (1+i·t_j)/(1−i·t_j)
// (Bronstein's θ, numerator and denominator multiplied by −i). So the index sets of Theorem 9.3.1
// for K are L = L_K ∪ A_K and E = E_K ∪ T_K, and (9.9) gains the unknowns
//
//	r_j · D(2i·t_j)   (arctangents)        r_j · D(2i·a_j)   (tangents).
//
// expStructureBasis builds that basis. Theorem 9.3.2 (p.288), the real structure theorem, needs
// √−1 ∉ K and does not apply here; tangent_structure.go's checkTanExponentialDependency covers the
// converse direction (a tangent over existing exponentials with √−1 ∈ K).
//
// CONSEQUENCES FOR THE BUILDER. A solution with integer r_i writes exp(b) as exp(c)·Π v_i^(r_i),
// v_i = exp(θ_i) ∈ K: g for log g, t for exp, w_j for an arctangent, (1+i·t_j)/(1−i·t_j) for a
// tangent (tryRewriteExpWithStructure). exp(θ_i) = v_i holds for every complex value: exp(log g) = g,
// exp(2i·arctan u) = exp(Log(1+iu) − Log(1−iu)) = w, and exp(2i·a) = (1+i·tan a)/(1−i·tan a). A
// solution with a non-integer r_i leaves exp(b) algebraic of degree > 1 over K; the builder then
// declines with the typed *DependentExtensionError (ConstructElementaryExtension) -- it never
// adjoins exp(b) as a monomial, and the decline is "not handled", never a verdict.
//
// THE REWRITE OF exp(r·i·arctan(u)). The common written shape is caught before the tower is built
// (rewriteExpImaginaryArctan). For an INTEGER r and u real (below),
//
//	exp(r·i·arctan(u)) = (1+i·u)^r · (1+u²)^(−r/2),
//
// a rational function for even r and an odd power of sqrt(1+u²) times one for odd r. It is built from
// that expression, so the radical machinery sees the radicand 1+u², which is free of i and positive:
// for odd r a radicand that is a square, 1+u² = s² (u = 2x/(1−x²): s = (1+x²)/(1−x²)), is detected
// with the radical builder's own perfect-power test, and then the rewrite DECLINES: the principal
// sqrt(s²) is |s|, so exp(i·arctan(u)) = (1+i·u)/|s| is only piecewise an element of K, and the
// builder would read sqrt(s²) as s (a known limitation, wrong where s < 0). (The quotient form
// ((1+i·u)/(1−i·u))^(r/2) hides that square behind i² = −1, and parts of the algebraic machinery
// read i as a free parameter: exp(i*arctan(2*x/(1-x^2))) was then "proved" non-elementary.)
// arctan(u) is never adjoined.
//
// CLAUDE.md §7 OVERRIDE (performance guardrail; tracked by Ferratica-epe5x). For a
// NON-INTEGER r, exp(r·i·arctan(u)) = ((1+i·u)/(1−i·u))^(r/2) is a radical of index q ≥ 3
// (r = 1/2: y^4 = w; r = 3/2: y^4 = w^3; r = 1/4: y^8 = w), and the builder DECLINES with
// errImaginaryArctanRadicalIndex instead of adjoining it. What is incomplete: the complete algorithm
// adjoins the radical and runs Trager's algorithm on it. Why: on these curves over Q(i)(params)(x)
// the integral basis alone (Trager round 2, computeIntegralClosureTrager) took 1-20 s per core call
// and 4 minutes for e^(3/2*i*arctan(a*x))*x^m in the RUBI 5.3.6 screen, and the core found no
// antiderivative for any such row (they are answered by later routes, as before). The decline is
// "not handled", never a verdict, and never a monomial. The correct version adjoins the radical
// (drop the q > 2 branch in rewriteExpImaginaryArctan) once the integral basis of such a radical of
// a Möbius function (a genus-0 curve) is computed cheaply and the core integrates it.
//
// BRANCHES (Corless-Jeffrey, The Unwinding Number, pdf/Corless_Jeffrey_*.pdf, PDF page N =
// journal page 27+N; repo semantics: variables and parameters real, functions principal). The
// rewrite is applied only when u is provably real for real symbols (isProvablyRealValuedExpr, after
// hyperbolic calls of x are expanded to their exp definitions as the rest of buildExp does). Then
// θ = arctan(u) ∈ (−π/2, π/2), cos θ = 1/sqrt(1+u²) > 0 and sin θ = u/sqrt(1+u²) with the principal
// (positive) square root, so exp(i·θ) = (1+i·u)/sqrt(1+u²) and, r being an integer, exp(r·i·θ) is
// its r-th power: the identity holds for every real x where u is defined, with no branch choice
// left. (At a pole of u, arctan(u) jumps by π and both sides change sign together when r is odd.)
// For u not provably real the shape is left to the structure check above (integer r rewrites
// exactly, otherwise a decline).
//
// OUTCOME OF A DECLINE. Every decline of this file wraps errImaginaryAngleAlgebraicExp, and the
// integration service turns it into the "not handled" outcome imaginaryAngleCoreDeclinedOutcome:
// the core's error is a representation decline, not an internal failure, so the post-failure
// routes that skip after an error of the core (the binomial power product route, which answers
// e^(1/2*i*arctan(a*x))*x^m) still run.

// errImaginaryAngleAlgebraicExp marks every decline of this file: exp(b), with b a rational multiple
// of 2i·(an arctangent, arccotangent or tangent angle) modulo constants, is algebraic over the tower
// (Lemma 9.3.3 with Theorem 9.3.1) but was not adjoined, either because its radical has index > 2 or
// because it is only piecewise an element of K. It is neither a monomial nor a verdict.
var errImaginaryAngleAlgebraicExp = errors.New("exp of a rational multiple of 2i times an arctangent or tangent angle is algebraic over the tower and was not adjoined (Ferratica-j41ys)")

// errImaginaryArctanRadicalIndex is the typed decline for exp(r·i·arctan(u)) with r not an integer
// (the §7 guardrail in the file comment). It wraps ErrDependentExtension and
// errImaginaryAngleAlgebraicExp.
var errImaginaryArctanRadicalIndex = fmt.Errorf("%w: %w: exp(r*i*arctan(u)) with r not an integer is a radical of index > 2, which the builder declines", ErrDependentExtension, errImaginaryAngleAlgebraicExp)

// errImaginaryArctanSquareRadicand declines exp(r·i·arctan(u)) for odd r when 1+u² = s² is a square
// in the field: the value sign(s)·(1+i·u)^r/|s|^(r−1)... is only piecewise an element of K (the
// principal sqrt(s²) is |s|), and the radical builder would read sqrt(s²) as s.
var errImaginaryArctanSquareRadicand = fmt.Errorf("%w: %w: exp(r*i*arctan(u)) with r odd and 1+u^2 a square in the field is only piecewise in the field", ErrDependentExtension, errImaginaryAngleAlgebraicExp)

// imaginaryAngleCoreDeclinedOutcome is the "not handled" outcome for an integrand whose exact core
// declined with errImaginaryAngleAlgebraicExp (see OUTCOME OF A DECLINE above).
func imaginaryAngleCoreDeclinedOutcome(expr, variable string) *IntegrationOutcome {
	result := &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Status:    IntegrationStatusUnsupported,
		Formatted: UndecidedIntegralText,
		Certificate: &IntegrationCertificate{
			Engine: "service-postcore-substitution",
			Method: "exact-core-algebraic-exponential",
			Reason: "The exact core declined: an exponential of an imaginary multiple of an arctangent or tangent angle " +
				"is algebraic over the tower (Bronstein Lemma 9.3.3 with Theorem 9.3.1), and its radical is not adjoined. " +
				"This is not a verdict; the integrand goes to the routes that read it.",
		},
	}
	result.Semantics = classifyIntegrationOutcomeSemantics(result)
	return result
}

// imaginaryUnitRF returns i as a rational function, or nil when √−1 ∉ Const(df).
func imaginaryUnitRF(df *DifferentialField) *RationalFunc {
	iVar := imaginaryUnitConstantVar(df)
	if iVar == "" {
		return nil
	}
	return NewRationalFunc(NewPolyVar(iVar), polyOne)
}

// expStructureBasis returns the unknowns of (9.9) for a new exponential exp(b) over df, each with
// expValue = exp(primitive) as an element of K: the logarithms (primitive log g, value g) and
// exponentials (primitive the operand a, value exp(a)) of the tower, and, when √−1 ∈ Const(df),
// every arctangent t = arctan(u) as the logarithm 2i·t of (1+i·u)/(1−i·u), every arccotangent as the
// logarithm 2i·t of (u+i)/(u−i), and every tangent t = tan(a) as the exponential of 2i·a, with value
// (1+i·t)/(1−i·t) (Lemma 9.3.3 cases 1c, 1d).
func expStructureBasis(df *DifferentialField) []structureTheoremBasisTerm {
	iRF := imaginaryUnitRF(df)
	var twoI *RationalFunc
	if iRF != nil {
		twoI = iRF.Mul(NewRationalConst(big.NewRat(2, 1)))
	}
	var terms []structureTheoremBasisTerm
	for _, term := range buildStructureTheoremBasis(df) {
		if term.ext == nil {
			continue
		}
		switch term.ext.Type {
		case ExtensionLog:
			term.expValue = term.ext.Operand
			terms = append(terms, term)
		case ExtensionExp:
			term.expValue = NewRationalFunc(NewPolyVar(term.ext.Var), polyOne)
			terms = append(terms, term)
		case ExtensionArctan:
			if iRF == nil || term.ext.Operand == nil {
				continue
			}
			iu := iRF.Mul(term.ext.Operand)
			terms = append(terms, structureTheoremBasisTerm{
				ext:            term.ext,
				primitive:      term.primitive.Mul(twoI),
				deriv:          term.deriv.Mul(twoI),
				expValue:       rationalOne.Add(iu).Div(rationalOne.Sub(iu)),
				imaginaryAngle: true,
			})
		case ExtensionTan:
			if iRF == nil || term.ext.Operand == nil {
				continue
			}
			it := iRF.Mul(NewRationalFunc(NewPolyVar(term.ext.Var), polyOne))
			terms = append(terms, structureTheoremBasisTerm{
				ext:            term.ext,
				primitive:      term.primitive.Mul(twoI),
				deriv:          term.deriv.Mul(twoI),
				expValue:       rationalOne.Add(it).Div(rationalOne.Sub(it)),
				imaginaryAngle: true,
			})
		}
	}
	if iRF == nil {
		return terms
	}
	// An arccotangent t = arccot(u), Dt = −Du/(1+u²), is the logarithm 2i·t of (u+i)/(u−i): with
	// cot t = u, exp(2i·t) = (cos t + i·sin t)/(cos t − i·sin t) = (u+i)/(u−i) for every value t of the
	// arccotangent (Lemma 9.3.3 case 1c applied to arctan(1/u), which differs from t by a constant).
	// buildStructureTheoremBasis does not list arccotangents, so they are read off the tower here.
	for _, ext := range df.Extensions {
		if ext == nil || ext.Type != ExtensionArccot || ext.Operand == nil {
			continue
		}
		deriv := ext.Deriv
		if (deriv == nil || deriv.IsZero()) && df.DerivOp != nil && df.DerivOp.VarDeriv != nil {
			deriv = df.DerivOp.VarDeriv[ext.Var]
		}
		if deriv == nil || deriv.IsZero() {
			continue
		}
		t := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
		terms = append(terms, structureTheoremBasisTerm{
			ext:            ext,
			primitive:      t.Mul(twoI),
			deriv:          deriv.Mul(twoI),
			expValue:       ext.Operand.Add(iRF).Div(ext.Operand.Sub(iRF)),
			imaginaryAngle: true,
		})
	}
	return append(terms, inverseSineStructureTerms(df, iRF)...)
}

// isImaginaryAngleExtension reports the generator types that enter (9.9) only through an imaginary
// multiple of their angle (expStructureBasis): a dependency found through one of them is a decline
// that wraps errImaginaryAngleAlgebraicExp.
func isImaginaryAngleExtension(t ExtensionType) bool {
	switch t {
	case ExtensionArctan, ExtensionArccot, ExtensionTan,
		ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc:
		return true
	}
	return false
}

// inverseSineStructureTerms lists the inverse sines, cosines, secants and cosecants of the tower as
// logarithms over K (Ferratica-bili2). The builder adjoins t = arcsin(u) as a primitive with
// Dt = Du/y, y the generator for sqrt(1-u^2) (buildArcsin), so with w = i*u + y
//
//	Dw = i*Du + Dy = i*Du - u*Du/y = (i*Du/y)*(y + i*u) = (i*Dt)*w:
//
// i*t is a logarithm of w over K (Theorem 9.3.1, p.283, takes the logarithms of K as given; this is
// the same reading of an inverse trigonometric primitive as Lemma 9.3.3 case 1c, p.287, makes for
// the arctangent). The value is exact, not only up to a constant: exp(i*arcsin u) =
// cos(arcsin u) + i*u = sqrt(1-u^2) + i*u with the principal square root for every complex u
// (NIST Handbook 4.23.19 with 4.23.24: arcsin z = -i*ln(sqrt(1-z^2) + i*z), principal values).
// Likewise
//
//	arccos(u): Dt = -Du/y,          w = u + i*y        (4.23.22-4.23.23: arccos z = -i*ln(z + i*sqrt(1-z^2)))
//	arcsec(u) = arccos(1/u):  Dt =  Du/(u^2*y), y = sqrt(1-1/u^2),  w = 1/u + i*y
//	arccsc(u) = arcsin(1/u):  Dt = -Du/(u^2*y), y = sqrt(1-1/u^2),  w = i/u + y   (4.23.7-4.23.8).
//
// y is read off the stored derivative, so it is the builder's own generator for the principal
// root. Each term is listed only after D(w) = i*Dt*w is checked exactly in the field; a generator
// that fails the check (a constant argument, a derivative in another form) is left out, which can
// only lose a dependency the previous code never looked for.
func inverseSineStructureTerms(df *DifferentialField, iRF *RationalFunc) []structureTheoremBasisTerm {
	if df == nil || iRF == nil || df.DerivOp == nil {
		return nil
	}
	var terms []structureTheoremBasisTerm
	for _, ext := range df.Extensions {
		if ext == nil || ext.Operand == nil || ext.Operand.IsZero() {
			continue
		}
		u := ext.Operand
		deriv := ext.Deriv
		if (deriv == nil || deriv.IsZero()) && df.DerivOp.VarDeriv != nil {
			deriv = df.DerivOp.VarDeriv[ext.Var]
		}
		du := df.DerivOp.DerivRationalFunc(u)
		if deriv == nil || deriv.IsZero() || du == nil || du.IsZero() {
			continue
		}
		// w = re + i*im with re^2 + im^2 = 1 (y^2 = 1 - u^2, or 1 - 1/u^2), so 1/w = re - i*im.
		var re, im *RationalFunc
		switch ext.Type {
		case ExtensionArcsin:
			re, im = du.Div(deriv), u
		case ExtensionArccos:
			re, im = u, du.Neg().Div(deriv)
		case ExtensionArcsec:
			re, im = rationalOne.Div(u), du.Div(u.Mul(u).Mul(deriv))
		case ExtensionArccsc:
			re, im = du.Neg().Div(u.Mul(u).Mul(deriv)), rationalOne.Div(u)
		default:
			continue
		}
		w := re.Add(iRF.Mul(im)).Simplify()
		wInv := re.Sub(iRF.Mul(im)).Simplify()
		if !IsZeroInField(w.Mul(wInv).Sub(rationalOne).Simplify(), df) {
			wInv = nil
		}
		iDeriv := deriv.Mul(iRF)
		dw := df.DerivOp.DerivRationalFunc(w)
		if w.IsZero() || dw == nil || !IsZeroInField(dw.Sub(iDeriv.Mul(w)).Simplify(), df) {
			continue
		}
		terms = append(terms, structureTheoremBasisTerm{
			ext:            ext,
			primitive:      NewRationalFunc(NewPolyVar(ext.Var), polyOne).Mul(iRF),
			deriv:          iDeriv,
			expValue:       w,
			expValueInv:    wInv,
			imaginaryAngle: true,
		})
	}
	return terms
}

// solveExpStructureSystem solves (9.9), Db = Σ r_i·deriv_i with r_i ∈ Q, over the basis terms.
// Both sides are reduced modulo the field and, when √−1 ∈ Const(df), √−1 is moved out of every
// denominator (rationalizeImaginaryUnit), so the coefficient comparison that treats i as an
// indeterminate decides the identity over Q(i): with i-free denominators and numerators of degree
// ≤ 1 in i, an identity in K holds iff it holds coefficientwise. ok is true only for a solution
// whose combination equals Db exactly in the field. The completeness argument needs the tower's
// algebraic generators to have minimal polynomials free of i (true for every generator this file
// adjoins: its radicand 1+u² is i-free); with i inside a minimal polynomial the solve stays sound
// but may miss a solution.
func solveExpStructureSystem(db *RationalFunc, terms []structureTheoremBasisTerm, df *DifferentialField) ([]*RationalFunc, bool, error) {
	if db == nil || df == nil || len(terms) == 0 {
		return nil, false, nil
	}
	iVar := imaginaryUnitConstantVar(df)
	normalize := func(r *RationalFunc) (*RationalFunc, error) {
		reduced, err := ReduceRationalFuncModuloField(r, df)
		if err != nil {
			return nil, err
		}
		if iVar == "" {
			return reduced, nil
		}
		return rationalizeImaginaryUnit(reduced, iVar, df)
	}
	target, err := normalize(db)
	if err != nil {
		return nil, false, err
	}
	derivs := make([]*RationalFunc, len(terms))
	for i, term := range terms {
		if derivs[i], err = normalize(term.deriv); err != nil {
			return nil, false, err
		}
	}
	coeffs, ok, err := solveConstantLinearCombinationRFQ(target, derivs)
	if err != nil || !ok {
		return nil, false, err
	}
	sum := rationalZero
	for i, c := range coeffs {
		if c != nil && !c.IsZero() {
			sum = sum.Add(terms[i].deriv.Mul(c))
		}
	}
	if !IsZeroInField(sum.Sub(db).Simplify(), df) {
		return nil, false, nil
	}
	return coeffs, true, nil
}

// rationalizeImaginaryUnit rewrites r = N/D with D containing i (i² = −1) as N·D̄/(D·D̄), D̄ = D
// with i → −i, reduced modulo the field. D·D̄ is invariant under i → −i, so after reduction it is
// free of i. r is returned unchanged when D is already free of i.
func rationalizeImaginaryUnit(r *RationalFunc, iVar string, df *DifferentialField) (*RationalFunc, error) {
	if r == nil || r.Den == nil || !polyMVContainsVar(r.Den, iVar) {
		return r, nil
	}
	minusI := NewRationalFunc(NewPolyVar(iVar).Neg(), polyOne)
	conj, err := substitutePolyMV(r.Den, map[string]*RationalFunc{iVar: minusI})
	if err != nil {
		return nil, fmt.Errorf("rationalizeImaginaryUnit: %w", err)
	}
	num, err := ReduceRationalFuncModuloField(NewRationalFunc(r.Num, polyOne).Mul(conj), df)
	if err != nil {
		return nil, err
	}
	den, err := ReduceRationalFuncModuloField(NewRationalFunc(r.Den, polyOne).Mul(conj), df)
	if err != nil {
		return nil, err
	}
	if den == nil || den.IsZero() {
		return r, nil
	}
	return num.Div(den).Simplify(), nil
}

// readImaginaryArctanExponent recognises b = r·i·arctan(u) with r a nonzero rational literal
// coefficient and u provably real for real symbols. It returns r and u (with hyperbolic calls of x
// expanded).
func (fb *FieldBuilder) readImaginaryArctanExponent(b ast.Expr) (*big.Rat, ast.Expr, bool) {
	scale := big.NewRat(1, 1)
	var factors []ast.Expr
	if !collectRationalScaledFactors(b, scale, &factors) || scale.Sign() == 0 || len(factors) != 2 {
		return nil, nil, false
	}
	var arg ast.Expr
	units := 0
	for _, f := range factors {
		if im, ok := pureImaginaryLiteral(f); ok {
			// The parser reads i (and 2*i, ...) as a complex literal 0 + im*i.
			scale.Mul(scale, im)
			units++
			continue
		}
		switch {
		case fb.isImaginaryUnitAST(f):
			units++
		case isArctanCallAST(f):
			if arg != nil {
				return nil, nil, false
			}
			arg = f.(*ast.CallExpr).Args[0]
		default:
			return nil, nil, false
		}
	}
	if units != 1 || arg == nil {
		return nil, nil, false
	}
	// Hyperbolic calls of x are built from their exp definitions everywhere in buildExp (never as the
	// derivative-0 placeholder, Ferratica-il1w7); u must be read the same way.
	if expanded, changed := fb.expandBaseVarHyperbolicCalls(arg); changed {
		arg = expanded
	}
	if !containsVariable(arg, fb.baseVar) || fb.exprMentionsImaginaryUnit(arg) || !isProvablyRealValuedExpr(arg) {
		return nil, nil, false
	}
	return scale, arg, true
}

// pureImaginaryLiteral reads a complex literal 0 + im*i (the parser's i, 2*i, ...), returning im.
// The parts are binary floats, so only an imaginary part with a small power-of-two denominator is
// accepted: a rounded value such as a folded i/3 has a denominator near 2^128 and is refused.
func pureImaginaryLiteral(e ast.Expr) (*big.Rat, bool) {
	c, ok := e.(*ast.ComplexLiteral)
	if !ok || c == nil || c.Imag == nil || (c.Real != nil && c.Real.Sign() != 0) || c.Imag.Sign() == 0 {
		return nil, false
	}
	im, acc := c.Imag.Rat(nil)
	if acc != big.Exact || im == nil || im.Denom().BitLen() > maxImaginaryLiteralDenominatorBits {
		return nil, false
	}
	return im, true
}

// maxImaginaryLiteralDenominatorBits bounds the binary denominator of an accepted imaginary
// literal (2^16): a guard against reading a rounded float as an exact rational, not a limit on r.
const maxImaginaryLiteralDenominatorBits = 17

// isImaginaryUnitAST reports whether e is the builder's imaginary unit symbol.
func (fb *FieldBuilder) isImaginaryUnitAST(e ast.Expr) bool {
	s, ok := e.(*ast.Symbol)
	if !ok || s == nil {
		return false
	}
	if fb.imagVar != "" && s.Name == fb.imagVar {
		return true
	}
	return (s.Name == "i" || s.Name == "I") && s.Name != fb.baseVar
}

// isArctanCallAST reports whether e is arctan(u) or atan(u).
func isArctanCallAST(e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok || c == nil || c.Callee == nil || len(c.Args) != 1 {
		return false
	}
	name := strings.ToLower(strings.TrimSpace(c.Callee.Name))
	return name == "arctan" || name == "atan"
}

// rewriteImaginaryAngleExpBeforeSplit runs the structure rewrite on the whole exponent b before
// buildExp splits exp(n*g) into exp(g)^n. It acts only when √−1 is a constant and the tower has an
// arctangent or tangent, where an INTEGER multiple can be an element of K although the split
// factor is not: exp(2i·a) = (1+i·tan a)/(1−i·tan a), but exp(i·a) has degree 2 over K(tan a).
func (fb *FieldBuilder) rewriteImaginaryAngleExpBeforeSplit(b ast.Expr) (*RationalFunc, bool, error) {
	if fb == nil || fb.Field == nil {
		return nil, false, nil
	}
	if imaginaryUnitConstantVar(fb.Field) == "" && !fb.exprMentionsImaginaryUnit(b) {
		return nil, false, nil
	}
	// Build first: the exponent may itself adjoin the angle (exp(2*i*arctan(sqrt(x)))).
	argRat, err := fb.Build(b)
	if err != nil {
		return nil, false, fmt.Errorf("exp argument: %w", err)
	}
	argRat = argRat.Simplify()
	if imaginaryUnitConstantVar(fb.Field) == "" || !fieldHasAngleGenerator(fb.Field) || IsConstantInField(argRat, fb.Field) {
		return nil, false, nil
	}
	return fb.tryRewriteExpWithStructure(argRat)
}

// fieldHasAngleGenerator reports whether the tower has an arctangent, arccotangent or tangent.
func fieldHasAngleGenerator(df *DifferentialField) bool {
	for _, ext := range df.Extensions {
		if ext != nil && (ext.Type == ExtensionArctan || ext.Type == ExtensionArccot || ext.Type == ExtensionTan) {
			return true
		}
	}
	return false
}

// exprMentionsImaginaryUnit reports whether e contains i as a symbol or as a complex literal with
// a nonzero imaginary part.
func (fb *FieldBuilder) exprMentionsImaginaryUnit(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.ComplexLiteral:
		return n != nil && n.Imag != nil && n.Imag.Sign() != 0
	case *ast.Symbol:
		return fb.isImaginaryUnitAST(n)
	case *ast.UnaryExpr:
		return n != nil && fb.exprMentionsImaginaryUnit(n.Expr)
	case *ast.BinaryExpr:
		return n != nil && (fb.exprMentionsImaginaryUnit(n.Left) || fb.exprMentionsImaginaryUnit(n.Right))
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		for _, a := range n.Args {
			if fb.exprMentionsImaginaryUnit(a) {
				return true
			}
		}
	}
	return false
}

// rewriteExpImaginaryArctan builds exp(r·i·arctan(u)), r an integer and u real, as
// (1+i·u)^r·(1+u²)^(−r/2) (see the file comment for the identity and its branches), and declines a
// non-integer r with errImaginaryArctanRadicalIndex. ok is false when the exponent does not have
// that shape.
func (fb *FieldBuilder) rewriteExpImaginaryArctan(b ast.Expr) (*RationalFunc, bool, error) {
	r, u, ok := fb.readImaginaryArctanExponent(b)
	if !ok {
		return nil, false, nil
	}
	if !r.IsInt() {
		// CLAUDE.md §7 override, see the file comment: a radical of index q ≥ 3 is declined.
		return nil, false, fmt.Errorf("%w: exp(%s) = ((1+i*u)/(1-i*u))^(%s) with u = %s",
			errImaginaryArctanRadicalIndex, formatExpr(b), new(big.Rat).Quo(r, big.NewRat(2, 1)).RatString(), formatExpr(u))
	}
	iVar, err := fb.ensureImaginaryUnit()
	if err != nil {
		return nil, false, err
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	onePlusIU := &ast.BinaryExpr{Op: ast.BinaryAdd, Left: one, Right: ast.NewMul(ast.NewVariable(iVar), u)}
	onePlusU2 := &ast.BinaryExpr{Op: ast.BinaryAdd, Left: one,
		Right: &ast.BinaryExpr{Op: ast.BinaryPow, Left: u, Right: ast.NewNumberLiteral(big.NewRat(2, 1))}}
	if odd := new(big.Int).Rem(r.Num(), big.NewInt(2)).Sign() != 0; odd {
		// For odd r the value carries sqrt(1+u²). When 1+u² = s² is a square in the field, the principal
		// sqrt is |s|, so exp(i*arctan(u)) = sign(s)*(1+i*u)/s is only piecewise an element of K; the
		// radical builder would read sqrt(s²) as s (right only where s > 0). Decline instead.
		base, err := fb.Build(onePlusU2)
		if err != nil {
			return nil, false, fmt.Errorf("exp(%s): 1+u^2: %w", formatExpr(b), err)
		}
		if _, square, err := tryPerfectNthRootInField(base, 2, fb.sqrtSquareDetectionVar(base)); err != nil {
			return nil, false, err
		} else if square {
			return nil, false, fmt.Errorf("%w: exp(%s) with 1+u^2 = (%s) a square", errImaginaryArctanSquareRadicand, formatExpr(b), base)
		}
	}
	value := ast.NewMul(
		&ast.BinaryExpr{Op: ast.BinaryPow, Left: onePlusIU, Right: ast.NewNumberLiteral(new(big.Rat).Set(r))},
		&ast.BinaryExpr{Op: ast.BinaryPow, Left: onePlusU2, Right: ast.NewNumberLiteral(new(big.Rat).Quo(new(big.Rat).Neg(r), big.NewRat(2, 1)))},
	)
	res, err := fb.Build(value)
	if err != nil {
		return nil, false, fmt.Errorf("exp(%s) = %s: %w", formatExpr(b), formatExpr(value), err)
	}
	recordTowerExpOfImaginaryArctan(fb.Field, r, u, value, res)
	return res, true, nil
}
