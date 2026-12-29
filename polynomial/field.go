package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// ExtensionType defines the type of elementary extension.
type ExtensionType int

const (
	ExtensionBase ExtensionType = iota
	ExtensionLog
	ExtensionExp
	ExtensionTan
	ExtensionAlgebraic // Algebraic extension y where f(y) = 0 for some polynomial f
	ExtensionPrimitive // Generic primitive extension with specified derivative
	ExtensionArctan
	ExtensionArcsin
	ExtensionArccos
	ExtensionArcsec
	ExtensionArccsc
	ExtensionArccot
	ExtensionErf
	ExtensionEi
	ExtensionLi
	ExtensionSi
	ExtensionCi
	ExtensionLi2
	ExtensionClausen2
	ExtensionEllipticF
	ExtensionEllipticE
	ExtensionFresnelS
	ExtensionFresnelC
	ExtensionGammaInc
	ExtensionDigamma
	ExtensionPolyGamma
	ExtensionIncompleteBeta
	ExtensionTi2
)

// isElementaryMonomial reports a transcendental generator that is elementary over the field below it and
// that the builder adjoins only after the structure theorems (Bronstein, Ch. 9) show it independent. The
// inverse functions are arctangents of radicals, so they are primitives with an elementary integral.
func (t ExtensionType) isElementaryMonomial() bool {
	switch t {
	case ExtensionLog, ExtensionExp, ExtensionTan, ExtensionArctan, ExtensionArccot,
		ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc:
		return true
	}
	return false
}

// Extension represents a single step in the differential field tower.
// K_i = K_{i-1}(t)
type Extension struct {
	Var         string         // The variable name "t"
	Type        ExtensionType  // Log, Exp, Tan, or Algebraic
	Operand     *RationalFunc  // The argument f in ln(f) or exp(f). Element of K_{i-1}.
	Deriv       *RationalFunc  // D(t) computed from the structure theorem. Element of K_{i-1}[t] (usually).
	MinimalPoly *PolyOverField // For algebraic extensions: the minimal polynomial f(t) = 0
	// OpenDerivative marks a symbol that stands for a function whose derivative is NOT in this field:
	// the successor PolyGamma(n+1, u) of a built PolyGamma(n, u), or the contiguous Kummer function of a
	// built one. Deriv is zero only as a placeholder. A result that contains the symbol was differentiated
	// with a false derivation, so Integrate declines it (Ferratica-ghs4w). Code that copies an
	// Extension must copy this flag.
	OpenDerivative bool
}

// openPlaceholderVars lists the generators whose true derivative is not in the field, in tower order.
func (f *DifferentialField) openPlaceholderVars() []string {
	if f == nil {
		return nil
	}
	var out []string
	for _, ext := range f.Extensions {
		if ext != nil && ext.OpenDerivative {
			out = append(out, ext.Var)
		}
	}
	return out
}

// ConstantFieldSpec describes the constant field of a differential field.
// For most cases, Const(K) = ℚ, but extensions like ℚ(√2) are supported.
type ConstantFieldSpec struct {
	// AlgebraicConstants lists algebraic numbers in Const(K).
	// Each is represented by its minimal polynomial and a chosen root.
	AlgebraicConstants []*AlgebraicNumber

	// CombinedMinPoly is the minimal polynomial of the primitive element
	// when multiple algebraic constants are present (for future use).
	CombinedMinPoly *PolyMV

	// ConstVar is the variable name used to represent the algebraic constant
	// (e.g., "α" for √2 where α² = 2).
	ConstVar string
}

// DifferentialField represents a differential field K = Q(x, t_1, ..., t_n).
// It maintains the chain of extensions and the cumulative derivation operator.
type DifferentialField struct {
	BaseVar    string             // The base variable "x" (D(x) = 1)
	Extensions []*Extension       // The tower of extensions
	DerivOp    *DiffOperator      // The derivation operator covering all variables
	ConstField *ConstantFieldSpec // The constant field specification, nil means ℚ

	// FreeParameters tells the declared free parameters from the constants the builder names for
	// numbers; see ParameterRegistry. nil only makes a proof that needs it decline
	// (Ferratica-jxnaf). Shared with the builder and every derived field.
	FreeParameters *ParameterRegistry

	// CanonicalConstantArithmetic requests that exact K[x] arithmetic (Euclidean division,
	// gcd, subresultant PRS, resultants) keep every coefficient in its power-basis
	// representative rather than as a formal quotient a(alpha)/b(alpha).
	//
	// It must NOT be inferred from HasAlgebraicConstants(). The imaginary unit is registered
	// as an algebraic constant too (ensureImaginaryUnit adds i^2+1), so keying off that
	// predicate silently switches every complex integrand onto canonical arithmetic — which
	// changed results, not just timings: (a-i*a*x)^(5/4)/(a+i*a*x)^(9/4) then shipped an
	// answer that failed instantiation verification (TestTwoLinearRadicandQuotientTermination).
	//
	// It is set only by FieldBuilder.SetPromoteNumericRadicalsToConstantField, i.e. by a
	// caller that deliberately put a real numeric radical into the coefficient field and is
	// about to run Trager's residue machinery over it. Without canonical arithmetic that
	// path's resultant PRS swells on formal quotients and does not finish.
	CanonicalConstantArithmetic bool

	// AdjoinDependentPrimitivesForZeroTest makes AddPrimitiveExtension and AddArctanExtension adjoin a
	// primitive whose derivative is a combination of existing ones (structure theorem 9.4.1 / 9.3.2)
	// as a FREE symbol instead of refusing it. Only a builder that differentiates a candidate and tests
	// the difference against the integrand for zero sets it (radicalTransportCertifiesExactlyWith): a
	// difference that vanishes with the primitives free still vanishes under the specialization
	// t2 = sum c_i t_i + kappa (a ring homomorphism), so a zero certificate stays sound, and a missed
	// relation can only cost a certificate. arctan(x*sqrt(1-1/x^2)) next to asec(x), both with derivative
	// 1/(x^2*sqrt(1-1/x^2)), is the case (Ferratica-egnyy). Never set it for integration.
	AdjoinDependentPrimitivesForZeroTest bool

	// TopLevelRequest marks the ONE field object that a request's top-level integration call
	// (integrateExprExactCore, integrateStringInternalWithWork) hands to Integrate for the
	// request's whole integrand. Only on that field is it true that the request's public
	// cascade will see the same integrand again after the core; the algebraic bridge
	// (restoreGenusZeroPriorForBridge) uses it to decide whether it may hand back the generic
	// pipeline's outcome instead of a verified genus-0 pullback. It is NEVER copied: not by
	// GetSubField, not by cloneDifferentialField, not by any route that builds a field for a
	// descended or transformed integrand (Ferratica-v33p).
	TopLevelRequest bool

	// routeWork is the request-local context of the integration request this field serves, or
	// nil (direct library calls, fields built outside a request). It is set on the field handed
	// to Integrate by the exact core and by the heuristic string cascade, and carried by
	// cloneDifferentialField and GetSubField (a subfield belongs to the same request), by the
	// field the hyperbolic rewrite builds (carryRequestContext, Ferratica-ouwe9) and by the
	// radical-compositum routes to the fields they descend to (Ferratica-s3x40). Its
	// consumers are callAlgebraicIntegrator and the simple-radical adapter (radical_adapter.go,
	// Ferratica-e5gy2), which memoize the registered algebraic integrator per request
	// (algebraic_core_memo.go, Ferratica-vas6). It is NOT part of the field's
	// mathematical identity: the memo key renders the mathematical fields only, plus
	// TopLevelRequest, which the algebraic bridge reads (Ferratica-v33p).
	routeWork *integrationRouteWork

	// steps is the step recorder of a steps-mode derivation run (derivation.go,
	// Ferratica-6ebwt), or nil. Like routeWork it belongs to the request, not to the field's
	// mathematics: carried by cloneDifferentialField, GetSubField and the hyperbolic rewrite
	// (carryRequestContext), never part of a memo key, and nil everywhere outside the derivation
	// run, so recording never changes a result.
	steps *stepRecorder

	// faithful asks the integrator to follow the book's algorithms and skip the core's own
	// shortcuts (spec §4.1, Ferratica-l49qj); see isFaithful. Carried like steps.
	faithful bool

	// radicalReading records whether the builder read the radicals of the request's input exactly
	// on principal branches, decided on first use (nested_tower_branch_reading.go,
	// Ferratica-6nbz4). nil means nothing is recorded, which the nested-tower stage treats
	// as "not proved exact". Carried like routeWork; never part of a memo key, because it says how
	// the field came to be and not what it is.
	radicalReading *radicalReadingCheck

	// secondPresentation marks a field that the curve-presentation stage built for its inner call
	// (curve_presentation_hook.go, Ferratica-kxyhr). The stage does not act on such a
	// field, so it runs at most once per curve. Clones and subfields do not carry it: a clone is
	// a new presentation as far as the stage knows, and re-planning there is a fixed point.
	secondPresentation bool
}

// isFaithful reports whether the integrator must follow the book's algorithms and skip its own
// shortcuts: a steps-mode derivation run (a recorder is present) or IntegrateOptions.Faithful.
// It never holds in the shipped run.
func (df *DifferentialField) isFaithful() bool {
	return df != nil && (df.faithful || df.steps != nil)
}

// UseCanonicalConstantArithmetic reports whether exact K[x] arithmetic must canonicalize
// algebraic-constant coefficients for this field. See CanonicalConstantArithmetic.
func (f *DifferentialField) UseCanonicalConstantArithmetic() bool {
	return f != nil && f.CanonicalConstantArithmetic && f.HasAlgebraicConstants()
}

// NewDifferentialField creates a new base differential field Q(x) with D(x) = 1.
func NewDifferentialField(baseVar string) *DifferentialField {
	dOp := &DiffOperator{
		VarDeriv: make(map[string]*RationalFunc),
	}
	// D(x) = 1
	dOp.VarDeriv[baseVar] = NewRationalOne()

	return &DifferentialField{
		BaseVar:    baseVar,
		Extensions: []*Extension{},
		DerivOp:    dOp,
		ConstField: nil, // Default constant field is ℚ
	}
}

// GetLevel returns the extension level of a variable.
// 0 for base var, 1..n for extensions. -1 if unknown.
func (df *DifferentialField) GetLevel(v string) int {
	if v == df.BaseVar {
		return 0
	}
	for i, ext := range df.Extensions {
		if ext.Var == v {
			return i + 1
		}
	}
	return -1
}

// Contains checks if a variable is part of the field.
func (df *DifferentialField) Contains(v string) bool {
	return df.GetLevel(v) != -1
}

// GetExtension returns the extension for a given variable, or nil if not found.
func (df *DifferentialField) GetExtension(v string) *Extension {
	for _, ext := range df.Extensions {
		if ext.Var == v {
			return ext
		}
	}
	return nil
}

// GetTopExtension returns the most recent (top) extension, or nil if none exist.
func (df *DifferentialField) GetTopExtension() *Extension {
	if len(df.Extensions) == 0 {
		return nil
	}
	return df.Extensions[len(df.Extensions)-1]
}

// GetTopVariable returns the variable name of the top extension, or the base variable.
func (df *DifferentialField) GetTopVariable() string {
	if len(df.Extensions) == 0 {
		return df.BaseVar
	}
	return df.Extensions[len(df.Extensions)-1].Var
}

// SyncDerivationFromExtensions ensures DerivOp has derivative entries for the
// base variable and all extensions that already carry a defining derivative.
// This keeps differentiation robust when fields are copied/normalized and
// VarDeriv entries are missing even though Extension.Deriv is present.
func (df *DifferentialField) SyncDerivationFromExtensions() {
	if df == nil {
		return
	}
	if df.DerivOp == nil {
		df.DerivOp = &DiffOperator{VarDeriv: make(map[string]*RationalFunc)}
	}
	if df.DerivOp.VarDeriv == nil {
		df.DerivOp.VarDeriv = make(map[string]*RationalFunc)
	}
	if df.BaseVar != "" {
		if dBase, ok := df.DerivOp.VarDeriv[df.BaseVar]; !ok || dBase == nil {
			df.DerivOp.VarDeriv[df.BaseVar] = rationalOne
		}
	}
	for _, ext := range df.Extensions {
		if ext == nil || ext.Var == "" || ext.Deriv == nil {
			continue
		}
		if dVar, ok := df.DerivOp.VarDeriv[ext.Var]; !ok || dVar == nil {
			df.DerivOp.VarDeriv[ext.Var] = ext.Deriv
		}
	}
}

// GetSubField returns a view of the field without the top extension.
// This is useful when solving equations in the coefficient field.
// Returns nil if there are no extensions (we're already at the base field).
func (df *DifferentialField) GetSubField() *DifferentialField {
	if df == nil {
		return nil
	}
	if len(df.Extensions) == 0 {
		return nil
	}

	// Create a new field with one fewer extension.
	//
	// ConstField and CanonicalConstantArithmetic are carried over VERBATIM. Dropping the top
	// extension of the tower removes a monomial or algebraic GENERATOR; it does not change the
	// field of CONSTANTS, so a subfield of Q(c1)(x, y2) still has c1 among its constants. Omitting
	// them made every subfield claim Const(K) = Q while its coefficients still mentioned c1, and
	// downstream arithmetic then treated c1 as a free variable.
	//
	// Measured consequence (Ferratica-a69e): int(x/((x+sqrt(3))*sqrt(x^4+x+1)), x) produced
	// no output. rischDEQuadratic hands RischDEGeneral this subfield, and the field lineage showed
	// HasAlgConst=true at completeLogPartWithExactRemainder becoming HasAlgConst=false one frame
	// later, with "coefficient variables present: c1^2" — unreduced powers of the constant. The
	// weak normalizer's gcd then ran Euclid over Q(c1) as a rational FUNCTION field, compounding
	// coefficient degree every step: 0.06s of real work that did not finish.
	//
	// The policy flag is inherited rather than recomputed on purpose. CanonicalConstantArithmetic
	// documents that it "must NOT be inferred from HasAlgebraicConstants()", so the subfield takes
	// exactly the parent's decision instead of forming its own.
	subField := &DifferentialField{
		BaseVar:    df.BaseVar,
		Extensions: make([]*Extension, len(df.Extensions)-1),
		DerivOp: &DiffOperator{
			VarDeriv: make(map[string]*RationalFunc),
		},
		ConstField:                           df.ConstField,
		FreeParameters:                       df.FreeParameters,
		CanonicalConstantArithmetic:          df.CanonicalConstantArithmetic,
		AdjoinDependentPrimitivesForZeroTest: df.AdjoinDependentPrimitivesForZeroTest,
		routeWork:                            df.routeWork, // same request
		steps:                                df.steps,     // same derivation run
		faithful:                             df.faithful,
		radicalReading:                       df.radicalReading, // the same generators, read the same way
	}

	// Copy the base derivative
	subField.DerivOp.VarDeriv[df.BaseVar] = df.DerivOp.VarDeriv[df.BaseVar]

	// Copy all extensions except the top one
	for i := 0; i < len(df.Extensions)-1; i++ {
		subField.Extensions[i] = df.Extensions[i]
		subField.DerivOp.VarDeriv[df.Extensions[i].Var] = df.DerivOp.VarDeriv[df.Extensions[i].Var]
	}

	return subField
}

// D computes the differential d(f) of a rational function f ∈ K.
// This implements the fundamental derivation d: K → Ω_{K/C} from Bronstein Section 9.1.
//
// For f = p/q, we use the quotient rule:
// d(p/q) = (q·dp - p·dq) / q²
//
// The result is an element of the module of differentials Ω.
func (df *DifferentialField) D(f *RationalFunc) *Differential {
	if f == nil || f.IsZero() {
		return DifferentialZero()
	}

	// For a polynomial, we use the chain rule on each variable
	dNum := df.dPoly(f.Num)
	dDen := df.dPoly(f.Den)

	// If f is just a polynomial (denominator is 1), return dNum
	if f.Den.IsOne() {
		return dNum
	}

	// Quotient rule: d(p/q) = (q·dp - p·dq) / q²
	q := NewRationalFunc(f.Den, polyOne)
	p := NewRationalFunc(f.Num, polyOne)
	qSquared := q.Mul(q)

	// q · dp
	term1 := dNum.Mul(q)
	// p · dq
	term2 := dDen.Mul(p)
	// (q·dp - p·dq) / q²
	numerator := term1.Sub(term2)

	// Divide each coefficient by q²
	result := &Differential{
		Terms: make([]DifferentialTerm, len(numerator.Terms)),
	}
	for i, term := range numerator.Terms {
		result.Terms[i] = DifferentialTerm{
			Coeff:    term.Coeff.Div(qSquared).Simplify(),
			Variable: term.Variable,
		}
	}
	return result.Simplify()
}

// dPoly computes the differential of a polynomial.
// d(Σ aᵢ xⁿⁱ) = Σ aᵢ · d(xⁿⁱ) = Σ aᵢ · nᵢ · xⁿⁱ⁻¹ · dx
//
// For multivariate polynomials, each variable contributes a term.
func (df *DifferentialField) dPoly(p *PolyMV) *Differential {
	if p == nil || p.IsZero() {
		return DifferentialZero()
	}

	result := DifferentialZero()

	// Get all variables in the polynomial
	vars := collectPolyVariables(p)

	// For each variable v in the polynomial, compute ∂p/∂v · d(v)
	for _, v := range vars {
		partialDeriv := partialDerivative(p, v)
		if partialDeriv == nil || partialDeriv.IsZero() {
			continue
		}
		coeff := NewRationalFunc(partialDeriv, polyOne)
		term := NewDifferential(coeff, v)
		result = result.Add(term)
	}

	return result.Simplify()
}

// collectVariables returns all variables appearing in a polynomial.
func collectPolyVariables(p *PolyMV) []string {
	if p == nil {
		return nil
	}
	vars := make(map[string]bool)
	collectPolyVariablesHelper(p, vars)
	result := make([]string, 0, len(vars))
	for v := range vars {
		result = append(result, v)
	}
	sort.Strings(result)
	return result
}

func collectPolyVariablesHelper(p *PolyMV, vars map[string]bool) {
	if p == nil || p.IsZero() {
		return
	}
	if p.IsConstant() {
		return
	}
	vars[p.Var] = true
	for t := p.Head; t != nil; t = t.Next {
		collectPolyVariablesHelper(t.Coeff, vars)
	}
}

// partialDerivative computes ∂p/∂v for polynomial p and variable v.
func partialDerivative(p *PolyMV, v string) *PolyMV {
	if p == nil || p.IsZero() {
		return polyZero
	}

	if p.IsConstant() {
		return polyZero
	}

	if p.Var == v {
		// This polynomial is in variable v: differentiate normally
		result := polyZero
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp == 0 {
				continue // Constant term has zero derivative
			}
			// d(coeff * v^n) / dv = n * coeff * v^(n-1)
			nCoeff := NewPolyConst(big.NewRat(int64(t.Exp), 1))
			coeffTerm := t.Coeff.Mul(nCoeff)
			if t.Exp == 1 {
				result = result.Add(coeffTerm)
			} else {
				vPow := &PolyMV{
					Var:  v,
					Head: &TermMV{Exp: t.Exp - 1, Coeff: coeffTerm},
				}
				result = result.Add(vPow)
			}
		}
		return result
	}

	// Variable is in the coefficients - apply chain rule
	result := polyZero
	for t := p.Head; t != nil; t = t.Next {
		derivCoeff := partialDerivative(t.Coeff, v)
		if derivCoeff == nil || derivCoeff.IsZero() {
			continue
		}
		// ∂(coeff * p.Var^n) / ∂v = (∂coeff/∂v) * p.Var^n
		term := &PolyMV{
			Var:  p.Var,
			Head: &TermMV{Exp: t.Exp, Coeff: derivCoeff},
		}
		result = result.Add(term)
	}
	return result
}

// AddLogExtension adds a logarithmic extension t = ln(f) to the field.
// This is a convenience wrapper around ConstructElementaryExtension.
//
// Parameters:
//   - f: The argument of ln, must be a non-zero element of the current field
//   - varName: Name for the new variable t
//
// Returns an error if:
//   - f is zero (ln(0) is undefined)
//   - varName already exists in the field
//   - The extension violates the Risch structure theorems (not yet fully implemented)
func (df *DifferentialField) AddLogExtension(f *RationalFunc, varName string) error {
	return df.ConstructElementaryExtension(ExtensionLog, f, varName)
}

// logMonomialCertificate records that the structure-theorem check found no r_i in Q with
// Σ r_i Dt_i + Σ r_i Da_i = Da/a over the field it was computed for (Bronstein Corollary
// 9.3.1(i), printed p.284), so t = log(a) is a monomial over that field (algorithm on printed
// p.285, Theorem 5.1.1). Only FieldBuilder.rewriteOrCertifyLog creates one; it is tied to the
// field and the tower height it was computed for.
type logMonomialCertificate struct {
	field          *DifferentialField
	extensionCount int
	operand        *RationalFunc
}

func newLogMonomialCertificate(df *DifferentialField, operand *RationalFunc) *logMonomialCertificate {
	if df == nil || operand == nil {
		return nil
	}
	return &logMonomialCertificate{field: df, extensionCount: len(df.Extensions), operand: operand}
}

// adjoinCertifiedLogMonomial adds the logarithmic monomial t = ln(f) for the operand of cert.
//
// It replaces AddUncheckedLogExtension (Ferratica-0y53q.1), which adjoined log(x^3)
// over log(x) as if it were a monomial although log(x^3) − 3·log(x) is a constant. The
// certificate must come from the structure-theorem check on THIS field at its CURRENT height,
// so a dependent logarithm can no longer be adjoined.
func (df *DifferentialField) adjoinCertifiedLogMonomial(cert *logMonomialCertificate, varName string) error {
	if cert == nil || cert.field != df || cert.extensionCount != len(df.Extensions) {
		return fmt.Errorf("log extension %s: no structure-theorem monomial certificate for the current field", varName)
	}
	if df.Contains(varName) {
		return fmt.Errorf("variable %s already exists in the field", varName)
	}
	f := cert.operand
	if f == nil || f.IsZero() {
		return fmt.Errorf("cannot take log of zero")
	}
	recordTowerLogMonomial(df, varName, f)
	Df := df.DerivOp.DerivRationalFunc(f)
	Dt := Df.Div(f)
	ext := &Extension{
		Var:     varName,
		Type:    ExtensionLog,
		Operand: f,
		Deriv:   Dt,
	}
	df.Extensions = append(df.Extensions, ext)
	df.DerivOp.VarDeriv[varName] = Dt
	return nil
}

// AddExpExtension adds an exponential extension t = exp(f) to the field.
// This is a convenience wrapper around ConstructElementaryExtension.
//
// Parameters:
//   - f: The argument of exp, an element of the current field
//   - varName: Name for the new variable t
//
// Returns an error if:
//   - varName already exists in the field
//   - The extension violates the Risch structure theorems (not yet fully implemented)
func (df *DifferentialField) AddExpExtension(f *RationalFunc, varName string) error {
	return df.ConstructElementaryExtension(ExtensionExp, f, varName)
}

// AddTanExtension adds a tangent extension t = tan(f) to the field, or returns tan(f) as an
// element of the field when it is not a monomial. For tan, Dt = (1 + t²)·Df.
//
// The decision is the full tangent structure theorem (Bronstein Theorem 9.3.2(ii) and
// Corollary 9.3.2(iv), printed pp.288-292; see tangent_structure.go): when (9.15) has a solution,
// f = Σ r_i θ_i + c over the tangent and arctangent angles θ_i. With integer r_i the returned
// substitution is the multiple-angle/addition-formula rational function of the tan θ_i and
// tan(c). Otherwise the extension is REFUSED with an error wrapping ErrTangentNotRepresentable
// (a tangent would have to be re-based on a smaller angle, which only FieldBuilder can do, or
// tan(f) is algebraic of degree > 1 over the field). A dependent tangent is never adjoined
// (Ferratica-0y53q.2).
//
// Returns:
//   - subst: If non-nil, tan(f) expressed as an element of the current field
//   - extVar: The variable name of the created extension (empty if substitution returned)
//   - err: Error if operation fails or the dependent tangent is not representable
func (df *DifferentialField) AddTanExtension(f *RationalFunc, varName string) (*RationalFunc, string, error) {
	if df.Contains(varName) {
		return nil, "", fmt.Errorf("variable %s already exists in the field", varName)
	}

	Df := df.DerivOp.DerivRationalFunc(f)
	if Df == nil || IsZeroInField(Df.Simplify(), df) {
		// tan(constant) is a new CONSTANT (Dt = 0), not a monomial candidate.
		df.appendTanExtension(f, varName)
		return nil, varName, nil
	}

	dep, cert, err := analyzeTanStructure(f, df)
	if err != nil {
		return nil, "", fmt.Errorf("AddTanExtension: %w", err)
	}
	if dep != nil {
		subst, err := dep.rationalTangent(func(c *RationalFunc) (tanPair, error) {
			shiftTan, err := df.ensureTanOfConstant(c, varName)
			if err != nil {
				return tanPair{}, err
			}
			return tanPair{p: shiftTan, q: rationalOne}, nil
		})
		if err != nil {
			return nil, "", fmt.Errorf("AddTanExtension: tan(%s): %w", f.String(), err)
		}
		recordTowerTanRewrite(df, f, dep, subst)
		return subst, "", nil
	}
	if err := df.adjoinCertifiedTanMonomial(cert, varName); err != nil {
		return nil, "", err
	}
	return nil, varName, nil
}

func (df *DifferentialField) ensureTanOfConstant(constantArg *RationalFunc, hintVar string) (*RationalFunc, error) {
	if constantArg == nil {
		return nil, fmt.Errorf("ensureTanOfConstant: nil argument")
	}
	if !IsConstantWithDerivation(constantArg, df.DerivOp) {
		return nil, fmt.Errorf("ensureTanOfConstant: argument is not constant in field")
	}

	// Reuse existing tan(constantArg) extension if present.
	for _, ext := range df.Extensions {
		if ext == nil || ext.Type != ExtensionTan || ext.Operand == nil {
			continue
		}
		diff := ext.Operand.Sub(constantArg).Simplify()
		if IsZeroInField(diff, df) {
			return NewRationalFunc(NewPolyVar(ext.Var), polyOne), nil
		}
	}

	// Add tan(constantArg) as a zero-derivative tangent extension.
	shiftVar := df.nextAvailableVarName("uconst", hintVar)
	if _, _, err := df.AddTanExtension(constantArg, shiftVar); err != nil {
		return nil, err
	}
	return NewRationalFunc(NewPolyVar(shiftVar), polyOne), nil
}

func (df *DifferentialField) nextAvailableVarName(prefix, hint string) string {
	candidate := strings.TrimSpace(hint) + "_c"
	if candidate != "_c" && !df.Contains(candidate) {
		return candidate
	}
	base := strings.TrimSpace(prefix)
	if base == "" {
		base = "uconst"
	}
	for i := 1; ; i++ {
		cand := fmt.Sprintf("%s%d", base, i)
		if !df.Contains(cand) {
			return cand
		}
	}
}

// AddArctanExtension adds an arctangent extension t = arctan(f) to the field.
// For arctan, we have Dt = Df / (1 + f²).
//
// Parameters:
//   - f: The argument of arctan, an element of the current field
//   - varName: Name for the new variable t
func (df *DifferentialField) AddArctanExtension(f *RationalFunc, varName string) error {
	if df.Contains(varName) {
		return fmt.Errorf("variable %s already exists in the field", varName)
	}

	// Check structure theorem dependency (Real Risch Theorem 9.3.2)
	deps, err := CheckArctanDependency(f, df)
	if err != nil {
		return fmt.Errorf("AddArctanExtension: dependency check failed: %w", err)
	}
	if deps != nil && len(deps) > 0 && !df.AdjoinDependentPrimitivesForZeroTest {
		var depNames []string
		for _, dep := range deps {
			depNames = append(depNames, dep.Var)
		}
		return fmt.Errorf("arctan(%v) is algebraically dependent on existing extensions: %v", f, depNames)
	}

	// Compute D(t) = D(f) / (1 + f²)
	Df := df.DerivOp.DerivRationalFunc(f)
	fSquared := f.Mul(f)
	onePlusFSq := rationalOne.Add(fSquared)
	Dt := Df.Div(onePlusFSq)

	ext := &Extension{
		Var:     varName,
		Type:    ExtensionArctan,
		Operand: f,
		Deriv:   Dt,
	}

	df.Extensions = append(df.Extensions, ext)
	df.DerivOp.VarDeriv[varName] = Dt

	return nil
}

// AddPrimitiveExtension adds a primitive extension t with a specified derivative D(t) = deriv.
// This is useful for inverse trigonometric extensions and general special functions
// (Ei, li, erf, etc.) whose derivatives are rational in existing elements.
//
// Per the Rothstein-Caviness Structure Theorem (9.4.1), a new primitive is rejected
// if its derivative is a Q-linear combination of existing primitive derivatives.
func (df *DifferentialField) AddPrimitiveExtension(deriv *RationalFunc, varName string) error {
	if df.Contains(varName) {
		return fmt.Errorf("variable %s already exists in the field", varName)
	}
	if deriv == nil {
		return fmt.Errorf("derivative for primitive extension cannot be nil")
	}

	// Check structure theorem dependency (Rothstein-Caviness Theorem 9.4.1)
	deps, err := CheckPrimitiveDependency(deriv, df)
	if err != nil {
		return fmt.Errorf("AddPrimitiveExtension: dependency check failed: %w", err)
	}
	if len(deps) > 0 && !df.AdjoinDependentPrimitivesForZeroTest {
		return fmt.Errorf("primitive with D=%v is algebraically dependent on existing extension: %s",
			deriv, deps[0].Var)
	}

	ext := &Extension{
		Var:   varName,
		Type:  ExtensionPrimitive,
		Deriv: deriv,
	}

	df.Extensions = append(df.Extensions, ext)
	df.DerivOp.VarDeriv[varName] = deriv
	return nil
}

// AddAlgebraicExtension adds an algebraic extension y defined by minimalPoly(y) = 0.
// The derivation is extended using the implicit function theorem:
// If f(x, y) = 0, then Dy = -f_x / f_y
//
// Parameters:
//   - minimalPoly: The monic irreducible polynomial f(y) in the current field
//   - varName: Name for the new variable y
func (df *DifferentialField) AddAlgebraicExtension(minimalPoly *PolyOverField, varName string) error {
	if df.Contains(varName) {
		return fmt.Errorf("variable %s already exists in the field", varName)
	}

	if minimalPoly == nil || minimalPoly.IsZero() {
		return fmt.Errorf("minimal polynomial cannot be zero")
	}

	// Compute D(y) using the implicit function theorem:
	// If M(x, y) = 0, then D(M) = M_x + M_y * Dy = 0
	// So Dy = -M_x / M_y

	// M_y = d(minimalPoly)/d(varName) - the formal derivative w.r.t. y
	My, err := minimalPoly.Differentiate()
	if err != nil {
		return fmt.Errorf("failed to compute M_y: %w", err)
	}

	// M_x = sum of (dCoeff/dx * y^i) for each term
	// This requires differentiating each coefficient w.r.t. the base variable
	Mx := NewPolyOverFieldZero()
	if minimalPoly.Const != nil {
		dConst := df.DerivOp.DerivRationalFunc(minimalPoly.Const)
		Mx = Mx.Add(NewPolyOverFieldConst(dConst))
	}
	for t := minimalPoly.Head; t != nil; t = t.Next {
		dCoeff := df.DerivOp.DerivRationalFunc(t.Coeff)
		term := NewPolyOverFieldMonomial(varName, dCoeff, t.Exp)
		Mx = Mx.Add(term)
	}

	// Dy = -Mx / My
	// This is a RationalFunc over the polynomial ring
	// We express it as a rational function in y with coefficients in k(x)
	negMx := Mx.Neg()
	negMxRF, convErr := polyOverFieldToRationalFuncMultivariate(negMx)
	if convErr != nil || negMxRF == nil {
		return fmt.Errorf("failed to convert -M_x to multivariate rational form: %w", convErr)
	}
	myRF, convErr := polyOverFieldToRationalFuncMultivariate(My)
	if convErr != nil || myRF == nil || myRF.IsZero() {
		if convErr != nil {
			return fmt.Errorf("failed to convert M_y to multivariate rational form: %w", convErr)
		}
		return fmt.Errorf("failed to convert M_y to multivariate rational form: zero denominator")
	}
	Dy := negMxRF.Div(myRF).Simplify()

	ext := &Extension{
		Var:         varName,
		Type:        ExtensionAlgebraic,
		MinimalPoly: minimalPoly,
		Deriv:       Dy,
	}

	df.Extensions = append(df.Extensions, ext)
	df.DerivOp.VarDeriv[varName] = Dy

	return nil
}

// String returns a human-readable description of the field tower.
// displayTower names the field for a trace title by its generators, ℚ(x)(t2)(t1), each of which the
// Field Tower lines define. String's "(ln t2)(exp t1)" read as the log and exp OF the generators
// (steps-mode spec F5, Ferratica-ducgu).
func (df *DifferentialField) displayTower() string {
	var b strings.Builder
	b.WriteString("ℚ(" + df.BaseVar + ")")
	for _, ext := range df.Extensions {
		if ext != nil {
			b.WriteString("(" + ext.Var + ")")
		}
	}
	return b.String()
}

func (df *DifferentialField) String() string {
	result := fmt.Sprintf("Q(%s)", df.BaseVar)
	for _, ext := range df.Extensions {
		switch ext.Type {
		case ExtensionLog:
			result += fmt.Sprintf("(ln %s)", ext.Var)
		case ExtensionExp:
			result += fmt.Sprintf("(exp %s)", ext.Var)
		case ExtensionTan:
			result += fmt.Sprintf("(tan %s)", ext.Var)
		case ExtensionAlgebraic:
			result += fmt.Sprintf("(alg %s)", ext.Var)
		case ExtensionPrimitive:
			result += fmt.Sprintf("(prim %s)", ext.Var)
		case ExtensionArctan:
			result += fmt.Sprintf("(arctan %s)", ext.Var)
		case ExtensionArcsin:
			result += fmt.Sprintf("(arcsin %s)", ext.Var)
		case ExtensionArccos:
			result += fmt.Sprintf("(arccos %s)", ext.Var)
		case ExtensionArcsec:
			result += fmt.Sprintf("(arcsec %s)", ext.Var)
		case ExtensionArccsc:
			result += fmt.Sprintf("(arccsc %s)", ext.Var)
		case ExtensionArccot:
			result += fmt.Sprintf("(arccot %s)", ext.Var)
		case ExtensionErf:
			result += fmt.Sprintf("(erf %s)", ext.Var)
		case ExtensionEi:
			result += fmt.Sprintf("(ei %s)", ext.Var)
		case ExtensionLi:
			result += fmt.Sprintf("(li %s)", ext.Var)
		case ExtensionSi:
			result += fmt.Sprintf("(si %s)", ext.Var)
		case ExtensionCi:
			result += fmt.Sprintf("(ci %s)", ext.Var)
		case ExtensionLi2:
			result += fmt.Sprintf("(li2 %s)", ext.Var)
		case ExtensionTi2:
			result += fmt.Sprintf("(ti2 %s)", ext.Var)
		case ExtensionClausen2:
			result += fmt.Sprintf("(cl2 %s)", ext.Var)
		case ExtensionEllipticF:
			result += fmt.Sprintf("(ellipticf %s)", ext.Var)
		case ExtensionEllipticE:
			result += fmt.Sprintf("(elliptice %s)", ext.Var)
		case ExtensionFresnelS:
			result += fmt.Sprintf("(fresnels %s)", ext.Var)
		case ExtensionFresnelC:
			result += fmt.Sprintf("(fresnelc %s)", ext.Var)
		case ExtensionGammaInc:
			result += fmt.Sprintf("(gammainc %s)", ext.Var)
		case ExtensionDigamma:
			result += fmt.Sprintf("(digamma %s)", ext.Var)
		case ExtensionPolyGamma:
			result += fmt.Sprintf("(polygamma %s)", ext.Var)
		case ExtensionIncompleteBeta:
			result += fmt.Sprintf("(incompletebeta %s)", ext.Var)
		default:
			result += fmt.Sprintf("(%s)", ext.Var)
		}
	}
	return result
}

// AddAlgebraicConstant adds an algebraic constant to the constant field.
// For example, to add √2 with minimal polynomial α² - 2 = 0:
//
//	field.AddAlgebraicConstant(x²-2, "α", 0)
//
// The varName is used internally to represent the algebraic constant,
// and rootIdx selects which root (for multiple roots of the minimal poly).
func (df *DifferentialField) AddAlgebraicConstant(minPoly *PolyMV, varName string, rootIdx int) error {
	if minPoly == nil || minPoly.IsZero() {
		return fmt.Errorf("minimal polynomial cannot be nil or zero")
	}
	if varName == "" {
		return fmt.Errorf("variable name cannot be empty")
	}

	// Create the algebraic number representation
	algNum := NewAlgebraicNumber(minPoly, NewPolyVar(varName), rootIdx)
	if algNum == nil {
		return fmt.Errorf("failed to create algebraic number")
	}

	// Initialize ConstField if not already done
	if df.ConstField == nil {
		df.ConstField = &ConstantFieldSpec{
			AlgebraicConstants: []*AlgebraicNumber{},
			ConstVar:           varName,
		}
	}

	// Add the algebraic constant
	df.ConstField.AlgebraicConstants = append(df.ConstField.AlgebraicConstants, algNum)

	// Update the derivation operator: D(α) = 0 for constants
	df.DerivOp.VarDeriv[varName] = rationalZero

	return nil
}

// HasAlgebraicConstants returns true if the constant field contains algebraic constants.
func (df *DifferentialField) HasAlgebraicConstants() bool {
	return df.ConstField != nil && len(df.ConstField.AlgebraicConstants) > 0
}

// GetAlgebraicConstant returns the algebraic constant with the given variable name, or nil.
func (df *DifferentialField) GetAlgebraicConstant(varName string) *AlgebraicNumber {
	if df.ConstField == nil {
		return nil
	}
	for _, ac := range df.ConstField.AlgebraicConstants {
		if ac != nil && ac.Rep != nil {
			// Check if the representation's main variable matches
			if ac.Rep.Var == varName {
				return ac
			}
		}
	}
	return nil
}

// IsInConstantField checks if a RationalFunc lies in Const(K).
// An element r is constant if D(r) = 0.
//
// An element written over a hyperbolic placeholder is not reported constant: cosh(x) is a symbol
// with derivative 0 until the hyperbolic rewrite gives it its meaning, so D(r) = 0 says nothing
// about it (hyperbolic_placeholder_guard.go, Ferratica-ouwe9). The routes that build a
// field of their own and ask whether a coefficient is constant took cosh(x) for one:
// cosh(x)*sin(pi*x^2/2)*FresnelS(x) was answered (1/2)*cosh(x)*FresnelS(x)^2.
func (df *DifferentialField) IsInConstantField(r *RationalFunc) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if writtenOverHyperbolicPlaceholder(r, df) {
		return false
	}
	return df.derivativeVanishes(r)
}

// derivativeVanishes reports whether D(r) = 0 in the field as it stands. It is IsInConstantField
// without the rule for hyperbolic placeholders, for the constant-system reduction, which runs
// inside Integrate where no placeholder is left and asks this of every matrix entry.
func (df *DifferentialField) derivativeVanishes(r *RationalFunc) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if df.DerivOp == nil {
		return r.IsConstant()
	}
	if rationalFuncIsManifestConstantInField(r, df) {
		return true
	}
	if rationalFuncConstantProofTooExpensiveInField(r, df) {
		return false
	}
	dr := df.DerivOp.DerivRationalFunc(r)
	if dr == nil {
		return false
	}
	if dr.IsZero() {
		return true
	}
	if rationalFuncConstantProofTooExpensiveInField(dr, df) {
		return false
	}
	return IsZeroInField(dr.Simplify(), df)
}

// =============================================================================
// TOWER TYPE DETECTION (Trager Chapter 5)
// =============================================================================

// IsPurelyLogarithmic returns true if the field tower contains only
// logarithmic (primitive) extensions. This allows optimized integration
// using the simplified Liouville theorem from Trager Chapter 5.
//
// Extensions that count as "logarithmic":
//   - ExtensionLog (t = log(f))
//   - ExtensionPrimitive (generic primitive with D(t) = f'/f form)
//
// Base field ℚ(x) with no extensions returns true.
func (df *DifferentialField) IsPurelyLogarithmic() bool {
	if df == nil || len(df.Extensions) == 0 {
		return true // Base field is trivially logarithmic
	}

	for _, ext := range df.Extensions {
		if !df.isLogarithmicExtensionInstance(ext) {
			return false
		}
	}
	return true
}

// IsPurelyExponential returns true if the field tower contains only
// exponential extensions.
func (df *DifferentialField) IsPurelyExponential() bool {
	if df == nil || len(df.Extensions) == 0 {
		return true
	}

	for _, ext := range df.Extensions {
		if ext.Type != ExtensionExp {
			return false
		}
	}
	return true
}

// HasMixedExtensions returns true if the tower contains both logarithmic
// and non-logarithmic (exponential/tangent) extensions.
func (df *DifferentialField) HasMixedExtensions() bool {
	if df == nil || len(df.Extensions) < 2 {
		return false
	}

	hasLog := false
	hasNonLog := false

	for _, ext := range df.Extensions {
		if df.isLogarithmicExtensionInstance(ext) {
			hasLog = true
		} else if ext != nil && ext.Type != ExtensionAlgebraic {
			hasNonLog = true
		}
	}

	return hasLog && hasNonLog
}

// LogDepth returns the number of nested logarithmic extensions in the tower.
// For K(log(x), log(log(x))), this returns 2.
func (df *DifferentialField) LogDepth() int {
	if df == nil {
		return 0
	}

	count := 0
	for _, ext := range df.Extensions {
		if df.isLogarithmicExtensionInstance(ext) {
			count++
		}
	}
	return count
}

// TopExtensionType returns the type of the topmost extension,
// or ExtensionBase if there are no extensions.
func (df *DifferentialField) TopExtensionType() ExtensionType {
	if df == nil || len(df.Extensions) == 0 {
		return ExtensionBase
	}
	return df.Extensions[len(df.Extensions)-1].Type
}

func (df *DifferentialField) isLogarithmicExtensionInstance(ext *Extension) bool {
	if ext == nil {
		return false
	}
	switch ext.Type {
	case ExtensionLog:
		return true
	case ExtensionPrimitive:
		deriv := ext.Deriv
		if (deriv == nil || deriv.IsZero()) && df != nil && df.DerivOp != nil && df.DerivOp.VarDeriv != nil {
			deriv = df.DerivOp.VarDeriv[ext.Var]
		}
		if deriv == nil || deriv.IsZero() {
			return true
		}
		return !rationalFuncDependsOnVar(deriv, ext.Var)
	default:
		return false
	}
}
