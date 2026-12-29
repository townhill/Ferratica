package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// ExtensionInfo stores information about an extension variable's origin.
// This enables substituting back to human-readable form in output.
type ExtensionInfo struct {
	FuncName string // "sqrt", "exp", or "log"
	ArgStr   string // The formatted argument string (e.g., "x", "2*x")
	// Display, when set, is how the generator prints in place of FuncName(ArgStr). Only the
	// logarithm built for an inverse hyperbolic tangent uses it (builder_atanh_display_ry8rt.go).
	Display string
}

// FieldBuilder traverses an AST expression and dynamically constructs
// a DifferentialField while building the corresponding polynomial representation.
// This enables automatic handling of sqrt(), exp(), and log() function calls.
type FieldBuilder struct {
	Field *DifferentialField

	// ExprMap maps expression keys to their variable names to avoid duplicates.
	// e.g., "exp(x)" -> "t1", "sqrt(exp(2*x)+1)" -> "y1"
	ExprMap map[string]string

	// exprResultCache stores exact-expression deduplication entries for results that
	// are not single generator variables (e.g., dependent rewrites like c*exp(u)).
	// ExprMap is reserved for bare variable names only.
	exprResultCache map[string]*RationalFunc

	// VarToExpr maps variable names back to their original expression info.
	// This is used for formatting the output with human-readable substitutions.
	// e.g., "t1" -> ExtensionInfo{FuncName: "log", ArgStr: "x"}
	VarToExpr map[string]ExtensionInfo

	// sinCosNumerator stores the numerator PolyOverField for sin/cos expressions.
	sinCosNumerator map[string]*PolyOverField

	// sinCosDenominator stores the denominator PolyOverField for sin/cos expressions.
	// sin(x) and cos(x) share the denominator 1+tan²(x/2).
	sinCosDenominator map[string]*PolyOverField

	// sinCosDisplay stores display info for sin/cos expressions.
	sinCosDisplay map[string]ExtensionInfo

	// pendingAtanhLog is the log((1+u)/(1-u)) call buildAtanh is building, so that buildLog can
	// give the generator it returns the display 2*atanh(u) (builder_atanh_display_ry8rt.go).
	pendingAtanhLog *atanhLogRequest

	// varCounter tracks the next variable number for auto-generated names
	varCounter int

	// tanRebases lists the tangent generators replaced by tan(a/q) (Ferratica-0y53q.2),
	// in order; every value Build returns is rewritten through them (applyTanRebases).
	tanRebases []tanRebase
	// buildDepth is the nesting depth of Build; topLevelBuildsReturned counts completed
	// top-level Build calls, whose results a later re-basing could no longer reach.
	buildDepth             int
	topLevelBuildsReturned int

	// refinedHyperbolicExponentials is set when rewriteExpWithHyperbolicArguments wrote an exponential
	// as a proper power of a finer generator, exp(x/3) = exp(x/6)^2 beside sinh(x/2) (builder_hyperbolic.go,
	// Ferratica-ouwe9). Without that rewrite the field was not built at all.
	refinedHyperbolicExponentials bool

	// dependentLogConstants classifies the locally constant symbols c = log(a) − Σ r_i t_i
	// created by dependentLogWithConstant by the values c can take (Ferratica-0y53q.1).
	dependentLogConstants map[string]dependentLogConstantClass

	// promoteNumericRadicalsToConstantField makes sqrt of an exact POSITIVE rational be
	// represented in the algebraic CONSTANT field instead of as an ordinary tower generator.
	// It is OFF by default and must be requested via SetPromoteNumericRadicalsToConstantField.
	//
	// Mathematically the promoted form is the right one for Trager's residue machinery: Ch. 5
	// p. 275 computes formula (7) over a coefficient field K that may contain algebraic
	// numbers, and a numeric radical adjoined as a second FUNCTION-field generator makes the
	// tower look like a higher-degree curve than it is.
	//
	// It is off by default because it is not free in this codebase. Once such a constant is in
	// the field, every expression containing it pays a coefficient-field reduction on each
	// zero test and each coefficient normalization: measured at 100x-600x on integrands whose
	// primitives legitimately contain numeric radicals (int(sqrt(2-x^2)) 0.03s -> 19s,
	// int(1/(cos(x)+sin(x))) 1s -> non-terminating). Enabling it globally regressed the
	// arctan, hyperexp, carrier, boundary-degree and back-substitution families.
	//
	// The production algebraic route does NOT set it yet — see Ferratica-0e20. The
	// intended fix is at extension SELECTION (choose the variable-dependent generator as the
	// curve and treat numeric radicals as coefficients), not at field construction.
	promoteNumericRadicalsToConstantField bool

	// promoteParametricRadicalsToConstantField makes a radical of an integration-variable-free
	// expression in declared parameters an algebraic CONSTANT with its defining polynomial,
	// rather than an algebraic-function tower generator. For example, with D(a)=0,
	// sqrt(1+a^2) is represented by c with c^2-(1+a^2)=0 in Const(K).
	//
	// This is deliberately opt-in for the integrand builder. Verification and recursive output
	// builders must not silently promote radicals that occur only in a candidate answer.
	promoteParametricRadicalsToConstantField bool

	// branchSafeRadicals refuses every radical identification that is valid only up to a root of
	// unity (errBranchUnsafeRadical), for the public simplifier whose output is read as an identity
	// on principal branches. OFF by default; see builder_branch_safe_radicals.go
	// (Ferratica-64obz). radicalForms records, under the option, the principal power each
	// radical generator denotes.
	branchSafeRadicals bool
	radicalForms       map[string]radicalForm

	// radicalOrigins records, in EVERY mode, the principal power base^(num/den) that the request
	// which adjoined a radical generator denoted (buildRationalPower). The radicand alone does not
	// say it: z^3 = a^2 is adjoined for a^(2/3) and for the literal (a^2)^(1/3), which differ by a
	// cube root of unity where K(2*ln a) != 0. Only reuseNestedRadicalOfSameBase reads it
	// (builder_nested_radical_power.go, Ferratica-6nbz4). It is kept apart from
	// radicalForms, which the sign arithmetic of branch-safe mode reads.
	radicalOrigins map[string]radicalForm

	// baseVarHyperbolicPlaceholders counts the hyperbolic calls of the base variable that
	// buildSymbolicHyperbolic returned as an indeterminate with derivative 0 (sinh(k*x)). Such an
	// indeterminate is not a constant, so a caller that reads the built element as a rational
	// function of the base variable over constants must refuse it
	// (seriesBuilderHasConstantDerivation, Ferratica-x6un5).
	baseVarHyperbolicPlaceholders int

	// rootOfGenerators maps the variable of each RootOf generator to its validated call, whose
	// minimal polynomial the isolation check certifies (builder_rootof.go).
	rootOfGenerators map[string]*rootOfGenerator

	// baseVar is the base variable (e.g., "x")
	baseVar string

	// Parameters are symbolic constants with D(param) = 0.
	// These are treated as constants in the coefficient field ℚ(params).
	// This allows expressions like x^n where n is a parameter.
	Parameters map[string]bool

	// UseTanDirectExtension controls whether trig functions use direct tan(x) extension
	// or Weierstrass half-angle tan(x/2) substitution.
	// When true: sin(x), cos(x), sec(x), csc(x) are expressed using tan(x) directly.
	// When false (default): Weierstrass substitution tan(x/2) is used.
	// Set this to true when the integrand is a "tan polynomial" (polynomial in tan and sec).
	UseTanDirectExtension bool

	// UseWeierstrassForTan forces tan(arg) to be represented via tan(arg/2) (Weierstrass)
	// rather than via a direct tangent extension.
	//
	// This is needed when the integrand mixes tan(arg) with sin/cos/sec/csc/cot forms
	// that are already represented via tan(arg/2), to avoid building incompatible towers.
	UseWeierstrassForTan bool

	// UseComplexExpTrig switches sin/cos to Euler representation when exp and trig
	// share linear arguments in the base variable.
	UseComplexExpTrig bool

	// imagVar caches the algebraic constant for i = sqrt(-1).
	imagVar string

	// piHalfVar caches the constant variable representing π/2.
	// Used when resolving cofunction identities (e.g., arccos(x) = π/2 - arcsin(x)).
	piHalfVar string

	// NormalizePiToPiHalf maps symbols "pi"/"π" to 2*(π/2) using the shared
	// internal π/2 constant variable. Default parsing keeps pi as its own
	// symbolic constant so public output does not expand pi through π/2.
	NormalizePiToPiHalf bool

	// CanonicalizeExpConstants represents exp(c) for a rational constant c = p/q as the q-th
	// root base raised to p, instead of an independent opaque symbol per distinct c.
	//
	// WHY IT IS OFF BY DEFAULT. The independent symbols carry their own ExtensionInfo, which is
	// what renders exp(2) as "exp(2)" rather than "exp(1)^2" in an answer, so switching the
	// representation globally would change user-visible output. Verification does not render
	// anything, so it turns this on to recover the relations it needs.
	//
	// WHAT IT FIXES. exp(2), exp(4) and exp(-1) were three unrelated constants with D = 0 and no
	// relation between them, so a shifted-Ei sum whose correctness depends on e^4 * (e^-1)^2 = e^2
	// could not be certified zero and a CORRECT antiderivative was rejected
	// (Ferratica-oey3).
	CanonicalizeExpConstants bool
}

func (fb *FieldBuilder) semanticFuncKey(funcName string, arg *RationalFunc) string {
	if arg == nil {
		return funcName + ":<nil>"
	}
	return funcName + ":" + arg.CanonicalKey()
}

func (r *RationalFunc) CanonicalKey() string {
	if r == nil {
		return "<nil>"
	}
	return r.Simplify().String()
}

// NewFieldBuilder creates a new FieldBuilder with the specified base variable.
func NewFieldBuilder(baseVar string) *FieldBuilder {
	fb := &FieldBuilder{
		Field:             NewDifferentialField(baseVar),
		ExprMap:           make(map[string]string),
		exprResultCache:   make(map[string]*RationalFunc),
		VarToExpr:         make(map[string]ExtensionInfo),
		sinCosNumerator:   make(map[string]*PolyOverField),
		sinCosDenominator: make(map[string]*PolyOverField),
		sinCosDisplay:     make(map[string]ExtensionInfo),
		varCounter:        0,
		baseVar:           baseVar,
		Parameters:        make(map[string]bool),
	}
	// The declared parameters, for proofs that must tell them from builder constants.
	fb.Field.FreeParameters = newParameterRegistrySharing(fb.Parameters)
	return fb
}

// NewFieldBuilderWithParams creates a FieldBuilder with declared parameters.
// Parameters are symbolic constants where D(param) = 0.
// This enables integration of expressions like x^n where n is a parameter.
func NewFieldBuilderWithParams(baseVar string, params []string) *FieldBuilder {
	fb := NewFieldBuilder(baseVar)
	for _, p := range params {
		fb.Parameters[p] = true
	}
	// Register parameters with the differential operator
	if fb.Field != nil && fb.Field.DerivOp != nil {
		if fb.Field.DerivOp.ConstantVars == nil {
			fb.Field.DerivOp.ConstantVars = make(map[string]bool)
		}
		for _, p := range params {
			fb.Field.DerivOp.ConstantVars[p] = true
		}
	}
	return fb
}

func (fb *FieldBuilder) ensureInitialized() error {
	if fb == nil {
		return fmt.Errorf("FieldBuilder is nil")
	}
	if fb.baseVar == "" {
		if fb.Field != nil && fb.Field.BaseVar != "" {
			fb.baseVar = fb.Field.BaseVar
		} else {
			fb.baseVar = "x"
		}
	}
	if fb.Field == nil {
		fb.Field = NewDifferentialField(fb.baseVar)
	}
	if fb.Field.DerivOp == nil {
		return fmt.Errorf("FieldBuilder differential operator is nil")
	}
	if fb.Field.DerivOp.VarDeriv == nil {
		fb.Field.DerivOp.VarDeriv = make(map[string]*RationalFunc)
	}
	if _, ok := fb.Field.DerivOp.VarDeriv[fb.baseVar]; !ok {
		fb.Field.DerivOp.VarDeriv[fb.baseVar] = rationalOne
	}
	if fb.ExprMap == nil {
		fb.ExprMap = make(map[string]string)
	}
	if fb.exprResultCache == nil {
		fb.exprResultCache = make(map[string]*RationalFunc)
	}
	if fb.VarToExpr == nil {
		fb.VarToExpr = make(map[string]ExtensionInfo)
	}
	if fb.sinCosNumerator == nil {
		fb.sinCosNumerator = make(map[string]*PolyOverField)
	}
	if fb.sinCosDenominator == nil {
		fb.sinCosDenominator = make(map[string]*PolyOverField)
	}
	if fb.sinCosDisplay == nil {
		fb.sinCosDisplay = make(map[string]ExtensionInfo)
	}
	if fb.Parameters == nil {
		fb.Parameters = make(map[string]bool)
	}
	if fb.Field.FreeParameters == nil {
		// The declared parameters, for proofs that need to tell them from builder constants.
		fb.Field.FreeParameters = newParameterRegistrySharing(fb.Parameters)
	}
	if fb.Field.DerivOp.ConstantVars == nil {
		fb.Field.DerivOp.ConstantVars = make(map[string]bool)
	}
	return nil
}

// BuildNormalized builds an expression as a RationalFunc while applying the same
// normalization steps used by BuildFraction (dependent radical simplification and
// exp/tan tower normalization).
//
// This is useful for callers that want a full multivariate RationalFunc
// representation rather than a PolyOverField view in the top variable.
func (fb *FieldBuilder) BuildNormalized(expr ast.Expr) (*RationalFunc, error) {
	if err := fb.ensureInitialized(); err != nil {
		return nil, err
	}
	if !fb.UseComplexExpTrig && shouldUseComplexExpTrig(expr, fb.baseVar) {
		fb.UseComplexExpTrig = true
	}

	// Rewrite commensurable exponentials over their primitive generator BEFORE building. The
	// dependency rejection happens during construction, so normalizeExpTanTower below -- which runs
	// after -- cannot reach it. See exp_primitive_generator.go. The exponentials that a hyperbolic
	// call in a function's argument expands to belong to the same families (builder_hyperbolic.go).
	expr, err := fb.rewriteExpWithHyperbolicArguments(expr)
	if err != nil {
		return nil, err
	}
	// Likewise for powers with constant non-rational exponents, which become exp(e*log(B)):
	// see power_exponent_lattice.go.
	expr = fb.rewriteSymbolicPowersOverLattice(expr)

	res, err := fb.Build(expr)
	if err != nil {
		return nil, err
	}
	if res, err = fb.simplifyDependentRadicalsChecked(res); err != nil {
		return nil, err
	}
	fb.normalizeExpTanTower()
	return res, nil
}

// simplifyDependentRadicalsChecked is simplifyDependentRadicals; in branch-safe mode a substitution
// between radicals with equal radicands that is not exact on principal branches is refused
// (x^(2/3) and (x^2)^(1/3) share the radicand x^2 but differ for x < 0).
func (fb *FieldBuilder) simplifyDependentRadicalsChecked(r *RationalFunc) (*RationalFunc, error) {
	if !fb.branchSafeRadicals {
		return fb.simplifyDependentRadicals(r), nil
	}
	return fb.simplifyDependentRadicalsWith(r, fb.checkDependentRadicalSubstitution)
}

// SetPromoteNumericRadicalsToConstantField requests that sqrt of an exact positive rational
// be adjoined to the algebraic CONSTANT field rather than to the algebraic-function tower.
//
// Call it BEFORE building, and only from a caller that is about to do coefficient-field
// arithmetic over K (Trager norms, residue polynomials, relative factorization). See the
// field comment on promoteNumericRadicalsToConstantField for why this is not the default:
// it is correct but costs 100x-600x on any expression that then carries the constant.
//
// Negative radicands are never promoted regardless of this setting — they are imaginary
// constants and belong to the imaginary-unit representation.
func (fb *FieldBuilder) SetPromoteNumericRadicalsToConstantField(enabled bool) {
	fb.promoteNumericRadicalsToConstantField = enabled
	// Promoted radicals are only useful if the exact K[x] arithmetic that consumes them keeps
	// coefficients in power-basis form; otherwise the residue resultant PRS swells on formal
	// quotients. Record the intent on the field so the shared engines can opt in without
	// inferring it from HasAlgebraicConstants(), which is also true for the imaginary unit.
	if fb.Field != nil {
		fb.Field.CanonicalConstantArithmetic = enabled
	}
}

// SetPromoteParametricRadicalsToConstantField requests exact relative-constant-field
// presentation for radicals of declared parameters. The resulting constants are reduced in a
// power basis modulo their defining polynomials, so exact K[x] arithmetic must use canonical
// coefficient representatives just as it does for promoted numeric radicals.
func (fb *FieldBuilder) SetPromoteParametricRadicalsToConstantField(enabled bool) {
	fb.promoteParametricRadicalsToConstantField = enabled
	if fb.Field != nil && enabled {
		fb.Field.CanonicalConstantArithmetic = true
	}
}

// NextVarName generates the next auto-generated variable name.
func (fb *FieldBuilder) NextVarName(prefix string) string {
	fb.varCounter++
	return fmt.Sprintf("%s%d", prefix, fb.varCounter)
}

// Build processes an AST expression and returns the RationalFunc
// representing it, extending the field as necessary.
func (fb *FieldBuilder) Build(expr ast.Expr) (*RationalFunc, error) {
	if err := fb.ensureInitialized(); err != nil {
		return nil, err
	}
	fb.buildDepth++
	res, err := fb.buildDispatch(expr)
	fb.buildDepth--
	if err == nil && res != nil && len(fb.tanRebases) > 0 {
		// A tangent re-based while building a sibling leaves values computed before it in terms
		// of the old generator; rewrite them before the parent uses them (Ferratica-0y53q.2).
		res = fb.applyTanRebases(res)
	}
	if err == nil && fb.buildDepth == 0 {
		fb.topLevelBuildsReturned++
	}
	return res, err
}

func (fb *FieldBuilder) buildDispatch(expr ast.Expr) (*RationalFunc, error) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return fb.buildNumber(e)
	case *ast.Symbol:
		return fb.buildSymbol(e)
	case *ast.UnaryExpr:
		return fb.buildUnary(e)
	case *ast.BinaryExpr:
		return fb.buildBinary(e)
	case *ast.CallExpr:
		return fb.buildCall(e)
	case *ast.ComplexLiteral:
		return fb.buildComplexLiteral(e)
	default:
		return nil, fmt.Errorf("unsupported expression type %T", expr)
	}
}

// BuildFraction builds an expression as a fraction (numerator, denominator).
// Handles top-level division specially.
func (fb *FieldBuilder) BuildFraction(expr ast.Expr) (*PolyOverField, *PolyOverField, error) {
	if err := fb.ensureInitialized(); err != nil {
		return nil, nil, err
	}
	res, err := fb.BuildNormalized(expr)
	if err != nil {
		return nil, nil, err
	}

	topVar := fb.Field.GetTopVariable()
	num := convertPolyMVToPolyOverField(res.Num, topVar)
	den := convertPolyMVToPolyOverField(res.Den, topVar)

	return num, den, nil
}

type simpleRadical struct {
	varName  string
	degree   int
	radicand *RationalFunc
}

func (fb *FieldBuilder) simplifyDependentRadicals(r *RationalFunc) *RationalFunc {
	out, _ := fb.simplifyDependentRadicalsWith(r, nil)
	return out
}

// simplifyDependentRadicalsWith substitutes every radical of a group of equal radicands by a power
// of the group's highest-degree radical. check, when set, vets each substitution item -> max^power
// and its error aborts the pass.
func (fb *FieldBuilder) simplifyDependentRadicalsWith(r *RationalFunc, check func(item, max simpleRadical, power int) error) (*RationalFunc, error) {
	if r == nil || fb.Field == nil {
		return r, nil
	}

	var radicals []simpleRadical
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || fb.isRootOfGeneratorVar(rad.varName) {
			// A RootOf generator is no principal radical: never merged with one (builder_rootof.go).
			continue
		}
		radicals = append(radicals, rad)
	}
	if len(radicals) < 2 {
		return r, nil
	}

	type radGroup struct {
		radicand *RationalFunc
		items    []simpleRadical
	}
	var groups []radGroup
	for _, rad := range radicals {
		placed := false
		for i := range groups {
			if rationalFuncEqual(groups[i].radicand, rad.radicand) {
				groups[i].items = append(groups[i].items, rad)
				placed = true
				break
			}
		}
		if !placed {
			groups = append(groups, radGroup{radicand: rad.radicand, items: []simpleRadical{rad}})
		}
	}

	for _, group := range groups {
		if len(group.items) < 2 {
			continue
		}
		max := group.items[0]
		for _, item := range group.items[1:] {
			if item.degree > max.degree {
				max = item
			}
		}
		for _, item := range group.items {
			if item.varName == max.varName {
				continue
			}
			if max.degree%item.degree != 0 {
				continue
			}
			power := max.degree / item.degree
			if check != nil {
				if err := check(item, max, power); err != nil {
					return nil, err
				}
			}
			replacement := rationalFuncPow(NewRationalFunc(NewPolyVar(max.varName), polyOne), power)
			r = substituteVarInRationalFunc(r, item.varName, replacement)
		}
	}

	return r.Simplify(), nil
}

func (fb *FieldBuilder) normalizeExpTanTower() {
	if fb == nil || fb.Field == nil || len(fb.Field.Extensions) < 2 {
		return
	}

	var expVars []string
	for _, ext := range fb.Field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionExp {
			if ext.Var != "" {
				expVars = append(expVars, ext.Var)
			}
		}
	}
	if len(expVars) == 0 {
		return
	}

	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type == ExtensionExp {
			continue
		}
		if extensionDependsOnAny(ext, expVars) {
			return
		}
	}

	var nonExp []*Extension
	var expExts []*Extension
	for _, ext := range fb.Field.Extensions {
		if ext == nil {
			continue
		}
		if ext.Type == ExtensionExp {
			expExts = append(expExts, ext)
		} else {
			nonExp = append(nonExp, ext)
		}
	}
	if len(expExts) == 0 || len(nonExp) == 0 {
		return
	}

	fb.Field.Extensions = append(nonExp, expExts...)
}

func extensionDependsOnAny(ext *Extension, vars []string) bool {
	if ext == nil || len(vars) == 0 {
		return false
	}
	for _, v := range vars {
		if v == "" {
			continue
		}
		if ext.Operand != nil && rationalFuncDependsOnVar(ext.Operand, v) {
			return true
		}
		if ext.Deriv != nil && rationalFuncDependsOnVar(ext.Deriv, v) {
			return true
		}
		if ext.MinimalPoly != nil && polyOverFieldDependsOnVar(ext.MinimalPoly, v) {
			return true
		}
	}
	return false
}

func simpleRadicalInfo(ext *Extension) (simpleRadical, bool) {
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return simpleRadical{}, false
	}
	p := ext.MinimalPoly
	if p.Var != ext.Var || p.Head == nil || p.Head.Next != nil {
		return simpleRadical{}, false
	}
	if p.Head.Exp < 2 || p.Head.Coeff == nil || !p.Head.Coeff.IsOne() {
		return simpleRadical{}, false
	}
	radicand := p.Const
	if radicand == nil {
		radicand = NewRationalZero()
	}
	return simpleRadical{
		varName:  ext.Var,
		degree:   p.Head.Exp,
		radicand: radicand.Neg(),
	}, true
}

func (fb *FieldBuilder) buildNumber(n *ast.NumberLiteral) (*RationalFunc, error) {
	if n.Value == nil {
		return rationalZero, nil
	}
	return NewRationalConst(n.Value), nil
}

func (fb *FieldBuilder) buildComplexLiteral(c *ast.ComplexLiteral) (*RationalFunc, error) {
	if c == nil {
		return rationalZero, nil
	}
	realPart := rationalFromComplexFloat(c.Real)
	imagPart := rationalFromComplexFloat(c.Imag)

	result := NewRationalConst(realPart)
	if imagPart.Sign() == 0 {
		return result, nil
	}

	iVar, err := fb.ensureImaginaryUnit()
	if err != nil {
		return nil, err
	}
	iRat := NewRationalFunc(NewPolyVar(iVar), polyOne)
	return result.Add(iRat.Mul(NewRationalConst(imagPart))).Simplify(), nil
}

func rationalFromComplexFloat(f *big.Float) *big.Rat {
	if f == nil || f.Sign() == 0 {
		return big.NewRat(0, 1)
	}
	if r, _ := f.Rat(nil); r != nil {
		return r
	}
	v, _ := f.Float64()
	if r := new(big.Rat).SetFloat64(v); r != nil {
		return r
	}
	return big.NewRat(0, 1)
}

func isEulerSymbolExpr(expr ast.Expr) bool {
	s, ok := expr.(*ast.Symbol)
	return ok && s != nil && s.Name == "e"
}

// builtinConstantNames are the symbol names buildSymbol reads as constants rather than as symbols:
// pi (also written π), Euler's number e, and the imaginary unit i (also written I). pi, π and e are
// constants always; i and I unless they are the base variable, where the integrand is unreadable
// (every i in it is the variable, so no imaginary unit can be written). E, Pi, EulerGamma and every
// other name are ordinary symbols here, whatever the answer evaluator makes of them.
// TestBuiltinConstantNamesMatchBuildSymbol pins this list to buildSymbol.
var builtinConstantNames = map[string]string{
	"e":  "Euler's number",
	"i":  "the imaginary unit",
	"I":  "the imaginary unit",
	"pi": "the constant pi",
	"π":  "the constant pi",
}

// IsBuiltinConstantName reports whether the integrator reads name as one of its built-in constants
// (pi, π, e, i, I) and, if so, describes the constant in a few words. Such a name cannot be a
// variable of integration.
func IsBuiltinConstantName(name string) (description string, ok bool) {
	description, ok = builtinConstantNames[name]
	return description, ok
}

func (fb *FieldBuilder) buildSymbol(s *ast.Symbol) (*RationalFunc, error) {
	if s.Name == "" {
		return rationalZero, nil
	}
	if fb.NormalizePiToPiHalf && (s.Name == "pi" || s.Name == "π") {
		piHalf := fb.ensurePiHalfConstant()
		return piHalf.Mul(NewRationalConst(big.NewRat(2, 1))), nil
	}
	switch s.Name {
	case "pi", "π":
		name := fb.ensureSymbolicConstant("const:pi", "c", ExtensionInfo{FuncName: "const", ArgStr: "pi"})
		fb.noteTranscendentalNumber(name)
		return NewRationalFunc(NewPolyVar(name), polyOne), nil
	case "i", "I":
		if s.Name != fb.baseVar {
			name, err := fb.ensureImaginaryUnit()
			if err != nil {
				return nil, err
			}
			return NewRationalFunc(NewPolyVar(name), polyOne), nil
		}
	case "e":
		name := fb.ensureSymbolicConstant("const:e", "c", ExtensionInfo{FuncName: "const", ArgStr: "e"})
		fb.noteTranscendentalNumber(name)
		return NewRationalFunc(NewPolyVar(name), polyOne), nil
	}

	p := NewPolyVar(s.Name)
	return NewRationalFunc(p, polyOne), nil
}

// noteTranscendentalNumber tells the parameter registry that the builder constant name stands for
// pi, e or exp(r), r rational and not 0 (ParameterRegistry.IndeterminatesAtTheirValues).
func (fb *FieldBuilder) noteTranscendentalNumber(name string) {
	if fb.Field != nil {
		fb.Field.FreeParameters.noteTranscendentalNumber(name)
	}
}

func (fb *FieldBuilder) buildUnary(u *ast.UnaryExpr) (*RationalFunc, error) {
	inner, err := fb.Build(u.Expr)
	if err != nil {
		return nil, err
	}
	if u.Op == ast.UnaryMinus {
		return inner.Neg(), nil
	}
	return inner, nil
}

func (fb *FieldBuilder) buildBinary(b *ast.BinaryExpr) (*RationalFunc, error) {
	if b != nil && b.Op == ast.BinaryPow && isEulerSymbolExpr(b.Left) && !isIntegerLiteralExponent(b.Right) {
		// An INTEGER power of the symbol e is excluded: e^k is the constant buildSymbol gives e
		// (c = exp(1)) to the k-th power, the same element as e*e*...*e, built by the generic
		// integer-exponent branch below and printed back as e^k. Routed through buildExp it became
		// the OPAQUE constant exp(k) (expOfConstantFactor keeps exp of a constant opaque by
		// default), so a string image spelling the parameter e with powers, e.g. the Euler image of
		// (a+c*x^2)^(3/2)/(d+e*x)^2, had a coefficient field Q(a,c,d,exp(2),exp(3),exp(5),...) of
		// unrelated symbols for powers of one constant; nothing cancelled and the pole-root log
		// part swelled at 1.5 GB/s for 12+ minutes, where the same input with the parameter named
		// f takes 4 s (Ferratica-422jc). Non-integer exponents keep the exp(u) path.
		// Bronstein Definition 5.1.3 treats an exponential monomial as t = e^u
		// with Dt/t = Du.  Do not route Euler-base powers through the generic
		// f^g -> exp(g*log(f)) transform, because that introduces a spurious
		// symbolic log(e) constant and changes the coefficient RDE.
		return fb.buildExp(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "exp"},
			Args:   []ast.Expr{b.Right},
		})
	}

	left, err := fb.Build(b.Left)
	if err != nil {
		return nil, err
	}
	right, err := fb.Build(b.Right)
	if err != nil {
		return nil, err
	}

	switch b.Op {
	case ast.BinaryAdd:
		return left.Add(right), nil
	case ast.BinarySub:
		return left.Sub(right), nil
	case ast.BinaryMul:
		return left.Mul(right), nil
	case ast.BinaryDiv:
		if right.IsZero() {
			return nil, fmt.Errorf("division by zero")
		}
		return left.Div(right), nil
	case ast.BinaryPow:
		// First try integer exponent (common case: x^2, x^3, etc.)
		exp, err := fb.extractIntExponent(b.Right)
		if err == nil {
			return rationalFuncPowInt(left, exp)
		}

		// Next, try rational exponent p/q to build an algebraic extension y^q = f^p.
		p, q, ratErr := fb.extractRationalExponent(b.Right)
		if ratErr == nil {
			return fb.buildRationalPower(left, b.Left, p, q)
		}

		// Non-integer exponent: convert f^g to exp(g * log(f))
		// This handles cases like x^x = exp(x * log(x))
		// Route through buildExp so structure rewrites, dependency checks, and
		// dependent-extension reuse are applied consistently.
		logArg := &ast.CallExpr{
			Callee: &ast.Symbol{Name: "log"},
			Args:   []ast.Expr{b.Left},
		}
		expCall := &ast.CallExpr{
			Callee: &ast.Symbol{Name: "exp"},
			Args:   []ast.Expr{ast.NewMul(b.Right, logArg)},
		}
		expResult, err := fb.buildExp(expCall)
		if err != nil {
			return nil, fmt.Errorf("power with non-integer exponent: failed to build exp: %w", err)
		}
		return expResult, nil

	default:
		return nil, fmt.Errorf("unsupported binary operator %s", b.Op)
	}
}

func (fb *FieldBuilder) buildCall(c *ast.CallExpr) (*RationalFunc, error) {
	if c.Callee == nil {
		return nil, fmt.Errorf("call expression has no callee")
	}

	name := strings.ToLower(c.Callee.Name)

	if !buildsItsOwnHyperbolicArguments[name] {
		if expanded, changed := fb.callWithExpandedHyperbolicArguments(c); changed {
			res, err := fb.buildCall(expanded)
			if err != nil {
				return nil, err
			}
			fb.showGeneratorWithWrittenArgument(res, c, expanded)
			return res, nil
		}
	}

	switch name {
	case "sqrt":
		return fb.buildSqrt(c)
	case "cbrt":
		// The repository's cbrt is the principal power u^(1/3) (complex_ad_verifier.go).
		if len(c.Args) != 1 {
			return nil, fmt.Errorf("cbrt expects one argument, got %d", len(c.Args))
		}
		return fb.buildBinary(ast.NewPower(c.Args[0], ast.NewNumberLiteral(big.NewRat(1, 3))))
	case "exp":
		return fb.buildExp(c)
	case "log", "ln":
		return fb.buildLog(c)
	case "sin":
		return fb.buildSin(c)
	case "cos":
		return fb.buildCos(c)
	case "tan":
		return fb.buildTan(c)
	case "sec":
		return fb.buildSec(c)
	case "csc":
		return fb.buildCsc(c)
	case "cot":
		return fb.buildCot(c)
	case "sinh":
		return fb.buildSinh(c)
	case "cosh":
		return fb.buildCosh(c)
	case "tanh":
		return fb.buildTanh(c)
	case "coth":
		return fb.buildCoth(c)
	case "asinh", "arcsinh", "arsinh":
		return fb.buildAsinh(c)
	case "acosh", "arccosh", "arcosh":
		return fb.buildAcosh(c)
	case "atanh", "arctanh", "artanh":
		return fb.buildAtanh(c)
	case "acoth", "arccoth", "arcoth":
		return fb.buildAcoth(c)
	case "asech", "arcsech", "arsech":
		return fb.buildReciprocalInverseHyperbolic(c, "acosh")
	case "acsch", "arccsch", "arcsch":
		return fb.buildReciprocalInverseHyperbolic(c, "asinh")
	case "arctan", "atan":
		return fb.buildArctan(c)
	case "arcsin", "asin":
		return fb.buildArcsin(c)
	case "arccos", "acos":
		return fb.buildArccos(c)
	case "arcsec", "asec":
		return fb.buildArcsec(c)
	case "arccsc", "acsc":
		return fb.buildArccsc(c)
	case "arccot", "acot":
		return fb.buildArccot(c)
	case "erf":
		return fb.buildErf(c)
	case "erfc":
		return fb.buildErfc(c)
	case "ei":
		return fb.buildEi(c)
	case "li":
		return fb.buildLi(c)
	case "si":
		return fb.buildSi(c)
	case "ci":
		return fb.buildCi(c)
	case "li2", "li_2", "dilog", "dilogarithm":
		return fb.buildLi2(c)
	case "polylog", "polylogarithm":
		// builder_polylog.go (RUBI batch 26): literal integer orders only.
		return fb.buildPolylog(c)
	case "ti2", "ti_2", "invtanint", "inverse_tangent_integral":
		return fb.buildTi2(c)
	case "cl2", "cl_2", "clausen2", "clausen":
		return fb.buildClausen2(c)
	case "lambertw", "lambert_w", "productlog":
		return fb.buildLambertW(c)
	case "digamma":
		return fb.buildDigamma(c)
	case "polygamma":
		return fb.buildPolyGamma(c)
	case "psi":
		if len(c.Args) == 1 {
			return fb.buildDigamma(c)
		}
		if len(c.Args) == 2 {
			return fb.buildPolyGamma(c)
		}
		return nil, fmt.Errorf("psi requires 1 or 2 arguments, got %d", len(c.Args))
	case "trigamma":
		if len(c.Args) != 1 {
			return nil, fmt.Errorf("trigamma requires exactly 1 argument, got %d", len(c.Args))
		}
		polyCall := &ast.CallExpr{
			Callee: &ast.Symbol{Name: "PolyGamma"},
			Args:   []ast.Expr{ast.NewNumberLiteral(big.NewRat(1, 1)), c.Args[0]},
		}
		return fb.buildPolyGamma(polyCall)
	case "ellipticf", "elliptic_f":
		return fb.buildEllipticF(c)
	case "elliptice", "elliptic_e":
		return fb.buildEllipticE(c)
	case "hypergeometric1f1", "hyp1f1", "kummerm":
		return fb.buildHypergeometric1F1(c)
	case "hyperu", "kummeru", "hypergeometricu", "tricomiu":
		return fb.buildHypergeometricU(c)
	case "whittakerm", "whittaker_m":
		return fb.buildWhittakerM(c)
	case "whittakerw", "whittaker_w":
		return fb.buildWhittakerW(c)
	case "fresnels", "fresnel_s":
		return fb.buildFresnelS(c)
	case "fresnelc", "fresnel_c":
		return fb.buildFresnelC(c)
	case "gamma", "lowergamma", "gammalower":
		if len(c.Args) == 1 {
			return fb.buildGammaConstant(c)
		}
		if len(c.Args) == 2 {
			// Capital Gamma(s, z) is the upper incomplete function (standard notation, and RUBI's GAMMA);
			// only the small gamma(s, z) is the lower one.
			if isUpperGammaSpelling(c.Callee.Name) {
				return fb.buildGammaInc(c)
			}
			return fb.buildGammaLower(c)
		}
		return nil, fmt.Errorf("unsupported function %s with %d argument(s)", c.Callee.Name, len(c.Args))
	case "gammainc", "gamma_inc", "incompletegamma", "uppergamma", "gammaupper":
		return fb.buildGammaInc(c)
	case "incompletebeta", "beta_inc", "betainc", "betaincomplete":
		return fb.buildIncompleteBeta(c)
	case "sech":
		return fb.buildSech(c)
	case "csch":
		return fb.buildCsch(c)
	case "rootof":
		// A general algebraic generator (builder_rootof.go, Ferratica-mjcof).
		return fb.buildRootOf(c)
	default:
		if ast.IsRootNumber(c) {
			return nil, fmt.Errorf("the algebraic number %s is not supported in a differential field", ast.Format(c))
		}
		return nil, fmt.Errorf("unsupported function %s", c.Callee.Name)
	}
}

// Inverse hyperbolic functions are reduced to logarithms (and algebraic sqrt) per Bronstein:
//
//	atanh(u) = (1/2)*log((1+u)/(1-u))
//	asinh(u) = log(u + sqrt(u^2+1))
//	acosh(u) = log(u + sqrt(u^2-1))
//
// This lets the existing algebraic + primitive (log) machinery handle them.
//
// The logarithm t = log((1+u)/(1-u)) prints as 2*arctanh(u) (builder_atanh_display_ry8rt.go): on the cut the
// two differ by a locally constant i*pi, which an x-dependent coefficient of t would not absorb.
func (fb *FieldBuilder) buildAtanh(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("atanh requires exactly 1 argument, got %d", len(c.Args))
	}
	return fb.buildAtanhLog(c.Args[0], atanhMonomialDisplay("arctanh", c.Args[0]))
}

// buildAcoth is atanh(1/u) (arccoth z = arctanh(1/z), NIST Handbook 4.37.9); its logarithm prints as
// 2*arccoth(u).
func (fb *FieldBuilder) buildAcoth(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("acoth requires exactly 1 argument, got %d", len(c.Args))
	}
	reciprocal := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), c.Args[0])
	return fb.buildAtanhLog(reciprocal, atanhMonomialDisplay("arccoth", c.Args[0]))
}

// buildAtanhLog builds (1/2)*log((1+u)/(1-u)), and asks buildLog to print a new generator for that
// logarithm as display.
func (fb *FieldBuilder) buildAtanhLog(u ast.Expr, display string) (*RationalFunc, error) {
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	half := ast.NewNumberLiteral(big.NewRat(1, 2))

	num := ast.NewAdd(one, u)    // 1+u
	den := ast.NewSub(one, u)    // 1-u
	quot := ast.NewDiv(num, den) // (1+u)/(1-u)
	logExpr := ast.NewLog(quot)
	saved := fb.pendingAtanhLog
	fb.pendingAtanhLog = &atanhLogRequest{call: logExpr, display: display}
	defer func() { fb.pendingAtanhLog = saved }()
	return fb.Build(ast.NewMul(half, logExpr))
}

// buildReciprocalInverseHyperbolic reads asech(u) as acosh(1/u) and acsch(u) as asinh(1/u) (NIST Handbook
// 4.37.7, 4.37.8).
func (fb *FieldBuilder) buildReciprocalInverseHyperbolic(c *ast.CallExpr, inverse string) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("%s requires exactly 1 argument, got %d", c.Callee.Name, len(c.Args))
	}
	reciprocal := ast.NewDiv(ast.NewNumberLiteral(big.NewRat(1, 1)), c.Args[0])
	call := ast.NewCall(inverse, reciprocal)
	if inverse == "acosh" {
		return fb.buildAcosh(call)
	}
	return fb.buildAsinh(call)
}

func (fb *FieldBuilder) buildAsinh(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("asinh requires exactly 1 argument, got %d", len(c.Args))
	}
	u := c.Args[0]
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))

	u2 := ast.NewPower(u, two)                // u^2
	radicand := ast.NewAdd(u2, one)           // u^2 + 1
	sqrtExpr := ast.NewCall("sqrt", radicand) // sqrt(u^2+1)
	sum := ast.NewAdd(u, sqrtExpr)            // u + sqrt(u^2+1)
	return fb.Build(ast.NewLog(sum))
}

func (fb *FieldBuilder) buildAcosh(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("acosh requires exactly 1 argument, got %d", len(c.Args))
	}
	u := c.Args[0]
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	two := ast.NewNumberLiteral(big.NewRat(2, 1))

	if fb.branchSafeRadicals {
		// Principal branch: arccosh z = log(z + sqrt(z-1)*sqrt(z+1)), the square of NIST Handbook 4.37.21
		// (arccosh z = 2 ln(((z+1)/2)^(1/2) + ((z-1)/2)^(1/2))). The merged sqrt(z^2-1) below is the
		// same function only for Re z > 0 (NIST 4.37.19 takes the other sign for Re z < 0), so its
		// derivative 1/sqrt(z^2-1) is wrong for real z < -1 (Ferratica-zajtn). The two
		// radicals stay apart unless sqrtMergeIsBranchSafe proves the merge.
		root := ast.NewMul(ast.NewCall("sqrt", ast.NewSub(u, one)), ast.NewCall("sqrt", ast.NewAdd(cloneExprAST(u), one)))
		return fb.Build(ast.NewLog(ast.NewAdd(cloneExprAST(u), root)))
	}
	u2 := ast.NewPower(u, two)                // u^2
	radicand := ast.NewSub(u2, one)           // u^2 - 1
	sqrtExpr := ast.NewCall("sqrt", radicand) // sqrt(u^2-1)
	sum := ast.NewAdd(u, sqrtExpr)            // u + sqrt(u^2-1)
	return fb.Build(ast.NewLog(sum))
}

// ensureTanExtension creates (or reuses) a tangent extension for tan(arg).
// It returns the RationalFunc representing the tan variable, along with its name.
func (fb *FieldBuilder) ensureTanExtension(callExpr *ast.CallExpr) (*RationalFunc, string, error) {
	if callExpr == nil || callExpr.Callee == nil || strings.ToLower(callExpr.Callee.Name) != "tan" || len(callExpr.Args) != 1 {
		return nil, "", fmt.Errorf("ensureTanExtension: expected tan(...) call")
	}

	// Reuse an existing tan extension if we've already built this call.
	exprKey := formatExprKey(callExpr)
	if varName, exists := fb.getCachedVarName(exprKey); exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), varName, nil
	}
	if cached, ok := fb.getCachedExprResult(exprKey); ok {
		return cached, "", nil
	}

	// Build the inner argument, with a hyperbolic call of the base variable in it written through
	// exp (expandBaseVarHyperbolicCalls). Built over the placeholder, whose derivative is read as
	// 0, tan(cosh(x)) was adjoined as the tangent of a constant, and every trigonometric function
	// of a hyperbolic call with it: sin, cos, sec, csc and cot are built from this generator
	// (Ferratica-ouwe9).
	innerArgExpr, expandedArg := fb.expandBaseVarHyperbolicCalls(callExpr.Args[0])
	innerArgRat, innerErr := fb.Build(innerArgExpr)
	if innerErr != nil {
		return nil, "", fmt.Errorf("tan argument: %w", innerErr)
	}
	innerArgRat = innerArgRat.Simplify()

	semKey := fb.semanticFuncKey("tan", innerArgRat)
	if varName, exists := fb.getCachedVarName(semKey); exists {
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), varName, nil
	}
	if cached, ok := fb.getCachedExprResult(semKey); ok {
		fb.setCachedExprResult(exprKey, cached)
		return cached, "", nil
	}

	// Do not impose a linear-argument restriction here: tan(arg) extensions are valid
	// whenever D(arg) is in the current field (handled by AddTanExtension/dependency checks).

	// Generate new variable name for tan(arg)
	tanVar := fb.NextVarName("u")

	// Tangent structure theorem (Bronstein Thm 9.3.2(ii), Cor 9.3.2(iv), printed pp.288-292):
	// adjoin u = tan(arg) with D(u) = (1+u²)·D(arg) only when it is a monomial; otherwise return
	// tan(arg) as an element of the field (re-basing an existing tangent on a smaller angle when
	// needed), or decline (tangent_structure.go, builder_tangent.go).
	subst, extVar, tanExtErr := fb.adjoinOrRewriteTangent(innerArgRat, tanVar)
	if tanExtErr != nil {
		return nil, "", fmt.Errorf("failed to add tan extension: %w", tanExtErr)
	}

	// If substitution returned, use it instead of creating new variable
	if subst != nil {
		// No new variable was created, so cache full result by expression key.
		fb.setCachedExprResult(exprKey, subst)
		fb.setCachedExprResult(semKey, subst)
		return subst, "", nil
	}

	// Normal case - extension was created with extVar
	// Cache mappings for formatting and deduplication
	innerArgStr := fb.FormatWithSubstitution(innerArgRat.String())
	if expandedArg {
		// Shown with the argument as it was written: tan(cosh(x)), not tan((exp(2*x) + 1)/(2*exp(x))).
		if written := strings.TrimSpace(formatExpr(callExpr.Args[0])); written != "" {
			innerArgStr = written
		}
	}
	fb.VarToExpr[extVar] = ExtensionInfo{
		FuncName: "tan",
		ArgStr:   innerArgStr,
	}
	fb.ExprMap[exprKey] = extVar
	fb.ExprMap[semKey] = extVar

	// Return the tan variable as a RationalFunc
	return NewRationalFunc(NewPolyVar(extVar), polyOne), extVar, nil
}

// isNumberLiteralOne reports whether the number literal is exactly 1.
func isNumberLiteralOne(n *ast.NumberLiteral) bool {
	if n == nil || n.Value == nil {
		return false
	}
	return n.Value.Cmp(big.NewRat(1, 1)) == 0
}

// isNumberLiteralTwo reports whether the number literal is exactly 2.
func isNumberLiteralTwo(n *ast.NumberLiteral) bool {
	if n == nil || n.Value == nil {
		return false
	}
	return n.Value.Cmp(big.NewRat(2, 1)) == 0
}

// isNumberLiteralZero reports whether the number literal is exactly 0.
func isNumberLiteralZero(n *ast.NumberLiteral) bool {
	if n == nil || n.Value == nil {
		return false
	}
	return n.Value.Sign() == 0
}

func matchSqrtOneMinusTanhSquared(expr ast.Expr) (ast.Expr, bool) {
	sub, ok := expr.(*ast.BinaryExpr)
	if !ok || sub.Op != ast.BinarySub {
		return nil, false
	}
	leftLit, ok := sub.Left.(*ast.NumberLiteral)
	if !ok || !isNumberLiteralOne(leftLit) {
		return nil, false
	}
	pow, ok := sub.Right.(*ast.BinaryExpr)
	if !ok || pow.Op != ast.BinaryPow {
		return nil, false
	}
	expLit, ok := pow.Right.(*ast.NumberLiteral)
	if !ok || !isNumberLiteralTwo(expLit) {
		return nil, false
	}
	call, ok := pow.Left.(*ast.CallExpr)
	if !ok || call.Callee == nil || call.Callee.Name != "tanh" || len(call.Args) != 1 {
		return nil, false
	}
	return call.Args[0], true
}

// tryFlattenNestedSqrt detects sqrt(y) where y is itself a sqrt extension (y² = x),
// and flattens it to a single 4th-root extension (z⁴ = x) instead of nested sqrt.
// Returns the flattened result and true if successful, or (nil, false) to fall through.
func (fb *FieldBuilder) tryFlattenNestedSqrt(argRat *RationalFunc, exprKey string) (*RationalFunc, bool) {
	// argRat must represent a pure variable: Den=1, Num = single term of degree 1 with coeff 1.
	if !argRat.Den.IsOne() || argRat.Num.Var == "" || argRat.Num.Degree() != 1 || argRat.Num.Const != nil {
		return nil, false
	}
	head := argRat.Num.Head
	if head == nil || head.Next != nil || head.Exp != 1 || head.Coeff == nil || !head.Coeff.IsOne() {
		return nil, false
	}

	sqrtVar := argRat.Num.Var
	info, exists := fb.VarToExpr[sqrtVar]
	if !exists || info.FuncName != "sqrt" {
		return nil, false
	}

	// This is sqrt(sqrtVar) where sqrtVar = sqrt(something).
	// Find the underlying radicand from sqrtVar's minimal polynomial (sqrtVar² - radicand = 0).
	for _, ext := range fb.Field.Extensions {
		if ext.Var != sqrtVar || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		if ext.MinimalPoly.Const == nil || ext.MinimalPoly.Degree() != 2 {
			break
		}
		radicand := ext.MinimalPoly.Const.Neg()

		// Check if radicand is the pure base variable x.
		if !radicand.Den.IsOne() || radicand.Num.Var != fb.baseVar ||
			radicand.Num.Degree() != 1 || radicand.Num.Const != nil {
			break
		}
		radHead := radicand.Num.Head
		if radHead == nil || radHead.Next != nil || radHead.Exp != 1 || radHead.Coeff == nil || !radHead.Coeff.IsOne() {
			break
		}

		// sqrt(sqrt(x)) = x^(1/4). Create a 4th-root extension instead.
		newVar := fb.NextVarName("y")
		xPoly := NewPolyOverFieldVar(fb.baseVar)
		minPoly := constructMinimalPolyNthRoot(newVar, xPoly, 4)
		if err := fb.Field.AddAlgebraicExtension(minPoly, newVar); err != nil {
			break // Fall through to normal handling
		}
		fb.ExprMap[exprKey] = newVar
		fb.VarToExpr[newVar] = ExtensionInfo{
			FuncName: "pow",
			ArgStr:   fmt.Sprintf("%s^(1/4)", fb.baseVar), // a form the parser reads back
		}
		// sqrt(sqrt(x)) = x^(1/4) on principal branches: arg(sqrt z) = arg(z)/2 in (-pi/2, pi/2].
		fb.recordRadicalForm(newVar, NewRationalFunc(NewPolyVar(fb.baseVar), polyOne), 1, 4)
		return NewRationalFunc(NewPolyVar(newVar), polyOne), true
	}

	return nil, false
}

func (fb *FieldBuilder) tryBuildNestedSqrtAST(arg ast.Expr, exprKey string) (*RationalFunc, bool, error) {
	inner, ok := arg.(*ast.CallExpr)
	if !ok || inner == nil || inner.Callee == nil || strings.ToLower(inner.Callee.Name) != "sqrt" || len(inner.Args) != 1 {
		return nil, false, nil
	}

	radicand, err := fb.Build(inner.Args[0])
	if err != nil {
		return nil, false, fmt.Errorf("nested sqrt argument: %w", err)
	}
	radicand = radicand.Simplify()
	// sqrt(sqrt(f)) is the principal fourth root f^(1/4); a perfect fourth power f = s^4 gives |s|.
	if root, ok, err := fb.perfectNthRoot(radicand, radicand, 1, 4, fb.sqrtSquareDetectionVar(radicand)); err != nil {
		return nil, false, err
	} else if ok {
		return root, true, nil
	}
	if existing, ok, err := fb.existingRadicalRoot(radicand, radicand, 1, 4); err != nil {
		return nil, false, err
	} else if ok {
		if existing != nil && existing.Den != nil && existing.Den.IsOne() && existing.Num != nil && existing.Num.Var != "" && existing.Num.Const == nil && existing.Num.Head != nil && existing.Num.Head.Next == nil && existing.Num.Head.Exp == 1 {
			fb.ExprMap[exprKey] = existing.Num.Var
		}
		return existing, true, nil
	}

	if fb.promoteNumericRadicalsToConstantField {
		if constant, ok, err := fb.numericRadicalPower(radicand, 1, 4); err != nil || ok {
			return constant, ok, err
		}
		if base, isRat := rationalFuncAsRat(radicand); isRat {
			if constant, ok, err := fb.promoteNumericRootConstant(base, 1, 4); err != nil || ok {
				return constant, ok, err
			}
		}
	}

	key := fmt.Sprintf("nthroot4(%s)", radicand.CanonicalKey())
	if varName, exists := fb.ExprMap[key]; exists {
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), true, nil
	}

	newVar := fb.NextVarName("y")
	radicandPoly := RationalFuncToPolyOverField(radicand, fb.Field.GetTopVariable())
	minPoly := constructMinimalPolyNthRoot(newVar, radicandPoly, 4)
	if minPoly == nil {
		return nil, false, fmt.Errorf("failed to construct minimal polynomial for nested sqrt")
	}
	if err := fb.Field.AddAlgebraicExtension(minPoly, newVar); err != nil {
		return nil, false, fmt.Errorf("failed to add nested sqrt extension: %w", err)
	}
	fb.ExprMap[key] = newVar
	fb.ExprMap[exprKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "pow",
		ArgStr:   fmt.Sprintf("(%s)^(1/4)", fb.FormatWithSubstitution(radicand.String())),
	}
	fb.recordRadicalForm(newVar, radicand, 1, 4)
	return NewRationalFunc(NewPolyVar(newVar), polyOne), true, nil
}

// buildSqrt handles sqrt(f) as an algebraic square root inside the differential-field
// builder. This is intentionally distinct from the principal analytic square root used
// by the standalone complex helpers: the Trager/Bronstein algebraic pipeline needs
// perfect-square collapse such as sqrt((x^2-1)^2) -> x^2-1, whereas the analytic branch
// is defined by Arg in (-pi, pi] and is handled separately in complex_standalone.go.
func (fb *FieldBuilder) buildSqrt(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("sqrt requires exactly 1 argument, got %d", len(c.Args))
	}

	if sechArg, ok := matchSqrtOneMinusTanhSquared(c.Args[0]); ok {
		// sqrt(1-tanh(u)^2) = sech(u) needs Re sech(u) > 0, i.e. a real u: for u = i*x it is |sec x|.
		if fb.branchSafeRadicals && !fb.isProvablyRealExprAST(sechArg) {
			return nil, branchUnsafeRadicalError("sqrt(1-tanh(u)^2) is sech(u) only for a real u")
		}
		sechCall := &ast.CallExpr{
			Callee: ast.NewVariable("sech"),
			Args:   []ast.Expr{sechArg},
		}
		return fb.buildSech(sechCall)
	}

	// Generate a key for this expression to check for duplicates
	exprKey := formatExprKey(c)
	if varName, exists := fb.getCachedVarName(exprKey); exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	if result, ok, err := fb.tryBuildNestedSqrtAST(c.Args[0], exprKey); err != nil {
		return nil, err
	} else if ok {
		return result, nil
	}

	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("sqrt argument: %w", err)
	}
	if argRat, err = radicandModuloConstants(argRat, fb.Field); err != nil {
		return nil, fmt.Errorf("sqrt argument: %w", err)
	}
	argRat = argRat.Simplify()
	// sqrt(0) = 0 is already in the field. Adjoining y with y^2 = 0 would make the tower a
	// non-field (y is a zero divisor), and the radical-reuse step then inverted the zero
	// radicand and panicked (Ferratica-g85c4: a route's candidate for
	// 1/(x*sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4)) carried sqrt(2+2*a-2*(1+a)) = sqrt(0) inside a log).
	if argRat.IsZero() {
		return rationalZero, nil
	}

	semKey := fb.semanticFuncKey("sqrt", argRat)
	if varName, exists := fb.getCachedVarName(semKey); exists {
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	if cached, ok := fb.getCachedExprResult(semKey); ok {
		fb.setCachedExprResult(exprKey, cached)
		return cached, nil
	}

	// If the radicand is a perfect square in the current coefficient field, don't introduce
	// an algebraic extension at all: sqrt(s^2) = s is already in the field.
	//
	// Source: Trager/images/Chapter 2/page-247.png (Chapter 2, "Integral Basis"): algebraic
	// functions over K(x) satisfy a unique monic irreducible polynomial.
	// Source: Trager/images/Appendix/page_287.png (Appendix A.2): we may assume the defining
	// polynomial has no factors of multiplicity >= n; for n=2, extract square factors.
	//
	// On principal branches sqrt(s^2) is |s|, not s (Corless-Jeffrey p.32, Aslaksen test 2), so the
	// branch-safe builder extracts the root only where the sign of s is proved (perfectNthRoot).
	if root, ok, err := fb.perfectNthRoot(argRat, argRat, 1, 2, fb.sqrtSquareDetectionVar(argRat)); err != nil {
		return nil, err
	} else if ok {
		return root, nil
	}

	// Check if argRat is a pure variable that is itself a sqrt extension.
	// If so, flatten sqrt(sqrt(x)) to a single 4th-root extension (y⁴ = x).
	if result, ok := fb.tryFlattenNestedSqrt(argRat, exprKey); ok {
		return result, nil
	}

	// Delegate sqrt creation/deduplication to ensureSqrtOfRational so all sqrt-introducing
	// paths (e.g. arcsin/arcsec derivatives) share the same algebraic extension variable
	// when the radicand is equal in the current field.
	sqrtRat, err := fb.ensureSqrtOfRational(argRat, fb.FormatWithSubstitution(argRat.String()))
	if err != nil {
		return nil, err
	}
	// Only cache radicand → variable when sqrtRat is a SINGLE radical generator (1·v).
	// ensureSqrtOfRational may legitimately return a PRODUCT of existing radicals, e.g.
	// sqrt(x²+x) = sqrt(x)·sqrt(x+1) = y2·y1; for such a product the leading PolyMV.Var is
	// y1 but the value is NOT y1, so caching semKey → y1 would falsely equate
	// sqrt(x²+x) with sqrt(x+1), corrupting later lookups (the cause of wrong/very slow
	// differentiation of antiderivatives containing sqrt(a)/sqrt(b) terms).
	if v, ok := rationalFuncSingleGeneratorVar(sqrtRat); ok {
		fb.ExprMap[exprKey] = v
		fb.ExprMap[semKey] = v
	}
	return sqrtRat, nil
}

// rationalFuncSingleGeneratorVar reports whether r is exactly a single field generator
// (1·v with no other terms, unit coefficient, and unit denominator), returning that
// variable name. A product or sum of generators (e.g. y2·y1) returns ok=false.
func rationalFuncSingleGeneratorVar(r *RationalFunc) (string, bool) {
	if r == nil || r.Den == nil || !r.Den.IsOne() || r.Num == nil {
		return "", false
	}
	p := r.Num
	if p.Var == "" || p.Const != nil || p.Head == nil || p.Head.Next != nil {
		return "", false
	}
	t := p.Head
	if t.Exp != 1 || t.Coeff == nil || !t.Coeff.IsConstant() || !t.Coeff.IsOne() {
		return "", false
	}
	return p.Var, true
}

// PerfectNthRootInField is the exported form of tryPerfectNthRootInField: it returns s with
// s^degree = r when the exact perfect-power test (squarefree factorization in mainVar, rational
// content root) finds one. ok = false decides nothing about r: it is not a proof that r is not a
// degree-th power (the content over the other variables must be rational for the test to succeed).
func PerfectNthRootInField(r *RationalFunc, degree int, mainVar string) (*RationalFunc, bool, error) {
	return tryPerfectNthRootInField(r, degree, mainVar)
}

func tryPerfectNthRootInField(r *RationalFunc, degree int, mainVar string) (*RationalFunc, bool, error) {
	if r == nil || r.IsZero() || mainVar == "" || degree <= 1 {
		return nil, false, nil
	}
	// A value that is not a rational degree-th power at one rational point proves r is not a
	// degree-th power, so the squarefree factorizations below are skipped
	// (power_point_obstruction.go, Ferratica-ib1ic). No proof: the exact test decides
	// as before.
	if rationalFuncProvedNonPowerAtPoint(r, degree) {
		return nil, false, nil
	}

	num := PolyMVToPolyOverField(r.Num, mainVar)
	den := PolyMVToPolyOverField(r.Den, mainVar)
	if den.IsZero() {
		return nil, false, fmt.Errorf("nth-root: radicand denominator is zero")
	}

	rootNum, ok, err := nthRootPolyOverFieldIfPerfectPower(num, degree)
	if err != nil || !ok {
		return nil, false, err
	}
	rootDen, ok, err := nthRootPolyOverFieldIfPerfectPower(den, degree)
	if err != nil || !ok {
		return nil, false, err
	}

	rootRF, err := polyOverFieldFracToRationalFuncMultivariate(rootNum, rootDen)
	if err != nil {
		return nil, false, err
	}
	if polyOverFieldHasNonUnitCoefficientDenominator(rootNum) || polyOverFieldHasNonUnitCoefficientDenominator(rootDen) {
		rootPow := rationalOne
		for i := 0; i < degree; i++ {
			rootPow = rootPow.Mul(rootRF).Simplify()
		}
		if !rootPow.Sub(r).Simplify().IsZero() {
			return nil, false, nil
		}
	}
	return rootRF.Simplify(), true, nil
}

func (fb *FieldBuilder) sqrtSquareDetectionVar(r *RationalFunc) string {
	if fb == nil || r == nil {
		return ""
	}
	if fb.Field != nil {
		if v := GetTopVariableRationalFunc(r, fb.Field); v != "" {
			return v
		}
		if fb.Field.BaseVar != "" {
			return fb.Field.BaseVar
		}
		return fb.Field.GetTopVariable()
	}
	return fb.baseVar
}

func ratValueIfConstant(r *RationalFunc) (*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return new(big.Rat), true
	}
	if r.Num.Degree() != 0 || r.Den.Degree() != 0 {
		return nil, false
	}
	if r.Num.Const == nil || r.Den.Const == nil {
		return nil, false
	}
	if r.Den.Const.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

func intSqrtIfPerfectSquare(n *big.Int) *big.Int {
	if n == nil || n.Sign() < 0 {
		return nil
	}
	s := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(new(big.Int).Set(s), s).Cmp(n) == 0 {
		return s
	}
	return nil
}

func intNthRootIfPerfectPower(n *big.Int, degree int) *big.Int {
	if n == nil || degree <= 0 {
		return nil
	}
	if n.Sign() == 0 {
		return new(big.Int)
	}
	if degree == 1 {
		return new(big.Int).Set(n)
	}
	if degree == 2 {
		return intSqrtIfPerfectSquare(n)
	}
	if n.Sign() < 0 {
		if degree%2 == 0 {
			return nil
		}
		absRoot := intNthRootIfPerfectPower(new(big.Int).Abs(new(big.Int).Set(n)), degree)
		if absRoot == nil {
			return nil
		}
		return absRoot.Neg(absRoot)
	}

	one := big.NewInt(1)
	low := new(big.Int)
	high := new(big.Int).Set(n)
	for low.Cmp(high) <= 0 {
		mid := new(big.Int).Add(low, high)
		mid.Rsh(mid, 1)

		pow := new(big.Int).Exp(new(big.Int).Set(mid), big.NewInt(int64(degree)), nil)
		switch pow.Cmp(n) {
		case 0:
			return mid
		case -1:
			low = mid.Add(mid, one)
		default:
			high = mid.Sub(mid, one)
		}
	}
	return nil
}

func ratSqrtIfPerfectSquare(r *big.Rat) (*big.Rat, bool) {
	if r == nil || r.Sign() < 0 {
		return nil, false
	}
	if r.Sign() == 0 {
		return new(big.Rat), true
	}
	numS := intSqrtIfPerfectSquare(r.Num())
	denS := intSqrtIfPerfectSquare(r.Denom())
	if numS == nil || denS == nil {
		return nil, false
	}
	return new(big.Rat).SetFrac(numS, denS), true
}

func ratNthRootIfPerfectPower(r *big.Rat, degree int) (*big.Rat, bool) {
	if r == nil || degree <= 0 {
		return nil, false
	}
	if r.Sign() == 0 {
		return new(big.Rat), true
	}
	if degree == 1 {
		return new(big.Rat).Set(r), true
	}
	if degree == 2 {
		return ratSqrtIfPerfectSquare(r)
	}

	sign := r.Sign()
	if sign < 0 && degree%2 == 0 {
		return nil, false
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	if sign < 0 {
		num.Abs(num)
	}
	numRoot := intNthRootIfPerfectPower(num, degree)
	denRoot := intNthRootIfPerfectPower(den, degree)
	if numRoot == nil || denRoot == nil {
		return nil, false
	}
	if sign < 0 {
		numRoot.Neg(numRoot)
	}
	return new(big.Rat).SetFrac(numRoot, denRoot), true
}

func nthRootPolyOverFieldIfPerfectPower(p *PolyOverField, degree int) (*PolyOverField, bool, error) {
	p = normalizePolyOverFieldInput(p)
	if degree <= 1 {
		return nil, false, nil
	}
	if p.IsZero() {
		return NewPolyOverFieldZero(), true, nil
	}

	factors, err := Squarefree(p)
	if err != nil {
		return nil, false, err
	}
	if len(factors) == 0 {
		return nil, false, nil
	}

	// Content must be a constant rational square.
	cPoly := factors[0]
	if cPoly == nil || cPoly.Const == nil {
		return nil, false, nil
	}
	cVal, ok := ratValueIfConstant(cPoly.Const)
	if !ok {
		return nil, false, nil
	}
	cRoot, ok := ratNthRootIfPerfectPower(cVal, degree)
	if !ok {
		return nil, false, nil
	}

	root := NewPolyOverFieldConst(NewRationalConst(cRoot))
	one := NewPolyOverFieldConst(rationalOne)

	for i := 1; i < len(factors); i++ {
		fi := factors[i]
		if fi == nil || fi.IsOne() {
			continue
		}
		// A non-divisible multiplicity means p is not a perfect degree-th power.
		if i%degree != 0 {
			return nil, false, nil
		}
		exp := i / degree
		pow := one
		for k := 0; k < exp; k++ {
			pow = pow.Mul(fi)
		}
		root = root.Mul(pow)
	}

	// Canonicalize the rational sign when a root is only determined up to +/-1 in the base field.
	if degree%2 == 0 {
		if lcVal, ok := ratValueIfConstant(root.LeadingCoeff()); ok && lcVal.Sign() < 0 {
			minusOne := NewRationalConst(big.NewRat(-1, 1))
			root = root.Mul(NewPolyOverFieldConst(minusOne))
		}
	}

	// Mandatory soundness gate (Ferratica-y1od/8ic4): the reconstruction above
	// TRUSTS the squarefree decomposition's content/factor bookkeeping. Over parametric
	// coefficient fields that bookkeeping has drifted before (an inconsistent
	// content-1-beside-scaled-factor split emitted a 4×-wrong discriminant sqrt, which
	// factored parametric quadratics with wrong roots and corrupted Rothstein-Trager
	// log arguments downstream). root^degree = p is one cheap multiplication chain
	// against work already done — verify it EXACTLY and decline rather than return a
	// wrong root as fact.
	pow := NewPolyOverFieldConst(rationalOne)
	for k := 0; k < degree; k++ {
		pow = pow.Mul(root)
	}
	if !pow.Sub(p).IsZero() {
		return nil, false, nil
	}

	return root, true, nil
}

func polyOverFieldHasNonUnitCoefficientDenominator(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	if p.Const != nil && p.Const.Den != nil && !p.Const.Den.IsOne() {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && t.Coeff.Den != nil && !t.Coeff.Den.IsOne() {
			return true
		}
	}
	return false
}

func tryPerfectSquareSqrtInField(r *RationalFunc, mainVar string) (*RationalFunc, bool, error) {
	return tryPerfectNthRootInField(r, 2, mainVar)
}

// buildExp handles exp(f) by creating an exponential extension t = exp(f).
func (fb *FieldBuilder) buildExp(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("exp requires exactly 1 argument, got %d", len(c.Args))
	}

	exprKey := formatExprKey(c)
	if cached, ok := fb.getCachedExprResult(exprKey); ok {
		return cached, nil
	}

	// Canonicalize exp(k*log(f)) -> f^k for rational k.
	// Source: Bronstein/Chapter 5/page_149.png (Definition 5.1.3: t = log(b), t = e^b;
	// exp(log(b)) = b and exp(k*log(b)) = b^k by repeated application).
	if p, q, baseExpr, ok := fb.extractLogCoeff(c.Args[0]); ok {
		if q == 0 {
			return nil, fmt.Errorf("exp(log(...)) coefficient has zero denominator")
		}
		if p == 0 {
			return rationalOne, nil
		}
		baseRat, err := fb.Build(baseExpr)
		if err != nil {
			return nil, fmt.Errorf("exp(log(...)) argument: %w", err)
		}
		if q == 1 {
			res, err := rationalFuncPowInt(baseRat, p)
			if err == nil {
				recordTowerExpOfLog(fb.Field, baseRat, p, q, res, false)
			}
			return res, err
		}
		if inField, ok, err := fb.tryRewriteExpLogRationalPowerInField(baseRat, p, q); err != nil {
			return nil, err
		} else if ok {
			recordTowerExpOfLog(fb.Field, baseRat, p, q, inField, false)
			return inField, nil
		}
		// Not currently representable in the existing tower: explicitly adjoin
		// the needed algebraic extension for the rational power.
		res, err := fb.buildRationalPower(baseRat, baseExpr, p, q)
		if err == nil {
			recordTowerExpOfLog(fb.Field, baseRat, p, q, res, true)
		}
		return res, err
	}

	// exp(r*i*arctan(u)) with u real is the principal power ((1+i*u)/(1-i*u))^(r/2), algebraic over
	// Q(i)(x): with √−1 a constant an arctangent is a logarithm (Bronstein Lemma 9.3.3 case 1c,
	// printed p.287), so it must not become a hyperexponential monomial (Ferratica-j41ys;
	// exp_imaginary_angle.go has the branch argument). This runs before the exp((n/d)*g)
	// canonicalization below, which would otherwise split exp(2*i*arctan(u)) into exp(i*arctan(u))^2.
	if res, ok, err := fb.rewriteExpImaginaryArctan(c.Args[0]); err != nil {
		return nil, err
	} else if ok {
		return res, nil
	}

	// Canonicalize exp((n/d)*g) to exp(g/d)^n for nonzero integer n != 1.
	// This is the exact exponential-monomial dependency relation used by
	// Bronstein's elementary differential fields.  It avoids adjoining
	// algebraically dependent towers such as x^(3a) and x^(2a) separately:
	// both are powers of the shared generator exp(a*log(x)).
	if n, baseArg, ok := extractPowerScaledExpArgument(c.Args[0]); ok && (n > 1 || n < -1) && baseArg != nil && exprDependsOnVariable(baseArg, fb.baseVar) {
		// With √−1 a constant, exp(2*i*a) over tan(a) is the element (1+i*tan a)/(1-i*tan a) of K,
		// while exp(i*a) is only algebraic over K: try the whole exponent before splitting it
		// (Bronstein Lemma 9.3.3 case 1d; Ferratica-j41ys).
		if res, ok, err := fb.rewriteImaginaryAngleExpBeforeSplit(c.Args[0]); err != nil {
			return nil, err
		} else if ok {
			return res, nil
		}
		baseExp, err := fb.buildExp(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "exp"},
			Args:   []ast.Expr{baseArg},
		})
		if err != nil {
			return nil, err
		}
		return rationalFuncPowInt(baseExp, n)
	}

	// Canonicalize exp(k*x) (k>1 integer) to powers of a single exp(x) generator.
	if k, ok := extractIntMultipleOfBaseVar(c.Args[0], fb.baseVar); ok && k > 1 {
		xRat := NewRationalFunc(NewPolyVar(fb.baseVar), polyOne)
		baseExpKey := fb.semanticFuncKey("exp", xRat)
		baseVarName, exists := fb.getCachedVarName(baseExpKey)
		if !exists {
			// Create the base exp(x) extension.
			baseVarName = fb.NextVarName("t")
			if err := fb.Field.AddExpExtension(xRat, baseVarName); err != nil {
				return nil, fmt.Errorf("failed to add exp extension: %w", err)
			}
			fb.ExprMap[baseExpKey] = baseVarName
			fb.ExprMap[fmt.Sprintf("exp(%s)", fb.baseVar)] = baseVarName
			fb.VarToExpr[baseVarName] = ExtensionInfo{
				FuncName: "exp",
				ArgStr:   fb.baseVar,
			}
		}
		// Return t^k
		return NewRationalFunc(newPolyVarExp(baseVarName, k), polyOne), nil
	}

	// A hyperbolic call of the base variable in the operand is built from its exp definition, never
	// left as buildSymbolicHyperbolic's derivative-0 placeholder (expandBaseVarHyperbolicCalls). The
	// constancy tests below read the placeholder as a constant: exp(n*cosh(x)) became the constant
	// cexp1 and the core answered x*exp(n*cosh(x)) with x^2*exp(n*cosh(x))/2; exp(x+cosh(x)) split
	// into exp(x) times a constant; 2^cosh(x) = exp(cosh(x)*log(2)) likewise (Ferratica-il1w7).
	// Built from the definition, the operand b = n*(E + 1/E)/2 lies in k = K(E), E = exp(x), and
	// exp(b) is an exponential over k with Dt/t = Db (Bronstein, Symbolic Integration I, Def. 5.1.3,
	// printed p.133), a monomial with no new constants exactly when Db is not the logarithmic
	// derivative of a k-radical (Thm 5.1.2, p.130). The checks below decide that for the true b.
	// This runs after the exp(k*log(f)) and exp((n/d)*g) canonicalizations, so exp(2*cosh(x)) is
	// exp(cosh(x))^2 and a radical exp(log(f)/q) keeps the radical builder's own handling.
	if expanded, changed := fb.expandBaseVarHyperbolicCalls(c.Args[0]); changed {
		res, err := fb.buildExp(&ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{expanded}})
		if err != nil {
			return nil, err
		}
		fb.showExpGeneratorWithWrittenOperand(res, c.Args[0])
		return res, nil
	}

	// 1. Build the argument as a RationalFunc
	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("exp argument: %w", err)
	}
	argRat = argRat.Simplify()

	// exp(constant) is a constant. Represent it as a single symbolic constant variable
	// so we don't create redundant (and potentially problematic) exp extensions with D=0.
	//
	// Example: ∫ exp(1) dx = exp(1)*x, where exp(1) is an (unspecified) constant in Const(K).
	if argRat != nil && IsConstantInField(argRat, fb.Field) {
		// exp(0) = 1
		if argRat.IsZero() {
			return rationalOne, nil
		}
		return fb.expOfConstantFactor(argRat), nil
	}

	if replacement, ok, err := fb.tryRewriteExpWithStructure(argRat); err != nil {
		return nil, fmt.Errorf("exp canonicalization failed: %w", err)
	} else if ok {
		return replacement, nil
	}

	// Semantic cache: stable under commutativity and other simplifications in Build().
	semKey := fb.semanticFuncKey("exp", argRat)
	if cached, ok := fb.getCachedExprResult(semKey); ok {
		// Also backfill the syntactic key for faster future hits.
		fb.setCachedExprResult(exprKey, cached)
		return cached, nil
	}
	if varName, exists := fb.getCachedVarName(semKey); exists {
		// Also backfill the syntactic key for faster future hits.
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	// Legacy fallback: exact syntactic duplicate. This is intentionally after
	// structure rewrite + semantic cache so dependent forms cannot bypass
	// canonicalization through a stale syntactic cache entry.
	if varName, exists := fb.getCachedVarName(exprKey); exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	// 2. Generate new variable name
	newVar := fb.NextVarName("t")

	// If the extension is algebraically dependent, try to reuse an existing exp
	// generator (possibly up to a constant factor) instead of failing.
	if dep, depErr := CheckExpDependency(argRat, fb.Field); depErr == nil && dep != nil {
		if reused, ok, reuseErr := fb.reuseDependentExp(dep, argRat); reuseErr != nil {
			return nil, reuseErr
		} else if ok {
			if varName, isVar := rationalFuncAsSingleGeneratorVar(reused); isVar {
				fb.ExprMap[exprKey] = varName
				fb.ExprMap[semKey] = varName
			} else {
				fb.setCachedExprResult(exprKey, reused)
				fb.setCachedExprResult(semKey, reused)
			}
			return reused, nil
		}
	}

	// 3. Add exponential extension
	err = fb.Field.AddExpExtension(argRat, newVar)
	if err != nil {
		return nil, fmt.Errorf("failed to add exp extension: %w", err)
	}

	// 4. Cache for deduplication and store reverse mapping
	fb.ExprMap[exprKey] = newVar
	fb.ExprMap[semKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "exp",
		ArgStr:   fb.FormatWithSubstitution(argRat.String()),
	}

	// 5. Return t (the variable itself)
	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) reuseDependentExp(dep *Extension, argRat *RationalFunc) (*RationalFunc, bool, error) {
	if fb == nil || dep == nil || argRat == nil {
		return nil, false, nil
	}
	if dep.Type != ExtensionExp {
		return nil, false, nil
	}

	base := NewRationalFunc(NewPolyVar(dep.Var), polyOne)
	if dep.Operand == nil {
		return base, true, nil
	}

	diff := argRat.Sub(dep.Operand).Simplify()
	if !IsConstantInField(diff, fb.Field) {
		return nil, false, nil
	}
	if diff.IsZero() {
		return base, true, nil
	}

	cFactor := fb.expOfConstantFactor(diff)
	return cFactor.Mul(base), true, nil
}

func (fb *FieldBuilder) getCachedExprResult(key string) (*RationalFunc, bool) {
	if fb == nil || key == "" || fb.exprResultCache == nil {
		return nil, false
	}
	r, ok := fb.exprResultCache[key]
	if !ok || r == nil {
		return nil, false
	}
	return r, true
}

func (fb *FieldBuilder) setCachedExprResult(key string, value *RationalFunc) {
	if fb == nil || key == "" || value == nil {
		return
	}
	if fb.exprResultCache == nil {
		fb.exprResultCache = make(map[string]*RationalFunc)
	}
	fb.exprResultCache[key] = value
}

func (fb *FieldBuilder) isKnownFieldOrConstantVar(name string) bool {
	if fb == nil || fb.Field == nil || name == "" {
		return false
	}
	if fb.Field.Contains(name) {
		return true
	}
	if fb.Field.GetAlgebraicConstant(name) != nil {
		return true
	}
	if fb.Field.DerivOp != nil && fb.Field.DerivOp.ConstantVars != nil && fb.Field.DerivOp.ConstantVars[name] {
		return true
	}
	return false
}

func (fb *FieldBuilder) getCachedVarName(key string) (string, bool) {
	if fb == nil || fb.ExprMap == nil || key == "" {
		return "", false
	}
	varName, ok := fb.ExprMap[key]
	if !ok || varName == "" {
		return "", false
	}
	if fb.isKnownFieldOrConstantVar(varName) {
		return varName, true
	}
	// Ignore malformed/stale entries (e.g. full expressions cached in ExprMap).
	delete(fb.ExprMap, key)
	return "", false
}

func rationalFuncAsSingleGeneratorVar(r *RationalFunc) (string, bool) {
	if r == nil || r.Num == nil || r.Den == nil || !r.Den.IsOne() {
		return "", false
	}
	if r.Num.Var == "" || r.Num.Const != nil || r.Num.Head == nil || r.Num.Head.Next != nil {
		return "", false
	}
	if r.Num.Head.Exp != 1 || r.Num.Head.Coeff == nil || !r.Num.Head.Coeff.IsOne() {
		return "", false
	}
	return r.Num.Var, true
}

// ensureSymbolicConstant creates or retrieves a symbolic constant variable.
// It handles caching, unique name generation, and registration in the differential field.
func (fb *FieldBuilder) ensureSymbolicConstant(cacheKey, namePrefix string, info ExtensionInfo) string {
	if fb.ExprMap != nil && cacheKey != "" {
		if existing, ok := fb.ExprMap[cacheKey]; ok && existing != "" {
			return existing
		}
	}

	name := fb.NextVarName(namePrefix)
	// Ensure name uniqueness in field
	if fb.Field != nil {
		for fb.Field.Contains(name) {
			name = fb.NextVarName(namePrefix)
		}
	}

	// Register as constant (D(c) = 0)
	if fb.Field != nil && fb.Field.DerivOp != nil {
		if fb.Field.DerivOp.ConstantVars == nil {
			fb.Field.DerivOp.ConstantVars = make(map[string]bool)
		}
		fb.Field.DerivOp.ConstantVars[name] = true
	}

	if fb.VarToExpr != nil {
		fb.VarToExpr[name] = info
	}
	if fb.Field != nil {
		fb.Field.FreeParameters.noteBuilderConstant(name)
	}

	if fb.ExprMap != nil && cacheKey != "" {
		fb.ExprMap[cacheKey] = name
	}
	return name
}

func (fb *FieldBuilder) ensureExpOfConstant(c *RationalFunc) string {
	key := "expconst:" + c.CanonicalKey()
	info := ExtensionInfo{FuncName: "exp", ArgStr: fb.FormatWithSubstitution(c.String())}
	name := fb.ensureSymbolicConstant(key, "cexp", info)
	if r, ok := rationalFuncAsRat(c); ok && r.Sign() != 0 {
		fb.noteTranscendentalNumber(name) // Lindemann: exp(r) is transcendental for rational r != 0
	}
	return name
}

// expOfConstantFactor returns exp(c) as a field element for a constant c.
//
// By default this is one opaque symbol per distinct c, which is what makes an answer render
// exp(2) rather than exp(1)^2. Under CanonicalizeExpConstants it instead returns B^p for
// c = p/q, where B is a single base symbol standing for exp(1/q). That keeps the multiplicative
// relation e^a * e^b = e^(a+b) inside ordinary polynomial arithmetic, which is what lets a
// shifted-Ei sum certify zero (Ferratica-oey3).
//
// Constants with DIFFERENT denominators still get different bases, so exp(1/2) and exp(1/3) remain
// unrelated here. That is a completeness limit, not a soundness one: unrelated symbols can only
// make a true identity fail to certify, never make a false one certify -- exactly the situation
// that already held for every constant before this.
func (fb *FieldBuilder) expOfConstantFactor(c *RationalFunc) *RationalFunc {
	if !fb.CanonicalizeExpConstants {
		return NewRationalFunc(NewPolyVar(fb.ensureExpOfConstant(c)), polyOne)
	}
	rat, ok := rationalFuncAsRat(c)
	if !ok || rat.Sign() == 0 {
		return NewRationalFunc(NewPolyVar(fb.ensureExpOfConstant(c)), polyOne)
	}
	num := rat.Num()   // p
	den := rat.Denom() // q > 0
	if !num.IsInt64() || !den.IsInt64() {
		return NewRationalFunc(NewPolyVar(fb.ensureExpOfConstant(c)), polyOne)
	}
	p64, q64 := num.Int64(), den.Int64()
	if q64 <= 0 || p64 == 0 {
		return NewRationalFunc(NewPolyVar(fb.ensureExpOfConstant(c)), polyOne)
	}
	// One base per denominator: B_q = exp(1/q). B_1 = exp(1) IS Euler's number, so it is
	// the very symbol buildSymbol gives "e" (whose log buildLog already evaluates to 1).
	// With two symbols, e^4 (built as exp(4) = B_1^4) and e*e*e*e (the e symbol to the 4th)
	// were unrelated, a correct parametric answer mixing the two spellings failed the exact
	// comparison, and verification fell back to a standalone re-derivation costing ~20 GB
	// per instantiation (Ferratica-wdpi).
	var baseVar string
	if q64 == 1 {
		baseVar = fb.ensureSymbolicConstant("const:e", "c", ExtensionInfo{FuncName: "const", ArgStr: "e"})
	} else {
		baseKey := fmt.Sprintf("expbase:1/%d", q64)
		baseInfo := ExtensionInfo{FuncName: "exp", ArgStr: fmt.Sprintf("1/%d", q64)}
		baseVar = fb.ensureSymbolicConstant(baseKey, "cexpb", baseInfo)
	}

	n := p64
	neg := n < 0
	if neg {
		n = -n
	}
	pow := polyOne
	for i := int64(0); i < n; i++ {
		pow = pow.Mul(NewPolyVar(baseVar))
	}
	if neg {
		return NewRationalFunc(polyOne, pow)
	}
	return NewRationalFunc(pow, polyOne)
}

func (fb *FieldBuilder) extractLogCoeff(expr ast.Expr) (int, int, ast.Expr, bool) {
	if expr == nil {
		return 0, 0, nil, false
	}
	switch e := expr.(type) {
	case *ast.CallExpr:
		if logCall, ok := asLogCall(e); ok {
			return 1, 1, logCall.Args[0], true
		}
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			p, q, base, ok := fb.extractLogCoeff(e.Expr)
			if ok {
				return -p, q, base, true
			}
		}
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			if logCall, ok := asLogCall(e.Left); ok {
				if p, q, err := fb.extractRationalExponent(e.Right); err == nil {
					return p, q, logCall.Args[0], true
				}
			}
			if logCall, ok := asLogCall(e.Right); ok {
				if p, q, err := fb.extractRationalExponent(e.Left); err == nil {
					return p, q, logCall.Args[0], true
				}
			}
		case ast.BinaryDiv:
			if logCall, ok := asLogCall(e.Left); ok {
				if p, q, err := fb.extractRationalExponent(e.Right); err == nil {
					if p == 0 {
						return 0, 0, nil, false
					}
					// log(f)/(p/q) = (q/p)*log(f)
					num := q
					den := p
					if den < 0 {
						den = -den
						num = -num
					}
					return num, den, logCall.Args[0], true
				}
			}
		}
	}
	return 0, 0, nil, false
}

func asLogCall(expr ast.Expr) (*ast.CallExpr, bool) {
	call, ok := expr.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil {
		return nil, false
	}
	if len(call.Args) != 1 {
		return nil, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name == "log" || name == "ln" {
		return call, true
	}
	return nil, false
}

func isScaledSingleVar(p *PolyOverField) (varName string, scale *RationalFunc, ok bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return "", nil, false
	}
	if p.Var == "" || p.Head == nil || p.Head.Next != nil || p.Head.Exp != 1 {
		return "", nil, false
	}
	if p.Const != nil && !p.Const.IsZero() {
		return "", nil, false
	}
	if p.Head.Coeff == nil || p.Head.Coeff.IsZero() {
		return "", nil, false
	}
	return p.Var, p.Head.Coeff, true
}

func rationalFuncPowInt(r *RationalFunc, n int) (*RationalFunc, error) {
	if n == 0 {
		return rationalOne, nil
	}
	if r == nil {
		return nil, fmt.Errorf("nil base")
	}
	if r.IsZero() && n < 0 {
		return nil, fmt.Errorf("division by zero")
	}
	if n < 0 {
		p, err := rationalFuncPowInt(r.Inv(), -n)
		if err != nil {
			return nil, err
		}
		return p, nil
	}
	// n > 0
	result := rationalOne
	base := r
	exp := n
	for exp > 0 {
		if exp&1 == 1 {
			result = result.Mul(base)
		}
		exp >>= 1
		if exp > 0 {
			base = base.Mul(base)
		}
	}
	return result, nil
}

func coeffRatToInt(c *RationalFunc) (int, bool) {
	if c == nil || c.IsZero() {
		return 0, true
	}
	cRat, ok := rationalFuncAsRat(c)
	if !ok || !cRat.IsInt() {
		return 0, false
	}
	if !cRat.Num().IsInt64() {
		return 0, false
	}
	return int(cRat.Num().Int64()), true
}

func (fb *FieldBuilder) tryRewriteExpLogRationalPowerInField(baseRat *RationalFunc, p, q int) (*RationalFunc, bool, error) {
	if fb == nil || fb.Field == nil || baseRat == nil {
		return nil, false, nil
	}
	if q == 0 {
		return nil, false, fmt.Errorf("zero denominator in rational exponent")
	}
	if p == 0 {
		return rationalOne, true, nil
	}
	if q < 0 {
		p = -p
		q = -q
	}
	if q == 1 {
		res, err := rationalFuncPowInt(baseRat, p)
		if err != nil {
			return nil, false, err
		}
		return res, true, nil
	}

	neg := false
	if p < 0 {
		neg = true
		p = -p
	}
	g := gcdInt(p, q)
	p /= g
	q /= g
	if q == 1 {
		res, err := rationalFuncPowInt(baseRat, p)
		if err != nil {
			return nil, false, err
		}
		if neg {
			return res.Inv(), true, nil
		}
		return res, true, nil
	}

	basePow, err := rationalFuncPowInt(baseRat, p)
	if err != nil {
		return nil, false, err
	}
	if basePow == nil || basePow.IsZero() {
		return nil, false, nil
	}

	if existing, ok, err := fb.existingRadicalRoot(baseRat, basePow, p, q); err != nil {
		return nil, false, err
	} else if ok {
		if neg {
			return existing.Inv(), true, nil
		}
		return existing, true, nil
	}

	if q == 2 {
		if existing, ok, err := fb.tryExpressSqrtViaExistingQuadraticRadicals(basePow); err != nil {
			return nil, false, err
		} else if ok {
			if neg {
				return existing.Inv(), true, nil
			}
			return existing, true, nil
		}
		if root, ok, err := fb.perfectNthRoot(basePow, baseRat, p, 2, fb.sqrtSquareDetectionVar(basePow)); err != nil {
			return nil, false, err
		} else if ok {
			if neg {
				return root.Inv(), true, nil
			}
			return root, true, nil
		}
	}
	return nil, false, nil
}

func (fb *FieldBuilder) tryRewriteExpIntegerMultipleExistingOperand(argRat *RationalFunc) (*RationalFunc, bool, error) {
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil || argRat == nil {
		return nil, false, nil
	}
	dArg := fb.Field.DerivOp.DerivRationalFunc(argRat)
	if dArg == nil {
		return nil, false, nil
	}
	dArg = dArg.Simplify()

	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionExp || ext.Operand == nil || ext.Var == "" {
			continue
		}
		dBase := fb.Field.DerivOp.DerivRationalFunc(ext.Operand)
		if dBase == nil || dBase.IsZero() {
			continue
		}

		ratio := dArg.Div(dBase).Simplify()
		if !IsConstantInField(ratio, fb.Field) {
			continue
		}
		ratioRat, ok := rationalFuncAsRat(ratio)
		if !ok || ratioRat == nil || !ratioRat.IsInt() || !ratioRat.Num().IsInt64() {
			continue
		}
		n := int(ratioRat.Num().Int64())
		if n == 0 {
			continue
		}

		recon := ext.Operand.Mul(NewRationalConst(ratioRat))
		delta := argRat.Sub(recon).Simplify()
		if !IsConstantInField(delta, fb.Field) {
			continue
		}

		base := NewRationalFunc(NewPolyVar(ext.Var), polyOne)
		pow, err := rationalFuncPowInt(base, n)
		if err != nil {
			continue
		}
		if delta.IsZero() {
			return pow, true, nil
		}
		constSym := fb.expOfConstantFactor(delta)
		return pow.Mul(constSym), true, nil
	}
	return nil, false, nil
}

func (fb *FieldBuilder) tryRewriteExpWithStructure(argRat *RationalFunc) (*RationalFunc, bool, error) {
	if argRat == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, false, nil
	}
	if argRat.IsZero() {
		return rationalOne, true, nil
	}
	if reuse, ok, err := fb.tryRewriteExpIntegerMultipleExistingOperand(argRat); err != nil {
		return nil, false, err
	} else if ok {
		return reuse, true, nil
	}

	Df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	if Df == nil {
		return nil, false, nil
	}
	Df = Df.Simplify()

	// The (9.9) unknowns: logarithms and exponentials, plus arctangents and tangents through
	// 2i·(angle) when √−1 is a constant (exp_imaginary_angle.go, Ferratica-j41ys).
	terms := expStructureBasis(fb.Field)
	if len(terms) == 0 {
		return nil, false, nil
	}

	coeffs, ok, err := solveExpStructureSystem(Df, terms, fb.Field)
	if err != nil {
		return nil, false, err
	}
	if !ok {
		return nil, false, nil
	}

	recon := rationalZero
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		recon = recon.Add(terms[i].primitive.Mul(c))
	}
	delta := argRat.Sub(recon).Simplify()
	if !IsZeroInField(delta, fb.Field) && !IsConstantInField(delta, fb.Field) {
		return nil, false, nil
	}

	// exp(recon) = Π exp(primitive_i)^(r_i) with exp(primitive_i) = expValue_i in K: the log
	// operand, the exponential generator, (1+i*u)/(1-i*u) for an arctangent and (1+i*t)/(1-i*t)
	// for a tangent. Only INTEGER r_i give an element of K. A non-integer r_i means exp(argRat) is
	// algebraic of degree > 1 over K: no rewrite here, and ConstructElementaryExtension then
	// declines with *DependentExtensionError rather than adjoin a dependent monomial.
	product := rationalOne
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		exp, ok := coeffRatToInt(c)
		if !ok || exp == 0 || terms[i].expValue == nil {
			return nil, false, nil
		}
		base := terms[i].expValue
		if exp < 0 && terms[i].expValueInv != nil {
			base, exp = terms[i].expValueInv, -exp
		}
		pow, err := rationalFuncPowInt(base, exp)
		if err != nil {
			return nil, false, nil
		}
		product = product.Mul(pow)
	}

	// If argRat differs by a constant, factor it as exp(const)*exp(recon).
	if !IsZeroInField(delta, fb.Field) {
		constSym := fb.expOfConstantFactor(delta)
		product = product.Mul(constSym)
	}

	recordTowerExpRewrite(fb.Field, argRat, Df, terms, coeffs, product)
	return product, true, nil
}

const (
	structureFallbackMaxTermCount = 24
	structureFallbackMaxVarCount  = 3
)

func (fb *FieldBuilder) rationalFuncInCurrentField(r *RationalFunc) bool {
	if fb == nil || fb.Field == nil || r == nil {
		return false
	}
	constants := map[string]bool{}
	if fb.Field.DerivOp != nil && fb.Field.DerivOp.ConstantVars != nil {
		constants = fb.Field.DerivOp.ConstantVars
	}
	for _, v := range collectPolyVariables(r.Num) {
		if fb.Field.Contains(v) || constants[v] {
			continue
		}
		return false
	}
	for _, v := range collectPolyVariables(r.Den) {
		if fb.Field.Contains(v) || constants[v] {
			continue
		}
		return false
	}
	return true
}

func (fb *FieldBuilder) guardedFallbackEligible(target *RationalFunc) bool {
	if fb == nil || fb.Field == nil || target == nil {
		return false
	}
	// Guardrail: keep this fallback strictly for very small base-field cases.
	// Rich towers are handled by structure solves and dedicated integrators.
	if len(fb.Field.Extensions) != 0 || fieldHasExtensionType(fb.Field, ExtensionAlgebraic) {
		return false
	}
	if rationalFuncContainsUnprocessedCallVar(target) || rationalFuncContainsUnsupportedCallVar(target) {
		return false
	}
	termCount := countPolyMVTerms(target.Num) + countPolyMVTerms(target.Den)
	if termCount > structureFallbackMaxTermCount {
		return false
	}
	varSet := map[string]bool{}
	for _, v := range collectPolyVariables(target.Num) {
		varSet[v] = true
	}
	for _, v := range collectPolyVariables(target.Den) {
		varSet[v] = true
	}
	if len(varSet) > structureFallbackMaxVarCount {
		return false
	}
	return true
}

func (fb *FieldBuilder) tryGuardedIntegrateInField(target *RationalFunc) (*RationalFunc, bool, error) {
	if fb == nil || fb.Field == nil || fb.Field.DerivOp == nil || target == nil {
		return nil, false, nil
	}
	target = target.Simplify()
	if target.IsZero() {
		// D(v)=0 only determines v up to constants; this fallback must not
		// rewrite to an arbitrary constant representative.
		return nil, false, nil
	}
	if !fb.guardedFallbackEligible(target) {
		return nil, false, nil
	}

	topVar := fb.Field.GetTopVariable()
	num := convertPolyMVToPolyOverField(target.Num, topVar)
	den := convertPolyMVToPolyOverField(target.Den, topVar)
	res, err := Integrate(num, den, fb.Field)
	if err != nil || res == nil || !res.IsElementary {
		return nil, false, nil
	}
	if res.NonElementaryPart != nil && !res.NonElementaryPart.IsZero() {
		return nil, false, nil
	}
	if len(res.LogParts) > 0 || len(res.ExpLogParts) > 0 || len(res.RealLogParts) > 0 || len(res.ArctanParts) > 0 {
		return nil, false, nil
	}
	if res.RationalPartNum == nil || res.RationalPartDen == nil {
		return nil, false, nil
	}

	candidate, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
	if err != nil || candidate == nil {
		return nil, false, nil
	}
	candidate = candidate.Simplify()
	if !fb.rationalFuncInCurrentField(candidate) {
		return nil, false, nil
	}

	dCandidate := fb.Field.DerivOp.DerivRationalFunc(candidate)
	if dCandidate == nil {
		return nil, false, nil
	}
	if !IsZeroInField(dCandidate.Sub(target).Simplify(), fb.Field) {
		return nil, false, nil
	}
	return candidate, true, nil
}

// errLogStructureInconclusive reports that the structure-theorem system for log(a) returned a
// combination that failed the exact derivative check, so neither "dependent" nor "monomial" is
// proved. buildLog declines rather than adjoining log(a) unchecked (Ferratica-0y53q.1).
var errLogStructureInconclusive = fmt.Errorf("log structure check inconclusive: the Corollary 9.3.1 combination failed exact verification")

// tryRewriteLogWithStructure is rewriteOrCertifyLog without the monomial certificate: ok
// reports whether log(argRat) was rewritten over the existing generators.
func (fb *FieldBuilder) tryRewriteLogWithStructure(argRat *RationalFunc) (*RationalFunc, bool, error) {
	replacement, _, err := fb.rewriteOrCertifyLog(argRat)
	if err != nil {
		return nil, false, err
	}
	return replacement, replacement != nil, nil
}

// rewriteOrCertifyLog decides, for t = log(argRat) over the current field K, between the two
// cases of the algorithm on Bronstein printed p.285 (Bronstein/Images/Chapter 9/page_301.png):
//
//   - (9.8) has a solution r_i in Q (Corollary 9.3.1(i), printed p.284): then v = Σ r_i t_i +
//     Σ r_i a_i satisfies Dv = Da/a, and c = t − v is a CONSTANT. The returned replacement is
//     v + c, where c is a locally constant symbol (dependentLogWithConstant) unless the identity
//     t = v is proved on the principal branch, in which case c is omitted (or is an explicit
//     log of a positive rational constant).
//   - (9.8) has no solution: t is a monomial over K (Theorem 5.1.1), and the returned
//     certificate is what adjoinCertifiedLogMonomial requires.
//
// Exactly one of replacement and certificate is non-nil when err is nil and argRat is a
// nonzero element of a field with a derivation.
//
// Why the constant is needed (Ferratica-0y53q.1, review findings S3/C3): Theorem 9.3.1
// only says t − v is constant. On principal branches log(x) = ½·log(x²) + iπ for Re x < 0
// (Corless-Jeffrey, The Unwinding Number, p.31 with K(z) from p.29), and log(x³) − 3·log(x)
// is −2πi or 0 or 2πi depending on arg x. Dropping the constant gave a rewrite valid only on a
// half-plane; adjoining log(x³) as a new generator anyway made the tower non-monomial, so
// ∫ dx/(x(1 − 3·log x + log x³)) = log x/(log x³ − 3·log x + 1) was not found.
func (fb *FieldBuilder) rewriteOrCertifyLog(argRat *RationalFunc) (*RationalFunc, *logMonomialCertificate, error) {
	if argRat == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return nil, nil, nil
	}
	if argRat.IsZero() {
		return nil, nil, nil
	}

	Df := fb.Field.DerivOp.DerivRationalFunc(argRat)
	if Df == nil {
		return nil, nil, nil
	}
	DfOverF := Df.Div(argRat).Simplify()

	certify := func() (*RationalFunc, *logMonomialCertificate, error) {
		return nil, newLogMonomialCertificate(fb.Field, argRat), nil
	}
	// A rational v in K with Dv = Da/a found by the guarded in-field integration fallback is
	// the Theorem 9.3.1 situation too: log(a) − v is a constant, never assumed zero.
	guardedFallback := func() (*RationalFunc, bool, error) {
		fallback, ok, err := fb.tryGuardedIntegrateInField(DfOverF)
		if err != nil || !ok {
			return nil, false, err
		}
		return fb.dependentLogWithConstant(argRat, fallback, dependentLogConstantUnknown), true, nil
	}

	terms := buildStructureTheoremBasis(fb.Field)
	if len(terms) == 0 {
		if replacement, ok, err := guardedFallback(); err != nil {
			return nil, nil, err
		} else if ok {
			return replacement, nil, nil
		}
		return certify()
	}

	derivs := make([]*RationalFunc, len(terms))
	for i, term := range terms {
		derivs[i] = term.deriv
	}

	targetForSolve := DfOverF
	derivsForSolve := derivs
	if fb.Field != nil {
		reducedTarget, err := ReduceRationalFuncModuloField(targetForSolve, fb.Field)
		if err != nil {
			return nil, nil, err
		}
		targetForSolve = reducedTarget

		derivsForSolve = make([]*RationalFunc, len(derivs))
		for i, d := range derivs {
			reducedDeriv, err := ReduceRationalFuncModuloField(d, fb.Field)
			if err != nil {
				return nil, nil, err
			}
			derivsForSolve[i] = reducedDeriv
		}
	}

	coeffs, ok, err := solveConstantLinearCombinationRFQ(targetForSolve, derivsForSolve)
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		if replacement, ok, err := guardedFallback(); err != nil {
			return nil, nil, err
		} else if ok {
			return replacement, nil, nil
		}
		return certify()
	}

	sum := rationalZero
	canBuildProduct := true
	product := rationalOne
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		sum = sum.Add(terms[i].primitive.Mul(c))

		exp, okInt := coeffRatToInt(c)
		if !okInt || exp == 0 {
			canBuildProduct = false
			continue
		}
		switch terms[i].ext.Type {
		case ExtensionLog:
			if terms[i].ext.Operand == nil {
				canBuildProduct = false
				continue
			}
			pow, err := rationalFuncPowInt(terms[i].ext.Operand, exp)
			if err != nil {
				canBuildProduct = false
				continue
			}
			product = product.Mul(pow)
		case ExtensionExp:
			base := NewRationalFunc(NewPolyVar(terms[i].ext.Var), polyOne)
			pow, err := rationalFuncPowInt(base, exp)
			if err != nil {
				canBuildProduct = false
				continue
			}
			product = product.Mul(pow)
		default:
			canBuildProduct = false
		}
	}

	// Verify D(sum) = D(argRat)/argRat in-field.
	ds := fb.Field.DerivOp.DerivRationalFunc(sum)
	if ds == nil || !IsZeroInField(ds.Sub(DfOverF).Simplify(), fb.Field) {
		if replacement, ok, err := guardedFallback(); err != nil {
			return nil, nil, err
		} else if ok {
			return replacement, nil, nil
		}
		return nil, nil, errLogStructureInconclusive
	}

	// Principal-log branch policy: D(f)/f only determines a logarithm up to a constant. The
	// constant is dropped only when the Unit A2 branch hypotheses justify Log(argRat) = sum on
	// the principal branch; otherwise it is kept as a locally constant symbol.
	//
	// Source: complex/M337 UnitA2_clean.md L1830-L1923 and L1975-L2053.
	// Steps mode: how is evaluated only in a derivation run, so the shipped run builds no strings.
	record := func(result *RationalFunc, how func() string) *RationalFunc {
		if fb.Field.recorder() != nil {
			recordTowerLogDependent(fb.Field, argRat, DfOverF, terms, coeffs, sum, result, how())
		}
		return result
	}
	zeroOnPrincipalBranch := func() string {
		return "taken as 0 by the principal-branch policy (principalLogStructureRewriteKind)"
	}
	switch fb.principalLogStructureRewriteKind(terms, coeffs, argRat) {
	case principalLogRewriteExact:
		return record(sum, zeroOnPrincipalBranch), nil, nil
	case principalLogRewriteUpToConstantFactor:
		if canBuildProduct {
			ratio := argRat.Div(product).Simplify()
			if ratio != nil && !ratio.IsZero() && IsConstantInField(ratio, fb.Field) {
				if ratio.IsOne() {
					return record(sum, zeroOnPrincipalBranch), nil, nil
				}
				// Log(k·z) = Log k + Log z for a positive real k: arg z is unchanged.
				if fb.isGuaranteedPositiveConstantElement(ratio) {
					if rat, ok := rationalFuncAsRat(ratio); ok && rat != nil {
						cVar := fb.ensureLogOfRationalConstant(rat)
						return record(sum.Add(NewRationalFunc(NewPolyVar(cVar), polyOne)), func() string {
							return "Log k for the positive constant k = " + ratio.String() + ", kept as " + cVar
						}), nil, nil
					}
					if fb.isRepresentedConstantElement(ratio) {
						cVar := fb.ensureLogOfConstantElement(ratio)
						return record(sum.Add(NewRationalFunc(NewPolyVar(cVar), polyOne)), func() string {
							return "Log k for the positive constant k = " + ratio.String() + ", kept as " + cVar
						}), nil, nil
					}
				}
			}
		}
	}
	result := fb.dependentLogWithConstant(argRat, sum, fb.classifyDependentLogConstant(argRat, terms, coeffs))
	return record(result, func() string {
		return "a constant c (Theorem 9.3.1, p.283), kept as the new constant " +
			strings.TrimSpace(result.Sub(sum).Simplify().String())
	}), nil, nil
}

// dependentLogConstantClass describes the values c = log(a) − Σ r_i t_i can take on principal
// branches. With e the common denominator of the r_i, e·c = Log(K) + 2πi·m for an integer m, where
// K = a^e / Π a_i^{e r_i} / Π exp(u_j)^{e r_j} is a constant (each e·log(b) − Log(b^e) and each
// u − Log(exp(u)) lies in 2πi·Z, Corless-Jeffrey Thm 5(a), p.31). By Lindemann's theorem
// (e^α algebraic and α ≠ 0 force α transcendental), Log(K) + 2πi·m is transcendental unless it is
// 0, which happens only for K = 1 and m = 0.
type dependentLogConstantClass int

const (
	// dependentLogConstantUnknown: K was not computed; nothing is known about the values.
	dependentLogConstantUnknown dependentLogConstantClass = iota
	// dependentLogConstantMayVanish: K = 1, so c ∈ (2πi/e)·Z. Its only algebraic value is 0,
	// and it does vanish on an open region in the usual cases (log(x^2) − 2·log(x) = 0 for
	// |arg x| < π/2). An answer valid for generic c must also specialize at c = 0.
	dependentLogConstantMayVanish
	// dependentLogConstantTranscendental: K is a rational number other than 1, or a non-constant
	// rational function of the declared parameters alone, so c is transcendental over Q̄(params) on
	// every region: never a root of a nonzero polynomial with coefficients in Q̄(params). For K in Q
	// this is Lindemann's theorem above. For K in Q(params) \ Q, e·c is a branch of log K, and
	// log K is not algebraic over C(params): on a generic line in parameter space K(s) is a
	// non-constant rational function of s, a loop around one of its zeros or poles adds a nonzero
	// multiple of 2πi to log K(s), so log K(s) takes infinitely many values over one point, while an
	// algebraic function takes at most its degree many (Ferratica-i4zj5).
	dependentLogConstantTranscendental
)

// classifyDependentLogConstant computes K for c = log(argRat) − Σ coeffs_i·primitive_i.
func (fb *FieldBuilder) classifyDependentLogConstant(argRat *RationalFunc, terms []structureTheoremBasisTerm, coeffs []*RationalFunc) dependentLogConstantClass {
	if fb == nil || fb.Field == nil || argRat == nil {
		return dependentLogConstantUnknown
	}
	e := big.NewInt(1)
	for _, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		rat, ok := rationalFuncAsRat(c)
		if !ok || rat == nil {
			return dependentLogConstantUnknown
		}
		e = lcmBig(e, rat.Denom())
	}
	if !e.IsInt64() || e.Int64() > 64 {
		return dependentLogConstantUnknown
	}
	en := e.Int64()
	k, err := rationalFuncPowInt(argRat, int(en))
	if err != nil || k == nil {
		return dependentLogConstantUnknown
	}
	for i, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		rat, _ := rationalFuncAsRat(c)
		n := new(big.Rat).Mul(rat, new(big.Rat).SetInt64(en))
		if !n.IsInt() || !n.Num().IsInt64() {
			return dependentLogConstantUnknown
		}
		var base *RationalFunc
		switch terms[i].ext.Type {
		case ExtensionLog:
			base = terms[i].ext.Operand
		case ExtensionExp:
			base = NewRationalFunc(NewPolyVar(terms[i].ext.Var), polyOne)
		default:
			return dependentLogConstantUnknown
		}
		if base == nil {
			return dependentLogConstantUnknown
		}
		pow, err := rationalFuncPowInt(base, int(n.Num().Int64()))
		if err != nil || pow == nil || pow.IsZero() {
			return dependentLogConstantUnknown
		}
		k = k.Div(pow)
	}
	k = k.Simplify()
	if reduced, err := ReduceRationalFuncModuloField(k, fb.Field); err == nil && reduced != nil {
		k = reduced.Simplify()
	}
	rat, ok := rationalFuncAsRat(k)
	if !ok {
		// log(e*((a+b*x)/(c+d*x))^n) − log(exp(n*log((a+b*x)/(c+d*x)))) has K = e, a declared parameter.
		if fb.isNonConstantFunctionOfDeclaredParameters(k) {
			return dependentLogConstantTranscendental
		}
		return dependentLogConstantUnknown
	}
	if rat == nil || rat.Sign() == 0 {
		return dependentLogConstantUnknown
	}
	if rat.Cmp(big.NewRat(1, 1)) == 0 {
		return dependentLogConstantMayVanish
	}
	return dependentLogConstantTranscendental
}

// isNonConstantFunctionOfDeclaredParameters reports whether k, which must be in lowest terms, is a
// rational function of the declared free parameters alone that involves at least one of them. Such
// a k is not constant: a reduced quotient p/q with both in Q[params] is constant only when p and q
// are constants. Builder constants (log 2, pi, a symbol e read as Euler's number, ...) are not
// declared parameters, so a k involving one is not such a function.
func (fb *FieldBuilder) isNonConstantFunctionOfDeclaredParameters(k *RationalFunc) bool {
	if k == nil || k.Num == nil || k.Den == nil || k.IsZero() || fb.Field == nil {
		return false
	}
	vars := append(collectPolyVariables(k.Num), collectPolyVariables(k.Den)...)
	if len(vars) == 0 {
		return false
	}
	for _, v := range vars {
		if !fb.Field.FreeParameters.IsDeclared(v) {
			return false
		}
	}
	return true
}

// dependentLogWithConstant returns v + c for t = log(argRat) with Dv = D(argRat)/argRat, where c
// is the constant c = t − v of Bronstein printed p.285 (Bronstein/Images/Chapter 9/page_301.png),
// adjoined as a symbol with D(c) = 0 and displayed as (log(argRat) - (v)).
//
// The display is exact on principal branches: by the unwinding-number identities
// (Corless-Jeffrey, pp.30-31) it is a LOCALLY constant function (0, ±2πi, ... on the regions cut
// out by the branch cuts), so an answer containing it differentiates correctly on both sides of
// every cut, and exact differentiation (D(c) = 0) certifies it. One symbol per (argRat, v) pair.
func (fb *FieldBuilder) dependentLogWithConstant(argRat, v *RationalFunc, class dependentLogConstantClass) *RationalFunc {
	v = v.Simplify()
	key := "logdepconst:" + argRat.CanonicalKey() + "|" + v.CanonicalKey()
	logDisplay := "log(" + fb.FormatWithSubstitution(argRat.String()) + ")"
	vDisplay := strings.TrimSpace(fb.FormatWithSubstitution(v.String()))
	negDisplay := strings.TrimSpace(fb.FormatWithSubstitution(v.Neg().String()))
	var display string
	switch {
	case !displayHasTopLevelSum(vDisplay) && !strings.HasPrefix(vDisplay, "-"):
		display = "(" + logDisplay + " - " + vDisplay + ")"
	case !displayHasTopLevelSum(negDisplay) && !strings.HasPrefix(negDisplay, "-"):
		display = "(" + logDisplay + " + " + negDisplay + ")"
	default:
		display = "(" + logDisplay + " - (" + vDisplay + "))"
	}
	info := ExtensionInfo{FuncName: "const", ArgStr: display}
	cVar := fb.ensureSymbolicConstant(key, "clogd", info)
	if fb.dependentLogConstants == nil {
		fb.dependentLogConstants = make(map[string]dependentLogConstantClass)
	}
	if _, seen := fb.dependentLogConstants[cVar]; !seen {
		fb.dependentLogConstants[cVar] = class
		if fb.Field != nil {
			// A proof on a field derived from this one reads the class there (residue_criterion_verdict.go).
			fb.Field.FreeParameters.noteDependentLogConstant(cVar, class)
		}
	}
	return v.Add(NewRationalFunc(NewPolyVar(cVar), polyOne))
}

// displayHasTopLevelSum reports whether a formatted expression has a + or - outside
// parentheses after its first character, i.e. whether it needs parentheses after a minus sign.
func displayHasTopLevelSum(s string) bool {
	depth := 0
	for i, r := range s {
		switch r {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '+', '-':
			if depth == 0 && i > 0 {
				prev := strings.TrimRight(s[:i], " ")
				if prev != "" && !strings.ContainsAny(prev[len(prev)-1:], "*/^(") {
					return true
				}
			}
		}
	}
	return false
}

type principalLogRewriteKind int

const (
	// principalLogRewriteUnsafe: Log(argRat) = Σ r_i t_i is not proved on the principal branch.
	principalLogRewriteUnsafe principalLogRewriteKind = iota
	// principalLogRewriteUpToConstantFactor: Log(argRat) = Σ r_i t_i + Log(k) is proved once
	// argRat = k·Π a_i^{r_i} with k a positive constant; the caller computes k.
	principalLogRewriteUpToConstantFactor
	// principalLogRewriteExact: Log(argRat) = Σ r_i t_i is proved outright.
	principalLogRewriteExact
)

func (fb *FieldBuilder) principalLogStructureRewriteKind(terms []structureTheoremBasisTerm, coeffs []*RationalFunc, argRat *RationalFunc) principalLogRewriteKind {
	if fb == nil {
		return principalLogRewriteUnsafe
	}
	active := make([]int, 0, len(coeffs))
	for i, c := range coeffs {
		if c != nil && !c.IsZero() {
			active = append(active, i)
		}
	}
	if len(active) == 0 {
		return principalLogRewriteUnsafe
	}
	if len(active) == 1 {
		return fb.singlePrincipalLogRewriteKind(terms[active[0]], coeffs[active[0]], argRat)
	}
	for _, idx := range active {
		term := terms[idx]
		coeff := coeffs[idx]
		switch term.ext.Type {
		case ExtensionLog:
			rat, ok := rationalFuncAsRat(coeff)
			if !ok || rat == nil || rat.Cmp(big.NewRat(1, 1)) != 0 {
				return principalLogRewriteUnsafe
			}
			argAST, ok := fb.extensionArgAST(term.ext)
			if !ok || !fb.isProvablyPositiveRealExprAST(argAST) {
				return principalLogRewriteUnsafe
			}
		case ExtensionExp:
			scaledAST, ok := fb.extensionArgScaledByCoeffAST(term.ext, coeff)
			if !ok || !fb.isGuaranteedRealExprAST(scaledAST) {
				return principalLogRewriteUnsafe
			}
		default:
			return principalLogRewriteUnsafe
		}
	}
	return principalLogRewriteUpToConstantFactor
}

// singlePrincipalLogRewriteKind classifies Log(argRat) = c·t for one existing generator t.
//
// For t = log(a) the identity needs more than D(argRat)/argRat = c·Da/a. The previous guard
// accepted every c in (−1, 1] by appeal to Log(exp(c·Log z)) = c·Log z, which is true only when
// argRat IS the principal power exp(c·Log a). For argRat = x and a = x² it is not: x and the
// principal (x²)^(1/2) differ for Re x < 0, and log(x) = ½·log(x²) + iπ there (Corless-Jeffrey
// p.31). So:
//   - c = 1: argRat = k·a for a constant k, and the caller decides k (Log(k·a) = Log k + Log a
//     for k > 0);
//   - otherwise the rewrite is exact only when argRat and a are both principal powers
//     exp(q·Log g) of the SAME g with |q| ≤ 1, e.g. log(sqrt(x)) = ½·log(x) and
//     log(x) = 2·log(sqrt(x)) (principalPowerOfGenerator);
//   - everything else keeps the constant.
func (fb *FieldBuilder) singlePrincipalLogRewriteKind(term structureTheoremBasisTerm, coeff *RationalFunc, argRat *RationalFunc) principalLogRewriteKind {
	if fb == nil || coeff == nil || coeff.IsZero() {
		return principalLogRewriteUnsafe
	}
	switch term.ext.Type {
	case ExtensionLog:
		rat, ok := rationalFuncAsRat(coeff)
		if !ok || rat == nil {
			return principalLogRewriteUnsafe
		}
		if rat.Cmp(big.NewRat(1, 1)) == 0 {
			return principalLogRewriteUpToConstantFactor
		}
		if term.ext.Operand == nil || argRat == nil {
			return principalLogRewriteUnsafe
		}
		gArg, qArg := fb.principalPowerOfGenerator(argRat)
		gOp, qOp := fb.principalPowerOfGenerator(term.ext.Operand)
		if gArg == nil || gOp == nil || !principalExponentWithinUnitRange(qArg) || !principalExponentWithinUnitRange(qOp) {
			return principalLogRewriteUnsafe
		}
		if !IsZeroInField(gArg.Sub(gOp).Simplify(), fb.Field) {
			return principalLogRewriteUnsafe
		}
		if new(big.Rat).Quo(qArg, qOp).Cmp(rat) != 0 {
			return principalLogRewriteUnsafe
		}
		return principalLogRewriteExact
	case ExtensionExp:
		scaledAST, ok := fb.extensionArgScaledByCoeffAST(term.ext, coeff)
		if !ok {
			return principalLogRewriteUnsafe
		}
		if isGuaranteedPrincipalLogExpArgument(scaledAST) {
			return principalLogRewriteUpToConstantFactor
		}
		return principalLogRewriteUnsafe
	default:
		return principalLogRewriteUnsafe
	}
}

// principalExponentWithinUnitRange reports −1 < q ≤ 1, the range on which
// Log(exp(q·Log g)) = q·Log g for every g (q·Arg g stays in (−π, π]).
func principalExponentWithinUnitRange(q *big.Rat) bool {
	return q != nil && q.Sign() != 0 && q.Cmp(big.NewRat(-1, 1)) > 0 && q.Cmp(big.NewRat(1, 1)) <= 0
}

// principalPowerOfGenerator writes r = exp(q·Log g) on the principal branch. When r = y^p for an
// algebraic generator y whose minimal polynomial is y^n − g and whose DISPLAYED form is the
// principal n-th root of g (sqrt(g), cbrt(g) or (g)^(1/n)), it returns (g, p/n); the display is
// what the answer denotes, so matching it is the right test. Every other r is returned as (r, 1).
func (fb *FieldBuilder) principalPowerOfGenerator(r *RationalFunc) (*RationalFunc, *big.Rat) {
	one := big.NewRat(1, 1)
	if fb == nil || fb.Field == nil || r == nil {
		return r, one
	}
	r = r.Simplify()
	var mono *PolyMV
	sign := 1
	switch {
	case r.Den != nil && r.Den.IsOne():
		mono = r.Num
	case r.Num != nil && r.Num.IsOne():
		mono = r.Den
		sign = -1
	default:
		return r, one
	}
	if mono == nil || mono.Var == "" || mono.Const != nil || mono.Head == nil || mono.Head.Next != nil {
		return r, one
	}
	if mono.Head.Exp <= 0 || mono.Head.Coeff == nil || !mono.Head.Coeff.IsOne() {
		return r, one
	}
	ext := fb.Field.GetExtension(mono.Var)
	if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
		return r, one
	}
	mp := ext.MinimalPoly
	if mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp < 2 || mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() || mp.Const == nil {
		return r, one
	}
	n := mp.Head.Exp
	g := mp.Const.Neg().Simplify()
	if g.IsZero() || !fb.isPrincipalRootDisplay(mono.Var, g, n) {
		return r, one
	}
	return g, big.NewRat(int64(sign*mono.Head.Exp), int64(n))
}

func (fb *FieldBuilder) isPrincipalRootDisplay(yVar string, g *RationalFunc, n int) bool {
	info, ok := fb.VarToExpr[yVar]
	if !ok {
		return false
	}
	var display string
	switch info.FuncName {
	case "sqrt":
		display = "sqrt(" + info.ArgStr + ")"
	case "pow":
		display = info.ArgStr
	default:
		return false
	}
	gDisplay := fb.FormatWithSubstitution(g.String())
	candidates := []string{fmt.Sprintf("(%s)^(1/%d)", gDisplay, n)}
	switch n {
	case 2:
		candidates = append(candidates, "sqrt("+gDisplay+")")
	case 3:
		candidates = append(candidates, "cbrt("+gDisplay+")")
	}
	for _, c := range candidates {
		if display == c {
			return true
		}
	}
	return false
}

func (fb *FieldBuilder) extensionArgAST(ext *Extension) (ast.Expr, bool) {
	if fb == nil || ext == nil {
		return nil, false
	}
	if info, ok := fb.VarToExpr[ext.Var]; ok && strings.TrimSpace(info.ArgStr) != "" {
		if parsed, errs := parser.Parse(info.ArgStr); len(errs) == 0 && parsed != nil {
			return parsed, true
		}
	}
	if ext.Operand == nil {
		return nil, false
	}
	formatted := fb.FormatWithSubstitution(ext.Operand.String())
	parsed, errs := parser.Parse(formatted)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	return parsed, true
}

func (fb *FieldBuilder) extensionArgScaledByCoeffAST(ext *Extension, coeff *RationalFunc) (ast.Expr, bool) {
	if coeff == nil || coeff.IsZero() {
		return nil, false
	}
	argAST, ok := fb.extensionArgAST(ext)
	if !ok {
		return nil, false
	}
	rat, ok := rationalFuncAsRat(coeff)
	if !ok || rat == nil {
		return nil, false
	}
	if rat.Cmp(big.NewRat(1, 1)) == 0 {
		return argAST, true
	}
	return ast.NewMul(ast.NewNumberLiteral(rat), argAST), true
}

func (fb *FieldBuilder) isGuaranteedPositiveRealExprAST(expr ast.Expr) bool {
	return fb.isPositiveRealExprAST(expr, true)
}

// isProvablyPositiveRealExprAST is isGuaranteedPositiveRealExprAST without the assumption that
// the argument of an existing log generator is positive. That assumption is a real-domain
// convention, not a principal-branch fact: log(x) + log(x+1) − log(x^2+x) is 2πi for x < −1.
// The dependent-log rewrite uses this strict form (Ferratica-0y53q.1).
func (fb *FieldBuilder) isProvablyPositiveRealExprAST(expr ast.Expr) bool {
	return fb.isPositiveRealExprAST(expr, false)
}

func (fb *FieldBuilder) isPositiveRealExprAST(expr ast.Expr, allowLogArgs bool) bool {
	if expr == nil {
		return false
	}
	if allowLogArgs && fb.hasKnownPositiveRealLogArg(expr) {
		return true
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e.Value != nil && e.Value.Sign() > 0
	case *ast.Symbol:
		name := strings.ToLower(strings.TrimSpace(e.Name))
		return name == "e" || name == "pi"
	case *ast.UnaryExpr:
		if e.Op != ast.UnaryPlus {
			return false
		}
		return fb.isPositiveRealExprAST(e.Expr, allowLogArgs)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return fb.isPositiveRealExprAST(e.Left, allowLogArgs) && fb.isPositiveRealExprAST(e.Right, allowLogArgs)
		case ast.BinaryPow:
			if !fb.isPositiveRealExprAST(e.Left, allowLogArgs) {
				return false
			}
			_, _, err := fb.extractRationalExponent(e.Right)
			return err == nil
		default:
			return false
		}
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 {
			return false
		}
		switch strings.ToLower(strings.TrimSpace(e.Callee.Name)) {
		case "exp":
			return fb.isGuaranteedRealExprAST(e.Args[0])
		case "sqrt":
			return fb.isPositiveRealExprAST(e.Args[0], allowLogArgs)
		default:
			return false
		}
	default:
		return false
	}
}

func (fb *FieldBuilder) hasKnownPositiveRealLogArg(expr ast.Expr) bool {
	if fb == nil || fb.Field == nil || expr == nil {
		return false
	}
	target := ast.Format(normalizeForVerification(cloneExprAST(expr), fb.baseVar))
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionLog {
			continue
		}
		argAST, ok := fb.extensionArgAST(ext)
		if !ok || argAST == nil {
			continue
		}
		if ast.Format(normalizeForVerification(cloneExprAST(argAST), fb.baseVar)) == target {
			return true
		}
	}
	return false
}

// isGuaranteedRealExprAST reports whether expr is real for every real value of every symbol where
// it is defined (realValuedWith, real_valued_expr.go). The dependent-log rewrite reads it as
// "K(c*u) = 0 for t = exp(u)": Log(exp(c*u)) = c*u only when Im(c*u) is in (-pi, pi]
// (Corless-Jeffrey eq. (5), p.29). It used to accept every call whose arguments were real, which
// admits asin(2), log(-1) and sqrt(-1) (Ferratica-ve7d1). Roots and logarithms need a
// positive base, and the builder's own positivity test also knows the arguments of the
// logarithms already in its tower.
func (fb *FieldBuilder) isGuaranteedRealExprAST(expr ast.Expr) bool {
	return realValuedWith(expr, fb.isGuaranteedPositiveRealExprAST)
}

func (fb *FieldBuilder) isRepresentedConstantElement(c *RationalFunc) bool {
	if c == nil || fb == nil || fb.Field == nil || fb.Field.DerivOp == nil {
		return false
	}
	c = c.Simplify()
	if !IsConstantInField(c, fb.Field) {
		return false
	}
	for _, v := range collectPolyVariables(c.Num) {
		if !fb.Field.DerivOp.ConstantVars[v] {
			return false
		}
	}
	for _, v := range collectPolyVariables(c.Den) {
		if !fb.Field.DerivOp.ConstantVars[v] {
			return false
		}
	}
	return true
}

func (fb *FieldBuilder) ensureLogOfConstantElement(c *RationalFunc) string {
	if c == nil {
		return ""
	}
	key := "logconstrf:" + c.CanonicalKey()
	// Using "clog" prefix as before
	info := ExtensionInfo{FuncName: "log", ArgStr: fb.FormatWithSubstitution(c.String())}
	return fb.ensureSymbolicConstant(key, "clog", info)
}

// extractIntMultipleOfBaseVar reports whether expr is an integer multiple of baseVar,
// returning k such that expr == k*baseVar.
func extractIntMultipleOfBaseVar(expr ast.Expr, baseVar string) (k int, ok bool) {
	switch e := expr.(type) {
	case *ast.Symbol:
		if e.Name == baseVar {
			return 1, true
		}
		return 0, false
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			if innerK, innerOk := extractIntMultipleOfBaseVar(e.Expr, baseVar); innerOk {
				return -innerK, true
			}
		}
		return 0, false
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryMul {
			return 0, false
		}
		// Accept either ordering: (k*x) or (x*k)
		if lit, okN := e.Left.(*ast.NumberLiteral); okN && lit.Value != nil && lit.Value.IsInt() {
			if sym, okS := e.Right.(*ast.Symbol); okS && sym.Name == baseVar {
				if n, err := bigIntToIntChecked(lit.Value.Num(), "extractIntMultiple"); err == nil {
					return n, true
				}
				return 0, false
			}
		}
		if sym, okS := e.Left.(*ast.Symbol); okS && sym.Name == baseVar {
			if lit, okN := e.Right.(*ast.NumberLiteral); okN && lit.Value != nil && lit.Value.IsInt() {
				if n, err := bigIntToIntChecked(lit.Value.Num(), "extractIntMultiple"); err == nil {
					return n, true
				}
				return 0, false
			}
		}
		return 0, false
	default:
		return 0, false
	}
}

func extractPowerScaledExpArgument(expr ast.Expr) (int, ast.Expr, bool) {
	scale := big.NewRat(1, 1)
	var nonNumeric []ast.Expr
	if !collectRationalScaledFactors(expr, scale, &nonNumeric) || len(nonNumeric) == 0 {
		return 0, nil, false
	}
	if scale.Sign() == 0 {
		return 0, nil, false
	}
	n, err := bigIntToIntChecked(scale.Num(), "extractPowerScaledExpArgument numerator")
	if err != nil || n == 0 {
		return 0, nil, false
	}
	if n == 1 && scale.Denom().Cmp(big.NewInt(1)) == 0 {
		return 0, nil, false
	}
	baseArg := rebuildMulExpr(nonNumeric)
	if scale.Denom().Cmp(big.NewInt(1)) != 0 {
		den, err := bigIntToIntChecked(scale.Denom(), "extractPowerScaledExpArgument denominator")
		if err != nil || den == 0 {
			return 0, nil, false
		}
		baseArg = ast.NewMul(ast.NewNumberLiteral(big.NewRat(1, int64(den))), baseArg)
	}
	return n, baseArg, true
}

func collectRationalScaledFactors(expr ast.Expr, scale *big.Rat, nonNumeric *[]ast.Expr) bool {
	if expr == nil || scale == nil || nonNumeric == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return false
		}
		scale.Mul(scale, e.Value)
		return true
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			scale.Neg(scale)
		}
		return collectRationalScaledFactors(e.Expr, scale, nonNumeric)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul:
			return collectRationalScaledFactors(e.Left, scale, nonNumeric) &&
				collectRationalScaledFactors(e.Right, scale, nonNumeric)
		case ast.BinaryDiv:
			if r, ok := rationalLiteralFactor(e.Right); ok && r.Sign() != 0 {
				if !collectRationalScaledFactors(e.Left, scale, nonNumeric) {
					return false
				}
				scale.Quo(scale, r)
				return true
			}
		}
	}
	if r, ok := rationalLiteralFactor(expr); ok {
		scale.Mul(scale, r)
		return true
	}
	*nonNumeric = append(*nonNumeric, expr)
	return true
}

func rationalLiteralFactor(expr ast.Expr) (*big.Rat, bool) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e != nil && e.Value != nil {
			return new(big.Rat).Set(e.Value), true
		}
	case *ast.UnaryExpr:
		r, ok := rationalLiteralFactor(e.Expr)
		if !ok {
			return nil, false
		}
		if e.Op == ast.UnaryMinus {
			r.Neg(r)
		}
		return r, true
	}
	return nil, false
}

func rebuildMulExpr(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	expr := factors[0]
	for _, factor := range factors[1:] {
		expr = ast.NewMul(expr, factor)
	}
	return expr
}

// buildLogFor handles log(f) by creating a logarithmic extension t = log(f). atanhReq is set when c is
// the logarithm of an atanh or acoth (buildLog, builder_atanh_display_ry8rt.go).
func (fb *FieldBuilder) buildLogFor(c *ast.CallExpr, atanhReq *atanhLogRequest) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("log requires exactly 1 argument, got %d", len(c.Args))
	}

	// A hyperbolic call in the argument is built from its exp definition, never left as the
	// derivative-0 placeholder: the constancy tests below would otherwise turn log(cosh(x)) into a
	// constant (expandBaseVarHyperbolicCalls).
	if expanded, changed := fb.expandBaseVarHyperbolicCalls(c.Args[0]); changed {
		next := &ast.CallExpr{Callee: c.Callee, Args: []ast.Expr{expanded}}
		fb.forwardAtanhLogRequest(atanhReq, next)
		return fb.buildLog(next)
	}

	if isEulerSymbolExpr(c.Args[0]) {
		// Euler's constant is the base of Bronstein's exponential monomials,
		// so log(e)=1 in the base constant field rather than a new symbolic
		// logarithmic constant.
		return rationalOne, nil
	}

	exprKey := formatExprKey(c)

	// Principal-log product splitting is only safe under explicit argument restrictions.
	// We apply it here only for a single base-variable factor times a guaranteed positive
	// real constant.
	//
	// Source: complex/M337 UnitA2_clean.md L1885-L1908 (Theorem 5.1(a)):
	// Log(z1*z2)=Log(z1)+Log(z2) when the arguments stay in (-pi/2, pi/2].
	if constExpr, ok := fb.extractPositiveConstantTimesBaseVarExpr(c.Args[0]); ok {
		logX, err := fb.buildLog(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "log"},
			Args:   []ast.Expr{&ast.Symbol{Name: fb.baseVar}},
		})
		if err != nil {
			return nil, err
		}
		logConst, err := fb.buildLog(&ast.CallExpr{
			Callee: &ast.Symbol{Name: "log"},
			Args:   []ast.Expr{constExpr},
		})
		if err != nil {
			return nil, err
		}
		return logX.Add(logConst).Simplify(), nil
	}

	// 1. Build the argument as a *rational function*
	argRat, err := fb.Build(c.Args[0])
	if err != nil {
		return nil, fmt.Errorf("log argument: %w", err)
	}
	argRat = argRat.Simplify()

	// log(constant) is a constant. Represent it as a single symbolic constant variable
	// so we don't create redundant (and potentially problematic) log extensions with D=0.
	if argRat != nil && IsConstantInField(argRat, fb.Field) {
		if rat, ok := rationalFuncAsRat(argRat.Simplify()); ok && rat != nil {
			// log(1) = 0
			if rat.Cmp(big.NewRat(1, 1)) == 0 {
				return rationalZero, nil
			}
			// log(0) is undefined.
			if rat.Sign() == 0 {
				return nil, fmt.Errorf("log(0) is undefined")
			}
			cVar := fb.ensureLogOfRationalConstant(rat)
			return NewRationalFunc(NewPolyVar(cVar), polyOne), nil
		}
		if coeff, baseExpr, ok := fb.extractConstantLogPower(c.Args[0]); ok {
			baseLog, err := fb.buildLog(&ast.CallExpr{
				Callee: &ast.Symbol{Name: "log"},
				Args:   []ast.Expr{baseExpr},
			})
			if err == nil && baseLog != nil {
				return baseLog.Mul(NewRationalConst(coeff)).Simplify(), nil
			}
		}
		// Non-rational constants already represented in the field (e.g. algebraic
		// constants such as sqrt(2)) must remain visible as symbolic log-constants.
		// Rewriting them structurally can incorrectly drop the additive constant term
		// in otherwise valid antiderivatives.
		cVar := fb.ensureLogOfConstantElement(argRat)
		return NewRationalFunc(NewPolyVar(cVar), polyOne), nil
	}

	// Fast canonicalization for log(k*x) where k is a rational constant and x is the base variable.
	// This enforces the common structure-theorem normalization log(k*x) = log(x) + log(k),
	// keeping the tower canonical instead of introducing a redundant log extension,
	// but only in the branch-safe positive-real case.
	//
	// Source: complex/M337 UnitA2_clean.md L1826-L1828 and L1885-L1923.
	if kRat, ok := extractRationalCoeffTimesBaseVar(argRat, fb.baseVar); ok && kRat != nil && kRat.Sign() > 0 && kRat.Cmp(big.NewRat(1, 1)) != 0 {
		// Ensure log(x) exists (or reuse it).
		logXCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "log"}, Args: []ast.Expr{&ast.Symbol{Name: fb.baseVar}}}
		logX, err := fb.buildLog(logXCall)
		if err != nil {
			return nil, err
		}

		cVar := fb.ensureLogOfRationalConstant(kRat)
		logK := NewRationalFunc(NewPolyVar(cVar), polyOne)

		return logX.Add(logK), nil
	}

	replacement, monomialCert, err := fb.rewriteOrCertifyLog(argRat)
	if err != nil {
		return nil, fmt.Errorf("log canonicalization failed: %w", err)
	}
	if replacement != nil {
		return fb.atanhAwareLogValue(replacement, argRat, atanhReq), nil
	}

	// Semantic cache: stable under commutativity and other simplifications in Build().
	semKey := fb.semanticFuncKey("log", argRat)
	if varName, exists := fb.ExprMap[semKey]; exists {
		fb.ExprMap[exprKey] = varName
		return fb.atanhAwareLogValue(NewRationalFunc(NewPolyVar(varName), polyOne), argRat, atanhReq), nil
	}
	// Legacy fallback: exact syntactic duplicate. This is intentionally after
	// structure rewrite + semantic cache so dependent forms cannot bypass
	// canonicalization through a stale syntactic cache entry.
	if varName, exists := fb.ExprMap[exprKey]; exists {
		return fb.atanhAwareLogValue(NewRationalFunc(NewPolyVar(varName), polyOne), argRat, atanhReq), nil
	}

	// 2. Generate new variable name
	newVar := fb.NextVarName("t")

	// 3. Add the logarithmic monomial. rewriteOrCertifyLog proved above that (9.8) has no
	// rational solution, so t is a monomial over the current field (Bronstein Corollary
	// 9.3.1(i), printed p.284, and the algorithm on p.285). A dependent logarithm such as
	// log(x^2) next to log(x) never reaches this point: it was returned above as
	// 2*log(x) + c with c a locally constant symbol (Ferratica-0y53q.1).
	if monomialCert == nil {
		return nil, fmt.Errorf("log(%s): the structure-theorem check did not certify a monomial", fb.FormatWithSubstitution(argRat.String()))
	}
	err = fb.Field.adjoinCertifiedLogMonomial(monomialCert, newVar)
	if err != nil {
		return nil, fmt.Errorf("failed to add log extension: %w", err)
	}

	// 4. Cache for deduplication and store reverse mapping
	fb.ExprMap[exprKey] = newVar
	fb.ExprMap[semKey] = newVar
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "log",
		ArgStr:   fb.FormatWithSubstitution(argRat.String()),
		Display:  atanhLogDisplay(atanhReq),
	}

	// 5. Return t (the variable itself)
	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

func (fb *FieldBuilder) extractConstantLogPower(expr ast.Expr) (*big.Rat, ast.Expr, bool) {
	switch e := expr.(type) {
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryPlus {
			return fb.extractConstantLogPower(e.Expr)
		}
		return nil, nil, false
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 {
			return nil, nil, false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		if name != "sqrt" || exprDependsOnVariable(e.Args[0], fb.baseVar) || !fb.isGuaranteedPositiveRealASTExpr(e.Args[0]) {
			return nil, nil, false
		}
		return big.NewRat(1, 2), e.Args[0], true
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryPow || exprDependsOnVariable(e.Left, fb.baseVar) || !fb.isGuaranteedPositiveRealASTExpr(e.Left) {
			return nil, nil, false
		}
		p, q, err := fb.extractRationalExponent(e.Right)
		if err != nil || q == 0 || (p == 1 && q == 1) {
			return nil, nil, false
		}
		return big.NewRat(int64(p), int64(q)), e.Left, true
	default:
		return nil, nil, false
	}
}

func (fb *FieldBuilder) extractPositiveConstantTimesBaseVarExpr(expr ast.Expr) (ast.Expr, bool) {
	factors := flattenMulASTFactors(expr)
	if len(factors) < 2 {
		return nil, false
	}

	baseCount := 0
	constFactors := make([]ast.Expr, 0, len(factors)-1)
	for _, factor := range factors {
		if isBaseVarFactor(factor, fb.baseVar) {
			baseCount++
			continue
		}
		if exprDependsOnVariable(factor, fb.baseVar) || !fb.isGuaranteedPositiveRealASTExpr(factor) {
			return nil, false
		}
		constFactors = append(constFactors, factor)
	}

	if baseCount != 1 || len(constFactors) == 0 {
		return nil, false
	}
	return multiplyASTFactorList(constFactors), true
}

func flattenMulASTFactors(expr ast.Expr) []ast.Expr {
	if bin, ok := expr.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryMul {
		left := flattenMulASTFactors(bin.Left)
		right := flattenMulASTFactors(bin.Right)
		return append(left, right...)
	}
	return []ast.Expr{expr}
}

func multiplyASTFactorList(factors []ast.Expr) ast.Expr {
	if len(factors) == 0 {
		return ast.NewNumberLiteral(big.NewRat(1, 1))
	}
	acc := factors[0]
	for i := 1; i < len(factors); i++ {
		acc = ast.NewMul(acc, factors[i])
	}
	return acc
}

func isBaseVarFactor(expr ast.Expr, baseVar string) bool {
	switch e := expr.(type) {
	case *ast.Symbol:
		return e.Name == baseVar
	case *ast.UnaryExpr:
		return e.Op == ast.UnaryPlus && isBaseVarFactor(e.Expr, baseVar)
	default:
		return false
	}
}

func (fb *FieldBuilder) isGuaranteedPositiveRealASTExpr(expr ast.Expr) bool {
	if expr == nil || exprDependsOnVariable(expr, fb.baseVar) {
		return false
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		return e.Value != nil && e.Value.Sign() > 0
	case *ast.Symbol:
		name := strings.ToLower(strings.TrimSpace(e.Name))
		return name == "e" || name == "pi"
	case *ast.UnaryExpr:
		if e.Op != ast.UnaryPlus {
			return false
		}
		return fb.isGuaranteedPositiveRealASTExpr(e.Expr)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryMul, ast.BinaryDiv:
			return fb.isGuaranteedPositiveRealASTExpr(e.Left) && fb.isGuaranteedPositiveRealASTExpr(e.Right)
		case ast.BinaryPow:
			if !fb.isGuaranteedPositiveRealASTExpr(e.Left) {
				return false
			}
			_, _, err := fb.extractRationalExponent(e.Right)
			return err == nil
		default:
			return false
		}
	case *ast.CallExpr:
		if e.Callee == nil || len(e.Args) != 1 {
			return false
		}
		name := strings.ToLower(strings.TrimSpace(e.Callee.Name))
		switch name {
		case "sqrt":
			return fb.isGuaranteedPositiveRealASTExpr(e.Args[0])
		case "exp":
			return fb.isGuaranteedRealConstantASTExpr(e.Args[0])
		default:
			return false
		}
	default:
		return false
	}
}

func (fb *FieldBuilder) isGuaranteedRealConstantASTExpr(expr ast.Expr) bool {
	if expr == nil || exprDependsOnVariable(expr, fb.baseVar) {
		return false
	}
	switch e := expr.(type) {
	case *ast.ComplexLiteral:
		return false
	case *ast.NumberLiteral:
		return true
	case *ast.Symbol:
		return strings.ToLower(strings.TrimSpace(e.Name)) != "i"
	case *ast.UnaryExpr:
		return fb.isGuaranteedRealConstantASTExpr(e.Expr)
	case *ast.BinaryExpr:
		return fb.isGuaranteedRealConstantASTExpr(e.Left) && fb.isGuaranteedRealConstantASTExpr(e.Right)
	case *ast.CallExpr:
		if e.Callee == nil {
			return false
		}
		for _, arg := range e.Args {
			if !fb.isGuaranteedRealConstantASTExpr(arg) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func (fb *FieldBuilder) isGuaranteedPositiveConstantElement(c *RationalFunc) bool {
	if fb == nil || c == nil || fb.Field == nil {
		return false
	}
	c = c.Simplify()
	if !IsConstantInField(c, fb.Field) || c.IsZero() {
		return false
	}
	if rat, ok := rationalFuncAsRat(c); ok && rat != nil {
		return rat.Sign() > 0
	}
	exprStr := fb.FormatWithSubstitution(c.String())
	parsed, errs := parser.Parse(exprStr)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	return fb.isGuaranteedPositiveRealASTExpr(parsed)
}

func extractRationalCoeffTimesBaseVar(r *RationalFunc, baseVar string) (*big.Rat, bool) {
	// Match r == k*baseVar with k ∈ ℚ (as a rational constant).
	if r == nil || r.Num == nil || r.Den == nil || !r.Den.IsOne() {
		return nil, false
	}
	p := r.Num
	if p.Var != baseVar || p.Const != nil {
		return nil, false
	}
	if p.Head == nil || p.Head.Next != nil || p.Head.Exp != 1 {
		return nil, false
	}
	coeff := p.Head.Coeff
	if coeff == nil || !coeff.IsConstant() {
		return nil, false
	}
	return new(big.Rat).Set(coeff.Const), true
}

func (fb *FieldBuilder) ensureLogOfRationalConstant(r *big.Rat) string {
	// Cache key is stable within this FieldBuilder.
	key := "logconst:" + r.RatString()

	// Generate a stable-ish name prefix.
	num := r.Num().String()
	den := r.Denom().String()
	prefix := "clog_"
	if r.Sign() < 0 {
		prefix = "clog_m_"
		num = new(big.Int).Abs(r.Num()).String()
	}
	name := prefix + num
	if den != "1" {
		name = name + "_" + den
	}

	// Pass this name as prefix to ensureSymbolicConstant.
	// If it collides, NextVarName from helper will handle it (e.g. clog_1_2 -> clog_1_2_1 or similar).
	info := ExtensionInfo{FuncName: "log", ArgStr: r.RatString()}
	name = fb.ensureSymbolicConstant(key, name, info)
	if fb.Field != nil {
		fb.Field.FreeParameters.noteLogOfRational(name, r)
	}
	return name
}

// buildTan handles tan(f) by creating a direct tangent extension t = tan(f).
// The derivative is D(t) = (1+t²) * D(f).
//
// NOTE: Previously used half-angle substitution tan(f) = 2*tan(f/2)/(1-tan²(f/2)),
// but this creates unnecessarily complex integrands for polynomial-in-tan cases.
// Direct extension is simpler and more efficient per Bronstein Ch. 5.
func (fb *FieldBuilder) buildTan(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("tan requires exactly 1 argument, got %d", len(c.Args))
	}

	if n, ok := c.Args[0].(*ast.NumberLiteral); ok && isNumberLiteralZero(n) {
		return rationalZero, nil
	}

	// In "tan polynomial" mode (polynomial/rational in tan and sec^(2k)), use the direct
	// tangent extension to keep expressions simple.
	if fb.UseTanDirectExtension {
		// Use direct tangent extension: t = tan(arg), D(t) = (1+t²)*D(arg)
		tRat, _, err := fb.ensureTanExtension(c)
		if err != nil {
			return nil, fmt.Errorf("tan: failed to build tan extension: %w", err)
		}
		return tRat, nil
	}

	// If we're not explicitly in Weierstrass mode for tan, use the direct tan extension.
	// This keeps algebraic-over-tan cases (e.g. sqrt(tan(x))) in the simplest tower.
	if !fb.UseWeierstrassForTan {
		tRat, _, err := fb.ensureTanExtension(c)
		if err != nil {
			return nil, fmt.Errorf("tan: failed to build tan extension: %w", err)
		}
		return tRat, nil
	}

	// Otherwise, keep tan/sin/cos in a consistent Weierstrass (tan(arg/2)) tower.
	// This avoids mixed towers like tan(x) together with cos(x) expressed via tan(x/2).
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	halfArg := ast.NewMul(half, c.Args[0])
	tanCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{halfArg}}

	tRat, _, err := fb.ensureTanExtension(tanCall)
	if err != nil {
		return nil, fmt.Errorf("tan: failed to build tan(arg/2) extension: %w", err)
	}

	// tan(arg) = 2t / (1 - t^2), where t = tan(arg/2)
	two := NewRationalConst(big.NewRat(2, 1))
	num := tRat.Mul(two)
	tSq := tRat.Mul(tRat)
	den := rationalOne.Sub(tSq)

	return num.Div(den), nil
}

// buildSin handles sin(f).
// When UseTanDirectExtension is false: uses Weierstrass substitution sin(f) = 2*tan(f/2) / (1 + tan²(f/2))
// When UseTanDirectExtension is true: uses direct tan extension sin(f) = tan(f) / sqrt(1+tan²(f))
func (fb *FieldBuilder) buildSin(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("sin requires exactly 1 argument, got %d", len(c.Args))
	}

	if n, ok := c.Args[0].(*ast.NumberLiteral); ok && isNumberLiteralZero(n) {
		return rationalZero, nil
	}

	if fb.UseComplexExpTrig {
		if _, ok := extractLinearCoeff(c.Args[0], fb.baseVar); ok {
			return fb.buildSinCosEuler(c.Args[0], true)
		}
	}

	if fb.UseTanDirectExtension {
		tanRat, secRat, err := fb.ensureTanAndSecExtensions(c.Args[0])
		if err != nil {
			return nil, fmt.Errorf("sin: failed to build direct tan/sec extensions: %w", err)
		}
		return tanRat.Div(secRat), nil
	}

	// Default: Use Weierstrass half-angle substitution
	// 1. Construct t = tan(arg/2)
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	halfArg := ast.NewMul(half, c.Args[0])
	tanCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{halfArg}}

	tRat, _, err := fb.ensureTanExtension(tanCall)
	if err != nil {
		return nil, fmt.Errorf("sin: failed to build tan extension: %w", err)
	}

	// 2. Compute 2t / (1+t²)
	two := NewRationalConst(big.NewRat(2, 1))
	num := tRat.Mul(two)
	tSq := tRat.Mul(tRat)
	den := rationalOne.Add(tSq)

	return num.Div(den), nil
}

// buildCos handles cos(f) by using the tangent half-angle substitution:
// cos(f) = (1 - tan²(f/2)) / (1 + tan²(f/2))
func (fb *FieldBuilder) buildCos(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("cos requires exactly 1 argument, got %d", len(c.Args))
	}

	if n, ok := c.Args[0].(*ast.NumberLiteral); ok && isNumberLiteralZero(n) {
		return rationalOne, nil
	}

	if fb.UseComplexExpTrig {
		if _, ok := extractLinearCoeff(c.Args[0], fb.baseVar); ok {
			return fb.buildSinCosEuler(c.Args[0], false)
		}
	}

	if fb.UseTanDirectExtension {
		_, secRat, err := fb.ensureTanAndSecExtensions(c.Args[0])
		if err != nil {
			return nil, fmt.Errorf("cos: failed to build direct tan/sec extensions: %w", err)
		}
		return secRat.Inv(), nil
	}

	// 1. Construct t = tan(arg/2)
	half := ast.NewNumberLiteral(big.NewRat(1, 2))
	halfArg := ast.NewMul(half, c.Args[0])
	tanCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{halfArg}}

	tRat, _, err := fb.ensureTanExtension(tanCall)
	if err != nil {
		return nil, fmt.Errorf("cos: failed to build tan extension: %w", err)
	}

	// 2. Compute (1-t²) / (1+t²)
	tSq := tRat.Mul(tRat)
	num := rationalOne.Sub(tSq)
	den := rationalOne.Add(tSq)

	return num.Div(den), nil
}

func (fb *FieldBuilder) ensureTanAndSecExtensions(arg ast.Expr) (*RationalFunc, *RationalFunc, error) {
	tanCall := &ast.CallExpr{Callee: &ast.Symbol{Name: "tan"}, Args: []ast.Expr{arg}}
	tanRat, _, err := fb.ensureTanExtension(tanCall)
	if err != nil {
		return nil, nil, err
	}

	secSquared := rationalOne.Add(tanRat.Mul(tanRat))
	displayArg := fb.FormatWithSubstitution(formatExprKey(arg))
	secRat, err := fb.ensureSqrtOfRational(secSquared, fmt.Sprintf("1+tan(%s)^2", displayArg))
	if err != nil {
		return nil, nil, err
	}

	return tanRat, secRat, nil
}

// buildSec handles sec(f).
// When UseTanDirectExtension is true: uses direct tan extension with an algebraic sec extension
// sec(f)^2 = 1 + tan(f)^2.
// Otherwise uses Weierstrass via 1/cos(f) = (1+tan²(f/2))/(1-tan²(f/2)).
func (fb *FieldBuilder) buildSec(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("sec requires exactly 1 argument, got %d", len(c.Args))
	}

	if fb.UseTanDirectExtension {
		_, secRat, err := fb.ensureTanAndSecExtensions(c.Args[0])
		if err != nil {
			return nil, fmt.Errorf("sec: failed to build direct tan/sec extensions: %w", err)
		}
		return secRat, nil
	}

	// Use Weierstrass: sec(f) = 1/cos(f) = (1+tan²(f/2))/(1-tan²(f/2))
	cosRat, err := fb.buildCos(c)
	if err != nil {
		return nil, err
	}
	if cosRat.IsZero() {
		return nil, fmt.Errorf("sec: undefined where cos(f) is 0")
	}
	return cosRat.Inv(), nil
}

// buildCsc handles csc(f) = 1/sin(f).
// Returns 1/sin(f) as a RationalFunc.
func (fb *FieldBuilder) buildCsc(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("csc requires exactly 1 argument, got %d", len(c.Args))
	}

	sinRat, err := fb.buildSin(c)
	if err != nil {
		return nil, err
	}
	if sinRat.IsZero() {
		return nil, fmt.Errorf("csc: undefined where sin(f) is 0")
	}
	return sinRat.Inv(), nil
}

// buildCot handles cot(f) = 1/tan(f) = cos(f)/sin(f).
// Returns cos(f)/sin(f) as a RationalFunc.
func (fb *FieldBuilder) buildCot(c *ast.CallExpr) (*RationalFunc, error) {
	if len(c.Args) != 1 {
		return nil, fmt.Errorf("cot requires exactly 1 argument, got %d", len(c.Args))
	}

	sinRat, err := fb.buildSin(c)
	if err != nil {
		return nil, err
	}
	cosRat, err := fb.buildCos(c)
	if err != nil {
		return nil, err
	}
	if sinRat.IsZero() {
		return nil, fmt.Errorf("cot: undefined where sin(f) is 0")
	}
	return cosRat.Div(sinRat), nil
}

// constructMinimalPolySqrt constructs the minimal polynomial y² - f
// for the algebraic extension y = sqrt(f).
func constructMinimalPolySqrt(yVar string, f *PolyOverField) *PolyOverField {
	return constructMinimalPolyNthRoot(yVar, f, 2)
}

// constructMinimalPolyNthRoot constructs the minimal polynomial y^n - f
// for the algebraic extension y = f^(1/n).
func constructMinimalPolyNthRoot(yVar string, f *PolyOverField, n int) *PolyOverField {
	if n <= 0 || f == nil {
		return nil
	}
	f = normalizePolyOverFieldInput(f)

	// y² term: coefficient 1 for y^2
	one := NewRationalConst(big.NewRat(1, 1))
	yPower := NewPolyOverFieldMonomial(yVar, one, n)

	// -f term: This must be the CONSTANT term of the polynomial in y.
	// We need to preserve f as an element of the current coefficient field.
	// In dependent algebraic towers f may be polynomial in the top variable
	// with rational-function coefficients over lower variables; forcing it
	// through ToPolyMV loses those denominators or panics.
	var negFAsRat *RationalFunc
	if f.Degree() == 0 && f.Const != nil {
		// f is a constant PolyOverField - use its RationalFunc directly
		// This preserves the denominator for expressions like 2t/(1-t²)
		negFAsRat = f.Const.Neg()
	} else {
		fAsRat, err := polyOverFieldToRationalFuncMultivariate(f)
		if err != nil || fAsRat == nil {
			return nil
		}
		negFAsRat = fAsRat.Neg()
	}

	// y² + (-f) where -f is the constant term
	result := &PolyOverField{
		Var:   yVar,
		Head:  yPower.Head,
		Const: negFAsRat,
	}

	return result
}

func (fb *FieldBuilder) ensureImaginaryUnit() (string, error) {
	if fb.imagVar != "" {
		return fb.imagVar, nil
	}

	iVar := "i"
	if fb.baseVar == iVar || fb.Field.Contains(iVar) {
		iVar = fb.NextVarName("i")
	}
	iPoly := NewPolyVar(iVar)
	minPoly := iPoly.Mul(iPoly).Add(polyOne)
	if fb.Field.GetAlgebraicConstant(iVar) == nil {
		if err := fb.Field.AddAlgebraicConstant(minPoly, iVar, 0); err != nil {
			return "", fmt.Errorf("failed to add imaginary unit constant: %w", err)
		}
	}

	fb.VarToExpr[iVar] = ExtensionInfo{
		FuncName: "const",
		ArgStr:   "i",
	}
	fb.imagVar = iVar
	return iVar, nil
}

func (fb *FieldBuilder) buildSinCosEuler(arg ast.Expr, isSin bool) (*RationalFunc, error) {
	iVar, err := fb.ensureImaginaryUnit()
	if err != nil {
		return nil, err
	}

	iSym := ast.NewVariable(iVar)
	iArg := ast.NewMul(iSym, arg)
	expCall := &ast.CallExpr{Callee: ast.NewVariable("exp"), Args: []ast.Expr{iArg}}
	tRat, err := fb.buildExp(expCall)
	if err != nil {
		return nil, err
	}

	iRat := NewRationalFunc(NewPolyVar(iVar), polyOne)
	invTRat := tRat.Inv()
	two := NewRationalConst(big.NewRat(2, 1))

	if isSin {
		num := tRat.Sub(invTRat)
		// Avoid introducing algebraic constants into denominators. Since i^2 = -1,
		// we have 1/(2i) = -i/2, so (t - t^{-1})/(2i) = (-i/2)*(t - t^{-1}).
		return num.Mul(iRat).Neg().Div(two), nil
	}

	num := tRat.Add(invTRat)
	return num.Div(two), nil
}

// shouldUseComplexExpTrig is disabled: converting sin/cos to Euler form
// (exp(i·x)) produces complex-valued results for real integrals such as
// ∫ exp(x)·sin(x)² dx. The Weierstrass (tan-half-angle) representation
// combined with the parallel Risch heuristic handles these integrands
// correctly in real form. If a complex-exponential path is ever re-enabled,
// it must include a back-conversion from exp(i·x) to sin/cos.
func shouldUseComplexExpTrig(_ ast.Expr, _ string) bool {
	return false
}

// formatExprKey generates a string key for an expression for deduplication.
func formatExprKey(expr ast.Expr) string {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value != nil {
			return e.Value.String()
		}
		return "0"
	case *ast.Symbol:
		return e.Name
	case *ast.ComplexLiteral:
		// Distinct complex literals are distinct keys: the %T fallback gave every one of them the
		// key "*ast.ComplexLiteral", so rewriteSameBaseRationalPowerProducts merged (1+i)^2*(2+i)
		// into (1+i)^3 and a limit at 1+i of x^2*(x+2) was the value of x^3 (Ferratica-w8caq).
		if e == nil || e.Real == nil || e.Imag == nil {
			return "complex(0,0)"
		}
		return fmt.Sprintf("complex(%s,%s)", e.Real.Text('g', -1), e.Imag.Text('g', -1))
	case *ast.UnaryExpr:
		return fmt.Sprintf("%s(%s)", e.Op, formatExprKey(e.Expr))
	case *ast.BinaryExpr:
		return fmt.Sprintf("(%s%s%s)", formatExprKey(e.Left), e.Op, formatExprKey(e.Right))
	case *ast.CallExpr:
		name := ""
		if e.Callee != nil {
			name = e.Callee.Name
		}
		args := make([]string, len(e.Args))
		for i, arg := range e.Args {
			args[i] = formatExprKey(arg)
		}
		return fmt.Sprintf("%s(%s)", name, strings.Join(args, ","))
	default:
		return fmt.Sprintf("%T", expr)
	}
}

// extractIntExponent attempts to extract an integer exponent from an expression.
func (fb *FieldBuilder) extractIntExponent(expr ast.Expr) (int, error) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return 0, nil
		}
		if !e.Value.IsInt() {
			return 0, fmt.Errorf("non-integer exponent %s", e.Value.String())
		}
		return bigIntToIntChecked(e.Value.Num(), "integer exponent")
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			inner, err := fb.extractIntExponent(e.Expr)
			if err != nil {
				return 0, err
			}
			minInt := -int(^uint(0)>>1) - 1
			if inner == minInt {
				return 0, fmt.Errorf("integer exponent overflows int when negated")
			}
			return -inner, nil
		}
		return fb.extractIntExponent(e.Expr)
	default:
		return 0, fmt.Errorf("exponent must be a literal integer, got %T", expr)
	}
}

// extractRationalExponent attempts to extract a rational exponent p/q
// from an expression like 1/3, 2/5, or -3/4.
func (fb *FieldBuilder) extractRationalExponent(expr ast.Expr) (int, int, error) {
	switch e := expr.(type) {
	case *ast.NumberLiteral:
		if e.Value == nil {
			return 0, 1, nil
		}
		num := e.Value.Num()
		den := e.Value.Denom()
		if den.Sign() == 0 {
			return 0, 0, fmt.Errorf("zero denominator in exponent")
		}
		p, err := bigIntToIntChecked(num, "rational exponent numerator")
		if err != nil {
			return 0, 0, err
		}
		q, err := bigIntToIntChecked(den, "rational exponent denominator")
		if err != nil {
			return 0, 0, err
		}
		if q < 0 {
			p = -p
			q = -q
		}
		return p, q, nil
	case *ast.UnaryExpr:
		if e.Op == ast.UnaryMinus {
			p, q, err := fb.extractRationalExponent(e.Expr)
			if err != nil {
				return 0, 0, err
			}
			return -p, q, nil
		}
		return fb.extractRationalExponent(e.Expr)
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryDiv {
			num, err := fb.extractIntExponent(e.Left)
			if err != nil {
				return 0, 0, err
			}
			den, err := fb.extractIntExponent(e.Right)
			if err != nil {
				return 0, 0, err
			}
			if den == 0 {
				return 0, 0, fmt.Errorf("division by zero in exponent")
			}
			if den < 0 {
				num = -num
				den = -den
			}
			g := gcdInt(absInt(num), den)
			return num / g, den / g, nil
		}
		return 0, 0, fmt.Errorf("exponent must be a rational literal, got %T", expr)
	default:
		return 0, 0, fmt.Errorf("exponent must be a rational literal, got %T", expr)
	}
}

func bigIntToIntChecked(v *big.Int, context string) (int, error) {
	if v == nil {
		return 0, fmt.Errorf("%s is nil", context)
	}
	if !v.IsInt64() {
		return 0, fmt.Errorf("%s overflows int64: %s", context, v.String())
	}
	i64 := v.Int64()
	i := int(i64)
	if int64(i) != i64 {
		return 0, fmt.Errorf("%s overflows int: %s", context, v.String())
	}
	return i, nil
}

// buildRationalPower creates an algebraic extension for f^(p/q) where p and q are integers.
// It constructs y^q = f^p (with p >= 0) and returns y or 1/y depending on the sign of p.
func (fb *FieldBuilder) buildRationalPower(baseRat *RationalFunc, baseExpr ast.Expr, p, q int) (*RationalFunc, error) {
	if q == 0 {
		return nil, fmt.Errorf("rational exponent has zero denominator")
	}
	if p == 0 {
		return rationalOne, nil
	}

	// Normalize sign to denominator > 0
	if q < 0 {
		p = -p
		q = -q
	}

	// 1. Handle integer exponent case: q=1
	// This happens if fractions simplify to integers, e.g. 4/2 -> 2/1
	if q == 1 {
		return rationalFuncPowInt(baseRat, p)
	}
	baseRat, err := radicandModuloConstants(baseRat, fb.Field)
	if err != nil {
		return nil, fmt.Errorf("base of a rational power: %w", err)
	}

	// 2. Handle negative exponent: f^(-p/q) = 1 / f^(p/q)
	if p < 0 {
		posPow, err := fb.buildRationalPower(baseRat, baseExpr, -p, q)
		if err != nil {
			return nil, err
		}
		return posPow.Inv(), nil
	}

	// 3. Handle improper fraction: f^(p/q) = f^k * f^(r/q) where p = k*q + r
	if p >= q {
		k := p / q
		r := p % q

		// Integer part: f^k
		intPart, err := rationalFuncPowInt(baseRat, k)
		if err != nil {
			return nil, err
		}

		if r == 0 {
			return intPart, nil
		}

		// Fractional part: f^(r/q).
		// Need to construct this from scratch to avoid infinite recursion if we just called buildRationalPower(..., r, q)
		// actually, calling recursively is fine here because r < q, so it will hit the base case below.
		fracPart, err := fb.buildRationalPower(baseRat, baseExpr, r, q)
		if err != nil {
			return nil, err
		}

		return intPart.Mul(fracPart), nil
	}

	// 4. Base case: proper fraction 0 < p < q
	// Reduce fraction to lowest terms
	g := gcdInt(p, q)
	p /= g
	q /= g

	// If it became an integer after reduction (e.g. 2/4 -> 1/2 is still proper, but just in case logic falls through)
	if q == 1 {
		return rationalFuncPowInt(baseRat, p)
	}

	expRat := big.NewRat(int64(p), int64(q))
	exprKey := formatExprKey(&ast.BinaryExpr{
		Op:    ast.BinaryPow,
		Left:  baseExpr,
		Right: &ast.NumberLiteral{Value: expRat},
	})

	if varName, exists := fb.ExprMap[exprKey]; exists {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	// Compute f^p
	basePowerRat, err := rationalFuncPowInt(baseRat, p)
	if err != nil {
		return nil, err
	}
	basePowerRat = basePowerRat.Simplify()

	semKey := fmt.Sprintf("root:%d:%s", q, basePowerRat.CanonicalKey())
	if q == 2 && p == 1 {
		semKey = fb.semanticFuncKey("sqrt", basePowerRat)
	}
	if fb.branchSafeRadicals && p > 1 {
		// base^(p/q) and (base^p)^(1/q) share the radicand base^p but differ where base < 0
		// ((x^2)^(1/3) is |x|^(2/3), x^(2/3) is |x|^(2/3)*exp(2*pi*i/3) for x < 0): key on the base.
		semKey = fmt.Sprintf("rpow:%d/%d:%s", p, q, baseRat.CanonicalKey())
	}
	if varName, exists := fb.getCachedVarName(semKey); exists {
		fb.ExprMap[exprKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	// If f^p is already an exact q-th power in the current field, re-use it instead of
	// adjoining the reducible polynomial y^q - f^p.
	if root, ok, err := fb.perfectNthRoot(basePowerRat, baseRat, p, q, fb.sqrtSquareDetectionVar(basePowerRat)); err != nil {
		return nil, err
	} else if ok {
		return root, nil
	}

	// If we've already adjoined an n-th root z with z^n = f^p and n is a multiple of q,
	// then f^(p/q) = z^(n/q) is already in the field (no need to introduce a dependent root).
	if existing, ok, err := fb.existingRadicalRoot(baseRat, basePowerRat, p, q); err != nil {
		return nil, err
	} else if ok {
		return existing, nil
	}

	// NUMERIC nth-ROOT PROMOTION (Ferratica-ugo5).
	//
	// The production route enables SetPromoteNumericRadicalsToConstantField when the integrand
	// carries numeric radical coefficients, because those belong to the COEFFICIENT field K, not
	// to the algebraic-function tower: a tower generator wrongly raises the function-field degree
	// and lets the numeric radical be eliminated when a norm is taken over the curve. buildSqrt
	// honours that request; this builder did not, so 2^(1/3), 2^(2/3) and 3^(1/4) still became
	// ordinary extensions while sqrt(2) correctly became a constant.
	//
	// CANONICALISE ON THE ROOT FAMILY, NOT ON base^p. The obvious patch -- adjoin a q-th root of
	// basePowerRat the way the tower path does -- would introduce a subtler bug than the one it
	// fixes. For 2^(1/3) it would adjoin c1^3 = 2, and then for 2^(2/3) it would independently
	// adjoin c2^3 = 4, with nothing recording c2 = c1^2. That is worse than an oversized field:
	// ConstantFieldSpec's CombinedMinPoly is documented "for future use" and AddAlgebraicConstant
	// simply appends, so the two would behave as independent cubic adjunctions and identities
	// relating them would not reduce. tryExpressRootViaExistingSimpleRadical cannot save us here
	// -- it searches Field.Extensions only, never ConstField.AlgebraicConstants.
	//
	// So the root of the BASE is adjoined once, and the exponent is applied afterwards:
	//     2^(1/3) -> c        2^(2/3) -> c^2        with the single relation c^3 = 2.
	if fb.promoteNumericRadicalsToConstantField && p > 0 {
		if constant, ok, err := fb.numericRadicalPower(baseRat, p, q); err != nil || ok {
			return constant, err
		}
		if base, isRat := rationalFuncAsRat(baseRat); isRat && base != nil && base.Sign() > 0 {
			if promoted, ok, perr := fb.promoteNumericRootConstant(base, p, q); perr != nil {
				return nil, perr
			} else if ok {
				// Do NOT record promoted.String() in ExprMap. ExprMap maps an expression key to
				// a VARIABLE NAME, and for p > 1 the promoted value is a power such as c1^2, not a
				// variable: the next occurrence of the same radical then came back as
				// NewPolyVar("c1^2"), a fresh transcendental unrelated to c1, so an integrand with
				// 2^(2/3) in both numerator and denominator carried two different symbols and its
				// residue polynomial never reduced modulo c1^3 = 2 (Ferratica-nsczg).
				// promoteNumericRootConstant is idempotent (findNumericRootConstant reuses the
				// adjoined constant), so re-deriving the value on every occurrence is exact.
				return promoted, nil
			}
		}
	}

	if fb.isParametricConstantRadicand(basePowerRat) {
		baseStr := fb.FormatWithSubstitution(baseRat.String())
		var displayExpr string
		switch {
		case q == 2 && p == 1:
			displayExpr = fmt.Sprintf("sqrt(%s)", baseStr)
		case q == 3 && p == 1:
			displayExpr = fmt.Sprintf("cbrt(%s)", baseStr)
		default:
			displayExpr = fmt.Sprintf("(%s)^(%s)", baseStr, expRat.String())
		}
		constant, err := fb.adjoinParametricRadicalConstant(basePowerRat, q, displayExpr)
		if err != nil {
			return nil, err
		}
		if constVar, ok := rationalFuncSingleGeneratorVar(constant); ok {
			fb.ExprMap[exprKey] = constVar
			fb.ExprMap[semKey] = constVar
			if q == 2 && p == 1 {
				fb.ExprMap[fmt.Sprintf("sqrt(%s)", basePowerRat.String())] = constVar
			}
		}
		return constant, nil
	}

	// CANONICALISE ON THE ROOT FAMILY WHEN THE CURVE IS RATIONAL (Ferratica-i8ck).
	//
	// For p > 1 the default below adjoins y^q = f^p. That is a q-th root of a PERFECT POWER, and
	// Trager's per-place gcd then returns a log argument with spurious divisor support: for
	// int dx/(x*(a^3+b^3*x)^(2/3)) the model y^3 = F^2 gives the argument y - a^2, which factors
	// as (w-a)(w+a) with w = F^(1/3) even though only w-a is a residue place. The
	// exact-derivative gate refuses that, so the integral is lost.
	//
	// Adjoining the BASE root instead -- w^q = f, with f^(p/q) represented as w^p -- fixes it.
	// Since gcd(p,q) = 1 after the reduction above, K(x)(f^(1/q)) and K(x)((f^p)^(1/q)) are the
	// SAME field: with up + vq = 1, w = w^(up+vq) = y^u * f^v is already in the old presentation.
	// So this changes the generator, not the mathematics, and (w^p)^q = f^p keeps the returned
	// value a q-th root of f^p.
	//
	// RESTRICTED TO A LINEAR RADICAND, which is Trager Ch.5 §5.3's genus-0 precondition for the
	// gcd construction ("unless the function field happens to be genus 0, we are not guaranteed
	// that the notion of gcd is well defined", printed p.277) -- the same condition
	// parametricOrbitGcdConstructionIsSound applies to the residue orbit. For f = c1*x + c0 the
	// curve w^q = f is rational, since x = (w^q - c0)/c1.
	//
	// The restriction is not conservatism, it is what keeps this from regressing. Applied to
	// every p > 1 it changes the model corpus-wide, and (1+x^4)^(3/4)/(2+x^4)^2 -- radicand of
	// degree 4, NOT genus 0 -- then integrates in the core instead of declining, which pre-empts
	// the last-resort Chebyshev radical-pullback route that produces its real arctan/atanh form.
	// The answer the core substitutes carries sqrt(-1) splitting-field constants and fails
	// verifyAntiderivativeNumeric, i.e. a verified real primitive replaced by an unverified
	// complex one (TestChebyshevRadicalPullback).
	//
	// exprKey is deliberately NOT cached here: ExprMap holds VARIABLE NAMES, read back as
	// NewPolyVar(varName) at the top of this function, and w^p is not a generator. The recursive
	// call caches w under its own key, so a repeat occurrence still reuses the same extension.
	if p > 1 && (fb.radicandIsLinearRationalCurve(baseRat) || (q == 3 && fb.radicandIsRationalCubicCurve(baseRat))) {
		root, err := fb.buildRationalPower(baseRat, baseExpr, 1, q)
		if errors.Is(err, errBranchUnsafeRadical) {
			return nil, err
		}
		if err == nil && root != nil {
			if powered, perr := rationalFuncPowInt(root, p); perr == nil && powered != nil {
				return powered, nil
			}
		}
	}

	newVar := fb.NextVarName("y")
	topVar := fb.Field.GetTopVariable()
	basePowerPoly := RationalFuncToPolyOverField(basePowerRat, topVar)
	minPoly := constructMinimalPolyNthRoot(newVar, basePowerPoly, q)
	if minPoly == nil {
		return nil, fmt.Errorf("failed to construct minimal polynomial for rational power")
	}

	if err := fb.Field.AddAlgebraicExtension(minPoly, newVar); err != nil {
		return nil, fmt.Errorf("failed to add algebraic extension for rational power: %w", err)
	}

	fb.ExprMap[exprKey] = newVar
	fb.ExprMap[semKey] = newVar
	if q == 2 && p == 1 {
		fb.ExprMap[fmt.Sprintf("sqrt(%s)", basePowerRat.String())] = newVar
	}
	baseStr := fb.FormatWithSubstitution(baseRat.String())

	// Use sqrt() notation for square roots, power notation for other roots
	var displayExpr string
	if q == 2 && p == 1 {
		displayExpr = fmt.Sprintf("sqrt(%s)", baseStr)
	} else if q == 3 && p == 1 {
		displayExpr = fmt.Sprintf("cbrt(%s)", baseStr)
	} else {
		displayExpr = fmt.Sprintf("(%s)^(%s)", baseStr, expRat.String())
	}

	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "pow",
		ArgStr:   displayExpr,
	}
	fb.recordRadicalForm(newVar, baseRat, p, q)
	fb.recordRadicalOrigin(newVar, baseRat, p, q)

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

// formatUnaryCallKey builds a canonical key for a single-argument call, enabling
// deduplication across aliases (e.g., arcsin/asin).
func formatUnaryCallKey(funcName string, arg ast.Expr) string {
	return fmt.Sprintf("%s(%s)", funcName, formatExprKey(arg))
}

// ensureSqrtOfRational creates or reuses a sqrt extension for the given radicand.
// Returns the RationalFunc representing the sqrt variable.
func (fb *FieldBuilder) ensureSqrtOfRational(radicand *RationalFunc, displayArg string) (*RationalFunc, error) {
	if radicand == nil {
		return nil, fmt.Errorf("radicand cannot be nil")
	}

	radicand = radicand.Simplify()
	if radicand.IsZero() {
		// sqrt(0) = 0: never an extension (see buildSqrt).
		return rationalZero, nil
	}
	semKey := fb.semanticFuncKey("sqrt", radicand)
	if varName, ok := fb.getCachedVarName(semKey); ok {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	key := fmt.Sprintf("sqrt(%s)", radicand.String())
	if varName, ok := fb.getCachedVarName(key); ok {
		fb.ExprMap[semKey] = varName
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}

	// If we've already adjoined an n-th root z with z^n = radicand and n is a multiple of 2,
	// then sqrt(radicand) = z^(n/2) is already in the field.
	if existing, ok, err := fb.existingRadicalRoot(radicand, radicand, 1, 2); err != nil {
		return nil, err
	} else if ok {
		return existing, nil
	}

	// If the radicand is already a product/quotient of existing quadratic sqrt radicands,
	// reuse those extensions instead of introducing a new dependent radical.
	//
	// Example: sqrt(1 - (x/sqrt(2))^2) = sqrt((2-x^2)/2) = sqrt(2-x^2)/sqrt(2).
	if existing, ok, err := fb.tryExpressSqrtViaExistingQuadraticRadicals(radicand); err != nil {
		return nil, err
	} else if ok {
		return existing, nil
	}

	// A root of another element of the constant field is a constant as well (Ferratica-g9bqr).
	if constant, ok, err := fb.numericRadicalConstant(radicand, 2); err != nil {
		return nil, err
	} else if ok {
		if constVar, single := rationalFuncSingleGeneratorVar(constant); single {
			fb.ExprMap[key], fb.ExprMap[semKey] = constVar, constVar
		}
		return constant, nil
	}

	// A square root of an exact rational number belongs to the algebraic
	// constant field, not to the algebraic-function tower over x. Keeping this
	// distinction is essential for norm/resultant algorithms: adjoining
	// sqrt(c) as an ordinary tower generator would incorrectly multiply the
	// function-field degree and eliminate sqrt(c) when taking a norm over the
	// curve generator.
	//
	// Trager Chapter 5, page 275, explicitly takes the residue polynomial over
	// the coefficient field K, where K may be a finitely generated extension of
	// Q containing algebraic numbers.
	// NEGATIVE radicands are excluded on purpose. sqrt(-10) is an imaginary constant, and the
	// repository represents those through ensureImaginaryUnit; adjoining it here as a generic
	// algebraic constant with minimal polynomial c^2+10 discards the reality information that
	// real-form rendering and parameter-instantiation verification rely on. Doing so let the
	// parametric cascade accept a real arctan primitive for
	// int(1/((a+b*x)*sqrt(c+d*x))) whose validity depends on the sign of (a*d-b*c)/b, which is
	// indeterminate for free parameters (TestMixedLinearHalfIntegerPowerTermination).
	if constant, ok := rationalFuncAsRat(radicand); ok && constant != nil && constant.Sign() > 0 &&
		fb.promoteNumericRadicalsToConstantField {
		constVar := fb.NextVarName("c")
		for constVar == fb.baseVar || fb.Field.Contains(constVar) || fb.Field.GetAlgebraicConstant(constVar) != nil {
			constVar = fb.NextVarName("c")
		}
		constPoly := NewPolyVar(constVar)
		minPoly := constPoly.Mul(constPoly).Sub(NewPolyConst(constant))
		if err := fb.Field.AddAlgebraicConstant(minPoly, constVar, 0); err != nil {
			return nil, fmt.Errorf("failed to add sqrt algebraic constant: %w", err)
		}

		fb.ExprMap[key] = constVar
		fb.ExprMap[semKey] = constVar
		if displayArg == "" {
			displayArg = radicand.String()
		}
		fb.VarToExpr[constVar] = ExtensionInfo{
			FuncName: "sqrt",
			ArgStr:   fb.FormatWithSubstitution(displayArg),
		}
		return NewRationalFunc(NewPolyVar(constVar), polyOne), nil
	}

	if fb.isParametricConstantRadicand(radicand) {
		if displayArg == "" {
			displayArg = radicand.String()
		}
		constant, err := fb.adjoinParametricRadicalConstant(
			radicand,
			2,
			"sqrt("+fb.FormatWithSubstitution(displayArg)+")",
		)
		if err != nil {
			return nil, err
		}
		if constVar, ok := rationalFuncSingleGeneratorVar(constant); ok {
			fb.ExprMap[key] = constVar
			fb.ExprMap[semKey] = constVar
		}
		return constant, nil
	}

	radicandPoly := RationalFuncToPolyOverField(radicand, fb.Field.GetTopVariable())
	newVar := fb.NextVarName("y")
	minPoly := constructMinimalPolySqrt(newVar, radicandPoly)
	if minPoly == nil {
		return nil, fmt.Errorf("failed to construct minimal polynomial for sqrt extension")
	}
	if err := fb.Field.AddAlgebraicExtension(minPoly, newVar); err != nil {
		return nil, fmt.Errorf("failed to add sqrt extension: %w", err)
	}

	fb.ExprMap[key] = newVar
	fb.ExprMap[semKey] = newVar
	if displayArg == "" {
		displayArg = radicand.String()
	}
	displayArg = fb.FormatWithSubstitution(displayArg)
	fb.VarToExpr[newVar] = ExtensionInfo{
		FuncName: "sqrt",
		ArgStr:   displayArg,
	}
	fb.recordRadicalForm(newVar, radicand, 1, 2)

	return NewRationalFunc(NewPolyVar(newVar), polyOne), nil
}

// isParametricConstantRadicand reports whether r belongs to the constant field generated by
// declared parameters and already-adjoined algebraic constants, and genuinely depends on at
// least one declared parameter. The final condition keeps numeric and imaginary constants on
// their existing, separately controlled paths.
func (fb *FieldBuilder) isParametricConstantRadicand(r *RationalFunc) bool {
	if fb == nil || !fb.promoteParametricRadicalsToConstantField || r == nil || r.IsZero() {
		return false
	}
	vars := collectRationalFuncVariables(r)
	hasParameter := false
	for _, v := range vars {
		if v == "" {
			continue
		}
		if v == fb.baseVar {
			return false
		}
		if fb.Parameters[v] {
			hasParameter = true
			continue
		}
		if fb.Field != nil && fb.Field.GetAlgebraicConstant(v) != nil {
			if fb.algebraicConstantDependsOnDeclaredParameter(v, make(map[string]bool)) {
				hasParameter = true
			}
			continue
		}
		return false
	}
	return hasParameter
}

func (fb *FieldBuilder) algebraicConstantDependsOnDeclaredParameter(name string, seen map[string]bool) bool {
	if fb == nil || name == "" {
		return false
	}
	if fb.Parameters[name] {
		return true
	}
	if seen[name] || fb.Field == nil {
		return false
	}
	seen[name] = true
	constant := fb.Field.GetAlgebraicConstant(name)
	if constant == nil || constant.MinimalPoly == nil {
		return false
	}
	for _, variable := range collectPolyVariables(constant.MinimalPoly) {
		if variable == name {
			continue
		}
		if fb.Parameters[variable] || fb.algebraicConstantDependsOnDeclaredParameter(variable, seen) {
			return true
		}
	}
	return false
}

// adjoinParametricRadicalConstant adjoins alpha with alpha^degree = radicand to the relative
// constant field. Clearing the radicand denominator gives the exact defining polynomial
// den*alpha^degree-num over Q(parameters); no approximation or specialization is used.
func (fb *FieldBuilder) adjoinParametricRadicalConstant(
	radicand *RationalFunc,
	degree int,
	displayExpr string,
) (*RationalFunc, error) {
	if fb == nil || fb.Field == nil || radicand == nil || radicand.Den == nil || degree <= 1 {
		return nil, fmt.Errorf("invalid parametric radical constant")
	}
	constVar := fb.NextVarName("c")
	for constVar == fb.baseVar || fb.Field.Contains(constVar) || fb.Field.GetAlgebraicConstant(constVar) != nil {
		constVar = fb.NextVarName("c")
	}
	power := polyOne
	base := NewPolyVar(constVar)
	for i := 0; i < degree; i++ {
		power = power.Mul(base)
	}
	minPoly := power.Mul(radicand.Den).Sub(radicand.Num)
	if minPoly == nil || minPoly.IsZero() {
		return nil, fmt.Errorf("failed to construct parametric radical minimal polynomial")
	}
	if err := fb.Field.AddAlgebraicConstant(minPoly, constVar, 0); err != nil {
		return nil, fmt.Errorf("failed to add parametric radical constant: %w", err)
	}
	fb.Field.CanonicalConstantArithmetic = true
	fb.VarToExpr[constVar] = ExtensionInfo{FuncName: "pow", ArgStr: displayExpr}
	return NewRationalFunc(NewPolyVar(constVar), polyOne), nil
}

func (fb *FieldBuilder) tryExpressRootViaExistingSimpleRadical(radicand *RationalFunc, rootDegree int) (*RationalFunc, bool) {
	if fb == nil || fb.Field == nil || radicand == nil || rootDegree <= 1 {
		return nil, false
	}

	// Avoid quadratic blowups in pathological towers; this is a best-effort normalizer.
	if len(fb.Field.Extensions) > 64 {
		return nil, false
	}

	r := radicand.Simplify()
	for _, ext := range fb.Field.Extensions {
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree <= 1 || rad.radicand == nil || fb.isRootOfGeneratorVar(rad.varName) {
			// A RootOf generator is an unspecified root, not the principal radical (builder_rootof.go).
			continue
		}
		if rad.degree%rootDegree != 0 {
			continue
		}
		if !sameRationalFuncForRootReuse(r, rad.radicand, fb.Field) {
			continue
		}
		pow := rad.degree / rootDegree
		z := NewRationalFunc(NewPolyVar(rad.varName), polyOne)
		if pow == 1 {
			return z, true
		}
		res, err := rationalFuncPowInt(z, pow)
		if err != nil || res == nil {
			return nil, false
		}
		return res, true
	}

	// Power-dependence reuse is safe and useful for Kummer radicals over the
	// current base field, e.g. z^3=a lets us reuse z^2 for (a^2)^(1/3).
	// Do not run this search on tower radicands containing extension generators:
	// exact zero tests there can trigger expensive norm/resultant/dense-GCD
	// reductions, and the ordinary tower machinery is the right fallback.
	if rationalFuncContainsRootReuseDangerVar(r, fb.Field) {
		return nil, false
	}
	const maxExistingRadicandPower = 24
	for _, ext := range fb.Field.Extensions {
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree <= 1 || rad.radicand == nil || fb.isRootOfGeneratorVar(rad.varName) {
			continue
		}
		if rationalFuncContainsRootReuseDangerVar(rad.radicand, fb.Field) {
			continue
		}
		z := NewRationalFunc(NewPolyVar(rad.varName), polyOne)
		existing := rad.radicand.Simplify()

		for m := 1; m <= maxExistingRadicandPower; m++ {
			powerPossible, rootPossible := rootReuseDegreesAllow(r, existing, m)
			if powerPossible && (rad.degree*m)%rootDegree == 0 {
				radPower, err := rationalFuncPowInt(rad.radicand, m)
				if err != nil || radPower == nil {
					return nil, false
				}
				if sameRationalFuncForRootReuse(r, radPower, fb.Field) {
					pow := rad.degree * m / rootDegree
					res, err := rationalFuncPowInt(z, pow)
					if err != nil || res == nil {
						return nil, false
					}
					return res, true
				}
				// A radicand power that is zero (an unreduced multiple of an algebraic constant's
				// minimal polynomial, e.g. (i^2+1)*... over Q(i)) has no inverse: RationalFunc.Inv
				// panics on zero (Ferratica-klwpd).
				var invPower *RationalFunc
				if !radPower.IsZero() {
					invPower = radPower.Inv()
				}
				if invPower != nil && sameRationalFuncForRootReuse(r, invPower, fb.Field) {
					pow := -(rad.degree * m / rootDegree)
					res, err := rationalFuncPowInt(z, pow)
					if err != nil || res == nil {
						return nil, false
					}
					return res, true
				}
			}

			if !rootPossible {
				continue
			}
			reqPower, err := rationalFuncPowInt(r, m)
			if err != nil || reqPower == nil {
				return nil, false
			}
			if !sameRationalFuncForRootReuse(reqPower, rad.radicand, fb.Field) {
				continue
			}
			modulus := rootDegree * rad.degree
			for k := 1; k <= modulus; k++ {
				numer := rad.degree - rootDegree*m*k
				if numer%modulus != 0 {
					continue
				}
				h := numer / modulus
				zPow, err := rationalFuncPowInt(z, k)
				if err != nil || zPow == nil {
					return nil, false
				}
				rPow, err := rationalFuncPowInt(r, h)
				if err != nil || rPow == nil {
					return nil, false
				}
				res := zPow.Mul(rPow).Simplify()
				// The exponent equation q*(k/n+h)=1 was solved above and we have
				// already certified r^m equals the existing radicand. A full-field
				// post-check here is redundant and can invoke expensive algebraic
				// zero-equivalence in Kummer towers; the proof is purely integer
				// exponent arithmetic in the radical relation z^n=r^m.
				return res, true
			}
		}
	}
	return nil, false
}

func sameRationalFuncString(a, b *RationalFunc) bool {
	if a == nil || b == nil {
		return false
	}
	return a.String() == b.String()
}

func sameRationalFuncForRootReuse(a, b *RationalFunc, field *DifferentialField) bool {
	if sameRationalFuncString(a, b) {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if rationalFuncContainsRootReuseDangerVar(a, field) || rationalFuncContainsRootReuseDangerVar(b, field) {
		return false
	}
	const maxRootReuseEqualityTerms = 80
	terms := countPolyMVTerms(a.Num) + countPolyMVTerms(a.Den) + countPolyMVTerms(b.Num) + countPolyMVTerms(b.Den)
	if terms > maxRootReuseEqualityTerms {
		return false
	}
	// a == b as rational functions iff a.Num*b.Den - b.Num*a.Den == 0 as polynomials.
	// The previous form, `a.Sub(b).Num.IsZero()`, computed exactly this numerator but
	// routed it through NewRationalFunc.Simplify, whose multivariate GCD runs UNBUDGETED
	// (nil context) here. On structurally nasty but small (<=80-term) tower coefficients
	// that GCD's pseudo-remainder sequence swelled to 12,000+ term intermediates and hung
	// field construction under the trig-carrier sqrt-quadratic route
	// (Ferratica-e5ue, regressed by the c8b3e658d wall-clock removal). Simplify
	// cannot change whether the numerator is zero, so the GCD is pure wasted work: cross-
	// multiply the raw PolyMV factors directly for the identical boolean with no GCD. The
	// operands are bounded by the term guard above, so this single product cannot swell.
	aNum, aDen := a.Num, a.Den
	bNum, bDen := b.Num, b.Den
	if aDen == nil {
		aDen = polyOne
	}
	if bDen == nil {
		bDen = polyOne
	}
	cross := aNum.Mul(bDen).Sub(bNum.Mul(aDen))
	return cross != nil && cross.IsZero()
}

// rootReuseDegreesAllow decides from degrees alone whether r = s^m or r = s^(-m) (power), and whether
// r^m = s (root), can hold. Both arguments are in lowest terms over a polynomial ring (their caller has
// excluded algebraic generators, rationalFuncContainsRootReuseDangerVar), a power of a fraction in lowest
// terms stays in lowest terms, and degrees in a variable add over a product, so every such equality forces
// the degree relation in every variable. The powers it rules out are the expensive part of the search:
// (-alpha^2-epsilon^2+2*h*r^2-2*k*r^4)^24 has about 20,000 terms, and the verification of a RUBI Hearn row
// spent 30 s computing them to compare with a radicand that has no such relation.
func rootReuseDegreesAllow(r, s *RationalFunc, m int) (power, root bool) {
	direct, inverse, rootOf := true, true, true
	seen := map[string]bool{}
	for _, p := range []*PolyMV{r.Num, r.Den, s.Num, s.Den} {
		for _, v := range collectPolyVariables(p) {
			if seen[v] {
				continue
			}
			seen[v] = true
			// polyMVDegreeInVar reads an absent variable as -1.
			rn, rd := max(polyMVDegreeInVar(r.Num, v), 0), max(polyMVDegreeInVar(r.Den, v), 0)
			sn, sd := max(polyMVDegreeInVar(s.Num, v), 0), max(polyMVDegreeInVar(s.Den, v), 0)
			direct = direct && rn == m*sn && rd == m*sd
			inverse = inverse && rn == m*sd && rd == m*sn
			rootOf = rootOf && m*rn == sn && m*rd == sd
		}
	}
	return direct || inverse, rootOf
}

func rationalFuncContainsRootReuseDangerVar(r *RationalFunc, field *DifferentialField) bool {
	if r == nil || field == nil {
		return false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Var == "" || !rootReuseExactCheckDangerousType(ext.Type) {
			continue
		}
		if polyHasVariable(r.Num, ext.Var) || polyHasVariable(r.Den, ext.Var) {
			return true
		}
	}
	return false
}

func rootReuseExactCheckDangerousType(t ExtensionType) bool {
	switch t {
	case ExtensionAlgebraic, ExtensionTan, ExtensionArctan, ExtensionArcsin, ExtensionArccos,
		ExtensionArcsec, ExtensionArccsc, ExtensionArccot:
		return true
	default:
		return false
	}
}

func (fb *FieldBuilder) tryExpressSqrtViaExistingQuadraticRadicals(radicand *RationalFunc) (*RationalFunc, bool, error) {
	if fb == nil || fb.Field == nil || radicand == nil {
		return nil, false, nil
	}

	var radicals []simpleRadical
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic {
			continue
		}
		info, ok := fb.VarToExpr[ext.Var]
		if !ok || info.FuncName != "sqrt" {
			continue
		}
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree != 2 || rad.radicand == nil || rad.radicand.IsZero() {
			continue
		}
		radicals = append(radicals, rad)
	}
	if len(radicals) == 0 {
		return nil, false, nil
	}
	// Avoid quadratic blowups in pathological towers; this is a best-effort normalizer.
	if len(radicals) > 12 {
		return nil, false, nil
	}

	r := radicand.Simplify()

	// In branch-safe mode a relation counts only when it is exact on principal branches
	// (quadraticRelationIsExact); the first relation found that is not exact is remembered and, if
	// no exact one turns up, refused: the algebraic search would have used it.
	var unsafe error
	accept := func(kind string, ri, rj *RationalFunc) bool {
		if !fb.branchSafeRadicals || fb.quadraticRelationIsExact(kind, r, ri, rj) {
			return true
		}
		if unsafe == nil {
			unsafe = branchUnsafeRadicalError("sqrt(%s) would be expressed as a %s of existing square roots of %s and %s, which holds only up to a sign",
				r.String(), kind, ri.String(), rj.String())
		}
		return false
	}

	// Direct match: r = r_i or r = 1/r_i.
	for _, rad := range radicals {
		ri := rad.radicand
		yi := NewRationalFunc(NewPolyVar(rad.varName), polyOne)
		if IsZeroInField(r.Sub(ri), fb.Field) {
			return yi, true, nil
		}
		if IsZeroInField(r.Sub(ri.Inv()), fb.Field) && accept("reciprocal", ri, ri) {
			return yi.Inv(), true, nil
		}
	}

	// Pair match: r = r_i / r_j or r = r_i * r_j.
	for i := range radicals {
		ri := radicals[i].radicand
		yi := NewRationalFunc(NewPolyVar(radicals[i].varName), polyOne)
		for j := range radicals {
			if i == j {
				continue
			}
			rj := radicals[j].radicand
			yj := NewRationalFunc(NewPolyVar(radicals[j].varName), polyOne)
			if IsZeroInField(r.Sub(ri.Div(rj)), fb.Field) && accept("quotient", ri, rj) {
				return yi.Div(yj), true, nil
			}
			if IsZeroInField(r.Sub(ri.Mul(rj)), fb.Field) && accept("product", ri, rj) {
				return yi.Mul(yj), true, nil
			}
		}
	}

	return nil, false, unsafe
}

// exprHasNumericRadicalCoefficient reports whether expr contains a radical of an exact rational
// CONSTANT, i.e. whether the integrand's own coefficient field is a nontrivial extension of Q.
//
// This is a syntactic property of the integrand, which is exactly what Trager's definition of K
// asks for. A radical whose radicand involves the integration variable is a function-field
// generator, not a constant, and is deliberately NOT counted here.
func exprHasNumericRadicalCoefficient(e ast.Expr, baseVar string) bool {
	switch v := e.(type) {
	case *ast.CallExpr:
		if v.Callee != nil && strings.ToLower(v.Callee.Name) == "sqrt" && len(v.Args) == 1 {
			if !exprDependsOnVariable(v.Args[0], baseVar) {
				return true
			}
		}
		for _, a := range v.Args {
			if exprHasNumericRadicalCoefficient(a, baseVar) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		// A constant base raised to a non-integer rational power is also a numeric radical.
		if v.Op == ast.BinaryPow && !exprDependsOnVariable(v.Left, baseVar) &&
			isFractionalPowerExponent(v.Right) {
			return true
		}
		return exprHasNumericRadicalCoefficient(v.Left, baseVar) ||
			exprHasNumericRadicalCoefficient(v.Right, baseVar)
	case *ast.UnaryExpr:
		return exprHasNumericRadicalCoefficient(v.Expr, baseVar)
	}
	return false
}

// isFractionalPowerExponent reports whether e is a non-integer rational literal exponent.
func isFractionalPowerExponent(e ast.Expr) bool {
	switch v := e.(type) {
	case *ast.NumberLiteral:
		return v.Value != nil && !v.Value.IsInt()
	case *ast.BinaryExpr:
		if v.Op == ast.BinaryDiv {
			l, lok := v.Left.(*ast.NumberLiteral)
			r, rok := v.Right.(*ast.NumberLiteral)
			if lok && rok && l.Value != nil && r.Value != nil && r.Value.Sign() != 0 {
				q := new(big.Rat).Quo(l.Value, r.Value)
				return !q.IsInt()
			}
		}
	}
	return false
}

// promoteNumericRootConstant places base^(p/q), for an exact positive rational base, in the
// CONSTANT field rather than the algebraic-function tower (Ferratica-ugo5).
//
// It canonicalises on the root family: one algebraic constant c with c^q = base, reused across
// every exponent over the same base and root degree, so 2^(1/3) and 2^(2/3) share a single cubic
// relation instead of becoming independent adjunctions.
//
// Returns ok=false to DECLINE, leaving the caller's existing behaviour untouched. It declines
// whenever the promotion cannot be justified rather than forcing it, which keeps this strictly
// additive to the paths that already work.
func (fb *FieldBuilder) promoteNumericRootConstant(base *big.Rat, p, q int) (*RationalFunc, bool, error) {
	if q < 2 || p < 1 || base == nil || base.Sign() <= 0 {
		return nil, false, nil
	}

	// Reuse an existing constant for this exact (base, q) family if one is already adjoined.
	constVar, found := fb.findNumericRootConstant(base, q)

	if !found {
		// IRREDUCIBILITY GUARD. AddAlgebraicConstant expects a minimal polynomial, and x^q - base
		// is not always one: 4^(1/4) gives x^4 - 4 = (x^2-2)(x^2+2), whose root is really sqrt(2),
		// of degree 2. Adjoining it as a degree-4 "minimal polynomial" would record a false
		// degree. The tower path has the same latent issue -- it detects a complete q-th power but
		// not a partial drop in algebraic degree -- so rather than promote a reducible binomial
		// into exact constant-field arithmetic, decline and let the existing path handle it.
		guard := NewPolyOverFieldMonomial("g", NewRationalOne(), q).
			Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Neg(base))))
		irreducible, err := isIrreducibleOverQ(guard)
		if err != nil || !irreducible {
			return nil, false, nil
		}

		constVar = fb.NextVarName("c")
		for constVar == fb.baseVar || fb.Field.Contains(constVar) ||
			fb.Field.GetAlgebraicConstant(constVar) != nil {
			constVar = fb.NextVarName("c")
		}
		cPoly := NewPolyVar(constVar)
		minPoly := polyMVPow(cPoly, q).Sub(NewPolyConst(base))
		if err := fb.Field.AddAlgebraicConstant(minPoly, constVar, 0); err != nil {
			return nil, false, fmt.Errorf("ugo5: failed to add %d-th root algebraic constant: %w", q, err)
		}
		// "pow" renders ArgStr verbatim (FormatWithSubstitution), so the constant prints as
		// 2^(1/3); the former FuncName "root" printed root(2^(1/3)), which no route or verifier
		// can re-read (Ferratica-nsczg).
		fb.VarToExpr[constVar] = ExtensionInfo{
			FuncName: "pow",
			ArgStr:   fmt.Sprintf("%s^(1/%d)", base.RatString(), q),
		}
	}

	// c^p, reduced by c^q = base so the returned element stays in the power basis: writing
	// p = a*q + r gives c^p = base^a * c^r.
	a, r := p/q, p%q
	coeff := new(big.Rat).SetInt64(1)
	for i := 0; i < a; i++ {
		coeff.Mul(coeff, base)
	}
	num := NewPolyConst(coeff)
	if r > 0 {
		num = num.Mul(polyMVPow(NewPolyVar(constVar), r))
	}
	return NewRationalFunc(num, polyOne), true, nil
}

// findNumericRootConstant looks for an already-adjoined algebraic constant c with c^q = base,
// i.e. one whose minimal polynomial is exactly x^q - base.
//
// This is the lookup tryExpressRootViaExistingSimpleRadical cannot perform: that function searches
// Field.Extensions for tower generators, and a promoted numeric radical lives in
// ConstField.AlgebraicConstants instead.
func (fb *FieldBuilder) findNumericRootConstant(base *big.Rat, q int) (string, bool) {
	if fb.Field == nil || fb.Field.ConstField == nil || base == nil {
		return "", false
	}
	want := new(big.Rat).Neg(base)
	for _, ac := range fb.Field.ConstField.AlgebraicConstants {
		if ac == nil || ac.MinimalPoly == nil {
			continue
		}
		mp := ac.MinimalPoly
		if mp.Var == "" || mp.Head == nil {
			continue
		}
		// Require exactly x^q + (-base): leading term x^q, one constant term, nothing between.
		if mp.Head.Exp != q || mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() {
			continue
		}
		next := mp.Head.Next
		if next == nil || next.Exp != 0 || next.Next != nil {
			continue
		}
		cst := next.Coeff
		if cst == nil || !cst.IsConstant() || cst.Const == nil {
			continue
		}
		if cst.Const.Cmp(want) == 0 {
			return mp.Var, true
		}
	}
	return "", false
}

// radicandIsLinearRationalCurve reports whether f is linear in the base variable with coefficients
// that mention no field variable, so that w^q = f is a RATIONAL curve: x = (w^q - c0)/c1 gives
// K(x,w) = K(w), genus 0.
//
// Genus 0 is Trager Ch.5 §5.3's stated precondition for the gcd-based log-argument construction
// (printed p.277), which is why buildRationalPower canonicalises the generator only here.
// Parameters in the coefficients are fine and are the point -- a+b*x is the family this serves;
// what must be excluded is a coefficient depending on the integration variable or on a generator
// of the extension tower, since neither gives the parameterization above.
func (fb *FieldBuilder) radicandIsLinearRationalCurve(f *RationalFunc) bool {
	if fb == nil || fb.Field == nil || f == nil || f.IsZero() {
		return false
	}
	baseVar := fb.Field.BaseVar
	if baseVar == "" {
		return false
	}
	if f.Den == nil || f.Den.Degree() != 0 {
		return false // a non-constant denominator is not the linear model above
	}
	poly := PolyMVToPolyOverField(f.Num, baseVar)
	if poly == nil || poly.Degree() != 1 {
		return false
	}
	// No coefficient may mention the base variable again or any extension generator.
	forbidden := map[string]bool{baseVar: true}
	for _, ext := range fb.Field.Extensions {
		if ext != nil && ext.Var != "" {
			forbidden[ext.Var] = true
		}
	}
	coeffClean := func(r *RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		vars := map[string]struct{}{}
		collectVarsFromRationalFunc(r, vars)
		for v := range vars {
			if forbidden[v] {
				return false
			}
		}
		return true
	}
	if !coeffClean(poly.Const) {
		return false
	}
	for t := poly.Head; t != nil; t = t.Next {
		if !coeffClean(t.Coeff) {
			return false
		}
	}
	return true
}

// radicandIsRationalCubicCurve reports whether f is a polynomial of degree exactly 3 in the base
// variable with RATIONAL-NUMBER coefficients, so that w^3 = f is a genus-1 cubic-radical curve
// (Ferratica-c557, algebraic/multi_place_generators.go).
//
// buildRationalPower uses it to extend the base-root canonicalisation above (Ferratica-i8ck)
// from a linear radicand to this one. For p = 2 the default adjoins y^3 = f^2: a radicand of degree
// 6 with no Weierstrass model, on which the residue-lattice construction cannot run, and on which
// the classical log-term construction fails with an UNTYPED error, so the lattice pipeline is never
// reached (for int dx/((1+2x^3)(1+x^3)^(2/3)) the error is "reduceRatModPoly: denominator not
// invertible mod x"). With gcd(2, 3) = 1 the fields K(x)(f^(1/3)) and K(x)(f^(2/3)) are the same
// (w = y^2/f), so this changes the generator, not the mathematics. Coefficients that are not
// rational numbers (parameters, generators of the tower) are excluded exactly as in the linear case.
func (fb *FieldBuilder) radicandIsRationalCubicCurve(f *RationalFunc) bool {
	if fb == nil || fb.Field == nil || f == nil || f.IsZero() {
		return false
	}
	baseVar := fb.Field.BaseVar
	if baseVar == "" || f.Den == nil || f.Den.Degree() != 0 {
		return false
	}
	poly := PolyMVToPolyOverField(f.Num, baseVar)
	if poly == nil || poly.Degree() != 3 {
		return false
	}
	isRat := func(r *RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		_, ok := rationalFuncAsRat(r)
		return ok
	}
	if !isRat(poly.Const) {
		return false
	}
	for t := poly.Head; t != nil; t = t.Next {
		if !isRat(t.Coeff) {
			return false
		}
	}
	return true
}

// isIntegerLiteralExponent reports whether expr is a numeric constant with an integer value
// (2, -3, 4/2), i.e. an exponent the generic integer-power branch of buildBinary handles.
func isIntegerLiteralExponent(expr ast.Expr) bool {
	q, ok := evalNumericRationalConstant(expr)
	return ok && q != nil && q.IsInt()
}
