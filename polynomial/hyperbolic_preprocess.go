package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// HyperbolicFunction represents a hyperbolic function type.
type HyperbolicFunction int

const (
	HypSinh HyperbolicFunction = iota
	HypCosh
	HypTanh
	HypCoth
	HypSech
	HypCsch
)

// String returns the name of the hyperbolic function.
func (hf HyperbolicFunction) String() string {
	switch hf {
	case HypSinh:
		return "sinh"
	case HypCosh:
		return "cosh"
	case HypTanh:
		return "tanh"
	case HypCoth:
		return "coth"
	case HypSech:
		return "sech"
	case HypCsch:
		return "csch"
	default:
		return "unknown"
	}
}

// parseHyperbolicVarString parses a variable string like "sinh(x)" into
// a HyperbolicFunction and its argument. Returns (func, arg, true) if successful.
func parseHyperbolicVarString(v string) (HyperbolicFunction, string, bool) {
	if len(v) < 6 || v[len(v)-1] != ')' {
		return 0, "", false
	}

	idx := strings.Index(v, "(")
	if idx == -1 {
		return 0, "", false
	}

	funcName := v[:idx]
	arg := v[idx+1 : len(v)-1]

	switch funcName {
	case "sinh":
		return HypSinh, arg, true
	case "cosh":
		return HypCosh, arg, true
	case "tanh":
		return HypTanh, arg, true
	case "coth":
		return HypCoth, arg, true
	case "sech":
		return HypSech, arg, true
	case "csch":
		return HypCsch, arg, true
	}
	return 0, "", false
}

// hasHyperbolicFunctions checks if any hyperbolic functions appear in the expression.
func hasHyperbolicFunctions(fNum, fDen *PolyOverField) bool {
	hypFuncs := make(map[HyperbolicFunction]string)
	collectHyperbolicVarsDeep(fNum, hypFuncs)
	collectHyperbolicVarsDeep(fDen, hypFuncs)
	return len(hypFuncs) > 0
}

// collectHyperbolicVarsDeep traverses a PolyOverField and collects all hyperbolic function variables.
func collectHyperbolicVarsDeep(p *PolyOverField, acc map[HyperbolicFunction]string) {
	if p == nil {
		return
	}

	// Check main variable
	if p.Var != "" {
		if hf, arg, ok := parseHyperbolicVarString(p.Var); ok {
			acc[hf] = arg
		}
	}

	// Check constant coefficient (RationalFunc)
	if p.Const != nil {
		collectHyperbolicVarsFromRF(p.Const, acc)
	}

	// Check term coefficients
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			collectHyperbolicVarsFromRF(term.Coeff, acc)
		}
	}
}

// collectHyperbolicVarsFromRF traverses a RationalFunc and collects hyperbolic function variables.
func collectHyperbolicVarsFromRF(r *RationalFunc, acc map[HyperbolicFunction]string) {
	if r == nil {
		return
	}
	collectHyperbolicVarsFromPolyMV(r.Num, acc)
	collectHyperbolicVarsFromPolyMV(r.Den, acc)
}

// collectHyperbolicVarsFromPolyMV traverses a PolyMV and collects hyperbolic function variables.
func collectHyperbolicVarsFromPolyMV(p *PolyMV, acc map[HyperbolicFunction]string) {
	if p == nil {
		return
	}

	// Check main variable
	if p.Var != "" {
		if hf, arg, ok := parseHyperbolicVarString(p.Var); ok {
			acc[hf] = arg
		}
	}

	// Recurse into coefficient polynomials (PolyMV is a recursive multivariate representation).
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			collectHyperbolicVarsFromPolyMV(term.Coeff, acc)
		}
	}
}

// parseAffineArg parses an argument string to extract the affine form a*x + b.
// Returns (a, b, true) if the argument is of the form a*baseVar + b with a, b ∈ ℚ.
// For simple "x", returns (1, 0, true).
func parseAffineArg(arg, baseVar string) (*big.Rat, *big.Rat, bool) {
	arg = strings.TrimSpace(arg)

	// Simple case: just the variable
	if arg == baseVar {
		return big.NewRat(1, 1), big.NewRat(0, 1), true
	}

	// Try to parse a*x form (e.g., "3*x", "2x", "-x")
	// First, check for multiplication: "a*x"
	if idx := strings.Index(arg, "*"+baseVar); idx > 0 {
		coeffStr := strings.TrimSpace(arg[:idx])
		// Check if there's more after the variable
		suffix := arg[idx+1+len(baseVar):]
		if suffix != "" {
			return nil, nil, false
		}
		rat := new(big.Rat)
		if _, ok := rat.SetString(coeffStr); ok {
			return rat, big.NewRat(0, 1), true
		}
	}

	// Try "-x" case
	if arg == "-"+baseVar {
		return big.NewRat(-1, 1), big.NewRat(0, 1), true
	}

	// Try "a*x" where a is integer without explicit *
	// e.g., "3x" -> parse "3" as coefficient
	if idx := strings.Index(arg, baseVar); idx > 0 {
		coeffStr := strings.TrimSpace(arg[:idx])
		suffix := arg[idx+len(baseVar):]
		if suffix == "" {
			rat := new(big.Rat)
			if _, ok := rat.SetString(coeffStr); ok {
				return rat, big.NewRat(0, 1), true
			}
		}
	}

	return nil, nil, false
}

// ratGCDForHyp computes the GCD of two rational numbers (big.Rat, not RationalFunc).
// gcd(a/b, c/d) = gcd(a*d, c*b) / (b*d)
func ratGCDForHyp(r1, r2 *big.Rat) *big.Rat {
	a := r1.Num()
	b := r1.Denom()
	c := r2.Num()
	d := r2.Denom()

	ad := new(big.Int).Mul(a, d)
	cb := new(big.Int).Mul(c, b)
	numGCD := new(big.Int).GCD(nil, nil, ad, cb)
	bd := new(big.Int).Mul(b, d)

	result := new(big.Rat).SetFrac(numGCD, bd)
	if result.Sign() < 0 {
		result.Neg(result)
	}
	return result
}

// normalizeHyperbolicArgs finds a common exponential generator for multiple affine arguments.
// For args like [x, 2*x, 3*x], returns generator g and powers map {x: 1, 2*x: 2, 3*x: 3}.
func normalizeHyperbolicArgs(args []string, baseVar string) (string, *big.Rat, map[string]int, error) {
	if len(args) == 0 {
		return "", nil, nil, fmt.Errorf("no arguments to normalize")
	}

	type affineArg struct {
		original string
		a        *big.Rat
		b        *big.Rat
	}

	parsed := make([]affineArg, 0, len(args))
	for _, arg := range args {
		a, b, ok := parseAffineArg(arg, baseVar)
		if !ok {
			return "", nil, nil, fmt.Errorf("argument %q is not affine-linear in %s", arg, baseVar)
		}
		parsed = append(parsed, affineArg{original: arg, a: a, b: b})
	}

	// For now, require all constant terms to be zero (pure a*x)
	for _, p := range parsed {
		if p.b.Sign() != 0 {
			return "", nil, nil, fmt.Errorf("non-zero constant term in %q not yet supported", p.original)
		}
	}

	// Find GCD of all coefficients
	g := parsed[0].a
	for i := 1; i < len(parsed); i++ {
		g = ratGCDForHyp(g, parsed[i].a)
	}

	// Build powers map: for each original arg with coeff a, power = a/g
	powers := make(map[string]int)
	for _, p := range parsed {
		quotient := new(big.Rat).Quo(p.a, g)
		if !quotient.IsInt() {
			return "", nil, nil, fmt.Errorf("coefficient ratio is not integer for %q", p.original)
		}
		powers[p.original] = int(quotient.Num().Int64())
	}

	return baseVar, g, powers, nil
}

// cloneDifferentialField creates a shallow copy of a DifferentialField.
func cloneDifferentialField(f *DifferentialField) *DifferentialField {
	newField := NewDifferentialField(f.BaseVar)
	newField.CanonicalConstantArithmetic = f.CanonicalConstantArithmetic
	carryRequestContext(newField, f)
	if f.ConstField != nil {
		newField.ConstField = f.ConstField
	}
	if f.DerivOp != nil && f.DerivOp.VarDeriv != nil {
		for v, d := range f.DerivOp.VarDeriv {
			newField.DerivOp.VarDeriv[v] = d
		}
	}
	if f.DerivOp != nil && f.DerivOp.ConstantVars != nil {
		newField.DerivOp.ConstantVars = make(map[string]bool, len(f.DerivOp.ConstantVars))
		for k, v := range f.DerivOp.ConstantVars {
			newField.DerivOp.ConstantVars[k] = v
		}
	}
	for _, ext := range f.Extensions {
		newField.Extensions = append(newField.Extensions, ext)
		newField.DerivOp.VarDeriv[ext.Var] = ext.Deriv
	}
	return newField
}

// carryRequestContext copies from src to dst what a field holds about the request it serves and
// about how it was built, none of it part of the field's mathematics. A field that replaces src for
// the same integrand carries all of it: a copy (cloneDifferentialField), and the field the
// hyperbolic rewrite builds (rebuildHyperbolicField, Ferratica-ouwe9). TopLevelRequest and
// secondPresentation are not copied, by their own rules (field.go).
func carryRequestContext(dst, src *DifferentialField) {
	dst.AdjoinDependentPrimitivesForZeroTest = src.AdjoinDependentPrimitivesForZeroTest
	dst.routeWork = src.routeWork           // same request (Ferratica-vas6)
	dst.steps = src.steps                   // same derivation run (Ferratica-6ebwt)
	dst.faithful = src.faithful             // same derivation run (Ferratica-l49qj)
	dst.radicalReading = src.radicalReading // same reading of the input (Ferratica-6nbz4)
	dst.FreeParameters = src.FreeParameters // same declared parameters (Ferratica-jxnaf)
}

func pickHyperbolicExpVar(field *DifferentialField, preferred string) string {
	if field == nil || !field.Contains(preferred) {
		return preferred
	}
	for i := 1; ; i++ {
		candidate := fmt.Sprintf("%s%d", preferred, i)
		if !field.Contains(candidate) {
			return candidate
		}
	}
}

// fieldWithOwnExtensions returns a copy of f that shares no extension and no derivation table with
// it, so that rewriting the copy leaves f, and every clone that shares f's extensions, as they were.
// The copy takes f's place for the rest of the same Integrate call, so it keeps every other field
// of f, TopLevelRequest included, as the rewrite in place did.
func fieldWithOwnExtensions(f *DifferentialField) *DifferentialField {
	own := *f
	own.DerivOp = f.DerivOp.Clone()
	own.Extensions = make([]*Extension, len(f.Extensions))
	for i, ext := range f.Extensions {
		if ext != nil {
			e := *ext
			own.Extensions[i] = &e
		}
	}
	return &own
}

// rewriteHyperbolicFieldInPlace substitutes subs (placeholder -> its expression in the exp
// generator) into the definition of every extension of field and recomputes the derivation. The
// caller passes a field it owns (fieldWithOwnExtensions, rebuildHyperbolicField): every extension is
// modified, and after an error the field is not a field and must be dropped. It returns the
// generators whose definition it changed, for the caller to certify the tower again
// (certifyRewrittenTower): correct derivatives do not make the generators independent.
//
// It fails with a hyperbolicRewriteRefusal when the substitution cannot make the tower consistent
// (Ferratica-ouwe9):
//
//   - A rewritten definition would depend on a generator above it. The exp generator reused from the
//     field can lie above the generator being rewritten: with t = exp(x) above y^2 = x^3 + cosh(x),
//     the substitution used to leave y^2 = x^3 + (t^2+1)/(2*t) with D(y) = 3*x^2/(2*y), computed
//     before t had a derivative. The placeholder's name was gone and its derivation was not, and the
//     derivative of exp(x)*cosh(x)*sqrt(x^3+cosh(x)) was proved non-elementary there.
//   - A generator whose derivative is stored, not recomputed here (the special functions), has an
//     operand over a placeholder or over a generator whose derivative this rewrite corrects. Its
//     stored derivative holds the factor D(operand), computed while the placeholder was a constant:
//     s = FresnelS(cosh(x)) kept D(s) = 0, and x*cosh(x)*FresnelS(cosh(x)) was answered as if s
//     were a constant, verified.
func rewriteHyperbolicFieldInPlace(field *DifferentialField, subs map[string]*RationalFunc) (map[string]bool, error) {
	if field == nil {
		return nil, fmt.Errorf("rewriteHyperbolicFieldInPlace: nil field")
	}
	if field.DerivOp == nil {
		field.DerivOp = &DiffOperator{VarDeriv: make(map[string]*RationalFunc)}
	}
	if field.DerivOp.VarDeriv == nil {
		field.DerivOp.VarDeriv = make(map[string]*RationalFunc)
	}

	baseVar := field.BaseVar
	baseDeriv := field.DerivOp.VarDeriv[baseVar]
	if baseDeriv == nil {
		baseDeriv = rationalOne
	}

	extVars := make(map[string]bool, len(field.Extensions)+1)
	extVars[baseVar] = true
	generators := make(map[string]bool, len(field.Extensions))
	for _, ext := range field.Extensions {
		if ext != nil && ext.Var != "" {
			extVars[ext.Var] = true
			generators[ext.Var] = true
		}
	}

	newVarDeriv := make(map[string]*RationalFunc, len(field.DerivOp.VarDeriv))
	newVarDeriv[baseVar] = baseDeriv
	for v, d := range field.DerivOp.VarDeriv {
		if !extVars[v] {
			newVarDeriv[v] = d
		}
	}
	field.DerivOp.VarDeriv = newVarDeriv

	// below holds the generators already rewritten. corrected holds those whose derivative was
	// computed with a placeholder as a constant and is recomputed here.
	below := make(map[string]bool, len(field.Extensions))
	corrected := make(map[string]bool)
	overPlaceholder := func(vars map[string]bool) bool {
		for v := range vars {
			if subs[v] != nil || corrected[v] {
				return true
			}
		}
		return false
	}
	// aboveInTower returns a generator at or above ext that the rewritten definition mentions.
	aboveInTower := func(ext *Extension) string {
		vars := map[string]bool{}
		addPolyOverFieldVariables(ext.MinimalPoly, vars)
		if ext.Operand != nil {
			addRationalFuncVariables(ext.Operand, vars)
		}
		var names []string
		for v := range vars {
			if generators[v] && v != ext.Var && !below[v] {
				names = append(names, v)
			}
		}
		sort.Strings(names)
		if len(names) == 0 {
			return ""
		}
		return names[0]
	}

	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		// The definition the derivative is computed from: the minimal polynomial and the operand.
		defining := map[string]bool{}
		addPolyOverFieldVariables(ext.MinimalPoly, defining)
		if ext.Operand != nil {
			addRationalFuncVariables(ext.Operand, defining)
		}
		stale := overPlaceholder(defining)

		recomputed := false
		switch ext.Type {
		case ExtensionExp:
			if ext.Operand != nil {
				recomputed = true
				ext.Operand = substituteHyperbolicInRF(ext.Operand, subs)
				Df := field.DerivOp.DerivRationalFunc(ext.Operand)
				tPoly := NewPolyVar(ext.Var)
				ext.Deriv = Df.Mul(NewRationalFunc(tPoly, polyOne))
			} else if ext.Deriv != nil {
				ext.Deriv = substituteHyperbolicInRF(ext.Deriv, subs)
			}
		case ExtensionLog:
			if ext.Operand != nil {
				recomputed = true
				ext.Operand = substituteHyperbolicInRF(ext.Operand, subs)
				Df := field.DerivOp.DerivRationalFunc(ext.Operand)
				ext.Deriv = Df.Div(ext.Operand)
			} else if ext.Deriv != nil {
				ext.Deriv = substituteHyperbolicInRF(ext.Deriv, subs)
			}
		case ExtensionTan:
			if ext.Operand != nil {
				recomputed = true
				ext.Operand = substituteHyperbolicInRF(ext.Operand, subs)
				Df := field.DerivOp.DerivRationalFunc(ext.Operand)
				tPoly := NewPolyVar(ext.Var)
				tSquared := tPoly.Mul(tPoly)
				onePlusTSquared := tSquared.Add(polyOne)
				ext.Deriv = NewRationalFunc(onePlusTSquared, polyOne).Mul(Df)
			} else if ext.Deriv != nil {
				ext.Deriv = substituteHyperbolicInRF(ext.Deriv, subs)
			}
		case ExtensionAlgebraic:
			if ext.MinimalPoly == nil {
				return nil, fmt.Errorf("rewriteHyperbolicFieldInPlace: algebraic extension %s missing minimal polynomial", ext.Var)
			}
			recomputed = true
			ext.MinimalPoly = substituteHyperbolicInPOF(ext.MinimalPoly, subs, "")
			deriv, err := computeAlgebraicDeriv(ext.MinimalPoly, ext.Var, field.DerivOp)
			if err != nil {
				return nil, fmt.Errorf("rewriteHyperbolicFieldInPlace: algebraic derivation failed: %w", err)
			}
			ext.Deriv = deriv
		default:
			// The special functions (erf, Ei, FresnelS, ...) and any generator this rewrite does not
			// know: the derivative is the builder's, with hyperbolic symbols written out in it.
			if ext.Operand != nil {
				ext.Operand = substituteHyperbolicInRF(ext.Operand, subs)
			}
			if ext.MinimalPoly != nil {
				ext.MinimalPoly = substituteHyperbolicInPOF(ext.MinimalPoly, subs, "")
			}
			if ext.Deriv != nil {
				ext.Deriv = substituteHyperbolicInRF(ext.Deriv, subs)
			}
		}

		if stale {
			if !recomputed {
				return nil, refuseHyperbolicRewrite(ext.Var, refusalStoredDerivative,
					"its derivative was computed with a hyperbolic placeholder in its operand as a constant, and is not recomputed here")
			}
			if above := aboveInTower(ext); above != "" {
				return nil, refuseHyperbolicRewrite(ext.Var, refusalGeneratorAbove,
					"its rewritten definition depends on %s, which is not below it in the tower", above)
			}
			corrected[ext.Var] = true
		}
		below[ext.Var] = true

		if ext.Deriv != nil {
			field.DerivOp.VarDeriv[ext.Var] = ext.Deriv
		}
	}

	return corrected, nil
}

// rebuildHyperbolicField returns a new field with expVar = exp(expOperand) below every generator of
// field, which it copies. The caller rewrites the copies (rewriteHyperbolicFieldInPlace).
func rebuildHyperbolicField(field *DifferentialField, expVar string, expOperand *RationalFunc) *DifferentialField {
	newField := NewDifferentialField(field.BaseVar)
	// The policy flag travels with the constants, as in GetSubField and cloneDifferentialField: a
	// radical promoted to a constant is about to go through Trager's residue machinery, and without
	// the flag the resultant over E = exp(x) printed sqrt(b^2-c^2)^2 unreduced.
	newField.CanonicalConstantArithmetic = field.CanonicalConstantArithmetic
	// The rewritten field serves the same request, and the same integrand once every placeholder is
	// written through E (cosh(u) = (E + 1/E)/2 is an identity; Integrate declines in a field where
	// one is left, hyperbolicPlaceholderDecline). Without the request's context a proof that needs
	// the declared parameters declined (sinh(x)^(3/2)/x^3), the algebraic core was not memoized
	// between the exact core and the second pass, and a steps-mode run lost its recorder
	// (Ferratica-ouwe9). With it the proof routes run here, so the tower must be a
	// certified tower before it is returned: the caller tests every rewritten generator again
	// (certifyRewrittenTower). Two tangents made dependent by the rewrite and kept as two
	// monomials were enough to prove an exact derivative non-elementary.
	carryRequestContext(newField, field)
	if field.ConstField != nil {
		newField.ConstField = field.ConstField
	}
	if field.DerivOp != nil && field.DerivOp.ConstantVars != nil {
		newField.DerivOp.ConstantVars = make(map[string]bool, len(field.DerivOp.ConstantVars))
		for k, v := range field.DerivOp.ConstantVars {
			newField.DerivOp.ConstantVars[k] = v
		}
	}

	copyNonExtensionDerivs(newField, field)

	newField.Extensions = append(newField.Extensions, &Extension{
		Var:     expVar,
		Type:    ExtensionExp,
		Operand: expOperand,
	})

	for _, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		own := *ext
		newField.Extensions = append(newField.Extensions, &own)
	}
	return newField
}

func copyNonExtensionDerivs(dst, src *DifferentialField) {
	if dst == nil || src == nil || src.DerivOp == nil || src.DerivOp.VarDeriv == nil {
		return
	}
	extVars := make(map[string]bool, len(src.Extensions)+1)
	extVars[src.BaseVar] = true
	for _, ext := range src.Extensions {
		if ext != nil && ext.Var != "" {
			extVars[ext.Var] = true
		}
	}
	for v, d := range src.DerivOp.VarDeriv {
		if !extVars[v] {
			dst.DerivOp.VarDeriv[v] = d
		}
	}
}

func computeAlgebraicDeriv(minimalPoly *PolyOverField, varName string, D *DiffOperator) (*RationalFunc, error) {
	if minimalPoly == nil || minimalPoly.IsZero() {
		return nil, fmt.Errorf("computeAlgebraicDeriv: minimal polynomial is nil or zero")
	}
	My, err := minimalPoly.Differentiate()
	if err != nil {
		return nil, fmt.Errorf("computeAlgebraicDeriv: failed to compute derivative: %w", err)
	}
	Mx := NewPolyOverFieldZero()
	if minimalPoly.Const != nil {
		dConst := D.DerivRationalFunc(minimalPoly.Const)
		Mx = Mx.Add(NewPolyOverFieldConst(dConst))
	}
	for t := minimalPoly.Head; t != nil; t = t.Next {
		dCoeff := D.DerivRationalFunc(t.Coeff)
		term := NewPolyOverFieldMonomial(varName, dCoeff, t.Exp)
		Mx = Mx.Add(term)
	}
	negMx := Mx.Neg()
	// negMx and My are derivatives of minimal-polynomial coefficients and may carry
	// non-constant denominators; clear them rather than panicking via ToPolyMV.
	return rationalFuncFromPolyOverFieldRatio(negMx, My), nil
}

// expOperandScale extracts the coefficient c from an exp extension operand c*x.
// Returns (c, true) when the operand is a scaled base variable, otherwise false.
func expOperandScale(ext *Extension, baseVar string) (*big.Rat, bool) {
	if ext == nil || ext.Operand == nil || baseVar == "" {
		return nil, false
	}
	operandPOF := RationalFuncToPolyOverField(ext.Operand, baseVar)
	varName, coeff, ok := isScaledSingleVar(operandPOF)
	if !ok || varName != baseVar {
		return nil, false
	}
	coeffRat, ok := rationalFuncAsRat(coeff.Simplify())
	if !ok || coeffRat == nil {
		return nil, false
	}
	return coeffRat, true
}

// findReusableHyperbolicExp finds an existing exp extension exp(c*x) such that g/c is a
// positive integer. It returns the exp variable and the integer scale factor.
func findReusableHyperbolicExp(field *DifferentialField, g *big.Rat) (string, int, bool) {
	if field == nil || g == nil || g.Sign() == 0 {
		return "", 0, false
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionExp {
			continue
		}
		coeff, ok := expOperandScale(ext, field.BaseVar)
		if !ok || coeff.Sign() == 0 {
			continue
		}
		ratio := new(big.Rat).Quo(g, coeff)
		absRatio := new(big.Rat).Abs(ratio)
		if !absRatio.IsInt() {
			continue
		}
		if !absRatio.Num().IsInt64() {
			continue
		}
		scale64 := ratio.Num().Int64()
		if int64(int(scale64)) != scale64 {
			continue
		}
		return ext.Var, int(scale64), true
	}
	return "", 0, false
}

// RewriteHyperbolicToExponential rewrites hyperbolic functions in the integrand
// as rational functions in exp(g*x) (or a compatible power of an existing exp generator),
// where g is the common generator.
// Returns the rewritten numerator, denominator, and updated field.
func RewriteHyperbolicToExponential(fNum, fDen *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField, *DifferentialField, error) {
	// 1. Collect every hyperbolic placeholder of the integrand, by name. A call of the same function
	// at two arguments is two symbols: keyed by function alone, cosh(x)*cosh(2*x) lost one of them,
	// which then stayed a constant in the rewritten integrand. A call whose argument is free of the
	// base variable, cosh(a), is a constant and stays as it is.
	vars := map[string]bool{}
	addPolyOverFieldVariables(fNum, vars)
	addPolyOverFieldVariables(fDen, vars)
	names := hyperbolicPlaceholdersAmong(vars, field)
	if len(names) == 0 {
		return fNum, fDen, field, nil
	}

	// 2. Extract unique arguments
	type placeholder struct {
		function HyperbolicFunction
		arg      string
	}
	placeholders := make(map[string]placeholder, len(names))
	argSet := make(map[string]bool)
	var args []string
	for _, name := range names {
		function, arg, _ := parseHyperbolicVarString(name)
		placeholders[name] = placeholder{function: function, arg: arg}
		if !argSet[arg] {
			argSet[arg] = true
			args = append(args, arg)
		}
	}

	// 3. Normalize arguments to find common generator
	_, g, powers, err := normalizeHyperbolicArgs(args, field.BaseVar)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to normalize hyperbolic arguments: %w", err)
	}

	// 4. Create or reuse exponential extension for exp(g*x)
	expVar := "E"
	expVarScale := 1
	reuseExisting := false
	if reuseVar, scale, ok := findReusableHyperbolicExp(field, g); ok {
		expVar = reuseVar
		expVarScale = scale
		reuseExisting = true
	} else {
		expVar = pickHyperbolicExpVar(field, expVar)
	}

	// 5. Build substitution map: "sinh(arg)" -> RationalFunc in E
	subs := make(map[string]*RationalFunc, len(names))
	for _, name := range names {
		p := placeholders[name]
		subs[name] = hyperbolicToExpWithPower(p.function, expVar, powers[p.arg]*expVarScale)
	}

	// The field is rewritten on a copy of its own. Rewriting the caller's field also rewrote every
	// clone of it, which shares its extensions (cloneDifferentialField), and a rewrite that fails
	// midway must leave nothing behind (Ferratica-ouwe9).
	var newField *DifferentialField
	if reuseExisting {
		newField = fieldWithOwnExtensions(field)
	} else {
		gConst := NewRationalConst(g)
		xPoly := NewPolyVar(field.BaseVar)
		operand := NewRationalFunc(xPoly, polyOne).Mul(gConst)
		newField = rebuildHyperbolicField(field, expVar, operand)
	}
	corrected, err := rewriteHyperbolicFieldInPlace(newField, subs)
	if err != nil {
		return nil, nil, nil, err
	}
	// The tower is certified again from the lowest generator this rewrite added or changed: the exp
	// generator a rebuild puts at the bottom, or the lowest generator with a corrected definition
	// above a reused one (hyperbolic_rewrite_certificate.go).
	lowestChanged := len(newField.Extensions)
	if !reuseExisting {
		lowestChanged = 0
	}
	for i, ext := range newField.Extensions {
		if ext != nil && corrected[ext.Var] && i < lowestChanged {
			lowestChanged = i
		}
	}
	if err := certifyRewrittenTower(newField, lowestChanged, corrected); err != nil {
		return nil, nil, nil, err
	}

	// 6. Apply substitutions on the full rational function.
	rf, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to convert to rational function: %w", err)
	}
	rf = substituteHyperbolicInRF(rf, subs)

	topVar := newField.GetTopVariable()
	newNum := convertPolyMVToPolyOverField(rf.Num, topVar)
	newDen := convertPolyMVToPolyOverField(rf.Den, topVar)

	// If expVar is the top variable, normalize powers for cleaner output.
	if topVar == expVar {
		newNum = flattenPolyOverField(newNum, expVar)
		newDen = flattenPolyOverField(newDen, expVar)
	}

	return newNum, newDen, newField, nil
}

// hyperbolicToExpWithPower returns the exponential identity for a hyperbolic function
// when E = exp(g*x) and we need exp(n*g*x) = E^n.
func hyperbolicToExpWithPower(hf HyperbolicFunction, expVar string, power int) *RationalFunc {
	if power < 0 {
		posIdentity := hyperbolicToExpWithPower(hf, expVar, -power)
		switch hf {
		case HypSinh, HypTanh, HypCoth, HypCsch:
			return posIdentity.Neg()
		case HypCosh, HypSech:
			return posIdentity
		}
	}
	E := NewPolyVar(expVar)

	// E^n and E^(2n)
	En := polyMVPow(E, power)
	E2n := polyMVPow(E, 2*power)

	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	switch hf {
	case HypSinh:
		// sinh(u) = (E^(2n) - 1)/(2*E^n)
		num := E2n.Sub(one)
		den := two.Mul(En)
		return NewRationalFunc(num, den)

	case HypCosh:
		// cosh(u) = (E^(2n) + 1)/(2*E^n)
		num := E2n.Add(one)
		den := two.Mul(En)
		return NewRationalFunc(num, den)

	case HypTanh:
		// tanh(u) = (E^(2n) - 1)/(E^(2n) + 1)
		num := E2n.Sub(one)
		den := E2n.Add(one)
		return NewRationalFunc(num, den)

	case HypCoth:
		// coth(u) = (E^(2n) + 1)/(E^(2n) - 1)
		num := E2n.Add(one)
		den := E2n.Sub(one)
		return NewRationalFunc(num, den)

	case HypSech:
		// sech(u) = 2*E^n/(E^(2n) + 1)
		num := two.Mul(En)
		den := E2n.Add(one)
		return NewRationalFunc(num, den)

	case HypCsch:
		// csch(u) = 2*E^n/(E^(2n) - 1)
		num := two.Mul(En)
		den := E2n.Sub(one)
		return NewRationalFunc(num, den)
	}

	return rationalOne // fallback
}

// substituteHyperbolicInPOF replaces hyperbolic function variables with their exponential forms.
func substituteHyperbolicInPOF(p *PolyOverField, subs map[string]*RationalFunc, expVar string) *PolyOverField {
	if p == nil {
		return nil
	}

	// Case 1: Main variable needs substitution (p.Var is "sinh(x)")
	if subRF, ok := subs[p.Var]; ok {
		result := &PolyOverField{}

		// Add constant term
		if p.Const != nil && !p.Const.IsZero() {
			result = NewPolyOverFieldConst(substituteHyperbolicInRF(p.Const, subs))
		}

		// Add terms: each term has p.Var^exp * coeff
		for term := p.Head; term != nil; term = term.Next {
			if term.Coeff == nil || term.Coeff.IsZero() {
				continue
			}
			powRF := rationalFuncPow(subRF, term.Exp)
			coeffRF := substituteHyperbolicInRF(term.Coeff, subs)
			termRF := powRF.Mul(coeffRF)
			termPOF := NewPolyOverFieldConst(termRF)
			result = result.Add(termPOF)
		}

		if result.IsZero() {
			return NewPolyOverFieldZero()
		}
		return result
	}

	// Case 2: This is a constant PolyOverField (p.Var == "") - substitution happens in p.Const
	if p.Var == "" && p.Head == nil && p.Const != nil {
		newConst := substituteHyperbolicInRF(p.Const, subs)
		return NewPolyOverFieldConst(newConst)
	}

	// Case 3: Main variable doesn't need substitution, but coefficients might
	result := &PolyOverField{}
	if p.Var != "" {
		result.Var = p.Var
	}

	if p.Const != nil && !p.Const.IsZero() {
		result.Const = substituteHyperbolicInRF(p.Const, subs)
	}

	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		newTerm := NewPolyOverFieldMonomial(p.Var, substituteHyperbolicInRF(term.Coeff, subs), term.Exp)
		result = result.Add(newTerm)
	}

	if result.IsZero() {
		return NewPolyOverFieldZero()
	}
	return result
}

// substituteHyperbolicInRF replaces hyperbolic function variables in a RationalFunc.
// When a variable like "sinh(x)" is replaced by (E²-1)/(2E), we need to properly
// combine the numerators and denominators.
func substituteHyperbolicInRF(r *RationalFunc, subs map[string]*RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return rationalZero
	}

	// Substitute in numerator and denominator
	// The result is newNum / newDen where both are RationalFuncs
	newNumRF := substituteHyperbolicInPolyMVToRF(r.Num, subs)
	newDenRF := substituteHyperbolicInPolyMVToRF(r.Den, subs)

	if newDenRF.IsZero() {
		return nil
	}

	// Combine: (newNum.Num/newNum.Den) / (newDen.Num/newDen.Den)
	// = (newNum.Num * newDen.Den) / (newNum.Den * newDen.Num)
	finalNum := newNumRF.Num.Mul(newDenRF.Den)
	finalDen := newNumRF.Den.Mul(newDenRF.Num)

	return NewRationalFunc(finalNum, finalDen)
}

// substituteHyperbolicInPolyMVToRF replaces hyperbolic function variables in a PolyMV,
// returning a RationalFunc since substitutions can produce ratios.
// This function recursively traverses all nodes including coefficients.
func substituteHyperbolicInPolyMVToRF(p *PolyMV, subs map[string]*RationalFunc) *RationalFunc {
	if p == nil {
		return rationalZero
	}

	// Case 1: Main variable needs substitution (e.g., p.Var = "sinh(x)")
	if subRF, ok := subs[p.Var]; ok {
		// result = constant + sum(term.Coeff * subRF^term.Exp)
		result := rationalZero

		// Constant term
		if p.Const != nil && p.Const.Sign() != 0 {
			result = NewRationalConst(p.Const)
		}

		// Terms: p.Var^exp * term.Coeff
		for term := p.Head; term != nil; term = term.Next {
			powRF := rationalFuncPow(subRF, term.Exp)
			// term.Coeff is a PolyMV - recursively substitute in it
			if term.Coeff != nil && !term.Coeff.IsZero() {
				coeffRF := substituteHyperbolicInPolyMVToRF(term.Coeff, subs)
				termRF := powRF.Mul(coeffRF)
				result = result.Add(termRF)
			}
		}

		return result
	}

	// Case 2: Main variable doesn't need substitution, but coefficients might
	// We need to recursively process all coefficients
	if p.Var == "" {
		// This is a constant polynomial - just a big.Rat
		if p.Const != nil && p.Const.Sign() != 0 {
			return NewRationalConst(p.Const)
		}
		return rationalZero
	}

	// Polynomial with a variable that isn't a hyperbolic function
	// Recursively substitute in coefficients and rebuild
	result := rationalZero

	// Constant term (if any)
	if p.Const != nil && p.Const.Sign() != 0 {
		result = NewRationalConst(p.Const)
	}

	// Each term: p.Var^exp * Coeff
	// We need to substitute in Coeff (recursively) and multiply by p.Var^exp
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		// Recursively substitute in the coefficient
		coeffRF := substituteHyperbolicInPolyMVToRF(term.Coeff, subs)

		// Multiply by p.Var^exp
		varPower := polyMVPow(NewPolyVar(p.Var), term.Exp)
		varPowerRF := NewRationalFunc(varPower, polyOne)
		termRF := varPowerRF.Mul(coeffRF)

		result = result.Add(termRF)
	}

	return result
}

// flattenPolyOverField combines powers of varName from coefficient numerators/denominators
// with term degrees so the variable only appears at the top level.
//
// For example, given Var=E with terms:
//   - (1/4E²)*E^4 → (1/4)*E^2   (coefficient has E^-2, term has E^4, combine to E^2)
//   - (-1/2E²)*E^2 → (-1/2)*E^0 (combine E^-2 with E^2 to get E^0 = constant)
//
// This produces a cleaner representation for Laurent polynomial integration.
func flattenPolyOverField(p *PolyOverField, varName string) *PolyOverField {
	if p == nil || p.Var != varName {
		return p
	}

	// Collect terms by their effective degree (term.Exp + power from coefficient)
	terms := make(map[int]*big.Rat)

	// Process each term
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}

		// Extract varName power from coefficient and compute pure coefficient
		numPower, numPureCoeff, okNum := extractVarPower(term.Coeff.Num, varName)
		denPower, denPureCoeff, okDen := extractVarPower(term.Coeff.Den, varName)
		if !okNum || !okDen {
			// Not safe to flatten (would drop non-monomial coefficient structure).
			return p
		}

		// Effective exponent: term.Exp + numPower - denPower
		effExp := term.Exp + numPower - denPower

		// Pure coefficient: numPureCoeff / denPureCoeff. Both are exact rationals: a
		// coefficient such as 1/2 must survive, and taking only its integer numerator
		// silently rescaled the whole integrand (int e^x*sinh(x) dx rewrote to t1^2 - 1
		// instead of (t1^2 - 1)/2, i.e. twice the true integrand).
		if denPureCoeff.Sign() == 0 {
			continue // Skip division by zero
		}
		pureCoeff := new(big.Rat).Quo(numPureCoeff, denPureCoeff)

		// Add to map
		if existing, ok := terms[effExp]; ok {
			terms[effExp] = new(big.Rat).Add(existing, pureCoeff)
		} else {
			terms[effExp] = pureCoeff
		}
	}

	// Also process constant term if present
	if p.Const != nil && !p.Const.IsZero() {
		if expanded, ok := expandRationalMonomials(p.Const, varName); ok {
			for exp, coeff := range expanded {
				if coeff.Sign() == 0 {
					continue
				}
				if existing, ok := terms[exp]; ok {
					terms[exp] = new(big.Rat).Add(existing, coeff)
				} else {
					terms[exp] = coeff
				}
			}
		} else {
			return p
		}
	}

	// Build result
	// Build a fresh polynomial (do not mutate the canonical zero singleton).
	result := &PolyOverField{Var: varName}

	for exp, coeff := range terms {
		if coeff.Sign() == 0 {
			continue
		}
		if exp == 0 {
			// Constant term
			if result.Const == nil {
				result.Const = NewRationalConst(coeff)
			} else {
				result.Const = result.Const.Add(NewRationalConst(coeff))
			}
		} else if exp > 0 {
			// Positive power term
			coeffRF := NewRationalConst(coeff)
			term := NewPolyOverFieldMonomial(varName, coeffRF, exp)
			result = result.Add(term)
		} else {
			// Negative power term - store as constant with varName in denominator
			// coeff / E^|exp|
			absExp := -exp
			vPower := polyMVPow(NewPolyVar(varName), absExp)
			rf := NewRationalFunc(NewPolyConst(coeff), vPower)
			result = result.Add(NewPolyOverFieldConst(rf))
		}
	}

	if result.IsZero() {
		return NewPolyOverFieldZero()
	}
	return result
}

// extractVarPower extracts the power of varName from a PolyMV and returns the pure coefficient
// as an exact RATIONAL. It previously returned big.Int via big.Rat.Num(), which discarded the
// denominator of a rational coefficient and so rescaled every flattened term carrying one.
// Returns (power, pureCoeff) where pureCoeff is the coefficient without varName.
// If p is c*varName^n, returns (n, c).
// If p doesn't contain varName, returns (0, value of p as big.Int).
func extractVarPower(p *PolyMV, varName string) (int, *big.Rat, bool) {
	if p == nil {
		return 0, big.NewRat(1, 1), true
	}

	// If p is a constant (no variable)
	if p.Var == "" {
		if p.Const != nil {
			return 0, new(big.Rat).Set(p.Const), true
		}
		return 0, big.NewRat(1, 1), true
	}

	// If p's variable is varName
	if p.Var == varName {
		// Expect a single term c*varName^n
		if p.Head != nil && p.Head.Next == nil && (p.Const == nil || p.Const.Sign() == 0) {
			coeff := big.NewRat(1, 1)
			if p.Head.Coeff != nil && p.Head.Coeff.IsConstant() && p.Head.Coeff.Const != nil {
				coeff = new(big.Rat).Set(p.Head.Coeff.Const)
			}
			return p.Head.Exp, coeff, true
		}
		// Multiple terms - can't flatten simply
		return 0, nil, false
	}

	// Variable is not varName (and not a constant): not safe to flatten.
	return 0, nil, false
}

// expandRationalMonomials expands a RationalFunc whose numerator is a
// polynomial in varName and whose denominator is a single monomial in varName.
// It returns a map from effective exponent to pure numeric coefficient.
// Example: (2*E^2 + 1)/(4*E^2) with varName=E gives:
//
//	exp 0 -> 1/2, exp -2 -> 1/4
func expandRationalMonomials(r *RationalFunc, varName string) (map[int]*big.Rat, bool) {
	if r == nil || r.IsZero() {
		return map[int]*big.Rat{}, true
	}

	denExp, denCoeff, okDen := decomposeMonomialPolyMV(r.Den, varName)
	if !okDen || denCoeff.Sign() == 0 {
		return nil, false
	}

	numTerms, okNum := decomposePolyMVTerms(r.Num, varName)
	if !okNum {
		return nil, false
	}

	out := make(map[int]*big.Rat)
	for _, term := range numTerms {
		effExp := term.exp - denExp
		coeff := new(big.Rat).Quo(term.coeff, denCoeff)
		if existing, ok := out[effExp]; ok {
			out[effExp] = new(big.Rat).Add(existing, coeff)
		} else {
			out[effExp] = coeff
		}
	}
	return out, true
}

// decomposeMonomialPolyMV returns (exp, coeff) when p = coeff * varName^exp
// and coeff is a constant. Returns ok=false otherwise.
func decomposeMonomialPolyMV(p *PolyMV, varName string) (int, *big.Rat, bool) {
	if p == nil {
		return 0, big.NewRat(1, 1), true
	}
	if p.Var == "" {
		if p.Const != nil {
			return 0, new(big.Rat).Set(p.Const), true
		}
		return 0, new(big.Rat), true
	}
	if p.Var != varName {
		return 0, nil, false
	}
	// Must be a single term with no constant part.
	if p.Const != nil && p.Const.Sign() != 0 {
		return 0, nil, false
	}
	if p.Head == nil || p.Head.Next != nil {
		return 0, nil, false
	}
	if !p.Head.Coeff.IsConstant() || p.Head.Coeff.Const == nil {
		return 0, nil, false
	}
	return p.Head.Exp, new(big.Rat).Set(p.Head.Coeff.Const), true
}

type polyTerm struct {
	exp int
	// coeff is an exact RATIONAL. It was a *big.Int filled from big.Rat.Num(), which
	// discarded the denominator and rescaled every term carrying a fractional coefficient.
	coeff *big.Rat
}

// decomposePolyMVTerms splits a PolyMV into monomial terms with constant
// coefficients in varName. Returns ok=false if coefficients involve other
// variables.
func decomposePolyMVTerms(p *PolyMV, varName string) ([]polyTerm, bool) {
	if p == nil {
		return []polyTerm{{exp: 0, coeff: new(big.Rat)}}, true
	}
	if p.Var == "" {
		if p.Const == nil {
			return nil, false
		}
		return []polyTerm{{exp: 0, coeff: new(big.Rat).Set(p.Const)}}, true
	}
	if p.Var != varName {
		return nil, false
	}
	var terms []polyTerm
	if p.Const != nil && p.Const.Sign() != 0 {
		terms = append(terms, polyTerm{exp: 0, coeff: new(big.Rat).Set(p.Const)})
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || !t.Coeff.IsConstant() || t.Coeff.Const == nil {
			return nil, false
		}
		terms = append(terms, polyTerm{exp: t.Exp, coeff: new(big.Rat).Set(t.Coeff.Const)})
	}
	return terms, true
}
