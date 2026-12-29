// reduce_algebraic.go - Reduction of expressions modulo minimal polynomials
//
// This file provides functions to reduce expressions modulo the minimal polynomials
// of algebraic extensions. This is essential for verifying that D(∫f dx) = f
// when algebraic extensions are present, as differentiation may introduce terms
// like y² that must be reduced using the relation y² = x (for sqrt(x)).

package polynomial

import "sort"

// ReducePolyOverFieldModAlgebraic reduces f by all algebraic extensions in field.
// For each algebraic extension with minimal polynomial M(y) = 0, terms involving
// y^n (n >= deg(M)) are reduced using the relation derived from M(y) = 0.
//
// Example: For sqrt(x) with y² - x = 0, we reduce y² → x.
func ReducePolyOverFieldModAlgebraic(f *PolyOverField, field *DifferentialField) *PolyOverField {
	if f == nil || f.IsZero() || field == nil {
		return f
	}

	result := f

	// Process algebraic extensions from innermost to outermost
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}

		// Normalize expression to use algebraic variable, then reduce
		result = normalizeAndReduceAlgebraic(result, ext, field.BaseVar)
	}

	return result
}

// ReducePolyOverFieldModAlgebraicSkipVar reduces f by all algebraic extensions in field,
// but skips the algebraic variable named skipVar.
//
// This is important when f is already represented as a polynomial in skipVar
// (the "current" algebraic extension variable). Reducing modulo skipVar's own
// minimal polynomial performs the normalization step baseVar -> skipVar^deg,
// which can introduce skipVar into coefficient denominators and break algorithms
// that require coefficients to lie in the base field.
//
// Source: Trager/images/Chapter 2/page-247.png (Integral Basis; elements are represented as
// polynomials in y with coefficients in K(x), modulo the defining polynomial).
func ReducePolyOverFieldModAlgebraicSkipVar(f *PolyOverField, field *DifferentialField, skipVar string) *PolyOverField {
	if f == nil || f.IsZero() || field == nil {
		return f
	}

	result := f
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			continue
		}
		if skipVar != "" && ext.Var == skipVar {
			continue
		}
		result = normalizeAndReduceAlgebraic(result, ext, field.BaseVar)
	}
	return result
}

// normalizeAndReduceAlgebraic normalizes an expression by substituting the base
// variable with its algebraic representation, then reduces.
//
// For y² - x = 0 (sqrt(x)), this means x = y², so we substitute x → y² in
// expressions like x/y to get y²/y = y.
func normalizeAndReduceAlgebraic(f *PolyOverField, ext *Extension, baseVar string) *PolyOverField {
	if f == nil || f.IsZero() || ext == nil || ext.MinimalPoly == nil {
		return f
	}

	algVar := ext.Var
	minPoly := ext.MinimalPoly

	// For a quadratic extension y² - r = 0 (where r is a function of x),
	// we have r = y², so substitute r → y² throughout the expression.
	// This handles cases like x/y → y²/y = y for sqrt(x).

	// Extract the "radicand" from the minimal polynomial
	// minPoly = y² + const where const = -r, so r = -const
	if minPoly.Degree() == 2 && minPoly.Const != nil && !minPoly.Const.IsZero() {
		// r = -const (the radicand)
		radicand := minPoly.Const.Neg()

		// Create y² polynomial
		algVarPoly := NewPolyVar(algVar)
		ySquared := algVarPoly.Mul(algVarPoly)
		ySquaredRat := NewRationalFunc(ySquared, polyOne)

		// Substitute radicand → y² in f
		f = substituteInPolyOverField(f, radicand, ySquaredRat)
	}

	// Now reduce high powers of algVar
	if polyOverFieldContainsVar(f, algVar) {
		f = reduceModMinPoly(f, minPoly, algVar)
	}

	// Use RationalFunc-based simplification which properly handles (1/y)*y → 1
	// Note: ToPolyMV loses RationalFunc denominators, so we can't use it for
	// expressions with algebraic variables in coefficient denominators.
	if f != nil && !f.IsZero() {
		// Convert to RationalFunc to properly simplify expressions like (1/y1)*y1
		fRat := convertPolyOverFieldToRatFunc(f)
		if fRat != nil && fRat.IsZero() {
			return NewPolyOverFieldZero()
		}
		// If it simplified to a non-zero constant or simple expression,
		// we could convert back, but for now just return the simplified PolyOverField
	}

	return f
}

// convertPolyOverFieldToRatFunc converts a PolyOverField to a single RationalFunc
// by computing the sum: Σ coeff_i * var^i as rational functions.
// This handles cases like (1/y1)*y1 correctly by doing the full rational arithmetic.
func convertPolyOverFieldToRatFunc(p *PolyOverField) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	result := rationalZero

	// Add constant term
	if p.Const != nil && !p.Const.IsZero() {
		result = result.Add(p.Const)
	}

	// Add each term: coeff * var^exp
	if p.Var != "" {
		varPoly := NewPolyVar(p.Var)
		for t := p.Head; t != nil; t = t.Next {
			// Compute var^exp
			varPower := polyOne
			for i := 0; i < t.Exp; i++ {
				varPower = varPower.Mul(varPoly)
			}
			varRat := NewRationalFunc(varPower, polyOne)

			// coeff * var^exp
			term := t.Coeff.Mul(varRat)
			result = result.Add(term)
		}
	}

	return result.Simplify()
}

// substituteInPolyOverField substitutes oldRat → newRat throughout f
func substituteInPolyOverField(f *PolyOverField, oldRat, newRat *RationalFunc) *PolyOverField {
	if f == nil || f.IsZero() {
		return f
	}
	if oldRat == nil || newRat == nil {
		return f
	}

	// For now, handle the simple case where oldRat is a simple polynomial like "x"
	if oldRat.Den == nil || oldRat.Den.IsOne() {
		oldPoly := oldRat.Num
		if oldPoly != nil && oldPoly.Degree() == 1 && oldPoly.Head != nil && oldPoly.Head.Coeff != nil && oldPoly.Head.Coeff.IsOne() &&
			oldPoly.Head.Next == nil && (oldPoly.Const == nil || oldPoly.Const.Sign() == 0) {
			// oldRat = x (a simple variable). x + c is not one: read as x, y^2 = x + 5 rewrote x as y^2
			// instead of y^2 - 5 and changed the integrand (Ferratica-zm7jq).
			varName := oldPoly.Var
			return substituteVarInPolyOverField(f, varName, newRat)
		}

		// General polynomial replacement: rewrite polynomial coefficients in powers
		// of oldPoly and substitute oldPoly -> newRat.
		if oldPoly != nil && !oldPoly.IsZero() && oldPoly.Degree() > 0 && oldPoly.Var != "" {
			if replaced, ok := substitutePolyExprInPolyOverField(f, oldPoly, newRat); ok {
				return replaced
			}
		}
	}

	// Fallback for rational radicands: exact expression replacement in coefficients.
	if replaced, ok := substituteExactRatInPolyOverField(f, oldRat, newRat); ok {
		return replaced
	}

	// Structured fallback: if oldRat is a linear-fractional expression in one variable,
	// invert it and substitute that variable exactly.
	if replaced, ok := substituteViaLinearFractionalReparameterization(f, oldRat, newRat); ok {
		return replaced
	}

	// Complex case: not yet implemented
	return f
}

func substituteViaLinearFractionalReparameterization(f *PolyOverField, oldRat, newRat *RationalFunc) (*PolyOverField, bool) {
	if f == nil || f.IsZero() || oldRat == nil || newRat == nil {
		return f, false
	}

	varName, a, b, c, d, ok := decomposeLinearFractionalInSingleVar(oldRat)
	if !ok || varName == "" {
		return f, false
	}
	if !polyOverFieldContainsVar(f, varName) {
		return f, false
	}

	// old = (a*x + b)/(c*x + d)  =>  x = (b - d*old)/(c*old - a)
	den := c.Mul(newRat).Sub(a).Simplify()
	if den == nil || den.IsZero() {
		return f, false
	}
	xReplacement := b.Sub(d.Mul(newRat)).Div(den).Simplify()
	return substituteVarInPolyOverField(f, varName, xReplacement), true
}

func decomposeLinearFractionalInSingleVar(r *RationalFunc) (varName string, a, b, c, d *RationalFunc, ok bool) {
	if r == nil || r.IsZero() {
		return "", nil, nil, nil, nil, false
	}

	varsMap := map[string]bool{}
	for _, v := range collectPolyVariables(r.Num) {
		varsMap[v] = true
	}
	for _, v := range collectPolyVariables(r.Den) {
		varsMap[v] = true
	}
	if len(varsMap) != 1 {
		return "", nil, nil, nil, nil, false
	}
	var vars []string
	for v := range varsMap {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	varName = vars[0]

	numPOF, err := PolyMVToPolyOverFieldSafe(r.Num, varName)
	if err != nil || numPOF == nil {
		return "", nil, nil, nil, nil, false
	}
	denPOF, err := PolyMVToPolyOverFieldSafe(r.Den, varName)
	if err != nil || denPOF == nil || denPOF.IsZero() {
		return "", nil, nil, nil, nil, false
	}
	if numPOF.Degree() > 1 || denPOF.Degree() > 1 {
		return "", nil, nil, nil, nil, false
	}

	a = coeffAtPolyOverField(numPOF, 1).Simplify()
	b = coeffAtPolyOverField(numPOF, 0).Simplify()
	c = coeffAtPolyOverField(denPOF, 1).Simplify()
	d = coeffAtPolyOverField(denPOF, 0).Simplify()

	// Exclude degenerate constant/non-invertible maps.
	if a.IsZero() && c.IsZero() {
		return "", nil, nil, nil, nil, false
	}
	det := a.Mul(d).Sub(b.Mul(c)).Simplify()
	if det == nil || det.IsZero() {
		return "", nil, nil, nil, nil, false
	}

	return varName, a, b, c, d, true
}

func substitutePolyExprInPolyOverField(f *PolyOverField, oldPoly *PolyMV, newRat *RationalFunc) (*PolyOverField, bool) {
	if f == nil || f.IsZero() || oldPoly == nil || oldPoly.IsZero() || oldPoly.Var == "" || oldPoly.Degree() <= 0 || newRat == nil {
		return f, false
	}

	replacedAny := false

	// If f is itself a polynomial in oldPoly.Var, substitute the full expression.
	if f.Var == oldPoly.Var {
		rf := convertPolyOverFieldToRatFunc(f)
		if rf == nil {
			return f, false
		}
		if sub, ok := substitutePolyExprInRationalFunc(rf, oldPoly, newRat); ok {
			return NewPolyOverFieldConst(sub), true
		}
	}

	result := NewPolyOverFieldZero()
	if f.Const != nil && !f.Const.IsZero() {
		if subConst, ok := substitutePolyExprInRationalFunc(f.Const, oldPoly, newRat); ok {
			result = result.Add(NewPolyOverFieldConst(subConst))
			replacedAny = true
		} else {
			result = result.Add(NewPolyOverFieldConst(f.Const))
		}
	}

	for t := f.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if subCoeff, ok := substitutePolyExprInRationalFunc(t.Coeff, oldPoly, newRat); ok {
			coeff = subCoeff
			replacedAny = true
		}
		result = result.Add(NewPolyOverFieldMonomial(f.Var, coeff, t.Exp))
	}

	if !replacedAny {
		return f, false
	}
	return result, true
}

func substitutePolyExprInRationalFunc(r *RationalFunc, oldPoly *PolyMV, newRat *RationalFunc) (*RationalFunc, bool) {
	if r == nil || r.IsZero() || oldPoly == nil || oldPoly.IsZero() || oldPoly.Var == "" || oldPoly.Degree() <= 0 || newRat == nil {
		return r, false
	}

	numSub, numChanged := substitutePolyExprInPolyMV(r.Num, oldPoly, newRat)
	denSub, denChanged := substitutePolyExprInPolyMV(r.Den, oldPoly, newRat)
	if !numChanged && !denChanged {
		return r, false
	}
	return numSub.Div(denSub).Simplify(), true
}

func substitutePolyExprInPolyMV(p *PolyMV, oldPoly *PolyMV, newRat *RationalFunc) (*RationalFunc, bool) {
	if p == nil || p.IsZero() || oldPoly == nil || oldPoly.IsZero() || oldPoly.Var == "" || oldPoly.Degree() <= 0 || newRat == nil {
		return NewRationalFunc(p, polyOne), false
	}

	// Only attempt this decomposition when the target variable is present.
	if !polyHasVariable(p, oldPoly.Var) {
		return NewRationalFunc(p, polyOne), false
	}

	pPOF, err := PolyMVToPolyOverFieldSafe(p, oldPoly.Var)
	if err != nil || pPOF == nil {
		return NewRationalFunc(p, polyOne), false
	}
	oldPOF, err := PolyMVToPolyOverFieldSafe(oldPoly, oldPoly.Var)
	if err != nil || oldPOF == nil || oldPOF.IsZero() || oldPOF.Degree() <= 0 {
		return NewRationalFunc(p, polyOne), false
	}

	current := normalizePolyOverFieldInput(pPOF)
	pow := 0
	replacedAny := false
	result := NewRationalZero()

	for current != nil && !current.IsZero() {
		q, rem, err := PolyDivide(current, oldPOF)
		if err != nil {
			return NewRationalFunc(p, polyOne), false
		}
		rem = normalizePolyOverFieldInput(rem)
		if rem != nil && !rem.IsZero() {
			remRF := convertPolyOverFieldToRatFunc(rem)
			if remRF != nil && !remRF.IsZero() {
				term := remRF.Mul(rationalFuncPow(newRat, pow))
				result = result.Add(term)
				replacedAny = true
			}
		}
		current = normalizePolyOverFieldInput(q)
		pow++
	}

	if !replacedAny {
		return NewRationalFunc(p, polyOne), false
	}
	return result.Simplify(), true
}

func substituteExactRatInPolyOverField(f *PolyOverField, oldRat, newRat *RationalFunc) (*PolyOverField, bool) {
	if f == nil || f.IsZero() || oldRat == nil || newRat == nil {
		return f, false
	}

	replacedAny := false
	result := NewPolyOverFieldZero()
	if f.Const != nil && !f.Const.IsZero() {
		if rationalFuncEqual(f.Const.Simplify(), oldRat.Simplify()) {
			result = result.Add(NewPolyOverFieldConst(newRat))
			replacedAny = true
		} else if rationalFuncEqual(f.Const.Simplify(), oldRat.Inv().Simplify()) {
			result = result.Add(NewPolyOverFieldConst(newRat.Inv()))
			replacedAny = true
		} else {
			result = result.Add(NewPolyOverFieldConst(f.Const))
		}
	}

	for t := f.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if coeff != nil && rationalFuncEqual(coeff.Simplify(), oldRat.Simplify()) {
			coeff = newRat
			replacedAny = true
		} else if coeff != nil && rationalFuncEqual(coeff.Simplify(), oldRat.Inv().Simplify()) {
			coeff = newRat.Inv()
			replacedAny = true
		}
		result = result.Add(NewPolyOverFieldMonomial(f.Var, coeff, t.Exp))
	}

	if !replacedAny {
		return f, false
	}
	return result, true
}

// substituteVarInPolyOverField replaces all occurrences of varName with newRat
func substituteVarInPolyOverField(f *PolyOverField, varName string, newRat *RationalFunc) *PolyOverField {
	if f == nil || f.IsZero() {
		return f
	}

	// If f doesn't contain the variable, return as-is
	if !polyOverFieldContainsVar(f, varName) {
		return f
	}

	// Case 1: f's main variable is varName
	if f.Var == varName {
		// f = Σ cᵢ * varName^i
		// Substitute varName → newRat: f becomes Σ cᵢ * newRat^i
		result := NewPolyOverFieldZero()

		// Handle constant term
		if f.Const != nil && !f.Const.IsZero() {
			// Substitute in the constant's numerator/denominator coefficients
			substConst := substituteVarInRationalFunc(f.Const, varName, newRat)
			result = result.Add(NewPolyOverFieldConst(substConst))
		}

		// Handle each term
		for t := f.Head; t != nil; t = t.Next {
			// cᵢ * varName^i → cᵢ * newRat^i
			substCoeff := substituteVarInRationalFunc(t.Coeff, varName, newRat)

			// Compute newRat^i
			power := rationalFuncPow(newRat, t.Exp)
			term := substCoeff.Mul(power)

			result = result.Add(NewPolyOverFieldConst(term))
		}

		return result
	}

	// Case 2: varName is in the coefficients
	// Substitute in each coefficient
	result := NewPolyOverFieldZero()

	if f.Const != nil && !f.Const.IsZero() {
		substConst := substituteVarInRationalFunc(f.Const, varName, newRat)
		result = result.Add(NewPolyOverFieldConst(substConst))
	}

	for t := f.Head; t != nil; t = t.Next {
		substCoeff := substituteVarInRationalFunc(t.Coeff, varName, newRat)
		result = result.Add(NewPolyOverFieldMonomial(f.Var, substCoeff, t.Exp))
	}

	return result
}

// substituteVarInRationalFunc replaces varName with newRat in a RationalFunc
func substituteVarInRationalFunc(r *RationalFunc, varName string, newRat *RationalFunc) *RationalFunc {
	if r == nil || r.IsZero() {
		return r
	}

	// Check if the variable is present
	if !polyHasVariable(r.Num, varName) && !polyHasVariable(r.Den, varName) {
		return r
	}

	// Substitute in numerator and denominator
	substNum := substituteVarInPolyMV(r.Num, varName, newRat)
	substDen := substituteVarInPolyMV(r.Den, varName, newRat)

	return substNum.Div(substDen)
}

// substituteVarInPolyMV replaces varName with newRat in a PolyMV
func substituteVarInPolyMV(p *PolyMV, varName string, newRat *RationalFunc) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	if p.IsConstant() {
		return NewRationalFunc(p, polyOne)
	}

	if !polyHasVariable(p, varName) {
		return NewRationalFunc(p, polyOne)
	}

	// If p's main variable is varName
	if p.Var == varName {
		// p = Σ cᵢ * varName^i → Σ cᵢ * newRat^i
		result := rationalZero

		if p.Const != nil {
			result = result.Add(NewRationalFunc(NewPolyConst(p.Const), polyOne))
		}

		for t := p.Head; t != nil; t = t.Next {
			// Recursively handle coefficient
			coeffRat := substituteVarInPolyMV(t.Coeff, varName, newRat)
			power := rationalFuncPow(newRat, t.Exp)
			term := coeffRat.Mul(power)
			result = result.Add(term)
		}

		return result
	}

	// varName is in coefficients - recurse
	result := rationalZero

	if p.Const != nil {
		result = result.Add(NewRationalFunc(NewPolyConst(p.Const), polyOne))
	}

	for t := p.Head; t != nil; t = t.Next {
		coeffRat := substituteVarInPolyMV(t.Coeff, varName, newRat)
		// Multiply by p.Var^exp
		varPoly := NewPolyVar(p.Var)
		varPower := varPoly
		for j := 1; j < t.Exp; j++ {
			varPower = varPower.Mul(varPoly)
		}
		if t.Exp == 0 {
			varPower = polyOne
		}
		varRat := NewRationalFunc(varPower, polyOne)
		term := coeffRat.Mul(varRat)
		result = result.Add(term)
	}

	return result
}
