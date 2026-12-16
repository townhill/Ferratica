package polynomial

import (
	"ferratica/parser"
	"fmt"
	"math/big"
	"strings"
)

// TrigFunction represents a trigonometric function type.
type TrigFunction int

const (
	TrigSin TrigFunction = iota
	TrigCos
	TrigTan
	TrigCot
	TrigSec
	TrigCsc
	TrigSinh
	TrigCosh
	TrigTanh
	TrigCoth
)

// String returns the name of the trig function.
func (tf TrigFunction) String() string {
	switch tf {
	case TrigSin:
		return "sin"
	case TrigCos:
		return "cos"
	case TrigTan:
		return "tan"
	case TrigCot:
		return "cot"
	case TrigSec:
		return "sec"
	case TrigCsc:
		return "csc"
	case TrigSinh:
		return "sinh"
	case TrigCosh:
		return "cosh"
	case TrigTanh:
		return "tanh"
	case TrigCoth:
		return "coth"
	default:
		return "unknown"
	}
}

// tryTrigChainRuleIntegration detects patterns like sin(f(x)) * f'(x) where the result is -cos(f(x)).
// This handles the chain rule: ∫ sin(f(x)) * f'(x) dx = -cos(f(x))
// Similarly: ∫ cos(f(x)) * f'(x) dx = sin(f(x))
func tryTrigChainRuleIntegration(fNum, fDen *PolyOverField, field *DifferentialField, tracer Tracer) (*IntegrationResult, bool) {
	if fNum == nil || fDen == nil || field == nil {
		return nil, false
	}

	// Look for trig functions in the numerator
	trigFuncs := make(map[TrigFunction]string)
	collectTrigVarsDeep(fNum, trigFuncs)

	if len(trigFuncs) != 1 {
		return nil, false // Need exactly one trig function for simple chain rule
	}

	var trigType TrigFunction
	var trigArg string
	for tf, arg := range trigFuncs {
		trigType = tf
		trigArg = arg
	}

	// Only handle sin and cos for now
	if trigType != TrigSin && trigType != TrigCos {
		return nil, false
	}

	// Parse the trig argument to get the inner function f(x)
	// The argument should be something like "log(x)" or "x^2"
	innerExpr, errs := parser.Parse(trigArg)
	if len(errs) > 0 || innerExpr == nil {
		return nil, false
	}

	// Compute f'(x) - the derivative of the inner function
	builder := NewFieldBuilder(field.BaseVar)
	innerRF, buildErr := builder.Build(innerExpr)
	if buildErr != nil {
		return nil, false
	}

	// D is the derivation operator
	D := field.DerivOp
	if D == nil {
		return nil, false
	}

	fPrime := D.DerivRationalFunc(innerRF)
	if fPrime == nil || fPrime.IsZero() {
		return nil, false
	}

	// Check if fDen matches f'(x) (i.e., numerator is k * sin/cos(f(x)) and denominator is 1/f'(x))
	// For ∫ sin(log(x))/x dx: f(x) = log(x), f'(x) = 1/x
	// So we need fDen = x, which is 1 / (1/x) = x

	// Convert fDen to RationalFunc for comparison
	fDenRF := polyOverFieldToRationalFuncSingle(fDen)
	if fDenRF == nil {
		return nil, false
	}

	// Check if fDen equals 1/f'(x)
	// fDen should be... actually let's think differently:
	// The integrand is (sin(f(x)) * k) / g(x) where we want k/g(x) = f'(x)
	// So if numerator is sin(f(x))*k and den is g(x), we need k/g = f'

	// Simpler approach: extract the coefficient of the trig function in numerator
	// and check if (coeff / fDen) equals f'(x)

	// For simplicity, try: the integrand numerator / denominator should equal sin(f(x)) * f'(x)
	// Reconstruct: integrand = fNum / fDen, and we want this to equal c * sin(f(x)) * f'(x) for some constant c

	// Get the coefficient of the trig variable in fNum
	var trigVar string
	for tf := range trigFuncs {
		if tf == TrigSin {
			trigVar = "sin_" + strings.ReplaceAll(strings.ReplaceAll(trigArg, "(", "_"), ")", "_")
		} else if tf == TrigCos {
			trigVar = "cos_" + strings.ReplaceAll(strings.ReplaceAll(trigArg, "(", "_"), ")", "_")
		}
	}

	// Check if the integrand structure is: (something containing sin/cos(f)) / g  where g = 1/f'
	// For sin(log(x))/x: fNum contains sin_log_x_, fDen = x = 1/(1/x) = 1/f'(x)
	// So fDen * f'(x) should equal 1

	fDenTimesFPrime := fDenRF.Mul(fPrime).Simplify()
	if fDenTimesFPrime == nil {
		return nil, false
	}

	// Check if this is a constant (ideally 1)
	if !fDenTimesFPrime.IsConstant() {
		return nil, false
	}

	// Extract the constant value
	if fDenTimesFPrime.Num == nil || fDenTimesFPrime.Num.IsZero() {
		return nil, false
	}
	if fDenTimesFPrime.Num.Const == nil {
		return nil, false
	}

	coeff := fDenTimesFPrime.Num.Const
	if fDenTimesFPrime.Den != nil && !fDenTimesFPrime.Den.IsOne() && fDenTimesFPrime.Den.Const != nil {
		coeff = new(big.Rat).Quo(coeff, fDenTimesFPrime.Den.Const)
	}

	// Now we have: ∫ coeff * sin(f(x)) * f'(x) dx = -coeff * cos(f(x))
	// or: ∫ coeff * cos(f(x)) * f'(x) dx = coeff * sin(f(x))

	var resultStr string
	if trigType == TrigSin {
		// ∫ sin(f) * f' = -cos(f)
		if coeff.Cmp(big.NewRat(1, 1)) == 0 {
			resultStr = fmt.Sprintf("-cos(%s)", trigArg)
		} else if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
			resultStr = fmt.Sprintf("cos(%s)", trigArg)
		} else {
			negCoeff := new(big.Rat).Neg(coeff)
			resultStr = fmt.Sprintf("(%s)*cos(%s)", formatRat(negCoeff), trigArg)
		}
	} else { // TrigCos
		// ∫ cos(f) * f' = sin(f)
		if coeff.Cmp(big.NewRat(1, 1)) == 0 {
			resultStr = fmt.Sprintf("sin(%s)", trigArg)
		} else if coeff.Cmp(big.NewRat(-1, 1)) == 0 {
			resultStr = fmt.Sprintf("-sin(%s)", trigArg)
		} else {
			resultStr = fmt.Sprintf("(%s)*sin(%s)", formatRat(coeff), trigArg)
		}
	}

	// Build the result as a RationalFunc... but actually we return a formatted string
	// For now, create a synthetic result that will be formatted correctly
	tracer.AddStep("Trig Chain Rule",
		fmt.Sprintf("Recognized chain rule pattern: ∫ %s(%s) · D(%s) dx = ...", trigTypeToName(trigType), trigArg, trigArg),
		fmt.Sprintf("Result: %s", resultStr))

	// Parse the result back to a polynomial representation
	resultExpr, errs2 := parser.Parse(resultStr)
	if len(errs2) > 0 || resultExpr == nil {
		return nil, false
	}

	resultBuilder := NewFieldBuilder(field.BaseVar)
	resultRF, err := resultBuilder.Build(resultExpr)
	if err != nil {
		return nil, false
	}

	resultPoly := RationalFuncToPolyOverField(resultRF, trigVar)
	if resultPoly == nil {
		resultPoly = NewPolyOverFieldConst(resultRF)
	}

	return &IntegrationResult{
		IsElementary:    true,
		RationalPartNum: resultPoly,
		RationalPartDen: NewPolyOverFieldConst(NewRationalOne()),
	}, true
}

func trigTypeToName(tt TrigFunction) string {
	switch tt {
	case TrigSin:
		return "sin"
	case TrigCos:
		return "cos"
	case TrigTan:
		return "tan"
	case TrigCot:
		return "cot"
	case TrigSec:
		return "sec"
	case TrigCsc:
		return "csc"
	default:
		return "trig"
	}
}

// NonLinearTrigArgError indicates a trig function had a non-affine argument
// (e.g., x^2) so Weierstrass substitution is not applicable.
type NonLinearTrigArgError struct {
	Arg     string
	BaseVar string
}

func (e *NonLinearTrigArgError) Error() string {
	return fmt.Sprintf("trigonometric argument %q is not affine in %s; D(tan(arg/2)) carries a non-constant factor D(arg), so the tangent-half-angle path cannot give elementary residues", e.Arg, e.BaseVar)
}

// SinToWeierstrass converts sin(x) to Weierstrass form: 2t/(1+t²)
// where t = tan(x/2)
func SinToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	num := two.Mul(t)        // 2t
	den := one.Add(tSquared) // 1 + t²

	return NewRationalFunc(num, den)
}

// CosToWeierstrass converts cos(x) to Weierstrass form: (1-t²)/(1+t²)
// where t = tan(x/2)
func CosToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))

	num := one.Sub(tSquared) // 1 - t²
	den := one.Add(tSquared) // 1 + t²

	return NewRationalFunc(num, den)
}

// TanToWeierstrass converts tan(x) to Weierstrass form: 2t/(1-t²)
// where t = tan(x/2)
func TanToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	num := two.Mul(t)        // 2t
	den := one.Sub(tSquared) // 1 - t²

	return NewRationalFunc(num, den)
}

// DxDtWeierstrass returns dx/dt = 2/(c·(1+t²)) for t = tan(c·x/2) when c is
// provided. If c is nil, it defaults to 1, giving the standard 2/(1+t²).
func DxDtWeierstrass(newVar string, c *big.Rat) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	scale := big.NewRat(1, 1)
	if c != nil {
		scale = c
	}
	scaleInv := new(big.Rat).Inv(scale)

	num := NewPolyConst(scaleInv).Mul(two) // 2/c
	den := one.Add(tSquared)               // 1 + t²

	return NewRationalFunc(num, den)
}

// SinhToWeierstrass converts sinh(x) to hyperbolic Weierstrass form: 2t/(1-t²)
// where t = tanh(x/2)
func SinhToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	num := two.Mul(t)        // 2t
	den := one.Sub(tSquared) // 1 - t²

	return NewRationalFunc(num, den)
}

// CoshToWeierstrass converts cosh(x) to hyperbolic Weierstrass form: (1+t²)/(1-t²)
// where t = tanh(x/2)
func CoshToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))

	num := one.Add(tSquared) // 1 + t²
	den := one.Sub(tSquared) // 1 - t²

	return NewRationalFunc(num, den)
}

// TanhToWeierstrass converts tanh(x) to hyperbolic Weierstrass form: 2t/(1+t²)
// where t = tanh(x/2)
func TanhToWeierstrass(newVar string) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	num := two.Mul(t)        // 2t
	den := one.Add(tSquared) // 1 + t²

	return NewRationalFunc(num, den)
}

// DxDtWeierstrassHyperbolic returns dx/dt = 2/(c·(1-t²)) for t = tanh(c·x/2)
// when c is provided. If c is nil, it defaults to 1, giving the standard
// 2/(1-t²).
func DxDtWeierstrassHyperbolic(newVar string, c *big.Rat) *RationalFunc {
	t := NewPolyVar(newVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	two := NewPolyConst(big.NewRat(2, 1))

	scale := big.NewRat(1, 1)
	if c != nil {
		scale = c
	}
	scaleInv := new(big.Rat).Inv(scale)

	num := NewPolyConst(scaleInv).Mul(two) // 2/c
	den := one.Sub(tSquared)               // 1 - t²

	return NewRationalFunc(num, den)
}

// rationalFuncPow computes r^n for a RationalFunc and integer n.
// Uses binary exponentiation for efficiency.
// Handles n=0 (returns 1), n=1 (returns r), and negative exponents.
func rationalFuncPow(r *RationalFunc, n int) *RationalFunc {
	if n == 0 {
		return NewRationalOne()
	}
	if n == 1 {
		return r
	}
	if n < 0 {
		// For negative exponents, compute (1/r)^(-n)
		return rationalFuncPow(r.Inv(), -n)
	}

	// Binary exponentiation for positive n
	result := NewRationalOne()
	base := r
	for n > 0 {
		if n%2 == 1 {
			result = result.Mul(base)
		}
		base = base.Mul(base)
		n /= 2
	}
	return result
}

// substitutePolyMV substitutes variables in a PolyMV with RationalFuncs.
// It recursively walks the PolyMV tree and replaces variables that match
// keys in the substitution map with their corresponding RationalFunc values.
//
// Returns a RationalFunc because substitution can introduce denominators
// (e.g., when substituting sin(x) with 2t/(1+t²)).
func substitutePolyMV(p *PolyMV, subs map[string]*RationalFunc) (*RationalFunc, error) {
	if p == nil || p.IsZero() {
		return NewRationalZero(), nil
	}

	// fmt.Printf("DEBUG: substitutePolyMV var %q\n", p.Var)

	// Base case: constant polynomial
	if p.Var == "" {
		if p.Const != nil {
			return NewRationalConst(p.Const), nil
		}
		return NewRationalZero(), nil
	}

	// Determine the base value for the main variable of this polynomial
	var base *RationalFunc
	if sub, ok := subs[p.Var]; ok {
		// Variable is in substitution map - use the Weierstrass form
		base = sub
	} else {
		// Variable not being substituted; keep it as is (wrapped in RationalFunc)
		base = NewRationalFunc(NewPolyVar(p.Var), polyOne)
	}

	// Start with zero and accumulate terms
	res := NewRationalZero()

	// Process constant term if present
	if p.Const != nil {
		constRF := NewRationalConst(p.Const)
		res = res.Add(constRF)
	}

	// Process each term: coeff * base^exp
	for t := p.Head; t != nil; t = t.Next {
		// Recurse on coefficient (which is a PolyMV)
		coeff, err := substitutePolyMV(t.Coeff, subs)
		if err != nil {
			return nil, err
		}

		// Calculate term: coeff * base^exp
		termVal := coeff
		if t.Exp > 0 {
			powBase := rationalFuncPow(base, t.Exp)
			termVal = termVal.Mul(powBase)
		}

		res = res.Add(termVal)
	}

	return res, nil
}

// substituteInRational applies the substitutions to a RationalFunc.
// It substitutes variables in both the numerator and denominator,
// then divides the substituted numerator by the substituted denominator.
func substituteInRational(r *RationalFunc, subs map[string]*RationalFunc) (*RationalFunc, error) {
	if r == nil || r.IsZero() {
		return NewRationalZero(), nil
	}

	// Substitute in numerator
	num, err := substitutePolyMV(r.Num, subs)
	if err != nil {
		return nil, fmt.Errorf("substituteInRational: numerator substitution failed: %w", err)
	}

	// Substitute in denominator
	den, err := substitutePolyMV(r.Den, subs)
	if err != nil {
		return nil, fmt.Errorf("substituteInRational: denominator substitution failed: %w", err)
	}

	// Check for zero denominator after substitution
	if den.IsZero() {
		return nil, fmt.Errorf("substitution resulted in zero denominator")
	}

	// Return the ratio
	return num.Div(den), nil
}

// SubstituteTrigFunctions takes an expression containing trig functions
// and converts it to a rational function using Weierstrass substitution.
//
// This is a preprocessing step before calling the main Integrate function.
//
// Parameters:
//   - expr: The rational function expression to transform
//   - trigFuncs: map from trig function type to its argument variable (e.g., TrigSin -> "x")
//   - newVar: the variable to use for the Weierstrass substitution (e.g., "t")
//
// Returns the transformed rational function and the dx/dt factor.
//
// Note: This function assumes that variables in expr are named like "sin(x)", "cos(x)", etc.
// The trigFuncs map provides the mapping from function type to argument variable name.
func SubstituteTrigFunctions(expr *RationalFunc, trigFuncs map[TrigFunction]string, newVar string, argScale *big.Rat) (*RationalFunc, *RationalFunc, error) {
	if len(trigFuncs) == 0 {
		return expr, NewRationalConst(big.NewRat(1, 1)), nil
	}

	// Check for mixed circular and hyperbolic - not directly compatible
	hasCircular := false
	hasHyperbolic := false
	for tf := range trigFuncs {
		switch tf {
		case TrigSin, TrigCos, TrigTan, TrigCot, TrigSec, TrigCsc:
			hasCircular = true
		case TrigSinh, TrigCosh, TrigTanh, TrigCoth:
			hasHyperbolic = true
		}
	}

	if hasCircular && hasHyperbolic {
		return nil, nil, fmt.Errorf("cannot mix circular and hyperbolic trig functions in same substitution")
	}

	// Build substitution map: map variable names (strings) to Weierstrass forms
	// e.g., "sin(x)" -> SinToWeierstrass(newVar)
	subs := make(map[string]*RationalFunc)

	// Helper to add substitution based on function type and argument variable
	addSub := func(tf TrigFunction, fn func(string) *RationalFunc) {
		if argVar, ok := trigFuncs[tf]; ok {
			// Construct standard string representation: "sin(x)"
			varName := fmt.Sprintf("%s(%s)", tf.String(), argVar)
			subs[varName] = fn(newVar)
		}
	}

	if hasHyperbolic {
		addSub(TrigSinh, SinhToWeierstrass)
		addSub(TrigCosh, CoshToWeierstrass)
		addSub(TrigTanh, TanhToWeierstrass)
		// Derived hyperbolic functions
		if argVar, ok := trigFuncs[TrigCoth]; ok {
			// coth = 1/tanh
			t := TanhToWeierstrass(newVar)
			subs[fmt.Sprintf("coth(%s)", argVar)] = NewRationalFunc(t.Den, t.Num)
		}

		dx := DxDtWeierstrassHyperbolic(newVar, argScale)
		res, err := substituteInRational(expr, subs)
		if err != nil {
			return nil, nil, err
		}
		return res, dx, nil
	}

	// Circular trig functions
	addSub(TrigSin, SinToWeierstrass)
	addSub(TrigCos, CosToWeierstrass)
	addSub(TrigTan, TanToWeierstrass)

	// Derived circular functions
	if argVar, ok := trigFuncs[TrigCot]; ok {
		t := TanToWeierstrass(newVar)
		subs[fmt.Sprintf("cot(%s)", argVar)] = NewRationalFunc(t.Den, t.Num)
	}
	if argVar, ok := trigFuncs[TrigSec]; ok {
		c := CosToWeierstrass(newVar)
		subs[fmt.Sprintf("sec(%s)", argVar)] = NewRationalFunc(c.Den, c.Num)
	}
	if argVar, ok := trigFuncs[TrigCsc]; ok {
		s := SinToWeierstrass(newVar)
		subs[fmt.Sprintf("csc(%s)", argVar)] = NewRationalFunc(s.Den, s.Num)
	}

	dx := DxDtWeierstrass(newVar, argScale)
	res, err := substituteInRational(expr, subs)
	if err != nil {
		return nil, nil, err
	}

	return res, dx, nil
}

// CreateHypertangentField creates a differential field for the hypertangent case.
// The field is k(x)(t) where t = tan(x/2) using Weierstrass substitution.
//
// For t = tan(x/2): Dt = (1 + t²)/2  [chain rule: d/dx tan(x/2) = (1+tan²(x/2))/2]
// For t = tanh(x/2): Dt = (1 - t²)/2
func CreateHypertangentField(baseVar, tanVar string, isHyperbolic bool, argScale *big.Rat) *DifferentialField {
	field := NewDifferentialField(baseVar)

	t := NewPolyVar(tanVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	half := NewPolyConst(big.NewRat(1, 2))
	scale := big.NewRat(1, 1)
	if argScale != nil {
		scale = argScale
	}
	scaleConst := NewRationalConst(scale)

	var Dt *RationalFunc
	if !isHyperbolic {
		// Weierstrass substitution: t = tan(x/2)
		// Dt = (1 + t²)/2
		onePlusTSquared := one.Add(tSquared)
		Dt = NewRationalFunc(onePlusTSquared.Mul(half), polyOne).Mul(scaleConst)
	} else {
		// Hyperbolic Weierstrass: t = tanh(x/2)
		// Dt = (1 - t²)/2
		oneMinusTSquared := one.Sub(tSquared)
		Dt = NewRationalFunc(oneMinusTSquared.Mul(half), polyOne).Mul(scaleConst)
	}

	// Operand is x/2 for Weierstrass substitution
	// Create as x / 2 (numerator = x, denominator = 2)
	xPoly := NewPolyVar(baseVar)
	twoPoly := NewPolyConst(big.NewRat(2, 1))
	operand := NewRationalFunc(xPoly, polyOne).
		Mul(NewRationalConst(scale)).
		Mul(NewRationalFunc(polyOne, twoPoly))

	ext := &Extension{
		Var:     tanVar,
		Type:    ExtensionTan,
		Operand: operand, // x/2 for Weierstrass
		Deriv:   Dt,
	}

	field.Extensions = append(field.Extensions, ext)
	field.DerivOp.VarDeriv[tanVar] = Dt

	return field
}

// isPurePolynomialInTan checks if the trig functions are ONLY tan (or cot).
// When the integrand is a polynomial in tan(θ) (no sin/cos/sec/csc mixing),
// we can use a direct tangent extension t = tan(θ) instead of Weierstrass half-angle,
// which is simpler and more efficient.
func isPurePolynomialInTan(trigFuncs map[TrigFunction]string) bool {
	if len(trigFuncs) == 0 {
		return false
	}
	for tf := range trigFuncs {
		// Only tan and cot are polynomial/rational in tan
		if tf != TrigTan && tf != TrigCot {
			return false
		}
	}
	return true
}

// CreateDirectTangentField creates a differential field for the direct tangent case.
// The field is k(θ)(t) where t = tan(θ), with D(t) = (1 + t²)·D(θ).
//
// This is different from CreateHypertangentField which uses t = tan(θ/2).
// Direct tangent is preferred when the integrand is polynomial in tan(θ).
//
// Parameters:
//   - baseField: the existing field containing θ (e.g., θ = log(x))
//   - thetaVar: the variable representing θ (e.g., "t1" for log(x))
//   - tanVar: the new variable for tan(θ) (e.g., "t2")
//   - Dtheta: the derivative D(θ) in the base field
func CreateDirectTangentField(baseField *DifferentialField, thetaVar, tanVar string, Dtheta *RationalFunc) *DifferentialField {
	// Clone the base field
	newField := &DifferentialField{
		BaseVar:    baseField.BaseVar,
		Extensions: make([]*Extension, len(baseField.Extensions)),
		DerivOp:    baseField.DerivOp.Clone(),
		ConstField: baseField.ConstField,
		// Carried so that proofs over the new field still know the declared parameters.
		FreeParameters: baseField.FreeParameters,
	}
	copy(newField.Extensions, baseField.Extensions)

	// D(t) = (1 + t²) · D(θ)
	t := NewPolyVar(tanVar)
	tSquared := t.Mul(t)
	one := NewPolyConst(big.NewRat(1, 1))
	onePlusTSquared := one.Add(tSquared)
	Dt := NewRationalFunc(onePlusTSquared, polyOne).Mul(Dtheta)

	// Operand is θ (the full angle, not half)
	operand := NewRationalFunc(NewPolyVar(thetaVar), polyOne)

	ext := &Extension{
		Var:     tanVar,
		Type:    ExtensionTan,
		Operand: operand, // θ (NOT θ/2)
		Deriv:   Dt,
	}

	newField.Extensions = append(newField.Extensions, ext)
	newField.DerivOp.VarDeriv[tanVar] = Dt

	return newField
}

// rewriteTanDirectCase handles integrands that are polynomial in tan(θ).
// Instead of Weierstrass half-angle substitution, it uses direct replacement:
// tan(θ) → t, cot(θ) → 1/t
//
// This avoids the complexity of 2t/(1-t²) expansions.
func rewriteTanDirectCase(fNum, fDen *PolyOverField, trigFuncs map[TrigFunction]string, tanVar string) (*PolyOverField, *PolyOverField, map[string]*RationalFunc) {
	subs := make(map[string]*RationalFunc)

	t := NewPolyVar(tanVar)
	tRat := NewRationalFunc(t, polyOne)

	for tf, argVar := range trigFuncs {
		varName := fmt.Sprintf("%s(%s)", tf.String(), argVar)
		switch tf {
		case TrigTan:
			// tan(θ) → t
			subs[varName] = tRat
		case TrigCot:
			// cot(θ) → 1/t
			subs[varName] = NewRationalFunc(polyOne, t)
		}
	}

	// Substitute in numerator and denominator
	newNum, err := substituteTrigInPolyOverField(fNum, subs, tanVar)
	if err != nil {
		return fNum, fDen, subs
	}
	newDen, err := substituteTrigInPolyOverField(fDen, subs, tanVar)
	if err != nil {
		return fNum, fDen, subs
	}

	return newNum, newDen, subs
}

// hasTrigFunctions checks if a PolyOverField contains trigonometric function patterns.
// It performs a deep traversal into polynomial coefficients (which are RationalFuncs)
// to detect trig functions nested inside transcendental extensions like exp(x).
func hasTrigFunctions(num, den *PolyOverField) bool {
	return hasTrigFunctionsInPOF(num) || hasTrigFunctionsInPOF(den)
}

// hasTrigFunctionsInPOF recursively checks a single PolyOverField for trig functions.
func hasTrigFunctionsInPOF(p *PolyOverField) bool {
	if p == nil {
		return false
	}

	// Check the main variable name (e.g., if this polynomial is in "sin(x)")
	if p.Var != "" {
		if _, _, ok := parseTrigVarString(p.Var); ok {
			return true
		}
	}

	// Check the constant coefficient (which is a RationalFunc)
	if p.Const != nil && hasTrigFunctionsInRF(p.Const) {
		return true
	}

	// Check all term coefficients
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil && hasTrigFunctionsInRF(term.Coeff) {
			return true
		}
	}

	return false
}

// hasTrigFunctionsInRF checks a RationalFunc for trig function variables.
func hasTrigFunctionsInRF(r *RationalFunc) bool {
	if r == nil {
		return false
	}
	return hasTrigFunctionsInPolyMV(r.Num) || hasTrigFunctionsInPolyMV(r.Den)
}

// hasTrigFunctionsInPolyMV recursively checks a PolyMV for trig function variables.
func hasTrigFunctionsInPolyMV(p *PolyMV) bool {
	if p == nil {
		return false
	}

	// Check the variable name
	if p.Var != "" {
		if _, _, ok := parseTrigVarString(p.Var); ok {
			return true
		}
	}

	// Recurse into coefficients
	for t := p.Head; t != nil; t = t.Next {
		if hasTrigFunctionsInPolyMV(t.Coeff) {
			return true
		}
	}

	return false
}

// polyOverFieldToRationalFuncSingle converts a single PolyOverField to a RationalFunc.
// This is a helper that treats the PolyOverField as numerator with denominator = 1.
func polyOverFieldToRationalFuncSingle(p *PolyOverField) *RationalFunc {
	if p == nil || p.IsZero() {
		return rationalZero
	}

	// Handle constant case directly
	if p.Var == "" {
		if p.Const != nil {
			return p.Const
		}
		return rationalZero
	}

	// For non-constant, convert to a RationalFunc, clearing any non-constant
	// coefficient denominators rather than panicking via ToPolyMV.
	return rationalFuncFromPolyOverFieldQuotient(p, polyOne)
}

// parseTrigVarString parses a variable string like "sin(x)" into a TrigFunction
// and its argument. Returns (TrigFunction, argument, true) if successful.
func parseTrigVarString(v string) (TrigFunction, string, bool) {
	// Simple string parsing. Expected format: "func(arg)"
	if len(v) < 5 || v[len(v)-1] != ')' {
		return 0, "", false
	}

	idx := -1
	for i, r := range v {
		if r == '(' {
			idx = i
			break
		}
	}
	if idx == -1 {
		return 0, "", false
	}

	funcName := v[:idx]
	arg := v[idx+1 : len(v)-1]

	switch funcName {
	case "sin":
		return TrigSin, arg, true
	case "cos":
		return TrigCos, arg, true
	case "tan":
		return TrigTan, arg, true
	case "cot":
		return TrigCot, arg, true
	case "sec":
		return TrigSec, arg, true
	case "csc":
		return TrigCsc, arg, true
	case "sinh":
		return TrigSinh, arg, true
	case "cosh":
		return TrigCosh, arg, true
	case "tanh":
		return TrigTanh, arg, true
	case "coth":
		return TrigCoth, arg, true
	}
	return 0, "", false
}

// detectTrigArgScale tries to parse the trig argument as a constant multiple of
// the base variable, e.g., "3*x" or "-2/5*x". Returns the multiplier c in
// arg = c*x and true if successful.
func detectTrigArgScale(arg, baseVar string) (*big.Rat, bool) {
	clean := strings.ReplaceAll(arg, " ", "")

	// Strip balanced outer parentheses
	for strings.HasPrefix(clean, "(") && strings.HasSuffix(clean, ")") {
		clean = clean[1 : len(clean)-1]
	}

	if clean == baseVar {
		return big.NewRat(1, 1), true
	}

	if strings.HasPrefix(clean, "-") {
		if scale, ok := detectTrigArgScale(clean[1:], baseVar); ok {
			return new(big.Rat).Neg(scale), true
		}
	}

	parts := strings.Split(clean, "*")
	if len(parts) != 2 {
		return nil, false
	}

	var coeffPart string
	switch {
	case parts[0] == baseVar:
		coeffPart = parts[1]
	case parts[1] == baseVar:
		coeffPart = parts[0]
	default:
		return nil, false
	}

	coeffPart = strings.Trim(coeffPart, "()")
	scale, ok := new(big.Rat).SetString(coeffPart)
	if !ok {
		return nil, false
	}
	return scale, true
}

// AffineTrigArg represents an affine trig argument of the form a*x + b
type AffineTrigArg struct {
	Scale  *big.Rat // Coefficient a in a*x + b
	Offset *big.Rat // Constant b in a*x + b (nil means 0)
}

// detectAffineTrigArg parses a trig argument as an affine expression a*x + b.
// It handles cases like "x", "2*x", "x+1", "3*x-2", etc.
// Returns the affine parameters and true if successful.
func detectAffineTrigArg(arg, baseVar string) (*AffineTrigArg, bool) {
	clean := strings.ReplaceAll(arg, " ", "")

	// Strip balanced outer parentheses
	for strings.HasPrefix(clean, "(") && strings.HasSuffix(clean, ")") {
		clean = clean[1 : len(clean)-1]
	}

	// Case 1: Just the variable (a=1, b=0)
	if clean == baseVar {
		return &AffineTrigArg{Scale: big.NewRat(1, 1)}, true
	}

	// Try to find + or - at top level (not inside parens)
	// This splits "x+1" into ["x", "+", "1"] or "3*x-2" into ["3*x", "-", "2"]
	depth := 0
	splitPos := -1
	splitOp := byte(0)
	for i := 0; i < len(clean); i++ {
		c := clean[i]
		if c == '(' {
			depth++
		} else if c == ')' {
			depth--
		} else if depth == 0 && i > 0 { // i > 0 to avoid leading minus
			if c == '+' || c == '-' {
				splitPos = i
				splitOp = c
			}
		}
	}

	if splitPos > 0 {
		// Found a top-level + or -
		leftPart := clean[:splitPos]
		rightPart := clean[splitPos+1:]

		// Try to extract scale from left part (should contain baseVar)
		if scale, ok := detectTrigArgScale(leftPart, baseVar); ok {
			// Right part should be a constant
			rightPart = strings.Trim(rightPart, "()")
			offset, ok := new(big.Rat).SetString(rightPart)
			if ok {
				if splitOp == '-' {
					offset = new(big.Rat).Neg(offset)
				}
				return &AffineTrigArg{Scale: scale, Offset: offset}, true
			}
		}

		// Try the other way: right part contains baseVar
		if scale, ok := detectTrigArgScale(rightPart, baseVar); ok {
			if splitOp == '-' {
				// This would be "const - a*x" which is weird but handle it
				scale = new(big.Rat).Neg(scale)
			}
			leftPart = strings.Trim(leftPart, "()")
			offset, ok := new(big.Rat).SetString(leftPart)
			if ok {
				return &AffineTrigArg{Scale: scale, Offset: offset}, true
			}
		}
	}

	// No offset found, try pure scale
	if scale, ok := detectTrigArgScale(clean, baseVar); ok {
		return &AffineTrigArg{Scale: scale}, true
	}

	return nil, false
}

// collectTrigVars walks a RationalFunc and collects all trig function variables
// into the accumulator map.
func collectTrigVars(r *RationalFunc, acc map[TrigFunction]string) {
	if r == nil {
		return
	}

	// Helper to walk PolyMV recursively
	var walk func(*PolyMV)
	walk = func(p *PolyMV) {
		if p == nil {
			return
		}
		if p.Var != "" {
			if tf, arg, ok := parseTrigVarString(p.Var); ok {
				acc[tf] = arg
			}
		}
		// Recurse into coefficients
		for t := p.Head; t != nil; t = t.Next {
			walk(t.Coeff)
		}
	}

	walk(r.Num)
	walk(r.Den)
}

// RewriteTrigToRational performs the Weierstrass substitution of trig functions.
// It scans the variable names in the input polynomials (e.g., "sin(x)")
// and replaces them with Weierstrass rational functions in t = tan(x/2).
//
// This function handles two cases:
//  1. Pure trig case (no extensions): Creates a new field Q(x)(t) with t = tan(x/2)
//  2. Mixed case (existing extensions like exp(x)): Adds tan(x/2) as the FIRST
//     extension and rebuilds the tower, substituting trig inside coefficients.
func RewriteTrigToRational(fNum, fDen *PolyOverField, field *DifferentialField) (*PolyOverField, *PolyOverField, *DifferentialField, error) {
	// 1. Collect all trig functions (deep traversal into coefficients)
	trigFuncs := make(map[TrigFunction]string)
	collectTrigVarsDeep(fNum, trigFuncs)
	collectTrigVarsDeep(fDen, trigFuncs)

	if len(trigFuncs) == 0 {
		return fNum, fDen, field, nil
	}

	// 2. Verify all trig functions use the same argument (e.g., "x" or "3*x")
	var trigArg string
	for _, arg := range trigFuncs {
		if trigArg == "" {
			trigArg = arg
		} else if trigArg != arg {
			return nil, nil, nil, fmt.Errorf("mixed arguments in trig functions not supported: found %s and %s", trigArg, arg)
		}
	}

	if trigArg == "" {
		trigArg = field.BaseVar
	}

	argScale, ok := detectTrigArgScale(trigArg, field.BaseVar)
	if !ok {
		return nil, nil, nil, &NonLinearTrigArgError{Arg: trigArg, BaseVar: field.BaseVar}
	}
	if argScale.Sign() == 0 {
		return nil, nil, nil, &NonLinearTrigArgError{Arg: trigArg, BaseVar: field.BaseVar}
	}

	// 3. Check for circular vs hyperbolic trig (do not mix)
	hasCircular := false
	hasHyperbolic := false
	for tf := range trigFuncs {
		if tf >= TrigSinh {
			hasHyperbolic = true
		} else {
			hasCircular = true
		}
	}
	if hasCircular && hasHyperbolic {
		return nil, nil, nil, fmt.Errorf("cannot mix circular and hyperbolic trig functions in same integrand")
	}

	// Hyperbolic trig functions are rewritten via exp: E = exp(c*x)
	// This avoids the hypertangent (tanh half-angle) path, which is not fully implemented.
	if hasHyperbolic {
		return rewriteHyperbolicToExponential(fNum, fDen, field, trigFuncs, trigArg, argScale)
	}

	tanVar := "u2" // Use u2 for tangent extension (after existing extensions)

	// NEW: Check if integrand is pure polynomial in tan (no sin/cos mixing).
	// In this case, use direct tangent extension t = tan(θ) instead of Weierstrass half-angle.
	// This is simpler and more efficient for integrands like tan³(θ).
	if isPurePolynomialInTan(trigFuncs) && len(field.Extensions) > 0 {
		// Find the argument variable (e.g., "t1" for log(x) when integrating tan(log(x))^3)
		// The trigArg might be "t1" if tan is applied to a previous extension variable
		thetaVar := ""
		var Dtheta *RationalFunc

		// Check if trigArg matches an extension variable
		for _, ext := range field.Extensions {
			if ext.Var == trigArg {
				thetaVar = ext.Var
				Dtheta = ext.Deriv
				break
			}
		}

		// If trigArg is the base variable (e.g., "x"), use D(x) = 1
		if thetaVar == "" && trigArg == field.BaseVar {
			thetaVar = field.BaseVar
			if field.DerivOp != nil && field.DerivOp.VarDeriv != nil {
				Dtheta = field.DerivOp.VarDeriv[field.BaseVar]
			}
			if Dtheta == nil {
				Dtheta = NewRationalOne() // D(x) = 1
			}
		}

		if thetaVar != "" && Dtheta != nil {
			// Use direct tangent extension
			newNum, newDen, _ := rewriteTanDirectCase(fNum, fDen, trigFuncs, tanVar)
			newField := CreateDirectTangentField(field, thetaVar, tanVar, Dtheta)
			return newNum, newDen, newField, nil
		}
	}

	// 4. Build the substitution map (Weierstrass half-angle: tan(θ) → 2t/(1-t²))
	subs := buildTrigSubstitutionMap(trigFuncs, tanVar)

	// 5. Handle the two cases: with or without existing extensions
	if len(field.Extensions) == 0 {
		// Pure trig case: simple Weierstrass substitution
		return rewriteTrigPureCase(fNum, fDen, trigFuncs, tanVar, field.BaseVar, argScale, false)
	}

	// 6. Mixed case: existing extensions (e.g., exp(x))
	// We need to:
	// a) Substitute trig functions in the coefficients of fNum and fDen
	// b) Create a new field tower with tan(x/2) as the innermost extension
	// c) Rebuild existing extensions on top

	// Substitute trig in coefficients of fNum
	newNum, err := substituteTrigInPolyOverField(fNum, subs, tanVar)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to substitute trig in numerator: %w", err)
	}

	// Substitute trig in coefficients of fDen
	newDen, err := substituteTrigInPolyOverField(fDen, subs, tanVar)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to substitute trig in denominator: %w", err)
	}

	// 7. Create the new field tower: Q(x)(t_tan)(existing extensions...)
	newField := createFieldWithTrigBase(field, tanVar, field.BaseVar, argScale, false)

	return newNum, newDen, newField, nil
}

func rewriteHyperbolicToExponential(
	fNum, fDen *PolyOverField,
	field *DifferentialField,
	trigFuncs map[TrigFunction]string,
	trigArg string,
	argScale *big.Rat,
) (*PolyOverField, *PolyOverField, *DifferentialField, error) {
	if field == nil {
		return nil, nil, nil, fmt.Errorf("rewriteHyperbolicToExponential: nil field")
	}
	if len(field.Extensions) != 0 {
		return nil, nil, nil, fmt.Errorf("hyperbolic trig rewrite via exp is only supported with no existing extensions")
	}
	if argScale == nil {
		return nil, nil, nil, fmt.Errorf("hyperbolic trig functions with non-linear argument %q are not supported", trigArg)
	}

	// Build new field: K = Q(x)(E), E = exp(c*x)
	baseVar := field.BaseVar
	newField := NewDifferentialField(baseVar)

	expVar := "E"
	if expVar == baseVar {
		expVar = "E1"
	}
	operand := NewRationalFunc(NewPolyVar(baseVar), polyOne).Mul(NewRationalConst(argScale))
	if err := newField.AddExpExtension(operand, expVar); err != nil {
		return nil, nil, nil, fmt.Errorf("rewriteHyperbolicToExponential: failed to add exp extension: %w", err)
	}

	// Substitute hyperbolic trig variables in the full rational function f = fNum/fDen.
	numRF := polyOverFieldToRationalFuncSingle(fNum)
	denRF := polyOverFieldToRationalFuncSingle(fDen)
	f := numRF.Div(denRF)

	subs := buildHyperbolicExpSubstitutionMap(trigFuncs, expVar)
	fSub, err := substituteInRational(f, subs)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("rewriteHyperbolicToExponential: substitution failed: %w", err)
	}

	// Convert back to PolyOverField in expVar (E is lexicographically smallest).
	numPoly := convertPolyMVToPolyOverField(fSub.Num, expVar)
	denPoly := convertPolyMVToPolyOverField(fSub.Den, expVar)

	return numPoly, denPoly, newField, nil
}

func buildHyperbolicExpSubstitutionMap(trigFuncs map[TrigFunction]string, expVar string) map[string]*RationalFunc {
	subs := make(map[string]*RationalFunc)
	if len(trigFuncs) == 0 || expVar == "" {
		return subs
	}

	E := NewPolyVar(expVar)
	E2 := E.Mul(E)
	two := NewPolyConst(big.NewRat(2, 1))
	twoE := E.Mul(two)

	if argVar, ok := trigFuncs[TrigSinh]; ok {
		// sinh(x) = (E - E^{-1})/2 = (E^2 - 1)/(2E)
		subs[fmt.Sprintf("sinh(%s)", argVar)] = NewRationalFunc(E2.Sub(polyOne), twoE)
	}
	if argVar, ok := trigFuncs[TrigCosh]; ok {
		// cosh(x) = (E + E^{-1})/2 = (E^2 + 1)/(2E)
		subs[fmt.Sprintf("cosh(%s)", argVar)] = NewRationalFunc(E2.Add(polyOne), twoE)
	}
	if argVar, ok := trigFuncs[TrigTanh]; ok {
		// tanh(x) = (E - E^{-1})/(E + E^{-1}) = (E^2 - 1)/(E^2 + 1)
		subs[fmt.Sprintf("tanh(%s)", argVar)] = NewRationalFunc(E2.Sub(polyOne), E2.Add(polyOne))
	}
	if argVar, ok := trigFuncs[TrigCoth]; ok {
		// coth(x) = 1/tanh(x) = (E^2 + 1)/(E^2 - 1)
		subs[fmt.Sprintf("coth(%s)", argVar)] = NewRationalFunc(E2.Add(polyOne), E2.Sub(polyOne))
	}

	return subs
}

// collectTrigVarsDeep performs deep traversal to collect all trig function variables
// from a PolyOverField, including inside coefficients.
func collectTrigVarsDeep(p *PolyOverField, acc map[TrigFunction]string) {
	if p == nil {
		return
	}

	// Check main variable
	if p.Var != "" {
		if tf, arg, ok := parseTrigVarString(p.Var); ok {
			acc[tf] = arg
		}
	}

	// Check constant coefficient
	if p.Const != nil {
		collectTrigVars(p.Const, acc)
	}

	// Check term coefficients
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			collectTrigVars(term.Coeff, acc)
		}
	}
}

// buildTrigSubstitutionMap creates a map from "sin(x)" -> RationalFunc for substitution.
func buildTrigSubstitutionMap(trigFuncs map[TrigFunction]string, tanVar string) map[string]*RationalFunc {
	subs := make(map[string]*RationalFunc)

	if argVar, ok := trigFuncs[TrigSin]; ok {
		subs[fmt.Sprintf("sin(%s)", argVar)] = SinToWeierstrass(tanVar)
	}
	if argVar, ok := trigFuncs[TrigCos]; ok {
		subs[fmt.Sprintf("cos(%s)", argVar)] = CosToWeierstrass(tanVar)
	}
	if argVar, ok := trigFuncs[TrigTan]; ok {
		subs[fmt.Sprintf("tan(%s)", argVar)] = TanToWeierstrass(tanVar)
	}
	if argVar, ok := trigFuncs[TrigCot]; ok {
		t := TanToWeierstrass(tanVar)
		subs[fmt.Sprintf("cot(%s)", argVar)] = NewRationalFunc(t.Den, t.Num)
	}
	if argVar, ok := trigFuncs[TrigSec]; ok {
		c := CosToWeierstrass(tanVar)
		subs[fmt.Sprintf("sec(%s)", argVar)] = NewRationalFunc(c.Den, c.Num)
	}
	if argVar, ok := trigFuncs[TrigCsc]; ok {
		s := SinToWeierstrass(tanVar)
		subs[fmt.Sprintf("csc(%s)", argVar)] = NewRationalFunc(s.Den, s.Num)
	}

	return subs
}

// rewriteTrigPureCase handles the simple case with no existing extensions.
func rewriteTrigPureCase(fNum, fDen *PolyOverField, trigFuncs map[TrigFunction]string, tanVar, baseVar string, argScale *big.Rat, isHyperbolic bool) (*PolyOverField, *PolyOverField, *DifferentialField, error) {
	// Convert to RationalFuncs
	numRF := polyOverFieldToRationalFuncSingle(fNum)
	denRF := polyOverFieldToRationalFuncSingle(fDen)

	// Perform substitution
	newNumRF, _, err := SubstituteTrigFunctions(numRF, trigFuncs, tanVar, argScale)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to substitute numerator: %w", err)
	}

	newDenRF, _, err := SubstituteTrigFunctions(denRF, trigFuncs, tanVar, argScale)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("failed to substitute denominator: %w", err)
	}

	// Create new field
	newField := CreateHypertangentField(baseVar, tanVar, isHyperbolic, argScale)

	// Construct final polynomials
	finalNum := newNumRF.Num.Mul(newDenRF.Den)
	finalDen := newNumRF.Den.Mul(newDenRF.Num)

	numPoly := convertPolyMVToPolyOverField(finalNum, tanVar)
	denPoly := convertPolyMVToPolyOverField(finalDen, tanVar)

	if denPoly.IsOne() {
		return numPoly, NewPolyOverFieldConst(rationalOne), newField, nil
	}

	return numPoly, denPoly, newField, nil
}

// substituteTrigInPolyOverField recursively substitutes trig functions in a PolyOverField.
// It preserves the polynomial structure but transforms the RationalFunc coefficients.
func substituteTrigInPolyOverField(p *PolyOverField, subs map[string]*RationalFunc, tanVar string) (*PolyOverField, error) {
	if p == nil {
		return nil, nil
	}

	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Check if main variable itself is a trig function (shouldn't happen in mixed case)
	mainVar := p.Var
	if mainVar != "" {
		if _, _, ok := parseTrigVarString(mainVar); ok {
			// The polynomial is IN a trig variable - this is an error in mixed case
			return nil, fmt.Errorf("unexpected: polynomial in trig variable %s in mixed case", mainVar)
		}
	}

	// Handle constant polynomial
	if mainVar == "" {
		if p.Const != nil {
			newConst, err := substituteInRational(p.Const, subs)
			if err != nil {
				return nil, err
			}
			return NewPolyOverFieldConst(newConst), nil
		}
		return NewPolyOverFieldZero(), nil
	}

	// Handle non-constant polynomial: transform each coefficient
	// Allocate a fresh polynomial to avoid mutating the zero singleton.
	result := &PolyOverField{
		Var:   mainVar,
		Head:  nil,
		Const: rationalZero,
	}

	// Transform constant coefficient
	if p.Const != nil {
		newConst, err := substituteInRational(p.Const, subs)
		if err != nil {
			return nil, err
		}
		result.Const = newConst
	}

	// Transform term coefficients
	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff != nil {
			newCoeff, err := substituteInRational(term.Coeff, subs)
			if err != nil {
				return nil, err
			}
			// Create new term
			newTerm := NewPolyOverFieldMonomial(mainVar, newCoeff, term.Exp)
			result = result.Add(newTerm)
		}
	}

	return result, nil
}

// createFieldWithTrigBase creates a new field tower with tan(x/2) as the first extension,
// followed by all the existing extensions from the original field.
func createFieldWithTrigBase(origField *DifferentialField, tanVar, baseVar string, argScale *big.Rat, isHyperbolic bool) *DifferentialField {
	// Create base field with tan(x/2) as first extension
	newField := CreateHypertangentField(baseVar, tanVar, isHyperbolic, argScale)

	// Copy existing extensions on top while preserving order
	for _, ext := range origField.Extensions {
		switch ext.Type {
		case ExtensionExp:
			_ = newField.AddExpExtension(ext.Operand, ext.Var)
		case ExtensionLog:
			_ = newField.AddLogExtension(ext.Operand, ext.Var)
		case ExtensionTan:
			_, _, _ = newField.AddTanExtension(ext.Operand, ext.Var)
		case ExtensionAlgebraic:
			newField.AddAlgebraicExtension(ext.MinimalPoly, ext.Var)
		default:
			// fallback clone
			newField.Extensions = append(newField.Extensions, ext)
			newField.DerivOp.VarDeriv[ext.Var] = ext.Deriv
		}
	}

	return newField
}
