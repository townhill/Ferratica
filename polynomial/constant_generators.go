package polynomial

// Generators of the tower that are constants (Ferratica-s180n).
//
// The builder adjoins tan(c) for a constant c, and arctan(c), arcsin(c), ..., as a generator t with Dt = 0 and not as a
// constant symbol: sin(2) and sin(1) are written with u1 = tan(1) and u2 = tan(1/2). Such a t is a name for a value, like
// every other constant of the builder, and a proof that treats it as an indeterminate can fail at that value.
//
//	1/(sin(2) - 2*sin(1)*cos(1) + x*log(x))
//
// has a residue that is not constant for indeterminates u1 and u2, and the integral log(log(x)) at u1 = 2*u2/(1 - u2^2).
// The proofs skipped every generator of the tower, so this integral was "proved" non-elementary.
//
// The rule is the one of the other builder constants (ParameterRegistry.IndeterminatesAtTheirValues): the values must be
// known to be algebraically independent over the algebraic closure of Q(params). What is known here:
//
//  1. ONE VALUE. For r rational and not 0, tan(r) is transcendental, and so is each value y != 0 of an inverse circular
//     function at r: otherwise tan(y), sin(y) or cos(y), which is r or 1/r, would be transcendental (Lindemann: exp(z) is
//     transcendental for algebraic z != 0). For g in Q(params) not constant, tan(g) and the inverse functions of g are
//     transcendental over C(params) by the same argument with functions: exp(2*i*g) is not algebraic, and an algebraic y
//     with tan(y) = g would make g transcendental, or constant when y is.
//  2. SEVERAL TANGENTS of functions g_1, ..., g_n of the parameters are algebraically independent over C(params) when no
//     combination of the g_j with rational coefficients, not all 0, is a constant. For one parameter p this is Bronstein's
//     Corollary 9.3.2(iv), printed p.290 (Bronstein/Images/Chapter 9/page_306.png), over R(p) with D = d/dp (the corollary
//     needs sqrt(-1) outside the field, p.289): (9.15) has no solution, so by Theorem 5.10.1 (pp.164-165) each tan(g_j) is a
//     monomial over the field of the ones before it, with the same constants. They are then independent over C(p) too, which
//     is algebraic over R(p). For several parameters restrict them to a line p = p0 + s*v. Each rational combination of the
//     g_j that is not constant is constant only on the lines of a proper closed set, there are countably many combinations,
//     and countably many such sets do not cover the lines: on some line none is constant, and a relation between the
//     tangents would restrict to one there.
//  3. C contains every number, so one transcendental number may be added to the tangents of 2.
//
// All this is about the field element. That it is the integrand, with the principal roots, is checked separately
// (proof_reads_integrand.go).
//
// CLAUDE.md §7 override (scope): everything else is unknown and declines. Two numbers such as tan(1) and pi are not known to
// be independent (Schanuel's conjecture), tan(1) and tan(2) are not independent at all, and a value whose argument holds
// another constant (tan(pi/7) is algebraic) or an algebraic number is not classified. A decline withholds a proof, never an
// answer.

// constantGenerators returns the generators of field, other than the algebraic ones, whose derivative under D is 0. The
// symbol of a function whose derivative is not in the field (Extension.OpenDerivative) is not a constant.
func constantGenerators(field *DifferentialField, D *DiffOperator) map[string]*Extension {
	constants := map[string]*Extension{}
	if field == nil || D == nil {
		return constants
	}
	for _, ext := range field.Extensions {
		if ext == nil || ext.Type == ExtensionAlgebraic || ext.OpenDerivative {
			continue
		}
		if dt := D.VarDeriv[ext.Var]; dt == nil || dt.IsZero() || IsZeroInField(dt, field) {
			constants[ext.Var] = ext
		}
	}
	return constants
}

// constantGeneratorValue says what is known about the value of a constant generator.
type constantGeneratorValue int

const (
	constantValueUnknown       constantGeneratorValue = iota
	constantValueNumber                               // a transcendental number
	constantValueTangent                              // tan(g), g in Q(params) not constant
	constantValueOtherFunction                        // another function of the parameters, transcendental over C(params)
)

// constantGeneratorValueOf classifies the value of the constant generator ext by point 1 above.
func constantGeneratorValueOf(ext *Extension, params *ParameterRegistry) constantGeneratorValue {
	inverse := false
	switch ext.Type {
	case ExtensionTan:
	case ExtensionArctan, ExtensionArccot, ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc:
		inverse = true
	default:
		return constantValueUnknown
	}
	if ext.Operand == nil {
		return constantValueUnknown
	}
	arg := ext.Operand.Simplify()
	if arg == nil || arg.Num == nil || arg.Den == nil || arg.Den.IsZero() {
		return constantValueUnknown
	}
	if r, isNumber := rationalFuncAsRat(arg); isNumber {
		// arccos(1) = arcsec(1) = 0. The argument 0 is a zero of tan, arctan and arcsin and undefined for the others, except
		// arccos(0) = pi/2 and arccot(0), which the builder writes with pi or not at all.
		vanishes := r.Sign() == 0 || (ext.Type == ExtensionArccos || ext.Type == ExtensionArcsec) && r.IsInt() && r.Num().IsInt64() && r.Num().Int64() == 1
		if vanishes {
			return constantValueUnknown
		}
		return constantValueNumber
	}
	vars := map[string]bool{}
	addRationalFuncVariables(arg, vars)
	if len(vars) == 0 {
		return constantValueUnknown
	}
	for v := range vars {
		if !params.IsDeclared(v) {
			return constantValueUnknown
		}
	}
	if inverse {
		return constantValueOtherFunction
	}
	return constantValueTangent
}

// indeterminatesAtTheirValues is ParameterRegistry.IndeterminatesAtTheirValues for names that may include constant
// generators of the tower: it reports whether the values the names stand for are known to be algebraically independent
// over the algebraic closure of Q(params).
func (df *DifferentialField) indeterminatesAtTheirValues(names []string) bool {
	if df == nil {
		return len(names) == 0
	}
	generators := constantGenerators(df, df.DerivOp)
	seen := map[string]bool{}
	var others []string        // constant symbols of the registry
	var angles []*RationalFunc // the angles of the tangents of functions of the parameters
	numbers, functions := 0, 0 // transcendental numbers, and functions other than those tangents
	for _, name := range names {
		if seen[name] {
			continue
		}
		seen[name] = true
		ext, isGenerator := generators[name]
		if !isGenerator {
			if !df.FreeParameters.IsDeclared(name) {
				others = append(others, name)
			}
			continue
		}
		switch constantGeneratorValueOf(ext, df.FreeParameters) {
		case constantValueNumber:
			numbers++
		case constantValueTangent:
			angles = append(angles, ext.Operand.Simplify())
		case constantValueOtherFunction:
			functions++
		default:
			return false
		}
	}
	if !df.FreeParameters.IndeterminatesAtTheirValues(others) {
		return false
	}
	if len(others)+numbers+functions > 1 {
		return false
	}
	if len(angles) == 0 {
		return true
	}
	// With tangents of functions the one other constant must be a number: log(a) is not covered by point 3.
	if functions > 0 || len(others) == 1 && !df.FreeParameters.isTranscendentalNumber(others[0]) {
		return false
	}
	return independentOverQ(append(append([]*RationalFunc{}, angles...), rationalOne))
}
