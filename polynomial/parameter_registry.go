package polynomial

import (
	"maps"
	"math/big"
	"sort"

	"ferratica/ast"
)

// ParameterRegistry tells the declared free parameters of a problem from the constants the
// builder names for numbers (log 2, pi, exp(1), log c, exp(log a + log 2), ...), which share
// DerivOp.ConstantVars with them (Ferratica-jxnaf).
//
// The declared parameters are indeterminates: algebraically independent over Q. NOTHING is
// assumed about the builder constants: they can be related to each other
// (log 6 = log 2 + log 3) and to the parameters they are built from (exp(log a + log 2) = 2*a).
// A proof may therefore split an identity by monomials in the declared parameters only when the
// identity contains no other constant symbol.
//
// The one exception is a dependent-log constant c = log(a) − Σ r_i t_i, whose possible values the
// builder works out when it creates it (dependentLogConstantClass, builder.go); the registry keeps
// that class so that a proof on a field derived from the builder's can read it (Ferratica-i4zj5).
//
// Fail-safe by construction: a nil registry or a missing name makes Declared smaller, never
// larger, a declared name the builder also used for one of its constants is not declared, and a
// constant without a recorded class has the unknown class. One registry is shared by a builder,
// its field and every field derived from it; only the builder writes to it.
type ParameterRegistry struct {
	declared map[string]bool                      // the builder's Parameters map, shared
	builder  map[string]bool                      // names the builder gave to its own constants
	values   map[string]dependentLogConstantClass // the values of the dependent-log constants among them
	logArgs  map[string]*big.Rat                  // r for the constants that stand for Log(r), r rational (Ferratica-qt94p)
	numbers  map[string]bool                      // the constants that stand for pi or e (Ferratica-k4jxt)
}

// NewParameterRegistry returns a registry declaring the given names.
func NewParameterRegistry(names ...string) *ParameterRegistry {
	declared := make(map[string]bool, len(names))
	for _, n := range names {
		declared[n] = true
	}
	return newParameterRegistrySharing(declared)
}

func newParameterRegistrySharing(declared map[string]bool) *ParameterRegistry {
	return &ParameterRegistry{declared: declared, builder: map[string]bool{}, values: map[string]dependentLogConstantClass{}, logArgs: map[string]*big.Rat{}, numbers: map[string]bool{}}
}

// IsDeclared reports that name is a declared free parameter and not a builder constant.
func (r *ParameterRegistry) IsDeclared(name string) bool {
	return r != nil && r.declared[name] && !r.builder[name]
}

// Declared returns the declared free parameters, sorted.
func (r *ParameterRegistry) Declared() []string {
	if r == nil {
		return nil
	}
	var out []string
	for name := range r.declared {
		if r.IsDeclared(name) {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

// declaring returns the registry with the free symbols of e declared as well: a route that builds its field without
// declared parameters integrates with every symbol of the integrand an indeterminate. The names of constants (i, e, pi) and
// the builder's own stay undeclared, and a nil registry stays nil.
func (r *ParameterRegistry) declaring(e ast.Expr, variable string) *ParameterRegistry {
	if r == nil {
		return nil
	}
	declared := maps.Clone(r.declared)
	if declared == nil {
		declared = map[string]bool{}
	}
	for _, name := range extractSymbolicParams(e, variable) {
		if !eppConstantNames[name] {
			declared[name] = true
		}
	}
	return &ParameterRegistry{declared: declared, builder: r.builder, values: r.values, logArgs: r.logArgs, numbers: r.numbers}
}

// noteBuilderConstant records a name the builder gave to one of its constants.
func (r *ParameterRegistry) noteBuilderConstant(name string) {
	if r != nil && name != "" {
		r.builder[name] = true
	}
}

// noteTranscendentalNumber records that the builder constant name stands for pi, for e or for exp(r)
// with r rational and not 0, numbers known to be transcendental (Lindemann).
func (r *ParameterRegistry) noteTranscendentalNumber(name string) {
	if r == nil || name == "" || !r.builder[name] {
		return
	}
	if r.numbers == nil {
		r.numbers = map[string]bool{}
	}
	r.numbers[name] = true
}

// IndeterminatesAtTheirValues reports whether a polynomial statement over the algebraic numbers,
// computed with the constant symbols names as independent indeterminates, holds at the values the
// symbols stand for: an identity always does, and so does "this expression is not zero" exactly
// when the values are algebraically independent (Ferratica-k4jxt).
//
// Declared parameters are indeterminates by definition. Of the builder's constants nothing is
// assumed (see the type's comment: log 6 = log 2 + log 3, exp(1) = e), so at most ONE may occur,
// and only one whose value is known to be transcendental over the algebraic numbers and the
// parameters: pi, e, exp(r) or log(r), r rational, other than 1 (Lindemann-Weierstrass: e^a
// is transcendental for algebraic a != 0), or a dependent-log constant of the transcendental
// class. A nil registry knows nothing and accepts only an empty list.
func (r *ParameterRegistry) IndeterminatesAtTheirValues(names []string) bool {
	var builderConstants []string
	seen := map[string]bool{}
	for _, name := range names {
		if seen[name] || r.IsDeclared(name) {
			continue
		}
		seen[name] = true
		builderConstants = append(builderConstants, name)
	}
	switch len(builderConstants) {
	case 0:
		return true
	case 1:
		c := builderConstants[0]
		if r.isTranscendentalNumber(c) {
			return true
		}
		if class, dependent := r.dependentLogConstantClassOf(c); dependent && class == dependentLogConstantTranscendental {
			return true
		}
	}
	return false
}

// isTranscendentalNumber reports whether the builder constant name is known to stand for a transcendental number: pi, e,
// exp(r), or log(r) with r != 1, r rational and not 0 (Lindemann).
func (r *ParameterRegistry) isTranscendentalNumber(name string) bool {
	if r == nil || !r.builder[name] {
		return false
	}
	if r.numbers[name] {
		return true
	}
	arg, isLog := r.logOfRationalArg(name)
	return isLog && arg.Sign() != 0 && arg.Cmp(big.NewRat(1, 1)) != 0
}

// noteDependentLogConstant records the class of the values of a dependent-log constant the builder
// created under name (FieldBuilder.dependentLogWithConstant).
func (r *ParameterRegistry) noteDependentLogConstant(name string, class dependentLogConstantClass) {
	if r != nil && name != "" && r.builder[name] {
		if r.values == nil {
			r.values = map[string]dependentLogConstantClass{}
		}
		r.values[name] = class
	}
}

// noteLogOfRational records that the builder constant name stands for the principal logarithm
// Log(r) of the rational number r (FieldBuilder.ensureLogOfRationalConstant).
func (r *ParameterRegistry) noteLogOfRational(name string, arg *big.Rat) {
	if r == nil || name == "" || arg == nil || !r.builder[name] {
		return
	}
	if r.logArgs == nil {
		r.logArgs = map[string]*big.Rat{}
	}
	r.logArgs[name] = new(big.Rat).Set(arg)
}

// logOfRationalArg returns r when the builder constant name stands for Log(r) with r rational, and
// false for any other name.
func (r *ParameterRegistry) logOfRationalArg(name string) (*big.Rat, bool) {
	if r == nil || !r.builder[name] {
		return nil, false
	}
	arg, ok := r.logArgs[name]
	if !ok || arg == nil {
		return nil, false
	}
	return new(big.Rat).Set(arg), true
}

// dependentLogConstantClassOf returns the class of the values of the dependent-log constant name,
// and false when name is not one (a declared parameter, another builder constant, or a name the
// registry never saw).
func (r *ParameterRegistry) dependentLogConstantClassOf(name string) (dependentLogConstantClass, bool) {
	if r == nil || !r.builder[name] {
		return dependentLogConstantUnknown, false
	}
	class, ok := r.values[name]
	return class, ok
}
