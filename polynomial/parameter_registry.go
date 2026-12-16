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
	return &ParameterRegistry{declared: declared, builder: map[string]bool{}, values: map[string]dependentLogConstantClass{}, logArgs: map[string]*big.Rat{}}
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
	return &ParameterRegistry{declared: declared, builder: r.builder, values: r.values, logArgs: r.logArgs}
}

// noteBuilderConstant records a name the builder gave to one of its constants.
func (r *ParameterRegistry) noteBuilderConstant(name string) {
	if r != nil && name != "" {
		r.builder[name] = true
	}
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
