package polynomial

import (
	"fmt"
	"strings"
	"sync"

	"ferratica/ast"
)

// builder_rootof.go: the field builder's RootOf generator (Ferratica-mjcof). The call is
// validated by parseRootOfGenerator (rootof_generator.go); the generator is then adjoined with
// AddAlgebraicExtension, whose derivation is the implicit Dy = -P_x/P_y, and printed back as the
// same RootOf text through VarToExpr.
//
// Algebraic NUMBERS beside the generator (Ferratica-10zte). Trager's residues live in a
// constant field L = Q(alpha_1, ..., alpha_k), so an answer such as the one for y/x on y^5 + y = x
// prints (-1)^(1/4), sqrt(2) or i next to RootOf. Reading it back adjoins those numbers, before or
// after y, and the tower is a field only if P stays irreducible over L(x). parseRootOfGenerator
// proves P irreducible over Q(x) only, and that is not enough: y^2 - 2*x^2 is irreducible over Q(x)
// and splits over Q(sqrt(2))(x). The certificate used here is ABSOLUTE irreducibility
// (IsAbsolutelyIrreducibleBivariate):
//   - Trager Ch.3 Thm 3.4 (printed p.259): P irreducible over Q is absolutely irreducible iff it is
//     irreducible over every finite algebraic extension of Q, iff Q is algebraically closed in
//     Q(x, y); over L(x) by Gauss's lemma (same page).
//   - Lemma 3.2 (p.258): with Q algebraically closed in Q(x, y), [Q(x, y)(alpha) : Q(x, y)] =
//     [Q(alpha) : Q]. So a constant adjoined AFTER y keeps its degree, and the tower
//     Q(x)[y, alpha_1, ..., alpha_k]/(P, m_1, ..., m_k) is L(x)[y]/(P) whichever order the builder
//     used. The generator brings no failure mode of its own: the tower is a field exactly when the
//     builder's constants form one, as in every tower without a RootOf.
// Only NUMERIC constants qualify (rootOfCompanionConstants): a radical of a parameter, of x or of
// another generator is still refused (errRootOfTower), since Thm 3.4 speaks of algebraic
// extensions of Q. Declared parameters themselves are transcendental over Q(alpha)(x), which is
// algebraically closed in Q(alpha)(x)(params) (Lemma 3.1, p.258), so Lemma 3.2 applies to them too.

// buildRootOf returns the generator of RootOf(P, y[, x0, a, b]).
func (fb *FieldBuilder) buildRootOf(c *ast.CallExpr) (*RationalFunc, error) {
	gen, err := parseRootOfGenerator(c, fb.baseVar)
	if err != nil {
		return nil, err
	}
	if fb.Parameters[gen.bound] {
		return nil, rootOfErrorf("the bound symbol %s is also a declared parameter; rename it", gen.bound)
	}
	if gen.isRational() {
		// deg_y = 1: the branch IS the rational function -P_0/P_1, already in Q(x).
		return gen.rationalValue(), nil
	}
	key := gen.cacheKey()
	if varName, ok := fb.ExprMap[key]; ok {
		return NewRationalFunc(NewPolyVar(varName), polyOne), nil
	}
	// Only numeric constants may precede the generator, and then P must be absolutely irreducible
	// (file header). A constant adjoined later is checked by rootOfAlgebraicIsolationError.
	constants, ok := fb.rootOfCompanionConstants("")
	if !ok {
		return nil, errRootOfTower
	}
	if err := gen.constantsError(fb.rootOfConstantDisplays(constants)); err != nil {
		return nil, err
	}
	genVar := fb.NextVarName("y")
	for genVar == gen.bound || genVar == fb.baseVar || fb.Parameters[genVar] || fb.Field.Contains(genVar) {
		genVar = fb.NextVarName("y")
	}
	if err := fb.Field.AddAlgebraicExtension(gen.monicMinimalPoly(genVar), genVar); err != nil {
		return nil, rootOfErrorf("adjoining %s: %v", gen.display(), err)
	}
	fb.ExprMap[key] = genVar
	fb.VarToExpr[genVar] = ExtensionInfo{FuncName: rootOfFuncName, ArgStr: gen.argText}
	if fb.rootOfGenerators == nil {
		fb.rootOfGenerators = make(map[string]*rootOfGenerator)
	}
	fb.rootOfGenerators[genVar] = gen
	return NewRationalFunc(NewPolyVar(genVar), polyOne), nil
}

// rootOfCompanionConstants lists the algebraic generators of the field other than the RootOf
// generator rootVar ("" for none yet) when every one of them is a numeric constant: a member of
// Const(K) (the imaginary unit, a promoted radical) or a tower generator such as sqrt(2), whose
// minimal polynomial involves only itself and the numeric constants before it. ok is false when
// some algebraic generator is not one (a radical of x or of a parameter, a second RootOf).
func (fb *FieldBuilder) rootOfCompanionConstants(rootVar string) (names []string, ok bool) {
	if fb == nil || fb.Field == nil {
		return nil, true
	}
	known := make(map[string]bool)
	if fb.Field.ConstField != nil {
		for _, ac := range fb.Field.ConstField.AlgebraicConstants {
			name := algebraicConstantVariable(ac)
			if name == "" {
				return nil, false
			}
			for _, v := range collectPolyVariables(ac.MinimalPoly) {
				if v != name && !known[v] {
					return nil, false
				}
			}
			known[name] = true
			names = append(names, name)
		}
	}
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.Var == rootVar {
			continue
		}
		if fb.isRootOfGeneratorVar(ext.Var) || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 1 {
			return nil, false
		}
		vars := make(map[string]bool)
		collectPolyOverFieldCoeffVars(ext.MinimalPoly, vars)
		for v := range vars {
			if v != ext.Var && !known[v] {
				return nil, false
			}
		}
		known[ext.Var] = true
		names = append(names, ext.Var)
	}
	return names, true
}

// rootOfAbsoluteCertificate is the verdict of IsAbsolutelyIrreducibleBivariate on a generator's
// minimal polynomial: certified, or the reason it is not.
type rootOfAbsoluteCertificate struct {
	certified bool
	reason    string
}

// rootOfAbsoluteCertificates memoizes the certificate per minimal polynomial, spelled with its own
// x and bound names and without the selector: the verdict is a pure function of P, and the builder
// asks for it at every Build of an answer. The names stay in the key because the cached reason
// quotes P as the error text prints it.
var rootOfAbsoluteCertificates sync.Map // string -> rootOfAbsoluteCertificate

// absoluteIrreducibility certifies that the generator's minimal polynomial is absolutely
// irreducible (Trager Ch.3 Thm 3.4, printed p.259; file header). Not certified covers both a proof
// that P splits over a number field and an undecided test: either way the generator declines to
// share the field with algebraic constants.
func (g *rootOfGenerator) absoluteIrreducibility() rootOfAbsoluteCertificate {
	key := g.minimal.format(g.xName, g.bound)
	if cached, ok := rootOfAbsoluteCertificates.Load(key); ok {
		return cached.(rootOfAbsoluteCertificate)
	}
	cert := rootOfAbsoluteCertificate{certified: true}
	abs, err := IsAbsolutelyIrreducibleBivariate(g.minimal.toPolyOverField(g.xName, g.bound), g.xName, g.bound)
	switch {
	case err != nil:
		cert = rootOfAbsoluteCertificate{reason: "its absolute irreducibility is not proved: " + err.Error()}
	case !abs:
		cert = rootOfAbsoluteCertificate{reason: "it is not absolutely irreducible (it splits over a number field)"}
	}
	rootOfAbsoluteCertificates.Store(key, cert)
	return cert
}

// constantsError is nil when the generator may share the field with the numeric constants named
// (none, or P absolutely irreducible), and an error naming them otherwise.
func (g *rootOfGenerator) constantsError(constants []string) error {
	if len(constants) == 0 {
		return nil
	}
	cert := g.absoluteIrreducibility()
	if cert.certified {
		return nil
	}
	return rootOfErrorf("%s shares the field with the algebraic number(s) %s, which keeps Q(%s)[%s]/(P) a field only when P is absolutely irreducible (Trager Ch.3 Thm 3.4, p.259); P = %s: %s",
		g.display(), strings.Join(constants, ", "), g.xName, g.bound, g.minimal.format(g.xName, g.bound), cert.reason)
}

// rootOfGeneratorVars lists the builder's RootOf generators.
func (fb *FieldBuilder) rootOfGeneratorVars() []string {
	var out []string
	if fb == nil || fb.Field == nil {
		return nil
	}
	for _, ext := range fb.Field.Extensions {
		if ext == nil {
			continue
		}
		if info, ok := fb.VarToExpr[ext.Var]; ok && info.FuncName == rootOfFuncName {
			out = append(out, ext.Var)
		}
	}
	return out
}

// rootOfAlgebraicIsolationError is errRootOfTower when the builder holds a RootOf generator beside
// another algebraic generator that is not a numeric constant (adjoined after it: buildRootOf refuses
// one before it), and the constants error when numeric constants share the field with a generator
// whose P is not proved absolutely irreducible (file header). A transcendental generator is allowed:
// P irreducible over Q(x) stays irreducible over a purely transcendental extension of Q(x), since
// Q(x) is algebraically closed in it.
func (fb *FieldBuilder) rootOfAlgebraicIsolationError() error {
	vars := fb.rootOfGeneratorVars()
	if len(vars) == 0 {
		return nil
	}
	if len(vars) > 1 {
		return errRootOfTower
	}
	constants, ok := fb.rootOfCompanionConstants(vars[0])
	if !ok {
		return errRootOfTower
	}
	if len(constants) == 0 {
		return nil
	}
	gen := fb.rootOfGenerators[vars[0]]
	if gen == nil {
		// The generator was not adjoined by buildRootOf, so its polynomial is unknown here.
		return errRootOfTower
	}
	return gen.constantsError(fb.rootOfConstantDisplays(constants))
}

// rootOfConstantDisplays spells the numeric constants named as the user wrote them (sqrt(2), not c1).
func (fb *FieldBuilder) rootOfConstantDisplays(names []string) []string {
	out := make([]string, len(names))
	for i, name := range names {
		out[i] = fb.FormatWithSubstitution(name)
	}
	return out
}

// rootOfCompanionConstantVars spells the numeric constants beside the field's RootOf generator, for
// the trace; nil when there is none or the field is refused.
func (fb *FieldBuilder) rootOfCompanionConstantVars() []string {
	vars := fb.rootOfGeneratorVars()
	if len(vars) != 1 {
		return nil
	}
	constants, ok := fb.rootOfCompanionConstants(vars[0])
	if !ok {
		return nil
	}
	return fb.rootOfConstantDisplays(constants)
}

// rootOfOnlyGeneratorError requires the field of an integrand to be Q(x)(y) with y the single RootOf
// generator: the algebraic function fields of Trager's algorithm. A RootOf integrand with another
// generator (exp, log, trig, ...) is declined (CLAUDE.md §7: the mixed towers would need the
// structure theorems over an algebraic generator below a transcendental one).
func (fb *FieldBuilder) rootOfOnlyGeneratorError() error {
	vars := fb.rootOfGeneratorVars()
	if len(vars) == 0 {
		return nil
	}
	if err := fb.rootOfAlgebraicIsolationError(); err != nil {
		return err
	}
	for _, ext := range fb.Field.Extensions {
		if ext != nil && ext.Var != vars[0] {
			return fmt.Errorf("RootOf: an integrand with a RootOf generator may contain only rational functions of %s and that generator for now; %s is another generator (%s)",
				fb.baseVar, ext.Var, describeExtension(ext))
		}
	}
	return nil
}

// isRootOfGeneratorVar reports a RootOf generator. Its minimal polynomial may be a binomial y^n - r
// (RootOf(y^2-x, y)), which the radical-reuse searches would otherwise read as the principal
// radical r^(1/n); a RootOf generator is an unspecified root (or a selected branch), so those
// searches skip it and a later sqrt(x) becomes its own generator, which rootOfAlgebraicIsolationError
// then refuses.
func (fb *FieldBuilder) isRootOfGeneratorVar(v string) bool {
	if fb == nil {
		return false
	}
	info, ok := fb.VarToExpr[v]
	return ok && info.FuncName == rootOfFuncName
}
