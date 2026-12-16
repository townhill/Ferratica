package polynomial

import (
	"fmt"
	"strings"

	"ferratica/parser"
)

// integrateEulerConstantImage integrates the Euler image over K(s), s²=A.
// Reduce in the finite basis {1,s} BEFORE calling rational Hermite reduction:
// f=f0+s*f1, with f0,f1 in K(t), hence integral(f)=integral(f0)+s*integral(f1).
// This prevents the field-oblivious rational solver from treating s as a free
// parameter. Trager Ch.2, p.245 supplies the finite-basis representation;
// differentiation fixes every element of the algebraic constant field.
func integrateEulerConstantImage(source, variable string) (string, bool) {
	return integrateEulerConstantImageWith(source, variable, integrateEulerImageComponent)
}

// integrateEulerImageComponent integrates one finite-basis component f0 or f1 of the Euler image, a
// rational function of t over K, with the string APIs' options plus nestedWork (Ferratica-
// uzrxh): the post-failure fallbacks of IntegrateExpr (derivative-divides, special functions, ...)
// are meant for the user's integrand, not for a rational image, and on RUBI 1.2.1.2
// (a+b*x+c*x^2)^(3/2)/(d+e*x)^7 the derivative-divides fallback spent the whole half-hour screen
// cap rebuilding the field of a megabyte-long rational candidate after the rational base case had
// already declined. Like integrateStringSentinel it returns the internal sentinel for an outcome
// without an antiderivative.
func integrateEulerImageComponent(expr, variable string) (string, error) {
	outcome, err := IntegrateExpr(expr, variable, &IntegrateOptions{
		AllowSplit:      true,
		AllowHeuristics: true,
		Verify:          true,
		DisplayMode:     AlgebraicLogDisplayExplicit,
		nestedWork:      true,
	})
	if err != nil {
		return "", err
	}
	if outcome == nil || strings.TrimSpace(outcome.Formatted) == "" {
		return "Non-elementary integral", nil
	}
	return outcome.Formatted, nil
}

// The injected rational solver also lets regression tests inspect exactly what
// reaches rational Hermite reduction, before any coefficient arithmetic runs.
func integrateEulerConstantImageWith(source, variable string, integrateRational func(string, string) (string, error)) (string, bool) {
	e, errs := parser.Parse(source)
	if len(errs) != 0 {
		return "", false
	}
	fb := newIntegrationServiceBuilder(e, variable, extractSymbolicParams(e, variable))
	r, err := fb.BuildNormalized(e)
	if err != nil || r == nil {
		return "", false
	}
	var generators []*PolyOverField
	if fb.Field.ConstField != nil {
		for _, constant := range fb.Field.ConstField.AlgebraicConstants {
			if constant == nil || constant.Rep == nil || constant.MinimalPoly == nil {
				return "", false
			}
			generators = append(generators, convertPolyMVToPolyOverField(constant.MinimalPoly, constant.Rep.Var))
		}
	}
	// Radicals of named constants such as e and pi are represented by the
	// builder as zero-derivative tower extensions, rather than relative
	// constants in declared parameters. Their finite-basis mathematics is
	// identical; prove D(s)=0 and retain their defining polynomials too.
	for _, ext := range fb.Field.Extensions {
		if ext == nil || ext.Type != ExtensionAlgebraic || ext.MinimalPoly == nil {
			return "", false
		}
		d := fb.Field.DerivOp.VarDeriv[ext.Var]
		if d == nil || !IsZeroInField(d, fb.Field) {
			return "", false
		}
		generators = append(generators, ext.MinimalPoly)
	}
	for i := len(generators) - 1; i >= 0; i-- {
		mp := generators[i]
		if mp == nil || mp.Var == "" || mp.Degree() < 1 {
			return "", false
		}
		r, err = reduceRationalFuncModuloAlgebraic(r, mp, mp.Var, true, nil)
		if err != nil || r == nil {
			return "", false
		}
	}
	// A coefficient can itself contain algebraic constants. Descend the
	// whole finite tower, in reverse order, retaining its monomial basis.
	type component struct {
		coefficient *RationalFunc
		basis       string
	}
	components := []component{{r, "1"}}
	for i := len(generators) - 1; i >= 0; i-- {
		mp := generators[i]
		s := mp.Var
		var next []component
		for _, part := range components {
			if polyMVDependsOnVar(part.coefficient.Den, s) {
				return "", false
			}
			p := convertPolyMVToPolyOverField(part.coefficient.Num, s)
			if p == nil || p.Degree() >= mp.Degree() {
				return "", false
			}
			for k := 0; k <= p.Degree(); k++ {
				c := coeffAtPolyOverField(p, k).Div(NewRationalFunc(part.coefficient.Den, polyOne)).Simplify()
				if c.IsZero() {
					continue
				}
				basis := part.basis
				if k > 0 {
					basis = fmt.Sprintf("(%s)*%s^%d", basis, s, k)
				}
				next = append(next, component{c, basis})
			}
		}
		components = next
	}
	var terms []string
	for _, part := range components {
		c := part.coefficient
		primitive, err := integrateRational(c.String(), variable)
		if err != nil || primitive == "" || strings.Contains(primitive, "Non-elementary") {
			return "", false
		}
		if part.basis != "1" {
			primitive = fmt.Sprintf("(%s)*(%s)", part.basis, primitive)
		}
		terms = append(terms, primitive)
	}
	if len(terms) == 0 {
		return "0", true
	}
	return fb.FormatWithSubstitution(strings.Join(terms, " + ")), true
}
