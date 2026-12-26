package polynomial

import "fmt"

// The certificate of the tower the hyperbolic rewrite returns (Ferratica-ouwe9).
//
// The builder adjoins a generator only after the structure theorem for its kind says it is a
// monomial over the tower below it: CheckExpDependency and CheckLogDependency (Bronstein Theorem
// 9.3.1 and Corollary 9.3.1, printed pp.283-285), analyzeTanStructure (Theorem 9.3.2(ii) and
// Corollary 9.3.2(iv), printed pp.288-292), CheckPrimitiveDependency for every other primitive
// (Rothstein-Caviness, Theorem 9.4.1, printed p.293), and for a root the perfect-power test. It ran those tests in a field where cosh(x) was a
// symbol with derivative 0. The rewrite changes what they were about:
//
//   - tan(cosh(x)) and tan(2*cosh(x)) were both the tangent of a constant, adjoined without the
//     structure analysis as two constants. Written through E = exp(x) they are tan(a) and
//     tan(2*a), and tan(2*a) = 2*tan(a)/(1 - tan(a)^2). With both kept as independent
//     hypertangent monomials the residue criterion proved
//     sinh(x)*(tan(2*sinh(x)) - 2*tan(sinh(x))/(1-tan(sinh(x))^2))/(x*log(x)) + 1/x, which is 1/x,
//     non-elementary. The builder now writes the argument of a tangent through exp before it
//     adjoins it (ensureTanExtension), so it no longer makes this tower; the test stays for a
//     tangent that reaches the rewrite over a placeholder by any other way.
//   - The exp generator the rewrite adds lies below every other generator, so each of them is now
//     over a larger field than the one it was certified over.
//   - y^2 = cosh(x)^2 - 1 is irreducible over Q(x, cosh(x)) with cosh(x) an indeterminate, and
//     over Q(x, E) the radicand is the square of (E^2-1)/(2*E).
//
// So the rewrite certifies its result: every generator from the lowest one it added or changed
// upward is tested again, by the test of its kind, over the tower below it. A generator that fails,
// or that has no test here, makes the rewrite fail, and Integrate then declines
// (hyperbolicPlaceholderDecline). A failure is a decline, never a verdict: the integrand may well
// be integrable in a tower built from its exponential spelling, where the builder rewrites a
// dependent generator instead of refusing it.

// hyperbolicRewriteRefusalReason says why the hyperbolic rewrite of a field failed.
type hyperbolicRewriteRefusalReason int

const (
	// refusalStoredDerivative: the generator's derivative is stored, not recomputed by the rewrite,
	// and was computed with a hyperbolic placeholder in its operand as a constant.
	refusalStoredDerivative hyperbolicRewriteRefusalReason = iota + 1
	// refusalGeneratorAbove: the rewritten definition depends on a generator that is not below it.
	refusalGeneratorAbove
	// refusalNotCertified: the structure theorem does not certify the generator over the rewritten
	// tower below it, or no test for its kind is available here.
	refusalNotCertified
)

// hyperbolicRewriteRefusal is the error of a hyperbolic rewrite that cannot return a tower of
// monomials. Generator is the generator it failed on.
type hyperbolicRewriteRefusal struct {
	Generator string
	Reason    hyperbolicRewriteRefusalReason
	Detail    string
}

func (e *hyperbolicRewriteRefusal) Error() string {
	return fmt.Sprintf("hyperbolic rewrite of the field: %s: %s", e.Generator, e.Detail)
}

func refuseHyperbolicRewrite(generator string, reason hyperbolicRewriteRefusalReason, format string, args ...any) error {
	return &hyperbolicRewriteRefusal{Generator: generator, Reason: reason, Detail: fmt.Sprintf(format, args...)}
}

// certifyRewrittenTower tests every generator of field at index from or above over the generators
// below it, and returns a hyperbolicRewriteRefusal for the first that is not certified. from is the
// index of the lowest generator the rewrite added or changed; corrected holds the generators whose
// definition it changed.
func certifyRewrittenTower(field *DifferentialField, from int, corrected map[string]bool) error {
	if field == nil {
		return nil
	}
	algebraicBelow := false          // an algebraic generator lies below the current one
	correctedAlgebraicBelow := false // and the rewrite changed the definition of one of them
	for i, ext := range field.Extensions {
		if ext == nil {
			continue
		}
		if i >= from {
			var err error
			if ext.Type == ExtensionAlgebraic {
				err = certifyRewrittenRoot(ext, corrected[ext.Var] || correctedAlgebraicBelow, algebraicBelow)
			} else {
				err = certifyRewrittenMonomial(ext, towerBelow(field, i))
			}
			if err != nil {
				return err
			}
		}
		if ext.Type == ExtensionAlgebraic {
			algebraicBelow = true
			correctedAlgebraicBelow = correctedAlgebraicBelow || corrected[ext.Var]
		}
	}
	return nil
}

// towerBelow returns field cut below its generator at index i: the same constants, parameters and
// derivation, and the generators before i.
func towerBelow(field *DifferentialField, i int) *DifferentialField {
	below := *field
	below.Extensions = field.Extensions[:i:i]
	return &below
}

// certifyRewrittenMonomial runs the builder's structure test for the kind of ext over below. A
// generator with no operand to test (one given by its derivative alone) and a kind the builder
// adjoins without a test (digamma, polygamma) are left as they are: the rewrite does not change them, and it refuses
// one whose derivative it would have had to change (refusalStoredDerivative).
func certifyRewrittenMonomial(ext *Extension, below *DifferentialField) error {
	notCertified := func(format string, args ...any) error {
		return refuseHyperbolicRewrite(ext.Var, refusalNotCertified, format, args...)
	}
	switch ext.Type {
	case ExtensionExp:
		if ext.Operand == nil {
			return nil
		}
		dep, err := CheckExpDependency(ext.Operand, below)
		if err != nil {
			return notCertified("the structure test of exp(%v) did not finish: %v", ext.Operand, err)
		}
		if dep != nil {
			return notCertified("exp(%v) is not a monomial over the rewritten tower below it: it depends on %s", ext.Operand, dep.Var)
		}
	case ExtensionLog:
		if ext.Operand == nil {
			return nil
		}
		deps, err := CheckLogDependency(ext.Operand, below)
		if err != nil {
			return notCertified("the structure test of log(%v) did not finish: %v", ext.Operand, err)
		}
		if len(deps) > 0 {
			return notCertified("log(%v) is not a monomial over the rewritten tower below it: it depends on %s", ext.Operand, deps[0].Var)
		}
	case ExtensionTan:
		if ext.Operand == nil {
			return nil
		}
		dOperand := below.DerivOp.DerivRationalFunc(ext.Operand)
		if dOperand == nil || IsZeroInField(dOperand.Simplify(), below) {
			return nil // the tangent of a constant: a constant, as the builder adjoins it
		}
		dep, _, err := analyzeTanStructure(ext.Operand, below)
		if err != nil {
			return notCertified("the structure test of tan(%v) did not finish: %v", ext.Operand, err)
		}
		if dep != nil {
			return notCertified("tan(%v) is not a monomial over the rewritten tower below it: its argument is a rational combination of the angles there", ext.Operand)
		}
	case ExtensionPrimitive, ExtensionArctan, ExtensionArccot, ExtensionArcsin, ExtensionArccos, ExtensionArcsec, ExtensionArccsc,
		ExtensionErf, ExtensionEi, ExtensionLi, ExtensionSi, ExtensionCi, ExtensionLi2, ExtensionTi2, ExtensionClausen2,
		ExtensionFresnelS, ExtensionFresnelC,
		ExtensionEllipticF, ExtensionEllipticE, ExtensionGammaInc, ExtensionIncompleteBeta:
		// The builder adjoins all of these by their derivative (AddPrimitiveExtension).
		if ext.Deriv == nil || below.AdjoinDependentPrimitivesForZeroTest {
			return nil
		}
		deps, err := CheckPrimitiveDependency(ext.Deriv, below)
		if err != nil {
			return notCertified("the structure test of the primitive with derivative %v did not finish: %v", ext.Deriv, err)
		}
		if len(deps) > 0 {
			return notCertified("the primitive with derivative %v is not a monomial over the rewritten tower below it: it depends on %s", ext.Deriv, deps[0].Var)
		}
	}
	return nil
}

// certifyRewrittenRoot is the test for an algebraic generator.
//
// A generator whose minimal polynomial the rewrite left as it was, with no rewritten root below it,
// keeps its certificate: the field below it changed only by transcendental generators, added or
// corrected, which the caller certifies, and a polynomial irreducible over a field K stays
// irreducible over K(t) for t transcendental over K (by Gauss's lemma a factorization over K(t) is
// one over K[t], where the degrees in t of the two factors add up to 0).
//
// A rewritten root y^n = R, or a root above one, is accepted only when it is the one algebraic
// generator so far and R is not a p-th power for any prime p dividing n. By Capelli's theorem
// (Lang, Algebra, Ch. VI §9 Theorem 9.1, p.297) y^n - R is then irreducible when 4 does not divide
// n or R is not -4 times a fourth power. The power test is the builder's
// (tryPerfectNthRootInField), tried in every variable of R, so the rewritten root meets the
// standard its exponential spelling meets in the builder, and no more: that test finds a root only
// when the content over the other variables is rational, and it does not look for R = -4*s^4.
// CLAUDE.md section 7: partial by design. Two roots, one of them rewritten, are refused because
// their independence needs the square-class test over the rewritten field (Lang Ch. VI §8, Theorem
// 8.2), which is not run here; that case belongs to Ferratica-z8gxg.
func certifyRewrittenRoot(ext *Extension, rewritten, algebraicBelow bool) error {
	if !rewritten {
		return nil
	}
	notCertified := func(format string, args ...any) error {
		return refuseHyperbolicRewrite(ext.Var, refusalNotCertified, format, args...)
	}
	radical, ok := simpleRadicalInfo(ext)
	if !ok {
		return notCertified("its rewritten minimal polynomial is not of the form y^n - R")
	}
	if algebraicBelow {
		return notCertified("another algebraic generator lies below it, and their independence over the rewritten field is not tested here")
	}
	for _, p := range primeDivisorsOfInt(radical.degree) {
		for _, v := range collectRationalFuncVariables(radical.radicand) {
			root, isPower, err := tryPerfectNthRootInField(radical.radicand, p, v)
			if err != nil {
				return notCertified("the power test of its radicand did not finish: %v", err)
			}
			if isPower {
				return notCertified("its rewritten radicand is the power (%v)^%d, so y^%d - R is reducible", root, p, radical.degree)
			}
		}
	}
	return nil
}
