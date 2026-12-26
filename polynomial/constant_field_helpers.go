package polynomial

// IsConstantWithDerivation reports whether f is constant under the given derivation.
// It treats D(f)=0 as the defining test for constant-field membership.
func IsConstantWithDerivation(f *RationalFunc, D *DiffOperator) bool {
	if f == nil || f.IsZero() {
		return true
	}
	if D == nil {
		return f.IsConstant()
	}
	if zero, ok := D.derivativeIsZero(f.Num, f.Den); ok {
		return zero
	}
	// The common-denominator numerator could not be formed, so DerivRationalFunc would fail the same way first.
	df := D.termwiseDerivRationalFunc(f)
	if df == nil {
		return true
	}
	return df.Simplify().IsZero()
}

// fieldHasAlgebraicExtension reports whether the tower contains an algebraic
// extension (or algebraic constant), i.e. a defining minimal-polynomial relation
// modulo which arithmetic must be reduced.
func fieldHasAlgebraicExtension(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	if field.HasAlgebraicConstants() {
		return true
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.Type == ExtensionAlgebraic && ext.MinimalPoly != nil && !ext.MinimalPoly.IsZero() {
			return true
		}
	}
	return false
}

// IsConstantUnderFieldDerivation reports whether D(f) ≡ 0 modulo the algebraic
// relations of the tower. It is the field-aware analogue of
// IsConstantWithDerivation: it reduces f and D(f) modulo every algebraic
// extension's minimal polynomial, which keeps the degree in each algebraic
// generator bounded. Plain Simplify does NOT apply those relations, so for a
// rational function over an algebraic tower (e.g. comparing two arctan
// primitives whose arguments involve sqrt(1-x^2)) the degree in the algebraic
// generator grows without bound and Simplify blows up super-polynomially.
//
// Source: Bronstein, *Symbolic Integration I*, §9.4 (Structure Theorems) — the
// constancy test D(f)=0 underlying the dependency check must be evaluated *in the
// function field* K(x)(t_1,…)/(minimal polynomials), i.e. modulo the defining
// relations (Trager, Ch. 1: every element algebraic over K(x) is reduced against
// its monic minimal polynomial; work in the quotient field).
func IsConstantUnderFieldDerivation(f *RationalFunc, field *DifferentialField) bool {
	if f == nil || f.IsZero() {
		return true
	}
	if field == nil || field.DerivOp == nil {
		return f.IsConstant()
	}
	if !fieldHasAlgebraicExtension(field) {
		// No defining relations to reduce against; the plain derivation test is exact. Try to PROVE
		// D(f) != 0 at a rational point first (algebraic_tower_point_proof.go, the case s = 0), which
		// gives the plain test's verdict without forming D(f): over Q(params)(x)(theta)(t) the li fallback's
		// "is f/D(li u) constant?" took 3-40 s per question that way (Ferratica-90ddx).
		if provesDerivativeNonzeroOverTranscendentalTower(f, field) {
			return false
		}
		return IsConstantWithDerivation(f, field.DerivOp)
	}
	// Over a tower of algebraic CONSTANTS (constant_tower_normal_form.go, Ferratica-r2v09):
	// first try to PROVE D(f) != 0 by evaluating it at a rational point, which needs arithmetic
	// in the constant field only. Otherwise f has a normal form: differentiate that and normalize
	// again; the derivative is zero iff its normal form is. Without the normal form a ratio of two
	// primitives' derivatives that were stored in different spellings is differentiated with its
	// uncancelled factors, which is where the dependency checks of the field builder spent their
	// time (0.2-3 s per check, hundreds of checks per request).
	if tower := newConstantTower(field); tower != nil {
		if tower.derivativeNonzeroAtPoint(f, field.DerivOp) {
			return false
		}
		if fn, ok := tower.normalize(f); ok {
			df := field.DerivOp.DerivRationalFunc(fn)
			if df == nil || df.IsZero() {
				return true
			}
			if dn, ok := tower.normalize(df); ok {
				return dn.IsZero()
			}
		}
	}
	// Reduce modulo the algebraic relations first to bound the generator degrees,
	// then differentiate, reduce again, and test zero in the field.
	fr := f
	if reduced, err := ReduceRationalFuncModuloField(f, field); err == nil && reduced != nil {
		fr = reduced
	}
	// Try to prove D(fr) != 0 at a rational point before forming D(fr): over several algebraic functions
	// and logarithms the derivative alone takes 0.1-0.5 s (algebraic_tower_point_proof.go).
	if provesDerivativeNonzeroOverAlgebraicTower(fr, field) {
		return false
	}
	df := field.DerivOp.DerivRationalFunc(fr)
	if df == nil || df.IsZero() {
		return true
	}
	if reduced, err := ReduceRationalFuncModuloField(df, field); err == nil && reduced != nil {
		df = reduced
	}
	return IsZeroInField(df, field)
}

// IsConstantInField reports whether f lies in the constant field of the given tower.
// Falls back to structural checks when no derivation is available.
func IsConstantInField(f *RationalFunc, field *DifferentialField) bool {
	if f == nil || f.IsZero() {
		return true
	}
	if field == nil || field.DerivOp == nil {
		return f.IsConstant()
	}
	df := field.DerivOp.DerivRationalFunc(f)
	if df != nil && !IsZeroInField(df.Simplify(), field) {
		return false
	}
	// D(f) = 0 in the field as built. Over a hyperbolic placeholder that says nothing about f: the
	// symbol cosh(x) has derivative 0 until the rewrite gives it its meaning, and a constant minted
	// from it hides it from then on (hyperbolic_placeholder_guard.go, Ferratica-ouwe9).
	return !writtenOverHyperbolicPlaceholder(f, field)
}
