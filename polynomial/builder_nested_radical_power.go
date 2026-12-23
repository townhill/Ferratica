package polynomial

// builder_nested_radical_power.go (Ferratica-6nbz4): two rational powers of one NESTED base
// share one generator.
//
// THE DEFECT. For a base a that involves a generator of the tower, such as a = x + sqrt(x + log(x)),
// buildRationalPower adjoined z^3 = a for a^(1/3) and, independently, y^3 = a^2 for a^(2/3). The
// search that would have related them (tryExpressRootViaExistingSimpleRadical) stops at a radicand
// that involves an algebraic generator, because its equality test may need arithmetic modulo the
// tower. With both generators the tower is not a field:
//
//	y^3 - z^6 = (y - z^2)*(y^2 + y*z^2 + z^4),
//
// so K[z][y]/(y^3 - a^2) is a product of two fields (Lang, Algebra, Ch. II Thm 2.1 and Cor 2.2,
// printed pp.94-95). An integrand written with both powers then has no antiderivative that is valid
// on every component, and the mixed case on the re-presented tower declined
// (d/dx of x*a^(1/3) + log(a^(1/3) - 1), which holds a^(1/3) and a^(-2/3)).
//
// THE COMPONENT, BY AN EXACT ARGUMENT. On principal branches a^r is exp(r*Log a) by definition, so
// for integers k and h
//
//	(a^(m/n))^k * a^h = exp((k*m/n + h)*Log a) = a^(k*m/n + h).
//
// This is Corless and Jeffrey, The Unwinding Number (1996), Theorem 5(c), printed p.31:
// (z^v)^w = z^(v*w) * exp(2*pi*i*w*K(v*ln z)), whose factor is 1 for an integer w. So the principal
// values lie on the component y = z^2, for every a != 0, and nothing is sampled.
//
// WHAT IS REUSED. Only a generator z that was ADJOINED FOR a principal power a^(m/n) of the requested
// base as written (radicalOrigins, recorded by buildRationalPower): the canonical forms of the two
// bases are compared (sameRationalFuncString), which is a sufficient test (fractions with the same
// terms are equal) and needs no arithmetic modulo the tower. A base that differs from the generator's
// only modulo a minimal polynomial is not recognized; the builder then adjoins a new generator as
// before, and the field certificates downstream decide whether that tower is a field
// (nested_radical_field_certificate.go, nested_tower_representation.go).
//
// THE RADICAND IS NOT ENOUGH. z^3 = a^2 is adjoined for a^(2/3) and also for the literal (a^2)^(1/3),
// and the two differ by exp(2*pi*i*K(2*ln a)/3) (the same Theorem 5(c), with w = 1/3). Reading the
// radicand a^2 as "z = a^(2/3)" turned a^(1/3) into z^2/a beside a literal (a^2)^(1/3), and the tower
// stage then certified x*(a^2)^(1/3) as an antiderivative that is wrong by the factor
// exp(-+2*pi*i/3) wherever K(2*ln a) != 0 (for a = sqrt(x + log(x)) - 1/100: on 0 < x < 0.567).
// Hence the origin record: a generator adjoined for (a^2)^(1/3) has the base a^2 there and is never
// reused for a power of a.
//
// WHAT THIS DOES NOT COVER. The default mode still keys a LATER a^(m/n) to a generator adjoined for
// (a^m)^(1/n), and the reverse (semKey "root:n:a^m" in buildRationalPower), as it does for a base in
// Q(x). That identification is the default mode's, not this file's. The tower stage refuses a reading
// that made it (nested_tower_branch_reading.go), and the branch-safe builder keys the two apart
// (builder_branch_safe_radicals.go, reuseRadicalOfSameBase).

// recordRadicalOrigin notes that the new generator varName was adjoined for base^(num/den).
func (fb *FieldBuilder) recordRadicalOrigin(varName string, base *RationalFunc, num, den int) {
	if varName == "" || base == nil || num <= 0 || den <= 1 {
		return
	}
	if fb.radicalOrigins == nil {
		fb.radicalOrigins = make(map[string]radicalForm)
	}
	fb.radicalOrigins[varName] = radicalForm{base: base.Simplify(), num: num, den: den}
}

// reuseNestedRadicalOfSameBase expresses base^(p/q), 0 < p and q > 1, as z^k * base^h for a radical
// generator z of the tower that was adjoined for the principal power base^(m/n) of this base as
// written, when base involves a generator of the tower. ok=false means no such generator: the caller
// adjoins one.
func (fb *FieldBuilder) reuseNestedRadicalOfSameBase(base *RationalFunc, p, q int) (*RationalFunc, bool) {
	if fb == nil || fb.Field == nil || base == nil || p <= 0 || q <= 1 {
		return nil, false
	}
	if !rationalFuncContainsRootReuseDangerVar(base, fb.Field) {
		return nil, false // a base over the lower tower: tryExpressRootViaExistingSimpleRadical covers it
	}
	b := base.Simplify()
	if b.IsZero() {
		return nil, false
	}
	for _, ext := range fb.Field.Extensions {
		rad, ok := simpleRadicalInfo(ext)
		if !ok || rad.degree <= 1 || rad.radicand == nil || fb.isRootOfGeneratorVar(rad.varName) {
			// A RootOf generator is an unspecified root, not a principal radical (builder_rootof.go).
			continue
		}
		origin, ok := fb.radicalOrigins[rad.varName]
		if !ok || origin.den != rad.degree || !sameRationalFuncString(origin.base, b) {
			// Adjoined for a power of another base (the literal (base^m)^(1/n) has the base base^m), or
			// by a path that records no origin: its radicand says nothing about base^(m/n).
			continue
		}
		k, h, ok := principalPowerThroughGenerator(p, q, origin.num, origin.den)
		if !ok {
			continue
		}
		zk, err := rationalFuncPowInt(NewRationalFunc(NewPolyVar(rad.varName), polyOne), k)
		if err != nil || zk == nil {
			return nil, false
		}
		bh, err := rationalFuncPowInt(b, h)
		if err != nil || bh == nil {
			return nil, false
		}
		return zk.Mul(bh), true
	}
	return nil, false
}

// principalPowerThroughGenerator solves p/q = k*m/n + h for integers k >= 1 and h, with the least
// such k. It has a solution exactly when p*n - k*m*q is a multiple of q*n for some k, and k need only
// run over one period q*n.
func principalPowerThroughGenerator(p, q, m, n int) (k, h int, ok bool) {
	modulus := q * n
	for k = 1; k <= modulus; k++ {
		if numer := p*n - k*m*q; numer%modulus == 0 {
			return k, numer / modulus, true
		}
	}
	return 0, 0, false
}
