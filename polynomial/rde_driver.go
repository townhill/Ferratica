package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// The Risch differential equation driver of Bronstein, Symbolic Integration I (2nd ed.),
// Chapter 6 (Ferratica-rjcsr.3). Source pages, read from Bronstein/Images/Chapter 6/
// (page_N.png is printed page N-16):
//
//	p.181  the five steps: normal part of the denominator, special part of the denominator,
//	       degree bound, reduction to f, g in k[t] (SPDE), bounded polynomial solutions.
//	p.182  Theorem 6.1.1, p.183 WeakNormalizer: q = prod gcd(a - n_i*Dd1, d1)^n_i over the
//	       positive integer roots n_i of resultant_t(a - z*Dd1, d1); Dy + fy = g iff
//	       Dz + (f - Dq/q)z = qg with z = qy.
//	p.184-185  Theorem 6.1.2, Corollary 6.1.1, RdeNormalDenominator.
//	p.188-190  RdeSpecialDenomExp (Lemmas 6.2.1-6.2.3).
//	p.191-192  RdeSpecialDenomTan (Lemma 6.2.4) — the cancellation test lives over k(sqrt(-1)).
//	p.193-201  Lemma 6.3.1 and RdeBoundDegreePrim (p.198), RdeBoundDegreeBase (p.199),
//	       RdeBoundDegreeExp (p.200), RdeBoundDegreeNonLinear (p.201).
//	p.203  SPDE.
//	p.208-210  PolyRischDENoCancel1/2/3 (Lemma 6.5.1).
//	p.211-213  the cancellation cases: for a primitive t and b = 0 the equation Dq = c is an
//	       INTEGRATION problem in k[t] (p.211), PolyRischDECancelPrim (p.212); for a
//	       hyperexponential t with b in k every coefficient of q solves its own Risch
//	       differential equation in k, because D(q_i t^i) = (Dq_i + i*eta*q_i) t^i.
//
// Every step is a decision except where a sub-problem in the coefficient field k is not decided
// (rde_coefficient_decisions.go). Such a step is recorded, the driver still searches for a
// solution, and when none is found the result is rdeUndecided, never rdeDecidedNoSolution.
// Every solution is checked against the ORIGINAL equation before it is returned.
//
// Steps mode (Ferratica-2tlmv, "steps-2c"): every decided "no solution" names its failed
// test in a NoSolutionCertificate (rdeDriver.noSolution; steps_rde_cert.go), and in a derivation
// run each of the five steps is recorded as a DerivationStep (the stepX methods and record helpers
// of steps_rde.go). Both are data: the decisions below are unchanged, and the shipped run records
// nothing. Step 5 (polyRDE and the cancellation cases) is in rde_driver_poly.go.

// maxRDEDriverDepth bounds the recursion through coefficient fields (one level per tower
// generator). A tower deeper than this is reported undecided.
const maxRDEDriverDepth = 16

type rdeDriver struct {
	D       *DiffOperator
	field   *DifferentialField
	t       string
	info    *MonomialInfo
	k       *rdeCoeffField
	depth   int
	reasons []string
	// cert is the certificate of the FIRST decided "no solution" the driver met (steps mode). It is
	// data: a decided "no solution" is a proof only when decided() also holds, and
	// rischDEChapter6 hands the certificate out only then.
	cert *NoSolutionCertificate
	// boundS and polyS are the open "rde.bound" and "rde.poly" steps of a derivation run; nil
	// everywhere else, so the shipped run records nothing.
	boundS, polyS *DerivationStep
	// functions is the exact arithmetic of k when the equation being solved mentions an algebraic
	// function generator, nil otherwise (rde_function_relations.go).
	functions *algebraicFieldArith
	// above holds t and the generators above it, for the single-step entry points: their data are
	// refused when a coefficient mentions one (rischDEChapter6 refuses f and g itself).
	above map[string]bool
}

// noSolution records the certificate of a decided "no solution" (the first one is kept) and returns
// the decision, so that `return nil, d.noSolution(...), nil` names the failed test where it fires.
func (d *rdeDriver) noSolution(step, theorem, format string, args ...any) rdeDecision {
	return d.noSolutionWith(newNoSolution(step, theorem, format, args...))
}

// noSolutionWith is noSolution for a certificate built by a step (RdeNormalDenominator, SPDE,
// PolyRischDENoCancel, or a sub-problem in k).
func (d *rdeDriver) noSolutionWith(cert *NoSolutionCertificate) rdeDecision {
	if d.cert == nil {
		d.cert = cert
	}
	return rdeDecidedNoSolution
}

func (d *rdeDriver) undecided(format string, args ...any) {
	d.reasons = append(d.reasons, fmt.Sprintf(format, args...))
}

func (d *rdeDriver) decided() bool { return len(d.reasons) == 0 }

// reduce reduces p modulo the algebraic relations of the field, those of the algebraic constants and
// of the algebraic function generators p mentions (rde_function_relations.go), so that the degree and
// zero tests of the loops below are exact. A failed reduction is recorded as undecided: the
// tests on the unreduced p prove nothing.
//
// When the problem has algebraic constants every coefficient is put in the normal form of
// constant_tower_normal_form.go (the same form rdeCoeffField.norm returns), so that a polynomial
// and its coefficients have one representation; the historic reduction below remains for
// polynomials the normal form declines.
func (d *rdeDriver) reduce(p *PolyOverField) *PolyOverField {
	p = normalizePolyOverFieldInput(p)
	if v := d.mentionsAbove(p); v != "" {
		d.undecided("coefficient mentions %s, which is not in k(%s)", v, d.t)
		return p
	}
	if gen := unknownFunctionRelation(d.D, d.field, p); gen != "" {
		d.undecided("the relation of the algebraic generator %s is not known", gen)
		return p
	}
	if d.k != nil && d.functions == nil && functionGeneratorInPolys(nil, d.field, p) == "" {
		if normal, ok := d.k.constantTower().normalizePoly(p); ok {
			return normal
		}
	}
	var r *PolyOverField
	var err error
	if d.functions != nil {
		if err = d.coverRelations(p); err == nil {
			r, err = d.functions.canonPoly(p)
		}
	} else {
		r, err = noCancelReduce(p, d.field)
	}
	if err != nil {
		d.undecided("%v", err)
		return p
	}
	return r
}

// coverRelations extends d.functions when p mentions an algebraic generator that f, g and Dt do not reach:
// the solution of a problem in k (a logarithmic-derivative witness) can bring one in, and canon would read
// it as a free symbol.
func (d *rdeDriver) coverRelations(p *PolyOverField) error {
	have := map[string]bool{}
	for _, rel := range d.functions.relations {
		have[rel.v] = true
	}
	missing := false
	for v := range reachableVariables(d.D, polyCoefficients(p)...) {
		if v != d.t && !have[v] && algebraicRelationOf(d.field, v) != nil {
			have[v], missing = true, true
		}
	}
	if !missing {
		return nil
	}
	arith, err := newAlgebraicFieldArith(d.field, have, d.t)
	if err != nil {
		return err
	}
	d.functions = arith
	return nil
}

// mentionsAbove returns a generator above t that a coefficient of p mentions, or "".
func (d *rdeDriver) mentionsAbove(p *PolyOverField) string {
	if len(d.above) == 0 {
		return ""
	}
	for _, c := range polyCoefficients(p) {
		for _, v := range rdeSortedVariables(c) {
			if v != d.t && d.above[v] {
				return v
			}
		}
	}
	return ""
}

// rdeDerivationVanishesEverywhere reports that D maps every registered variable to 0.
func rdeDerivationVanishesEverywhere(D *DiffOperator) bool {
	for _, dv := range D.VarDeriv {
		if dv != nil && !dv.IsZero() {
			return false
		}
	}
	return true
}

func (d *rdeDriver) reason() string {
	if len(d.reasons) == 0 {
		return ""
	}
	return strings.Join(d.reasons, "; ")
}

// rischDEChapter6 solves Dy + f y = g for y in k(t), t = fieldVar a monomial over the
// coefficient field k of the tower. It returns the solution (rdeSolved), a proof that none exists
// (rdeDecidedNoSolution), or rdeUndecided with a reason. err reports internal failures and the
// errRischDEAlgebraicCoefficientField sentinel; callers treat any err as "not decided".
//
// The fourth result is the certificate of a decided "no solution" (steps mode): non-nil only when
// the decision is rdeDecidedNoSolution and every step was decided.
func rischDEChapter6(f, g *RationalFunc, D *DiffOperator, field *DifferentialField, t string, depth int) (*RationalFunc, rdeDecision, string, *NoSolutionCertificate, error) {
	if g == nil || g.IsZero() {
		return rationalZero, rdeSolved, "", nil, nil
	}
	if f == nil {
		f = rationalZero
	}
	f, g = f.Simplify(), g.Simplify()
	if depth > maxRDEDriverDepth {
		return nil, rdeUndecided, "tower deeper than the driver's recursion bound", nil, nil
	}
	if D == nil || t == "" {
		return nil, rdeUndecided, "no derivation or no monomial", nil, nil
	}
	if dt, ok := D.VarDeriv[t]; !ok || dt == nil || dt.IsZero() {
		// D vanishes on t. When it vanishes on every generator, the whole field is a field of
		// constants: Dy = 0 for every y, so the equation is f*y = g, decided by one zero test
		// (exact over a purely transcendental field; with algebraic constants it stays undecided).
		if rdeDerivationVanishesEverywhere(D) && (field == nil || !field.HasAlgebraicConstants()) {
			if !f.IsZero() {
				return g.Div(f).Simplify(), rdeSolved, "", nil, nil
			}
			return nil, rdeDecidedNoSolution, "", constantFieldCertificateFG(g), nil // g != 0 was checked above
		}
		return nil, rdeUndecided, fmt.Sprintf("%s is a constant of D, not a monomial", t), nil, nil
	}
	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, t, field)
	} else {
		info, err = AnalyzeMonomial(D, t)
	}
	if err != nil {
		return nil, rdeUndecided, "", nil, err
	}
	if info.Type == MonomialTypeAlgebraic {
		// A certified radical generator is solved by the basis split (Ferratica-a4ra7).
		v, dec, reason, cert, err, handled := rdeSolveOverRadical(f, g, D, field, t, depth)
		if handled && err == nil && dec != rdeUndecided {
			return v, dec, reason, cert, nil
		}
		// k(t) itself is an algebraic coefficient field (rde_algebraic_coefficient_hook.go).
		whole := &rdeCoeffField{D: D, field: field, rootD: D, rootField: field, top: t, depth: depth}
		if v, dec, cert, ok := whole.solveRDEAlgebraic(f, g); ok {
			return v, dec, "", cert, nil
		}
		if handled {
			return v, dec, reason, cert, err
		}
		return nil, rdeUndecided, fmt.Sprintf("%s is algebraic: Chapter 6 needs a monomial", t), nil, nil
	}
	if info.Type == MonomialTypeNonlinear && info.Delta < 2 {
		// deg(Dt) = 1 without Dt/t in k: not one of the monomial kinds Chapter 6 treats.
		return nil, rdeUndecided, fmt.Sprintf("D(%s) = %v is linear but not hyperexponential", t, D.VarDeriv[t]), nil, nil
	}
	k, removed, err := newRDECoeffField(D, field, t, depth)
	if err != nil {
		return nil, rdeUndecided, "", nil, err
	}
	for _, r := range []*RationalFunc{f, g} {
		for _, v := range rdeSortedVariables(r) {
			if v != t && removed[v] {
				return nil, rdeUndecided, fmt.Sprintf("coefficient mentions %s, which is not in k(%s)", v, t), nil, nil
			}
		}
	}
	d := &rdeDriver{D: D, field: field, t: t, info: info, k: k, depth: depth}
	return d.run(f, g)
}

// run solves Dy + f*y = g and returns rischDEChapter6's result; in a derivation run it records the
// root step "rde" (RischDE, box p.181) with the five steps of the driver below it.
func (d *rdeDriver) run(f, g *RationalFunc) (*RationalFunc, rdeDecision, string, *NoSolutionCertificate, error) {
	rec := d.field.recorder()
	root := rdeBeginRoot(rec, d, f, g)
	defer rec.End(root)
	y, decision, err := d.solve(f, g)
	if err != nil {
		if errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, rdeUndecided, "", nil, err
		}
		d.undecided("%v", err)
		decision = rdeUndecided
	}
	if decision == rdeSolved {
		residual := d.D.DerivRationalFunc(y).Add(f.Mul(y)).Sub(g).Simplify()
		if !residual.IsZero() && (d.field == nil || !IsZeroInField(residual, d.field)) {
			reason := fmt.Sprintf("candidate %v fails Dy + (%v)y = %v", y, f, g)
			rdeEndRoot(root, nil, rdeUndecided, reason, nil)
			return nil, rdeUndecided, reason, nil, nil
		}
		rdeEndRoot(root, y, rdeSolved, "", nil)
		return y, rdeSolved, "", nil, nil
	}
	if decision == rdeDecidedNoSolution && d.decided() {
		cert := d.provenCertificate()
		rdeEndRoot(root, nil, rdeDecidedNoSolution, "", cert)
		return nil, rdeDecidedNoSolution, "", cert, nil
	}
	reason := d.reason()
	if reason == "" {
		reason = "not decided"
	}
	rdeEndRoot(root, nil, rdeUndecided, reason, nil)
	return nil, rdeUndecided, reason, nil, nil
}

// newRDEDriverForStep builds the Chapter 6 driver for the monomial t without solving anything, so
// that the exported single-step entry points (RdeBoundDegreePrim, PolyRischDECancelPrim,
// RischDEPolyWithField) run the book's decided steps instead of their historic searches
// (Ferratica-0y53q.9, review finding D9). Every situation rischDEChapter6 refuses (no
// monomial, an algebraic t, a linear Dt that is not hyperexponential) is an error wrapping
// ErrRischDEUndecided.
func newRDEDriverForStep(D *DiffOperator, field *DifferentialField, t string) (*rdeDriver, error) {
	if D == nil || t == "" {
		return nil, rdeUndecidedError("no derivation or no monomial")
	}
	if dt, ok := D.VarDeriv[t]; !ok || dt == nil || dt.IsZero() {
		return nil, rdeUndecidedError("%s is a constant of D, not a monomial", t)
	}
	var info *MonomialInfo
	var err error
	if field != nil {
		info, err = AnalyzeMonomialWithField(D, t, field)
	} else {
		info, err = AnalyzeMonomial(D, t)
	}
	if err != nil {
		return nil, fmt.Errorf("%w: analyzing %s: %v", ErrRischDEUndecided, t, err)
	}
	if info.Type == MonomialTypeAlgebraic {
		return nil, rdeUndecidedError("%s is algebraic: Chapter 6 needs a monomial", t)
	}
	if info.Type == MonomialTypeNonlinear && info.Delta < 2 {
		return nil, rdeUndecidedError("D(%s) = %v is linear but not hyperexponential", t, D.VarDeriv[t])
	}
	k, above, err := newRDECoeffField(D, field, t, 0)
	if err != nil {
		return nil, fmt.Errorf("%w: coefficient field below %s: %v", ErrRischDEUndecided, t, err)
	}
	if field == nil {
		above = nil // D alone does not order the tower
	}
	return &rdeDriver{D: D, field: field, t: t, info: info, k: k, above: above}, nil
}

// solve runs the five steps of p.181. A rdeDecidedNoSolution return is only a proof when
// d.decided() also holds; rischDEChapter6 enforces that. Each step is recorded by its stepX
// method (steps_rde.go) in a derivation run.
func (d *rdeDriver) solve(f, g *RationalFunc) (*RationalFunc, rdeDecision, error) {
	if gen := unknownFunctionRelationIn(d.D, d.field, f, g, d.D.VarDeriv[d.t]); gen != "" {
		return nil, rdeUndecided, rdeUndecidedError("the relation of the algebraic generator %s is not known", gen)
	}
	functions, err := functionFieldArith(d.D, d.field, d.t, f, g)
	if err != nil {
		return nil, rdeUndecided, err
	}
	d.functions = functions
	if functions != nil {
		if f, err = functions.cancel(f, d.t); err != nil {
			return nil, rdeUndecided, err
		}
		if g, err = functions.cancel(g, d.t); err != nil {
			return nil, rdeUndecided, err
		}
	}

	// Step 1a: weak normalization (Theorem 6.1.1, WeakNormalizer p.183).
	qw, fBar, gBar, err := d.stepWeak(f, g)
	if err != nil {
		return nil, rdeUndecided, err
	}

	// Step 1b: the normal part of the denominator (Theorem 6.1.2, RdeNormalDenominator p.185).
	nd, err := d.stepNormal(fBar, gBar)
	if err != nil {
		return nil, rdeUndecided, err
	}
	if nd.NoSolution {
		// Corollary 6.1.1 (ii); a proof only when f-bar is weakly normalized.
		return nil, d.noSolutionWith(nd.Certificate), nil
	}

	// Step 2: the special part of the denominator (Sect. 6.2).
	A, B, C, hs, err := d.stepSpecial(nd)
	if err != nil {
		return nil, rdeUndecided, err
	}
	A, B, C = d.reduce(A), d.reduce(B), d.reduce(C)

	// Step 3: degree bound (Sect. 6.3).
	n, err := d.stepBound(A, B, C)
	if err != nil {
		return nil, rdeUndecided, err
	}

	// Constant coefficients and n < deg(A): SPDE would take one extended-Euclidean step (inverting B
	// modulo A, a deg(A) x deg(A) solve over K) and recurse below zero. The equation is K-linear in the
	// n+1 coefficients of r, so the coefficient system decides the same question
	// (rde_constant_coefficients.go and rde_base_coefficients.go; Ferratica-g797, c9mey).
	if op, ok := d.constantCoefficientOperator(A, B, C, n); ok {
		if r, has, decided := d.stepCoefficients(A, op, B, C, n); decided {
			if !has {
				return nil, d.noSolutionWith(d.coefficientSystemCertificate(n)), nil
			}
			return d.assemble(r, hs, nd.H, qw)
		}
	}

	// Step 4: SPDE (p.203).
	spde, err := d.stepSPDE(A, B, C, n)
	if err != nil {
		if errors.Is(err, errRischDEAlgebraicCoefficientField) {
			return nil, rdeUndecided, err
		}
		d.undecided("SPDE: %v", err)
		return nil, rdeUndecided, nil
	}
	if !spde.HasSolution {
		return nil, d.noSolutionWith(spde.Certificate), nil
	}

	// Step 5: bounded polynomial solutions (Sects. 6.5-6.6).
	h, decision, err := d.polyRDE(spde.BBar, spde.CBar, spde.M)
	if err != nil || decision != rdeSolved {
		return nil, decision, err
	}
	return d.assemble(normalizePolyOverFieldInput(spde.Alpha.Mul(h).Add(spde.Beta)), hs, nd.H, qw)
}

// assemble undoes the three changes of variable: y = r / (hs * h_n * q_w).
func (d *rdeDriver) assemble(r, hs, hn, qw *PolyOverField) (*RationalFunc, rdeDecision, error) {
	rRF, err := PolyOverFieldToRationalFuncMultivariate(normalizePolyOverFieldInput(r))
	if err != nil {
		return nil, rdeUndecided, err
	}
	denRF, err := PolyOverFieldToRationalFuncMultivariate(hs.Mul(hn).Mul(qw))
	if err != nil {
		return nil, rdeUndecided, err
	}
	return rRF.Div(denRF).Simplify(), rdeSolved, nil
}

// weakNormalizer is WeakNormalizer(f, D) (p.183). When the positive integer roots of
// resultant_t(a - z*Dd1, d1) cannot be determined, it records the step as undecided and returns
// 1 (the equation is then solved without the transformation, so only positives are reported).
func (d *rdeDriver) weakNormalizer(f *RationalFunc) (*PolyOverField, error) {
	one := NewPolyOverFieldConst(rationalOne)
	if f.IsZero() {
		return one, nil
	}
	t := d.t
	if d.functions != nil {
		q, ok, err := d.functionWeakNormalizer(d.functions, f)
		if err == nil && !ok {
			d.undecided("weak normalizer: positive integer roots of the resultant not determined")
		}
		return q, err
	}
	fNum := convertPolyMVToPolyOverField(f.Num, t)
	fDen := convertPolyMVToPolyOverField(f.Den, t)
	if fDen.Degree() <= 0 {
		return one, nil
	}
	// (d_n, d_s) <- SplitFactor(denominator(f), D)
	dn, _, err := SplitFactor(fDen, d.D)
	if err != nil {
		return nil, err
	}
	dn = normalizePolyOverFieldInput(dn)
	if dn.Degree() <= 0 {
		return one, nil
	}
	// g <- gcd(d_n, dd_n/dt); d* <- d_n/g; d1 <- d*/gcd(d*, g)
	d1, err := rdeSimplePoleFactor(dn, d.field)
	if err != nil {
		return nil, err
	}
	if d1.Degree() <= 0 {
		return one, nil
	}
	// (a, b) <- ExtendedEuclidean(denominator(f)/d1, d1, numerator(f)): a = num(f)/(den(f)/d1) mod d1.
	a, err := d.weakNormalizerNumerator(fNum, fDen, d1)
	if err != nil {
		return nil, err
	}
	dd1, err := d.D.DerivPolyOverField(d1)
	if err != nil {
		return nil, err
	}
	// (n_1, ..., n_s) <- positive integer roots of r = resultant_t(a - z*Dd1, d1)
	cands, ok := d.positiveIntegerRootCandidates(d1, a, dd1)
	if !ok {
		d.undecided("weak normalizer: positive integer roots of resultant_%s(a - z*D(%v), %v) not determined", t, d1, d1)
		return one, nil
	}
	q := one
	for _, n := range cands {
		shift := a.Sub(dd1.Mul(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).SetInt64(int64(n))))))
		var g *PolyOverField
		if fld := d.k.algebraicField(); fld != nil {
			g, err = PolyGCDModuloField(normalizePolyOverFieldInput(shift), d1, fld)
		} else {
			g, err = PolyGCD(normalizePolyOverFieldInput(shift), d1)
		}
		if err != nil {
			return nil, err
		}
		g = normalizePolyOverFieldInput(g)
		if g.Degree() <= 0 {
			continue // n is not a root of r
		}
		gn, err := polyPow(g, n)
		if err != nil {
			return nil, err
		}
		q = q.Mul(gn)
	}
	return normalizePolyOverFieldInput(q), nil
}

// specialDenominator is step 2: it returns A, B, C in k[t] and hs = p^(-n) with
// r = q*hs in k[t] for every solution q in k<t> of a*Dq + b*q = c (RdeSpecialDenomExp p.190,
// RdeSpecialDenomTan p.192; for a primitive t, k<t> = k[t], p.188).
func (d *rdeDriver) specialDenominator(a *PolyOverField, b, c *RationalFunc, s *DerivationStep) (*PolyOverField, *PolyOverField, *PolyOverField, *PolyOverField, error) {
	one := NewPolyOverFieldConst(rationalOne)
	switch {
	case d.info.Type == MonomialTypePrimitive:
		bp, err := rationalToPolyOverFieldExact(b, d.t)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("primitive monomial: b = %v is not in k[%s]: %w", b, d.t, err)
		}
		cp, err := rationalToPolyOverFieldExact(c, d.t)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("primitive monomial: c = %v is not in k[%s]: %w", c, d.t, err)
		}
		s.AddWork("nothing to do: k<t> = k[t] (p.188)", "")
		return a, bp, cp, one, nil
	case d.info.Type == MonomialTypeHyperexponential:
		res, dec, reason, err := rdeSpecialDenomExpDecide(a, b, c, d.D, d.t, d.k)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		if dec != rdeSolved {
			d.undecided("RdeSpecialDenomExp: %s", reason)
		}
		rdeRecordSpecial(s, res, dec, reason)
		return res.A, res.B, res.C, res.H, nil
	case d.info.Type == MonomialTypeHypertangent && !d.info.IsHyperbolic:
		res, dec, reason, err := rdeSpecialDenomTanDecide(a, b, c, d.D, d.t, d.k)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		if dec != rdeSolved {
			d.undecided("RdeSpecialDenomTan: %s", reason)
		}
		rdeRecordSpecial(s, res, dec, reason)
		return res.A, res.B, res.C, res.H, nil
	default:
		// Sect. 6.2 covers primitive, hyperexponential and hypertangent monomials only. Other
		// monomials can have special polynomials whose order in a solution is not bounded here.
		d.undecided("the special part of the denominator is not computed for a %v monomial", d.info.Type)
		s.AddWork("not computed for this monomial", d.info.Type.String())
		bp, err := rationalToPolyOverFieldExact(b, d.t)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		cp, err := rationalToPolyOverFieldExact(c, d.t)
		if err != nil {
			return nil, nil, nil, nil, err
		}
		return a, bp, cp, one, nil
	}
}

// rdeSpecialDenomExpDecide is RdeSpecialDenomExp (p.190) with a decided cancellation test.
// The returned decision is rdeSolved when the bound n is proved, rdeUndecided when the test
// alpha = m*eta + Dz/z could not be decided (then n is the bound without it, or the order of a
// verified witness).
func rdeSpecialDenomExpDecide(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, t string, k *rdeCoeffField) (*RdeSpecialDenomResult, rdeDecision, string, error) {
	a = normalizePolyOverFieldInput(a)
	if a.IsZero() {
		return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomExp: a must be non-zero")
	}
	if b == nil {
		b = rationalZero
	}
	if c == nil {
		c = rationalZero
	}
	p := NewPolyOverFieldVar(t) // the monic irreducible special polynomial
	if !specialDenomCoprime(a, p) {
		return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomExp: gcd(a, %s) != 1", t)
	}
	nb, nc, err := specialDenomValuations(b, c, p, t)
	if err != nil {
		return nil, rdeUndecided, "", err
	}
	n := specMinInt(0, nc-specMinInt(0, nb))
	decision, reason := rdeSolved, ""
	if nb == 0 { // possible cancellation
		aRF, err := polyOverFieldToRF(a)
		if err != nil {
			return nil, rdeUndecided, "", err
		}
		alpha, err := specialDenomRemainderConstant(b.Neg().Div(aRF), p, t) // -b(0)/a(0)
		if err != nil {
			return nil, rdeUndecided, "", err
		}
		eta, err := LambdaT(D, t)
		if err != nil || eta == nil || eta.IsZero() {
			return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomExp: %s is not hyperexponential", t)
		}
		m, dec := k.parametricLogDerivative(alpha, eta)
		switch dec {
		case rdeSolved:
			n = specMinInt(n, m)
		case rdeUndecided:
			decision, reason = rdeUndecided, fmt.Sprintf("is %v = m*(%v) + Dz/z with m in Z, z in k*?", alpha, eta)
			// A verified witness still gives the true m (it is unique, Lemma 6.2.2).
			if mm, ok := specialDenomIntegerShift(alpha, eta, D); ok {
				n = specMinInt(n, mm)
			}
		}
	}
	N := specMaxInt(0, specMaxInt(-nb, n-nc))
	res, err := specialDenomFinalize(a, b, c, D, p, n, N, t)
	if err != nil {
		return nil, rdeUndecided, "", err
	}
	res.setOrders(nb, nc, n, N)
	return res, decision, reason, nil
}

// rdeSpecialDenomTanDecide is RdeSpecialDenomTan (p.192) with the cancellation test decided
// over k(sqrt(-1)) (Lemma 6.2.4). sqrt(-1) must not be in k: a coefficient that mentions an
// algebraic constant makes the test undecided (the book's Exercise 6.1 covers that case).
func rdeSpecialDenomTanDecide(a *PolyOverField, b, c *RationalFunc, D *DiffOperator, t string, k *rdeCoeffField) (*RdeSpecialDenomResult, rdeDecision, string, error) {
	a = normalizePolyOverFieldInput(a)
	if a.IsZero() {
		return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomTan: a must be non-zero")
	}
	if b == nil {
		b = rationalZero
	}
	if c == nil {
		c = rationalZero
	}
	tp := NewPolyOverFieldVar(t)
	p := tp.Mul(tp).Add(NewPolyOverFieldConst(rationalOne)) // t^2 + 1
	if !specialDenomCoprime(a, p) {
		return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomTan: gcd(a, %s^2+1) != 1", t)
	}
	nb, nc, err := specialDenomValuations(b, c, p, t)
	if err != nil {
		return nil, rdeUndecided, "", err
	}
	n := specMinInt(0, nc-specMinInt(0, nb))
	decision, reason := rdeSolved, ""
	if nb == 0 { // possible cancellation
		aRF, err := polyOverFieldToRF(a)
		if err != nil {
			return nil, rdeUndecided, "", err
		}
		// alpha*sqrt(-1) + beta <- Remainder(-b/a, p)
		alpha, beta, err := specialDenomRemainderLinearParts(b.Neg().Div(aRF), p, t)
		if err != nil {
			return nil, rdeUndecided, "", err
		}
		eta, err := LambdaT(D, t) // Dt/(t^2+1)
		if err != nil || eta == nil || eta.IsZero() {
			return nil, rdeUndecided, "", fmt.Errorf("RdeSpecialDenomTan: %s is not hypertangent", t)
		}
		m, dec, err := k.tanSpecialIndex(alpha, beta, eta)
		if err != nil {
			return nil, rdeUndecided, "", err
		}
		switch dec {
		case rdeSolved:
			n = specMinInt(n, m)
		case rdeUndecided:
			decision = rdeUndecided
			reason = fmt.Sprintf("is %v*sqrt(-1) + %v = 2m*(%v)*sqrt(-1) + Dz/z with m in Z, z in k(sqrt(-1))*?", alpha, beta, eta)
		}
	}
	N := specMaxInt(0, specMaxInt(-nb, n-nc))
	res, err := specialDenomFinalize(a, b, c, D, p, n, N, t)
	if err != nil {
		return nil, rdeUndecided, "", err
	}
	res.setOrders(nb, nc, n, N)
	return res, decision, reason, nil
}

// degreeBound is step 3 (Sect. 6.3): an upper bound on deg(q) for every solution q in k[t] of
// a*Dq + b*q = c, by the monomial-specific algorithms. An undecided cancellation test is recorded
// and the bound without it is used.
func (d *rdeDriver) degreeBound(a, b, c *PolyOverField) (int, error) {
	const minusInfinity = -(1 << 30)
	a, b, c = normalizePolyOverFieldInput(a), normalizePolyOverFieldInput(b), normalizePolyOverFieldInput(c)
	da, dc := a.Degree(), c.Degree()
	db := minusInfinity
	if !b.IsZero() {
		db = b.Degree()
	}
	if dc < 0 {
		dc = minusInfinity
	}
	alpha := func() *RationalFunc { return b.LeadingCoeff().Neg().Div(a.LeadingCoeff()).Simplify() }
	rdeNoteDegrees(d.boundS, da, db, dc)
	switch d.info.Type {
	case MonomialTypePrimitive:
		if d.baseCaseFaithful() {
			return d.degreeBoundBase(da, db, dc, alpha)
		}
		return d.degreeBoundPrim(a, b, da, db, dc, alpha)
	case MonomialTypeHyperexponential:
		return d.degreeBoundExp(da, db, dc, alpha)
	default:
		return d.degreeBoundNonLinear(a, b, da, db, dc)
	}
}

// degreeBoundBase is RdeBoundDegreeBase (p.199, Corollary 6.3.1): D = d/dt over a field of constants.
// A faithful (steps-mode) run uses it; the shipped run keeps degreeBoundPrim, whose bound is the same
// except that it is one larger for d_b = d_a.
func (d *rdeDriver) degreeBoundBase(da, db, dc int, alpha func() *RationalFunc) (int, error) {
	n := max(0, dc-max(db, da-1))
	rdeNoteBoundBaseFormula(d.boundS, n)
	if db == da-1 {
		m, dec := d.k.integerConstant(alpha())
		rdeNoteCancellation(d.boundS, "d_b = d_a - 1: is m = -lc(b)/lc(a) an integer?", dec, m, alpha)
		switch dec {
		case rdeSolved:
			n = max(0, max(m, dc-db))
		case rdeUndecided:
			d.undecided("RdeBoundDegreeBase: is -lc(b)/lc(a) an integer?")
		}
	}
	return n, nil
}

// degreeBoundPrim is RdeBoundDegreePrim (p.198).
func (d *rdeDriver) degreeBoundPrim(a, b *PolyOverField, da, db, dc int, alpha func() *RationalFunc) (int, error) {
	eta := d.info.Eta
	n := 0
	if db > da {
		n = max(0, dc-db)
	} else {
		n = max(0, dc-da+1)
	}
	rdeNoteBoundFormula(d.boundS, da, db, n)
	if db == da-1 {
		m, dec, err := d.k.limitedIntegralIndex(alpha(), eta)
		if err != nil {
			return 0, err
		}
		rdeNoteCancellation(d.boundS, "d_b = d_a - 1: is α = -lc(b)/lc(a) equal to m·Dt + Dz with m in Z, z in k?", dec, m, alpha)
		switch dec {
		case rdeSolved:
			n = max(n, m)
		case rdeUndecided:
			d.undecided("RdeBoundDegreePrim: is %v = m*(%v) + Dz with m in Z, z in k?", alpha(), eta)
		}
	}
	if db == da {
		z, dec := d.k.logDerivative(alpha())
		rdeNoteCancellation(d.boundS, "d_b = d_a: is α = -lc(b)/lc(a) equal to Dz/z with z in k*?", dec, 0, alpha)
		switch dec {
		case rdeUndecided:
			d.undecided("RdeBoundDegreePrim: is %v = Dz/z with z in k*?", alpha())
		case rdeSolved:
			// beta <- -lc(a*Dz + b*z)/(z*lc(a)); it matters only when deg(a*Dz + b*z) = deg(a) - 1
			// (proof of Lemma 6.3.3 (iii)).
			dz := d.k.D.DerivRationalFunc(z)
			B := d.reduce(a.Mul(NewPolyOverFieldConst(dz)).Add(b.Mul(NewPolyOverFieldConst(z))))
			if !B.IsZero() && B.Degree() == da-1 {
				beta := B.LeadingCoeff().Neg().Div(z.Mul(a.LeadingCoeff())).Simplify()
				m, dec2, err := d.k.limitedIntegralIndex(beta, eta)
				if err != nil {
					return 0, err
				}
				rdeNoteCancellation(d.boundS, "β = -lc(a·Dz + b·z)/(z·lc(a)): is β = m·Dt + Dw with m in Z, w in k?", dec2, m,
					func() *RationalFunc { return beta })
				switch dec2 {
				case rdeSolved:
					n = max(n, m)
				case rdeUndecided:
					d.undecided("RdeBoundDegreePrim: is %v = m*(%v) + Dw with m in Z, w in k?", beta, eta)
				}
			}
		}
	}
	return n, nil
}

// degreeBoundExp is RdeBoundDegreeExp (p.200).
func (d *rdeDriver) degreeBoundExp(da, db, dc int, alpha func() *RationalFunc) (int, error) {
	n := max(0, dc-max(db, da))
	rdeNoteBoundExpFormula(d.boundS, n)
	if da == db {
		eta := d.info.Lambda
		m, dec := d.k.parametricLogDerivative(alpha(), eta)
		rdeNoteCancellation(d.boundS, "d_a = d_b: is α = -lc(b)/lc(a) equal to m·Dt/t + Dz/z with m in Z, z in k*?", dec, m, alpha)
		switch dec {
		case rdeSolved:
			n = max(n, m)
		case rdeUndecided:
			d.undecided("RdeBoundDegreeExp: is %v = m*(%v) + Dz/z with m in Z, z in k*?", alpha(), eta)
			if mm, ok := specialDenomIntegerShift(alpha(), eta, d.k.D); ok {
				n = max(n, mm)
			}
		}
	}
	return n, nil
}

// degreeBoundNonLinear is RdeBoundDegreeNonLinear (p.201): delta = deg(Dt) >= 2, lambda = lc(Dt).
func (d *rdeDriver) degreeBoundNonLinear(a, b *PolyOverField, da, db, dc int) (int, error) {
	delta := d.info.Delta
	lambda, err := rdeLeadingCoefficientOfDt(d.D, d.t)
	if err != nil {
		return 0, err
	}
	n := max(0, dc-max(da+delta-1, db))
	rdeNoteBoundNonLinearFormula(d.boundS, delta, n)
	if db == da+delta-1 {
		alpha := func() *RationalFunc { return b.LeadingCoeff().Neg().Div(lambda.Mul(a.LeadingCoeff())) }
		m, dec := d.k.integerConstant(alpha())
		rdeNoteCancellation(d.boundS, "d_b = d_a + δ - 1: is m = -lc(b)/(λ·lc(a)) an integer?", dec, m, alpha)
		switch dec {
		case rdeSolved:
			n = max(n, max(m, dc-db))
		case rdeUndecided:
			d.undecided("RdeBoundDegreeNonLinear: is -lc(b)/(lambda*lc(a)) an integer?")
		}
	}
	return n, nil
}

// rdeLeadingCoefficientOfDt returns lambda(t) = lc(Dt) for a monomial with Dt in k[t].
func rdeLeadingCoefficientOfDt(D *DiffOperator, t string) (*RationalFunc, error) {
	dt := D.VarDeriv[t]
	if dt == nil || dt.IsZero() {
		return nil, fmt.Errorf("D(%s) = 0", t)
	}
	poly, err := rationalToPolyOverFieldExact(dt, t)
	if err != nil {
		return nil, fmt.Errorf("D(%s) = %v is not a polynomial in %s: %w", t, dt, t, err)
	}
	return poly.LeadingCoeff(), nil
}
