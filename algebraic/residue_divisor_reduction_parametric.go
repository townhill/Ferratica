package algebraic

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"

	"ferratica/polynomial"
)

// Parametric full-residue-divisor reduction (Ferratica-i53a).
//
// Setting. The integrand carries symbolic parameters (a, b, c, d in (a+b x^3)^(1/3)/(c+d x^3)^2),
// so the residue polynomial R(z) has coefficients in K = Q(params) and the Q-only lattice
// machinery of CertifyCommonResidueLattice cannot even factor it ("constant term must be
// constant"). Trager's thesis Ch.6 §6.3 (printed pp.283-284, Trager/images/Chapter 6/page_281.png
// and page_282.png) says how to reduce such a constant field to a finite one: "The first n
// reductions will replace parameters by integer values", and "Instead of testing whether each
// reduction step is good it is enough that the reduction from the original coefficient field to
// the finite fields are good": the COMPOSITE reduction params -> integers -> F_p is what has to be
// good.
//
// Soundness of certifying at ONE integer point sigma. Let r_1..r_n be the nonzero roots of R over
// the algebraic closure of Q(params) and V their Q-span. Schultz's criterion (Trager Ch.5 §5.3,
// printed p.278): the integral is elementary iff for a Q-basis b_1..b_m of V, r_k = sum_j m_kj b_j,
// every combination divisor C_j = sum_k m_kj D_k is torsion, D_k being the sum of the places where
// the integrand has residue r_k. Equivalently the element sum_k D_k (x) r_k of Pic^0 (x) V is zero.
// At a GOOD specialization sigma the residues specialize to the roots of R_sigma, the divisors D_k
// to the divisors D_k^sigma of the specialized problem, and (Trager p.283) reduction of divisor
// classes is a group homomorphism; V maps ONTO the Q-span V_sigma of the specialized residues. So
// the generic element maps to sum_k D_k^sigma (x) r_k^sigma, which is therefore zero in
// Pic^0(C_sigma) (x) V_sigma whenever the generic integral is elementary. Writing that element in
// ANY Q-basis of V_sigma shows every combination divisor of that basis is torsion. Contrapositive:
// a non-torsion combination divisor of the specialized problem at one good sigma proves the
// generic integral non-elementary. The specialized problem is exactly the numeric one
// scanResidueDivisorReduction already solves over Q (two-prime order incompatibility, Trager
// Cor 6.5, printed p.283). Failing to certify at a sigma proves nothing: torsion at a special sigma
// says nothing about the generic class, so the search simply goes on.
//
// Good sigma (each condition exact; the printed reason of a rejected point names the failing one):
//   G1  every coefficient denominator of A, D', den, the minimal polynomial and R is nonzero at
//       sigma, and a denominator that is a polynomial in x keeps its x-degree (Trager p.284:
//       "the denominators and leading coefficients of all polynomials of interest do not vanish").
//   G2  the radicand M_sigma keeps its x-degree and is squarefree over Q, so the curve reduces
//       well and {1, y, ..., y^(d-1)}, an integral basis of y^d = M for squarefree M, "is still an
//       integral basis" (p.284).
//   G3  den_sigma keeps its degree (its leading coefficient does not vanish: the projection of the
//       divisor support stays finite, p.284), is squarefree, and deg gcd(den_sigma, M_sigma) equals
//       the generic deg gcd(den, M): no unramified pole becomes a branch pole and none is lost. The
//       generic degree is the exact gcd over Q(params) (polynomial.PolyGCD).
//   G4  deg R_sigma = deg R, the power of z dividing R_sigma equals the generic one, and the
//       squarefree-decomposition SHAPE of the z-free part (multiplicity m -> degree of the product
//       of the factors of multiplicity m, polynomial.Squarefree) equals the generic shape. No two
//       residues merge and no nonzero residue becomes 0.
//   G5  R_sigma, R with the parameters substituted, agrees up to a nonzero rational scalar (R is
//       only determined up to one global unit) with the residue polynomial recomputed from the
//       specialized A and den by the function the log part used to build R, and D'_sigma is the
//       derivative of den_sigma.
//   G6  the residues at infinity are zero at sigma: the generic residue polynomial at infinity was
//       PROVED to have only the root 0 (infinityResidueProbe.provedNoNonzeroResidues, a monomial
//       c*z^k), and its specialization is still a monomial of the same degree.
//
// Budget (CLAUDE.md §7 override, documented here): sigma is enumerated shell by shell over
// {1..T}^n, T = 1, 2, ..., exactly like polynomial/parametric_infinity_nontorsion.go, and the
// search stops after parametricReductionGoodBudget GOOD points without a certificate, after
// parametricReductionExaminedBudget points EXAMINED (good or not), or once T exceeds
// parametricReductionMaxShell. That is a SEARCH budget: what it cuts off is only the hunt for a
// certifying point, and exhausting it is an honest decline, never a verdict. The complete
// procedure would keep enumerating (a certifying point exists whenever the generic divisor is
// non-torsion and the bad locus is a proper closed set, but no bound on T is known here).
//
// The examined budget (Ferratica-itcno) bounds a search whose points are almost all bad
// or without a model: the good budget never fills, and {1..6}^n has 6^7 = 279,936 points at
// n = 7. It is 4^7 = 16384, so it changes nothing for n <= 5 (6^5 = 7776 points in all) and still
// covers every shell T <= 4 at n = 7. What it gives up is a certifying point first reached after
// 16384 others, at n >= 6 only.

const (
	// parametricReductionGoodBudget is the number of GOOD sigma tried without a certificate before
	// the search declines.
	parametricReductionGoodBudget = 8
	// parametricReductionMaxShell is the largest shell T of {1..T}^n that is enumerated.
	parametricReductionMaxShell = 6
	// parametricReductionExaminedBudget is the number of sigma examined (specialize calls, of any
	// status) before the search declines; see the budget paragraph above.
	parametricReductionExaminedBudget = 16384
)

// parametricResidueInput is the data the log part hands to the residue-lattice pipeline.
type parametricResidueInput struct {
	A           *AlgebraicFunction
	DPrime, den *polynomial.PolyOverField
	Rz          *polynomial.PolyOverField
	f           *AlgebraicFunction
	basis       *IntegralBasis
	D           *polynomial.DiffOperator
	field       *polynomial.DifferentialField
	// skipInfinityResidues omits condition G6. The torsion order bound
	// (quadratic_torsion_parametric.go) reads only the class of one finite orbit, which the
	// residues over x = infinity do not enter; the combination-divisor proof above needs G6.
	skipInfinityResidues bool
	// requirePlaceReductionModel is set by scanParametricPlaceReduction, which can use a sigma
	// only when placeReductionModelAvailable finds a model for the specialized curve
	// (Ferratica-itcno). The context then declines before any search when NO sigma
	// keeping deg M (G2) can have a model (placeReductionModelPossibleForShape), and specialize
	// tests the model right after the radicand degree, before the costly G2-G6 work. The torsion
	// order bound leaves it unset: it reads sigmas without a model too (quadratic_torsion_parametric.go).
	requirePlaceReductionModel bool
}

// parametricGenericData is what is computed once over Q(params) and compared with every sigma.
type parametricGenericData struct {
	xVar, yVar, zVar string
	params           []string
	d                int // extension degree
	degM             int // x-degree of the radicand
	gcdDegDenM       int // deg gcd(den, M) over Q(params): the branch-pole part
	rzDeg            int
	zPower           int
	shape            map[int]int // multiplicity -> degree of the product of that multiplicity's factors
	infPoly          *polynomial.PolyOverField
	usesRamification bool // the log part built R with computeResiduePolynomialWithRamification
}

// parametricReductionContext bundles the input with its generic invariants.
type parametricReductionContext struct {
	in  parametricResidueInput
	gen parametricGenericData
}

// parametricSpecialization is the numeric problem at one good sigma.
type parametricSpecialization struct {
	Sigma  map[string]int
	Ext    *AlgebraicExtension
	Basis  *IntegralBasis
	A      *AlgebraicFunction
	DPrime *polynomial.PolyOverField
	Den    *polynomial.PolyOverField
	Rz     *polynomial.PolyOverField
}

// parametricSigmaStatus classifies a candidate sigma.
type parametricSigmaStatus int

const (
	parametricSigmaBad parametricSigmaStatus = iota // one of G1-G6 fails
	// parametricSigmaNoModel: no Weierstrass model exists for the specialized curve, so the point
	// cannot be tried. Without requirePlaceReductionModel the data passed G1-G4 and G6 first; with it
	// the model is tested right after the radicand degree, so the status says nothing about G2-G6.
	parametricSigmaNoModel
	parametricSigmaGood
)

// parametricReductionTrial records one enumerated sigma, for the tests and the debug log.
type parametricReductionTrial struct {
	Sigma       map[string]int
	Rendered    string
	Status      parametricSigmaStatus
	Reason      string // why the point was rejected / declined; "" for a point whose scan ran to completion
	Orders      []PlaceReductionOrder
	Certificate *MixedResidueCertificate
}

// parametricReductionScan is the full record of one search.
type parametricReductionScan struct {
	Params      []string
	Trials      []parametricReductionTrial
	Certificate *MixedResidueCertificate
	Decline     string // why the search never started or ended without a certificate
}

// ---------------------------------------------------------------------------------------------
// Entry points
// ---------------------------------------------------------------------------------------------

// residuePolynomialHasParameterCoefficients reports whether R has symbolic-parameter coefficients
// (so the Q lattice cannot be built) as opposed to algebraic-constant coefficients, which the
// coefficient-field path owns.
func residuePolynomialHasParameterCoefficients(Rz *polynomial.PolyOverField, field *polynomial.DifferentialField) bool {
	if Rz == nil || Rz.Degree() < 1 {
		return false
	}
	if field != nil && field.HasAlgebraicConstants() {
		return false
	}
	return !polynomial.PolyOverFieldHasRationalCoeffs(Rz)
}

// parametricPlaceReductionFallback certifies the integral non-elementary by reducing the FULL
// residue divisors of a parametric problem at a good integer specialization of the parameters
// (see the file comment). ok=false is a decline (never a verdict, never "elementary").
func parametricPlaceReductionFallback(
	A *AlgebraicFunction,
	DPrime, den *polynomial.PolyOverField,
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	Rz *polynomial.PolyOverField,
) (*MixedResidueCertificate, bool) {
	if A == nil || A.Rep == nil || DPrime == nil || den == nil || f == nil || basis == nil ||
		basis.Extension == nil || basis.Extension.MinimalPoly == nil || Rz == nil {
		return nil, false
	}
	if !residuePolynomialHasParameterCoefficients(Rz, field) {
		return nil, false
	}
	key := Rz.String() + "|" + A.Rep.String() + "|" + den.String() + "|" + basis.Extension.MinimalPoly.String()
	if cert, hit := parametricReductionCacheLookup(key); hit {
		return cert, cert != nil
	}
	scan := scanParametricPlaceReduction(parametricResidueInput{
		A: A, DPrime: DPrime, den: den, Rz: Rz, f: f, basis: basis, D: D, field: field,
	})
	if scan.Certificate == nil {
		mrlDebugf("parametric place reduction declined: %s (%d sigma examined)", scan.Decline, len(scan.Trials))
	}
	parametricReductionCacheStore(key, scan.Certificate)
	if scan.Certificate == nil {
		return nil, false
	}
	return copyMixedResidueCertificate(scan.Certificate), true
}

func copyMixedResidueCertificate(c *MixedResidueCertificate) *MixedResidueCertificate {
	if c == nil {
		return nil
	}
	out := *c
	out.PrimeOrders = append([]PlaceReductionOrder(nil), c.PrimeOrders...)
	return &out
}

// The search is deterministic in its inputs, and IntegrateLogPart re-enters the residue-lattice
// pipeline several times on the same input, so both outcomes (certificate or decline) are memoized.
const parametricReductionCacheCap = 64

var parametricReductionCache = struct {
	mu sync.Mutex
	m  map[string]*MixedResidueCertificate
}{m: map[string]*MixedResidueCertificate{}}

func parametricReductionCacheLookup(key string) (*MixedResidueCertificate, bool) {
	parametricReductionCache.mu.Lock()
	defer parametricReductionCache.mu.Unlock()
	c, hit := parametricReductionCache.m[key]
	return copyMixedResidueCertificate(c), hit
}

func parametricReductionCacheStore(key string, cert *MixedResidueCertificate) {
	parametricReductionCache.mu.Lock()
	defer parametricReductionCache.mu.Unlock()
	if len(parametricReductionCache.m) >= parametricReductionCacheCap {
		parametricReductionCache.m = map[string]*MixedResidueCertificate{}
	}
	parametricReductionCache.m[key] = copyMixedResidueCertificate(cert)
}

// ---------------------------------------------------------------------------------------------
// The search
// ---------------------------------------------------------------------------------------------

// scanParametricPlaceReduction runs the sigma search and returns everything it examined.
func scanParametricPlaceReduction(in parametricResidueInput) *parametricReductionScan {
	return scanParametricPlaceReductionWithBudget(in, parametricReductionExaminedBudget)
}

// scanParametricPlaceReductionWithBudget is the search with an explicit examined budget (the tests
// use a small one).
func scanParametricPlaceReductionWithBudget(in parametricResidueInput, examinedBudget int) *parametricReductionScan {
	scan := &parametricReductionScan{}
	// tryGoodSigma runs only on a sigma with a model (specialize's parametricSigmaGood), so the
	// scan asks the context to rule the model out as early as it can (Ferratica-itcno).
	scanIn := in
	scanIn.requirePlaceReductionModel = true
	ctx, why := newParametricReductionContext(scanIn)
	if ctx == nil {
		scan.Decline = why
		return scan
	}
	scan.Params = ctx.gen.params
	n := len(ctx.gen.params)
	good := 0
	for T := 1; T <= parametricReductionMaxShell && scan.Certificate == nil && good < parametricReductionGoodBudget &&
		len(scan.Trials) < examinedBudget; T++ {
		parametricForEachShellPoint(n, T, func(pt []int) bool {
			if len(scan.Trials) >= examinedBudget {
				return true
			}
			sigma := make(map[string]int, n)
			for i, name := range ctx.gen.params {
				sigma[name] = pt[i]
			}
			trial := parametricReductionTrial{Sigma: sigma, Rendered: parametricRenderSigma(ctx.gen.params, pt)}
			spec, status, reason := ctx.specialize(sigma)
			trial.Status, trial.Reason = status, reason
			if status != parametricSigmaGood {
				mrlDebugf("parametric-reduction sigma=(%s) rejected: %s", trial.Rendered, reason)
				scan.Trials = append(scan.Trials, trial)
				return false
			}
			good++
			ctx.tryGoodSigma(spec, &trial)
			scan.Trials = append(scan.Trials, trial)
			if trial.Certificate != nil {
				scan.Certificate = trial.Certificate
				return true
			}
			return good >= parametricReductionGoodBudget
		})
	}
	switch {
	case scan.Certificate != nil:
	case len(scan.Trials) >= examinedBudget && good < parametricReductionGoodBudget:
		scan.Decline = fmt.Sprintf("search budget exhausted without a certificate: %d sigma examined (examined budget %d), %d good sigma tried (budget %d) (CLAUDE.md §7: a search budget, not a verdict)",
			len(scan.Trials), examinedBudget, good, parametricReductionGoodBudget)
	default:
		scan.Decline = fmt.Sprintf("search budget exhausted without a certificate: %d good sigma tried (budget %d), shells up to T=%d (CLAUDE.md §7: a search budget, not a verdict)",
			good, parametricReductionGoodBudget, parametricReductionMaxShell)
	}
	return scan
}

// tryGoodSigma builds the common residue lattice of the specialized problem over Q and scans its
// full residue divisors; a certificate is recorded on trial.
func (c *parametricReductionContext) tryGoodSigma(spec *parametricSpecialization, trial *parametricReductionTrial) {
	bundle, status, ok, err := CertifyCommonResidueLattice(spec.Rz, 100000, 0)
	if err != nil || !ok || bundle == nil {
		trial.Reason = fmt.Sprintf("residue lattice of the specialization not built: status=%q err=%v", status, err)
		mrlDebugf("parametric-reduction sigma=(%s) %s", trial.Rendered, trial.Reason)
		return
	}
	// infinityResiduesZero: proved generically and re-checked at sigma (G6).
	scan := scanResidueDivisorReduction(bundle.Field, bundle.Lattice, spec.A, spec.DPrime, spec.Den, spec.Basis, spec.Rz, true)
	trial.Orders = scan.Orders
	mrlDebugf("parametric-reduction sigma=(%s) good; %d orders:%s", trial.Rendered, len(scan.Orders), parametricOrdersText(scan.Orders))
	if scan.Certificate == nil {
		return
	}
	cert := copyMixedResidueCertificate(scan.Certificate)
	cert.ResidueLatticeCertificate = bundle.Certificate
	// The scan proved the SPECIALIZED integral non-elementary; G1-G6 make sigma a good
	// specialization, which carries that proof back to the parametric integral (file comment).
	cert.Proof = ResidueDivisorProofParametricSpecialization
	cert.Description = fmt.Sprintf(
		"parametric residue polynomial over Q(%s): at the integer specialization sigma = (%s) of the parameters, which is a good reduction (denominators and leading coefficients nonvanishing, radicand and pole denominator squarefree with the same branch-pole part, residue polynomial of the same degree and squarefree shape, residues at infinity still zero), the specialized problem was reduced as follows. %s "+
			"Trager Ch.6 §6.3 (printed pp.283-284): the parameters may be replaced by integers first as long as the composite reduction to the finite field is good, and reduction of divisor classes under a good specialization is a group homomorphism onto the specialized residue span, so an elementary generic integral would make every combination divisor of ANY Q-basis of the specialized residues torsion, contradicting the non-torsion combination found at sigma; hence the parametric integral is NON-ELEMENTARY.",
		strings.Join(c.gen.params, ","), trial.Rendered, scan.Certificate.Description)
	trial.Certificate = cert
}

// ---------------------------------------------------------------------------------------------
// Generic invariants
// ---------------------------------------------------------------------------------------------

// newParametricReductionContext computes the generic invariants. A nil context carries the reason
// the search cannot start (always a decline).
func newParametricReductionContext(in parametricResidueInput) (*parametricReductionContext, string) {
	if in.A == nil || in.A.Rep == nil || in.DPrime == nil || in.den == nil || in.Rz == nil || in.f == nil ||
		in.basis == nil || in.basis.Extension == nil || in.basis.Extension.MinimalPoly == nil {
		return nil, "missing input"
	}
	if in.field != nil && in.field.HasAlgebraicConstants() {
		return nil, "the constant field carries an algebraic constant, which an integer point cannot specialize"
	}
	ext := in.basis.Extension
	mp := ext.MinimalPoly
	xVar, yVar := ext.BaseVar, ext.ExtVar
	if xVar == "" || yVar == "" || in.Rz.Var == "" {
		return nil, "unnamed variables"
	}
	// The derivation must be plain d/dx on the base: D' is then the formal derivative of den, and
	// the recomputation at sigma uses the same derivation.
	if in.D == nil || in.D.VarDeriv == nil || in.D.VarDeriv[xVar] == nil || !in.D.VarDeriv[xVar].IsOne() {
		return nil, "the derivation of the base variable is not d/dx"
	}
	d := mp.Degree()
	if (d != 2 && d != 3) || mp.Head == nil || mp.Head.Next != nil || mp.Head.Exp != d ||
		mp.Head.Coeff == nil || !mp.Head.Coeff.IsOne() {
		return nil, "the curve is not a monic binomial y^d = M(x) with d in {2,3}"
	}
	M, okM := extensionRadicand(ext)
	if !okM {
		return nil, "radicand not extractable"
	}
	gen := parametricGenericData{xVar: xVar, yVar: yVar, zVar: in.Rz.Var, d: d}
	gen.degM = polyMVDegreeInVarLocal(M, xVar)
	if gen.degM < 1 {
		return nil, "constant radicand"
	}
	// Every sigma the scan can use passes G2, so its radicand has x-degree exactly degM and is
	// squarefree, and it has a model (placeReductionModelAvailable). When no model exists for any
	// squarefree radicand of that degree, no sigma can ever be tried: the full enumeration (6^n
	// points) would end in the same decline (Ferratica-itcno). A decline, never a verdict.
	if in.requirePlaceReductionModel && !placeReductionModelPossibleForShape(d, gen.degM) {
		return nil, fmt.Sprintf("no place-reduction model exists for y^%d = M(x) with M squarefree of degree %d, so no sigma passing G2 could be tried", d, gen.degM)
	}
	gen.params = parametricCollectParams(in, xVar, yVar)
	if len(gen.params) == 0 {
		return nil, "no symbolic parameters"
	}
	if v, ok := parametricImaginaryUnitAmong(gen.params); ok {
		return nil, fmt.Sprintf("%q is the imaginary unit, an algebraic constant that an integer point cannot specialize", v)
	}
	// y^2 = cubic: the one model needs the depressed linear coefficient to vanish at sigma. When
	// that provably happens at no positive integer point, no sigma can be tried and the search would
	// only spend its examined budget (Ferratica-b0o0q). A decline, never a verdict.
	if in.requirePlaceReductionModel && d == 2 {
		if never, why := sqrtCubicModelImpossibleAtPositiveSigma(M, xVar, gen.params); never {
			return nil, fmt.Sprintf("no sqrt-cubic model at any positive integer sigma: the model needs %s to vanish, and its coefficients all have one sign", why)
		}
	}
	// The residues at infinity must be PROVED zero on the parametric input; nothing is checked at
	// sigma in their place.
	if !in.skipInfinityResidues {
		probe := newInfinityResidueProbe(in.f, in.basis, in.D, in.field)
		if !probe.provedNoNonzeroResidues() {
			return nil, "the residues at infinity are not proved zero on the parametric input"
		}
		gen.infPoly = probe.polynomialAtInfinity()
	}

	// Generic branch-pole part.
	MPoly := polynomial.PolyMVToPolyOverField(M, xVar)
	if MPoly == nil || MPoly.IsZero() || MPoly.Degree() != gen.degM {
		return nil, "radicand not convertible"
	}
	g, err := polynomial.PolyGCD(in.den, MPoly)
	if err != nil || g == nil || g.IsZero() {
		return nil, "generic gcd(den, M) failed"
	}
	gen.gcdDegDenM = g.Degree()

	// Generic residue shape.
	gen.rzDeg = in.Rz.Degree()
	stripped, zPow := splitResidueMonomialFactor(in.Rz)
	gen.zPower = zPow
	shape, okS := parametricResidueShape(stripped)
	if !okS {
		return nil, "generic squarefree shape of R unavailable"
	}
	gen.shape = shape
	gen.usesRamification = ramificationGroupsAreNontrivial(residuePolynomialRamificationGroups(in.den, ext))
	return &parametricReductionContext{in: in, gen: gen}, ""
}

// parametricImaginaryUnitAmong reports a collected "parameter" that is the imaginary unit
// (Ferratica-p908u). Trager Ch.6 section 6.3 (printed pp.283-284,
// Trager/images/Chapter 6/page_281.png and page_282.png) replaces only the TRANSCENDENTAL
// generators of the constant field by integers; the algebraic one stays as its defining
// polynomial. The field-based guard above sees i only when a field is passed, and several model
// changes inside the core re-enter with field = nil, after which i looks like any other symbol: the
// torsion order bound then substituted i = 2 and studied a different curve-with-divisor
// (HANG_INVESTIGATION_Tuesday.md: about 980 s, 437 s of it in one squarefree test). The symbol is
// fixed in this codebase: the parser's unit is i (polynomial.isImaginaryUnitSymbolName) and the
// parallel Risch closure adds i_const. Declining is not a verdict.
func parametricImaginaryUnitAmong(params []string) (string, bool) {
	for _, v := range params {
		if strings.EqualFold(v, "i") || v == "i_const" {
			return v, true
		}
	}
	return "", false
}

// parametricCollectParams returns the sorted names of every variable in a coefficient of A, D',
// den, the minimal polynomial or R other than the base variable, the extension variable and the
// residue variable.
func parametricCollectParams(in parametricResidueInput, xVar, yVar string) []string {
	seen := map[string]bool{}
	addRF := func(r *polynomial.RationalFunc) {
		if r == nil {
			return
		}
		for _, v := range collectPolyMVVars(r.Num) {
			seen[v] = true
		}
		for _, v := range collectPolyMVVars(r.Den) {
			seen[v] = true
		}
	}
	addPoly := func(p *polynomial.PolyOverField) {
		if p == nil {
			return
		}
		addRF(p.Const)
		for t := p.Head; t != nil; t = t.Next {
			addRF(t.Coeff)
		}
	}
	addPoly(in.A.Rep)
	addPoly(in.DPrime)
	addPoly(in.den)
	addPoly(in.basis.Extension.MinimalPoly)
	addPoly(in.Rz)
	delete(seen, xVar)
	delete(seen, yVar)
	delete(seen, in.Rz.Var)
	out := make([]string, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Strings(out)
	return out
}

// parametricResidueShape returns multiplicity m -> degree of the product of the factors of
// multiplicity m in the squarefree decomposition of p (Yun; polynomial.Squarefree). ok=false when
// the decomposition is unavailable or inconsistent with deg p.
func parametricResidueShape(p *polynomial.PolyOverField) (map[int]int, bool) {
	shape := map[int]int{}
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return shape, p != nil && !p.IsZero()
	}
	sq, err := polynomial.Squarefree(p)
	if err != nil {
		return nil, false
	}
	total := 0
	for i := 1; i < len(sq); i++ {
		if sq[i] == nil || sq[i].Degree() < 1 {
			continue
		}
		shape[i] = sq[i].Degree()
		total += i * sq[i].Degree()
	}
	if total != p.Degree() {
		return nil, false
	}
	return shape, true
}

func parametricShapesEqual(a, b map[int]int) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		if b[k] != v {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------------------------------
// Specialization and the goodness predicate
// ---------------------------------------------------------------------------------------------

// specialize substitutes the integers of sigma for the parameters and checks G1-G6. The status is
// parametricSigmaGood only when every check passed and the specialization is usable; the reason
// names the first check that failed.
func (c *parametricReductionContext) specialize(sigma map[string]int) (*parametricSpecialization, parametricSigmaStatus, string) {
	gen := c.gen
	in := c.in
	subs := make(map[string]*polynomial.RationalFunc, len(sigma))
	assign := make(map[string]*big.Rat, len(sigma))
	for name, v := range sigma {
		subs[name] = polynomial.NewRationalConst(big.NewRat(int64(v), 1))
		assign[name] = big.NewRat(int64(v), 1)
	}
	bad := func(format string, args ...interface{}) (*parametricSpecialization, parametricSigmaStatus, string) {
		return nil, parametricSigmaBad, fmt.Sprintf(format, args...)
	}

	// G1/G2: the minimal polynomial and the radicand.
	mpS, why := specializePolyOverFieldParams(in.basis.Extension.MinimalPoly, subs, gen.xVar, false)
	if why != "" {
		return bad("G1 minimal polynomial: %s", why)
	}
	specExt := NewAlgebraicExtension(mpS, gen.xVar, gen.yVar)
	MS, okM := extensionRadicand(specExt)
	if !okM {
		return bad("G2 the specialized curve is not y^d = M(x)")
	}
	mCoeffs, okC := polyCoeffsOverQ(MS, gen.xVar)
	if !okC {
		return bad("G2 the specialized radicand is not a polynomial over Q")
	}
	MPoly := polyOverFieldFromRatCoeffs(gen.xVar, ratCoeffSlice(mCoeffs))
	if MPoly.Degree() != gen.degM {
		return bad("G2 the radicand degree drops from %d to %d", gen.degM, MPoly.Degree())
	}
	// The scan cannot try a sigma without a model, so it tests the model before the costly
	// squarefree, gcd and residue-polynomial checks below (Ferratica-itcno). The torsion
	// order bound, which reads such sigmas, keeps the test at the end.
	if in.requirePlaceReductionModel && !placeReductionModelAvailable(specExt) {
		return nil, parametricSigmaNoModel, "no Weierstrass model for the specialized curve (tested before G2-G6)"
	}
	if !polyOverFieldIsSquarefree(MPoly) {
		return bad("G2 the radicand is not squarefree at sigma")
	}

	// G1/G3: the pole denominator.
	denS, why := specializePolyOverFieldParams(in.den, subs, gen.xVar, true)
	if why != "" {
		return bad("G3 pole denominator: %s", why)
	}
	if !polynomial.PolyOverFieldHasRationalCoeffs(denS) {
		return bad("G3 pole denominator not over Q at sigma")
	}
	if !polyOverFieldIsSquarefree(denS) {
		return bad("G3 the pole denominator is not squarefree at sigma")
	}
	g, err := polynomial.PolyGCD(denS, MPoly)
	if err != nil || g == nil || g.IsZero() {
		return bad("G3 gcd(den, M) failed at sigma")
	}
	if g.Degree() != gen.gcdDegDenM {
		return bad("G3 deg gcd(den, M) changes from %d to %d (a pole moves onto or off a branch point)", gen.gcdDegDenM, g.Degree())
	}

	// G1: the numerator A and D'.
	ARep, why := specializePolyOverFieldParams(in.A.Rep, subs, gen.xVar, false)
	if why != "" {
		return bad("G1 numerator A: %s", why)
	}
	if ARep.IsZero() {
		return bad("G1 the numerator A vanishes at sigma")
	}
	DPrimeS, why := specializePolyOverFieldParams(in.DPrime, subs, gen.xVar, false)
	if why != "" {
		return bad("G1 D': %s", why)
	}
	if diff := DPrimeS.Sub(polyOverFieldFormalDerivative(denS)); diff != nil && !diff.IsZero() {
		return bad("G5 D' at sigma is not the derivative of the specialized pole denominator")
	}

	// G4: the residue polynomial.
	rzVec, why := parametricSpecializeResidueVector(in.Rz, assign)
	if why != "" {
		return bad("G1 residue polynomial: %s", why)
	}
	for len(rzVec) > 0 && rzVec[len(rzVec)-1].Sign() == 0 {
		rzVec = rzVec[:len(rzVec)-1]
	}
	if len(rzVec)-1 != gen.rzDeg {
		return bad("G4 deg R drops from %d to %d", gen.rzDeg, len(rzVec)-1)
	}
	RzS := polyOverFieldFromRatCoeffs(gen.zVar, rzVec)
	strippedS, zPowS := splitResidueMonomialFactor(RzS)
	if zPowS != gen.zPower {
		return bad("G4 the power of z dividing R changes from %d to %d (a nonzero residue becomes 0 or the reverse)", gen.zPower, zPowS)
	}
	shapeS, okS := parametricResidueShape(strippedS)
	if !okS {
		return bad("G4 squarefree shape of R_sigma unavailable")
	}
	if !parametricShapesEqual(gen.shape, shapeS) {
		return bad("G4 the squarefree shape of R changes from %v to %v (residues merge)", gen.shape, shapeS)
	}

	// G6: residues at infinity.
	if why := c.checkInfinityAtSigma(assign); why != "" {
		return bad("G6 %s", why)
	}

	basisS := specializedPowerBasis(specExt, gen.d)
	spec := &parametricSpecialization{
		Sigma:  sigma,
		Ext:    specExt,
		Basis:  basisS,
		A:      NewAlgebraicFunction(ARep, specExt),
		DPrime: DPrimeS,
		Den:    denS,
		Rz:     RzS,
	}
	if !placeReductionModelAvailable(specExt) {
		return spec, parametricSigmaNoModel, "no Weierstrass model for the specialized curve"
	}

	// G5: recompute R with the function the log part used, and compare up to one global scalar.
	freshField := polynomial.NewDifferentialField(gen.xVar)
	D0 := polynomial.CreateBaseDiffOperator(gen.xVar)
	var RzRe *polynomial.PolyOverField
	var errRe error
	if gen.usesRamification {
		_, RzRe, _, errRe = computeResiduePolynomialWithRamification(spec.A, denS, basisS, D0, freshField)
	} else {
		_, RzRe, errRe = computeResiduePolynomialFromNormInterpolation(spec.A, denS, basisS, D0, freshField)
	}
	if errRe != nil || RzRe == nil {
		return bad("G5 the residue polynomial could not be recomputed at sigma: %v", errRe)
	}
	if why := parametricResidueVectorsAgree(rzVec, RzRe); why != "" {
		return bad("G5 %s", why)
	}
	return spec, parametricSigmaGood, ""
}

// checkInfinityAtSigma re-checks that the residue polynomial at infinity, a monomial c*z^k
// generically, is still a monomial of the same degree at sigma (so its roots are all 0). Returns
// the failure, or "".
func (c *parametricReductionContext) checkInfinityAtSigma(assign map[string]*big.Rat) string {
	p := c.gen.infPoly
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return ""
	}
	vec, why := parametricSpecializeResidueVector(p, assign)
	if why != "" {
		return "R_inf: " + why
	}
	lo, hi := -1, -1
	for i, v := range vec {
		if v.Sign() != 0 {
			if lo < 0 {
				lo = i
			}
			hi = i
		}
	}
	if hi != p.Degree() || lo != hi {
		return fmt.Sprintf("R_inf is no longer the monomial c*z^%d at sigma", p.Degree())
	}
	return ""
}

// specializedPowerBasis is the integral basis {1, y, ..., y^(d-1)} of y^d = M_sigma, a copy that
// shares nothing with the generic basis. It is an integral basis at every finite place because
// M_sigma is squarefree (G2); the reduction only reads its extension.
func specializedPowerBasis(ext *AlgebraicExtension, d int) *IntegralBasis {
	elems := make([]*AlgebraicFunction, d)
	one := polynomial.NewRationalOne()
	for i := 0; i < d; i++ {
		var rep *polynomial.PolyOverField
		if i == 0 {
			rep = polynomial.NewPolyOverFieldConst(one)
		} else {
			rep = polynomial.NewPolyOverFieldMonomial(ext.ExtVar, one, i)
		}
		elems[i] = NewAlgebraicFunction(rep, ext)
	}
	return &IntegralBasis{Elements: elems, Extension: ext, Degree: d}
}

// ---------------------------------------------------------------------------------------------
// Substitution helpers
// ---------------------------------------------------------------------------------------------

// specializeRationalFuncParams substitutes the parameters of rf. The failure reason is "" on
// success. The DENOMINATOR must not vanish and, being a polynomial in x, must keep its x-degree
// (G1); a numerator may lose degree.
func specializeRationalFuncParams(rf *polynomial.RationalFunc, subs map[string]*polynomial.RationalFunc, xVar string) (*polynomial.RationalFunc, string) {
	if rf == nil || rf.IsZero() {
		return polynomial.NewRationalZero(), ""
	}
	numS, err := substitutePolyMVWithMap(rf.Num, subs)
	if err != nil || numS == nil {
		return nil, fmt.Sprintf("numerator substitution failed: %v", err)
	}
	denS, err := substitutePolyMVWithMap(rf.Den, subs)
	if err != nil || denS == nil {
		return nil, fmt.Sprintf("denominator substitution failed: %v", err)
	}
	if denS.IsZero() {
		return nil, "a coefficient denominator vanishes"
	}
	if denS.Den != nil && !denS.Den.IsConstant() {
		return nil, "a coefficient denominator is not a polynomial after substitution"
	}
	if polyMVDegreeInVarLocal(denS.Num, xVar) != polyMVDegreeInVarLocal(rf.Den, xVar) {
		return nil, "a coefficient denominator loses x-degree (its leading coefficient vanishes)"
	}
	out := numS.Div(denS)
	if out == nil {
		return nil, "quotient failed"
	}
	return out.Simplify(), ""
}

// specializePolyOverFieldParams substitutes the parameters into every coefficient of p. With
// keepDegree the result must have the degree of p (its leading coefficient must not vanish).
func specializePolyOverFieldParams(p *polynomial.PolyOverField, subs map[string]*polynomial.RationalFunc, xVar string, keepDegree bool) (*polynomial.PolyOverField, string) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), ""
	}
	out := polynomial.NewPolyOverFieldZero()
	if p.Const != nil && !p.Const.IsZero() {
		cs, why := specializeRationalFuncParams(p.Const, subs, xVar)
		if why != "" {
			return nil, why
		}
		if !cs.IsZero() {
			out = out.Add(polynomial.NewPolyOverFieldConst(cs))
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		cs, why := specializeRationalFuncParams(t.Coeff, subs, xVar)
		if why != "" {
			return nil, why
		}
		if cs.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, cs, t.Exp))
	}
	if keepDegree && out.Degree() != p.Degree() {
		return nil, fmt.Sprintf("the degree drops from %d to %d (the leading coefficient vanishes)", p.Degree(), out.Degree())
	}
	return out, ""
}

// parametricSpecializeResidueVector evaluates every coefficient of p (a polynomial whose
// coefficients are functions of the parameters only) at the assignment and returns the rational
// coefficient vector indexed by exponent. The failure reason is "" on success.
func parametricSpecializeResidueVector(p *polynomial.PolyOverField, assign map[string]*big.Rat) ([]*big.Rat, string) {
	deg := p.Degree()
	if deg < 0 {
		return nil, "zero polynomial"
	}
	vec := make([]*big.Rat, deg+1)
	for i := range vec {
		vec[i] = new(big.Rat)
	}
	set := func(exp int, rf *polynomial.RationalFunc) string {
		if exp < 0 || exp > deg {
			return "exponent out of range"
		}
		v, why := parametricEvalRationalFunc(rf, assign)
		if why != "" {
			return why
		}
		vec[exp] = v
		return ""
	}
	if p.Const != nil {
		if why := set(0, p.Const); why != "" {
			return nil, why
		}
	}
	for t := p.Head; t != nil; t = t.Next {
		if why := set(t.Exp, t.Coeff); why != "" {
			return nil, why
		}
	}
	return vec, ""
}

// parametricEvalRationalFunc evaluates num/den at the assignment; every variable must be assigned
// and the denominator must not vanish.
func parametricEvalRationalFunc(rf *polynomial.RationalFunc, assign map[string]*big.Rat) (*big.Rat, string) {
	if rf == nil || rf.IsZero() {
		return new(big.Rat), ""
	}
	num, ok := parametricEvalPolyMV(rf.Num, assign)
	if !ok {
		return nil, "a variable of a coefficient is not assigned"
	}
	den, ok := parametricEvalPolyMV(rf.Den, assign)
	if !ok {
		return nil, "a variable of a coefficient denominator is not assigned"
	}
	if den.Sign() == 0 {
		return nil, "a coefficient denominator vanishes"
	}
	return num.Quo(num, den), ""
}

func parametricEvalPolyMV(p *polynomial.PolyMV, assign map[string]*big.Rat) (*big.Rat, bool) {
	if p == nil || p.IsZero() {
		return new(big.Rat), true
	}
	if p.Var == "" {
		if p.Const == nil {
			return new(big.Rat), true
		}
		return new(big.Rat).Set(p.Const), true
	}
	v, ok := assign[p.Var]
	if !ok || v == nil {
		return nil, false
	}
	acc := new(big.Rat)
	for t := p.Head; t != nil; t = t.Next {
		cv, ok := parametricEvalPolyMV(t.Coeff, assign)
		if !ok {
			return nil, false
		}
		pw := big.NewRat(1, 1)
		for i := 0; i < t.Exp; i++ {
			pw.Mul(pw, v)
		}
		acc.Add(acc, cv.Mul(cv, pw))
	}
	return acc, true
}

// parametricResidueVectorsAgree compares the substituted residue polynomial (coefficient vector
// rzVec, trailing zeros trimmed) with a recomputed one up to a nonzero rational scalar.
func parametricResidueVectorsAgree(rzVec []*big.Rat, recomputed *polynomial.PolyOverField) string {
	if recomputed.IsZero() {
		return "the recomputed residue polynomial is zero"
	}
	reVec, why := parametricSpecializeResidueVector(recomputed, nil)
	if why != "" {
		return "the recomputed residue polynomial is not over Q: " + why
	}
	for len(reVec) > 0 && reVec[len(reVec)-1].Sign() == 0 {
		reVec = reVec[:len(reVec)-1]
	}
	if len(reVec) != len(rzVec) {
		return fmt.Sprintf("the recomputed residue polynomial has degree %d, the substituted one %d", len(reVec)-1, len(rzVec)-1)
	}
	lcA, lcB := rzVec[len(rzVec)-1], reVec[len(reVec)-1]
	for i := range rzVec {
		// rzVec[i]/lcA == reVec[i]/lcB  <=>  rzVec[i]*lcB == reVec[i]*lcA
		l := new(big.Rat).Mul(rzVec[i], lcB)
		r := new(big.Rat).Mul(reVec[i], lcA)
		if l.Cmp(r) != 0 {
			return fmt.Sprintf("the recomputed residue polynomial differs from the substituted one at z^%d", i)
		}
	}
	return ""
}

// polyMVDegreeInVarLocal is the degree of p in the variable v (-1 for zero, 0 when v is absent).
func polyMVDegreeInVarLocal(p *polynomial.PolyMV, v string) int {
	if p == nil || p.IsZero() {
		return -1
	}
	if p.Var == "" {
		return 0
	}
	if p.Var == v {
		max := 0
		for t := p.Head; t != nil; t = t.Next {
			if t.Exp > max {
				max = t.Exp
			}
		}
		return max
	}
	max := 0
	for t := p.Head; t != nil; t = t.Next {
		if d := polyMVDegreeInVarLocal(t.Coeff, v); d > max {
			max = d
		}
	}
	return max
}

// ratCoeffSlice turns an exponent-indexed coefficient map into a dense slice.
func ratCoeffSlice(m map[int]*big.Rat) []*big.Rat {
	max := -1
	for e := range m {
		if e > max {
			max = e
		}
	}
	out := make([]*big.Rat, max+1)
	for i := range out {
		if c := m[i]; c != nil {
			out[i] = c
		} else {
			out[i] = new(big.Rat)
		}
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// Enumeration and rendering
// ---------------------------------------------------------------------------------------------

// parametricForEachShellPoint calls visit on every point of {1..T}^n whose maximum coordinate is
// exactly T, in lexicographic order, until visit returns true (then true is returned). The same
// enumeration as infinityTorsionForEachShellPoint in package polynomial (unexported there). For
// n = 0 it visits the single empty point at every T; scanParametricPlaceReduction never gets
// there, because a problem without parameters declines before the search starts.
func parametricForEachShellPoint(n, T int, visit func(pt []int) bool) bool {
	pt := make([]int, n)
	var rec func(i int, hasT bool) bool
	rec = func(i int, hasT bool) bool {
		if i == n {
			if !hasT && n > 0 {
				return false
			}
			return visit(pt)
		}
		for v := 1; v <= T; v++ {
			pt[i] = v
			if rec(i+1, hasT || v == T) {
				return true
			}
		}
		return false
	}
	return rec(0, false)
}

func parametricRenderSigma(params []string, pt []int) string {
	parts := make([]string, len(params))
	for i, name := range params {
		parts[i] = fmt.Sprintf("%s=%d", name, pt[i])
	}
	return strings.Join(parts, ", ")
}

func parametricOrdersText(orders []PlaceReductionOrder) string {
	var b strings.Builder
	for _, o := range orders {
		fmt.Fprintf(&b, " %d:%d=%d", o.Prime, o.Direction, o.Order)
	}
	return b.String()
}
