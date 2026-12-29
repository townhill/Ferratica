package algebraic

import (
	"ferratica/polynomial"
	"errors"
	"fmt"
	"math"
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

// LogTerm represents a term c * log(v) in the integral.
//
// For rational coefficients: Coeff is set, Argument is the log argument.
// For algebraic coefficients (irreducible factor CoeffPoly(z)): CoeffPoly is set.
//
// Semantics follow Rothstein–Trager/Trager-style output:
// the term represents Σ_{CoeffPoly(α)=0} α · log(AlgArgument evaluated at z=α).
type LogTerm struct {
	// Rational coefficient case
	Coeff    *polynomial.RationalFunc // The residue c (nil if algebraic)
	Argument *AlgebraicFunction       // The argument v

	// Algebraic coefficient case (for irreducible factors of R(z))
	// When CoeffPoly is non-nil, the term represents:
	// Σ_{CoeffPoly(z)=0} z · log(v(x,z))
	CoeffPoly   *polynomial.PolyOverField // Irreducible factor whose roots are coefficients
	AlgArgument *polynomial.PolyOverField // Log argument as polynomial in z

	// RootCoeffPoly generalizes the coefficient from the bare root z to an arbitrary
	// polynomial c(z) in the RootSum parameter:
	//
	//	Σ_{CoeffPoly(z)=0} RootCoeffPoly(z) · log(v(x,z))
	//
	// nil means c(z) = z, i.e. Trager's normalized form above, so every existing producer
	// and consumer keeps its current meaning.
	//
	// WHY: Trager (Ch. 6, p.281) computes "the log term associated with each element of a
	// Q-basis for the residues", and that term is a function in K'(x,y) — there is no
	// requirement that the residue be a PRIMITIVE element of K. The bare-z encoding cannot
	// express a coefficient that generates a proper subfield of K, because it forces the
	// coefficient to be the RootSum parameter itself. Carrying c(z) separately lets the
	// parameter be a primitive element θ of K (Primitive Element Theorem) while the
	// coefficient is the residue's image c(θ) = α, so the sum still runs over all
	// [K:Q] embeddings with the correct conjugate paired to each.
	RootCoeffPoly *polynomial.PolyOverField

	// ExplicitQuadratic marks a quadratic RootSum Σ_{z²−c₂=0} (κ·z)·log(P·z+Q) whose two
	// conjugate arguments have a CONSTANT product (the conic infinity term,
	// quadratic_infinity_residue_log.go: u(z)·u(−z) = c₁² − 4c₂c₀), so the formatter may print
	// it as κ·sqrt(c₂)·log((Q+P·sqrt(c₂))/(Q−P·sqrt(c₂))) — RUBI's atanh/log form, which the
	// routes that re-parse printed primitives can read — instead of Σ-notation. Other producers
	// leave it false and keep their RootSum rendering (Ferratica-gulq3).
	ExplicitQuadratic bool

	// ExplicitRootPair marks a bare-root RootSum over p2*z^2 + p0 whose argument is linear in z,
	// to be displayed as its two roots written out (polynomial.LogPart.ExplicitRootPair). Display
	// only; the parametric genus-0 completion sets it (conic_parametric.go).
	ExplicitRootPair bool
	// ExplicitRootPairConstantNorm: with ExplicitRootPair, the norm of the argument over the
	// two roots is a constant of K (polynomial.LogPart.ExplicitRootPairConstantNorm).
	ExplicitRootPairConstantNorm bool

	// BaseFieldArgument marks a root-sum term whose Argument lies in K(x)[z], free of the
	// extension generator: the y⁰ integral of the y-degree split (y_degree_component_split.go),
	// which the base-field integrator produced. algebraicResultToPolynomial passes such an
	// argument to the polynomial layer as a polynomial in the base variable, the shape the
	// formatter renders in real log/arctan form (explicitRootArgIsBaseRational), as it does for
	// the same integral computed in K(x) itself; a constant in y would get the complex
	// splitting-field expansion instead. Display only; other producers leave it false.
	BaseFieldArgument bool

	// ResidueScale s > 1 records that Coeff is NOT the residue itself: the argument satisfies
	// div(Argument) = s*D_c for the residue c = s*Coeff, so Coeff = c/s. The order ladder emits
	// such terms (l*[D_c] = (v), coefficient c/l) and so does the norm-gcd fallback at a
	// ramification class r (div(g) = r*D_c, coefficient c/r). 0 or 1 means Coeff is the residue.
	// Consumers that rebuild D_c from a term, like the rational Q-basis merge, must use s*Coeff.
	ResidueScale int

	// VerifyAs supplies an EQUIVALENT representation of this term for the exact derivative
	// gate: a list whose dlog sum has been PROVEN equal to this term's. When present,
	// verifyLogPartDerivative differentiates these instead of the term itself.
	//
	// This is not a way to skip verification. The gate still computes an exact derivative sum
	// and compares it to h; it just does so through a representation proven equal by an exact
	// computation at construction time. The only producer is the reduced-generator emission,
	// where the same function is available both as Trager's single principal generator (compact
	// to read, but dense: inverting it in K(x)[y,z]/(minpoly,P) is what made the gate
	// intractable) and as the Miller product it was reduced from (verbose, but sparse in y and
	// therefore cheap to invert). The two are checked equal by exact cross-multiplication in
	// K[X] on the Weierstrass model before this field is ever set.
	//
	// Anything setting this without such a proof defeats the soundness gate.
	VerifyAs []LogTerm

	// Inverse trig function flag
	// When IsArcsin is true, this represents c * arcsin(v) instead of c * log(v)
	IsArcsin bool

	// When IsArctan is true, this represents c * arctan(v) instead of c * log(v), with v an
	// element of the function field (it may involve y).
	//
	// WHY A SEPARATE SHAPE FROM IsArcsin: for y^2 = A*x^2+B*x+C with A = -s^2, the arcsin
	// form needs sqrt(B^2-4*A*C) in the coefficient field, while the arctan form
	// arctan(s*(x + B/(2*A))/y) needs only s. That is the whole difference between emitting
	// a closed form and declining for radicands like a-x^2 or 3-x^2.
	//
	// It is also the VERIFIABLE shape: d/dx arctan(v) = v'/(1+v^2) is exact in K(x,y), so
	// logTermDerivative differentiates these and the soundness gate covers them. arcsin
	// cannot be checked that way -- its derivative needs a square root that is not in the
	// field -- which is why arcsin terms are exempted from the gate.
	IsArctan bool
}

// IsAlgebraic returns true if this term has algebraic (non-rational) coefficients.
func (lt *LogTerm) IsAlgebraic() bool {
	return lt.CoeffPoly != nil
}

// String returns a string representation of the log term.
// If IsArcsin is true, outputs arcsin() instead of log().
func (lt *LogTerm) String() string {
	funcName := "log"
	if lt.IsArcsin {
		funcName = "arcsin"
	}
	if lt.IsArctan {
		funcName = "arctan"
	}

	coeffStr := ""
	if lt.Coeff != nil && !lt.Coeff.IsOne() {
		// Handle coefficient of 1 (don't print)
		if lt.Coeff.IsOne() {
			coeffStr = ""
		} else if lt.Coeff.String() == "-1" || lt.Coeff.String() == "(-1)" {
			coeffStr = "-"
		} else {
			coeffStr = fmt.Sprintf("(%s)*", lt.Coeff.String())
		}
	}

	argStr := "?"
	if lt.Argument != nil && lt.Argument.Rep != nil {
		if lt.Argument.Rep.Const != nil {
			argStr = lt.Argument.Rep.Const.String()
		} else {
			argStr = lt.Argument.Rep.String()
		}
	}

	return fmt.Sprintf("%s%s(%s)", coeffStr, funcName, argStr)
}

// IntegrateLogPart computes the logarithmic part of the integral of f.
// f is assumed to have only simple poles (result of Hermite Reduction).
// The DiffOperator D is used for proper derivation in mixed field towers.
// The tracer (if non-nil) receives structured step information.
// It returns a list of log terms.
func IntegrateLogPart(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer) ([]LogTerm, error) {
	return integrateLogPartWithProof(f, basis, D, field, tracer, nil)
}

// integrateLogPartWithProof is IntegrateLogPart plus an optional sink for the exact-proof
// capability. A route that has already discharged the derivative obligation for the terms it
// returns deposits its capability here, so the caller's own gate can recognise that the very
// same proof is already complete instead of recomputing it. A nil sink is exactly today's
// behaviour.
func integrateLogPartWithProof(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer, sink *proofSink) ([]LogTerm, error) {
	terms, err := integrateLogPartCore(f, basis, D, field, tracer, sink, true)
	if err != nil {
		// Only after the core has DECLINED, so no route that succeeds today is pre-empted: when the
		// lower field has a non-trivial derivation (t = log(x) over Q(x), say), Trager's residue
		// polynomial is not computed for this derivation, and the split-normal-fibre construction
		// (split_fibre_log_part.go, Ferratica-qoixu) may still produce an exactly verified
		// log part. Its own decline leaves err untouched.
		if sfTerms, sfProof, applicable, why := trySplitFibreLogPart(f, basis, D, field); applicable {
			if tracer == nil {
				tracer = polynomial.NoOpTracer{}
			}
			if sfProof != nil {
				tracer.AddStep("Split normal fibres",
					"The lower field has a non-trivial derivation, so Trager's residue polynomial does not apply. At each linear normal fibre p = t - a whose fibre F(a, y) splits into distinct y - b_i over the lower field, the residue p*h/Dp at (a, b_i) is a constant; the log part sum r_i*log(y - b_i) was verified exactly against the remainder.",
					describeSplitFibreTerms(sfTerms))
				sink.set(sfProof)
				return sfTerms, nil
			}
			tracer.AddStep("Split normal fibres",
				fmt.Sprintf("Not applied (%s); no verdict is drawn from this step.", why), "")
		}
		return terms, err
	}
	// THE finalization point of every generator-based log term (IntegrateLogPart and the
	// routing gate in integrate.go both come through here; the recursive infinity split calls
	// integrateLogPartCore directly and is simplified once, with its caller). A plain term
	// c*log(v) whose power v^k lies in K(x) becomes (c/k)*log(v^k): an identity of derivatives
	// and of divisors, see log_term_simplify.go. A completed exact proof covers the terms as
	// returned, so when one exists the proven terms are kept as they are.
	if sink.get() == nil {
		if simplified, changed := simplifyLogTermsByRootInK(terms); changed {
			return simplified, nil
		}
	}
	return terms, nil
}

// integrateLogPartCore is integrateLogPartWithProof with the mixed finite/infinity split route
// switchable.
//
// The split route works by subtracting the infinity block's derivative and asking this function
// for the logarithmic part of what is left, which has no residues at infinity by construction.
// allowInfinitySplit=false is how that recursive call says so: the residues at infinity of the
// corrected differential are zero, so the route could not fire again anyway, and the explicit
// flag makes non-recursion a property of the code rather than of that computation coming out
// exactly zero every time.
func integrateLogPartCore(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator, field *polynomial.DifferentialField, tracer polynomial.Tracer, sink *proofSink, allowInfinitySplit bool) ([]LogTerm, error) {
	if tracer == nil {
		tracer = polynomial.NoOpTracer{}
	}
	if f == nil || f.Rep == nil {
		return nil, newCurveModelError(CurveModelInvalid, "IntegrateLogPart requires a non-nil algebraic function")
	}
	if _, err := validateIntegralBasisForField(basis, f.Extension); err != nil {
		return nil, err
	}

	if f.Rep.IsZero() {
		return nil, nil // Hermite reduction left nothing to integrate, whatever the poles of dx are
	}

	// 1. Express f = A/D
	coords, err := getCoordinates(f, basis, tracer)
	if err != nil {
		return nil, fmt.Errorf("failed to get coordinates: %w", err)
	}
	coords, err = normalizeCoordinatesOverField(coords, basis.Extension.BaseVar, field)
	if err != nil {
		return nil, fmt.Errorf("failed to normalize log-part coordinates: %w", err)
	}

	// Debug f.Rep directly
	if f.Rep != nil && f.Rep.Head != nil {
		headCoeff := f.Rep.Head.Coeff
		if headCoeff != nil {
			tracer.AddStep("Integrand Representation",
				fmt.Sprintf("f.Rep coefficient: num=%v, den=%v", headCoeff.Num, headCoeff.Den), "")
		}
	}

	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if !c.Den.IsOne() {
			// With algebraic CONSTANTS present, c.Den is the power-basis (rationalized)
			// denominator: the canonicalization multiplies through by the conjugates, which
			// is right for a coefficient but wrong for a POLE denominator — it re-multiplies
			// in factors that exact K[x] cancellation had just removed. For
			// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) the true K(x) denominator is
			// (x^3+1)(x^3+10+6*sqrt(3)), degree 6, but the rationalized form is
			// x^9+21x^6+12x^3-8, degree 9. The extra places carry zero residue so results
			// stayed correct, but the Trager norm degree doubled (R(z) degree 18 instead of
			// 12) and six spurious places were handed to the residue place-finder, which made
			// the degree-4 orbit's place search non-terminating.
			if kd, ok, kerr := polynomial.CancelledDenominatorModuloField(
				c, basis.Extension.BaseVar, field); kerr == nil && ok && kd != nil && !kd.IsZero() {
				denoms = append(denoms, kd)
				continue
			}
			d, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
			if err != nil {
				return nil, err
			}
			denoms = append(denoms, d)
		}
	}

	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if len(denoms) > 0 {
		tracer.AddStep("Denominator Analysis",
			fmt.Sprintf("Found %d denominators", len(denoms)), "")
	}
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	if field != nil {
		// Source: Trager/images/Chapter 1/page_245.png, "Any function that is algebraic over K(x)
		// satisfies a unique monic irreducible polynomial..." (work modulo minimal polynomials).
		var err error
		denomPoly, err = reducePolyOverFieldInField(denomPoly, field)
		if err != nil {
			return nil, err
		}
	}
	tracer.AddStep("Pole denominator",
		"Computed the common denominator D of the differential coordinates before Trager residue reduction.",
		fmt.Sprintf("D = %s", compactAlgebraicTraceFormula(denomPoly.String())))

	// A denominator of degree 0 leaves only the poles of the differential dx = dθ/D(θ) itself.
	usedDerivDenom := false
	if denomPoly.Degree() == 0 {
		derivDenom, err := differentialPoleDenominator(basis.Extension, D)
		if err != nil {
			return nil, err
		}
		if derivDenom != nil {
			denomPoly = derivDenom
			usedDerivDenom = true
		}
	}

	// A = f * denomPoly (for function poles)
	// but A = f (for differential poles - don't scale by derivative denominator)
	var A *AlgebraicFunction
	if usedDerivDenom {
		// For differential poles, A is just f (the integrand)
		A = f
	} else {
		// For function poles, A = f·D. When the coefficient field carries algebraic
		// CONSTANTS, forming that product by raw rational-function multiplication leaves
		// hidden constant-field denominators (a(alpha)/b(alpha)) in the coordinates, and
		// taking Norm(...).Num of the unreduced fraction corrupts Trager's resultant — for
		// int(x/((10+x^3+6*sqrt(3))*sqrt(1+x^3))) it inflated the norm degree to 22 and
		// produced a false common factor at every sample. Reconstructing A from the reduced
		// integral-basis coordinates fixes that.
		//
		// The reconstruction requires each D·c_i to come out as an exact polynomial, which
		// need not hold when the coordinate denominators involve OTHER extension variables
		// (D is an LCM taken in the base variable only) — e.g. the two-radical tower of
		// 1/sqrt(x^2+1)+1/sqrt(x^2+2). There is no constant-field denominator to hide in
		// that case, so fall back to the plain scaling rather than failing.
		if field != nil && field.HasAlgebraicConstants() {
			A, err = scaledIntegralBasisNumerator(coords, basis, denomPoly, field)
			if err != nil {
				A = nil
			}
		}
		if A == nil {
			// denomPoly must be a polynomial in the base variable over the CONSTANTS (Trager
			// Ch.5 §5.2, printed p.275). When a non-constant generator has leaked into the
			// coefficient field (e.g. a second radical y1 left in the coefficients of a y2
			// integrand, Ferratica-27ri/hr3o) its coefficients can carry base-variable
			// denominators such as 6/x; the panicking conversion then crashed the process.
			// Decline instead — this is not a non-elementary verdict.
			dMV, ok := denomPoly.ToPolyMVOK()
			if !ok {
				return nil, fmt.Errorf("log part: pole denominator %s is not a polynomial over the constant field; Trager's setting is violated upstream", denomPoly)
			}
			dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
			A = f.Scale(dRat)
		}
	}

	// GUARD (Ferratica-zpoqi, -tsh66): the same hypothesis as the guard on R(z) below, read off
	// the resultant's INPUT. Trager Ch.5 §5.2 (printed p.275, `Trager/images/Chapter 5/page_274.png`)
	// assumes f = g(x,y)/D(x) with D a polynomial in x, and forms R as a resultant with D "viewed as
	// polynomials in X". With a non-constant coefficient in D the interpolation below is not that
	// construction, so no R(z) it returns can be used. On (a+b*arcsin(c+d*x))^3/(c*e+d*e*x)^(5/2)
	// limited integration leaves the lower radical y1 in the coefficients, and three such resultants
	// took over 30 s each before the guard on R(z) discarded them. A decline, never a verdict. It
	// replaces whatever the malformed resultant used to end in: that guard, R(z) = 0, a work-budget
	// error, or a NonElementaryLogPartError that described D and not the integrand.
	baseVar := basis.Extension.BaseVar
	if badVar, bad := poleDenominatorNonConstantVar(denomPoly, baseVar, baseVar, D, field); bad {
		return nil, &ResidueCoefficientsNotConstantError{Var: badVar, PoleDenominator: compactAlgebraicTraceFormula(denomPoly.String())}
	}

	// 2. Compute Residue Polynomial R(z)
	// R(z) = Res_x( Norm(A - z·D'), denomPoly ).
	//
	// Trager (Ch. 5) describes an equivalent nested resultant construction
	// (formula (7) on `Trager/images/Chapter 5/page_275.png`). We compute R(z) by
	// exact interpolation over sufficiently many points (degree bound from
	// the Norm degree), which is deterministic in characteristic 0.
	DPrime, Rz, ramParts, err := computeResiduePolynomialWithRamification(A, denomPoly, basis, D, field)
	if err != nil {
		return nil, err
	}
	// MIXED CASE, LOGARITHMIC BASE (Bronstein 1990, Prop 2.9, p.138). Over a lower field k with a
	// non-trivial derivation, Trager's requirement that R(z) have constant coefficients becomes a
	// theorem about the integrand: if f has an elementary integral, R = α·P with P monic with
	// constant coefficients. When the R(z) above says otherwise, the exact certificate recomputes
	// R(z) by the two resultants of Prop 2.6 and, if a coefficient of R/lc(R) has a nonzero
	// derivative, proves the integral non-elementary (mixed_resultant_criterion.go). It runs before
	// the guard below because that guard is bypassed for such a base (D(θ) ≠ 1), and before
	// factoring because declineParametricRationalRoot would only decline the same non-constant
	// residues later. The R(z) above is only the screen: a decline here changes nothing.
	//
	// RADICAL CURVES ONLY at this call site (Ferratica-6nbz4). The certificate itself now
	// covers a general monic F, but here f is whatever the caller's reduction left, and nothing at
	// this point re-checks that it differs from the integrand by an exact derivative. On a general
	// curve the verdict is drawn in one place, mixedGeneralCurveResultantVerdict
	// (mixed_general_curve_outcome.go), which re-checks f = g' + h exactly first. Declining here is
	// not a verdict.
	if !usedDerivDenom && isRadicalMinimalPoly(basis.Extension) && mixedResultantCriterionInScope(basis.Extension, field) && residueRatiosLookNonConstant(Rz, D) {
		cert, why := certifyMixedResultantCriterion(f, denomPoly, D, field)
		if cert != nil {
			tracer.AddStep("Mixed resultant criterion",
				"Bronstein 1990 Prop 2.9 (p.138): an elementary integral forces R(z) = α·P(z) with P monic with constant coefficients. R(z) was recomputed exactly as res_θ(res_y(A − z·D(T), F), T) (Prop 2.6, p.136).",
				cert.Description)
			return nil, &NonElementaryLogPartError{
				Reason:                    "certified non-elementary (Bronstein 1990 Prop 2.9, mixed resultant criterion): " + cert.Description,
				Status:                    "certified_non_elementary_mixed_resultant_criterion",
				MixedResultantCertificate: cert,
			}
		}
		tracer.AddStep("Mixed resultant criterion",
			fmt.Sprintf("Not applied (%s); no verdict is drawn from this step.", why), "")
	}
	// GUARD (Ferratica-27ri): Trager Ch.5 §5.2 (printed p.275) builds R(z) "without
	// extending the coefficient field" -- its coefficients must lie in K, the field of
	// CONSTANTS. When a leftover non-constant generator (the base variable itself, or another
	// tower generator with D(.) != 0, e.g. a second radical y1) survives into R(z), that
	// precondition is already violated and factoring/eliminating over R(z) as if it had
	// constant coefficients is unsound (it can hang, e.g. Bareiss over Q(a,b,x), or manufacture
	// a wrong residue). Decline -- this is NOT a non-elementary verdict.
	if badVar, bad := residuePolynomialNonConstantVar(Rz, basis.Extension.BaseVar, D, field); bad {
		return nil, &ResidueCoefficientsNotConstantError{Var: badVar, Rz: Rz.String()}
	}
	// GUARD: Trager Ch.5 Thm 5.2 (printed p.275) evaluates r·g/D' at the places over the
	// roots of D, which must be SIMPLE (f dx has at most simple finite poles). R(z) is the
	// product of Z·D'(x0) − g(x0, y) over those places, so it vanishes identically only when
	// D'(x0) = 0 and g(x0, y) = 0 at some place: a repeated root (the precondition violated
	// upstream), or, over a monomial base with D(u) != 1 (e.g. u = tan(x/2), D(u) = (1+u²)/2),
	// a special root where D(u) itself vanishes. Either way R carries no residue information.
	// Reading the empty root set as "no residues" reported ∫(2+5/x)^(-5/2) dx non-elementary;
	// decline instead (NOT a non-elementary verdict).
	if (Rz == nil || Rz.IsZero()) && denomPoly != nil && denomPoly.Degree() > 0 {
		return nil, fmt.Errorf("log part: pole denominator %s: %w", denomPoly, ErrResiduePolynomialDegenerate)
	}
	// A stays UNSCALED from here. R(z)'s roots each carry the eq (4.10) factor r of the class
	// they came from, and a mixed pole denominator has several classes, so there is no single
	// scaled numerator to hand downstream (Ferratica-z5oz). Instead:
	//
	//   - the rational-residue divisors are assembled class by class inside
	//     residueDivisorByRamification, each class using its own r;
	//   - each algebraic residue ORBIT is attributed to the class whose factor it divides
	//     (ramParts.forFactor) and its construction gets that class's scaled numerator.
	//
	// Both reduce to the previous behaviour when the denominator has one class, and to
	// Trager's original when that class is unramified.
	tracer.AddStep("Residue polynomial",
		"Computed Trager's finite residue polynomial R(z) from Norm(A - z·D') along the pole denominator.",
		fmt.Sprintf("D' = %s; R(z) = %s",
			compactAlgebraicTraceFormula(DPrime.String()),
			compactAlgebraicTraceFormula(Rz.String())))

	// 3. Find roots of R(z)
	factors, err := factorResiduePolynomial(Rz, field)
	if err != nil {
		return nil, fmt.Errorf("residue factorization failed: %w", err)
	}
	// Over K = Q(params) the factorizer cannot split a squarefree layer; R(z) is the product of
	// the per-pole factors (Trager formula (7), printed p.276), which splits it into the genuine
	// orbits on quadratic curves (Ferratica-oc2bi).
	if !usedDerivDenom {
		factors = splitParametricResidueOrbitsByPoles(factors, A, DPrime, denomPoly, basis, field)
	}
	tracer.AddStep("Residue factorization",
		fmt.Sprintf("Factored R(z) into %d irreducible residue orbit(s).", len(factors)),
		residueFactorDegreeSummary(factors))

	// 2b. The residue set is NOT just R(z). Trager's basis runs over the residues at ALL
	// places (Ch. 5 p.278: "each root r_j of R(x) can be associated with the set of places
	// P_j where the integrand had residue equal to r_j"), and the places over x = ∞ carry
	// residues of their own. For ∫(1-x³)^(1/3)/(1-x+x²)dx the finite orbit is 27z⁶+4 while the
	// three places at infinity contribute 1, ω, ω² — residues that are ℚ-LINEARLY INDEPENDENT
	// of the finite ones, so the ℚ-basis has four elements, not two, and no construction over
	// the finite orbit alone can be the complete logarithmic part.
	//
	// Computed lazily: it costs deg+1 norms, and integrands whose finite orbits resolve
	// cleanly never need it.
	infinityResidues := newInfinityResidueProbe(f, basis, D, field)
	if _, quiet := tracer.(polynomial.NoOpTracer); !quiet {
		tracer.AddStep("Residue polynomial at infinity",
			"Computed the residues at the places over x = ∞, which join the finite residues in Trager's ℚ-basis.",
			infinityResidues.describe())
	}

	// MIXED FINITE + INFINITY RESIDUES. When both the finite poles and the places over x = ∞
	// carry residues, a construction over the finite orbits alone can be the whole logarithmic
	// part only through generators whose poles at infinity supply those residues (a generator with
	// a pole at a place carries a residue there: Trager p.272, the residue of df/f at a place is
	// the order of f — which is how the reduced per-orbit form is completed,
	// Ferratica-nxwwc). For generators that are units at infinity no such construction
	// exists and every single-term gate below is unsatisfiable — which is why those gates ask the
	// probe. Splitting each of Trager's §5.3 divisors into its finite and its infinity half keeps
	// the same coefficients and reproduces every residue, and both halves have degree zero exactly
	// when each side's residues sum to zero (residue_span_split.go). Run that route first, since
	// the finite loop below would otherwise build a term it cannot complete.
	//
	// Gated on the CHEAP structural precondition of the infinity construction (a y³ = cubic
	// model), so integrands it could not serve never pay for the residues at infinity.
	if allowInfinitySplit && !usedDerivDenom {
		if _, okModel := cubicInfinityModelRadicand(basis); okModel && infinityResidues.hasNonzeroResidues() {
			if terms, okSplit := splitFiniteInfinityResidueLogPart(f,
				infinityResidues.polynomialAtInfinity(), basis, D, field); okSplit {
				tracer.AddStep("Split residue divisors",
					"The residues at the places over x = ∞ balance among themselves, so each of Trager's divisors splits into a finite half and an infinity half and the two constructions were assembled independently.",
					fmt.Sprintf("R(z) = %s; R_inf(z) = %s; %d log term(s)",
						compactAlgebraicTraceFormula(Rz.String()),
						compactAlgebraicTraceFormula(infinityResidues.polynomialAtInfinity().String()),
						len(terms)))
				return terms, nil
			}
		}
	}

	var roots []*big.Rat
	var algTerms []LogTerm // Collect algebraic coefficient terms
	finitePlaceOrbitTried := false
	// A linear orbit whose root lies in Q(params) is out of reach of the rational-root log part; on
	// y² = M the torsion generators still apply, and their terms are accepted by the exact remainder test.
	declineParametricRationalRoot := func() ([]LogTerm, error) {
		if !usedDerivDenom {
			residues := &quadraticTorsionResidues{A: A, DPrime: DPrime, den: denomPoly, Rz: Rz, ramParts: ramParts, factors: factors}
			if terms, ok := parametricQuadraticTorsionRescue(f, basis, D, field, residues); ok {
				return terms, nil
			}
		}
		return nil, &NonElementaryLogPartError{Reason: "residue polynomial has parameter-dependent (non-constant) coefficients; rational-root log part is not supported"}
	}

	for _, factor := range factors {
		// We can only handle linear factors for now (rational roots).
		// If factor is linear: az + b
		if factor.Degree() == 1 {
			// A scalar multiple of z always has the rational root zero, even when that scalar
			// lies in a symbolic coefficient field.  Zero residues contribute no logarithmic
			// term, but retaining the root keeps the later rational-root path uniform.
			if factor.Const == nil || factor.Const.IsZero() {
				roots = append(roots, big.NewRat(0, 1))
				continue
			}
			// Extract a plain rational root z = −b/a, but ONLY when the linear factor's
			// coefficients are bare rational constants. When the field carries symbolic
			// parameters (e.g. integrating 1/(r*sqrt(2*h*r^2-2*k*r-alpha^2)) dr over Q(h,k,alpha)),
			// the residue polynomial's coefficients are rational FUNCTIONS of those parameters, so
			// a (the leading coeff) has no constant value: factor.LeadingCoeff().Num.Const is nil.
			// Dereferencing it in Rat.Quo previously panicked (nil pointer). The rational-root log
			// part cannot represent a parameter-dependent residue, so decline gracefully instead.
			lcRF := factor.LeadingCoeff()
			if lcRF == nil || lcRF.Num == nil || lcRF.Num.Const == nil || lcRF.Den == nil || !lcRF.Den.IsOne() {
				return declineParametricRationalRoot()
			}
			lc := lcRF.Num.Const
			constTerm := big.NewRat(0, 1)
			if cRF := factor.Const; cRF != nil && cRF.Num != nil {
				if cRF.Den == nil || !cRF.Den.IsOne() {
					return declineParametricRationalRoot()
				}
				if cRF.Num.Const != nil {
					constTerm = cRF.Num.Const
				} else if !cRF.Num.IsZero() {
					return declineParametricRationalRoot()
				}
			}
			root := new(big.Rat).Neg(constTerm)
			root.Quo(root, lc)
			roots = append(roots, root)
		} else {
			// Irreducible factor of degree > 1: construct algebraic log term
			// representing Σ_{factor(α)=0} α · log(v(x,α))
			// eq (4.10)'s numerator for the class this orbit's residues live on.
			orbitR := ramParts.forFactor(factor)
			orbitA := eq410Numerator(A, orbitR)
			// The class the lattice pipeline is told about. forFactor answers 1 both for a known
			// unramified orbit and for one it cannot attribute (a factor dividing parts of different
			// ramification); the lattice proofs need the first. latticeR is 0 when the class is not
			// positively identified: the pipeline still runs on A (eq410Numerator treats r <= 1 alike),
			// but its certificate keeps no ResidueDivisorProof (latticeCertificateForRamificationClass).
			latticeR := latticeRamificationClass(ramParts, factor)
			// PROOF FIRST (Ferratica-xffvm). On y² = M(x) (M ∈ Q[x] squarefree, deg M ≥ 3;
			// x⁴ + A until the 89ww follow-up) an even quadratic orbit may
			// carry the finite-place certificate, which proves non-elementarity by good reduction
			// (finite_place_orbit_certificate.go). It used to run only inside the multi-orbit
			// rescues, so a single orbit (x/((x+√2)·√(1+x⁴))) ended undecided after the branch-blind
			// construction below. A proof makes every construction moot; a decline changes nothing.
			// It looks at all orbits at once, so it runs once per log part.
			if !finitePlaceOrbitTried && !usedDerivDenom && evenQuadraticOrbit(factor) {
				finitePlaceOrbitTried = true
				if proof := finitePlaceOrbitLogPartProof(Rz, factors, A, DPrime, denomPoly, basis.Extension, field); proof != nil {
					return nil, proof
				}
			}
			if factorIsSoleNonzeroResidueOrbit(factor, factors) {
				if term, ok := cubicResidueTangentLogTerm(factor, orbitA, DPrime, denomPoly, f, basis, D, field); ok {
					return []LogTerm{*term}, nil
				}
			}
			algTerm, err := constructAlgebraicLogTerm(factor, orbitA, DPrime, denomPoly, basis, orbitR, field)
			if err != nil {
				var nonElem *NonElementaryLogPartError
				if errors.As(err, &nonElem) {
					// A curve over Q(params): the torsion generators of quadratic_torsion_parametric.go.
					// The terms are a proposal, accepted by the caller's exact remainder test.
					if !usedDerivDenom {
						residues := &quadraticTorsionResidues{A: A, DPrime: DPrime, den: denomPoly, Rz: Rz, ramParts: ramParts, factors: factors}
						if terms, ok := parametricQuadraticTorsionRescue(f, basis, D, field, residues); ok {
							return terms, nil
						}
					}
					// LAST RESORT before declining: the K-divisor order ladder over
					// K = Q[z]/(factor) (plan R3.2 sub-target 2). It runs ONLY here — when
					// the existing construction has already given up — so cases that the
					// cheaper paths handle pay zero latency; only would-be declines incur
					// the (budgeted) ladder cost. A returned term is the COMPLETE log part,
					// certified by exact trace verification inside the ladder; not-found
					// propagates the original typed decline unchanged. SCOPE: degree >= 3
					// radical curves (the high-genus surface; D = 2 has its own machinery),
					// function poles only (the A = f·den scaling the K-pairing assumes), and
					// a residue polynomial that is a single irreducible factor (the term can
					// then be verified standalone as the whole log part). NOTE: this gate
					// deliberately keeps the ORIGINAL spanning-orbit scope — relaxing it to
					// the sole-nonzero-orbit condition sent every typed decline in
					// certified-non-elementary flows through the 10s ladder budget and
					// multiplied e2e wall times by ~500x
					// (TestDim2TorsionEmission_IntegrateWithField). The sole-orbit
					// relaxation lives only on the verified-mismatch rescue below, where the
					// cheap divisor-sum construction handles it.
					// Every construction below verifies its single term against the WHOLE
					// integrand. That gate is unsatisfiable when the places over x = ∞ carry
					// nonzero residues the finite orbit cannot supply, so running them only
					// burns their budgets before the same fall-through. Skipping is not a loss
					// of coverage: they end in an exact verification that cannot pass.
					//
					// The probe is the LAST conjunct everywhere it appears, so its deg+1 norms
					// are only paid once the cheap structural gates have already opened.
					if !usedDerivDenom && basis.Extension.MinimalPoly.Degree() >= 3 &&
						factor.Degree() == Rz.Degree() && factor.Degree() >= 2 &&
						!infinityResidues.hasNonzeroResidues() {
						if term, ok, kerr := kResidueLogTermForFactor(factor, orbitA, DPrime, denomPoly, f, basis, D, field); kerr == nil && ok && term != nil {
							return []LogTerm{*term}, nil
						}
					}
					// Divisor-sum rescue for the SOLE nonzero-residue orbit (subsumes the
					// spanning case; also covers orbits repeated across conjugate places,
					// e.g. R(z) = (z⁴+1/256)^k·z^m for ∫dx/((1+x⁴)(2+x⁴)^(1/4)) on
					// y⁴ = x⁴+2, Ferratica-b3ph). Cheap (bounded, one exact trace
					// verification per candidate) and memoized per (remainder, factor) so
					// certified-non-elementary hot paths re-entering IntegrateLogPart do
					// not re-pay it.
					//
					// Degree-2 curves are in scope too (Ferratica-kdpkl). The construction is
					// Trager's for any curve (Ch.5 §5.3, printed pp.277-278: a block [G − r·D', B] per
					// residue r, here over K = Q[z]/(factor)), and the term is accepted only by the
					// exact derivative check. The gate used to read >= 3, which left a conjugate
					// residue pair over a K-irreducible pole prime with no sound construction on
					// y² = M: ∫(2x⁴−2x²−1)/((2x⁴+1)·√(x⁶+1)) dx, residues ±i/2 over 2x⁴+1, ended
					// undecided although D_z − D_{−z} is principal there, with generator
					// (q + 2z·x·y)/(q − 2z·x·y), q = x⁴−x²+1.
					if !usedDerivDenom && basis.Extension.MinimalPoly.Degree() >= 2 &&
						factorIsSoleNonzeroResidueOrbit(factor, factors) && factor.Degree() >= 2 &&
						!infinityResidues.hasNonzeroResidues() {
						// Keyed on the PRESENTATION (extension model + constant field), not on the
						// extension pointer, and a hit on terms bound to another same-model extension
						// object comes back re-bound to basis.Extension (soleOrbitRescueCache;
						// Ferratica-of4t).
						rescueKey := soleOrbitRescueKey(f, factor, basis, D, field)
						if cached, hit := soleOrbitRescueLookup(rescueKey, basis.Extension); hit {
							if cached != nil {
								return []LogTerm{*cached}, nil
							}
						} else if term, found := kDivisorSumLogTermL1(factor, orbitA, DPrime, denomPoly, f, basis, D, newKWorkBudget(kStructuralWorkAllowance(basis)), true, field); found && term != nil {
							soleOrbitRescueStore(rescueKey, basis.Extension, term)
							return []LogTerm{*term}, nil
						} else if oterm, _, ofound := kDivisorSumOrderLogTerm(factor, orbitA, DPrime, denomPoly, f, basis, D,
							newKWorkBudget(kStructuralWorkAllowance(basis)), true, 2, 0, field); ofound && oterm != nil {
							// Order l >= 2 over the FULL residue divisor (Ferratica-8nqp):
							// the order-1 divisor sum above only succeeds when D_z itself is
							// principal. See the verified-mismatch rescue below for the account.
							soleOrbitRescueStore(rescueKey, basis.Extension, oterm)
							return []LogTerm{*oterm}, nil
						} else {
							soleOrbitRescueStore(rescueKey, basis.Extension, nil)
						}
					}
					// ISOLATED-ORBIT CERTIFICATE: this orbit is the only source of nonzero finite
					// residues and one of its place classes [π − O] is certified NON-TORSION
					// (conjugate reductions of different orders). That fact is true but is not by
					// itself Trager's criterion: the C_j are built from the Q-relations among ALL the
					// residues, the orbit's own conjugates included (Ch.5 p.278), and with residues
					// ±√2 at P, σP and [P − O] = R + T the integral is elementary while the
					// certificate fires (audit 2026-10-19). So a fired certificate goes to
					// resolveFiredOrbitNonTorsion, which decides it by the exact residue lattice or a
					// relation-module argument and otherwise keeps today's undecided error.
					// Scoped to the curve's own genus-1 model (placeReductionModel: y² = cubic, or
					// y³ = M with the direct, squared or plane-cubic model) and single-place factors.
					if !usedDerivDenom && factor.Degree() >= 2 && factor.Var != "" &&
						residueOrbitLatticeIsolated(factor, factors) {
						if model, okM := placeReductionModel(basis.Extension); okM {
							kc := &kArith{P: factor, zVar: factor.Var, constField: field}
							// The certificate below tests the class of the residue divisor as ONE place, which is
							// that divisor only when the orbit has exactly one place per root: by Trager Ch.5
							// (printed p.278) the multiplicity of the factor in R(Z) is its place count, and
							// kResiduePlaces sees only places over K-linear factors of the pole denominator. A
							// single place of an orbit that has several would test the wrong class, so it is
							// skipped and falls through to the full-divisor reduction (Ferratica-lbk5).
							if places, okP := kResiduePlaces(factor, orbitA, DPrime, denomPoly, basis, kc); okP && len(places) == 1 &&
								singleResiduePlaceCoversOrbit(places, Rz, factor, kc) {
								if cert, okC := certifyResidueClassNonTorsionDeg2(factor, model, places[0].rho, places[0].r); okC && cert != nil {
									unproved := &NonElementaryLogPartError{
										Reason: fmt.Sprintf(
											"certified non-elementary: the degree-%d residue orbit is the only source of nonzero residues (no other orbit's divisor can couple with it), so its logarithmic term must exist on its own — but %s",
											factor.Degree(), cert.Description),
										Status:                "certified_non_elementary_residue_orbit_non_torsion",
										NonTorsionCertificate: cert,
									}
									return resolveFiredOrbitNonTorsion(isolatedOrbitClassCertificate, cert, unproved,
										f, Rz, A, latticeR, DPrime, denomPoly, factor, factors, places[0], kc,
										basis, D, field, sink)
								}
							}
						}
					}
					// MULTI-ORBIT (item 2) traceless certificate: the orbit is NOT the sole nonzero-residue
					// source, but its splitting field is provably linearly disjoint over Q from every other
					// orbit's (coprime ramified-prime supersets ⇒ trivial intersection by Minkowski), and the
					// differences of its conjugate place classes generate an infinite subgroup. As above,
					// that is a fact, and resolveFiredOrbitNonTorsion decides whether it is a proof. The
					// disjointness gate declines on any shared ramified prime — e.g. the mixed 2x3 [0 1]
					// deg-3/deg-6 pair, whose discriminant radicals coincide, goes to the lattice below.
					if !usedDerivDenom && factor.Degree() >= 2 && factor.Var != "" &&
						!residueOrbitLatticeIsolated(factor, factors) &&
						residueOrbitsTracelessFieldDisjoint(factor, factors) {
						if model, okM := placeReductionModel(basis.Extension); okM {
							kc := &kArith{P: factor, zVar: factor.Var, constField: field}
							// Same single-place guard as the isolated-orbit certificate above: the conjugate
							// differences are those of the residue divisor only if the orbit has one place per
							// root (Trager p.278, Ferratica-lbk5).
							if places, okP := kResiduePlaces(factor, orbitA, DPrime, denomPoly, basis, kc); okP && len(places) == 1 &&
								singleResiduePlaceCoversOrbit(places, Rz, factor, kc) {
								if cert, okC := certifyResidueOrbitTracelessNonTorsion(factor, model, places[0].rho, places[0].r); okC && cert != nil {
									unproved := &NonElementaryLogPartError{
										Reason: fmt.Sprintf(
											"certified non-elementary: the degree-%d residue orbit's splitting field is linearly disjoint over Q from every other residue orbit's (coprime ramification ⇒ no Schultz residue-lattice coupling), so its traceless logarithmic part cannot be rescued — but %s",
											factor.Degree(), cert.Description),
										Status:                "certified_non_elementary_traceless_residue_orbit_non_torsion",
										NonTorsionCertificate: cert,
									}
									return resolveFiredOrbitNonTorsion(isolatedOrbitTracelessCertificate, cert, unproved,
										f, Rz, A, latticeR, DPrime, denomPoly, factor, factors, places[0], kc,
										basis, D, field, sink)
								}
							}
						}
					}
					// MIXED RESIDUE-LATTICE CERTIFICATE (Schultz §2-4, Phase B-E): the deepest fallback, for
					// the multi-orbit case the disjointness gate above cannot decide (shared ramified primes ⇒
					// possible cross-orbit coupling). It builds the EXACT common residue field, the residue
					// Q-lattice, the combination divisors C_j = Σ_k m_kj·D_k, and certifies a C_j non-torsion
					// via compatible prime-ideal reduction + the two-prime order-incompatibility test — proving
					// the algebraic log part non-elementary even when residues couple across orbits. Compatible
					// orders alone never report elementary (it declines). Scoped to genus-1 (y^D=M) function poles.
					// It runs as the LAST RESORT for every orbit shape: a fired isolated/disjoint
					// certificate above returns after running this same pipeline itself
					// (resolveFiredOrbitNonTorsion), so reaching this point means none fired — the
					// lattice machinery (which is orbit-count agnostic) is then strictly more
					// coverage, budget-bounded, on a would-be decline path.
					if !usedDerivDenom && factor.Degree() >= 2 && factor.Var != "" {
						terms, proof, rerr, handled := resolveMixedResidueLatticeOutcome(f, Rz, A, latticeR, DPrime, denomPoly, basis, D, field)
						if handled && !isUnprovedNonElementaryVerdict(rerr) {
							sink.set(proof)
							return terms, rerr
						}
						// PURE INTEGRAND, ANY ORBIT SHAPE: argument (1) of the relation module needs no
						// isolation gate, only a certified non-torsion fibre class from some orbit of R(z)
						// (residue_fibre_proof.go). A multi-orbit R lands here, since neither gate above opens.
						if pe, okPF := pureFibreRelationProof(pureFibreLogPartData{
							f: f, A: A, Rz: Rz, factors: factors, ramParts: ramParts,
							DPrime: DPrime, denomPoly: denomPoly, basis: basis, D: D, field: field,
						}); okPF {
							return nil, pe
						}
						if handled {
							sink.set(proof)
							return terms, rerr
						}
					}
					return nil, err
				}
				return nil, fmt.Errorf("failed to construct algebraic log term: %w", err)
			}
			// Exact verification of a COMPLETE single-orbit construction (the same scope as the
			// K-ladder: this factor is the sole nonzero-residue orbit of R(z), degree >= 3
			// tower, so the term is standalone-checkable as the whole log part). The classical
			// gcd-based argument construction can produce a wrong argument at ramified residue
			// places (e.g. residues ±√2 at the y=0 places of y³=x²−2) or a PARTIAL argument
			// when the residue condition at a nonlinear prime needs coefficients outside Q(z)
			// (e.g. the places over x²+x+1 for ∫dx/((x³−1)(x³+2)^(1/3))); a verified mismatch
			// is a construction failure, NOT an answer — reroute through the certified K-divisor
			// order ladder, then the certified residue-lattice pipeline, else fail honestly (the
			// caller previously produced the same failure from its own gate).
			// Same caveat as the typed-decline reroutes above: with nonzero residues at the
			// places over x = ∞ this single-term verification is EXPECTED to mismatch, and the
			// mismatch says nothing about the construction. Treating it as a failure would
			// discard a perfectly good partial term and burn the rescue budgets.
			if algTerm != nil && !usedDerivDenom &&
				basis.Extension != nil && basis.Extension.MinimalPoly != nil &&
				basis.Extension.MinimalPoly.Degree() >= 3 &&
				factorIsSoleNonzeroResidueOrbit(factor, factors) && factor.Degree() >= 2 &&
				!infinityResidues.hasNonzeroResidues() {
				// Presentation-keyed, re-binding memo (soleOrbitRescueCache, Ferratica-of4t).
				rescueKey := soleOrbitRescueKey(f, factor, basis, D, field)
				if cached, hit := soleOrbitRescueLookup(rescueKey, basis.Extension); hit {
					if cached != nil {
						return []LogTerm{*cached}, nil
					}
					// Known-failed rescue on this exact input: fall through (spanning-orbit
					// declines below were already taken on the first evaluation).
					algTerms = append(algTerms, *algTerm)
					continue
				}
				if _, mismatch, verr := verifyLogPartDerivative(f, []LogTerm{*algTerm}, basis, D, field); verr == nil && mismatch {
					// Cheap certified rescue first: the divisor-sum construction (order 1,
					// nonlinear primes included, standalone trace-verified). The single-place
					// order ladder is NOT run here — on non-elementary integrands with a
					// legitimately partial log part this mismatch fires on every pipeline
					// re-entry, and the ladder's budget turned a 1s certified-non-elementary
					// verdict into minutes (TestAbelianClassification_WithLogPart).
					if term, found := kDivisorSumLogTermL1(factor, orbitA, DPrime, denomPoly, f, basis, D, newKWorkBudget(kStructuralWorkAllowance(basis)), true, field); found && term != nil {
						soleOrbitRescueStore(rescueKey, basis.Extension, term)
						return []LogTerm{*term}, nil
					}
					// ORDER LADDER (l >= 2). The divisor-sum above only realizes ORDER 1, i.e. it
					// only succeeds when the residue divisor is itself principal. On a genus-1
					// curve it usually is not, and Trager Ch.6 is explicit that the question is
					// then whether some MULTIPLE is: "if not we need to try multiples of this
					// divisor" (§6.1), with §6.2's good reduction supplying the stopping bound.
					// Order 1 alone therefore cannot decide these, and stopping here reported
					// integrals as failures that are elementary with a 1/l-scaled coefficient.
					//
					// Concretely, for int dx/((1+x)*(1-x^3)^(1/3)) on y^3 = 1-x^3 no function
					// linear in y has the required divisor at order 1 -- matching Norm(A+cy) =
					// A^3 + c^3*F against (x+1)^3 forces c = 0 -- while the ladder finds the
					// order-l generator y + 4z^2*(x-1), which is linear in BOTH x and y.
					//
					// COST. The reason this was previously skipped was repeated re-entry: on a
					// non-elementary integrand the mismatch fires on every pass through the
					// pipeline, so an unmemoized search paid its budget each time. That is what
					// soleOrbitRescueStore fixes -- a failed ladder is recorded exactly like a
					// failed divisor-sum, so re-entry is a cache hit rather than a new search.
					// The search itself stays bounded by the existing deterministic structural
					// budget (kStructuralWorkAllowance), never a wall clock, so the outcome does
					// not depend on machine load.
					if lterm, lok := kOrderLadderLogTerm(factor, orbitA, DPrime, denomPoly, f, basis, D, field); lok && lterm != nil {
						soleOrbitRescueStore(rescueKey, basis.Extension, lterm)
						return []LogTerm{*lterm}, nil
					}
					// ORDER-l DIVISOR SUM (Ferratica-8nqp). The single-place ladder above
					// sees one K-rational residue place and the order-1 divisor sum sees every
					// place but only at order 1; a residue divisor with SEVERAL places (nonlinear
					// primes of K[x] among them) whose multiple l·D_z is principal falls between
					// them. kDivisorSumOrderLogTerm realizes the whole D_z at order l = 2, 3, ...
					// and emits ONE RootSum over the orbit's own field, which is the log part the
					// residue-lattice route below would otherwise build over the common residue
					// field K_c (the same function, verified by the same exact derivative gate;
					// Trager p.273). Run BEFORE that route so the reduced form wins when it exists.
					if lterm, _, lok := kDivisorSumOrderLogTerm(factor, orbitA, DPrime, denomPoly, f, basis, D,
						newKWorkBudget(kStructuralWorkAllowance(basis)), true, 2, 0, field); lok && lterm != nil {
						soleOrbitRescueStore(rescueKey, basis.Extension, lterm)
						return []LogTerm{*lterm}, nil
					}
					soleOrbitRescueStore(rescueKey, basis.Extension, nil)
					// The heavier certified reroutes and the hard decline keep their ORIGINAL
					// spanning-orbit scope: under the relaxed sole-orbit condition a partial
					// term here can still be completed/classified downstream (second-kind
					// remainders on non-elementary integrands), so fall through instead.
					if factor.Degree() == Rz.Degree() {
						terms, proof, rerr, handled := resolveMixedResidueLatticeOutcome(f, Rz, A, latticeR, DPrime, denomPoly, basis, D, field)
						if handled && !isUnprovedNonElementaryVerdict(rerr) {
							sink.set(proof)
							return terms, rerr
						}
						// Pure integrand: a certified non-torsion fibre class decides it (residue_fibre_proof.go).
						if pe, okPF := pureFibreRelationProof(pureFibreLogPartData{
							f: f, A: A, Rz: Rz, factors: factors, ramParts: ramParts,
							DPrime: DPrime, denomPoly: denomPoly, basis: basis, D: D, field: field,
						}); okPF {
							return nil, pe
						}
						if handled {
							sink.set(proof)
							return terms, rerr
						}
						// A typed decline (ErrLogPartVerificationFailed), never a verdict.
						return nil, &LogPartVerificationError{Reason: "constructed algebraic log term failed exact derivative verification (sum of log derivatives != reduced remainder); certified reroutes declined"}
					}
				} else {
					soleOrbitRescueStore(rescueKey, basis.Extension, nil)
				}
			}
			if algTerm != nil {
				mrlDebugf("Trager algebraic orbit P=%s argument=%s", factor.String(), algTerm.AlgArgument.String())
				algTerms = append(algTerms, *algTerm)
			}
		}
	}

	// DEGREE DROP DETECTION: Handle residue at infinity
	// If R(z) has only the root z=0 (or no roots), check for residue at infinity.
	// This applies to integrands like 1/sqrt(x^2+1) which have no finite poles
	// but have a logarithmic singularity at infinity.
	//
	// Filter out zero roots - they contribute zero to the sum of logs
	nonZeroRoots := make([]*big.Rat, 0, len(roots))
	for _, r := range roots {
		if r != nil && r.Sign() != 0 {
			nonZeroRoots = append(nonZeroRoots, r)
		}
	}

	// If all roots are zero, try residue at infinity
	if len(nonZeroRoots) == 0 {
		// First check if we have any algebraic terms (from irreducible factors)
		if len(algTerms) > 0 {
			// Return only the algebraic terms
			return algTerms, nil
		}

		// Decide whether infinity residues exist using Schultz Eq. (4.11)-style
		// construction, then delegate argument construction to robust shape handlers.
		RzInf, ierr := computeResiduePolynomialAtInfinity(f, basis, D, field)
		if ierr != nil {
			// We could not DECIDE whether there are residues at infinity. Falling through
			// would return an empty log part, which the caller reads as "non-elementary" --
			// a verdict this failure does not support. Decline with the same typed error the
			// unrealized-residue branch below uses.
			return nil, &InfinityResidueLogPartError{
				Reason: fmt.Sprintf(
					"could not decide the residues at the places at infinity (Schultz Eq. 4.11): %v", ierr),
			}
		}
		if RzInf != nil && !RzInf.IsZero() && RzInf.Degree() > 0 {
			// Fallback for legacy special shapes where divisor construction does not
			// yet recover the exact infinity argument.
			infinityLogTerm, ferr := tryResidueAtInfinity(f, basis, D)
			if ferr == nil && infinityLogTerm != nil {
				return []LogTerm{*infinityLogTerm}, nil
			}
			// Divisor construction over the places at infinity for y^3 = M(x), deg M = 3, where
			// the residues live only there (Trager Ch.5's finite reduction has no pole to work
			// on). The term is exactly verified inside, so an uncovered shape declines.
			if term, okInf := cubicInfinityResidueLogTerm(f, basis, D, RzInf, field); okInf && term != nil {
				tracer.AddStep("Infinity divisor",
					"Constructed the logarithmic part from the divisor over the places at x = ∞ on y^3 = M(x).",
					fmt.Sprintf("residues %s; log argument = %s", RzInf.String(),
						compactAlgebraicTraceFormula(term.AlgArgument.String())))
				return []LogTerm{*term}, nil
			}
			// Genus-0 conic y² = q(x), deg q = 2, with the residues at its two places over x = ∞
			// alone (polynomial-times-radical integrands with symbolic coefficients after the
			// exact part is removed). The term is exactly verified inside; an uncovered shape
			// declines (Ferratica-gulq3).
			if term, okInf := quadraticInfinityResidueLogTerm(f, basis, D, RzInf, field); okInf && term != nil {
				tracer.AddStep("Infinity divisor",
					"Constructed the logarithmic part from the divisor over the two places at x = ∞ on the conic y^2 = q(x) (Trager Ch.5 p.273: the argument u with div u = Q(-z) - Q(z) has constant norm u(z)·u(-z)).",
					fmt.Sprintf("residues %s", RzInf.String()))
				return []LogTerm{*term}, nil
			}
			// NONZERO residues at infinity that no handler could realize: an empty log part
			// here would let the caller conclude "no log terms ⇒ non-elementary", which is
			// UNJUSTIFIED — the integrand may be elementary with an infinity-divisor log term
			// (Trager's thesis example ∫x/√(x⁴+10x²−96x−71)dx: residues ±1 at the two places
			// at infinity, elementary with a degree-8 principal-divisor argument). Decline
			// with a typed error that does NOT match ErrNonElementaryLogPart.
			if polyOverFieldHasNonzeroRoot(RzInf) {
				return nil, &InfinityResidueLogPartError{
					Reason: fmt.Sprintf(
						"nonzero residues at the places at infinity (residue polynomial %s); the infinity-divisor logarithmic construction (Trager Ch.5) is not yet implemented for this shape",
						RzInf.String()),
				}
			}
		}

		// No non-zero finite or infinity residues: logarithmic part is empty.
		return nil, nil
	}

	// Use non-zero roots for log term construction
	roots = nonZeroRoots

	// 4. Construct Divisors
	var terms []LogTerm
	var nonElemReason error

	// TRAGER'S DIVISOR OVER ALL PLACES (Ferratica-tyluj). With nonzero residues at two or
	// more places over x = ∞, every finite-only divisor below is balanced at infinity by a multiple
	// of one infinite place instead of by those residues, which is Trager's divisor (Ch.5 §5.3,
	// printed p.278) only when they vanish. When the residues at infinity are exactly computable
	// and rational, and every residue is rational, build the divisor over all places instead; the
	// term is returned only when it reproduces f exactly (log_divisor_infinity.go).
	if !usedDerivDenom && len(algTerms) == 0 && basis.Extension.MinimalPoly.Degree() >= 3 {
		if _, okD := infinitePlaceReductionDerivationOK(f, basis.Extension, D); okD &&
			(field == nil || !field.HasAlgebraicConstants()) {
			if infRes, _, okInf := rationalResiduesAtInfinitePlaces(f, basis.Extension); okInf && anyNonzeroRat(infRes) {
				if term, ok := logTermFromFullResidueDivisor(f, A, DPrime, denomPoly, basis, roots, infRes, D, field); ok {
					tracer.AddStep("Residue divisor over all places",
						"Every residue, finite and at the places over x = ∞, is rational; the log term was built from Trager's divisor over all places and verified exactly.",
						fmt.Sprintf("coefficient = %s; log argument = %s",
							term.Coeff.String(), compactAlgebraicTraceFormula(term.Argument.String())))
					return []LogTerm{term}, nil
				}
			}
		}
	}

	// COMBINED ROUTE FIRST (plan R1.2): the residue-WEIGHTED divisor sum_P res_P*P is degree 0
	// by the residue theorem, whereas the per-residue divisors below generally are not — and a
	// principal divisor must have degree 0, so the per-residue principality search structurally
	// cannot succeed for a conjugate residue pair. When this route succeeds it yields the
	// COMPLETE rational-residue contribution as a single term, so the per-residue loop is
	// skipped entirely. It declines unless the weighted divisor is degree 0, which keeps
	// mixed rational/irrational residue sets on the existing paths.
	if len(roots) > 1 && !usedDerivDenom {
		if term, ok, werr := logTermFromResidueWeightedDivisor(f, A, DPrime, denomPoly, basis, roots, D, field); werr == nil && ok {
			tracer.AddStep("Residue-weighted divisor",
				fmt.Sprintf("Constructed the complete rational-residue log term from the degree-0 residue-weighted divisor over %d residues.", len(roots)),
				fmt.Sprintf("coefficient = %s; log argument = %s",
					term.Coeff.String(), compactAlgebraicTraceFormula(term.Argument.String())))
			terms = append(terms, term)
			terms = append(terms, algTerms...)
			return terms, nil
		} else if werr != nil && errors.Is(werr, ErrNonElementaryLogPart) {
			nonElemReason = werr
		}
	}

	for _, c := range roots {
		cRat := polynomial.NewRationalConst(c)

		if term, ok, err := logTermFromResidueDivisor(A, DPrime, denomPoly, basis, cRat, D); err == nil && ok {
			tracer.AddStep("Divisor principality",
				fmt.Sprintf("Constructed a principal finite residue divisor for residue %s.", c.RatString()),
				fmt.Sprintf("log argument = %s", compactAlgebraicTraceFormula(term.Argument.String())))
			terms = append(terms, term)
			continue
		} else if err != nil {
			if errors.Is(err, ErrNonElementaryLogPart) {
				tracer.AddStep("Divisor principality",
					fmt.Sprintf("Finite residue divisor for residue %s is certified non-principal/non-torsion.", c.RatString()),
					compactAlgebraicTraceFormula(err.Error()))
				if nonElemReason == nil {
					nonElemReason = err
				}
			} else {
				return nil, err
			}
		} else {
			tracer.AddStep("Divisor principality",
				fmt.Sprintf("Finite residue divisor route declined for residue %s.", c.RatString()),
				"Trying the norm-gcd logarithmic argument fallback.")
		}

		// The norm-gcd argument is a polynomial in x alone, so its divisor carries e_P at every
		// place and the coefficient is c/r for THIS residue's class (Ferratica-tk9j).
		// The support is narrowed to that class too, or the gcd returns the primes of every
		// class at once (Ferratica-z5oz).
		cls := ramParts.forValue(c, field)
		if term, ok := logTermFromRationalResidueBlocks(A, DPrime, denomPoly, basis, c, cls, field); ok {
			tracer.AddStep("Residue-field blocks",
				fmt.Sprintf("Constructed the logarithmic argument for residue %s from Trager's local blocks over the pole primes (the residue differs between conjugate places, so a norm in the base variable cannot carry it).", c.RatString()),
				fmt.Sprintf("log argument = %s", compactAlgebraicTraceFormula(term.Argument.String())))
			terms = append(terms, term)
			continue
		}
		term, ok, err := logTermFromNormGCD(
			eq410Numerator(A, cls), DPrime, ramParts.classDenominator(cls), basis, cRat, cls)
		if err != nil {
			return nil, err
		}
		if ok {
			tracer.AddStep("Norm-GCD fallback",
				fmt.Sprintf("Constructed a logarithmic generator for residue %s via the norm-gcd fallback.", c.RatString()),
				fmt.Sprintf("log argument = %s", compactAlgebraicTraceFormula(term.Argument.String())))
			terms = append(terms, term)
		}
	}

	// Append algebraic coefficient terms (from irreducible factors)
	terms = append(terms, algTerms...)

	// Reduce residue log terms to Q-basis combinations.
	// Rational residues are combined via divisor arithmetic, and algebraic
	// residues sharing the same coefficient polynomial are grouped as one basis term.
	terms, err = reduceResidueTermsToQBasis(f, terms, basis, D)
	if err != nil {
		return nil, err
	}
	tracer.AddStep("Residue Q-basis reduction",
		"Combined residue log terms into a rational residue basis and re-verified combined logarithmic derivatives when required.",
		fmt.Sprintf("log terms = %d", len(terms)))
	if len(terms) == 0 && nonElemReason != nil {
		return nil, nonElemReason
	}

	// MIXED-ORBIT RESIDUE-LATTICE RESCUE (Ferratica-y7kl). Every rescue above is scoped to
	// a SOLE nonzero-residue orbit, or fires only when constructAlgebraicLogTerm DECLINES. When
	// R(z) carries a nonzero rational root AND an algebraic orbit (R = linear x (9z^2+3z+1) for
	// (2+x^3)^(1/3)/(1+x^3)^2), the orbit's construction succeeds, so none of them run, and the
	// per-orbit terms are assembled into a candidate that cannot be the whole logarithmic part:
	// Trager's §5.2 Q-basis (Ch.5 printed p.276, Trager/images/Chapter 5/page_275.png) runs over ALL
	// residues, rational ones included, so the divisors couple across orbits and only the residue
	// LATTICE sees that. A verified mismatch of the assembled candidate sends the WHOLE residue
	// polynomial through the lattice pipeline, which is orbit-count agnostic.
	if len(terms) > 0 {
		if rterms, rproof, rerr, handled := mixedOrbitLatticeRescue(
			f, terms, Rz, A, DPrime, denomPoly, factors, ramParts, infinityResidues,
			usedDerivDenom, basis, D, field, sink); handled {
			return rterms, rerr
		} else if rproof != nil {
			// The candidate itself was proved to be the complete log part: hand the capability to
			// the caller so its own gate does not redo the identical exact proof.
			sink.set(rproof)
		}
	}

	return terms, nil
}

// scaledIntegralBasisNumerator reconstructs A=D*f from reduced coordinates
// f=Σ c_i*w_i. By construction every D*c_i lies in K[x], so A is an integral
// polynomial in the basis and Norm(A-zD') is the polynomial norm required by
// Trager's residue resultant.
func scaledIntegralBasisNumerator(
	coords []*polynomial.RationalFunc,
	basis *IntegralBasis,
	denom *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) (*AlgebraicFunction, error) {
	if basis == nil || basis.Extension == nil || denom == nil || len(coords) != len(basis.Elements) {
		return nil, fmt.Errorf("invalid integral-basis numerator inputs")
	}
	denomRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(denom)
	if err != nil {
		return nil, err
	}
	out := NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), basis.Extension)
	for i, coord := range coords {
		if coord == nil || coord.IsZero() {
			continue
		}
		scaled := coord.Mul(denomRF)
		scaled, err = polynomial.CancelRationalFuncModuloField(scaled, basis.Extension.BaseVar, field)
		if err != nil {
			return nil, fmt.Errorf("coordinate %d scaling failed: %w", i, err)
		}
		if scaled == nil || scaled.Den == nil || !scaled.Den.IsOne() {
			return nil, fmt.Errorf("coordinate %d does not have an exact polynomial numerator after scaling", i)
		}
		out = out.Add(basis.Elements[i].Scale(scaled))
	}
	return out, nil
}

// rebuildMultiOrbitLogPart re-derives the Trager residue data for the reduced remainder h
// and reassembles the COMPLETE logarithmic part through the certified K machinery
// (rational roots via residue divisors, irreducible orbits via the divisor-sum
// construction or the ladder), accepting only an exactly verified sum. It exists for the
// caller's ERROR-DECLINE path only — the point where the pipeline would otherwise fail
// with "constructed logarithmic part failed exact derivative verification" (e.g. the
// genus-0 multi-orbit ∫((x−1)²(x+1))^(1/3)/x² dx, whose gcd-based per-orbit terms carry
// spurious divisor support like div(y+3z) ⊇ the x²−x−1 points). Keeping it OFF the normal
// IntegrateLogPart return path matters: on certified-non-elementary integrands a log-part
// mismatch is routine (second-kind remainder) and re-running budgets there multiplied
// wall times by hundreds (TestDim2TorsionEmission_IntegrateWithField).
func rebuildMultiOrbitLogPart(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, bool) {
	if f == nil || f.Rep == nil || basis == nil || basis.Extension == nil ||
		basis.Extension.MinimalPoly == nil || basis.Extension.MinimalPoly.Degree() < 2 {
		return nil, false
	}
	// The error-decline gate that calls this can be exercised many times per integration
	// (failed sub-attempts caught upstream); the residue-data recomputation and per-factor
	// searches must not be re-paid for identical remainders.
	//
	// The memo is keyed on the PRESENTATION (extension model + constant field), not on the extension
	// pointer, and a hit on terms bound to another same-model extension object comes back re-bound to
	// basis.Extension (multiOrbitRebuildCache, Ferratica-of4t).
	rebuildKey := multiOrbitRebuildKey(f, basis, D, field)
	if cached, hit := multiOrbitRebuildLookup(rebuildKey, basis.Extension); hit {
		return cached, len(cached) > 0
	}
	coords, err := getCoordinates(f, basis, polynomial.NoOpTracer{})
	if err != nil {
		return nil, false
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if !c.Den.IsOne() {
			d, derr := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
			if derr != nil {
				return nil, false
			}
			denoms = append(denoms, d)
		}
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil || denomPoly.Degree() == 0 {
		return nil, false
	}
	if field != nil {
		if reduced, rerr := reducePolyOverFieldInField(denomPoly, field); rerr == nil {
			denomPoly = reduced
		}
	}
	dMV := polyOverFieldToPolyMV(denomPoly)
	dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
	A := f.Scale(dRat)
	DPrime, Rz, ramParts, err := computeResiduePolynomialWithRamification(A, denomPoly, basis, D, field)
	if err != nil || Rz == nil || Rz.IsZero() {
		return nil, false
	}
	// GUARD (Ferratica-27ri): same precondition as integrateLogPartCore -- R(z) must
	// have constant (K-)coefficients (Trager Ch.5 §5.2, printed p.275). This caller already
	// declines by returning (nil, false), so a violation here just joins that pattern.
	if _, bad := residuePolynomialNonConstantVar(Rz, basis.Extension.BaseVar, D, field); bad {
		return nil, false
	}
	// A stays unscaled; kMultiFactorLogPart applies eq (4.10)'s factor per residue factor,
	// and the residue-divisor route inside it does so per ramification class.
	factors, err := factorResiduePolynomial(Rz, field)
	if err != nil || len(factors) < 2 {
		return nil, false
	}
	terms, ok := kMultiFactorLogPart(A, DPrime, denomPoly, f, basis, D, factors, ramParts, newKWorkBudget(kStructuralWorkAllowance(basis)), field)
	if !ok {
		multiOrbitRebuildStore(rebuildKey, basis.Extension, nil)
		return nil, false
	}
	multiOrbitRebuildStore(rebuildKey, basis.Extension, terms)
	return terms, true
}

func reduceResidueTermsToQBasis(
	f *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) ([]LogTerm, error) {
	if len(terms) <= 1 {
		return terms, nil
	}
	plan, err := buildResidueQBasisPlan(terms)
	if err != nil {
		return nil, err
	}
	if len(plan.columns) == 0 {
		return terms, nil
	}

	out := make([]LogTerm, 0, len(plan.columns))
	for _, col := range plan.columns {
		switch col.kind {
		case residueBasisKindRational:
			combined, ok, err := combineRationalResidueBasisColumn(f, terms, basis, D, col)
			if err != nil {
				return nil, err
			}
			if ok {
				out = append(out, combined)
			} else {
				for _, idx := range col.termIndices {
					out = append(out, terms[idx])
				}
			}
		case residueBasisKindAlgebraic:
			combined, ok := combineAlgebraicResidueBasisColumn(terms, col)
			if ok {
				out = append(out, combined)
			} else {
				for _, idx := range col.termIndices {
					out = append(out, terms[idx])
				}
			}
		default:
			for _, idx := range col.termIndices {
				out = append(out, terms[idx])
			}
		}
	}
	return out, nil
}

const (
	residueBasisKindRational  = "rational"
	residueBasisKindAlgebraic = "algebraic"
	residueBasisKindOther     = "other"
)

type residueBasisColumn struct {
	kind         string
	termIndices  []int
	rowCoeffs    map[int]*big.Int
	rationalBase *polynomial.RationalFunc
	coeffPoly    *polynomial.PolyOverField
	orderKey     int
}

type residueQBasisPlan struct {
	columns []*residueBasisColumn
	matrix  [][]*big.Int
}

func buildResidueQBasisPlan(terms []LogTerm) (*residueQBasisPlan, error) {
	if len(terms) == 0 {
		return &residueQBasisPlan{}, nil
	}
	rationalIdx := make([]int, 0)
	rationalVals := make(map[int]*big.Rat)
	algebraicCols := make(map[string]*residueBasisColumn)
	columns := make([]*residueBasisColumn, 0, len(terms))

	addOther := func(idx int) {
		columns = append(columns, &residueBasisColumn{
			kind:        residueBasisKindOther,
			termIndices: []int{idx},
			rowCoeffs: map[int]*big.Int{
				idx: big.NewInt(1),
			},
			orderKey: idx,
		})
	}

	for idx, lt := range terms {
		if lt.IsAlgebraic() {
			if lt.CoeffPoly == nil || lt.AlgArgument == nil || lt.AlgArgument.IsZero() {
				addOther(idx)
				continue
			}
			key, canonCoeff := canonicalCoeffPolyKey(lt.CoeffPoly)
			if key == "" {
				addOther(idx)
				continue
			}
			col, ok := algebraicCols[key]
			if !ok {
				col = &residueBasisColumn{
					kind:        residueBasisKindAlgebraic,
					termIndices: nil,
					rowCoeffs:   make(map[int]*big.Int),
					coeffPoly:   canonCoeff,
					orderKey:    idx,
				}
				algebraicCols[key] = col
				columns = append(columns, col)
			}
			col.termIndices = append(col.termIndices, idx)
			col.rowCoeffs[idx] = big.NewInt(1)
			continue
		}
		if lt.Coeff != nil && lt.Coeff.IsConstant() && !lt.IsArcsin &&
			lt.Coeff.Num != nil && lt.Coeff.Num.Const != nil &&
			lt.Coeff.Den != nil && lt.Coeff.Den.Const != nil {
			val := new(big.Rat).Quo(lt.Coeff.Num.Const, lt.Coeff.Den.Const)
			if val.Sign() != 0 {
				rationalIdx = append(rationalIdx, idx)
				rationalVals[idx] = val
				continue
			}
		}
		addOther(idx)
	}

	if len(rationalIdx) > 0 {
		lcm := big.NewInt(1)
		for _, idx := range rationalIdx {
			den := rationalVals[idx].Denom()
			g := new(big.Int).GCD(nil, nil, lcm, den)
			lcm = new(big.Int).Abs(new(big.Int).Div(new(big.Int).Mul(lcm, den), g))
		}
		if lcm.Sign() <= 0 {
			lcm = big.NewInt(1)
		}
		col := &residueBasisColumn{
			kind:         residueBasisKindRational,
			termIndices:  append([]int(nil), rationalIdx...),
			rowCoeffs:    make(map[int]*big.Int),
			rationalBase: polynomial.NewRationalConst(new(big.Rat).Inv(new(big.Rat).SetInt(lcm))),
			orderKey:     rationalIdx[0],
		}
		for _, idx := range rationalIdx {
			weight := new(big.Rat).Mul(rationalVals[idx], new(big.Rat).SetInt(lcm))
			if weight.Denom().Cmp(big.NewInt(1)) != 0 {
				return nil, fmt.Errorf("buildResidueQBasisPlan: non-integer rational weight at term %d", idx)
			}
			col.rowCoeffs[idx] = new(big.Int).Set(weight.Num())
		}
		columns = append(columns, col)
	}

	sort.SliceStable(columns, func(i, j int) bool { return columns[i].orderKey < columns[j].orderKey })

	matrix := make([][]*big.Int, len(terms))
	for i := range matrix {
		matrix[i] = make([]*big.Int, len(columns))
		for j := range matrix[i] {
			matrix[i][j] = big.NewInt(0)
		}
	}
	for colIdx, col := range columns {
		for rowIdx, c := range col.rowCoeffs {
			matrix[rowIdx][colIdx] = new(big.Int).Set(c)
		}
	}

	return &residueQBasisPlan{
		columns: columns,
		matrix:  matrix,
	}, nil
}

func combineAlgebraicResidueBasisColumn(terms []LogTerm, col *residueBasisColumn) (LogTerm, bool) {
	if col == nil || col.kind != residueBasisKindAlgebraic || len(col.termIndices) == 0 {
		return LogTerm{}, false
	}
	first := terms[col.termIndices[0]]
	if first.CoeffPoly == nil || first.AlgArgument == nil {
		return LogTerm{}, false
	}
	// Merging into a single log of the PRODUCT is only valid when every term carries the same
	// coefficient. With generalized coefficients c_i(z) that is false in general —
	// Σ c_1(z)log(v_1) + Σ c_2(z)log(v_2) is not Σ c(z)log(v_1·v_2) unless c_1 = c_2 — and the
	// copy of `first` would silently impose its own c on the product. Decline instead.
	for _, idx := range col.termIndices {
		if rc := terms[idx].RootCoeffPoly; rc != nil && !rc.IsZero() {
			return LogTerm{}, false
		}
	}
	combinedArg := first.AlgArgument
	for _, idx := range col.termIndices[1:] {
		lt := terms[idx]
		if lt.AlgArgument == nil || lt.AlgArgument.IsZero() {
			continue
		}
		combinedArg = combinedArg.Mul(lt.AlgArgument)
	}
	first.CoeffPoly = col.coeffPoly
	first.AlgArgument = combinedArg
	return first, true
}

func combineRationalResidueBasisColumn(
	f *AlgebraicFunction,
	terms []LogTerm,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	col *residueBasisColumn,
) (LogTerm, bool, error) {
	if col == nil || col.kind != residueBasisKindRational || len(col.termIndices) <= 1 {
		return LogTerm{}, false, nil
	}
	if f == nil || basis == nil || basis.Extension == nil || col.rationalBase == nil {
		return LogTerm{}, false, nil
	}

	coords, err := getCoordinates(f, basis, polynomial.NoOpTracer{})
	if err != nil {
		return LogTerm{}, false, err
	}

	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if !c.Den.IsOne() {
			d, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
			if err != nil {
				return LogTerm{}, false, err
			}
			denoms = append(denoms, d)
		}
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	usedDerivDenom := false
	if denomPoly.Degree() == 0 {
		derivDenom, err := differentialPoleDenominator(basis.Extension, D)
		if err != nil {
			return LogTerm{}, false, nil // not combined; the log part has declined such an input already
		}
		if derivDenom != nil {
			denomPoly = derivDenom
			usedDerivDenom = true
		}
	}

	var A *AlgebraicFunction
	if usedDerivDenom {
		A = f
	} else {
		dMV := polyOverFieldToPolyMV(denomPoly)
		dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
		A = f.Scale(dRat)
	}
	// A stays unscaled: residueDivisorByRamification applies eq (4.10)'s factor per
	// ramification class, which a mixed pole denominator requires (Ferratica-z5oz).
	var DPrime *polynomial.PolyOverField
	if D != nil {
		DPrime, err = D.DerivPolyOverField(denomPoly)
	} else {
		DPrime, err = denomPoly.Differentiate()
	}
	if err != nil {
		return LogTerm{}, false, fmt.Errorf("combineRationalResidueBasisColumn: derivative failed: %w", err)
	}

	combined := NewDivisor(basis.Extension)
	for _, idx := range col.termIndices {
		weight := col.rowCoeffs[idx]
		if weight == nil || weight.Sign() == 0 {
			continue
		}
		lt := terms[idx]
		cRat := lt.Coeff
		if cRat == nil || !cRat.IsConstant() {
			return LogTerm{}, false, nil
		}
		// The merged term is (1/L)*log(prod v_i^(L*Coeff_i)), whose divisor is
		// sum (L*Coeff_i)*div(v_i) = sum (L*Coeff_i)*s_i*D_(c_i) with residue c_i = s_i*Coeff_i.
		// Rebuilding D_c from Coeff alone is only right for s = 1: a ladder term found at
		// order 2 has Coeff = c/2, and D_(c/2) is a different (here EMPTY) divisor, which
		// silently dropped log(x) from 3*log(x-1) + log(x) (Ferratica-3lho).
		if lt.ResidueScale > 1 {
			scaleRat := polynomial.NewRationalConst(big.NewRat(int64(lt.ResidueScale), 1))
			cRat = cRat.Mul(scaleRat)
			weight = new(big.Int).Mul(weight, big.NewInt(int64(lt.ResidueScale)))
		}
		var div *Divisor
		if D != nil {
			div, err = residueDivisorByRamification(A, DPrime, denomPoly, basis, cRat, D)
			if errors.Is(err, ErrResidueDivisorUndecided) {
				// The exact construction could not decide every residue place; retrying with the
				// norm-only construction would hand back a guess (Ferratica-0y53q.6/.7).
				return LogTerm{}, false, nil
			}
			if err != nil {
				div = nil
			}
		}
		if div == nil {
			div, err = residueDivisorByRamification(A, DPrime, denomPoly, basis, cRat, nil)
			if err != nil {
				return LogTerm{}, false, err
			}
		}
		if div == nil || div.IsZero() {
			continue
		}
		if !weight.IsInt64() {
			return LogTerm{}, false, fmt.Errorf("combineRationalResidueBasisColumn: residue weight too large")
		}
		w := int(weight.Int64())
		for pl, n := range div.Coeffs {
			combined.AddPlace(pl, n*w)
		}
	}

	if combined.IsZero() {
		return LogTerm{}, false, nil
	}
	gen, ok, err := principalDivisorGenerator(basis, combined)
	if err != nil || !ok || gen == nil {
		return LogTerm{}, false, err
	}
	return LogTerm{
		Coeff:    col.rationalBase,
		Argument: gen,
	}, true, nil
}

func canonicalCoeffPolyKey(p *polynomial.PolyOverField) (string, *polynomial.PolyOverField) {
	if p == nil || p.IsZero() {
		return "", nil
	}
	canon := simplifyPolyOverFieldCoeffs(p)
	if canon == nil || canon.IsZero() {
		return "", nil
	}
	if canon.Degree() > 0 {
		if monic, _, err := polynomial.PolyMonic(canon); err == nil && monic != nil && !monic.IsZero() {
			canon = monic
		}
	}
	return canon.String(), canon
}

// constantFieldIsNumberField reports whether every algebraic constant of the coefficient field is
// a NUMERIC algebraic number -- its minimal polynomial has rational coefficients, so K is a number
// field like Q(sqrt 3) rather than a parametric radical extension like Q(a)(sqrt(a^2+1)).
//
// HasAlgebraicConstants alone is too broad for that question: it is equally true of parametric
// radicands, which is precisely the over-reach Ferratica-770u recorded ("false for
// PARAMETRIC values too ... the change silently rerouted interpolation for every parametric
// integrand as well"). Measured here: gating only on HasAlgebraicConstants sent the Welz
// parametric integrand (-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2))) from 22s to
// over its 90s budget.
// An algebraic constant reaches this code in either of two representations, and BOTH must be
// recognised or the gate silently excludes the very integrands it exists to serve:
//
//	(a) promoted into ConstField.AlgebraicConstants, e.g. c1 with minimal polynomial c1^2 - 3.
//	    This is what x/((x+sqrt(3))*sqrt(1+x^4)) gets.
//	(b) left as an algebraic TOWER GENERATOR in field.Extensions, e.g. y1 with minimal polynomial
//	    y1^2 - 3, with ConstField nil entirely. This is what
//	    x/((10+x^3+6*sqrt(3))*sqrt(1+x^4)) gets -- its denominator arrives as
//	    x^7 + (6*y1 + 10)*x^4 + x^3 + 6*y1 + 10.
//
// Keying only on ConstField (as this first did) declined case (b), so the reported target kept
// interpolating a degree-14 R(z) over 15 nodes and never finished, while its own minimal
// reproducer was fixed. Measured with [ZZWHY] instrumentation: the target declined
// "not-number-field" with ConstField=nil while every mathematical precondition held.
//
// A generator counts as CONSTANT only when its minimal polynomial has rational coefficients.
// That is what separates the three cases:
//
//	y1^2 - 3          rational coefficients      -> constant, K is a number field
//	y2^2 - x^4 - 1    coefficient involves x     -> the function-field radical, not a constant
//	y^2 - a^2 - 1     coefficient involves a     -> parametric radical, deliberately excluded
//
// The parametric exclusion is the one that matters for regressions: it is why the Welz
// parametric integrand keeps its historic path (Ferratica-770u).
func constantFieldIsNumberField(field *polynomial.DifferentialField) bool {
	if field == nil {
		return false
	}
	found := false
	// (a) constants promoted into the constant field.
	if field.ConstField != nil && len(field.ConstField.AlgebraicConstants) > 0 {
		for _, ac := range field.ConstField.AlgebraicConstants {
			if ac == nil || ac.MinimalPoly == nil || ac.MinimalPoly.Var == "" {
				return false
			}
			mp, err := polynomial.PolyMVToPolyOverFieldByVar(ac.MinimalPoly, ac.MinimalPoly.Var)
			if err != nil || mp == nil || !polynomial.PolyOverFieldHasRationalCoeffs(mp) {
				return false
			}
		}
		found = true
	}
	// (b) constants still carried as algebraic tower generators.
	for _, e := range field.Extensions {
		if e == nil || e.Type != polynomial.ExtensionAlgebraic || e.MinimalPoly == nil {
			continue
		}
		if polynomial.PolyOverFieldHasRationalCoeffs(e.MinimalPoly) {
			found = true
		}
	}
	return found
}

// reducedResidueEliminationTarget returns the factor of denom that Trager's residue resultant
// must actually eliminate against, dropping the radicand factor when that factor provably
// contributes nothing but a power of z to R(z).
//
// Write denom = g·q with g = gcd(denom, F), where the extension is the pure radical y^n = F
// (extensionRadicand establishes that the minimal polynomial is exactly y^n - F). Because the
// resultant is multiplicative in its second argument,
//
//	R(z) = Res_x(Norm(A - z·D'), denom) = c · Res_x(N, g) · Res_x(N, q),  c != 0,
//
// and the g-part is a pure power of z. At a root r of g we have F(r) = 0, so the whole fibre of
// y^n = F over r collapses to y = 0 and
//
//	N(r, z) = Res_y(y^n, A(r,y) - z·D'(r)) = (a_0(r) - z·D'(r))^n
//
// up to sign, where a_0 is the y^0 component of A in the power basis. When a_0 vanishes this is
// (-D'(r))^n · z^n, so Res_x(N, g) = C · z^(n·deg g) with C != 0 exactly when D'(r) != 0 at every
// root of g. Roots z = 0 are the zero residues at the branch places: they carry no logarithm, and
// the downstream orbit split already discards the bare z factor (nonzeroResidueOrbitsOverK).
// Eliminating against q instead of denom therefore computes the SAME residue polynomial up to the
// single global unit R(z) is defined modulo, while cutting deg R by n·deg g and the interpolation
// node count with it. R(z) is unchanged in every other respect: A, D' and the norm are untouched,
// one residue polynomial is still produced, and there is no per-factor integration and no separate
// elementarity decision.
//
// The three preconditions are checked, not assumed, and any failure returns denom unchanged:
//
//	(1) the extension is a pure radical y^n = F;
//	(2) the y^0 component of A is identically zero (otherwise a_0(r) != 0 and the g-part carries
//	    genuine residues that must not be dropped);
//	(3) gcd(g, D') is a unit, so D' has no root in common with g (equivalently denom is simple at
//	    those roots) and the discarded factor is exactly C·z^(n·deg g) with C != 0.
//
// Source alignment: the valuation view of the same fact is v_P(y) - v_P(F) + v_P(dx) = 0 at a
// place P over a root of F, so F is denominator support in this basis while carrying no residue.
//
// SCOPE (conservatism, NOT soundness). The reduction additionally requires the coefficient field
// to carry a represented algebraic constant, which is where the blow-up it fixes actually lives:
// over Q the extra nodes are cheap, over Q(sqrt d) the CRT coefficients reach ~370,000 bits and the
// interpolation never finishes. The argument above holds over Q too, but a smaller R(z) changes
// which downstream construction the log part reaches, and that MEASURABLY regressed the rational
// parametric paths -- TestGPE6WelzParametricRelationAwareLogarithmicIntegral 82s -> over its 90s
// budget, TestRootSumNegativeParameterBindings 137s -> >19min. Keeping Q on its historic path
// leaves those untouched while still fixing the family that hangs. Widening this needs the
// downstream cost understood first, not just the residue polynomial shrunk
// (Ferratica-5qyf; the same gate Ferratica-770u argued for).
func reducedResidueEliminationTarget(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	DPrime *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) *polynomial.PolyOverField {
	if A == nil || A.Rep == nil || denom == nil || denom.Degree() <= 0 || ext == nil {
		return denom
	}
	// Scope gate: the coefficient field is a genuine number field.
	if !constantFieldIsNumberField(field) {
		return denom
	}
	_, q, ok := branchFreeResidueSplit(A, denom, DPrime, ext)
	if !ok {
		return denom
	}
	return q
}

// branchFreeResidueSplit checks the three preconditions of reducedResidueEliminationTarget and,
// when they hold, returns denom = g·q with g = gcd(denom, F) the radicand factor and q the
// branch-free cofactor. It carries no scope gate: callers decide which coefficient fields may use
// the split.
func branchFreeResidueSplit(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	DPrime *polynomial.PolyOverField,
	ext *AlgebraicExtension,
) (g, q *polynomial.PolyOverField, ok bool) {
	if A == nil || A.Rep == nil || denom == nil || denom.Degree() <= 0 || ext == nil {
		return nil, nil, false
	}
	// (2) a_0 == 0. Reading Const as the y^0 component is only valid when Rep is expanded in the
	// extension variable, so require that first; PolyOverField.Const then ALWAYS holds the Exp == 0
	// coefficient (polynomial.go:78), which makes a nil or zero Const exactly the vanishing y^0
	// component and needs no scan of the term list.
	if A.Rep.Var != ext.ExtVar || A.Rep.Degree() < 1 {
		return nil, nil, false
	}
	if A.Rep.Const != nil && !A.Rep.Const.IsZero() {
		return nil, nil, false
	}
	// (1) pure radical y^n = F.
	radMV, isRadical := extensionRadicand(ext)
	if !isRadical || radMV == nil {
		return nil, nil, false
	}
	F := polynomial.PolyMVToPolyOverField(radMV, denom.Var)
	if F == nil || F.IsZero() || F.Degree() <= 0 {
		return nil, nil, false
	}
	g, err := polynomial.PolyGCD(denom, F)
	if err != nil || g == nil || g.Degree() <= 0 {
		return nil, nil, false
	}
	q, rem, err := polynomial.PolyDivide(denom, g)
	if err != nil || rem == nil || !rem.IsZero() || q == nil || q.Degree() <= 0 {
		return nil, nil, false
	}
	// (3) D' is nonzero at every root of g.
	if DPrime == nil || DPrime.IsZero() {
		return nil, nil, false
	}
	gd, err := polynomial.PolyGCD(g, DPrime)
	if err != nil || gd == nil || gd.Degree() > 0 {
		return nil, nil, false
	}
	return g, q, true
}

// parametricBranchFreeResidueTarget is the radicand-factor reduction of
// reducedResidueEliminationTarget for K = Q(params), with the dropped factor of R(z) restored
// (Ferratica-yp96g). It returns the target q to interpolate against and the exponent
// n·deg g of the z-power that must multiply the interpolated polynomial.
//
// The reduction drops the g-part of
//
//	R(z) = Res_x(N, g·q) = Res_x(N, g) · Res_x(N, q)
//
// (Trager Ch.5 formula (7), printed p.276, with the resultant multiplicative in its second
// argument), and the g-part is C·z^(n·deg g), C != 0, by the norm collapse argued above: Trager
// §5.4 (printed pp.278-279), "with simple radicals we never have nonzero residues at branch
// places". Over K = Q(params) the reducedResidueEliminationTarget scope gate keeps the full
// denominator, because there a SMALLER R(z) regressed the parametric paths downstream. This
// function does not shrink R(z): it multiplies z^(n·deg g) back, so the result equals the historic
// R(z) up to the constant C, which is the one global unit R(z) is defined modulo. What changes is
// the cost. On x^10/((a+b*x^3)^(4/3)*(c+d*x^3)) the interpolation against the degree-6 target
// (19 nodes, each a subresultant PRS with coefficients of degree ~100 in a..d) ran for over three
// minutes per R(z), and the pipeline asks for R(z) several times.
//
// One precondition is added to the three of branchFreeResidueSplit. (4) Every power-basis
// coefficient of A is regular at the roots of g. The collapse N(r, z) = (a_0(r) - z·D'(r))^n
// specialises the coefficients a_i(x) at x = r, which is only valid when no a_i has a pole there.
// An integral-basis element such as y^2/x on y^4 = x^2(x+1) puts such a pole into a_2. The two
// places over x = 0 are not totally ramified (e = 2 each), and the y^2 summand
// x*sqrt(x+1)/x^2 dx has residue ±2 there, at places over a root of F.
//
// Scope: Q(params) only. Q keeps its historic path (the extra nodes are cheap there), number
// fields use reducedResidueEliminationTarget, and fields with algebraic constants that are not a
// number field (parametric radicals such as sqrt(1+a^2), the Welz integrand) are left untouched.
//
// Scope, CLAUDE.md Sec 7 override: radicals of index n >= 3, and square roots y^2 = F with
// deg F >= 3 (genus >= 1, Ferratica-umy91). The argument holds for every square root, but on
// a CONIC (deg F <= 2) the reduction changes which construction runs next. On
// (b+2*c*x)*sqrt(a+b*x+c*x^2)/(d+e*x)^5 over Q(a..e) (TestParametricHang47d15Terminates) the
// full degree-3 target trips the 80,000-bit remainder cap at the first node, the core declines,
// and the fallback answers in about 1.5 min. The degree-1 target computes R(z) cheaply instead,
// and the core goes on to completeLogPartWithExactRemainder, whose RischDEAlgebraic grinds in
// RdeNormalDenominator's gcd over Q(a..e) for more than an hour. The complete version needs that
// exact-remainder Risch DE bounded over Q(params); then this restriction can go. Square roots of
// genus >= 1 are admitted because there the full target is what costs: after the infinite-place
// reduction (infinite_place_reduction.go) the pole denominator of x*sqrt(a+b*x^2+c*x^4)/(d+e*x^2)
// is (e*x^2 + d)*(a + b*x^2 + c*x^4), and the degree-6 target tripped the 80,000-bit cap at the
// first node over Q(a..e), while the degree-2 target computes R(z) in a fraction of a second and the
// log part then closes exactly.
func parametricBranchFreeResidueTarget(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	DPrime *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, int, bool) {
	if field != nil && field.HasAlgebraicConstants() {
		return nil, 0, false
	}
	if !polynomial.PolyOverFieldHasParametricCoefficients(denom) {
		return nil, 0, false
	}
	if ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() < 2 {
		return nil, 0, false
	}
	if ext.MinimalPoly.Degree() == 2 && !squareRootRadicandHasDegreeAtLeast(ext, 3) {
		return nil, 0, false
	}
	g, q, ok := branchFreeResidueSplit(A, denom, DPrime, ext)
	if !ok {
		return nil, 0, false
	}
	// (4) the power-basis coefficients of A are regular at the roots of g.
	regular := func(c *polynomial.RationalFunc) bool {
		if c == nil || c.IsZero() || c.Den == nil || c.Den.IsOne() {
			return true
		}
		den, err := polyMVToPolyOverField(c.Den, denom.Var)
		if err != nil || den == nil {
			return false
		}
		if den.Degree() <= 0 {
			return true
		}
		common, err := polynomial.PolyGCD(den, g)
		return err == nil && common != nil && common.Degree() <= 0
	}
	if !regular(A.Rep.Const) {
		return nil, 0, false
	}
	for t := A.Rep.Head; t != nil; t = t.Next {
		if !regular(t.Coeff) {
			return nil, 0, false
		}
	}
	n := ext.MinimalPoly.Degree()
	return q, n * g.Degree(), true
}

// squareRootRadicandHasDegreeAtLeast reports y^2 = F(x) with F a polynomial of degree >= d.
func squareRootRadicandHasDegreeAtLeast(ext *AlgebraicExtension, d int) bool {
	radMV, ok := extensionRadicand(ext)
	if !ok || radMV == nil || ext.BaseVar == "" {
		return false
	}
	F := polynomial.PolyMVToPolyOverField(radMV, ext.BaseVar)
	return F != nil && F.Degree() >= d
}

// computeResiduePolynomialFromNormInterpolation computes D' and the residue polynomial
// R(z) = Res_x(Norm(A - z·D'), target) as a polynomial in z using exact interpolation, where
// target is the branch-free part of denom (reducedResidueEliminationTarget). Over K = Q(params)
// the radicand factor is dropped from the target too, and its z^(n·deg g) is multiplied back
// (parametricBranchFreeResidueTarget).
//
// Source alignment: Trager Chapter 5 formula (7) (`Trager/images/Chapter 5/page_275.png`)
// defines the same residue polynomial via nested resultants in the simple-poles setting.
func computeResiduePolynomialFromNormInterpolation(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, *polynomial.PolyOverField, error) {
	if A == nil || A.Extension == nil || A.Extension.MinimalPoly == nil {
		return nil, nil, fmt.Errorf("computeResiduePolynomialFromNormInterpolation: missing inputs")
	}
	if denom == nil {
		return nil, nil, fmt.Errorf("computeResiduePolynomialFromNormInterpolation: nil denom")
	}
	ext := A.Extension
	if basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil {
		ext = basis.Extension
	}

	// Use full derivation D(denom) which includes d/dx effects.
	var DPrime *polynomial.PolyOverField
	var err error
	if D != nil {
		DPrime, err = D.DerivPolyOverField(denom)
	} else {
		DPrime, err = denom.Differentiate()
	}
	if err != nil {
		return nil, nil, fmt.Errorf("computeResiduePolynomialFromNormInterpolation: derivative failed: %w", err)
	}

	// Degree bound for R(z):
	// deg_z R <= deg_x(target) * [K:k], because Norm has degree [K:k] in z and the
	// resultant in x multiplies degrees by deg_x(target).
	//
	// The elimination target is the branch-free part of denom (see
	// reducedResidueEliminationTarget): the radicand factor of denom contributes only a power
	// of z to R, so eliminating against it inflates deg R and the node count for nothing.
	target := reducedResidueEliminationTarget(A, denom, DPrime, ext, field)
	zPower := 0
	if target == denom {
		if q, k, ok := parametricBranchFreeResidueTarget(A, denom, DPrime, ext, field); ok {
			target, zPower = q, k
		}
	}
	Rz, err := residuePolynomialInterpolateCore(A, 1, DPrime, target, basis, ext, field)
	if err != nil {
		return nil, nil, err
	}
	if zPower > 0 {
		zVar := Rz.Var
		if zVar == "" {
			zVar = "z"
		}
		Rz = Rz.Mul(polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalOne(), zPower))
	}
	return DPrime, Rz, nil
}

// residuePolynomialRamificationGroups partitions the pole denominator into the products of its
// prime factors grouped by the ramification index of the places above them. Returns nil when the
// denominator cannot be factored, which keeps the caller on the original path.
func residuePolynomialRamificationGroups(
	denom *polynomial.PolyOverField,
	ext *AlgebraicExtension,
) map[int]*polynomial.PolyOverField {
	if denom == nil || denom.Degree() <= 0 || ext == nil {
		return nil
	}
	factors, err := polynomial.FactorUnivariateQ(denom)
	if err != nil || len(factors) == 0 {
		return nil
	}
	groups := make(map[int]*polynomial.PolyOverField)
	for _, factor := range factors {
		if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
			continue
		}
		r := ramificationIndexAtPrime(ext, factor)
		if r < 1 {
			r = 1
		}
		if cur, ok := groups[r]; ok {
			groups[r] = cur.Mul(factor)
		} else {
			groups[r] = factor
		}
	}
	if len(groups) == 0 {
		return nil
	}
	return groups
}

// extensionForResidueWork picks the extension the residue construction should use, preferring the
// integral basis' copy exactly as computeResiduePolynomialFromNormInterpolation does.
func extensionForResidueWork(A *AlgebraicFunction, basis *IntegralBasis) *AlgebraicExtension {
	var ext *AlgebraicExtension
	if A != nil {
		ext = A.Extension
	}
	if basis != nil && basis.Extension != nil && basis.Extension.MinimalPoly != nil {
		ext = basis.Extension
	}
	return ext
}

// residueRamificationParts records the residue polynomial split by the ramification index of the
// places its roots live on: parts[r] is the factor built from the pole primes of ramification r,
// with Schultz eq (4.10)'s factor r applied. The product of the parts is the residue polynomial
// the caller consumes, so its root set is the union of the per-index root sets.
//
// The split is what makes a MIXED pole denominator tractable. r is a property of a PLACE, so a
// single scalar cannot normalise a denominator whose primes ramify differently; but every
// construction downstream can be done one index at a time and the results merged, which is
// exactly what this decomposition enables (Ferratica-z5oz).
type residueRamificationParts struct {
	parts  map[int]*polynomial.PolyOverField
	groups map[int]*polynomial.PolyOverField
	denom  *polynomial.PolyOverField
}

// classDenominator returns the product of the pole primes of ramification class r, or the whole
// pole denominator when the class is unknown. Constructions that read the pole SUPPORT -- the
// norm-gcd argument in particular -- must use this rather than the full denominator: the gcd of
// Norm(r*A - c*D') with the whole support returns every prime where the r-scaled numerator
// happens to vanish, which on a mixed denominator is every class at once. That emitted log(D)
// once per class instead of one prime per class (Ferratica-z5oz).
func (p *residueRamificationParts) classDenominator(r int) *polynomial.PolyOverField {
	if p == nil {
		return nil
	}
	if g, ok := p.groups[r]; ok && g != nil && g.Degree() > 0 {
		return g
	}
	return p.denom
}

// forFactor returns the ramification index of the places whose residues are the roots of the
// given irreducible factor of R(z), or 1 when that cannot be decided.
//
// A factor that divides SEVERAL parts names a residue occurring at places of different
// ramification. No single scalar normalises such a residue, so this reports 1 and the caller
// keeps Trager's original behaviour rather than guessing -- the honest answer, not a silent one:
// the exact-derivative gate then adjudicates the constructed term.
func (p *residueRamificationParts) forFactor(factor *polynomial.PolyOverField) int {
	if p == nil || factor == nil || factor.Degree() <= 0 || len(p.parts) == 0 {
		return 1
	}
	found := 0
	hits := 0
	for r, part := range p.parts {
		if part == nil || part.IsZero() {
			continue
		}
		if _, rem, err := polynomial.PolyDivide(part, factor); err == nil && rem.IsZero() {
			found = r
			hits++
		}
	}
	if hits != 1 || found < 1 {
		return 1
	}
	return found
}

// forValue returns the ramification index of the places carrying the rational residue c.
func (p *residueRamificationParts) forValue(c *big.Rat, field *polynomial.DifferentialField) int {
	if p == nil || c == nil || len(p.parts) == 0 {
		return 1
	}
	found := 0
	hits := 0
	for r, part := range p.parts {
		if part == nil || part.IsZero() {
			continue
		}
		val, err := evalPolyOverFieldAtRat(part, part.Var, c)
		if err != nil || val == nil {
			continue
		}
		if val.IsZero() {
			found = r
			hits++
		}
	}
	if hits != 1 || found < 1 {
		return 1
	}
	return found
}

// computeResiduePolynomialWithRamification is the branch-place-aware residue polynomial
// (Ferratica-42lj). Schultz Section 4.4 eq (4.10):
//
//	Res_x( Norm(b'(x) z - r * sum_i a_i(x) eta_i), Norm(b(x)O^inf + (D_r)^inf) ) = 0
//
// The r is the ramification index of the places the second argument selects, and it is exactly
// what computeResiduePolynomialFromNormInterpolation omits: that function is eq (4.10)
// specialised to r = 1, which is Trager's assumption that branch places contribute no poles
// (Schultz line 108 calls this gap "much more subtle" and defers it to Section 4). When the
// integrand's pole sits ON a branch place the residue read back is short by exactly e_P: on
// y² = x³ with f = 1/x the true residue is 2 (normalise x = t², y = t³, then f dx = 2 dt/t)
// and the r = 1 formula returns 1.
//
// A pole denominator whose primes ramify DIFFERENTLY is handled one index at a time: R(z) is
// built per ramification class and the factors multiplied, so the root set is the union of the
// per-class residue sets and each root carries its own class's factor r. Measured over the
// algebraic suite, 102 of 345 denominators are mixed (91 of shape [1 2], 11 of [1 3]), so this
// is the common case rather than a corner (Ferratica-z5oz). The decomposition is
// returned alongside the product because every construction downstream needs to know which
// class a residue came from.
//
// When every pole prime is unramified this delegates to the original function, so the
// overwhelmingly common case is bit-identical and carries no risk.
func computeResiduePolynomialWithRamification(
	A *AlgebraicFunction,
	denom *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, *polynomial.PolyOverField, *residueRamificationParts, error) {
	// The residue resultant's parametric field PRS must keep PolyMVGCD's cheap bailout
	// (Ferratica-47d15: the AppellF1 rows spent hours in full-budget Brown calls here).
	defer polynomial.BrownFallbackScopeDefault()()
	ext := extensionForResidueWork(A, basis)
	groups := residuePolynomialRamificationGroups(denom, ext)
	if !ramificationGroupsAreNontrivial(groups) {
		DPrime, Rz, err := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, field)
		if err != nil {
			return nil, nil, nil, err
		}
		return DPrime, Rz, &residueRamificationParts{
			parts: map[int]*polynomial.PolyOverField{1: Rz}, denom: denom}, nil
	}

	// eq (4.10) divides by the derivative of the FULL pole denominator b(x); only the
	// elimination target narrows to one ramification class.
	var DPrime *polynomial.PolyOverField
	var err error
	if D != nil {
		DPrime, err = D.DerivPolyOverField(denom)
	} else {
		DPrime, err = denom.Differentiate()
	}
	if err != nil {
		return nil, nil, nil, fmt.Errorf("computeResiduePolynomialWithRamification: derivative failed: %w", err)
	}

	// Deterministic order: the product must not depend on map iteration order, or a different
	// factor ordering would perturb the interpolated coefficients' presentation.
	indices := make([]int, 0, len(groups))
	for r := range groups {
		indices = append(indices, r)
	}
	sort.Ints(indices)

	parts := make(map[int]*polynomial.PolyOverField, len(groups))
	var product *polynomial.PolyOverField
	for _, r := range indices {
		part, perr := residuePolynomialInterpolateCore(A, r, DPrime, groups[r], basis, ext, field)
		if perr != nil {
			return nil, nil, nil, fmt.Errorf("computeResiduePolynomialWithRamification: ramification %d: %w", r, perr)
		}
		if part == nil || part.IsZero() {
			continue
		}
		parts[r] = part
		if product == nil {
			product = part
			continue
		}
		product = product.Mul(part)
	}
	if product == nil {
		DPrime, Rz, ferr := computeResiduePolynomialFromNormInterpolation(A, denom, basis, D, field)
		if ferr != nil {
			return nil, nil, nil, ferr
		}
		return DPrime, Rz, &residueRamificationParts{
			parts: map[int]*polynomial.PolyOverField{1: Rz}, denom: denom}, nil
	}
	if field != nil {
		product, err = reducePolyOverFieldInField(product, field)
		if err != nil {
			return nil, nil, nil, fmt.Errorf("computeResiduePolynomialWithRamification: coefficient-field reduction failed: %w", err)
		}
	}
	product = simplifyPolyOverFieldCoeffs(product)
	return DPrime, product, &residueRamificationParts{parts: parts, groups: groups, denom: denom}, nil
}

// ErrResidueCoefficientsNotConstant marks a Trager residue polynomial R(z) whose coefficients are
// not genuine constants of the coefficient field K.
//
// Source: Trager's thesis Ch.5 §5.2 (printed p.275, `Trager/images/Chapter 5/page_274.png` /
// `page_275.png`): R(Z) = Π(Z·D' − g) over the places above the roots of D is built as a
// resultant so that "R can be computed without extending the coefficient field" — i.e.
// R ∈ K[Z], with K the field of CONSTANTS (Trager's thesis Ch.1, printed p.237: "not dependent
// on x"). When a leftover non-constant generator survives into R(z)'s coefficients — the base
// variable itself, or another tower generator the DiffOperator marks as non-constant (e.g. a
// second radical y1 with D(y1) != 0 left uneliminated) — Trager's setting has already been
// violated upstream, and treating R(z) as though it had constant coefficients (factoring it,
// running Bareiss elimination on it, reading its roots as residues) is unsound: it can hang
// (Bareiss over Q(a,b,x) never terminating) or manufacture a wrong residue.
//
// It deliberately does NOT wrap ErrNonElementaryLogPart / NonElementaryLogPartError: this is a
// DECLINE about an unsupported/violated precondition, not a proof that the integral has no
// elementary antiderivative. The caller must fall back to another route.
//
// The same sentinel marks the hypothesis failing one step earlier, on the pole denominator D that R(z)
// would be built from (poleDenominatorNonConstantVar); no R(z) exists then.
var ErrResidueCoefficientsNotConstant = errors.New("residue polynomial coefficients are not constants")

// ResidueCoefficientsNotConstantError carries which variable was found (Var) and the offending
// polynomial, for diagnostics: PoleDenominator when the hypothesis already failed on the denominator
// D of the integrand, so that R(z) was never computed, and Rz when it failed on R(z) itself. BaseVar is
// set when D is a polynomial in Var while the curve is over BaseVar (differentialPoleDenominator).
type ResidueCoefficientsNotConstantError struct {
	Var             string
	Rz              string
	PoleDenominator string
	BaseVar         string
}

func (e *ResidueCoefficientsNotConstantError) Error() string {
	if e == nil {
		return ErrResidueCoefficientsNotConstant.Error()
	}
	v := strings.TrimSpace(e.Var)
	if v == "" {
		return ErrResidueCoefficientsNotConstant.Error()
	}
	if den := strings.TrimSpace(e.PoleDenominator); den != "" {
		if e.BaseVar != "" {
			return "pole denominator D = " + den + " of the differential is a polynomial in " + v + ", not in the base variable " + e.BaseVar + " of the curve"
		}
		return "pole denominator coefficients are not constants: variable " + v + " appears in a coefficient of D = " + den
	}
	msg := ErrResidueCoefficientsNotConstant.Error() + ": variable " + v + " appears in a coefficient"
	if rz := strings.TrimSpace(e.Rz); rz != "" {
		msg += " of R(z) = " + rz
	}
	return msg
}

func (e *ResidueCoefficientsNotConstantError) Unwrap() error {
	return ErrResidueCoefficientsNotConstant
}

// residuePolynomialNonConstantVar reports the first variable (in a deterministic, sorted order)
// appearing in a coefficient of Rz that is NOT a genuine constant of the coefficient field K —
// either the extension's base variable itself, or any other tower generator the DiffOperator
// marks as non-constant (a present, nonzero VarDeriv entry, e.g. a second radical y1 left
// un-eliminated in the coefficients).
//
// Source: Trager's thesis Ch.5 §5.2 (printed p.275): R(Z) is built "without extending the
// coefficient field", i.e. R ∈ K[Z] with K the constants (Ch.1, printed p.237). A hit here means
// that precondition has already been violated upstream (see ErrResidueCoefficientsNotConstant).
//
// The guard is scoped to the case where "the base variable" is unambiguous: it applies when
// D.VarDeriv[baseVar] is EXACTLY the constant 1 (D(baseVar) = 1, i.e. baseVar genuinely is x),
// and ALSO when baseVar is itself an ALGEBRAIC generator of the field (Ferratica-4lhz4).
// The second case is the half-rewritten tower Q(x)(y1)(y2), y1^2 = x, y2^2 = a*x + b*y1 that the
// polynomial package hands the algebraic integrator with baseVar = y1 for a nested radical such as
// 1/(b*x^(1/2)+a*x)^(1/2): x is algebraic over K(y1), so it can never be a constant of the
// coefficient field, yet D(y1) = 1/(2*y1) != 1 made this guard return early and let x ride along in
// R(z) -- the log part then either declined with a misleading "unsupported" or hung (Bareiss over
// Q(a,b,x)). Trager's setting (Ch.1, printed p.237) has K the constants and the base the variable
// with D = d/dx; a tower generator that is algebraic over K(x) is a non-constant there too.
// Outside both cases — a TRANSCENDENTAL base with another derivative (exp, tan, ...), or D == nil —
// this returns ("", false) and the guard does not apply; field may be nil, which keeps the
// D(baseVar) = 1 scope only.
func residuePolynomialNonConstantVar(Rz *polynomial.PolyOverField, baseVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (string, bool) {
	if Rz == nil || D == nil || baseVar == "" {
		return "", false
	}
	baseDeriv, ok := D.VarDeriv[baseVar]
	if !ok || baseDeriv == nil || !baseDeriv.IsOne() {
		if !baseVarIsAlgebraicGenerator(field, baseVar) {
			return "", false
		}
	}

	for _, v := range coefficientVariables(Rz) {
		if v == baseVar {
			return v, true
		}
		if deriv, ok := D.VarDeriv[v]; ok && deriv != nil && !deriv.IsZero() {
			return v, true
		}
	}
	return "", false
}

// coefficientVariables lists, sorted, every variable that occurs in a coefficient of p.
func coefficientVariables(p *polynomial.PolyOverField) []string {
	if p == nil {
		return nil
	}
	seen := make(map[string]bool)
	collect := func(rf *polynomial.RationalFunc) {
		if rf == nil {
			return
		}
		for _, v := range collectPolyMVVars(rf.Num) {
			seen[v] = true
		}
		for _, v := range collectPolyMVVars(rf.Den) {
			seen[v] = true
		}
	}
	collect(p.Const)
	for t := p.Head; t != nil; t = t.Next {
		collect(t.Coeff)
	}
	names := make([]string, 0, len(seen))
	for v := range seen {
		names = append(names, v)
	}
	sort.Strings(names)
	return names
}

// poleDenominatorNonConstantVar reports a variable that keeps the pole denominator D from being a
// polynomial over the constants (Ferratica-zpoqi; Trager Ch.5 §5.2, printed p.275). Two tests:
//
//   - residuePolynomialNonConstantVar, with its own scope: a base with D(base) = 1 or an algebraic base.
//   - poleVar, the variable D is a polynomial in, occurring inside D's own coefficients. That is
//     malformed for EVERY derivation, so it also covers a monomial base t with D(t) != 1, where the
//     first test stays silent because the lower field may legitimately carry x (Ferratica-tsh66,
//     t = x^n with sqrt(a+b*t) left in the coefficients). The formal degree of D is then not its degree,
//     and the interpolation bound deg(D)·n and the x-resultant are both computed from the formal one.
//
// The name is the first offender in sorted order, not a diagnosis: reducing y1^2 writes x next to y1, so
// x can be reported where the lower radical is the cause. The test is also incomplete over a monomial
// base t: a radical over K(t) left in the coefficients without t itself beside it is not recognized, and
// the resultant is built as before.
func poleDenominatorNonConstantVar(denom *polynomial.PolyOverField, baseVar, poleVar string, D *polynomial.DiffOperator, field *polynomial.DifferentialField) (string, bool) {
	if v, bad := residuePolynomialNonConstantVar(denom, baseVar, D, field); bad {
		return v, true
	}
	if poleVar == "" {
		return "", false
	}
	for _, v := range coefficientVariables(denom) {
		if v == poleVar {
			return v, true
		}
	}
	return "", false
}

// baseVarIsAlgebraicGenerator reports whether v is an algebraic extension generator of field
// (Ferratica-4lhz4); a nil field or an unknown name is false.
func baseVarIsAlgebraicGenerator(field *polynomial.DifferentialField, v string) bool {
	if field == nil {
		return false
	}
	ext := field.GetExtension(v)
	return ext != nil && ext.Type == polynomial.ExtensionAlgebraic
}

// ramificationGroupsAreNontrivial reports whether the ramification split says anything the
// r = 1 computation does not: it is trivial when the denominator could not be analysed at all,
// or when every prime is unramified.
func ramificationGroupsAreNontrivial(groups map[int]*polynomial.PolyOverField) bool {
	if len(groups) == 0 {
		return false
	}
	if len(groups) == 1 {
		if _, unramified := groups[1]; unramified {
			return false
		}
	}
	return true
}

// eq410Numerator returns the numerator of Schultz eq (4.10) at places of ramification r, i.e.
// r*A. Every construction that pairs a residue with the divisor realising it must consume THIS
// element rather than A: R(z)'s roots already carry the factor r, and the emitted coefficient
// z/l is only correct when l is the order of the divisor cut out by the SAME r*A - z*D'
// (Ferratica-tk9j). Handing one side the scaled residue and the other an unscaled
// divisor produces a mismatched pair the exact-derivative gate rejects — on y² = x³ with
// f = 1/x the residue is 2 while an unscaled A - c*D' = 1 - 2 = -1 is a unit, so the residue
// ideal is trivial and no place is found at all.
//
// r comes from the ramification class of the places the residue lives on
// (residueRamificationParts), so r = 1 -- unramified poles, and any residue the split cannot
// attribute to a single class -- returns A unchanged.
func eq410Numerator(A *AlgebraicFunction, r int) *AlgebraicFunction {
	if A == nil || r <= 1 {
		return A
	}
	return A.Scale(polynomial.NewRationalConst(big.NewRat(int64(r), 1)))
}

// scaleResidueVariable returns P(scale*z). If P is the minimal polynomial of the true residue
// rho, the result is (a constant multiple of) the minimal polynomial of rho/scale, which is the
// coefficient an x-only logarithmic argument must carry.
func scaleResidueVariable(P *polynomial.PolyOverField, scale int) *polynomial.PolyOverField {
	if P == nil || scale <= 1 || P.Var == "" {
		return P
	}
	out := polynomial.NewPolyOverFieldZero()
	if P.Const != nil && !P.Const.IsZero() {
		out = out.Add(polynomial.NewPolyOverFieldConst(P.Const))
	}
	pow := big.NewRat(1, 1)
	step := big.NewRat(int64(scale), 1)
	powers := map[int]*big.Rat{0: new(big.Rat).Set(pow)}
	maxExp := P.Degree()
	for e := 1; e <= maxExp; e++ {
		pow = new(big.Rat).Mul(pow, step)
		powers[e] = pow
	}
	for t := P.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		f, ok := powers[t.Exp]
		if !ok {
			return P
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(
			P.Var, t.Coeff.Mul(polynomial.NewRationalConst(f)), t.Exp))
	}
	if out.IsZero() {
		return P
	}
	return out
}

// residuePolynomialInterpolateCore interpolates
//
//	R(z) = Res_x( Norm(rScale*A - z*DPrime), target )
//
// rScale is the ramification index r of the places the target selects. Schultz Section 4.4
// eq (4.10): at a place of ramification r over a root of b(x) the integrand expands as
//
//	omega = sum_i (a_i/b'(x)) eta_i |_P * (r dt/t) + ...
//
// so the residue there is r times what the r = 1 formula returns. Trager assumes branch places
// contribute no poles, which is exactly the r = 1 specialisation, so rScale = 1 reproduces the
// previous behaviour unchanged.
//
// DPrime is the derivative of the FULL pole denominator b, never of the restricted target:
// eq (4.10) divides by b'(x) for the whole denominator.
// maxParametricResidueResultantBits bounds each remainder of the residue-interpolation resultants
// when their coefficients involve symbols (K = Q(params) or algebraic constants): an
// implementation guardrail (CLAUDE.md Sec 7, Ferratica-kj3a), never a verdict. Over
// Q(a..f) the genus-2 descents of RUBI 1.1.2.5 with a nonzero residue at infinity build
// remainders past 90,000 bits and did not finish in 10 minutes; the overrun maps to the
// "undecided" outcome in integrateFromPolynomial. The value is calibrated against the gate (see
// the bead); BL_RESIDUE_BITS_CAP overrides it for calibration runs.
const maxParametricResidueResultantBits = 80000

// maxParametricResidueResultantWork bounds the coefficient-work estimate of each pseudo-division
// step of the same resultants (polynomial.ResultantWithFieldBudgets): the product of the two
// operands' coefficient term counts. Same status as the bit cap, an implementation guardrail
// (CLAUDE.md Sec 7), never a verdict: an overrun is the decline that lets the genus-0 fallbacks
// answer. The bit cap inspects a remainder only after it exists; on
// 1/((d+e*x)^4*(a+c*x^2)^(3/2)) over Q(a,c,d,e) the first pseudo-division (degree 72, 20,200
// coefficient terms, estimate 3.3e7) ran for minutes, while every step of the powers that finish
// stays below 2.1e5 (Ferratica-js2w6). The value is calibrated against the gate and the
// algebraic suite; BL_RESIDUE_WORK_CAP overrides it for calibration runs.
const maxParametricResidueResultantWork = 2_000_000

func parametricResidueResultantWorkCap(a, b *polynomial.PolyOverField) int {
	if !polynomial.PolyOverFieldHasParametricCoefficients(a) && !polynomial.PolyOverFieldHasParametricCoefficients(b) {
		return 0
	}
	if v := os.Getenv("BL_RESIDUE_WORK_CAP"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return maxParametricResidueResultantWork
}

func parametricResidueResultantBitsCap(a, b *polynomial.PolyOverField) int {
	if !polynomial.PolyOverFieldHasParametricCoefficients(a) && !polynomial.PolyOverFieldHasParametricCoefficients(b) {
		return 0
	}
	if v := os.Getenv("BL_RESIDUE_BITS_CAP"); v != "" {
		if n, err := strconv.Atoi(v); err == nil {
			return n
		}
	}
	return maxParametricResidueResultantBits
}

// residueNormNumeratorsOverCommonDenominator returns c·N_k for the node norms
// N_k = Norm(A − k·D'), with ONE polynomial c that is a common multiple of every denominator.
//
// Interpolation needs the values at z = k of one fixed polynomial in z. A RationalFunc is kept in
// lowest terms, so the denominator of N_k is the generic denominator only up to whatever N_k's
// numerator happens to share with it at that node, and up to a rational content
// (newRationalFuncDecided divides numerator and denominator by the gcd of ALL their coefficients).
// Taking Num(N_k) alone therefore scales each node by its own factor. When that factor is free of
// the elimination variable it changes no degree, so the degree-drop correction below cannot see
// it, and the interpolated polynomial is not the resultant of anything.
//
// The failure that exposed it (Bronstein 1990, Prop 2.6, p.136, R(z) over k = Q(x)): θ = log x,
// y² = θ + x², A = (1 − 2θ)·y, D = θ(θ + x²), D' = (2θ + x²)/x + 2xθ. Every node with k ≠ 0
// carries D'² and has denominator x², but at k = 0 the norm is −(1 − 2θ)²(θ + x²) with
// denominator 1, so that node alone lost the factor x² and R(z) came out as
// z²(z − 1)((3x² − 1)z + 2)·(unit) instead of z²(z² − 1)·(unit).
//
// With c fixed, c·N_k is the specialization at z = k of the single polynomial c·Norm(A − z·D'),
// whose resultant against the target differs from Res(Num(Norm(A − z·D')), target) only by the
// z-free factor Res(c/den, target) (the resultant is multiplicative), i.e. by the one global unit
// R(z) is defined up to. A factor of the elimination variable that cancelled at a node is
// restored as well, so that node keeps the generic degree instead of relying on the lc(target)
// correction, which is exact only for a dropped leading coefficient.
//
// When every node has the same denominator (always the case when A and D' have no denominators,
// i.e. Trager's setting over the constants) the numerators are returned unchanged.
func residueNormNumeratorsOverCommonDenominator(norms []*polynomial.RationalFunc) ([]*polynomial.PolyMV, error) {
	out := make([]*polynomial.PolyMV, len(norms))
	var common *polynomial.PolyMV
	uniform := true
	for _, n := range norms {
		if n == nil || n.IsZero() || n.Den == nil {
			continue
		}
		if common == nil {
			common = n.Den
			continue
		}
		if n.Den.Sub(common).IsZero() {
			continue
		}
		uniform = false
		if _, err := polynomial.PolyMVExactDiv(common, n.Den); err == nil {
			continue // already a multiple
		}
		// common ← common·(den/g) with g a common divisor; when g is not known to divide den, the
		// plain product is still a common multiple.
		extra := n.Den
		if g := polynomial.PolyMVGCD(common, n.Den); g != nil && !g.IsZero() {
			if q, err := polynomial.PolyMVExactDiv(n.Den, g); err == nil && q != nil {
				extra = q
			}
		}
		common = common.Mul(extra)
	}
	for k, n := range norms {
		if n == nil || n.IsZero() {
			out[k] = polynomial.NewPolyZero()
			continue
		}
		if uniform || n.Den == nil || n.Den.Sub(common).IsZero() {
			out[k] = n.Num
			continue
		}
		s, err := polynomial.PolyMVExactDiv(common, n.Den)
		if err != nil {
			return nil, fmt.Errorf("node %d: the common multiple of the norm denominators is not divisible by %s: %w", k, n.Den, err)
		}
		out[k] = n.Num.Mul(s)
	}
	return out, nil
}

func residuePolynomialInterpolateCore(
	A *AlgebraicFunction,
	rScale int,
	DPrime *polynomial.PolyOverField,
	target *polynomial.PolyOverField,
	basis *IntegralBasis,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, error) {
	if rScale < 1 {
		rScale = 1
	}
	if rScale != 1 {
		A = A.Scale(polynomial.NewRationalConst(big.NewRat(int64(rScale), 1)))
	}

	bound := target.Degree() * ext.MinimalPoly.Degree()
	points := make(map[*big.Rat]*polynomial.RationalFunc, bound+1)

	dPrimeFunc := NewAlgebraicFunction(DPrime, basis.Extension)

	// First pass: per-node specialized norm numerator and raw resultant, tracking the specialized
	// x-degree. Interpolation needs the values of ONE fixed polynomial
	// R(z) = Res_x(N(x,z), denom); when the x-degree of N(x,k) DROPS below the generic x-degree
	// at a special node (e.g. z=0 collapsing the norm to a constant), the resultant of the
	// specialized polynomial differs from the specialization of the generic resultant by
	// lc(denom)^(genericDeg − deg N_k). Without that correction one inconsistently-scaled node
	// corrupts the interpolated residue polynomial (observed on y³=x²−2 with f=(4/3)/(x²−2):
	// the true R(z) ∝ (16−72z²)³ came out with spurious odd powers because the k=0 node was
	// 64² instead of lc(denom)³·64²).
	type residueNode struct {
		kRat *big.Rat
		res  *polynomial.RationalFunc
		deg  int
	}
	nodes := make([]residueNode, 0, bound+1)
	genericDeg := 0
	norms := make([]*polynomial.RationalFunc, bound+1)
	for k := 0; k <= bound; k++ {
		var valInLoop *AlgebraicFunction
		if k == 0 {
			valInLoop = A
		} else {
			scale := polynomial.NewRationalConst(big.NewRat(int64(-k), 1))
			valInLoop = A.Add(dPrimeFunc.Scale(scale))
		}

		norm, err := valInLoop.Norm()
		if err != nil {
			return nil, fmt.Errorf("residuePolynomialInterpolateCore: norm failed at k=%d: %w", k, err)
		}
		norms[k] = norm
	}
	clearedNums, err := residueNormNumeratorsOverCommonDenominator(norms)
	if err != nil {
		return nil, fmt.Errorf("residuePolynomialInterpolateCore: %w", err)
	}
	for k := 0; k <= bound; k++ {
		kRat := big.NewRat(int64(k), 1)

		normBaseVar := ext.BaseVar
		if normBaseVar == "" {
			normBaseVar = target.Var
		}
		normNum, err := polyMVToPolyOverField(clearedNums[k], normBaseVar)
		if err != nil {
			return nil, err
		}
		if field != nil {
			normNum, err = reducePolyOverFieldInField(normNum, field)
			if err != nil {
				return nil, err
			}
		}

		if normNum == nil || normNum.IsZero() {
			nodes = append(nodes, residueNode{kRat: kRat})
			continue
		}

		res, err := polynomial.ResultantWithFieldBudgets(normNum, target, field, parametricResidueResultantBitsCap(normNum, target), parametricResidueResultantWorkCap(normNum, target))
		if err != nil {
			return nil, fmt.Errorf("residuePolynomialInterpolateCore: resultant failed at k=%d: %w", k, err)
		}
		if res.Degree() > 0 {
			return nil, fmt.Errorf("residuePolynomialInterpolateCore: resultant degree > 0 at k=%d: %v", k, res)
		}

		nd := residueNode{kRat: kRat, deg: normNum.Degree()}
		if nd.deg > genericDeg {
			genericDeg = nd.deg
		}
		if !res.IsZero() && res.Const != nil {
			nd.res = res.Const
		}
		nodes = append(nodes, nd)
	}

	// Second pass: rescale degree-dropped nodes to the generic-degree resultant.
	denomLC := target.LeadingCoeff()
	for _, nd := range nodes {
		if nd.res == nil {
			points[nd.kRat] = polynomial.NewRationalConst(big.NewRat(0, 1))
			continue
		}
		val := nd.res
		drop := genericDeg - nd.deg
		if drop > 0 && denomLC != nil {
			// Specialisation law for a degree-dropping node.
			//
			// Res(N,T) is antisymmetric up to Res(f,g) = (-1)^(deg f * deg g) Res(g,f), so when the
			// x-degree of the specialised norm N_k falls below the generic degree by `drop`, the
			// specialised resultant differs from the specialisation of the generic resultant by
			//
			//	(-1)^(deg(T) * drop) * lc(T)^drop
			//
			// and NOT by lc(T)^drop alone: each unit of degree loss also flips the parity of
			// deg(N)*deg(T). Omitting the sign silently rescales exactly the degree-dropping nodes
			// and interpolates a different polynomial -- the freedom to rescale R(z) is a single
			// GLOBAL unit, never a per-node one.
			//
			// Measured on the GPE6 residue with target q = -x+a-c1 (deg 1, lc = -1): only k=0 drops
			// (its norm loses the z^2*D'^2 term, x-degree 6 -> 5), so it alone was multiplied by -1
			// while k=1,2 were untouched, yielding (L-C)z^2 + 3Cz - C instead of Lz^2 + C, where
			// L = c1^2*B^2, C = 4*c1^3*B, B = (a-c1)^2+1. The raw node values were already exact
			// (ratio 1 to the symbolic resultant at every node); the correction introduced the
			// error. With the sign, (-1)^(1*1)*lc^1 = +1 and the raw values stand.
			//
			// The parity leaves even-degree targets alone, so the y^3 = x^2-2 case that motivated
			// this correction (denom x^2-2, deg 2, drop 3 => (-1)^6 = +1) is unaffected.
			if deg := target.Degree(); (deg*drop)%2 != 0 {
				val = val.Mul(polynomial.NewRationalConst(big.NewRat(-1, 1)))
			}
			for i := 0; i < drop; i++ {
				val = val.Mul(denomLC)
			}
		}
		points[nd.kRat] = val
	}

	Rz, err := polynomial.InterpolatePolyOverFieldRational(points, "z")
	if err != nil {
		return nil, err
	}
	if field != nil {
		Rz, err = reducePolyOverFieldInField(Rz, field)
		if err != nil {
			return nil, fmt.Errorf("residuePolynomialInterpolateCore: coefficient-field reduction failed: %w", err)
		}
	}
	Rz = simplifyPolyOverFieldCoeffs(Rz)
	return Rz, nil
}

// computeResiduePolynomialAtInfinity computes the residue polynomial δ₂(z) arising
// from infinite places. This implements Schultz §4.4 formula 4.11:
//
//	Res_{1/x}( Norm(b/x^deg(b) · z + r · Σ aᵢx^{1+δᵢ}/x^{deg(b)} · ηᵢ/x^{δᵢ}),
//	           Norm((D_r)_∞) ) = 0
//
// The approach: substitute x → 1/t in the integrand and defining polynomial,
// compute the norm and resultant in the local variable t at the origin.
// This captures logarithmic residues at infinity that the finite-place
// computation (eq. 4.10) misses.
//
// Returns nil when the integrand has no poles at infinity (δ₂ = 1).
func computeResiduePolynomialAtInfinity(
	f *AlgebraicFunction,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, error) {
	_ = D
	_ = field
	if f == nil || basis == nil || basis.Extension == nil {
		return nil, nil // No contribution
	}
	ext := basis.Extension

	// Residues are properties of the differential, not of the chosen generator. When y is not
	// integral over K[x] (rational coefficients, e.g. y³ = (x+1)/x²), move to ŷ = d·y, whose
	// monic minimal polynomial is over K[x] (Trager Ch.2, printed p.246): the monic
	// reciprocal model below requires it, and without it this routine used to report "no
	// residues at infinity" for differentials that have them.
	if ext2, invScale, changed, gerr := integralGeneratorModel(ext); gerr != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: integral generator: %w", gerr)
	} else if changed {
		mapped := func(a *AlgebraicFunction) *AlgebraicFunction {
			return NewAlgebraicFunction(scalePolyVar(a.Rep, invScale), ext2)
		}
		basis2 := &IntegralBasis{
			Extension:           ext2,
			Degree:              basis.Degree,
			Discriminant:        basis.Discriminant,
			InfinityOrders:      basis.InfinityOrders,
			InfinityAdjustments: basis.InfinityAdjustments,
		}
		for _, w := range basis.Elements {
			basis2.Elements = append(basis2.Elements, mapped(w))
		}
		return computeResiduePolynomialAtInfinity(mapped(f), basis2, D, field)
	}

	// Build the reciprocal extension: substitute x → 1/t in the minimal polynomial.
	recExt, err := reciprocalExtension(ext)
	if err != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: reciprocal extension failed: %w", err)
	}

	// Exact residue sanity-check at t=0 in the reciprocal model.
	// This suppresses false positives when symbolic construction produces a
	// non-trivial polynomial but all actual infinity residues vanish.
	recDiff, recErr := transformDifferentialToReciprocal(f, ext.BaseVar, recExt.BaseVar, recExt)
	// The plain reciprocal model is usually not integral at t = 0 (t³y² = t²+1 for y² = x³+x:
	// y has a pole there), and the Puiseux expansion of such a model yields no branches or
	// uncertifiable ones. Expand in its integral generator Y = d(t)·y instead (Trager Ch.2,
	// printed p.246), mapping the differential with it; residues do not depend on the
	// generator.
	if recErr == nil {
		if recExt2, invScale, changed, gerr := integralGeneratorModel(recExt); gerr == nil && changed {
			recExt = recExt2
			recDiff = NewAlgebraicFunction(scalePolyVar(recDiff.Rep, invScale), recExt2)
		}
	}
	if recErr == nil {
		zero := polynomial.NewRationalZero()
		// The suppression below concludes "no residue at infinity" from the places it can
		// see. On a PARTIAL set that conclusion is unfounded: the missing place may be exactly
		// the one carrying the residue, and suppressing here would drop a genuine logarithmic
		// term. Only a certified complete place set licenses it (Ferratica-q4zy,
		// 0y53q.7); a place without a rational branch (residue degree > 1) has no computable
		// residue below and so leaves the question undecided.
		if places0, perr := ComputePuiseuxPlacesAbove(recExt, zero); perr == nil && places0 != nil &&
			len(places0.Places) > 0 && places0.IsComplete() {
			hasNonZeroResidue := false
			undecided := false
			for _, p := range places0.Places {
				if p == nil {
					undecided = true
					continue
				}
				res, rerr := computePuiseuxResidue(recDiff, p, nil)
				if rerr != nil || res == nil {
					// A residue that could not be computed is not a zero residue; only a
					// complete set of COMPUTED zeros licenses the "no residue" shortcut.
					undecided = true
					continue
				}
				if res.IsZero() {
					continue
				}
				hasNonZeroResidue = true
				break
			}
			if !hasNonZeroResidue && !undecided {
				return nil, nil
			}
		}
	}

	// Precondition of the Eq. (4.11) sampling below (Trager Ch.5 Thm 5.1, printed p.274, and
	// Schultz Eq. 4.11 alike): residues are VALUES only where f dx has at most simple poles, so
	// at every place over ∞ x·f must be finite. The Puiseux check above reads residues off
	// Laurent coefficients and is valid at any pole order; this one is not. With a
	// higher-order pole (e.g. the Hermite remainder of ∫(2+5/x)^(-5/2) dx, which tends to
	// sqrt(2)/8) the samples are leading Laurent coefficients, interpolated to a constant, and
	// the answer "no residues at infinity" was false. The characteristic polynomial of x·f has
	// coefficients of order >= 0 at ∞ iff the power traces Tr((x·f)^k), k = 1..n, do.
	if finite, ferr := finiteAtAllPlacesOverInfinity(f.Scale(polynomial.NewRationalFunc(
		polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))), ext); ferr != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: %w", ferr)
	} else if !finite {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: f·dx has a pole of order > 1 at a place over x = ∞ and the Puiseux residues there could not all be computed; the Eq. 4.11 samples are not residues at such poles (Thm 5.1 precondition)")
	}

	coords, err := getCoordinates(f, basis, polynomial.NoOpTracer{})
	if err != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: coordinates failed: %w", err)
	}
	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if c != nil && c.Den != nil && !c.Den.IsOne() {
			d, derr := polyMVToPolyOverField(c.Den, ext.BaseVar)
			if derr == nil {
				denoms = append(denoms, d)
			}
		}
	}
	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}
	d := denomPoly.Degree()
	denomRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(denomPoly)
	if err != nil || denomRF == nil {
		denomRF = polynomial.NewRationalOne()
	}

	// Eq. (4.11) local model: residues at infinity are extracted from
	// x*f + z*(b/x^deg(b)) after reciprocal substitution x=1/t and
	// constant-term extraction at t=0.
	xRF := polynomial.NewRationalFunc(
		polynomial.NewPolyVar(ext.BaseVar),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	xf := f.Scale(xRF)
	xPow := baseVarPowerRational(ext.BaseVar, d)
	bOverXD := denomRF.Div(xPow).Simplify()
	// Schultz's eq. (4.11) term is (b/x^deg b)·z + r·Σ aᵢx^{1+δᵢ}/x^{deg b}·ηᵢ/x^{δᵢ} with
	// f = Σ (aᵢ/b)·ηᵢ, i.e. (b/x^deg b)·(z + r·x·f): its roots are -r·(x·f)(P). The sample below
	// pairs x·f with b/x^d alone, so its roots are -(x·f)(P)/lc(b); dividing b/x^d by its value
	// lc(b) at infinity restores the residues (Ferratica-tyluj: on y³ = x³+1 the
	// denominator 2x³ - 3x² + 3x of dlog(y+x-1) reported residue -1/2 instead of -1 at ∞).
	if lcB := denomPoly.LeadingCoeff(); lcB != nil && !lcB.IsZero() && !lcB.IsOne() {
		bOverXD = bOverXD.Div(lcB).Simplify()
	}

	// Evaluate Schultz Eq. (4.11) in the reciprocal local coordinate by sampling z = k.
	//
	// Two things have to be uniform across the samples or the interpolation is meaningless.
	//
	// (1) THE CLEARING FACTOR. Reciprocal substitution is a ring homomorphism, so the sample
	//     family is rec(x·f) + k·rec(b/x^d) with both pieces k-independent. Clearing each sample
	//     with its OWN coefficient-denominator LCM lets a k where the coefficients happen to
	//     cancel be scaled differently from its neighbours. One shared factor, taken from the two
	//     k-independent pieces, keeps Norm(sample_k) = λ^n·R(k) with λ the same for every k — and
	//     a constant scale on R does not move its roots, which are the residues we are after.
	//
	// (2) THE t-POWER STRIPPED FROM THE NORM. The resultant-style norm of the cleared sample
	//     carries a fixed t^s factor (λ^n together with lc(minimal polynomial)^{deg_y}); s is
	//     structural, hence identical for every k. Stripping each sample's OWN t-order instead
	//     destroys the samples where R(k) legitimately VANISHES: their norm has order s+1 or more,
	//     and dividing that away reports the next Laurent coefficient in place of the zero. On
	//     ∫(1-x³)^(1/3)/(1-x+x²)dx that turned the correct R_∞ = z³−1 (residues 1, ω, ω² at the
	//     three places over x=∞) into −2z³+15z²−18z−1: the k=1 sample is R(1)=0, and the old code
	//     reported −6 for it while every other sample was right.
	//
	//     s is recovered as the MINIMUM order over the samples, which is exact: R has degree at
	//     most deg, so at most deg of the deg+1 samples can vanish and at least one attains the
	//     structural order.
	// The norms below must be taken in a MONIC model of the curve at t = 0. The plain
	// reciprocal substitution leaves a leading coefficient of t^{mn} in y, and Norm assumes
	// monic, so it would evaluate against a different algebraic relation entirely.
	monicExt, scale, mok := monicReciprocalExtension(ext)
	if !mok || monicExt == nil {
		// Not computed is not "no residues": the caller would read an empty answer as
		// "no logarithmic part" and could report a false non-elementary verdict.
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: no monic polynomial reciprocal model for %v", ext.MinimalPoly)
	}
	deg := monicExt.MinimalPoly.Degree()
	if deg <= 0 {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: degenerate reciprocal model %v", monicExt.MinimalPoly)
	}

	recXF, err := mapToMonicReciprocal(xf, ext.BaseVar, monicExt, scale)
	if err != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: reciprocal image of x*f failed: %w", err)
	}
	recB, err := mapToMonicReciprocal(
		NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(bOverXD), ext),
		ext.BaseVar, monicExt, scale)
	if err != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: reciprocal image of b/x^d failed: %w", err)
	}

	clearRF := polynomial.NewRationalOne()
	lcmXF, err1 := polyOverFieldCoefficientDenominatorLCM(recXF.Rep, monicExt.BaseVar)
	lcmB, err2 := polyOverFieldCoefficientDenominatorLCM(recB.Rep, monicExt.BaseVar)
	if err1 == nil && err2 == nil {
		var lcmList []*polynomial.PolyOverField
		if lcmXF != nil {
			lcmList = append(lcmList, lcmXF)
		}
		if lcmB != nil {
			lcmList = append(lcmList, lcmB)
		}
		if shared, _ := polynomial.PolyLCMList(lcmList); shared != nil {
			if sharedRF, cerr := polynomial.PolyOverFieldToRationalFuncMultivariate(shared); cerr == nil && sharedRF != nil {
				clearRF = sharedRF
			}
		}
	}

	norms := make([]*polynomial.RationalFunc, deg+1)
	orders := make([]int, deg+1)
	minOrder := 0
	zeroRF := polynomial.NewRationalZero()
	for k := 0; k <= deg; k++ {
		kRF := polynomial.NewRationalConst(big.NewRat(int64(k), 1))
		combo := recXF.Rep.Add(scalePolyOverFieldCoefficients(recB.Rep, kRF))
		cleared := scalePolyOverFieldCoefficients(combo, clearRF)

		norm, nerr := NewAlgebraicFunction(cleared, monicExt).Norm()
		if nerr != nil {
			return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: norm failed at k=%d: %w", k, nerr)
		}
		norms[k] = norm
		if norm == nil || norm.IsZero() {
			orders[k] = math.MaxInt / 2 // identically zero: never the structural minimum
			continue
		}
		orders[k] = polyMVOrderAtInVar(norm.Num, monicExt.BaseVar, zeroRF) -
			polyMVOrderAtInVar(norm.Den, monicExt.BaseVar, zeroRF)
		if k == 0 || orders[k] < minOrder {
			minOrder = orders[k]
		}
	}

	points := make(map[*big.Rat]*polynomial.RationalFunc, deg+1)
	for k := 0; k <= deg; k++ {
		kRat := big.NewRat(int64(k), 1)
		if norms[k] == nil || norms[k].IsZero() || orders[k] > minOrder {
			// R(k) genuinely vanishes: the norm carries more than the structural t-power.
			points[kRat] = polynomial.NewRationalZero()
			continue
		}
		c0, ok := normalizedConstantTermAtVarZero(norms[k], monicExt.BaseVar)
		if !ok {
			// Substituting zero for a sample we could not evaluate would interpolate a
			// residue polynomial that reports NO residues at infinity for a differential
			// that has them, and the caller reads an empty log part as "non-elementary".
			// Decline instead; an honest error routes to a decline, not to a false verdict.
			return nil, fmt.Errorf(
				"computeResiduePolynomialAtInfinity: could not evaluate the Eq. (4.11) sample at z=%d exactly (norm=%v)",
				k, norms[k])
		}
		points[kRat] = c0
	}

	Rz, err := polynomial.InterpolatePolyOverFieldRational(points, "z")
	if err != nil {
		return nil, fmt.Errorf("computeResiduePolynomialAtInfinity: interpolation failed: %w", err)
	}
	Rz = simplifyPolyOverFieldCoeffs(Rz)
	if Rz == nil || Rz.IsZero() || Rz.Degree() == 0 {
		return nil, nil
	}
	return Rz, nil
}

// finiteAtAllPlacesOverInfinity reports whether g has no pole at any place over x = ∞: the
// coefficients of its characteristic polynomial, equivalently (characteristic 0, Newton's
// identities) the power traces Tr(g^k) for k = 1..n, have numerator degree <= denominator
// degree in the base variable.
func finiteAtAllPlacesOverInfinity(g *AlgebraicFunction, ext *AlgebraicExtension) (bool, error) {
	if g == nil || g.Rep == nil || g.Rep.IsZero() {
		return true, nil
	}
	n := ext.MinimalPoly.Degree()
	sums, err := NewtonSums(ext.MinimalPoly, 2*n)
	if err != nil {
		return false, err
	}
	pow := g
	for k := 1; k <= n; k++ {
		if k > 1 {
			pow = pow.Mul(g)
		}
		tr, err := traceWithSums(pow, sums, n)
		if err != nil {
			return false, err
		}
		if tr == nil || tr.IsZero() {
			continue
		}
		num, err := polyMVToPolyOverField(tr.Num, ext.BaseVar)
		if err != nil {
			return false, err
		}
		den, err := polyMVToPolyOverField(tr.Den, ext.BaseVar)
		if err != nil {
			return false, err
		}
		if num.Degree() > den.Degree() {
			return false, nil
		}
	}
	return true, nil
}

// normalizedConstantTermAtVarZero returns the value at varName = 0 of r, after numerator and
// denominator have each been divided by their exact order in varName.
//
// The value is returned as an element of the COEFFICIENT FIELD, not as a rational number. The
// Eq. (4.11) samples of a curve carrying a symbolic parameter are polynomials in that parameter
// (Norm(...) = -t²a² + 1 for y² = a²-x²), so narrowing to *big.Rat made every such sample
// inextractable -- and the caller then recorded the unknown value as ZERO, interpolating
// R_inf(z) = 0 and losing the residues entirely.
//
// ok=false means the value could not be established exactly. Callers must NOT read that as the
// value zero.
func normalizedConstantTermAtVarZero(r *polynomial.RationalFunc, varName string) (*polynomial.RationalFunc, bool) {
	if r == nil || r.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	zero := polynomial.NewRationalZero()

	numPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Num, varName)
	if err != nil {
		return nil, false
	}
	denPOF, err := polynomial.PolyMVToPolyOverFieldByVar(r.Den, varName)
	if err != nil {
		return nil, false
	}

	ordNum := polyMVOrderAtInVar(r.Num, varName, zero)
	ordDen := polyMVOrderAtInVar(r.Den, varName, zero)

	numNorm, ok := dividePolyOverFieldByVarPower(numPOF, varName, ordNum)
	if !ok {
		return nil, false
	}
	denNorm, ok := dividePolyOverFieldByVarPower(denPOF, varName, ordDen)
	if !ok {
		return nil, false
	}

	// PolyOverField is univariate in varName with coefficients in the coefficient field, so
	// the value at varName = 0 is exactly its degree-0 coefficient.
	numVal := polyOverFieldValueAtVarZero(numNorm)
	denVal := polyOverFieldValueAtVarZero(denNorm)
	if denVal == nil || denVal.IsZero() {
		return nil, false
	}
	return numVal.Div(denVal), true
}

// polyOverFieldValueAtVarZero returns p evaluated at p.Var = 0, i.e. its degree-0 coefficient.
// Const is the designated degree-0 slot, but an explicit Exp == 0 term is accepted too so the
// result does not depend on which of the two a producer happened to use.
func polyOverFieldValueAtVarZero(p *polynomial.PolyOverField) *polynomial.RationalFunc {
	if p == nil {
		return polynomial.NewRationalZero()
	}
	val := polynomial.NewRationalZero()
	if p.Const != nil {
		val = val.Add(p.Const)
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Exp == 0 && t.Coeff != nil {
			val = val.Add(t.Coeff)
		}
	}
	return val
}

func dividePolyOverFieldByVarPower(p *polynomial.PolyOverField, varName string, k int) (*polynomial.PolyOverField, bool) {
	if p == nil {
		return nil, false
	}
	if k <= 0 {
		return p, true
	}
	divisor := polynomial.NewPolyOverFieldMonomial(varName, polynomial.NewRationalOne(), k)
	q, rem, err := polynomial.PolyDivide(p, divisor)
	if err != nil || rem == nil || !rem.IsZero() {
		return nil, false
	}
	return q, true
}

func combineResidueLogTerm(f *AlgebraicFunction, logTerms []LogTerm, basis *IntegralBasis, D *polynomial.DiffOperator) (LogTerm, bool, error) {
	if f == nil || basis == nil || basis.Extension == nil {
		return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: missing inputs")
	}
	if len(logTerms) == 0 {
		return LogTerm{}, false, nil
	}

	var roots []*big.Rat
	for _, lt := range logTerms {
		if lt.IsAlgebraic() || lt.Coeff == nil || !lt.Coeff.IsConstant() {
			return LogTerm{}, false, nil
		}
		if lt.Coeff.Num == nil || lt.Coeff.Num.Const == nil || lt.Coeff.Den == nil || lt.Coeff.Den.Const == nil {
			return LogTerm{}, false, nil
		}
		if lt.Coeff.Num.Const.Sign() == 0 {
			continue
		}
		roots = append(roots, new(big.Rat).Quo(lt.Coeff.Num.Const, lt.Coeff.Den.Const))
	}
	if len(roots) == 0 {
		return LogTerm{}, false, nil
	}

	coords, err := getCoordinates(f, basis, polynomial.NoOpTracer{})
	if err != nil {
		return LogTerm{}, false, err
	}

	var denoms []*polynomial.PolyOverField
	for _, c := range coords {
		if !c.Den.IsOne() {
			d, err := polyMVToPolyOverField(c.Den, basis.Extension.BaseVar)
			if err != nil {
				return LogTerm{}, false, err
			}
			denoms = append(denoms, d)
		}
	}

	denomPoly, _ := polynomial.PolyLCMList(denoms)
	if denomPoly == nil {
		denomPoly = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	usedDerivDenom := false
	if denomPoly.Degree() == 0 {
		derivDenom, err := differentialPoleDenominator(basis.Extension, D)
		if err != nil {
			return LogTerm{}, false, nil // not combined; the log part has declined such an input already
		}
		if derivDenom != nil {
			denomPoly = derivDenom
			usedDerivDenom = true
		}
	}

	var A *AlgebraicFunction
	if usedDerivDenom {
		A = f
	} else {
		dMV := polyOverFieldToPolyMV(denomPoly)
		dRat := polynomial.NewRationalFunc(dMV, polynomial.NewPolyConst(big.NewRat(1, 1)))
		A = f.Scale(dRat)
	}
	// A stays unscaled: residueDivisorByRamification applies eq (4.10)'s factor per class.

	var DPrime *polynomial.PolyOverField
	if D != nil {
		DPrime, err = D.DerivPolyOverField(denomPoly)
	} else {
		DPrime, err = denomPoly.Differentiate()
	}
	if err != nil {
		return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: derivative failed: %w", err)
	}

	lcm := big.NewInt(1)
	for _, r := range roots {
		if r == nil {
			continue
		}
		den := r.Denom()
		if den == nil || den.Sign() == 0 {
			return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: invalid residue denominator")
		}
		g := new(big.Int).GCD(nil, nil, lcm, den)
		tmp := new(big.Int).Div(new(big.Int).Mul(lcm, den), g)
		lcm = tmp.Abs(tmp)
	}
	if lcm.Sign() == 0 {
		return LogTerm{}, false, nil
	}
	if !lcm.IsInt64() {
		return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: residue denominator too large")
	}

	combined := NewDivisor(basis.Extension)
	for _, r := range roots {
		if r == nil {
			continue
		}
		weightRat := new(big.Rat).Mul(r, new(big.Rat).SetInt(lcm))
		if weightRat.Denom().Cmp(big.NewInt(1)) != 0 {
			return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: non-integer weight for residue %v", r)
		}
		if !weightRat.Num().IsInt64() {
			return LogTerm{}, false, fmt.Errorf("combineResidueLogTerm: residue weight too large")
		}
		weight := int(weightRat.Num().Int64())
		if weight == 0 {
			continue
		}

		cRat := polynomial.NewRationalConst(r)
		var div *Divisor
		if D != nil {
			div, err = residueDivisorByRamification(A, DPrime, denomPoly, basis, cRat, D)
			if errors.Is(err, ErrResidueDivisorUndecided) {
				// The exact construction could not decide every residue place; retrying with the
				// norm-only construction would hand back a guess (Ferratica-0y53q.6/.7).
				return LogTerm{}, false, nil
			}
			if err != nil {
				div = nil
			}
		}
		if div == nil {
			div, err = residueDivisorByRamification(A, DPrime, denomPoly, basis, cRat, nil)
			if err != nil {
				return LogTerm{}, false, err
			}
		}
		if div == nil || div.IsZero() {
			continue
		}
		for pl, n := range div.Coeffs {
			combined.AddPlace(pl, n*weight)
		}
	}

	if combined.IsZero() {
		return LogTerm{}, false, nil
	}

	gen, ok, err := principalDivisorGenerator(basis, combined)
	if err != nil || !ok || gen == nil {
		return LogTerm{}, false, err
	}

	coeff := polynomial.NewRationalConst(new(big.Rat).Inv(new(big.Rat).SetInt(lcm)))
	return LogTerm{
		Coeff:    coeff,
		Argument: gen,
	}, true, nil
}

func simplifyPolyOverFieldCoeffs(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() {
		return p
	}
	res := &polynomial.PolyOverField{
		Var:   p.Var,
		Const: polynomial.NewRationalZero(),
	}
	if p.Const != nil {
		res.Const = p.Const.Simplify()
	}
	for t := p.Head; t != nil; t = t.Next {
		coeff := t.Coeff
		if coeff != nil {
			coeff = coeff.Simplify()
		}
		term := polynomial.NewPolyOverFieldMonomial(p.Var, coeff, t.Exp)
		res = res.Add(term)
	}
	return res
}

// factorIsSoleNonzeroResidueOrbit reports whether the given irreducible factor of the
// residue polynomial R(z) is its only source of NONZERO residues: every other irreducible
// factor in the (squarefree, deduplicated) factor list is a scalar multiple of z, whose
// sole root 0 contributes no logarithmic term. Under this condition a log term built for
// the factor is the COMPLETE logarithmic part, so it can be verified standalone. This
// generalizes the earlier "factor spans R(z)" gate (factor.Degree() == Rz.Degree()), which
// missed orbits repeated across conjugate places (multiplicity in R(z)) alongside a plain
// z factor.
func factorIsSoleNonzeroResidueOrbit(factor *polynomial.PolyOverField, factors []*polynomial.PolyOverField) bool {
	if factor == nil {
		return false
	}
	for _, g := range factors {
		if g == nil || g == factor {
			continue
		}
		// A degree-1 factor a·z + b has only the root 0 exactly when b = 0.
		if g.Degree() != 1 {
			return false
		}
		if g.Const != nil && !g.Const.IsZero() {
			return false
		}
	}
	return true
}

func factorResiduePolynomial(
	p *polynomial.PolyOverField,
	fields ...*polynomial.DifferentialField,
) ([]*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		return nil, nil
	}
	var field *polynomial.DifferentialField
	if len(fields) > 0 {
		field = fields[0]
	}

	// Split off the monomial factor z^m before the square-free work (Ferratica-sdix).
	// Trager's R(z) routinely carries a large power of z: every place where the integrand has
	// residue 0 contributes a root at the origin, and a zero residue carries no logarithm --
	// which is why nonzeroResidueOrbitsOverK discards the bare z factor downstream. For
	//   int((1-x^2)/((1+2*a*x+x^2)*sqrt(1+2*a*x+2*b*x^2+2*a*x^3+x^4)), x)
	// over K = Q(a, b), R(z) has degree 12 but only its z^8, z^10 and z^12 terms are nonzero,
	// so it is z^8 times a quartic, while its coefficients run to 130 monomials in (a, b) and
	// 4746 bits. Handing all 12 degrees to Squarefree meant a degree-12/11 subresultant PRS
	// over those coefficients; splitting first leaves a degree-4 problem whose content strips
	// to a 15-bit primitive part, and the genuine residue orbit falls straight out of it.
	//
	// This is an exact identity, not an approximation: writing R = z^m * S with S(0) != 0,
	// gcd(z, S) = 1, so the irreducible factors of R are exactly z together with those of S,
	// and the square-free decompositions of the two parts are independent. m is read off the
	// lowest nonzero exponent, so finding it costs a walk of the term list and no arithmetic
	// on the coefficients -- which is the point, since those coefficients are the expensive
	// part. The z factor is re-attached below, so the returned list is unchanged.
	residueVar := p.Var
	stripped, monomialPower := splitResidueMonomialFactor(p)
	if monomialPower > 0 {
		p = stripped
	}

	sqFactors, err := polynomial.Squarefree(p)
	if err != nil {
		return nil, err
	}

	var factored []*polynomial.PolyOverField
	for i := 1; i < len(sqFactors); i++ {
		factor := sqFactors[i]
		if factor == nil || factor.Degree() < 1 {
			continue
		}
		var subFactors []*polynomial.PolyOverField
		if field != nil && field.HasAlgebraicConstants() &&
			field.ConstField != nil && len(field.ConstField.AlgebraicConstants) == 1 {
			// Take the monic associate over K FIRST. A residue orbit is determined by its
			// ROOTS -- Trager Ch.5 printed p.275-276: R(Z) = prod(Z*D' - g), "the roots of R
			// are the residues of f dx divided by the branch orders", and the object the rest
			// of the algorithm consumes is the splitting field of R and the Q-basis of those
			// roots. Multiplying a factor by a unit of K changes neither. So the canonical
			// representative of an orbit is its monic associate, and leaving a K-valued
			// leading coefficient attached is a representation defect, not extra information.
			//
			// This step used to happen only by accident. polynomial.Squarefree runs each
			// factor produced inside Yun's loop through normalizeGCDForExactDivision, which
			// monicizes, but appends the LEFTOVER cofactor S* unnormalized (squarefree.go,
			// "The last factor is the remaining S_star"). Whenever the genuine orbit comes
			// out of the gcd loop the input here is already monic and this is a no-op;
			// whenever it comes out as the leftover it is not, and everything below inherits
			// the leading coefficient. For the Welz parametric case
			//   int((-a+x-sqrt(1+a^2))/((-a+x+sqrt(1+a^2))*sqrt((-a+x)*(1+x^2))), x)
			// over K = Q(a)[c1]/(c1^2-a^2-1) that is the difference between the orbit
			//   z^2 + 2*a + 2*c1
			// and its associate
			//   (-8*a^4+8*c1*a^3-8*a^2+4*c1*a-1)*z^2 + 8*a^3-8*c1*a^2+6*a-2*c1,
			// and the second one carries that degree-4 coefficient through
			// constructAlgebraicLogTerm into the Bareiss dlog solve, which then does not
			// finish: 6.3s becomes an unbounded grind. Normalizing here makes the orbit
			// independent of which branch of Squarefree happened to produce it.
			if monic, merr := monicAssociateOverK(factor); merr == nil && monic != nil && !monic.IsZero() {
				factor = monic
			}
			// Monic normalization divides through by the leading coefficient, which for a
			// K-valued leading coefficient leaves each remaining coefficient as a formal
			// quotient a(alpha)/b(alpha) rather than a power-basis element of K. Trager
			// Ch.5 printed p.276 requires the opposite representation -- a basis chosen so
			// that "all the coefficients will be polynomials" in the generators of K.
			// FactorOverNumberField cannot split a polynomial in the quotient form: for the
			// Welz residue polynomial the sole orbit came back as an unsplit
			//   z^6 + (3650401*c1 + 6322680)/(8070287778015840*c1 + 13978148463225576)
			// whereas canonicalizing first gives z^6 + (1351/1417176)*c1 - 65/39366, which
			// then splits correctly into z^2 + (7/162)*c1 - 2/27 and its degree-4 cofactor.
			if canon, cerr := polynomial.CanonicalizePolyOverFieldInConstantField(factor, field); cerr == nil && canon != nil && !canon.IsZero() {
				factor = canon
			}
			ac := field.ConstField.AlgebraicConstants[0]
			if ac != nil && ac.MinimalPoly != nil && ac.MinimalPoly.Var != "" {
				minPoly, convErr := polynomial.PolyMVToPolyOverFieldByVar(ac.MinimalPoly, ac.MinimalPoly.Var)
				if convErr == nil {
					subFactors, err = polynomial.FactorOverNumberField(
						factor,
						minPoly,
						ac.MinimalPoly.Var,
						factor.Var,
					)
				} else {
					err = convErr
				}
			}
		}
		if len(subFactors) == 0 && err == nil {
			factor = residueFactorParameterPrimitivePart(factor)
			subFactors, err = polynomial.FactorUnivariateQ(factor)
		}
		if err != nil || len(subFactors) == 0 {
			subFactors = []*polynomial.PolyOverField{factor}
		}
		for _, sub := range subFactors {
			if sub == nil || sub.Degree() < 1 {
				continue
			}
			factored = append(factored, sub)
		}
	}
	if monomialPower > 0 && residueVar != "" {
		// z is an irreducible factor of R, and it belongs in this list exactly once however
		// large m is -- the list is of DISTINCT irreducible factors, which is what every
		// consumer reads it as (they filter on "degree 1 with zero constant term" to drop the
		// zero residues). It is appended in its monic form for the same reason the orbits
		// above are monicized: a bare z and a scaled c*z are the same factor, and the unsplit
		// Squarefree path happened to hand back whichever associate fell out of Yun's leftover
		// branch.
		factored = append(factored, polynomial.NewPolyOverFieldVar(residueVar))
	}
	return factored, nil
}

// residueFactorParameterPrimitivePart divides a residue factor whose coefficients are polynomials
// in the parameters by their content, the gcd of those coefficients (Ferratica-6kmsn).
//
// THEOREM. A residue orbit is determined by its roots: Trager Ch.5 (printed p.276) takes K to be
// the field generated by the coefficients of R and reads off R only its roots and their splitting
// field. The content c is a nonzero element of K, so p and p/c have the same roots, and p/c is the
// primitive part of Brown 1971 Algorithm C, steps (1)-(2) (GCD2.2/Brown1971.pdf, p.483).
//
// WHY. R(z) comes out of the norm interpolation with a large common factor in its coefficients.
// For (f+g*x)*(a+b*arcsin(c*x))/(d+e*x)^4 over Q(a, ..., g) the orbit was lc*z^2 + p0 with 99 and
// 304 terms sharing a power of c^2*d^2 - e^2 that PolyMVGCD's PRS path gives up on and Brown's
// fallback declines at its default budget. Every quotient downstream (the monic orbit z^2 + p0/lc,
// the tangent line, the norm m + p*L^2, the log derivative T/Norm) then kept that factor in both
// numerator and denominator, and the row ran for more than seven minutes. Its true square residue
// p0/lc has 42 and 23 terms. The content is computed once per factor under BrownFallbackScope,
// where Brown's Algorithm M has its full budget, as for the Hermite reductions: a few decisive
// gcds. Each division is checked exactly, and on any failure the factor is returned unchanged, so
// this is a choice of representative and never a verdict.
//
// Only factors of degree >= 2 with at least one non-constant coefficient and constant
// coefficient denominators are touched. Factors over Q keep their representative, because the
// Q-only completion paths read their leading coefficients (quadraticTangentBranchArgument).
func residueFactorParameterPrimitivePart(p *polynomial.PolyOverField) *polynomial.PolyOverField {
	if p == nil || p.IsZero() || p.Var == "" || p.Degree() < 2 {
		return p
	}
	type coeffAt struct {
		exp int
		rf  *polynomial.RationalFunc
	}
	var coeffs []coeffAt
	if p.Const != nil && !p.Const.IsZero() {
		coeffs = append(coeffs, coeffAt{0, p.Const})
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() {
			coeffs = append(coeffs, coeffAt{t.Exp, t.Coeff})
		}
	}
	parametric := false
	for _, c := range coeffs {
		if c.rf.Num == nil || c.rf.Den == nil || !c.rf.Den.IsConstant() {
			return p
		}
		if !c.rf.Num.IsConstant() {
			parametric = true
		}
	}
	if !parametric || len(coeffs) < 2 {
		return p
	}
	defer polynomial.BrownFallbackScope()()
	content := coeffs[0].rf.Num
	for _, c := range coeffs[1:] {
		content = polynomial.PolyMVGCD(content, c.rf.Num)
		if content == nil || content.IsZero() || content.IsConstant() {
			return p
		}
	}
	out := polynomial.NewPolyOverFieldZero()
	for _, c := range coeffs {
		q, err := polynomial.PolyMVExactDiv(c.rf.Num, content)
		if err != nil || q == nil || q.IsZero() {
			return p
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial(p.Var, polynomial.NewRationalFunc(q, c.rf.Den), c.exp))
	}
	if out.Degree() != p.Degree() {
		return p
	}
	return out
}

// monicAssociateOverK returns p divided by its leading coefficient, the canonical
// representative of the K-associate class of a residue orbit. K is a field, so a nonzero
// leading coefficient is invertible and the quotient is exact; the roots -- the only thing
// Trager's construction reads off an orbit (Ch.5 printed p.275-276) -- are unchanged.
//
// The caller is expected to follow this with CanonicalizePolyOverFieldInConstantField, since
// dividing by a K-valued leading coefficient leaves the remaining coefficients as formal
// quotients rather than power-basis elements.
func monicAssociateOverK(p *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return p, nil
	}
	lc := p.LeadingCoeff()
	if lc == nil || lc.IsZero() || lc.IsOne() {
		return p, nil
	}
	return p.DivByCoeff(lc)
}

// splitResidueMonomialFactor writes p = z^m * s with s(0) != 0, returning s and m. m is the
// lowest exponent carrying a nonzero coefficient, so this costs a walk of the term list and no
// coefficient arithmetic. A zero, constant, or nonzero-at-the-origin p is returned unchanged
// with m = 0.
func splitResidueMonomialFactor(p *polynomial.PolyOverField) (*polynomial.PolyOverField, int) {
	if p == nil || p.IsZero() || p.Var == "" || p.Degree() < 1 {
		return p, 0
	}
	if p.Const != nil && !p.Const.IsZero() {
		return p, 0
	}
	lowest := -1
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if lowest < 0 || t.Exp < lowest {
			lowest = t.Exp
		}
	}
	if lowest <= 0 {
		return p, 0
	}
	shifted := polynomial.NewPolyOverFieldZero()
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		shifted = shifted.Add(polynomial.NewPolyOverFieldMonomial(p.Var, t.Coeff, t.Exp-lowest))
	}
	return shifted, lowest
}

// IntegrateLogPartGeneral is a wrapper to compute logarithmic parts for higher-degree
// extensions. For now it delegates to the existing implementation for quadratic cases
// and returns an explicit error for unimplemented higher-degree paths.
func IntegrateLogPartGeneral(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) ([]LogTerm, error) {
	if basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, fmt.Errorf("IntegrateLogPartGeneral: missing basis or extension")
	}
	return IntegrateLogPart(f, basis, D, nil, nil)
}

// gcdViaNorm computes gcd(a,b) exactly in k(x)[y] using polynomial gcd over the
// extension variable. The name is kept for API compatibility with older callers.
// This replaces the former norm-projection placeholder, which could introduce
// false common factors from conjugates.
func gcdViaNorm(a, b *AlgebraicFunction, ext *AlgebraicExtension) (*AlgebraicFunction, error) {
	if a == nil || b == nil || ext == nil {
		return nil, fmt.Errorf("gcdViaNorm: nil input")
	}
	if a.Extension == nil || b.Extension == nil {
		return nil, fmt.Errorf("gcdViaNorm: missing extension on input")
	}
	if a.Extension != ext || b.Extension != ext {
		return nil, fmt.Errorf("gcdViaNorm: arguments must belong to the provided extension")
	}

	pa := simplifyPolyOverFieldCoeffs(a.Rep)
	pb := simplifyPolyOverFieldCoeffs(b.Rep)
	g, err := polynomial.PolyGCD(pa, pb)
	if err != nil {
		return nil, fmt.Errorf("gcdViaNorm: exact algebraic gcd failed: %w", err)
	}
	if g == nil || g.IsZero() {
		return NewAlgebraicFunction(polynomial.NewPolyOverFieldZero(), ext), nil
	}

	// Normalize to monic for deterministic output.
	if g.Degree() > 0 {
		lc := g.LeadingCoeff()
		if lc == nil || lc.IsZero() {
			return nil, fmt.Errorf("gcdViaNorm: invalid leading coefficient")
		}
		g = g.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
	} else if !g.IsZero() {
		// Constants are units in k(x); normalize gcd to 1.
		g = polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	}

	// Fail closed if the computed gcd does not divide both inputs exactly.
	for idx, p := range []*polynomial.PolyOverField{pa, pb} {
		_, rem, divErr := polynomial.PolyDivide(p, g)
		if divErr != nil {
			return nil, fmt.Errorf("gcdViaNorm: exact division check failed for input %d: %w", idx, divErr)
		}
		if rem != nil && !rem.IsZero() {
			return nil, fmt.Errorf("gcdViaNorm: non-exact gcd for input %d", idx)
		}
	}

	return NewAlgebraicFunction(g, ext), nil
}

// polyInBaseToAlgebraicRep converts a PolyOverField in the base variable (x)
// to a PolyOverField in the extension variable (y) (as a constant in y).
func polyInBaseToAlgebraicRep(p *polynomial.PolyOverField, ext *AlgebraicExtension) (*polynomial.PolyOverField, error) {
	// p is in x. Convert to RationalFunc in x.
	pRat := polyOverFieldToRational(p)

	// Create a constant PolyOverField in y with this value.
	res := polynomial.NewPolyOverFieldConst(pRat)
	if !res.IsZero() {
		// Create a copy and set the Var to avoid mutating a potentially shared object
		res = &polynomial.PolyOverField{
			Var:   ext.ExtVar,
			Head:  res.Head,
			Const: res.Const,
		}
	}
	return res, nil
}

// tryResidueAtInfinity attempts to compute the residue at infinity for integrands
// that have no finite poles. This handles cases like arcsinh where:
// ∫ 1/sqrt(t² + 1) dt = log(t + sqrt(t² + 1))
//
// For an algebraic function f = A(t,y)/B(t) where y² = t² + c (hyperelliptic),
// if f has no finite poles, the log part comes from infinity.
func tryResidueAtInfinity(f *AlgebraicFunction, basis *IntegralBasis, D *polynomial.DiffOperator) (*LogTerm, error) {
	ext := basis.Extension

	// Try even-power pattern FIRST (before Puiseux expansion which may fail)
	// This handles ∫ x/sqrt(x^4+1) dx = (1/2) log(x² + sqrt(x^4+1))
	if logTerm := tryEvenPowerLog(f, ext); logTerm != nil {
		return logTerm, nil
	}

	// Try arcsinh pattern: y² = a*x² + b with f = c/y
	// This handles ∫ 1/sqrt(1-x²) dx = arcsin(x) = -i*log(ix + sqrt(1-x²))
	// Also handles ∫ 1/sqrt(x²+1) dx = arcsinh(x) = log(x + sqrt(x²+1))
	if isArcsinhPattern(f, ext) {
		if logTerm, err := tryConstructArcsinhLog(f, ext, D); err == nil && logTerm != nil {
			return logTerm, nil
		}
	}

	// Compute places at infinity to check for residues
	placesColl, err := ComputePuiseuxPlaceAtInfinity(ext)
	if err != nil {
		// Fallback or ignore if computation fails
		return nil, nil
	}

	for _, place := range placesColl.Places {
		// Valuation of f at this place
		valF, err := place.PuiseuxValuation(f)
		if err != nil {
			continue
		}

		// Valuation of dx at this place
		// Local parameter t is related to x by x = 1 / t^e where e = Ramification
		// dx = d(t^{-e}) = -e * t^{-e-1} dt
		// val(dx) = -e - 1
		valDx := -place.Ramification - 1

		residueOrder := valF + valDx

		// We have a logarithmic singularity only if the differential f dx has a simple pole (order -1)
		// If residueOrder >= 0, there is no pole (regular).
		// If residueOrder < -1, it's a higher order pole (should be reduced, but definitely not a log).
		// Note: We sum over all infinite places?
		// Actually, if ANY infinite place has order -1, we might have a residue.
		// But in the problematic case y/x where y ~ 2sqrt(x) at 0,
		// at infinity: y^2 = 4x - x^2 ~ -x^2 => y ~ ix.
		// f = y/x ~ i.
		// x -> infinity => t -> 0, x = 1/t.
		// f ~ i.
		// dx = -1/t^2 dt.
		// f dx ~ -i/t^2 dt.
		// Pole of order 2. Residue is 0 (coeff of 1/t is 0).

		// Wait, y^2 = 4x - x^2. Reciprocal: (1/u)^2 = 4(1/t) - (1/t)^2 ? No.
		// Let x = 1/t. y^2 = 4/t - 1/t^2 = (4t - 1)/t^2.
		// y = sqrt(4t-1)/t.
		// f = y/x = (sqrt(4t-1)/t) / (1/t) = sqrt(4t-1).
		// At t=0, f ~ sqrt(-1) = i.
		// dx = -1/t^2 dt.
		// f dx = i * (-1/t^2) dt = -i/t^2 dt.
		// Valuation is -2.
		// No term 1/t. Residue is 0.

		// My logic:
		if residueOrder == -1 {
			// Found a simple pole! This justifies a log term.
			// Re-use the existing arcsinh construction logic as a heuristic for NOW,
			// or extract the actual residue.
			// The existing logic constructs c*log(t+y).
			// If we verified a pole exists, we can try to return that.

			// For now, if we DON'T find order -1, we MUST return nil.
			// If we DO, we proceed to extract coefficient.
		} else {
			// No simple pole here.
			// Check other places?
			// If all places are residue-free, we return nil.
		}
	}

	// If we are here, we looped through all infinite places.
	// If none claimed a residue, return nil.

	// Refined logic:
	// 1. Check ALL infinite places.
	// 2. If ANY has order -1, proceed with coefficient extraction.
	// 3. Otherwise, return nil.

	hasSimplePole := false
	for _, place := range placesColl.Places {
		valF, err := place.PuiseuxValuation(f)
		if err != nil {
			continue
		}
		valDx := -place.Ramification - 1
		if valF+valDx == -1 {
			hasSimplePole = true
			break
		}
	}

	if !hasSimplePole {
		return nil, nil // Correctly reject bogus residues
	}

	// Try even-power pattern first: y² = x^(2n) + c with f = k*x^(n-1)/y
	// This produces (k/n) * log(x^n + y) - handles ∫ x/sqrt(x^4+1) dx = (1/2) log(x² + sqrt(x^4+1))
	if logTerm := tryEvenPowerLog(f, ext); logTerm != nil {
		return logTerm, nil
	}

	// Fallback to arcsinh construction (for y² = x² + c with f = 1/y)
	return tryConstructArcsinhLog(f, ext, D)
}

// tryEvenPowerLog detects y² = x^(2n) + c with f = k*x^(n-1)/y
// Returns (k/n) * log(x^n + y) if matched, nil otherwise.
func tryEvenPowerLog(f *AlgebraicFunction, ext *AlgebraicExtension) *LogTerm {
	if f == nil || ext == nil || ext.MinimalPoly == nil {
		return nil
	}

	minPoly := ext.MinimalPoly
	if minPoly.Degree() != 2 {
		return nil
	}

	// Check for y² + c(x) = 0, i.e., y² = -c(x)
	if minPoly.Const == nil || minPoly.Const.IsZero() {
		return nil
	}

	// Radicand = -Const (since minimal poly is y² - f(x) = 0, but stored as y² + Const)
	radicand := minPoly.Const.Neg()
	if radicand.Den == nil || !radicand.Den.IsOne() {
		return nil // Only handle polynomial radicands
	}

	// Check radicand = x^(2n) + const for some n ≥ 1
	radPoly := radicand.Num

	if radPoly.Var != ext.BaseVar {
		return nil
	}

	// radPoly should be monic x^(2n) + constant
	if radPoly.Head == nil || radPoly.Head.Exp < 2 || radPoly.Head.Exp%2 != 0 {
		return nil
	}

	// Check leading coefficient is 1
	if radPoly.Head.Coeff == nil || !radPoly.Head.Coeff.IsConstant() ||
		radPoly.Head.Coeff.Const == nil || radPoly.Head.Coeff.Const.Cmp(big.NewRat(1, 1)) != 0 {
		return nil
	}

	// Check no intermediate terms (only leading and constant)
	if radPoly.Head.Next != nil {

		// Allow if Next is degree 0 (should be in Const, but some polys store it in Head)
		if radPoly.Head.Next.Exp > 0 || radPoly.Head.Next.Next != nil {
			return nil
		}
	}

	// n = (degree of radicand) / 2
	n := radPoly.Head.Exp / 2

	// Now match f = k*x^(n-1)/y  (which is represented as k*x^(n-1)/radicand * y after rationalization)
	// After reduction: 1/y = y/y² = y/radicand
	// So f = k*x^(n-1)/y becomes (k*x^(n-1) / radicand) * y

	rep := f.Rep
	if rep == nil || rep.Degree() != 1 || rep.Head == nil || rep.Head.Exp != 1 {
		return nil // Need exactly linear in y
	}
	if rep.Const != nil && !rep.Const.IsZero() {
		return nil // Should have no constant term
	}

	// coeff of y is k*x^(n-1) / radicand
	coeff := rep.Head.Coeff
	if coeff == nil || coeff.IsZero() {
		return nil
	}

	// coeff * radicand should give k*x^(n-1)
	scaled := coeff.Mul(radicand)
	if !scaled.Den.IsOne() {
		return nil
	}
	scaledNum := scaled.Num

	// scaledNum should be k * x^(n-1) monomial
	if scaledNum.Var != ext.BaseVar && scaledNum.Var != "" {
		return nil
	}

	var kRat *big.Rat
	var expFound int

	if scaledNum.Var == "" {
		// Constant - need n-1 = 0, i.e., n = 1
		if n != 1 {
			return nil
		}
		if scaledNum.Const == nil {
			return nil
		}
		kRat = new(big.Rat).Set(scaledNum.Const)
		expFound = 0
	} else {
		// Polynomial in x
		if scaledNum.Head == nil || scaledNum.Head.Next != nil {
			return nil // Not a monomial
		}
		if scaledNum.Const != nil && scaledNum.Const.Sign() != 0 {
			return nil // Should have no constant term
		}
		if scaledNum.Head.Coeff == nil || !scaledNum.Head.Coeff.IsConstant() {
			return nil
		}
		kRat = new(big.Rat).Set(scaledNum.Head.Coeff.Const)
		expFound = scaledNum.Head.Exp
	}

	// Check exponent is n-1
	if expFound != n-1 {
		return nil
	}

	// Success! Return (k/n) * log(x^n + y)
	coeffRat := new(big.Rat).Quo(kRat, big.NewRat(int64(n), 1))
	logCoeff := polynomial.NewRationalConst(coeffRat)

	// Build x^n
	argFunc := buildXPowerPlusY(ext, n)

	return &LogTerm{
		Coeff:    logCoeff,
		Argument: argFunc,
	}
}

// buildXPowerPlusY constructs the algebraic function x^n + y
func buildXPowerPlusY(ext *AlgebraicExtension, n int) *AlgebraicFunction {
	baseVar := ext.BaseVar
	extVar := ext.ExtVar

	// Build x^n as RationalFunc
	var xPowRat *polynomial.RationalFunc
	if n == 0 {
		xPowRat = polynomial.NewRationalConst(big.NewRat(1, 1))
	} else if n == 1 {
		xPowRat = polynomial.NewRationalFunc(
			polynomial.NewPolyVar(baseVar),
			polynomial.NewPolyConst(big.NewRat(1, 1)),
		)
	} else {
		xPoly := polynomial.NewPolyVar(baseVar)
		for i := 1; i < n; i++ {
			xPoly = xPoly.Mul(polynomial.NewPolyVar(baseVar))
		}
		xPowRat = polynomial.NewRationalFunc(xPoly, polynomial.NewPolyConst(big.NewRat(1, 1)))
	}

	// x^n as constant in y
	xPowOverY := &polynomial.PolyOverField{
		Var:   extVar,
		Const: xPowRat,
	}

	// y term
	yOverY := polynomial.NewPolyOverFieldMonomial(extVar, polynomial.NewRationalOne(), 1)

	// x^n + y
	logArg := xPowOverY.Add(yOverY)

	return NewAlgebraicFunction(logArg, ext)
}

// The closed forms below are antiderivatives with respect to d/dx for the base variable x of
// the extension: D(log(2*sqrt(A)*y + 2*A*x + B)) = sqrt(A)*D(x)/y, and likewise for the arcsin
// and arctan forms. Over a tower the base variable is a monomial t with D(t) != 1 (t = log(x)
// has D(t) = 1/x), so INT c*dx/y is a constant multiple of the closed form only when c/D(t) is a
// constant of D. quadraticReciprocalCoefficient returns that constant and declines otherwise.
// Without the division the constructor answered INT dx/sqrt(1-log(x)^2) with arcsin(log(x)),
// whose derivative is 1/(x*sqrt(1-log(x)^2)); an arcsin term is not differentiated by the
// soundness gate (logTermDerivative), so nothing downstream caught it (Ferratica-fpqoh).
func tryConstructArcsinhLog(f *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator) (*LogTerm, error) {
	coeff := quadraticReciprocalCoefficient(f, ext, D)
	if coeff == nil {
		return nil, nil
	}

	baseVar := ext.BaseVar
	minPoly := ext.MinimalPoly
	if minPoly.Const == nil {
		return nil, nil
	}
	// y^2 = g(x) = A*x^2 + B*x + C, and the minimal polynomial is y^2 - g(x).
	radicand := minPoly.Const.Neg()

	A, B, C, ok := radicandQuadraticCoeffsInK(radicand, baseVar)
	if !ok {
		// Not quadratic in the base variable. Decline: the two closed forms below are the
		// ONLY ones this constructor is entitled to emit, and guessing a leading coefficient
		// here (the previous code substituted A = 1 whenever extraction failed) manufactures
		// a logarithm for a different curve.
		return nil, nil
	}

	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	xRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(baseVar), one)

	// CASE 1 -- sqrt(A) lies in the coefficient field:
	//
	//   d/dx log(2*sqrt(A)*y + 2*A*x + B) = sqrt(A)/y,
	//
	// so  INT coeff*dx/y = (coeff/sqrt(A)) * log(sqrt(A)*x + B/(2*sqrt(A)) + y),
	// the argument differing from the bracket above only by the constant factor 2*sqrt(A).
	// This is the arcsinh family: A = 1, B = 0 gives log(x + y).
	if sqrtA, logArg, sok := quadraticReciprocalLog(radicand, baseVar, ext.ExtVar); sok {
		return &LogTerm{
			Coeff:    coeff.Div(sqrtA),
			Argument: NewAlgebraicFunction(logArg, ext),
		}, nil
	}

	// CASE 2 -- A = -s^2 with s in the coefficient field: the real arcsin family, for
	// coefficients that are RATIONAL NUMBERS only.
	//
	// Completing the square gives, with R = sqrt(B^2 - 4*A*C),
	//
	//   d/dx arcsin(-(2*A*x + B)/R) = s/y,   so   INT coeff*dx/y = (coeff/s)*arcsin(...).
	//
	// Verified: with w = (2*s^2*x - B)/R, 1 - w^2 = 4*s^2*y^2/R^2, hence
	// w'/sqrt(1-w^2) = (2*s^2/R)*(R/(2*s*y)) = s/y  ONLY IF sqrt(1-w^2) = 2*s*y/R, i.e. only
	// where s*y/R > 0. The square root of a square is the absolute value:
	// sqrt(4*s^2*y^2/R^2) = 2*|s*y/R|, so in general
	//
	//   d/dx arcsin(w) = sign(s*y/R) * s/y.
	//
	// With A, B, C rational NUMBERS the signs are all decided: exactSquareRootInK returns the
	// positive root of a rational square, so s > 0 and R > 0, and y > 0 on the real domain,
	// so the identity is exact. With a SYMBOL in A, B or C it is not: s and R are the formal
	// elements of k that square to -A and B^2 - 4*A*C (for y^2 = a^2 - b^2*x^2, s = b and
	// R = 2*a*b), and the parameters range over both signs, so sign(s/R) is not constant on the
	// parameter space. INT dx/sqrt(a^2 - b^2*x^2) = (1/b)*arcsin(b*x/a) is then wrong for
	// a < 0, because d/dx arcsin(b*x/a) = sign(a)*b/y for real a (Corless-Jeffrey, The
	// Unwinding Number, ACM SIGSAM Bulletin 30(2) (1996), Thm 5(c) p.31 with the clearcut
	// region of §3 p.30: sqrt(a^2) = (a^2)^(1/2) = a*exp(pi*i*K(2*ln a)) is a only on
	// the clearcut region a > 0). The principal-branch complex-AD veto refuted exactly that
	// answer at a = -1.3, b = -2.7, so the integral was reported Undecided instead of
	// answered. Symbolic coefficients therefore skip the arcsin form and take the arctan
	// form of CASE 3, whose derivative needs no branch of any square root.
	//
	// The discriminant form carries B correctly. The previous implementation read only the
	// CONSTANT term of the radicand and ignored B entirely, so y^2 = -x^2+x+1 produced
	// arcsin(x) -- whose derivative is 1/sqrt(1-x^2), not 1/sqrt(-x^2+x+1) -- and reported it
	// as an exact elementary answer.
	s, sok := exactSquareRootInK(A.Neg())
	if !sok || s.IsZero() {
		// sqrt(A) and sqrt(-A) are both outside k: this constructor cannot express the
		// primitive without a constant-field extension it is not set up to build.
		return nil, nil
	}

	// R^2 = B^2 - 4*A*C
	disc := B.Mul(B).Sub(A.Mul(C).Mul(polynomial.NewRationalConst(big.NewRat(4, 1))))
	if disc.IsZero() {
		// The radicand is -s^2*(x + B/(2A))^2, a perfect square times a constant, so y is not
		// a genuine quadratic extension and neither closed form applies.
		return nil, nil
	}

	if R, rok := exactSquareRootInK(disc); rok && !R.IsZero() && A.IsConstant() && B.IsConstant() && C.IsConstant() {
		// argument = -(2*A*x + B)/R
		argNumerator := A.Mul(two).Mul(xRF)
		if B != nil && !B.IsZero() {
			argNumerator = argNumerator.Add(B)
		}
		argRat := argNumerator.Neg().Div(R).Simplify()

		return &LogTerm{
			Coeff:    coeff.Div(s),
			Argument: NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(argRat), ext),
			IsArcsin: true,
		}, nil
	}

	// CASE 3 -- the arcsin argument above cannot be written down (sqrt(B^2-4*A*C) is OUTSIDE k)
	// or is not branch-correct (a symbol occurs in A, B or C). The equivalent ARCTAN form needs
	// no discriminant root at all:
	//
	//   with u = x + B/(2*A),   INT coeff*dx/y = (coeff/s)*arctan(s*u/y).
	//
	// Verified: completing the square gives y^2 = A*u^2 + C* with C* = C - B^2/(4*A), and for
	// w = s*u/y,  w' = s*C*/y^3  and  1 + w^2 = C*/y^2,  so  w'/(1+w^2) = s/y.
	//
	// Equivalently, since s^2 = -A gives s/A = -1/s,
	//
	//   w = s*u/y = -(2*A*x + B)/(2*s*y),   INT coeff*dx/y = -(coeff/s)*arctan((2*A*x + B)/(2*s*y)).
	//
	// With v = (2*A*x + B)/(2*s*y) and y' = (2*A*x + B)/(2*y), v' = -R^2/(4*s*y^3) where
	// R^2 = B^2 - 4*A*C, and 1 + v^2 = R^2/(4*s^2*y^2); using only s^2 = -A, v'/(1+v^2) = -s/y.
	//
	// Why this is valid for EVERY value of the parameters, whereas the arcsin form is not:
	// the derivation uses s only through s^2 = -A and y only through y^2 = A*x^2 + B*x + C
	// (so it holds for either root y -> -y), the form is invariant under s -> -s because
	// arctan is odd, and d/dx arctan(v) = v'/(1+v^2) involves no square root of an element
	// of the field. Concretely, D commutes with the embeddings of the field sending s (and y)
	// to either root (Bronstein, Symbolic Integration I, Thm 3.2.3 p.82 and Thm 3.2.4(i)
	// p.85), so the identity holds in K(x,y) for any specialization. There is no
	// sqrt(s^2) = |s| step to get wrong (cf. Corless-Jeffrey, The Unwinding Number, ACM SIGSAM
	// Bulletin 30(2) (1996), Thm 5(c) p.31).
	//
	// This is what lets a-x^2 and 3-x^2 be answered instead of declined. In the function field
	// 1/y = y/g, so w is the honest element (s*u/g)*y rather than a formal quotient by y.
	u := xRF
	if B != nil && !B.IsZero() {
		u = u.Add(B.Div(A.Mul(two)))
	}
	gRF := radicand
	wCoeff := s.Mul(u).Div(gRF).Simplify()
	if wCoeff == nil || wCoeff.IsZero() {
		return nil, nil
	}
	return &LogTerm{
		Coeff:    coeff.Div(s),
		Argument: NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, wCoeff, 1), ext),
		IsArctan: true,
	}, nil
}

// ratSqrt computes the rational square root of r if it exists.
// Returns sqrt(r) as a *big.Rat if r = p²/q² for some integers p, q.
// Returns nil if r is not a perfect square.
func ratSqrt(r *big.Rat) *big.Rat {
	if r == nil || r.Sign() < 0 {
		return nil
	}
	if r.Sign() == 0 {
		return big.NewRat(0, 1)
	}

	num := r.Num()
	den := r.Denom()

	// Check if numerator is a perfect square
	sqrtNum := bigIntSqrt(num)
	if sqrtNum == nil {
		return nil
	}

	// Check if denominator is a perfect square
	sqrtDen := bigIntSqrt(den)
	if sqrtDen == nil {
		return nil
	}

	return new(big.Rat).SetFrac(sqrtNum, sqrtDen)
}

// bigIntSqrt computes the integer square root of n if it's a perfect square.
// Returns nil if n is not a perfect square.
func bigIntSqrt(n *big.Int) *big.Int {
	if n == nil || n.Sign() < 0 {
		return nil
	}
	if n.Sign() == 0 {
		return big.NewInt(0)
	}

	// Use Newton's method to find floor(sqrt(n))
	x := new(big.Int).Set(n)
	for {
		// x1 = (x + n/x) / 2
		quotient := new(big.Int).Div(n, x)
		x1 := new(big.Int).Add(x, quotient)
		x1.Div(x1, big.NewInt(2))

		if x1.Cmp(x) >= 0 {
			break
		}
		x = x1
	}

	// Check if x² = n
	xSquared := new(big.Int).Mul(x, x)
	if xSquared.Cmp(n) == 0 {
		return x
	}
	return nil
}

// isArcsinhPattern checks if f = c/y where y² = t² + const (arcsinh form).
// This pattern specifically matches integrands like ∫ 1/√(t²+1) dt = arcsinh(t).
// It does NOT match patterns like y² = t (which would be y² = tan(x) after substitution).
func isArcsinhPattern(f *AlgebraicFunction, ext *AlgebraicExtension) bool {
	minPoly := ext.MinimalPoly
	if minPoly.Degree() != 2 {
		return false
	}

	// Check minimal polynomial is y² - (a*t² + b) for some constants a, b
	// The Const field should be -(a*t² + b)
	constTerm := minPoly.Const
	if constTerm == nil || constTerm.IsZero() {
		return false
	}

	// -constTerm = a*t² + b (the radicand in y² = a*t² + b)
	negConst := constTerm.Neg()

	// For arcsinh pattern, we require the radicand to have degree EXACTLY 2 IN THE BASE
	// VARIABLE. This excludes cases like y² = t (degree 1, e.g., y = sqrt(tan(x))) which
	// should NOT be treated as arcsinh.
	//
	// PolyMV.Degree() reports the degree in whatever variable the canonical ordering picked
	// as the main one, which for a parametric radicand is the PARAMETER (a² - x² has main
	// variable "a"). radicandQuadraticCoeffsInK measures the base variable instead.
	if _, _, _, ok := radicandQuadraticCoeffsInK(negConst, ext.BaseVar); !ok {
		return false
	}

	// Check that f represents something proportional to 1/y
	// f has Rep.Head with y^(-1) or equivalent
	// Since y is algebraic, 1/y = y/(y²) = y/(t² + const)
	// After reduction mod minimal poly, 1/y is represented as (1/f(t)) * y
	// where f(t) is the content of the minimal polynomial

	rep := f.Rep
	if rep == nil {
		return false
	}

	// Check if degree in y is 1 (term c * y)
	if rep.Degree() != 1 {
		return false
	}

	// Check if the coefficient is c / f(t)
	// We don't strictly check the value, just that it's of the form A(t)*y
	// Default implementation assumes the structural form matches
	return true
}

// quadraticReciprocalCoefficient returns the constant c with f = c*D(t)/y for the base variable
// t of ext, or nil when there is none. With D(t) = 1 it is extractCoefficientOverY unchanged.
func quadraticReciprocalCoefficient(f *AlgebraicFunction, ext *AlgebraicExtension, D *polynomial.DiffOperator) *polynomial.RationalFunc {
	var dt *polynomial.RationalFunc
	if D != nil && ext != nil {
		dt = D.VarDeriv[ext.BaseVar]
	}
	if dt == nil || dt.IsOne() {
		return extractCoefficientOverY(f, ext)
	}
	if dt.IsZero() || f == nil || f.Rep == nil || ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Const == nil {
		return nil
	}
	rep := f.Rep
	if rep.Head == nil || rep.Head.Exp != 1 || rep.Head.Next != nil || rep.Head.Coeff == nil ||
		(rep.Const != nil && !rep.Const.IsZero()) {
		return nil
	}
	// f = Coeff*y = (Coeff*g)/y with y^2 = g.
	c := rep.Head.Coeff.Mul(ext.MinimalPoly.Const.Neg()).Div(dt).Simplify()
	if c == nil || c.IsZero() {
		return nil
	}
	if dc := D.DerivRationalFunc(c); dc == nil || !dc.Simplify().IsZero() {
		return nil
	}
	return c
}

// extractCoefficientOverY extracts the coefficient c from f = c/y = (c/g(t))*y
// where y² = g(t).
func extractCoefficientOverY(f *AlgebraicFunction, ext *AlgebraicExtension) *polynomial.RationalFunc {
	rep := f.Rep
	if rep == nil || rep.Head == nil || rep.Head.Exp != 1 {
		return nil
	}

	// The coefficient of y^1 is c/g(t) where 1/y was converted to y/g(t)
	coeff := rep.Head.Coeff
	if coeff == nil {
		return nil
	}

	// The actual residue is the numerator of coeff * g(t)
	// Since 1/y = y/g(t), the original coefficient in 1/y form is coeff * g(t)

	// Get g(t) from minimal poly: y² = g(t) => -Const = g(t)
	minPoly := ext.MinimalPoly
	if minPoly.Const == nil {
		return nil
	}
	gOfT := minPoly.Const.Neg()

	// Multiply coeff by g(t)
	result := coeff.Mul(gOfT)

	// The result should be a constant (the residue)
	// For x^2/sqrt(1-x^2), result = x^2 (polynomial) - this case needs
	// proper Hermite reduction to separate polynomial and log parts
	if result.Num.Degree() > 0 || result.Den.Degree() > 0 {
		// Special-case: result = baseVar (e.g., coeff = t/(t^2+1) for y^2 = t^2+1)
		// corresponds to residue 1 in the arcsinh pattern.
		if result.Den.Degree() == 0 && result.Num.Degree() == 1 && result.Num.Var == ext.BaseVar {
			// Ensure no constant term
			if result.Num.Const == nil || result.Num.Const.Sign() == 0 {
				return polynomial.NewRationalOne()
			}
		}
		// Not a simple residue - more complex case needs Hermite reduction
		return nil
	}

	return result
}

// constructAlgebraicLogTerm builds a log term for an irreducible factor of R(z).
// When P(z) is an irreducible factor of degree > 1, the result represents:
//
//	Σ_{P(α)=0} α · log(v(x,α))
//
// where v(x,z) = gcd(Norm(A - z·D'), D) computed symbolically.
//
// For quadratic extensions y² = f(x), we use the direct formula:
// Norm(a + b·y) = a² - b²·f
//
// Parameters:
//   - P: the irreducible factor of the residue polynomial
//   - A: the scaled integrand (= f * denomPoly)
//   - DPrime: the derivative of the denominator
//   - D: the denominator polynomial
//   - basis: the integral basis
//
// rScale is eq (4.10)'s ramification factor for the class this orbit's residues live on, and A
// must already carry it. It is passed rather than re-derived because a mixed pole denominator
// has several classes and the right one depends on which factor of R(z) this is
// (Ferratica-z5oz).
func constructAlgebraicLogTerm(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	D *polynomial.PolyOverField,
	basis *IntegralBasis,
	rScale int,
	fields ...*polynomial.DifferentialField,
) (*LogTerm, error) {
	ext := basis.Extension
	field := coefficientFieldArg(fields)

	// Prefer a branch-distinguishing argument construction when the denominator
	// splits into linear factors over Q. This mirrors Trager's Chapter 5 gcd/ideal
	// viewpoint: above each (x-a) the residue condition is enforced in the
	// residue field, which can require working modulo the algebraic relation P(z)=0.
	//
	// This is essential for cases like y^3=x with f=y/(x-1), where R(z)=z^3-1 has a
	// quadratic factor z^2+z+1. Over Q(z) the gcd is 1, but over Q(z)/(z^2+z+1) we
	// must recover a factor like (y-z).
	if P != nil && P.Degree() > 1 && P.Var != "" && D != nil && D.Degree() > 0 &&
		(polyOverFieldCoeffsInQOfVar(P, P.Var) ||
			parametricOrbitGcdConstructionIsSound(P, ext, field) ||
			(field != nil && field.HasAlgebraicConstants())) {
		if arg, ok, err := constructAlgArgumentFromLinearDenominator(P, A, DPrime, D, basis, field); err != nil {
			return nil, err
		} else if ok && arg != nil && !arg.IsZero() && arg.Degree() > 0 {
			term := &LogTerm{
				CoeffPoly:   P,
				AlgArgument: arg,
			}
			term.RootCoeffPoly = quadraticTangentRootCoefficient(P, arg, basis.Extension, field)
			if term.RootCoeffPoly == nil {
				// Several tangent blocks merged into one argument of y-degree two: its divisor
				// is m·D_z, so the coefficient is z/m (Ferratica-oc2bi).
				term.RootCoeffPoly = quadraticMergedTangentRootCoefficient(P, arg, basis.Extension, field)
			}
			return term, nil
		}
	}

	// NORMALISATION (Ferratica-tk9j). Everything below produces an argument that is a
	// polynomial in x ONLY, so its divisor carries e_P at every place and the emitted
	// coefficient must be z/r for the residue's ramification class. Rather than divide it
	// after the fact — which would also require rewriting v's z-dependence — the whole branch
	// is run in the r = 1 normalisation: A is unscaled back to Trager's numerator and P(z) is
	// replaced by P(r·z), the minimal polynomial of the residue divided by r. The construction
	// then emits Σ_{P(r·w)=0} w·log v(x,w) = Σ_{P(z)=0} (z/r)·log v(x,z), which is what the
	// divisor requires. r = 1 leaves both untouched, so unramified poles are bit-identical.
	if rScale > 1 {
		A = A.Scale(polynomial.NewRationalConst(big.NewRat(1, int64(rScale))))
		P = scaleResidueVariable(P, rScale)
	}

	// The remaining construction computes v = gcd_{k(z)[x]}(Norm(A - z·D'), support) — a
	// polynomial in x ONLY. Taking the norm collapses all conjugate branches above each
	// x-pole into one factor, so Σ z·log(v(x,z)) weights every branch with the SAME residue
	// z. That is only sound when the integrand carries no extension-variable dependence
	// (the rational case embedded in the curve). For y-dependent integrands the branch
	// residues generally differ and the resulting "elementary" answer is WRONG — its
	// derivative is rational in x while the integrand is not (Ferratica-ywmd: e.g.
	// (1/(x^2+x+2))*((1+x)^2)^(1/3) produced Σ_{343z^6+49z^3+4=0} z·log(x+(7z^3-1)/(14z^3+1))).
	// Decline typed instead; the sound construction is the branch-aware one above or the
	// divisor-based path (plan R1.2).
	if A != nil && A.Rep != nil && A.Rep.Var == ext.ExtVar && A.Rep.Degree() >= 1 {
		return nil, &NonElementaryLogPartError{
			Reason: "unsupported: branch-blind norm-gcd log argument for an extension-dependent integrand over an irreducible residue factor; the divisor-based construction (plan R1.2) is required",
		}
	}

	// Build the parameter-dependent term z·D'(x)
	zRat := polynomial.NewRationalFunc(
		polynomial.NewPolyVar("z"),
		polynomial.NewPolyConst(big.NewRat(1, 1)),
	)
	DPrimeRat := polyOverFieldToRational(DPrime)
	zTimesDPrime := DPrimeRat.Mul(zRat)

	// Represent z·D' as a constant-in-y polynomial so it can be combined with A.
	zTerm := polynomial.NewPolyOverFieldConst(zTimesDPrime)
	if !zTerm.IsZero() {
		// Create a copy with ExtVar set to avoid mutating shared state
		zTerm = &polynomial.PolyOverField{
			Var:   ext.ExtVar,
			Head:  zTerm.Head,
			Const: zTerm.Const,
		}
	}

	// Form A - z·D'
	diffRep := A.Rep.Sub(zTerm)
	diffFunc := NewAlgebraicFunction(diffRep, ext)

	// Compute Norm(A - z·D')
	norm, err := diffFunc.Norm()
	if err != nil {
		return nil, fmt.Errorf("constructAlgebraicLogTerm: norm failed: %w", err)
	}

	// Convert numerator to PolyOverField keeping z symbolic in coefficients
	normPoly, err := polyMVToPolyOverFieldInVarFlexible(norm.Num, ext.BaseVar)
	if err != nil {
		return nil, fmt.Errorf("constructAlgebraicLogTerm: convert norm numerator failed: %w", err)
	}

	// Compute gcd in k(z)[x], optionally reducing z modulo P(z).
	//
	// Trager Ch. 5, §5.3: use B(x)=D/gcd(D,D') as the "support polynomial" so that
	// repeated factors of D do not incorrectly inflate the log argument.
	paramVar := "z"
	support := D
	if DPrime != nil && DPrime.Degree() > 0 && D != nil && D.Degree() > 0 {
		if b, err := tragerSupportPolynomial(D, DPrime); err == nil && b != nil && !b.IsZero() && b.Degree() > 0 {
			support = b
		}
	}
	var v *polynomial.PolyOverField
	if P != nil && P.Degree() > 0 && P.Var != "" && polyOverFieldCoeffsInQOfVar(P, P.Var) {
		v, err = gcdWithParameterModulo(normPoly, support, P)
	} else {
		v, err = gcdWithParameter(normPoly, support, paramVar)
	}
	if err != nil {
		return nil, fmt.Errorf("constructAlgebraicLogTerm: gcd failed: %w", err)
	}
	if v == nil || v.IsZero() || v.Degree() == 0 {
		v = D
	}

	// Strip unit factors to stabilise the log argument
	if monic, _, err := polynomial.PolyMonic(v); err == nil && monic != nil && !monic.IsZero() {
		v = monic
	}

	return &LogTerm{
		CoeffPoly:   P,
		AlgArgument: v,
	}, nil
}

// constructAlgArgumentFromLinearDenominator attempts to construct an algebraic log argument
// v(y,z) that depends on the residue root parameter z, by working in the residue fields
// above the linear factors of D(x).
//
// For each linear factor (x-a) of D, we compute in the number field K = Q(z)/(P(z)):
//
//	g_a(y) = gcd_y( F(a,y), A(a,y) - z·D'(a) ) in K[y],
//
// and return the squarefree union v = lcm_a(g_a(y)), viewed as an element of
// K(x,y). Distinct support primes can select the same global branch divisor;
// multiplying their branch blocks would then assign that divisor valuation 2
// and double its logarithmic derivative. The LCM preserves the simple-place
// valuations encoded by the squarefree support polynomial.
//
// This aligns with Trager Chapter 5 (Section 5.2–5.3) and is required to distinguish
// different branches above the same x-prime when residues are algebraic.
func constructAlgArgumentFromLinearDenominator(
	P *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime *polynomial.PolyOverField,
	D *polynomial.PolyOverField,
	basis *IntegralBasis,
	fields ...*polynomial.DifferentialField,
) (*polynomial.PolyOverField, bool, error) {
	if P == nil || P.Degree() < 2 {
		return nil, false, nil
	}
	if A == nil || A.Rep == nil || basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil {
		return nil, false, fmt.Errorf("constructAlgArgumentFromLinearDenominator: missing inputs")
	}
	if D == nil || D.IsZero() || D.Degree() < 1 {
		return nil, false, nil
	}

	ext := basis.Extension
	field := coefficientFieldArg(fields)
	if ext.BaseVar == "" || ext.ExtVar == "" {
		return nil, false, fmt.Errorf("constructAlgArgumentFromLinearDenominator: missing variable names")
	}
	if P.Var == "" {
		return nil, false, fmt.Errorf("constructAlgArgumentFromLinearDenominator: missing CoeffPoly variable")
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) &&
		!parametricOrbitGcdConstructionIsSound(P, ext, field) &&
		(field == nil || !field.HasAlgebraicConstants()) {
		return nil, false, nil
	}

	// Trager Ch. 5, §5.3: use the support polynomial B(x)=D/gcd(D,D') so repeated
	// factors are considered only once when building log arguments.
	support := D
	if DPrime != nil && DPrime.Degree() > 0 {
		if b, err := tragerSupportPolynomial(D, DPrime); err == nil && b != nil && !b.IsZero() && b.Degree() > 0 {
			support = b
		}
	}

	// Factor B(x) over the represented coefficient field.  In a relative field such as
	// Q(a,s), s^2=1+a^2, a pole x=a-s is linear only after the s-relation is respected.
	factors, err := factorTragerSupportOverCoefficientField(support, field)
	if err != nil || len(factors) == 0 {
		factors = []*polynomial.PolyOverField{support}
	}
	factors = splitTragerSupportAtRamification(factors, ext, field)
	var relativeDiagnostics []string
	if field != nil && field.HasAlgebraicConstants() {
		for _, factor := range factors {
			if factor != nil {
				relativeDiagnostics = append(relativeDiagnostics, "support="+factor.String())
			}
		}
	}

	handledAny := false
	// Secant blocks over non-linear primes (quadraticSecantBranchArgument, Ferratica-s3bey).
	// Their coefficients depend on the base variable, which the residue-field gcd/lcm code below
	// (mergeTragerBranchBlock) does not represent, so they are kept apart from `v` and combined
	// by a plain product at the end.
	var secantBlocks []*polynomial.PolyOverField
	zVar := P.Var
	zRF := polynomial.NewRationalFunc(polynomial.NewPolyVar(zVar), polynomial.NewPolyConst(big.NewRat(1, 1)))

	// Start with multiplicative identity in K(z)[y].
	v := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	v = &polynomial.PolyOverField{Var: ext.ExtVar, Head: v.Head, Const: v.Const}

	// Local branch blocks over the LINEAR support primes, computed before any is globalized:
	// whether the tangent globalization is needed depends on all of them at once
	// (quadraticLocalBlocksAreGenerators).
	linearBlocks := make(map[int]linearSupportBlock, len(factors))
	var linearOrder []linearSupportBlock
	for i, f := range factors {
		if f == nil || f.IsZero() || f.Degree() != 1 {
			continue
		}
		blk, ok, err := linearSupportLocalBlock(f, P, A, DPrime, ext, zRF, field)
		if err != nil {
			// review 2026-10-29: a pole of A at a branch place is a decline of the local gcd
			// construction, not an integration failure. No certificate is set, so the caller's
			// rescue chain runs and an unrescued outcome stays Undecided (carriesProof is false).
			if errors.Is(err, errLinearBlockPoleAtBranchPlace) {
				return nil, false, &NonElementaryLogPartError{
					Reason: fmt.Sprintf("local block not constructible at a branch place: A has a pole there (Trager Ch.5 §5.3 applies only where A is regular); declined, not a verdict (%v)", err),
					Status: "declined_local_block_pole_at_branch_place",
				}
			}
			return nil, false, err
		}
		if !ok {
			if blk.selectedNoBranch && field != nil && field.HasAlgebraicConstants() {
				relativeDiagnostics = append(relativeDiagnostics, "linear root="+blk.rho.String()+" selected no branch")
			}
			continue
		}
		linearBlocks[i] = blk
		linearOrder = append(linearOrder, blk)
	}
	// Trager Ch.5 §5.3 (printed pp.277-278): a building block whose zeros at the places over
	// the support are exactly places with residue z, each simple, needs no further
	// construction. When every local block y + c is such a global function, the blocks are the
	// divisor's generators at multiplicity one and the RootSum coefficient stays z; globalizing
	// them as tangents instead realizes 2·D_z (Ferratica-oc2bi). Scoped to orbits NOT in
	// Q[z], like the secant blocks below: Q-only orbits keep the genus-0 completion's rendering.
	useLocalBlocks := !polyOverFieldCoeffsInQOfVar(P, zVar) &&
		quadraticLocalBlocksAreGenerators(P, linearOrder, ext, field)

	for i, f := range factors {
		if f == nil || f.IsZero() || f.Degree() <= 0 {
			continue
		}
		if f.Degree() == 1 {
			blk, ok := linearBlocks[i]
			if !ok {
				continue
			}
			ga := blk.local
			if !useLocalBlocks {
				if tangent, tangentOK := quadraticTangentBranchArgument(P, ga, blk.rho, ext, field); tangentOK {
					ga = tangent
				}
			}
			var err error
			v, err = mergeTragerBranchBlock(v, ga, P, zVar, ext.ExtVar, field)
			if err != nil {
				return nil, false, err
			}
			handledAny = true
			continue
		}

		// PARAMETRIC quadratic orbit over a non-linear prime of a quadratic curve: the residue-field
		// gcd below needs A - z·D' mod p to lie in Q(z), which it does not (it still carries the
		// residue representatives of x and the parameters), so it `continue`s and nothing is built.
		// Trager's own building block h = (G - r·D')/A1 modulo p, tested by its norm (Ch.5 §5.3,
		// printed p.277), is a secant g_z = y - z·T(x) there; quadraticSecantBranchArgument proves
		// its finite divisor exactly. Orbits with rational coefficients keep their existing path
		// (the genus-0 completion renders those as verified arctan/log forms, and routing them
		// here would replace that rendering with a RootSum). Scoped to the genus-0 models of
		// parametricOrbitGcdConstructionIsSound (Trager Ch.5 §5.3, printed p.277: only in genus 0 is
		// the gcd construction guaranteed), so a higher-genus model reaches the declines and
		// certificates below exactly as before.
		if !polyOverFieldCoeffsInQOfVar(P, zVar) && modelIsRationalSimpleRadical(ext) {
			if block, okSecant := quadraticSecantBranchArgument(P, A, DPrime, f, ext, field); okSecant {
				secantBlocks = append(secantBlocks, block)
				continue
			}
		}

		// Trager Ch.5 §5.4 (printed p.278), as over a linear prime: the places over a root of the
		// radicand carry residue zero, so they are in no nonzero residue orbit's argument. A has a pole
		// there, and the reduction below would fail on it.
		if branchPrimeHasProvablyZeroResidue(A, ext, f, D) {
			continue
		}
		// Non-linear prime factor p(x): decompose places via residue-field branches
		// and build branch blocks from gcd_y(branch, A - z·D' mod p) in K(z)/(P).
		branches, err := finitePrimeBranchesFromResidueField(ext, f)
		if err != nil || len(branches) == 0 {
			continue
		}
		aMod, err := reducePolyOverFieldCoeffModPrime(A.Rep, f)
		if err != nil {
			return nil, false, err
		}
		dPrimeMod, err := reducePolyOverFieldCoeffModPrime(DPrime, f)
		if err != nil {
			return nil, false, err
		}
		dPrimeModRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(dPrimeMod)
		if err != nil || dPrimeModRF == nil {
			dPrimeModRF = polynomial.NewRationalZero()
		}
		zdPrimeMod := zRF.Mul(dPrimeModRF).Simplify()
		zTermMod := polynomial.NewPolyOverFieldConst(zdPrimeMod)
		zTermMod = &polynomial.PolyOverField{Var: ext.ExtVar, Head: zTermMod.Head, Const: zTermMod.Const}
		diffMod := aMod.Sub(zTermMod)
		// PolyGCDInNumberFieldFull expects coefficients in Q(z). If coefficients still
		// depend on other variables (e.g., x residue-class reps), Euclidean inversion can
		// introduce non-polynomial coefficients and panic. In that case, defer to the
		// existing norm-based fallback path in constructAlgebraicLogTerm.
		if !polyOverFieldCoeffsInQOfVar(diffMod, zVar) {
			continue
		}

		for _, br := range branches {
			if br.Factor == nil || br.Factor.IsZero() || br.Factor.Degree() <= 0 {
				continue
			}
			if !polyOverFieldCoeffsInQOfVar(br.Factor, zVar) {
				continue
			}
			ga, err := polynomial.PolyGCDInNumberFieldFullWithField(br.Factor, diffMod, P, zVar, ext.ExtVar, field)
			if err != nil || ga == nil || ga.IsZero() || ga.Degree() <= 0 {
				continue
			}
			if monic, err := polynomial.MakeMonicInKWithField(ga, P, zVar, ext.ExtVar, field); err == nil && monic != nil && !monic.IsZero() {
				ga = monic
			}
			v, err = mergeTragerBranchBlock(v, ga, P, zVar, ext.ExtVar, field)
			if err != nil {
				return nil, false, err
			}
			handledAny = true
		}
	}

	// Secant blocks stand alone: they lie over distinct primes, so their finite divisors are
	// disjoint and the product has every place with multiplicity one. When another block was also
	// handled (a linear prime) the tangent blocks carry a different RootSum coefficient (z/m), which
	// a single product cannot express, so the secant blocks are dropped and the result is exactly
	// what it was before they existed. No monic normalization: a leading coefficient that depends on
	// the base variable must not be divided out of a log argument.
	if len(secantBlocks) > 0 && !handledAny {
		if prod, okProd := multiplySecantBlocks(secantBlocks, P, ext, field); okProd && prod != nil &&
			!prod.IsZero() && prod.Degree() > 0 {
			return prod, true, nil
		}
		// Not representable: proceed as if no secant had been built.
	}

	if !handledAny {
		if len(relativeDiagnostics) > 0 {
			return nil, false, &NonElementaryLogPartError{Reason: "relative Trager branch construction found no selected place (" + strings.Join(relativeDiagnostics, "; ") + ")"}
		}
		return nil, false, nil
	}

	if v == nil || v.IsZero() || v.Degree() <= 0 {
		return nil, false, nil
	}

	v, err = polynomial.MakeMonicInKWithField(v, P, P.Var, ext.ExtVar, field)
	if err == nil && v != nil && !v.IsZero() {
		return v, true, nil
	}
	return v, true, nil
}

func factorTragerSupportOverCoefficientField(
	support *polynomial.PolyOverField,
	field *polynomial.DifferentialField,
) ([]*polynomial.PolyOverField, error) {
	if support == nil || support.IsZero() {
		return nil, nil
	}
	if field != nil && field.HasAlgebraicConstants() && field.ConstField != nil &&
		len(field.ConstField.AlgebraicConstants) == 1 {
		work := support
		if canon, err := polynomial.CanonicalizePolyOverFieldInConstantField(work, field); err == nil && canon != nil && !canon.IsZero() {
			work = canon
		}
		ac := field.ConstField.AlgebraicConstants[0]
		if ac != nil && ac.MinimalPoly != nil && ac.MinimalPoly.Var != "" {
			minPoly, err := polynomial.PolyMVToPolyOverFieldByVar(ac.MinimalPoly, ac.MinimalPoly.Var)
			if err == nil && minPoly != nil {
				factors, factorErr := polynomial.FactorOverNumberField(
					work, minPoly, ac.MinimalPoly.Var, work.Var)
				if factorErr == nil && len(factors) > 0 {
					return factors, nil
				}
			}
		}
	}
	if supportOverNonConstantCoefficients(support, field) {
		if factors := factorSupportOverCoefficientFunctions(support); len(factors) > 0 {
			return factors, nil
		}
	}
	return polynomial.FactorUnivariateQ(support)
}

// splitTragerSupportAtRamification performs the intrinsic first split of a pole support: primes
// dividing disc_y(F) are ramified, while the complementary primes are unramified.  This is part
// of the standard place decomposition and does not guess roots.  It is particularly important
// over relative constant fields, where a generic Q-factorizer can leave a product such as
// (x-a)(x^2+1)(x-a+s) intact even though the last factor is a K-rational unramified pole.
func splitTragerSupportAtRamification(
	factors []*polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) []*polynomial.PolyOverField {
	if ext == nil || ext.MinimalPoly == nil || len(factors) == 0 {
		return factors
	}
	disc, err := polynomial.ComputeDiscriminant(ext.MinimalPoly)
	if err != nil || disc == nil || disc.Num == nil || disc.Num.IsZero() {
		return factors
	}
	discPoly := polynomial.PolyMVToPolyOverField(disc.Num, ext.BaseVar)
	if discPoly == nil || discPoly.IsZero() || discPoly.Degree() <= 0 {
		return factors
	}

	out := make([]*polynomial.PolyOverField, 0, len(factors)+1)
	for _, factor := range factors {
		if factor == nil || factor.IsZero() || factor.Degree() <= 1 {
			out = append(out, factor)
			continue
		}
		g, gcdErr := polynomial.PolyGCDModuloField(factor, discPoly, field)
		if gcdErr != nil || g == nil || g.IsZero() || g.Degree() <= 0 || g.Degree() >= factor.Degree() {
			out = append(out, factor)
			continue
		}
		q, rem, divErr := polynomial.PolyDivideModuloField(factor, g, field)
		if divErr != nil || q == nil || q.IsZero() || rem == nil || !rem.IsZero() {
			out = append(out, factor)
			continue
		}
		out = append(out, g, q)
	}
	return out
}

// quadraticTangentBranchArgument globalizes a local Trager branch gcd on a quadratic curve.
// If the selected unramified place is (rho,r) on y^2=M(x), a function y+zL(x) has a double zero
// there exactly when
//
//	L(rho) = -r/z,    M'(rho)+2 p L(rho)L' = 0,
//
// where P(z)=z^2+p.  The unique affine L satisfying these equations is the tangent line at the
// selected point. If its norm has unwanted finite zeros, polynomialContactBranchLine
// also constructs higher polynomial contact in the same space of poles at infinity.
// The contact order determines the associated RootSum coefficient z/m rather than
// z; an inflection tangent can have m > 2. All conditions below are checked in
// the represented coefficient field before the argument is accepted.
func quadraticTangentBranchArgument(
	P, localBranch *polynomial.PolyOverField,
	rho *polynomial.RationalFunc,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.PolyOverField, bool) {
	// The argument depends only on the ROOTS of P, and the arithmetic below reads P as z² + p.
	// A PARAMETRIC non-monic orbit — f²c³z² − 2a⁴(3A+7B)² for the residues of
	// (a+a·sin)²(A+B·sin)/(c−c·sin)^(3/2) over Q(A,B,a,c,f) — used to fail the monic check
	// below, so the tangent argument was never built and the local block y − y_a shipped
	// instead: its divisor also carries the second point of the line y = y_a on the conic
	// (u = −1 here) and the places at infinity, so the log part's derivative did not match and
	// the row was reported unsupported (Ferratica-47d15). Normalize such an orbit first,
	// as quadraticTangentTraceData does for the coefficient. A non-monic orbit IN Q[z] (2z² − 1
	// for 1/sqrt(−(x−1)²(x−2)(x−3)), 5z² − 1 for 1/sqrt((x+1)²(4x²+1))) is left to the existing
	// Q-only completion path, which already renders those as verified arctan/log forms; routing
	// them here would turn them into Σ root sums that the string verifiers cannot read. An orbit
	// with any parametric coefficient (2z² − c included) has no such path and is normalized.
	if P != nil && P.Degree() == 2 && P.Var != "" && !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		if lc := P.LeadingCoeff(); lc != nil && !lc.IsZero() && !lc.IsOne() {
			P = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
		}
	}
	if P == nil || P.Degree() != 2 || P.Var == "" || localBranch == nil ||
		localBranch.Degree() != 1 || rho == nil || ext == nil || ext.MinimalPoly == nil ||
		ext.MinimalPoly.Degree() != 2 || localBranch.Const == nil ||
		!quadraticResiduePolynomialHasZeroLinearTerm(P) {
		return nil, false
	}
	if !P.LeadingCoeff().IsOne() || localBranch.LeadingCoeff() == nil || localBranch.LeadingCoeff().IsZero() {
		return nil, false
	}
	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return nil, false
	}
	m := polynomial.PolyMVToPolyOverField(mMV, ext.BaseVar)
	if m == nil || m.IsZero() {
		return nil, false
	}

	z := polynomial.NewRationalFunc(polynomial.NewPolyVar(P.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	k := &kArith{P: P, zVar: P.Var, constField: field}
	zInv, err := k.inv(z)
	if err != nil {
		return nil, false
	}
	branchRoot := localBranch.Const.Neg().Div(localBranch.LeadingCoeff())
	lAtPole := k.mul(branchRoot.Neg(), zInv)
	if lAtPole == nil || polyMVContainsVar(lAtPole.Num, P.Var) || polyMVContainsVar(lAtPole.Den, P.Var) {
		return nil, false
	}

	p := P.Const
	if p == nil || p.IsZero() {
		return nil, false
	}
	mAtPole, err := evalPolyOverFieldAtRF(m, ext.BaseVar, rho)
	if err != nil || !polynomial.IsZeroInField(mAtPole.Add(p.Mul(lAtPole.Mul(lAtPole))), field) {
		return nil, false
	}
	mPrime := formalDerivativePolyOverField(m)
	mPrimeAtPole, err := evalPolyOverFieldAtRF(mPrime, ext.BaseVar, rho)
	if err != nil {
		return nil, false
	}
	two := polynomial.NewRationalConst(big.NewRat(2, 1))
	slope := mPrimeAtPole.Neg().Div(two.Mul(p).Mul(lAtPole))
	if field != nil {
		slope, err = polynomial.CanonicalizeRationalFuncInConstantField(slope, field)
		if err != nil || slope == nil {
			return nil, false
		}
	}
	if !polynomial.IsZeroInField(mPrimeAtPole.Add(two.Mul(p).Mul(lAtPole).Mul(slope)), field) {
		return nil, false
	}

	x := polynomial.NewRationalFunc(polynomial.NewPolyVar(ext.BaseVar), polynomial.NewPolyConst(big.NewRat(1, 1)))
	line := lAtPole.Add(slope.Mul(x.Sub(rho)))
	if field != nil {
		line, err = polynomial.CanonicalizeRationalFuncInConstantField(line, field)
		if err != nil || line == nil {
			return nil, false
		}
	}
	if contact, ok := polynomialContactBranchLine(m, p, lAtPole, rho, line, field); ok {
		line = contact
	}
	zLine := k.red(z.Mul(line))
	if zLine == nil {
		return nil, false
	}
	argument := polynomial.NewPolyOverFieldVar(ext.ExtVar).Add(polynomial.NewPolyOverFieldConst(zLine))
	return argument, true
}

func quadraticResiduePolynomialHasZeroLinearTerm(P *polynomial.PolyOverField) bool {
	if P == nil || P.Degree() != 2 {
		return false
	}
	for term := P.Head; term != nil; term = term.Next {
		if term.Exp == 1 && term.Coeff != nil && !term.Coeff.IsZero() {
			return false
		}
	}
	return true
}

// quadraticTangentRootCoefficient recognizes the certified tangent shape emitted above.  The
// norm M+pL^2 must have a repeated factor. Its maximum root multiplicity gives
// the tangent contact order. The assembled logarithmic derivative must still pass
// exact verification against the input (including any other norm factors).
func quadraticTangentRootCoefficient(
	P, argument *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) *polynomial.PolyOverField {
	line, m, p, ok := quadraticTangentTraceData(P, argument, ext, field)
	if !ok {
		return nil
	}
	mRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(m)
	if err != nil || mRF == nil {
		return nil
	}
	norm := mRF.Add(p.Mul(line.Mul(line))).Simplify()
	if norm == nil || norm.Num == nil || norm.Num.IsZero() {
		return nil
	}
	normPoly := polynomial.PolyMVToPolyOverField(norm.Num, ext.BaseVar)
	if normPoly == nil || normPoly.Degree() <= 0 {
		return nil
	}
	g, err := polynomial.PolyGCDModuloField(normPoly, formalDerivativePolyOverField(normPoly), field)
	if err != nil || g == nil || g.IsZero() || g.Degree() <= 0 {
		return nil
	}
	// Trager Ch. 5, printed pp. 271-272: res(dv/v) = ord(v).
	// Successive gcds with the derivative lower every nonzero root multiplicity
	// by one. A flex tangent has contact three (or higher), not two.
	multiplicity := int64(2)
	for g.Degree() > 0 {
		next, gcdErr := polynomial.PolyGCDModuloField(g, formalDerivativePolyOverField(g), field)
		if gcdErr != nil || next == nil || next.IsZero() {
			return nil
		}
		if next.Degree() <= 0 {
			break
		}
		multiplicity++
		g = next
	}
	return polynomial.NewPolyOverFieldMonomial(P.Var,
		polynomial.NewRationalConst(big.NewRat(1, multiplicity)), 1)
}

func quadraticTangentTraceData(
	P, argument *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) (*polynomial.RationalFunc, *polynomial.PolyOverField, *polynomial.RationalFunc, bool) {
	// Σ_{P(z)=0} c(z)·log v depends only on the ROOTS of P, and the trace data below reads P as
	// z² + p. A non-monic P (2z² − 1 from ∫dx/(x·sqrt(2+5x²)), a·z² − 1 over Q(a)) used to fail
	// the monic check, so the tangent-contact multiplicity was never read and the coefficient
	// stayed z instead of z/2 — twice the residue (Trager Ch.5 §5.3: the coefficient is the
	// residue divided by the multiplicity of the divisor the argument realises).
	if P != nil && P.Degree() == 2 {
		if lc := P.LeadingCoeff(); lc != nil && !lc.IsZero() && !lc.IsOne() {
			P = P.Mul(polynomial.NewPolyOverFieldConst(lc.Inv()))
		}
	}
	if P == nil || P.Degree() != 2 || P.Var == "" || !P.LeadingCoeff().IsOne() ||
		!quadraticResiduePolynomialHasZeroLinearTerm(P) || argument == nil || argument.Degree() != 1 ||
		argument.LeadingCoeff() == nil || !argument.LeadingCoeff().IsOne() || argument.Const == nil ||
		ext == nil || ext.MinimalPoly == nil || ext.MinimalPoly.Degree() != 2 {
		return nil, nil, nil, false
	}
	mMV, ok := extensionRadicand(ext)
	if !ok || mMV == nil {
		return nil, nil, nil, false
	}
	m := polynomial.PolyMVToPolyOverField(mMV, ext.BaseVar)
	if m == nil || m.IsZero() {
		return nil, nil, nil, false
	}
	z := polynomial.NewRationalFunc(polynomial.NewPolyVar(P.Var), polynomial.NewPolyConst(big.NewRat(1, 1)))
	k := &kArith{P: P, zVar: P.Var, constField: field}
	zInv, err := k.inv(z)
	if err != nil {
		return nil, nil, nil, false
	}
	line := k.mul(argument.Const, zInv)
	if line == nil || polyMVContainsVar(line.Num, P.Var) || polyMVContainsVar(line.Den, P.Var) {
		return nil, nil, nil, false
	}
	return line, m, P.Const, true
}

// mergeTragerBranchBlock forms lcm(current, block) in K[y], where
// K = Q(z)/(residuePoly). Trager's finite-pole construction starts from the
// squarefree denominator support, so every selected place belongs in the log
// divisor with valuation one. A raw product is only valid when the branch
// blocks are coprime; using the exact LCM also handles partially overlapping
// blocks without changing the coprime case.
func mergeTragerBranchBlock(
	current, block, residuePoly *polynomial.PolyOverField,
	residueVar, mainVar string,
	fields ...*polynomial.DifferentialField,
) (*polynomial.PolyOverField, error) {
	if current == nil || current.IsZero() || block == nil || block.IsZero() {
		return nil, fmt.Errorf("mergeTragerBranchBlock: zero branch block")
	}
	if residuePoly == nil || residuePoly.IsZero() || residueVar == "" || mainVar == "" {
		return nil, fmt.Errorf("mergeTragerBranchBlock: missing residue-field inputs")
	}

	field := coefficientFieldArg(fields)
	g, err := polynomial.PolyGCDInNumberFieldFullWithField(current, block, residuePoly, residueVar, mainVar, field)
	if err != nil {
		return nil, fmt.Errorf("mergeTragerBranchBlock: gcd in residue field failed: %w", err)
	}
	if g == nil || g.IsZero() {
		return nil, fmt.Errorf("mergeTragerBranchBlock: residue-field gcd is zero")
	}
	quotient, remainder, err := polynomial.PolyDivideInKFullWithField(current, g, residuePoly, residueVar, mainVar, field)
	if err != nil {
		return nil, fmt.Errorf("mergeTragerBranchBlock: exact quotient failed: %w", err)
	}
	if quotient == nil || remainder == nil || !remainder.IsZero() {
		return nil, fmt.Errorf("mergeTragerBranchBlock: gcd does not divide accumulated branch block exactly")
	}

	merged := quotient.Mul(block)
	merged, err = polynomial.MakeMonicInKWithField(merged, residuePoly, residueVar, mainVar, field)
	if err != nil {
		return nil, fmt.Errorf("mergeTragerBranchBlock: monic normalization failed: %w", err)
	}
	return merged, nil
}

func evalPolyOverFieldAtRF(
	p *polynomial.PolyOverField,
	varName string,
	value *polynomial.RationalFunc,
) (*polynomial.RationalFunc, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	if value == nil {
		return nil, fmt.Errorf("evalPolyOverFieldAtRF: nil point")
	}
	if p.Var != varName {
		rf, err := polynomial.PolyOverFieldToRationalFuncMultivariate(p)
		if err != nil {
			return nil, err
		}
		return rf, nil
	}

	coeffs := make([]*polynomial.RationalFunc, p.Degree()+1)
	for i := range coeffs {
		coeffs[i] = polynomial.NewRationalZero()
	}
	if p.Const != nil {
		coeffs[0] = p.Const
	}
	for term := p.Head; term != nil; term = term.Next {
		if term.Exp >= 0 && term.Exp < len(coeffs) && term.Coeff != nil {
			coeffs[term.Exp] = term.Coeff
		}
	}
	result := polynomial.NewRationalZero()
	for i := len(coeffs) - 1; i >= 0; i-- {
		result = result.Mul(value).Add(coeffs[i])
	}
	return result.Simplify(), nil
}

func evalPolyOverFieldAtRat(p *polynomial.PolyOverField, varName string, a *big.Rat) (*polynomial.RationalFunc, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	if p.Var != varName {
		// Treat as constant.
		if p.Const != nil {
			return p.Const, nil
		}
		return polynomial.NewRationalZero(), nil
	}
	if a == nil {
		return nil, fmt.Errorf("evalPolyOverFieldAtRat: nil point")
	}

	val := polynomial.NewRationalZero()
	// Collect coefficients.
	terms := make(map[int]*polynomial.RationalFunc)
	maxExp := 0
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		terms[t.Exp] = t.Coeff
		if t.Exp > maxExp {
			maxExp = t.Exp
		}
	}
	if p.Const != nil && !p.Const.IsZero() {
		terms[0] = p.Const
	}

	aRF := polynomial.NewRationalConst(new(big.Rat).Set(a))
	for exp := maxExp; exp >= 0; exp-- {
		coeff := terms[exp]
		if coeff == nil {
			coeff = polynomial.NewRationalZero()
		}
		val = val.Mul(aRF).Add(coeff)
	}
	return val.Simplify(), nil
}

func polyOverFieldCoeffsInQOfVar(p *polynomial.PolyOverField, varName string) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !rationalFuncInQOfVar(p.Const, varName) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !rationalFuncInQOfVar(t.Coeff, varName) {
			return false
		}
	}
	return true
}

func rationalFuncInQOfVar(r *polynomial.RationalFunc, varName string) bool {
	if r == nil || r.IsZero() {
		return true
	}
	if r.Den == nil || !r.Den.IsOne() {
		return false
	}
	return polyMVInQOfVar(r.Num, varName)
}

func polyMVInQOfVar(p *polynomial.PolyMV, varName string) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var == "" {
		return true
	}
	if p.Var != varName {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !polyMVInQOfVar(t.Coeff, varName) {
			return false
		}
	}
	return true
}

// polyMVToPolyOverFieldInVarFlexible converts a PolyMV into a PolyOverField whose
// main variable is mainVar. Coefficients in other variables are kept inside the
// RationalFunc coefficients so that parameters like z remain symbolic.
func polyMVToPolyOverFieldInVarFlexible(p *polynomial.PolyMV, mainVar string) (*polynomial.PolyOverField, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyOverFieldZero(), nil
	}

	// Constant polynomial
	if p.Var == "" {
		if p.Const == nil {
			return polynomial.NewPolyOverFieldZero(), nil
		}
		return polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(p.Const)), nil
	}

	// If the top variable isn't the one we want, treat the whole polynomial as a constant coefficient.
	if p.Var != mainVar {
		return polynomial.NewPolyOverFieldConst(
			polynomial.NewRationalFunc(p, polynomial.NewPolyConst(big.NewRat(1, 1))),
		), nil
	}

	result := polynomial.NewPolyOverFieldZero()

	for t := p.Head; t != nil; t = t.Next {
		coeff := polynomial.NewRationalFunc(t.Coeff, polynomial.NewPolyConst(big.NewRat(1, 1)))
		term := polynomial.NewPolyOverFieldMonomial(mainVar, coeff, t.Exp)
		result = result.Add(term)
	}

	if p.Const != nil && p.Const.Sign() != 0 {
		result = result.Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(p.Const)))
	}

	return result, nil
}

// gcdWithParameter computes the gcd of two polynomials using the subresultant PRS,
// returning the last non-zero remainder. This works in k(z)[x] where coefficients
// may depend on the parameter z.
func gcdWithParameter(a, b *polynomial.PolyOverField, paramVar string) (*polynomial.PolyOverField, error) {
	lastNonZero := func(prs []*polynomial.PolyOverField) *polynomial.PolyOverField {
		for i := len(prs) - 1; i >= 0; i-- {
			if prs[i] != nil && !prs[i].IsZero() {
				return prs[i]
			}
		}
		return nil
	}

	// Source: Bronstein/Chapter 5/page_169.png, ResidueReduce algorithm (subresultant PRS for r = SubResultant(d, a - z Dd) in k[z]).
	if paramVar != "" {
		if prs, err := polynomial.SubresultantPRSIntegralDomain(a, b, paramVar); err == nil {
			if g := lastNonZero(prs); g != nil {
				return g, nil
			}
			return polynomial.NewPolyOverFieldZero(), nil
		}
	}

	prs, err := polynomial.SubresultantPRS(a, b)
	if err != nil {
		return nil, err
	}
	if g := lastNonZero(prs); g != nil {
		return g, nil
	}
	return polynomial.NewPolyOverFieldZero(), nil
}

// reducePolyMVModulo reduces a polynomial p modulo the modulus polynomial mod.
// Only the variable matching mod.Var is reduced; coefficients are recursively
// reduced to propagate the modulus into nested coefficients that contain the
// parameter variable.
func reducePolyMVModulo(p, mod *polynomial.PolyMV) *polynomial.PolyMV {
	if p == nil || p.IsZero() {
		return polynomial.NewPolyZero()
	}
	if mod == nil || mod.IsZero() || mod.Var == "" {
		return p
	}

	// If this polynomial does not contain the modulus variable, nothing to reduce.
	if !polyMVContainsVarLocal(p, mod.Var) {
		return p
	}

	// First reduce inside coefficients so nested occurrences of mod.Var are handled.
	result := polynomial.NewPolyZero()
	if p.Const != nil {
		result = result.Add(polynomial.NewPolyConst(new(big.Rat).Set(p.Const)))
	}
	for t := p.Head; t != nil; t = t.Next {
		reducedCoeff := reducePolyMVModulo(t.Coeff, mod)
		if reducedCoeff == nil || reducedCoeff.IsZero() {
			continue
		}

		// Build coeff * var^exp
		termPoly := reducedCoeff
		if t.Exp > 0 {
			pow := polynomial.NewPolyVar(p.Var)
			for i := 1; i < t.Exp; i++ {
				pow = pow.Mul(polynomial.NewPolyVar(p.Var))
			}
			termPoly = termPoly.Mul(pow)
		}
		result = result.Add(termPoly)
	}

	// If the main variable does not match, we've already reduced coefficients.
	if result.Var != mod.Var {
		return result
	}

	// Perform a simple polynomial division by mod to compute the remainder.
	rem := result
	degMod := mod.Degree()
	if degMod <= 0 {
		return rem
	}
	lcMod := mod.Head.Coeff
	// We only handle the common case where the leading coefficient is a rational constant.
	if lcMod.Const == nil {
		return rem
	}
	invLcMod := new(big.Rat).Inv(lcMod.Const)

	for !rem.IsZero() && rem.Var == mod.Var && rem.Degree() >= degMod {
		lcRem := rem.Head.Coeff
		expDiff := rem.Head.Exp - degMod

		coeffQuo := lcRem.Mul(polynomial.NewPolyConst(invLcMod))

		// Build coeffQuo * var^expDiff
		mon := coeffQuo
		if expDiff > 0 {
			pow := polynomial.NewPolyVar(mod.Var)
			for i := 1; i < expDiff; i++ {
				pow = pow.Mul(polynomial.NewPolyVar(mod.Var))
			}
			mon = mon.Mul(pow)
		}

		rem = rem.Sub(mod.Mul(mon))
	}
	return rem
}

func polyMVContainsVarLocal(p *polynomial.PolyMV, varName string) bool {
	if p == nil || p.IsZero() || varName == "" {
		return false
	}
	if p.Var == varName {
		return true
	}
	for t := p.Head; t != nil; t = t.Next {
		if polyMVContainsVarLocal(t.Coeff, varName) {
			return true
		}
	}
	return false
}

// reduceRationalFuncMod reduces a rational function's numerator and denominator
// modulo the given modulus.
func reduceRationalFuncMod(r *polynomial.RationalFunc, mod *polynomial.PolyMV) *polynomial.RationalFunc {
	if r == nil {
		return nil
	}
	newNum := reducePolyMVModulo(r.Num, mod)
	newDen := reducePolyMVModulo(r.Den, mod)
	return polynomial.NewRationalFunc(newNum, newDen)
}

// reducePolyOverFieldMod reduces all coefficients of a polynomial modulo the
// provided modulus.
func reducePolyOverFieldMod(p *polynomial.PolyOverField, mod *polynomial.PolyMV) *polynomial.PolyOverField {
	if p == nil {
		return polynomial.NewPolyOverFieldZero()
	}
	if p.IsZero() || mod == nil || mod.IsZero() {
		return p
	}

	result := polynomial.NewPolyOverFieldZero()

	// Constant term
	if p.Const != nil && !p.Const.IsZero() {
		newConst := reduceRationalFuncMod(p.Const, mod)
		if newConst != nil && !newConst.IsZero() {
			result = result.Add(polynomial.NewPolyOverFieldConst(newConst))
		}
	}

	// Non-constant terms
	for t := p.Head; t != nil; t = t.Next {
		newCoeff := reduceRationalFuncMod(t.Coeff, mod)
		if newCoeff == nil || newCoeff.IsZero() {
			continue
		}
		term := polynomial.NewPolyOverFieldMonomial(p.Var, newCoeff, t.Exp)
		result = result.Add(term)
	}

	return result
}

// reducePolyOverFieldInField normalizes the Trager pole/norm/residue polynomials so their
// coefficients are honest elements of the coefficient field K rather than formal quotients
// in an algebraic constant. Every call site here feeds a norm, resultant or relative
// factorization, all of which require the power-basis representative (Trager Ch. 5, p. 275:
// formula (7) is computed by rational operations over K).
func reducePolyOverFieldInField(p *polynomial.PolyOverField, field *polynomial.DifferentialField) (*polynomial.PolyOverField, error) {
	return polynomial.CanonicalizePolyOverFieldInConstantField(p, field)
}

// gcdWithParameterModulo computes gcd(a, b) in k(z)[x] while reducing the
// coefficients modulo the algebraic relation P(z)=0. This captures the correct
// parameter-dependent gcd instead of treating z as transcendental.
func gcdWithParameterModulo(a, b, P *polynomial.PolyOverField) (*polynomial.PolyOverField, error) {
	if P == nil || P.IsZero() || P.Var == "" {
		return gcdWithParameter(a, b, "")
	}
	if !polyOverFieldCoeffsInQOfVar(P, P.Var) {
		return gcdWithParameter(a, b, P.Var)
	}
	modMV := P.ToPolyMV()
	if modMV == nil || modMV.IsZero() {
		return gcdWithParameter(a, b, P.Var)
	}

	A := reducePolyOverFieldMod(a, modMV)
	B := reducePolyOverFieldMod(b, modMV)

	for !B.IsZero() {
		_, r, err := polynomial.PolyDivide(A, B)
		if err != nil {
			return nil, err
		}
		r = reducePolyOverFieldMod(r, modMV)
		A, B = B, r
	}
	return A, nil
}

// mixedResidueLatticeOutcome is the exact residue-lattice pipeline that
// resolveMixedResidueLatticeOutcome runs. It is a variable only so that tests can reproduce a lattice
// decline and keep the arguments that run after it covered: the relation-module proofs of
// resolveFiredOrbitNonTorsion decide the 3x3 rows whenever the lattice declines, and since the
// splitting field of 343z^6 ± 49z^3 + c builds, the lattice decides most of those rows itself.
var mixedResidueLatticeOutcome = TryMixedResidueLatticeCertificateOutcome

// resolveMixedResidueLatticeOutcome runs the Schultz residue-lattice pipeline (exact common
// residue field → residue Q-lattice → combination divisors → torsion/non-torsion decision →
// Miller generator construction and native emission) and translates its outcome into
// IntegrateLogPart's contract. handled=false means the pipeline declined without a verdict and
// the caller must fall through to its previous behavior. Every returned answer is either the
// exact-dlog-verified emitted terms, a certified non-elementary error, or a typed
// elementary-unsupported error — never an unverified primitive and never a guessed verdict.
//
// A is the log part's numerator and ramification the class r of the residue places being served:
// the pipeline runs on Schultz's eq (4.10) numerator r·A (eq410Numerator), exactly as before. Only
// for r = 1 is that the integrand's own A/D′ at EVERY unramified place, which the residue-divisor
// proofs read (Trager Thm 5.1, printed p.274: the residue at an unramified place is the value of
// (x − x₀)·f). For r > 1 the places of the other classes would be read through r·A, so a lattice
// certificate keeps its typed decline but loses its ResidueDivisorProof. ramification = 0 means the
// class was not positively identified (latticeRamificationClass): the pipeline runs on A, and the
// certificate loses its proof as for r > 1, since the residues may also live at ramified places.
func resolveMixedResidueLatticeOutcome(
	f *AlgebraicFunction,
	Rz *polynomial.PolyOverField,
	A *AlgebraicFunction,
	ramification int,
	DPrime, denomPoly *polynomial.PolyOverField,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
) ([]LogTerm, *verifiedLogPart, error, bool) {
	out := mixedResidueLatticeOutcome(Rz, eq410Numerator(A, ramification), DPrime, denomPoly, f, basis, D, field, 60*time.Second)
	if out.OK && out.NonElementaryCertificate != nil {
		cert := latticeCertificateForRamificationClass(out.NonElementaryCertificate, ramification)
		return nil, nil, &NonElementaryLogPartError{
			Reason:                  fmt.Sprintf("certified_non_elementary_mixed_residue_lattice: %s", cert.Description),
			Status:                  out.Status,
			MixedResidueCertificate: cert,
		}, true
	}
	if out.OK && len(out.EmittedTerms) > 0 {
		proof, verifyStatus, verified, verr := certifyNativeElementaryGeneratorLogTerms(f, out.EmittedTerms, basis, D, field)
		if verr != nil {
			return nil, nil, &ElementaryGeneratorUnsupportedError{
				Reason:      fmt.Sprintf("certified elementary-generator log terms could not be exact-verified: %v", verr),
				Status:      ElementaryGeneratorStatusUnverified,
				Certificate: out.ElementaryCertificate,
			}, true
		}
		if !verified {
			candidate := out.EmittedTerms
			if verifyStatus != ElementaryGeneratorStatusMismatch {
				candidate = nil // unverified shapes are not completion candidates
			}
			return nil, nil, &ElementaryGeneratorUnsupportedError{
				Reason:         fmt.Sprintf("certified elementary-generator log terms were constructed but native emission is blocked by exact derivative gate: %s", verifyStatus),
				Status:         verifyStatus,
				Certificate:    out.ElementaryCertificate,
				CandidateTerms: candidate,
			}, true
		}
		return out.EmittedTerms, proof, nil, true
	}
	// PHASE G: every C_j is exactly torsion and the generators g_j (div(g_j)=n_j·C_j) are
	// CONSTRUCTED and divisor-verified ⇒ the integral is ELEMENTARY with primitive
	// Σ_j (b_j/(n_j·scale_j))·log(g_j), but native emission is not representable for this case.
	// Return a typed elementary-unsupported error (NOT wrapping ErrNonElementaryLogPart): the
	// caller reports an integration failure — never a false non-elementary verdict, never a
	// guessed primitive.
	if out.ElementaryCertificate != nil || out.Status == ElementaryGeneratorStatusCertified || out.Status == "certified_elementary_existence" {
		return nil, nil, &ElementaryGeneratorUnsupportedError{
			Reason:      elementaryGeneratorUnsupportedReason(out.ElementaryCertificate),
			Status:      out.Status,
			Certificate: out.ElementaryCertificate,
		}, true
	}
	return nil, nil, nil, false
}

// isolatedOrbitCertificateKind names which isolated-orbit certificate fired.
type isolatedOrbitCertificateKind int

const (
	// isolatedOrbitClassCertificate: certifyResidueClassNonTorsionDeg2 under residueOrbitLatticeIsolated.
	isolatedOrbitClassCertificate isolatedOrbitCertificateKind = iota
	// isolatedOrbitTracelessCertificate: certifyResidueOrbitTracelessNonTorsion under
	// residueOrbitsTracelessFieldDisjoint.
	isolatedOrbitTracelessCertificate
)

// resolveFiredOrbitNonTorsion decides what a fired isolated-orbit certificate becomes. The
// certificate is a true non-torsion fact about one place class (or the differences of an orbit's
// place classes) but not by itself a proof (audit 2026-10-19), so:
//
//  1. The exact residue-lattice pipeline runs first, as it does when no certificate fires. Its
//     verdicts are decided over the common residue field: emitted and verified log terms, a typed
//     elementary certificate, or a non-elementary certificate that crosses the bridge as a proof
//     when it has one. Any of those is returned as is.
//  2. Otherwise (the pipeline declined, or produced only an unproved certificate), a
//     relation-module argument of residue_orbit_relation_module.go may make the fired fact a
//     proof. The certificate is then returned with that Proof attached.
//  3. Otherwise the outcome stays undecided: the lattice's own typed result when it had one, else
//     the unproved error the certificate always produced.
func resolveFiredOrbitNonTorsion(
	kind isolatedOrbitCertificateKind,
	cert *NonTorsionCertificate,
	unproved *NonElementaryLogPartError,
	f *AlgebraicFunction,
	Rz *polynomial.PolyOverField,
	A *AlgebraicFunction,
	ramification int,
	DPrime, denomPoly *polynomial.PolyOverField,
	factor *polynomial.PolyOverField,
	factors []*polynomial.PolyOverField,
	place kResiduePlace,
	kc *kArith,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	sink *proofSink,
) ([]LogTerm, error) {
	terms, proof, lerr, handled := resolveMixedResidueLatticeOutcome(f, Rz, A, ramification, DPrime, denomPoly, basis, D, field)
	if handled && !isUnprovedNonElementaryVerdict(lerr) {
		sink.set(proof)
		return terms, lerr
	}
	if w, ok := isolatedOrbitRelationWitness(kind, f, Rz, factor, factors, place, kc, basis, D); ok {
		proved := *cert
		proved.Proof = w.Proof
		proved.Relation = w
		mrlDebugf("isolated-orbit certificate proved by %s: %s", w.Proof, w.Description)
		return nil, &NonElementaryLogPartError{
			Reason: fmt.Sprintf("certified non-elementary (%s): %s. The fired certificate supplies the non-torsion class: %s",
				w.Proof, w.Description, cert.Description),
			Status:                "certified_non_elementary_residue_orbit_relation_module",
			NonTorsionCertificate: &proved,
		}
	}
	if handled {
		sink.set(proof)
		return terms, lerr
	}
	return nil, unproved
}

// isolatedOrbitRelationWitness tries the relation-module arguments that apply to the fired
// certificate: the cyclic automorphism of a pure integrand for either kind, then the prime-degree
// argument of that kind.
func isolatedOrbitRelationWitness(
	kind isolatedOrbitCertificateKind,
	f *AlgebraicFunction,
	Rz, factor *polynomial.PolyOverField,
	factors []*polynomial.PolyOverField,
	place kResiduePlace,
	kc *kArith,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
) (*ResidueOrbitRelationWitness, bool) {
	if w, ok := cyclicAutomorphismRelationWitness(f, Rz, basis, D); ok {
		return w, true
	}
	proof := ResidueOrbitProofPrimeDegreeTrace
	if kind == isolatedOrbitTracelessCertificate {
		proof = ResidueOrbitProofPrimeDegreeDisjoint
	}
	return primeDegreeRelationWitness(proof, factor, Rz, factors, place, kc, basis, D)
}

// isUnprovedNonElementaryVerdict reports whether err is a non-elementary log-part error whose typed
// evidence attachTypedLogPartProof would NOT carry across as a proof.
func isUnprovedNonElementaryVerdict(err error) bool {
	var ne *NonElementaryLogPartError
	if !errors.As(err, &ne) {
		return false
	}
	return !ne.carriesProof()
}

// latticeCertificateForRamificationClass returns the certificate the lattice pipeline produced for
// a residue class of ramification r, without its ResidueDivisorProof unless r = 1 (see
// resolveMixedResidueLatticeOutcome). r = 0 is an unidentified class (latticeRamificationClass) and
// loses the proof like r > 1 (Codex review of PR #239): forFactor's fallback 1 is not evidence that
// every place of the residue is unramified. The input is never modified: it may be shared with a cache.
func latticeCertificateForRamificationClass(cert *MixedResidueCertificate, ramification int) *MixedResidueCertificate {
	if cert == nil || ramification == 1 || cert.Proof == "" {
		return cert
	}
	c := *cert
	c.Proof = ""
	return &c
}

// mixedOrbitRescueEntry is one memoized outcome of mixedOrbitLatticeRescue. handled=false records
// "the rescue did not apply, or the candidate verified, or the lattice pipeline declined": in every
// one of those the caller keeps its own assembly, so a re-entry must not re-pay the verification or
// the pipeline.
type mixedOrbitRescueEntry struct {
	terms   []LogTerm
	proof   *verifiedLogPart
	err     error
	handled bool
}

// mixedOrbitRescueCache memoizes mixedOrbitLatticeRescue per (curve, remainder, residue polynomial),
// for the same re-entry reason as soleOrbitRescueCache: the surrounding pipeline re-enters
// IntegrateLogPart with identical inputs (model shifts, retries), and the rescue is a verification
// plus a budgeted lattice construction.
var mixedOrbitRescueCache = struct {
	mu sync.Mutex
	m  map[string]mixedOrbitRescueEntry
}{m: map[string]mixedOrbitRescueEntry{}}

func mixedOrbitRescueLookup(key string) (mixedOrbitRescueEntry, bool) {
	mixedOrbitRescueCache.mu.Lock()
	defer mixedOrbitRescueCache.mu.Unlock()
	e, ok := mixedOrbitRescueCache.m[key]
	return e, ok
}

func mixedOrbitRescueStore(key string, e mixedOrbitRescueEntry) {
	mixedOrbitRescueCache.mu.Lock()
	defer mixedOrbitRescueCache.mu.Unlock()
	if len(mixedOrbitRescueCache.m) >= soleOrbitRescueCacheCap {
		mixedOrbitRescueCache.m = map[string]mixedOrbitRescueEntry{}
	}
	mixedOrbitRescueCache.m[key] = e
}

// nonzeroResidueOrbitCount counts the distinct irreducible factors of R(z) whose roots are nonzero
// residues. A rational root (a linear factor a*z + b with b != 0) is an orbit like any other: it is
// a residue field of degree 1. The bare factor z carries only the zero residues and no logarithm.
func nonzeroResidueOrbitCount(factors []*polynomial.PolyOverField) int {
	var distinct []*polynomial.PolyOverField
	for _, g := range factors {
		if g == nil || g.Degree() < 1 {
			continue
		}
		if g.Degree() == 1 && (g.Const == nil || g.Const.IsZero()) {
			continue
		}
		if containsAssociate(distinct, g) {
			continue
		}
		distinct = append(distinct, g)
	}
	return len(distinct)
}

// latticeRamificationClass is the ramification class to hand the residue lattice for one orbit: the
// class classOf positively identifies, or 0 when it cannot (see latticeCertificateForRamificationClass).
func latticeRamificationClass(p *residueRamificationParts, factor *polynomial.PolyOverField) int {
	if r, ok := p.classOf(factor); ok {
		return r
	}
	return 0
}

// classOf returns the ramification index of the places whose residues are the roots of factor, with
// ok=false when the factor does not divide exactly one ramification part (forFactor answers 1 in
// that case, which conflates "unramified" with "cannot attribute").
func (p *residueRamificationParts) classOf(factor *polynomial.PolyOverField) (int, bool) {
	if p == nil || len(p.parts) == 0 {
		return 1, true
	}
	if factor == nil || factor.Degree() <= 0 {
		return 0, false
	}
	found := 0
	hits := 0
	for r, part := range p.parts {
		if part == nil || part.IsZero() {
			continue
		}
		if _, rem, err := polynomial.PolyDivide(part, factor); err == nil && rem.IsZero() {
			found = r
			hits++
		}
	}
	if hits != 1 || found < 1 {
		return 0, false
	}
	return found, true
}

// sharedNonzeroOrbitClass returns the ramification index r shared by EVERY nonzero-residue orbit of
// R(z), and ok=false when some orbit cannot be attributed to one class or two orbits live in
// different classes. Only then is there ONE eq (4.10) numerator r*A for the whole residue
// polynomial: R(z)'s roots carry the factor r of THEIR class, so a whole-R construction needs the
// nonzero ones to agree. The zero residue z^m may come from other classes (the branch primes of a
// Hermite remainder carry only residue 0), so the bare factor z is not consulted.
func (p *residueRamificationParts) sharedNonzeroOrbitClass(factors []*polynomial.PolyOverField) (int, bool) {
	shared := 0
	for _, g := range factors {
		if g == nil || g.Degree() < 1 {
			continue
		}
		if g.Degree() == 1 && (g.Const == nil || g.Const.IsZero()) {
			continue
		}
		r, ok := p.classOf(g)
		if !ok {
			return 0, false
		}
		if shared == 0 {
			shared = r
		} else if shared != r {
			return 0, false
		}
	}
	if shared == 0 {
		return 0, false
	}
	return shared, true
}

// mixedOrbitLatticeRescue routes the WHOLE residue polynomial through the Schultz residue-lattice
// pipeline when the per-orbit assembly is a verified mismatch (Ferratica-y7kl).
//
// Applies only when ALL of the following hold, and otherwise reports handled=false without any
// exact work beyond the cheap structural tests:
//   - finite poles (no derivation-denominator poles), tower degree >= 3, and a genus-1 cubic radical
//     (placeReductionModelAvailable: the Weierstrass model the lattice pipeline runs on exists);
//   - R(z) has at least two distinct nonzero-residue orbits, a rational nonzero root counting as an
//     orbit (Trager Ch.5 §5.2, printed p.276: the Q-basis runs over all residues);
//   - every nonzero-residue orbit lives in ONE ramification class r, so eq (4.10) gives ONE
//     numerator r*A for the whole polynomial (unramified: r = 1 and the numerator is A itself; the
//     branch primes of a Hermite remainder carry only the zero residue and do not count);
//   - the residues at the places over x = infinity are PROVED zero, the same hypothesis the other
//     lattice reroutes assume (the finite lattice is then the whole residue set);
//   - the assembled candidate is a VERIFIED mismatch of the exact derivative gate.
//
// A decline of the pipeline (handled=false) is never a verdict: the caller keeps its assembly.
// candidateProof is non-nil only when the assembled candidate was itself PROVED to differentiate to
// f exactly, so the caller can pass that capability on instead of repeating the proof.
func mixedOrbitLatticeRescue(
	f *AlgebraicFunction,
	terms []LogTerm,
	Rz *polynomial.PolyOverField,
	A *AlgebraicFunction,
	DPrime, denomPoly *polynomial.PolyOverField,
	factors []*polynomial.PolyOverField,
	ramParts *residueRamificationParts,
	infinityResidues *infinityResidueProbe,
	usedDerivDenom bool,
	basis *IntegralBasis,
	D *polynomial.DiffOperator,
	field *polynomial.DifferentialField,
	sink *proofSink,
) (rescued []LogTerm, candidateProof *verifiedLogPart, rerr error, handled bool) {
	if usedDerivDenom || f == nil || f.Rep == nil || A == nil || Rz == nil || Rz.Var == "" ||
		basis == nil || basis.Extension == nil || basis.Extension.MinimalPoly == nil ||
		basis.Extension.MinimalPoly.Degree() < 3 || nonzeroResidueOrbitCount(factors) < 2 {
		return nil, nil, nil, false
	}
	// The lattice pipeline is the genus-1 machinery (a Weierstrass model of y^D = M(x) is what its
	// torsion and non-torsion certificates run on). Without a model for this curve, whether the Q-model
	// or the per-prime cubic model of placeReductionModelAvailable, it can only decline, so the
	// verification and the lattice build below would be pure cost on every higher-genus multi-orbit
	// remainder that reaches this point.
	if !placeReductionModelAvailable(basis.Extension) {
		return nil, nil, nil, false
	}
	r, oneClass := ramParts.sharedNonzeroOrbitClass(factors)
	if !oneClass {
		mrlDebugf("mixed-orbit rescue: the nonzero residue orbits do not share one ramification class; no single eq (4.10) numerator, not attempted")
		return nil, nil, nil, false
	}
	// The probe costs deg+1 norms, so it is the last structural conjunct.
	if infinityResidues == nil || infinityResidues.hasNonzeroResidues() {
		return nil, nil, nil, false
	}
	// The key names the extension OBJECT, not just its printed minimal polynomial. The cached terms
	// and the error's CandidateTerms are AlgebraicFunctions bound to one *AlgebraicExtension, and
	// AlgebraicFunction.Add compares extensions by pointer. The pipeline re-enters with a freshly
	// built extension that prints identically (the point-at-infinity shift re-integrates the
	// moved model), so a string-only key handed back terms from the previous object and the caller's
	// completion panicked with "cannot add elements from different extensions"
	// ((1-x^3)^(1/3)/(1-x), TestReflectedCubicRadicalPairsBothIntegrate).
	//
	// This memo stays pointer-keyed instead of re-binding (as soleOrbitRescueCache and
	// multiOrbitRebuildCache do, rescue_memo_rebind.go) because its values include errors and
	// certificates whose extension-bound content cannot be rebuilt generically. The key ALSO carries
	// the full presentation signature, which adds the constant field the strings omit: the same
	// printed name is a free parameter in one integration and an algebraic constant in another, and
	// those relations live in the DifferentialField, not in f.Rep (Ferratica-of4t).
	key := mixedOrbitRescueKey(f, Rz, basis, D, field)
	if cached, hit := mixedOrbitRescueLookup(key); hit {
		if cached.handled {
			sink.set(cached.proof)
		}
		return cached.terms, nil, cached.err, cached.handled
	}
	proof, verified, mismatch, verr := certifyLogPartDerivative(f, terms, basis, D, field)
	if verr != nil || !mismatch {
		// Either the candidate IS the complete log part (verified), or the exact gate could not
		// decide: nothing to rescue. A verified candidate's proof is passed on; a re-entry finds the
		// memo and lets the caller's own gate run, exactly as before this rescue existed.
		mixedOrbitRescueStore(key, mixedOrbitRescueEntry{})
		if verified {
			return nil, proof, nil, false
		}
		return nil, nil, nil, false
	}
	// REDUCED FORM FIRST (Ferratica-8nqp). When every nonzero orbit's residue divisor D_z
	// has a principal multiple l_j·D_z on its own, the log part is ONE term per orbit over that
	// orbit's own field, Σ (z/l_j)·log u_j with div(u_j) = l_j·D_z − poles at infinity — the
	// minimal form, which the lattice pipeline below only reaches over the common residue field.
	// Unramified places only (r = 1: the branch blocks decline a ramified one). The per-orbit
	// generators are CANDIDATES; the assembled sum is accepted only by the exact derivative gate
	// (a rational root is an orbit over K = Q, P linear). Any miss falls through unchanged, and a
	// decline is never a verdict.
	//
	// A verified MISMATCH of the assembled per-orbit sum is completed before the lattice is tried
	// (Ferratica-nxwwc): the generators have poles at the places over x = ∞ and so carry
	// residues there (Trager Ch.5 §5.1, printed p.272), the remainder f − dS has none at the finite
	// places, and kReducedOrbitLogPart adds the infinity-divisor block of that remainder, again
	// accepting the SUM only through the exact derivative gate. This is what keeps the integrals of
	// (a·x + b)/((x + 1)·y) on y^3 = x^3 + 2 off the lattice pipeline, whose exact verification of
	// the degree-6 terms it builds there did not terminate (that arithmetic is
	// Ferratica-32hws).
	if r == 1 {
		if rterms, rproof, rok := kReducedOrbitLogPart(f, factors, A, DPrime, denomPoly, basis, D, field); rok {
			mrlDebugf("mixed-orbit rescue: reduced per-orbit log part (%d terms) verified exactly", len(rterms))
			mixedOrbitRescueStore(key, mixedOrbitRescueEntry{terms: rterms, proof: rproof, handled: true})
			sink.set(rproof)
			return rterms, nil, nil, true
		}
	}
	mrlDebugf("mixed-orbit rescue: assembled candidate (%d terms) is a verified mismatch; %d nonzero residue orbit(s), class r=%d; routing the whole R(z) through the residue lattice",
		len(terms), nonzeroResidueOrbitCount(factors), r)
	lterms, lproof, lerr, lhandled := resolveMixedResidueLatticeOutcome(
		f, Rz, A, r, DPrime, denomPoly, basis, D, field)
	// The candidate is a verified mismatch and the lattice did not decide the integral: for a pure
	// integrand, one certified non-torsion fibre class from any orbit decides it (residue_fibre_proof.go).
	if !lhandled || isUnprovedNonElementaryVerdict(lerr) {
		if pe, okPF := pureFibreRelationProof(pureFibreLogPartData{
			f: f, A: A, Rz: Rz, factors: factors, ramParts: ramParts,
			DPrime: DPrime, denomPoly: denomPoly, basis: basis, D: D, field: field,
		}); okPF {
			mixedOrbitRescueStore(key, mixedOrbitRescueEntry{err: pe, handled: true})
			return nil, nil, pe, true
		}
	}
	mixedOrbitRescueStore(key, mixedOrbitRescueEntry{terms: lterms, proof: lproof, err: lerr, handled: lhandled})
	if !lhandled {
		return nil, nil, nil, false
	}
	sink.set(lproof)
	return lterms, nil, lerr, true
}

// polyOverFieldHasNonzeroRoot reports whether p has a root other than 0 — i.e. p is not a
// constant multiple of a power of its variable (deg > valuation).
func polyOverFieldHasNonzeroRoot(p *polynomial.PolyOverField) bool {
	if p == nil || p.IsZero() || p.Degree() < 1 {
		return false
	}
	if p.Const != nil && !p.Const.IsZero() {
		return true // nonzero constant term with degree >= 1
	}
	trailing := -1
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if trailing == -1 || t.Exp < trailing {
			trailing = t.Exp
		}
	}
	return trailing >= 0 && p.Degree() > trailing
}

func residueFactorDegreeSummary(factors []*polynomial.PolyOverField) string {
	if len(factors) == 0 {
		return "degrees=[]"
	}
	degrees := make([]string, 0, len(factors))
	forms := make([]string, 0, len(factors))
	for _, f := range factors {
		deg := 0
		if f != nil {
			deg = f.Degree()
			forms = append(forms, compactAlgebraicTraceFormula(f.String()))
		} else {
			forms = append(forms, "<nil>")
		}
		degrees = append(degrees, fmt.Sprintf("%d", deg))
	}
	return "degrees=[" + strings.Join(degrees, ",") + "]; factors=[" + strings.Join(forms, "; ") + "]"
}

// --- Coefficient-field arithmetic for the quadratic-radical logarithmic constructor ---
//
// The arcsinh/arcsin constructor below works on y² = A·x² + B·x + C. Its mathematics is exact
// for A, B, C in any constant field k, but the original implementation extracted them as
// *big.Rat, which is unable to represent a coefficient carrying a symbolic parameter
// (y² = a² - x²). Worse, the extraction sits behind PolyMV's canonical variable ordering: the
// PolyMV for a² - x² has main variable "a", so a p.Var == baseVar test finds NO x² coefficient
// at all. The caller then GUESSED A = 1 when the true value was -1, built the A = +1 logarithm
// log(y+x) instead of the arcsin, and the downstream exactness check rejected it -- reported to
// the user as a false "non-elementary" verdict.
//
// These helpers extract and take square roots in k instead.

// radicandQuadraticCoeffsInK expands g as A·v² + B·v + C with A, B, C in the coefficient field.
// ok=false means g is not quadratic in v, or is not a polynomial in v.
func radicandQuadraticCoeffsInK(
	g *polynomial.RationalFunc,
	v string,
) (A, B, C *polynomial.RationalFunc, ok bool) {
	if g == nil || g.IsZero() || g.Den == nil || !g.Den.IsOne() {
		return nil, nil, nil, false
	}
	pof, err := polynomial.PolyMVToPolyOverFieldByVar(g.Num, v)
	if err != nil || pof == nil {
		return nil, nil, nil, false
	}
	if pof.Degree() != 2 {
		return nil, nil, nil, false
	}
	coeff := func(exp int) *polynomial.RationalFunc {
		acc := polynomial.NewRationalZero()
		if exp == 0 && pof.Const != nil {
			acc = acc.Add(pof.Const)
		}
		for t := pof.Head; t != nil; t = t.Next {
			if t.Exp == exp && t.Coeff != nil {
				acc = acc.Add(t.Coeff)
			}
		}
		return acc
	}
	A, B, C = coeff(2), coeff(1), coeff(0)
	if A == nil || A.IsZero() {
		return nil, nil, nil, false
	}
	return A, B, C, true
}

// exactSquareRootInK returns s with s² = r, as an element of the coefficient field.
// ok=false means r is not a square in k (which includes every negative rational).
func exactSquareRootInK(r *polynomial.RationalFunc) (*polynomial.RationalFunc, bool) {
	if r == nil {
		return nil, false
	}
	if r.IsZero() {
		return polynomial.NewRationalZero(), true
	}
	num, ok := exactSquareRootPolyMV(r.Num)
	if !ok {
		return nil, false
	}
	den, ok := exactSquareRootPolyMV(r.Den)
	if !ok || den == nil || den.IsZero() {
		return nil, false
	}
	return polynomial.NewRationalFunc(num, den).Simplify(), true
}

// exactSquareRootPolyMV returns q with q² = p.
//
// p factors as c·Π s_i^i over its main variable (squarefree decomposition), EXACTLY: Squarefree's
// element 0 is the unit that makes p = c·Π s_i^i hold (Ferratica-ol8n; before that fix it
// was only the gcd content and the product was off by the leftover unit, so this function returned
// q with q² = 4p for p = (2a+1)², and an arbitrary sign for p = -(a-1)²). The even-multiplicity
// part contributes Π s_i^{i/2} directly; any s_i of POSITIVE degree with i odd blocks the root.
// What is left is free of the main variable, so the test recurses into the coefficient ring,
// removing one variable per level.
func exactSquareRootPolyMV(p *polynomial.PolyMV) (*polynomial.PolyMV, bool) {
	if p == nil {
		return nil, false
	}
	if p.IsZero() {
		return polynomial.NewPolyZero(), true
	}
	if p.Var == "" {
		if p.Const == nil {
			return nil, false
		}
		s := ratSqrt(p.Const)
		if s == nil {
			return nil, false
		}
		return polynomial.NewPolyConst(s), true
	}

	pof, err := polynomial.PolyMVToPolyOverFieldByVar(p, p.Var)
	if err != nil || pof == nil {
		return nil, false
	}
	factors, err := polynomial.Squarefree(pof)
	if err != nil || len(factors) == 0 {
		return nil, false
	}

	root := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	residual := polynomial.NewPolyOverFieldConst(polynomial.NewRationalOne())
	if factors[0] != nil && !factors[0].IsZero() {
		if factors[0].Degree() > 0 {
			return nil, false // content must be free of the main variable
		}
		residual = residual.Mul(factors[0])
	}
	for i := 1; i < len(factors); i++ {
		fac := factors[i]
		if fac == nil || fac.IsZero() {
			continue
		}
		if fac.Degree() == 0 {
			// A constant squarefree part: fold the whole power into the coefficient ring.
			residual = residual.Mul(polynomial.PolyPow(fac, i))
			continue
		}
		if i%2 != 0 {
			return nil, false // odd multiplicity on a genuine factor: not a square
		}
		root = root.Mul(polynomial.PolyPow(fac, i/2))
	}

	if residual.Degree() != 0 {
		return nil, false
	}
	residualK := polynomial.NewRationalOne()
	if residual.Const != nil {
		residualK = residual.Const
	}
	residualRoot, ok := exactSquareRootInK(residualK)
	if !ok {
		return nil, false
	}
	// p = residualK · Π s_i^i, so q = residualRoot · root over K = Q(other variables). Neither
	// factor need be a polynomial in the other variables on its own: p = (b·a + 1)² with main
	// variable a has root = b²·a + b and residualK = 1/b², residualRoot = 1/b, and only their
	// product b·a + 1 is a polynomial. By Gauss's lemma over the UFD A = Q[b] (Lang, Algebra, GTM
	// 211, Ch. IV Sec 2 Thm 2.1, p.181: cont(fg) = cont(f) cont(g)) a polynomial p in A[a] that is
	// a square q² in K[a] has cont(p) = cont(q)², and a UFD is integrally closed, so cont(q) is in
	// A and q is in A[a]. The product therefore converts exactly; ToPolyMVOK declining is the only
	// way this tail can fail, and it is a decline, never a dropped denominator
	// (Ferratica-ol8n, replacing the old guard that declined whenever residualRoot had a
	// denominator).
	q, ok := root.Mul(polynomial.NewPolyOverFieldConst(residualRoot)).ToPolyMVOK()
	if !ok || q == nil {
		return nil, false
	}
	return q, true
}

// polyOverFieldCoeffsInConstantsOfVar reports whether every coefficient of p, viewed as a
// polynomial in varName, lies in K(varName) where K is the CONSTANT field of the differential
// field — i.e. the only non-constant symbol a coefficient may mention is varName itself.
//
// Trager Ch. 5, §5.2 (printed p.276) states the requirement this replaces:
//
//	"In general however the coefficients of R will come from some finitely generated
//	 extension of Q. This occurs when the integrand contains additional parameters or
//	 algebraic numbers. Let K be the field generated by the coefficients of R."
//
// So a residue polynomial whose coefficients involve a symbolic parameter is a documented,
// supported case, not an unsupported one — the constant field is K = Q(params), not Q. The
// older polyOverFieldCoeffsInQOfVar demanded K = Q and so declined the whole parametric
// family (e.g. P(z) = -a*z^3 + 1 from int 1/(x*(a+b*x)^(1/3)) dx).
//
// The distinction that MUST be preserved is between a constant and a field variable. Trager's
// residues are constants; a "residue" coefficient that mentions the base variable x or an
// extension variable y is a genuine defect, and it is also what the downstream Euclidean
// inversion cannot represent (see the diffMod guard in constructAlgArgumentFromLinearDenominator).
// So this predicate admits a symbol only when it is a constant: not the base variable, not the
// algebraic extension variable, not a variable of the extension tower, and not a variable
// carrying a nonzero derivation.
func polyOverFieldCoeffsInConstantsOfVar(
	p *polynomial.PolyOverField,
	varName string,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !rationalFuncInConstantsOfVar(p.Const, varName, ext, field) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !rationalFuncInConstantsOfVar(t.Coeff, varName, ext, field) {
			return false
		}
	}
	return true
}

func rationalFuncInConstantsOfVar(
	r *polynomial.RationalFunc,
	varName string,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) bool {
	if r == nil || r.IsZero() {
		return true
	}
	return polyMVInConstantsOfVar(r.Num, varName, ext, field) &&
		polyMVInConstantsOfVar(r.Den, varName, ext, field)
}

func polyMVInConstantsOfVar(
	p *polynomial.PolyMV,
	varName string,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) bool {
	for v := range polyMVVars(p) {
		if v == varName {
			continue
		}
		if !isConstantSymbol(v, ext, field) {
			return false
		}
	}
	return true
}

// isConstantSymbol reports whether v denotes a constant of the differential field — a symbolic
// parameter such as the a and b of int 1/(x*(a+b*x)^(4/3)) dx — as opposed to the integration
// variable or a generator of the extension tower.
//
// The test is deliberately conservative: a symbol qualifies only if it is positively known not
// to be a field variable. An unrecognised symbol carrying no derivation is a parameter, which is
// how parameters actually reach here (the field builder registers derivations only for the base
// and extension variables), but anything the field does know as a variable is rejected.
func isConstantSymbol(v string, ext *AlgebraicExtension, field *polynomial.DifferentialField) bool {
	if v == "" {
		return false
	}
	if ext != nil && (v == ext.BaseVar || v == ext.ExtVar) {
		return false
	}
	if field == nil {
		return false
	}
	if v == field.BaseVar {
		return false
	}
	for _, e := range field.Extensions {
		if e != nil && e.Var == v {
			return false
		}
	}
	if field.DerivOp != nil {
		if d, ok := field.DerivOp.VarDeriv[v]; ok && d != nil && !d.IsZero() {
			return false
		}
	}
	return true
}

// branchPlaceHasProvablyZeroResidue reports whether the integrand summand A provably has residue
// zero at every place above x = root, on a simple unnested radical model y^n = F(x).
//
// Trager Ch. 5 sets this up in two steps. §5.3 (printed p.277) states the standing hypothesis of
// the divisor construction:
//
//	"In order to simplify matters we will also assume that all places centered above roots
//	 of D are not branch places."
//
// and §5.4 (printed pp.278-279) discharges it for exactly this model class:
//
//	"If the integrand involves only a single unnested radical, then we claim this assumption
//	 is guaranteed. In this case the defining polynomial for our function field is of the form
//	 Y^n = F(x) ... Thus with simple radicals we never have nonzero residues at branch places."
//
// Trager argues it from the order count k*r + r - 1 + j = -1, which forces the branch index r to
// divide j while 0 < j < r. The check below is that argument carried out exactly, and stated so
// it also covers the summands his reduction sets aside. Above a root of F of multiplicity m, with
// g = gcd(n,m), the ramification index is
//
//	e = n/g,   ord_p(x - root) = e,   ord_p(y) = m/g,   ord_p(dx) = e - 1.
//
// A coefficient G(x) has ord_p(G) divisible by e, so every exponent in the Laurent expansion of
// G(x)*y^i*dx at p is congruent to i*(m/g) + (e-1) modulo e. A nonzero residue needs the exponent
// -1 to occur, i.e.
//
//	i*(m/g) + (e - 1) == -1  (mod e)   <=>   e | i*(m/g).
//
// So the residue is provably zero exactly when e does not divide i*(m/g), and that is required
// here of EVERY y-power present in A. The i = 0 summand is deliberately not exempt: a purely
// rational G(x)dx does satisfy e | 0 and can carry a genuine residue at a branch place, so an
// A with a nonzero constant term is never skipped.
//
// Callers use this to drop a place from a NONZERO residue orbit's log argument. That is sound
// because the roots of an irreducible P of degree > 1 are all nonzero (z | P would force
// P = z), so a place with residue zero can never be one of them.
func branchPlaceHasProvablyZeroResidue(
	A *AlgebraicFunction,
	ext *AlgebraicExtension,
	root *polynomial.RationalFunc,
	linearFactor *polynomial.PolyOverField,
) bool {
	if A == nil || A.Rep == nil || ext == nil || ext.MinimalPoly == nil || root == nil {
		return false
	}
	if linearFactor == nil || linearFactor.Degree() != 1 {
		return false
	}

	// The model must be a single unnested radical y^n = F(x): Trager's hypothesis.
	radicand, n, ok := isSimpleRadical(ext.MinimalPoly, ext)
	if !ok || n < 2 || radicand == nil || radicand.IsZero() {
		return false
	}
	// F must be finite and nonzero in its denominator at the root, or "multiplicity of the
	// root in F" is not the quantity computed below.
	den, err := evalRationalFuncNumeratorAt(radicand.Den, ext.BaseVar, root)
	if err != nil || den == nil || den.IsZero() {
		return false
	}

	m, ok := rootMultiplicity(radicand.Num, ext.BaseVar, linearFactor, root)
	if !ok || m <= 0 {
		return false // not a zero of F, so not a branch place of this model
	}

	return residueExponentsMissMinusOne(A, n, m)
}

// residueExponentsMissMinusOne is the exponent test above for a root of multiplicity m of the radicand of
// y^n = F: A has no constant term, at least one y-power, and every y-power fails e | i*(m/g).
func residueExponentsMissMinusOne(A *AlgebraicFunction, n, m int) bool {
	if A.Rep.Const != nil && !A.Rep.Const.IsZero() {
		return false // the i = 0 summand always satisfies e | 0
	}
	return A.Rep.Head != nil && yPowersMissMinusOne(A.Rep, n, m)
}

// yPowersMissMinusOne reports that every y-power i >= 1 of rep fails e | i*(m/g), with g = gcd(n, m) and
// e = n/g > 1; the constant term is not looked at.
func yPowersMissMinusOne(rep *polynomial.PolyOverField, n, m int) bool {
	g := gcdInt(n, m)
	e := n / g
	if e <= 1 {
		return false // unramified: this is not a branch place at all
	}
	for t := rep.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() && (t.Exp*(m/g))%e == 0 {
			return false
		}
	}
	return true
}

// branchPrimeHasProvablyZeroResidue reports that A/D dx has residue zero at every place over the roots of
// a prime of any degree that divides the radicand, such as x^2+2 for y^3 = (x^2+1)*(x^2+2)^2.
//
// The order count above is the same at each root of the prime when all of them have the same multiplicity
// m in F, which holds when the prime is squarefree and prime to F/prime^m, and when F's denominator does
// not vanish there. Those conditions are certified by nonzero resultants, over Q only (a gcd over
// algebraic constants can miss a factor); anything else keeps the caller's path.
//
// The y^0 summand G(x)/D(x) dx is the one the count cannot exclude. At a place of ramification e over a
// root r its residue is e*res_{x=r}(G/D dx), so it is zero wherever G/D, in lowest terms, has no pole at
// r. For D(atan(x*((x^2+1)/(x^2+2))^(1/3))) the prime x^2+2 divides G, and that summand is regular there.
func branchPrimeHasProvablyZeroResidue(A *AlgebraicFunction, ext *AlgebraicExtension, prime, D *polynomial.PolyOverField) bool {
	if A == nil || A.Rep == nil || A.Rep.IsZero() || ext == nil || ext.MinimalPoly == nil || prime == nil || prime.Degree() < 1 {
		return false
	}
	radicand, n, ok := isSimpleRadical(ext.MinimalPoly, ext)
	if !ok || n < 2 || radicand == nil || radicand.IsZero() {
		return false
	}
	x := ext.BaseVar
	primeRF, err := polynomial.PolyOverFieldToRationalFuncMultivariate(prime)
	if err != nil || !rationalFuncInQOfVar(primeRF, x) || !polyMVInQOfVar(radicand.Num, x) || !polyMVInQOfVar(radicand.Den, x) {
		return false
	}
	coprime := func(a *polynomial.PolyOverField) bool {
		if a == nil || a.IsZero() {
			return false
		}
		if a.Degree() == 0 {
			return true
		}
		r, err := polynomial.Resultant(a, prime)
		return err == nil && r != nil && !r.IsZero()
	}
	if prime.Degree() > 1 && !coprime(formalDerivativePolyOverField(prime)) {
		return false
	}
	if !coprime(polynomial.PolyMVToPolyOverField(radicand.Den, x)) {
		return false
	}
	rest := polynomial.PolyMVToPolyOverField(radicand.Num, x)
	m := 0
	for rest != nil && rest.Degree() >= prime.Degree() {
		quo, rem, err := polynomial.PolyDivide(rest, prime)
		if err != nil || quo == nil || rem == nil || !rem.IsZero() {
			break
		}
		m++
		rest = quo
	}
	if m == 0 || !coprime(rest) {
		return false
	}
	if c := A.Rep.Const; c != nil && !c.IsZero() {
		if D == nil || D.IsZero() {
			return false
		}
		den, err := polynomial.PolyOverFieldToRationalFuncMultivariate(D)
		if err != nil || den == nil || den.IsZero() {
			return false
		}
		summand := c.Div(den).Simplify()
		if !polyMVInQOfVar(summand.Den, x) || !coprime(polynomial.PolyMVToPolyOverField(summand.Den, x)) {
			return false
		}
	}
	return yPowersMissMinusOne(A.Rep, n, m)
}

// rootMultiplicity returns the multiplicity of root in p, by exact division by the linear
// factor that carries it. It reports false if p is nonzero at the root or the division is not
// exact, so a caller can never mistake "not a root" for "multiplicity zero".
func rootMultiplicity(
	p *polynomial.PolyMV,
	baseVar string,
	linearFactor *polynomial.PolyOverField,
	root *polynomial.RationalFunc,
) (int, bool) {
	if p == nil || p.IsZero() {
		return 0, false
	}
	q := polynomial.PolyMVToPolyOverField(p, baseVar)
	if q == nil || q.IsZero() || q.Degree() <= 0 {
		return 0, false
	}
	mult := 0
	for q.Degree() > 0 {
		val, err := evalPolyOverFieldAtRF(q, baseVar, root)
		if err != nil || val == nil || !val.IsZero() {
			break
		}
		quo, rem, err := polynomial.PolyDivide(q, linearFactor)
		if err != nil || quo == nil || rem == nil || !rem.IsZero() {
			break
		}
		mult++
		q = quo
	}
	return mult, mult > 0
}

// evalRationalFuncNumeratorAt evaluates a PolyMV at baseVar = value.
func evalRationalFuncNumeratorAt(
	p *polynomial.PolyMV,
	baseVar string,
	value *polynomial.RationalFunc,
) (*polynomial.RationalFunc, error) {
	if p == nil || p.IsZero() {
		return polynomial.NewRationalZero(), nil
	}
	q := polynomial.PolyMVToPolyOverField(p, baseVar)
	if q == nil {
		return nil, fmt.Errorf("evalRationalFuncNumeratorAt: conversion failed")
	}
	return evalPolyOverFieldAtRF(q, baseVar, value)
}

// parametricOrbitGcdConstructionIsSound decides whether a residue orbit whose coefficients lie in
// the constant field K rather than in Q may use the branch-distinguishing gcd construction.
//
// TWO CONDITIONS, and both come from Trager Chapter 5.
//
// The first is §5.2, printed p.276: K is "the field generated by the coefficients of R", and
// parameters in those coefficients are explicitly anticipated ("This occurs when the integrand
// contains additional parameters or algebraic numbers"). So a parametric orbit is legitimate, and
// polyOverFieldCoeffsInConstantsOfVar checks it is genuinely parametric — constants only, never
// the base variable or an extension generator.
//
// The second is §5.3, printed p.277, and it is why this is not simply the first condition:
//
//	"But unless the function field happens to be genus 0, we are not guaranteed that the
//	 notion of gcd is well defined. We will work instead with the ideal generated by these
//	 two functions over the ring of integral algebraic functions."
//
// The whole construction below is a gcd, so Trager warrants it only at genus 0. Above genus 0 it
// can return an argument whose divisor is not the one wanted, and the caller then spends
// unbounded effort in RischDEAlgebraic trying to close a remainder that no G can close. That is
// not hypothetical: int (-a+x-s)/((-a+x+s)*sqrt((-a+x)*(1+x^2))) dx with a and s INDEPENDENT is
// non-elementary and sits on the genus-1 curve y^2 = (x-a)(1+x^2); admitting its orbit
// (a^2-2sa+s^2+1)z^2 + 4s made the integrator stop terminating instead of returning that verdict
// (TestGPE6IndependentRadicalParameterIsNotFalselyElementary). The genus-0 members of the
// parametric linear-radical family — y^q = a+b*x and friends, all rational curves — are exactly
// the ones the construction handles, and they are what this predicate admits.
//
// The genus test is applied ONLY to the newly admitted parametric orbits. Orbits with rational
// coefficients keep going through polyOverFieldCoeffsInQOfVar untouched, so no result that
// predates this predicate can change, whatever its genus.
func parametricOrbitGcdConstructionIsSound(
	P *polynomial.PolyOverField,
	ext *AlgebraicExtension,
	field *polynomial.DifferentialField,
) bool {
	if P == nil || ext == nil {
		return false
	}
	if !polyOverFieldCoeffsInConstantsOfVar(P, P.Var, ext, field) {
		return false
	}
	return modelIsRationalSimpleRadical(ext)
}

// modelIsRationalSimpleRadical reports whether the model is y^n = F(x) with F LINEAR in x, which
// is a rational curve — genus 0 — and therefore a function field in which Trager's gcd-based log
// argument is well defined (§5.3, p.277).
//
// The certificate is elementary and needs no genus machinery: if F = c1*x + c0 with c1 != 0 and
// both coefficients constant, then x = (y^n - c0)/c1, so K(x,y) = K(y) is rational of genus 0.
// Every degree-zero divisor on it is principal, which is exactly the guarantee §5.3 says the gcd
// construction lacks in general.
//
// GenusFull is deliberately NOT used here. It answers 0 for y^2 = (x-a)(x^2+1), a genus-1 curve,
// once the coefficients carry a symbolic parameter — a pre-existing defect in the parametric case
// that would silently re-admit exactly the integrand this predicate has to exclude. A criterion
// that is checkable by inspection cannot be wrong in that way.
func modelIsRationalSimpleRadical(ext *AlgebraicExtension) bool {
	if ext == nil || ext.MinimalPoly == nil || ext.BaseVar == "" {
		return false
	}
	radicand, n, ok := isSimpleRadical(ext.MinimalPoly, ext)
	if !ok || n < 2 || radicand == nil || radicand.IsZero() {
		return false
	}
	if radicand.Den == nil || !radicand.Den.IsOne() {
		return false
	}
	F := polynomial.PolyMVToPolyOverField(radicand.Num, ext.BaseVar)
	if F == nil || F.Degree() < 1 || F.Degree() > 2 || (F.Degree() == 2 && n != 2) {
		return false
	}
	// Both coefficients must be constants: a "linear" F whose slope still involves the extension
	// variable would not give the parameterization above.
	lc := F.LeadingCoeff()
	if lc == nil || lc.IsZero() {
		return false
	}
	return polyOverFieldCoeffsMentionNoFieldVariable(F, ext)
}

// polyOverFieldCoeffsMentionNoFieldVariable checks every coefficient of F mentions no field
// variable at all: symbolic parameters are fine, the base and extension variables are not.
func polyOverFieldCoeffsMentionNoFieldVariable(F *polynomial.PolyOverField, ext *AlgebraicExtension) bool {
	if F == nil {
		return false
	}
	check := func(r *polynomial.RationalFunc) bool {
		if r == nil || r.IsZero() {
			return true
		}
		for _, v := range []*polynomial.PolyMV{r.Num, r.Den} {
			for name := range polyMVVars(v) {
				if ext != nil && (name == ext.BaseVar || name == ext.ExtVar) {
					return false
				}
			}
		}
		return true
	}
	if !check(F.Const) {
		return false
	}
	for t := F.Head; t != nil; t = t.Next {
		if !check(t.Coeff) {
			return false
		}
	}
	return true
}
