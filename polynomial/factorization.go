package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"sort"
)

// FactorUnivariateQ factors a univariate polynomial over Q into irreducible factors over Q.
//
// FACTOR LIST CONVENTION (Ferratica-4r0j). The list is [kappa?, factors...] and its
// product is f EXACTLY:
//
//   - kappa, the sign and the rational content of f together with every scalar the layers'
//     integer factors do not carry (Squarefree's own layer scalars are exact since
//     Ferratica-ol8n, so it no longer loses any), is a SEPARATE constant factor at
//     index 0, present iff kappa != 1. It is
//     kappa = f / prod(non-constant factors), so FactorUnivariateQ(-x^3+2) = [-1, x^3-2] and
//     FactorUnivariateQ(-(1/2)(x-1)(x-2)(x-3)) = [-1/2, x-2, x-1, x-3]. (MCA, von zur Gathen and
//     Gerhard, Modern Computer Algebra, Algorithm 15.5 step 1 moves the sign of a negative
//     leading coefficient into the constant; Algorithms 15.2/15.19 require lc > 0 on input.)
//   - each squarefree layer's positive rational scalar (content of the layer over its denominator)
//     is folded into that layer's FIRST factor;
//   - every factor is repeated by its multiplicity; the non-constant factors are as the layers
//     produce them (a factor may carry a negative leading coefficient: Squarefree returns the
//     multiplicity-2 layer of -(x-1)^2 (x-2) as -x+1, and the degree-2 fast path
//     factorQuadraticOverQ keeps the sign in its SECOND factor: -(x-1)(x-2) = [x-1, -x+2]).
//
// The product is verified end to end before the list is returned: an integer proportionality
// test of the product of the integer factors against f (factorProductInvariant.constantFactor).
// A constant or zero input is returned as the one-element list [f].
//
// Callers that count factors must count NON-CONSTANT factors (Degree() >= 1): the constant factor
// is not a factor of interest for place counts, residue degrees or irreducibility tests.
//
// NOT ALWAYS INTO IRREDUCIBLES (Ferratica-peu9). Two exits return a factor that is not
// proven irreducible, with err == nil: a unit binomial ±z^n ± 1 of degree n >= 32 is returned
// unfactored (deliberate, for ResidueReduce), and the bounded LLL tier's step-10 cofactor. (The
// peu9 audit found a third, the trace-pruned recombination tier under-splitting NON-monic input;
// Ferratica-86wt closed it, that tier is complete for non-monic input.) Code that reads
// factors as places, residue fields, residue degrees, place counts or irreducibility verdicts must
// use FactorUnivariateQCertified (factorization_certified.go) instead.
func FactorUnivariateQ(f *PolyOverField) ([]*PolyOverField, error) {
	return FactorUnivariateQWithOptions(f, FactorizationOptions{})
}

// FactorUnivariateQWithTracer is FactorUnivariateQ but emits progress updates to tracer
// during expensive sub-steps (mod-p factorization, Hensel lifting, recombination).
//
// This is intended for trace-mode integrations where factoring can take a long time.
func FactorUnivariateQWithTracer(f *PolyOverField, tracer Tracer) ([]*PolyOverField, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	return FactorUnivariateQWithOptions(f, FactorizationOptions{Tracer: tracer})
}

// FactorUnivariateQWithOptions is FactorUnivariateQ under a caller-supplied resource contract
// (Ferratica-t5xp).
//
// With opts.WorkBudget == 0 this is byte-for-byte the historic behaviour: unlimited work. Above
// zero, the factorization is metered in bit-operations and DECLINES with an error wrapping
// ErrFactorizationWorkBudget once the budget is spent.
//
// EXHAUSTION IS AN ERROR, NEVER AN UNDER-FACTORIZATION. A function documented to return the
// irreducible factors over Q must not quietly return a composite factor because a limit was hit --
// that would turn a resource decision into a false mathematical claim. Callers that are entitled
// to degrade (the splitting-field builder returns the unfactored input and lets its own
// workExhausted check produce a typed ok=false) translate the error themselves:
//
//	factors, err := FactorUnivariateQWithOptions(normF, opts)
//	if errors.Is(err, ErrFactorizationWorkBudget) {
//	    return []*PolyOverField{f}, nil // this caller's documented conservative decline
//	}
func FactorUnivariateQWithOptions(f *PolyOverField, opts FactorizationOptions) ([]*PolyOverField, error) {
	tracer := opts.Tracer
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	return factorUnivariateQ(f, tracer, newFactorWorkMeter(opts.WorkBudget))
}

func factorUnivariateQ(f *PolyOverField, tracer Tracer, meter *factorWorkMeter) ([]*PolyOverField, error) {
	factors, _, err := factorUnivariateQCore(f, tracer, meter, factorQMode{})
	return factors, err
}

// factorUnivariateQCore is the one implementation behind FactorUnivariateQ (mode.certify ==
// false: the historic output, byte for byte, except in the trace-pruned tier on non-monic input,
// Ferratica-86wt, see recombineFactorsMode) and FactorUnivariateQCertified (mode.certify == true,
// factorization_certified.go). certified reports whether EVERY returned factor is proven
// irreducible over Q; in the historic mode it is computed but callers drop it.
func factorUnivariateQCore(f *PolyOverField, tracer Tracer, meter *factorWorkMeter, mode factorQMode) ([]*PolyOverField, bool, error) {
	f = normalizePolyOverFieldInput(f)
	if f.IsZero() {
		return []*PolyOverField{f}, true, nil
	}
	if f.Degree() == 0 {
		return []*PolyOverField{f}, true, nil
	}
	// Fast-path small degrees. The general Cantor–Zassenhaus + Hensel path below
	// is probabilistic/overkill for quadratics and (currently) misses some reducible
	// cases like -4*z^2+1.
	if f.Degree() == 1 {
		return []*PolyOverField{f}, true, nil
	}
	if f.Degree() == 2 {
		if factors, ok := factorQuadraticOverQ(f); ok {
			return factors, true, nil
		}
		// Fall through to general algorithm if irreducible over Q.
	}

	// 0. Coefficients (Ferratica-wo81h). The only successful return below follows
	// constantFactor, which converts the WHOLE of f to Z[x] with toIntPoly; so when that conversion
	// fails (a coefficient that is not a rational number), the factorization fails whatever the
	// squarefree layers turn out to be. Decide it here: Squarefree is a gcd(f, f') over the
	// coefficient field, and for f over Q(params) it was the whole cost of a certain error. The
	// degree-12 residue polynomial of RUBI 4.2.4.2 line 1432, over Q(a, b, d), spent 8-11 s in it
	// on each of 18 calls in one request, two thirds of a 1m47s run. The check is the conversion
	// constantFactor makes, so it rejects exactly the inputs that could not succeed and keeps
	// toIntPoly's own error. It must stay in step with constantFactor: if that ever accepts a
	// coefficient outside Q, this check has to accept it too.
	if _, _, err := toIntPoly(f); err != nil {
		return nil, false, err
	}

	// 1. Square-free factorization
	tracer.Progress(fmt.Sprintf("Q-factorization: squarefree decomposition (deg=%d)...", f.Degree()))
	sqFactors, err := Squarefree(f)
	if err != nil {
		return nil, false, err
	}
	certified := true

	var allFactors []*PolyOverField

	// The first element is Squarefree's constant c' = lc(f) / prod lc(A_i)^i, the content times the
	// unit the layers leave over (exact since Ferratica-ol8n; it can be negative). It is
	// NOT appended here any more (Ferratica-4r0j): the constant factor of the returned
	// list is computed once, after the layer loop, as kappa = f / prod(non-constant factors), so
	// that the product of the list is f EXACTLY (see factorProductInvariant). When recombination
	// returns the layers' primitive parts with their own sign, kappa IS this constant and the
	// very same object is emitted, byte for byte as before.
	content := sqFactors[0]

	// prodZ / lambda: the running invariant "product of all non-constant factors appended so far
	// == lambda * prodZ in Q[x]", prodZ a primitive-factor product over Z (Ferratica-4r0j).
	inv := newFactorProductInvariant()

	// Iterate over square-free factors f_i
	for i := 1; i < len(sqFactors); i++ {
		fi := sqFactors[i]
		if fi.Degree() < 1 {
			continue
		}

		// Factor each square-free part f_i (which has multiplicity i in the original f)

		// 2. Convert to primitive integer polynomial
		tracer.Progress(fmt.Sprintf("Q-factorization: converting to Z[%s] (deg=%d, mult=%d)...", f.Var, fi.Degree(), i))
		Fi, denom, err := toIntPoly(fi)
		if err != nil {
			return nil, false, err
		}

		// Make primitive (remove integer content)
		cont := Fi.Content()
		FiPrim := Fi.DivByConst(cont)

		// If FiPrim is a binomial of the form c*z^n ± 1 with c a perfect n-th power,
		// rescale the variable to normalize the coefficient explosion before Hensel lifting.
		//
		// This shows up prominently in Rothstein–Trager residue reduction for
		// ∫ 1/(x^n+1) dx, where the resultant in z becomes (n z)^n + 1. Normalizing via
		// w = n z yields w^n + 1 with much smaller coefficients and dramatically reduces
		// the required Hensel lifting precision.
		//
		// Source: calculus/part1.png ("R(z) = (100z)^100 + 1 = 100^100 z^100 + 1")
		//         and the subsequent residue discussion motivating the (n z)^n form.
		var binomialScale *big.Int
		if normalized, scale, ok := maybeNormalizePerfectPowerBinomial(FiPrim, tracer); ok {
			FiPrim = normalized
			binomialScale = scale
		}

		// CERTIFIED MODE: a unit binomial ±w^n ± 1 of ANY degree is split completely into
		// cyclotomic polynomials, which are irreducible over Q (Lang, Algebra, VI §3 Thm 3.1 and
		// p.279); no recombination is involved, so the skip below is never reached in this mode.
		if mode.certify && isUnitBinomialIntPoly(FiPrim) {
			if err := meter.charge("cyclotomic", polyWorkUnits(FiPrim.Degree(), 64)); err != nil {
				return nil, false, err
			}
			trueFactorsZ, sign, err := cyclotomicFactorsOfUnitBinomial(FiPrim)
			if err != nil {
				return nil, false, err
			}
			tracer.Progress(fmt.Sprintf("Q-factorization: unit binomial of degree %d split into %d cyclotomic factor(s)", FiPrim.Degree(), len(trueFactorsZ)))
			if binomialScale != nil && binomialScale.Sign() != 0 && binomialScale.Cmp(big.NewInt(1)) != 0 {
				for j := range trueFactorsZ {
					trueFactorsZ[j] = substituteVarScaleIntPoly(trueFactorsZ[j], binomialScale)
				}
			}
			scalar := new(big.Rat).SetFrac(cont, denom)
			if sign < 0 {
				scalar.Neg(scalar)
			}
			allFactors = appendScaledIntFactors(allFactors, trueFactorsZ, scalar, f.Var, i)
			inv.addLayer(trueFactorsZ, scalar, i)
			continue
		}

		// Avoid combinatorial blowups when factoring large cyclotomic-type binomials
		// like z^n ± 1 (or 1 - z^n) that arise from Rothstein–Trager resultants.
		//
		// Our current modular recombination step enumerates subsets of mod-p factors,
		// which can be prohibitively expensive for these binomials (e.g. n=105 can
		// yield dozens of modular factors and trigger effectively unbounded searching).
		//
		// Returning the binomial as a single (possibly unfactored) factor is still
		// correct for callers like ResidueReduce, which already supports unfactored
		// squarefree resultant factors.
		//
		// NOTE: small degrees are handled above (degree 1/2 fast-paths), so this
		// only impacts large degrees where full factorization is not critical for
		// integration output.
		//
		// NOT a factorization into irreducibles: z^n - 1, every odd-n z^n + 1 and every z^n + 1
		// with n not a power of 2 are reducible, so this exit is UNCERTIFIED (certified = false).
		// FactorUnivariateQCertified never takes it (the cyclotomic split above runs first).
		const minDegreeToSkipBinomialFactorization = 32
		if isUnitBinomialIntPoly(FiPrim) && FiPrim.Degree() >= minDegreeToSkipBinomialFactorization {
			certified = false
			if tracer != nil {
				tracer.Progress(fmt.Sprintf(
					"Q-factorization: skipping full Z-factorization of large binomial (deg=%d); using unfactored factor to avoid combinatorial recombination...",
					FiPrim.Degree(),
				))
			}

			trueFactorsZ := []*PolyInt{FiPrim}

			// Undo the binomial variable scaling (w = binomialScale*z), if applied.
			if binomialScale != nil && binomialScale.Sign() != 0 && binomialScale.Cmp(big.NewInt(1)) != 0 {
				for j := range trueFactorsZ {
					trueFactorsZ[j] = substituteVarScaleIntPoly(trueFactorsZ[j], binomialScale)
				}
			}

			// Convert back to PolyOverField (rational polys), preserving multiplicity i.
			scalar := new(big.Rat).SetFrac(cont, denom)
			inv.addLayer(trueFactorsZ, scalar, i)
			if scalar.Cmp(big.NewRat(1, 1)) != 0 {
				scalarPoly := NewPolyOverFieldConst(NewRationalConst(scalar))
				ratFirst := intPolyToRational(trueFactorsZ[0], f.Var).Mul(scalarPoly)
				for rep := 0; rep < i; rep++ {
					allFactors = append(allFactors, ratFirst)
				}
			} else {
				ratPoly := intPolyToRational(trueFactorsZ[0], f.Var)
				for rep := 0; rep < i; rep++ {
					allFactors = append(allFactors, ratPoly)
				}
			}

			continue
		}

		// 3. Choose a prime p
		tracer.Progress("Q-factorization: selecting a good prime for mod-p factorization...")
		p, F_mod_p, err := chooseGoodPrime(FiPrim)
		if err != nil {
			return nil, false, err
		}
		tracer.Progress(fmt.Sprintf("Q-factorization: selected p=%s; factoring modulo p...", p.String()))

		// 4. Factor modulo p using Cantor-Zassenhaus
		factorsModP, err := CantorZassenhaus(F_mod_p, p)
		if err != nil {
			return nil, false, err
		}
		if len(factorsModP) > 0 {
			tracer.Progress(fmt.Sprintf("Q-factorization: mod-p factors found: %d (starting Hensel lift)", len(factorsModP)))
		}

		// 5. Hensel Lifting
		bound := landauBound(FiPrim)
		targetModulus := new(big.Int).Mul(bound, big.NewInt(2))
		lc := FiPrim.LeadingCoeff()
		absLc := new(big.Int).Abs(lc)
		targetModulus.Mul(targetModulus, absLc)

		k := 1
		pk := new(big.Int).Set(p)
		for pk.Cmp(targetModulus) < 0 {
			pk.Mul(pk, p)
			k++
		}
		tracer.Progress(fmt.Sprintf("Q-factorization: Hensel lifting to p^k (k=%d)...", k))

		// ADMISSION CHECK (Ferratica-t5xp). Everything the estimate needs -- degree,
		// modular-factor count and the exact k -- is known here, immediately before the lift and
		// before any of its cost is paid. Declining now is the whole point: charging afterwards
		// would report the overrun accurately and still have spent it.
		if err := meter.admit("hensel-admission",
			henselLiftWorkEstimate(FiPrim.Degree(), len(factorsModP), k, pk)); err != nil {
			return nil, false, err
		}

		// Quadratic lifting first (Ferratica-atqx): it doubles the modulus per stage
		// instead of advancing one p-adic digit, turning O(k) stages into O(log k). Measured on a
		// product of 32 distinct linear factors, where recombination is free so the lift dominates:
		//
		//   bits   k      linear    quadratic  speedup
		//     32    203    0.827s     0.063s    13.1x
		//    128    793    3.793s     0.256s    14.8x
		//    512   3152   35.504s     1.999s    17.8x
		//
		// with the lifted factors identical modulo pk at every size. Each doubling step re-checks
		// both Hensel invariants and returns an error rather than proceeding, so a shape it cannot
		// handle falls back to the linear lift below instead of producing a wrong factorization.
		liftedFactors, err := henselLiftQuadratic(FiPrim, factorsModP, p, pk, meter)
		if err != nil {
			liftedFactors, err = henselLiftMetered(FiPrim, factorsModP, p, k, pk, meter)
		}
		if err != nil {
			return nil, false, err
		}

		// 6. Recombination (True Factors over Z)
		tracer.Progress(fmt.Sprintf("Q-factorization: recombining %d lifted factors (deg=%d)...", len(liftedFactors), FiPrim.Degree()))
		trueFactorsZ, layerCertified, err := recombineFactorsMode(FiPrim, liftedFactors, p, pk, tracer, meter, mode)
		if err != nil {
			return nil, false, err
		}
		if !layerCertified {
			certified = false
		}

		// Undo the binomial variable scaling (w = binomialScale*z), if applied.
		if binomialScale != nil && binomialScale.Sign() != 0 && binomialScale.Cmp(big.NewInt(1)) != 0 {
			for j := range trueFactorsZ {
				trueFactorsZ[j] = substituteVarScaleIntPoly(trueFactorsZ[j], binomialScale)
			}
		}

		// Convert back to PolyOverField (rational polys)
		scalar := new(big.Rat).SetFrac(cont, denom)
		inv.addLayer(trueFactorsZ, scalar, i)
		if scalar.Cmp(big.NewRat(1, 1)) != 0 {
			scalarPoly := NewPolyOverFieldConst(NewRationalConst(scalar))

			// Multiply scalar into first factor
			first := trueFactorsZ[0]
			ratFirst := intPolyToRational(first, f.Var)
			ratFirst = ratFirst.Mul(scalarPoly)

			for rep := 0; rep < i; rep++ {
				allFactors = append(allFactors, ratFirst)
			}

			for j := 1; j < len(trueFactorsZ); j++ {
				ratPoly := intPolyToRational(trueFactorsZ[j], f.Var)
				for rep := 0; rep < i; rep++ {
					allFactors = append(allFactors, ratPoly)
				}
			}
		} else {
			for _, tf := range trueFactorsZ {
				ratPoly := intPolyToRational(tf, f.Var)
				for rep := 0; rep < i; rep++ {
					allFactors = append(allFactors, ratPoly)
				}
			}
		}
	}

	// THE CONSTANT FACTOR (Ferratica-4r0j). Every non-constant factor above is exactly
	// what the layers produced; the one constant factor of the list is kappa = f / prod(all
	// non-constant factors), emitted at index 0 iff kappa != 1. It carries the SIGN of f (MCA
	// Algorithm 15.5 step 1 moves the sign of a negative leading coefficient into the constant,
	// `if lc(f) < 0 then c <- -c, g <- -g`, because Algorithms 15.2/15.19 REQUIRE lc > 0 on input;
	// this file skipped that step, so recombination returned integer factors whose product is
	// -FiPrim whenever lc(FiPrim) < 0) and any rational scalar the layers' integer factors do not
	// carry. (Squarefree itself used to lose a scalar on non-monic multiplicity layers, bead
	// Ferratica-ol8n; that is fixed in Squarefree, and kappa stays the single place where
	// the list's constant is computed.) constantFactor first certifies the whole
	// list end to end -- the integer product of the factors is proportional to f EXACTLY -- and
	// returns an error rather than a list that fails it.
	kappa, err := inv.constantFactor(f, content)
	if err != nil {
		return nil, false, err
	}
	if kappa != nil {
		allFactors = append([]*PolyOverField{kappa}, allFactors...)
	}

	return allFactors, certified, nil
}

// factorProductInvariant tracks, across the squarefree layers of factorUnivariateQCore, the exact
// product of the NON-CONSTANT factors appended so far, in the form lambda * prodZ with prodZ a
// product of integer factors and lambda the rational that collects the scalars folded into the
// first factor of each layer (negative when the certified cyclotomic branch folds a sign)
// (Ferratica-4r0j).
//
// A layer of multiplicity i whose integer factors are g_1..g_m (after the binomial unscaling) and
// whose rational scalar was folded into g_1 contributes the factors scalar*g_1, g_2, ..., g_m,
// each repeated i times, so
//
//	prod = (scalar * g_1 * g_2 ... g_m)^i = scalar^i * (g_1 ... g_m)^i,
//
// i.e. prodZ <- prodZ * (g_1...g_m)^i and lambda <- lambda * scalar^i. The scalar must be the one
// the branch ACTUALLY folds (a branch that skips the fold when scalar == 1 contributes the factor
// 1 either way).
type factorProductInvariant struct {
	prodZ  *PolyInt
	lambda *big.Rat
}

func newFactorProductInvariant() *factorProductInvariant {
	return &factorProductInvariant{
		prodZ:  &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}},
		lambda: big.NewRat(1, 1),
	}
}

// addLayer records one layer: integer factors factorsZ, rational scalar folded into the first of
// them, multiplicity mult.
func (inv *factorProductInvariant) addLayer(factorsZ []*PolyInt, scalar *big.Rat, mult int) {
	layer := &PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}
	for _, g := range factorsZ {
		layer = mulPolyInt(layer, g)
	}
	for rep := 0; rep < mult; rep++ {
		inv.prodZ = mulPolyInt(inv.prodZ, layer)
		inv.lambda = new(big.Rat).Mul(inv.lambda, scalar)
	}
}

// constantFactor certifies that the non-constant factors recorded by addLayer multiply to a
// constant multiple of f, and returns the constant kappa with f = kappa * prod(non-constant
// factors), or nil when kappa == 1.
//
// THE CERTIFICATE. f = Fint/den with Fint in Z[x] (toIntPoly) and the recorded product is
// lambda * prodZ, so the two are proportional exactly when
//
//	prodZ * lc(Fint) - Fint * lc(prodZ) == 0   in Z[x]
//
// (equal degrees and a vanishing difference, an exact integer comparison). The test assumes
// nothing about contents: it is exact for any integer polynomials, so a discrepancy in the
// polynomial part can never hide in a scalar, and the scalar is the explicit kappa. (By Gauss's
// lemma -- Lang, Algebra, rev. 3rd ed., GTM 211, Ch. IV §2 Thm 2.1, printed p.181 = PDF p.197:
// cont(fg) = cont(f) cont(g); MCA Thm 6.6 -- the factors being primitive, as the recombination
// returns them, makes prodZ = ±pp(Fint), so kappa is just the sign and content of f over the
// layer scalars.) If the test fails the factor list does not multiply back to a constant multiple
// of f -- an internal error that must never be returned as an answer -- and an error naming
// Ferratica-4r0j is returned.
//
// Cost: one integer product per layer (addLayer) plus this O(n^2) comparison, dominated by the
// Hensel lift that the work meter already admitted, so it is not charged to the meter.
//
// REUSE. When kappa equals the rational value of Squarefree's constant sqFactors[0] -- Squarefree
// is exact since Ferratica-ol8n, so this holds whenever recombination returned the layers'
// primitive parts with their own sign -- that very object is returned, not a rebuilt constant, so
// the output is byte for byte what the code produced before this change.
func (inv *factorProductInvariant) constantFactor(f *PolyOverField, content *PolyOverField) (*PolyOverField, error) {
	// factorUnivariateQCore makes this same conversion before Squarefree (Ferratica-wo81h):
	// the two must accept the same inputs.
	Fint, den, err := toIntPoly(f)
	if err != nil {
		return nil, err
	}
	Fint = trimPolyInt(Fint)
	prodZ := trimPolyInt(inv.prodZ)
	lcF, lcP := Fint.LeadingCoeff(), prodZ.LeadingCoeff()
	if lcF.Sign() == 0 || lcP.Sign() == 0 || prodZ.Degree() != Fint.Degree() ||
		!isZeroPolyInt(trimPolyInt(subPolyInt(scalePolyInt(prodZ, lcF), scalePolyInt(Fint, lcP)))) {
		return nil, fmt.Errorf("polynomial: Ferratica-4r0j: the factor list of the Q-factorization does not multiply back to a constant multiple of the input (input degree %d, product degree %d)",
			Fint.Degree(), prodZ.Degree())
	}

	// kappa = (lc(Fint)/den) / (lambda * lc(prodZ)).
	kappa := new(big.Rat).SetFrac(new(big.Int).Set(lcF), new(big.Int).Set(den))
	kappa.Quo(kappa, new(big.Rat).Mul(inv.lambda, new(big.Rat).SetInt(lcP)))
	if kappa.Cmp(big.NewRat(1, 1)) == 0 {
		return nil, nil
	}
	if content != nil {
		if cv, ok := constPolyRat(content); ok && cv.Cmp(kappa) == 0 {
			return content, nil
		}
	}
	return NewPolyOverFieldConst(NewRationalConst(kappa)), nil
}

// constPolyRat reads a constant PolyOverField (no terms, a constant coefficient) as a big.Rat.
func constPolyRat(p *PolyOverField) (*big.Rat, bool) {
	if p == nil || p.Head != nil {
		return nil, false
	}
	if p.Const == nil {
		return new(big.Rat), true
	}
	return rationalFuncAsRat(p.Const)
}

// appendScaledIntFactors appends the integer factors as rational polynomials in varName, the
// first one multiplied by scalar, each repeated mult times: the same convention as the main
// loop of factorUnivariateQCore.
func appendScaledIntFactors(out []*PolyOverField, factorsZ []*PolyInt, scalar *big.Rat, varName string, mult int) []*PolyOverField {
	for j, fz := range factorsZ {
		ratPoly := intPolyToRational(fz, varName)
		if j == 0 && scalar.Cmp(big.NewRat(1, 1)) != 0 {
			ratPoly = ratPoly.Mul(NewPolyOverFieldConst(NewRationalConst(scalar)))
		}
		for rep := 0; rep < mult; rep++ {
			out = append(out, ratPoly)
		}
	}
	return out
}

// maybeNormalizePerfectPowerBinomial checks whether f is a binomial c*x^n ± 1
// with c being an exact n-th power. If so, it returns g(w)=w^n ± 1 and the scale s
// such that f(z)=g(s*z).
func maybeNormalizePerfectPowerBinomial(f *PolyInt, tracer Tracer) (*PolyInt, *big.Int, bool) {
	if f == nil || len(f.Coeffs) < 2 {
		return f, nil, false
	}
	n := f.Degree()
	if n <= 1 {
		return f, nil, false
	}

	// Must be binomial: only constant and leading coefficients non-zero.
	for i := 1; i < n; i++ {
		if f.Coeffs[i] != nil && f.Coeffs[i].Sign() != 0 {
			return f, nil, false
		}
	}

	c0 := f.Coeffs[0]
	lc := f.Coeffs[n]
	if c0 == nil || lc == nil || lc.Sign() == 0 {
		return f, nil, false
	}
	if c0.Cmp(big.NewInt(1)) != 0 && c0.Cmp(big.NewInt(-1)) != 0 {
		return f, nil, false
	}

	// Allow negative leading coefficients when n is odd: e.g. 1 - (n^n) z^n
	// is (after scaling) 1 - w^n. For even n, a negative lc cannot be an exact n-th power in Z.
	if lc.Sign() < 0 && (n%2) == 0 {
		return f, nil, false
	}

	absLc := new(big.Int).Abs(lc)
	rootAbs, ok := nthRootExact(absLc, n)
	if !ok || rootAbs == nil || rootAbs.Cmp(big.NewInt(1)) <= 0 {
		return f, nil, false
	}

	if tracer != nil {
		// Use the positive scale rootAbs; the normalized polynomial keeps the sign of lc.
		tracer.Progress(fmt.Sprintf(
			"Q-factorization: detected perfect-power binomial (deg=%d); scaling variable by %s to normalize coefficients...",
			n, rootAbs.String(),
		))
	}

	coeffs := make([]*big.Int, n+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}
	coeffs[0] = new(big.Int).Set(c0)
	if lc.Sign() < 0 {
		coeffs[n] = big.NewInt(-1)
	} else {
		coeffs[n] = big.NewInt(1)
	}
	return &PolyInt{Coeffs: coeffs}, rootAbs, true
}

// isBinomialIntPoly reports whether p has non-zero coefficients only in degree 0 and degree n.
func isBinomialIntPoly(p *PolyInt) bool {
	if p == nil {
		return false
	}
	n := p.Degree()
	if n <= 0 {
		return false
	}
	for i := 1; i < n; i++ {
		if p.Coeffs[i] != nil && p.Coeffs[i].Sign() != 0 {
			return false
		}
	}
	c0 := p.Coeffs[0]
	lc := p.Coeffs[n]
	if c0 == nil || lc == nil {
		return false
	}
	return c0.Sign() != 0 && lc.Sign() != 0
}

// isUnitBinomialIntPoly reports whether p is a binomial with unit coefficients at
// degree 0 and degree n, i.e. p = ±1 ± z^n. These cyclotomic-type polynomials are
// common in Rothstein–Trager resultants and are expensive for our generic modular
// recombination step at high degrees.
func isUnitBinomialIntPoly(p *PolyInt) bool {
	if !isBinomialIntPoly(p) {
		return false
	}
	n := p.Degree()
	c0 := p.Coeffs[0]
	lc := p.Coeffs[n]
	if c0 == nil || lc == nil {
		return false
	}
	if (c0.Cmp(big.NewInt(1)) != 0 && c0.Cmp(big.NewInt(-1)) != 0) || (lc.Cmp(big.NewInt(1)) != 0 && lc.Cmp(big.NewInt(-1)) != 0) {
		return false
	}
	return true
}

// substituteVarScaleIntPoly returns p(s*z), i.e. replaces the variable with s*z.
// Since p is represented densely, this just multiplies coefficient[i] by s^i.
func substituteVarScaleIntPoly(p *PolyInt, s *big.Int) *PolyInt {
	if p == nil || s == nil || s.Sign() == 0 || s.Cmp(big.NewInt(1)) == 0 {
		return p
	}
	out := make([]*big.Int, len(p.Coeffs))
	pow := big.NewInt(1) // s^0
	for i, c := range p.Coeffs {
		if c == nil || c.Sign() == 0 {
			out[i] = big.NewInt(0)
		} else {
			out[i] = new(big.Int).Mul(c, pow)
		}
		// Next power.
		pow.Mul(pow, s)
	}
	return &PolyInt{Coeffs: out}
}

// nthRootExact returns r and true if r^n == x (with x >= 0), else (nil, false).
func nthRootExact(x *big.Int, n int) (*big.Int, bool) {
	if x == nil || n <= 0 {
		return nil, false
	}
	if x.Sign() < 0 {
		return nil, false
	}
	if x.Sign() == 0 {
		return big.NewInt(0), true
	}
	if n == 1 {
		return new(big.Int).Set(x), true
	}

	// Binary search for floor(x^(1/n)).
	// Upper bound: 2^ceil(bitlen/n).
	bitLen := x.BitLen()
	hiBits := (bitLen + n - 1) / n
	hi := new(big.Int).Lsh(big.NewInt(1), uint(hiBits+1))
	lo := big.NewInt(0)

	powN := func(a *big.Int) *big.Int {
		return new(big.Int).Exp(a, big.NewInt(int64(n)), nil)
	}

	for lo.Cmp(hi) < 0 {
		// mid = (lo + hi + 1) / 2
		mid := new(big.Int).Add(lo, hi)
		mid.Add(mid, big.NewInt(1))
		mid.Rsh(mid, 1)

		midPow := powN(mid)
		if midPow.Cmp(x) <= 0 {
			lo = mid
		} else {
			hi = new(big.Int).Sub(mid, big.NewInt(1))
		}
	}

	loPow := powN(lo)
	return lo, loPow.Cmp(x) == 0
}

func factorQuadraticOverQ(f *PolyOverField) ([]*PolyOverField, bool) {
	f = normalizePolyOverFieldInput(f)
	if f == nil || f.IsZero() || f.Degree() != 2 || f.Var == "" {
		return nil, false
	}

	// Match the general factorizer behaviour: split out the content as a separate
	// constant factor when it is non-trivial.
	contentRF := f.Content()
	if contentRF == nil {
		contentRF = rationalOne
	}
	contentRF = contentRF.Simplify()

	prim, err := f.PrimitivePart()
	if err != nil || prim == nil {
		return nil, false
	}
	prim = normalizePolyOverFieldInput(prim)

	// Extract coefficients a*z^2 + b*z + c with a,b,c in the constant field of
	// the main variable. We preserve the historical literal-Q fast path, then
	// fall back to a conservative coefficient-field-aware split when the
	// discriminant is an exact square in that coefficient field (e.g. x^2-a^2).
	aRF := coeffAtPolyOverField(prim, 2)
	if aRF == nil || aRF.IsZero() || rationalFuncDependsOnVar(aRF, prim.Var) {
		return nil, false
	}

	bRF := coeffAtPolyOverField(prim, 1)
	if bRF == nil {
		bRF = rationalZero
	}
	if rationalFuncDependsOnVar(bRF, prim.Var) {
		return nil, false
	}

	cRF := coeffAtPolyOverField(prim, 0)
	if cRF == nil {
		cRF = rationalZero
	}
	if rationalFuncDependsOnVar(cRF, prim.Var) {
		return nil, false
	}
	aRF = aRF.Simplify()
	bRF = bRF.Simplify()
	cRF = cRF.Simplify()

	// Discriminant d = b^2 - 4ac.
	discRF := bRF.Mul(bRF).Sub(aRF.Mul(cRF).Mul(NewRationalConst(big.NewRat(4, 1)))).Simplify()

	var sqrtDisc *RationalFunc
	if aRat, ok := rationalFuncAsRat(aRF); ok && aRat != nil && aRat.Sign() != 0 {
		if bRat, ok := rationalFuncAsRat(bRF); ok && bRat != nil {
			if cRat, ok := rationalFuncAsRat(cRF); ok && cRat != nil {
				d := new(big.Rat).Mul(bRat, bRat)
				fourAC := new(big.Rat).Mul(aRat, cRat)
				fourAC.Mul(fourAC, big.NewRat(4, 1))
				d.Sub(d, fourAC)
				if d.Sign() < 0 {
					return nil, false
				}
				sqrtD, ok := sqrtRational(d)
				if !ok || sqrtD == nil {
					return nil, false
				}
				sqrtDisc = NewRationalConst(sqrtD)
			}
		}
	}
	if sqrtDisc == nil {
		var ok bool
		sqrtDisc, ok = sqrtConstantFieldSquareRF(discRF, prim.Var)
		if !ok || sqrtDisc == nil {
			return nil, false
		}
	}

	// Roots r1,r2 = (-b ± sqrt(d)) / (2a).
	twoA := aRF.Mul(NewRationalConst(big.NewRat(2, 1))).Simplify()
	if twoA == nil || twoA.IsZero() {
		return nil, false
	}
	negB := bRF.Neg().Simplify()
	r1, err := negB.Add(sqrtDisc).DivSafe(twoA)
	if err != nil {
		return nil, false
	}
	r2, err := negB.Sub(sqrtDisc).DivSafe(twoA)
	if err != nil {
		return nil, false
	}
	r1 = r1.Simplify()
	r2 = r2.Simplify()
	if rationalFuncDependsOnVar(r1, prim.Var) || rationalFuncDependsOnVar(r2, prim.Var) {
		return nil, false
	}

	// Build factors:
	//   prim(z) = a*(z-r1)*(z-r2) = (z-r1) * (a*z - a*r2)
	v := prim.Var

	oneRF := rationalOne
	f1 := NewPolyOverFieldMonomial(v, oneRF, 1).
		Add(NewPolyOverFieldConst(r1.Neg()))

	f2 := NewPolyOverFieldMonomial(v, aRF, 1).
		Add(NewPolyOverFieldConst(aRF.Mul(r2).Neg()))

	var out []*PolyOverField
	if contentRF != nil && !contentRF.IsZero() && !contentRF.IsOne() {
		out = append(out, NewPolyOverFieldConst(contentRF))
	}
	out = append(out, normalizePolyOverFieldInput(f1), normalizePolyOverFieldInput(f2))
	return out, true
}

func sqrtConstantFieldSquareRF(r *RationalFunc, excludeVar string) (*RationalFunc, bool) {
	if r == nil {
		return nil, false
	}
	r = r.Simplify()

	if rat, ok := rationalFuncAsRat(r); ok && rat != nil {
		root, ok := sqrtRational(rat)
		if !ok || root == nil {
			return nil, false
		}
		return NewRationalConst(root), true
	}

	vars := collectAllVariablesPolyMV(r.Num)
	for v := range collectAllVariablesPolyMV(r.Den) {
		vars[v] = true
	}
	delete(vars, excludeVar)
	if len(vars) == 0 {
		return nil, false
	}

	candidates := make([]string, 0, len(vars))
	for v := range vars {
		candidates = append(candidates, v)
	}
	sort.Strings(candidates)

	for _, v := range candidates {
		root, ok, err := tryPerfectSquareSqrtInField(r, v)
		if err != nil || !ok || root == nil {
			continue
		}
		root = root.Simplify()
		if rationalFuncDependsOnVar(root, excludeVar) {
			continue
		}
		return root, true
	}
	return nil, false
}

// --- Helper Structures ---

// PolyInt is a polynomial with integer coefficients.
type PolyInt struct {
	Coeffs []*big.Int
}

func (p *PolyInt) Degree() int {
	return len(p.Coeffs) - 1
}

func (p *PolyInt) LeadingCoeff() *big.Int {
	if len(p.Coeffs) == 0 {
		return big.NewInt(0)
	}
	return p.Coeffs[len(p.Coeffs)-1]
}

func (p *PolyInt) Content() *big.Int {
	if len(p.Coeffs) == 0 {
		return big.NewInt(0)
	}
	c := new(big.Int).Abs(p.Coeffs[0])
	for i := 1; i < len(p.Coeffs); i++ {
		c.GCD(nil, nil, c, p.Coeffs[i])
	}
	return c
}

func (p *PolyInt) DivByConst(c *big.Int) *PolyInt {
	if c.Sign() == 0 {
		return p
	}
	newCoeffs := make([]*big.Int, len(p.Coeffs))
	for i, val := range p.Coeffs {
		newCoeffs[i] = new(big.Int).Div(val, c)
	}
	return &PolyInt{Coeffs: newCoeffs}
}

// --- Step 2: Conversion ---

func toIntPoly(f *PolyOverField) (*PolyInt, *big.Int, error) {
	lcm := big.NewInt(1)
	for t := f.Head; t != nil; t = t.Next {
		if t.Coeff.Den.Degree() > 0 {
			return nil, nil, errors.New("coefficients must be rational numbers, not functions")
		}
		if !t.Coeff.IsConstant() {
			return nil, nil, errors.New("coefficients must be constant")
		}
		r := t.Coeff.Num.Const
		d := t.Coeff.Den.Const
		val := new(big.Rat).Quo(r, d)
		denom := val.Denom()
		prod := new(big.Int).Mul(lcm, denom)
		gcd := new(big.Int).GCD(nil, nil, lcm, denom)
		lcm.Div(prod, gcd)
	}

	if f.Const != nil && !f.Const.IsZero() {
		if !f.Const.IsConstant() {
			return nil, nil, errors.New("constant term must be constant")
		}
		r := f.Const.Num.Const
		d := f.Const.Den.Const
		val := new(big.Rat).Quo(r, d)
		denom := val.Denom()
		prod := new(big.Int).Mul(lcm, denom)
		gcd := new(big.Int).GCD(nil, nil, lcm, denom)
		lcm.Div(prod, gcd)
	}

	deg := f.Degree()
	coeffs := make([]*big.Int, deg+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}

	setCoeff := func(c *RationalFunc, exp int) {
		r := c.Num.Const
		d := c.Den.Const
		val := new(big.Rat).Quo(r, d)
		num := val.Num()
		den := val.Denom()
		factor := new(big.Int).Div(lcm, den)
		res := new(big.Int).Mul(num, factor)
		coeffs[exp] = res
	}

	for t := f.Head; t != nil; t = t.Next {
		setCoeff(t.Coeff, t.Exp)
	}
	if f.Const != nil && !f.Const.IsZero() {
		setCoeff(f.Const, 0)
	}

	return &PolyInt{Coeffs: coeffs}, lcm, nil
}

func intPolyToRational(p *PolyInt, varName string) *PolyOverField {
	res := NewPolyOverFieldZero()

	for i, c := range p.Coeffs {
		if c.Sign() == 0 {
			continue
		}
		rat := big.NewRat(0, 1).SetInt(c)
		term := NewPolyOverFieldMonomial(varName, NewRationalConst(rat), i)
		res = res.Add(term)
	}
	return res
}

// --- Step 3: Choose Prime ---

func chooseGoodPrime(f *PolyInt) (*big.Int, *PolyModP, error) {
	primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
	lc := f.LeadingCoeff()

	// Try hardcoded small primes first
	for _, pVal := range primes {
		p := big.NewInt(pVal)
		if new(big.Int).Mod(lc, p).Sign() == 0 {
			continue
		}
		fMod := toModP(f, p)
		deriv := derivModP(fMod)
		gcd, gcdErr := fMod.GCD(deriv)
		if gcdErr != nil {
			continue
		}
		if gcd.Degree() == 0 {
			return p, fMod, nil
		}
	}

	// If no suitable prime found, search for larger primes
	// Start from 59 (next prime after 53)
	curr := int64(59)
	count := 0
	limit := 1000 // Try 1000 more primes

	for count < limit {
		if big.NewInt(curr).ProbablyPrime(20) {
			p := big.NewInt(curr)
			if new(big.Int).Mod(lc, p).Sign() != 0 {
				fMod := toModP(f, p)
				deriv := derivModP(fMod)
				gcd, gcdErr := fMod.GCD(deriv)
				if gcdErr != nil {
					continue
				}
				if gcd.Degree() == 0 {
					return p, fMod, nil
				}
			}
			count++
		}
		curr += 2
	}

	return nil, nil, errors.New("could not find a suitable prime (need more primes)")
}

func toModP(f *PolyInt, p *big.Int) *PolyModP {
	coeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		coeffs[i] = new(big.Int).Set(c)
	}
	return NewPolyModP(coeffs, p)
}

func derivModP(f *PolyModP) *PolyModP {
	if f.Degree() <= 0 {
		return NewPolyModP(nil, f.P)
	}
	newCoeffs := make([]*big.Int, f.Degree())
	for i := 1; i <= f.Degree(); i++ {
		c := f.Coeffs[i]
		term := new(big.Int).Mul(c, big.NewInt(int64(i)))
		newCoeffs[i-1] = term
	}
	return NewPolyModP(newCoeffs, f.P)
}

// --- Step 4: Cantor-Zassenhaus ---

func CantorZassenhaus(f *PolyModP, p *big.Int) ([]*PolyModP, error) {
	f = f.Monic()
	factors := []*PolyModP{}
	// Use a local deterministic RNG per factorization call so runtime does not
	// depend on prior unrelated random draws elsewhere in the process.
	rng := rand.New(rand.NewSource(1))
	h := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, p)
	x := NewPolyModP([]*big.Int{big.NewInt(0), big.NewInt(1)}, p)
	fCurr := f
	frobeniusBase, err := x.PowMod(p, fCurr)
	if err != nil {
		return nil, err
	}
	i := 1
	for 2*i <= fCurr.Degree() {
		// In F_p[x]/(f), raising to the p-th power is a Frobenius map:
		// h^p = h(x^p). Use modular composition (MCA 12.3) when available.
		hNext, compErr := h.ComposeMod(frobeniusBase, fCurr)
		if compErr != nil {
			// Safety fallback to repeated squaring.
			hNext, err = h.PowMod(p, fCurr)
			if err != nil {
				return nil, err
			}
		}
		h = hNext
		diff, subErr := h.Sub(x)
		if subErr != nil {
			return nil, subErr
		}
		g, gcdErr := diff.GCD(fCurr)
		if gcdErr != nil {
			return nil, gcdErr
		}

		if !g.IsOne() {
			if g.Degree() > i {
				irrFactors, err := equalDegreeFactorization(g, i, p, rng)
				if err != nil {
					return nil, err
				}
				factors = append(factors, irrFactors...)
			} else {
				factors = append(factors, g)
			}
			q, _, err := fCurr.Div(g)
			if err != nil {
				return nil, err
			}
			fCurr = q
			frobeniusBase, err = x.PowMod(p, fCurr)
			if err != nil {
				return nil, err
			}
		}
		i++
	}
	if !fCurr.IsOne() {
		factors = append(factors, fCurr)
	}
	return factors, nil
}

// equalDegreeFactorization splits a squarefree f whose irreducible factors all have degree d.
//
// Source: von zur Gathen & Gerhard, Modern Computer Algebra, Algorithm 14.8 (equal-degree
// splitting), which takes b = a^((q^d-1)/2) rem f and REQUIRES q odd. For q = 2 the number
// (2^d-1)/2 is not an integer. Truncated, it is 0 when d = 1, so b = 1, b - 1 = 0 and
// gcd(b - 1, f) = f on every draw: the loop never ended (Ferratica-dsnpj; FindRootsModP
// on x^2+x over F_2 hung).
//
// Characteristic 2 uses the variant of Exercise 14.16 (iii): with the trace polynomial
// T_m = x^(2^(m-1)) + ... + x^4 + x^2 + x over F_2, compute b = T_(kd)(a) rem f in step 3, for
// q = 2^k. Here k = 1, so b = a + a^2 + a^4 + ... + a^(2^(d-1)) mod f. By parts (i)-(ii) b is 0
// or 1 modulo each irreducible factor, each with probability 1/2, so gcd(b - 1, f) is a proper
// factor with probability at least 1/2. The exercise was read from the OCR transcription
// pdf/done/Modern Computer Algebra.md, not from a page image.
func equalDegreeFactorization(f *PolyModP, d int, p *big.Int, rng *rand.Rand) ([]*PolyModP, error) {
	if f.Degree() == d {
		return []*PolyModP{f}, nil
	}
	charTwo := p.Cmp(big.NewInt(2)) == 0
	pd := new(big.Int).Exp(p, big.NewInt(int64(d)), nil)
	exp := new(big.Int).Sub(pd, big.NewInt(1))
	exp.Div(exp, big.NewInt(2))

	for {
		a := randomPoly(f.Degree(), p, rng)
		if a.IsZero() {
			continue
		}
		var b *PolyModP
		var err error
		if charTwo {
			// Algorithm 14.8 step 1: a constant a is a failed draw.
			if a.Degree() <= 0 {
				continue
			}
			b, err = traceMapModTwo(a, d, f)
		} else {
			b, err = a.PowMod(exp, f)
		}
		if err != nil {
			return nil, err
		}
		b, subErr := b.Sub(NewPolyModP([]*big.Int{big.NewInt(1)}, p))
		if subErr != nil {
			return nil, subErr
		}
		g, gcdErr := f.GCD(b)
		if gcdErr != nil {
			return nil, gcdErr
		}
		if !g.IsOne() && g.Degree() < f.Degree() {
			f1 := g
			f2, _, _ := f.Div(g)
			res1, err := equalDegreeFactorization(f1, d, p, rng)
			if err != nil {
				return nil, err
			}
			res2, err := equalDegreeFactorization(f2, d, p, rng)
			if err != nil {
				return nil, err
			}
			return append(res1, res2...), nil
		}
	}
}

// traceMapModTwo returns T_d(a) rem f = a + a^2 + a^4 + ... + a^(2^(d-1)) mod f over F_2, by
// d - 1 successive squarings of a modulo f (MCA Exercise 14.16; see equalDegreeFactorization).
func traceMapModTwo(a *PolyModP, d int, f *PolyModP) (*PolyModP, error) {
	_, power, err := a.Div(f)
	if err != nil {
		return nil, err
	}
	sum := power
	for i := 1; i < d; i++ {
		sq, err := power.Mul(power)
		if err != nil {
			return nil, err
		}
		_, power, err = sq.Div(f)
		if err != nil {
			return nil, err
		}
		sum, err = sum.Add(power)
		if err != nil {
			return nil, err
		}
	}
	return sum, nil
}

func randomPoly(deg int, p *big.Int, rng *rand.Rand) *PolyModP {
	if rng == nil {
		rng = rand.New(rand.NewSource(1))
	}
	coeffs := make([]*big.Int, deg)
	for i := 0; i < deg; i++ {
		if p.IsInt64() {
			r := rng.Int63n(p.Int64())
			coeffs[i] = big.NewInt(r)
			continue
		}
		// Int63n(p.Int64()) is undefined, and can panic, for a modulus beyond int64.
		coeffs[i] = new(big.Int).Rand(rng, p)
	}
	return NewPolyModP(coeffs, p)
}

// --- Step 5: Hensel Lifting ---

// henselLiftMetered is HenselLift under an optional work meter (Ferratica-t5xp). A nil
// meter, or one with a zero budget, behaves exactly as before.
//
// The charge is per lifting ITERATION and is priced at the precision that iteration actually
// works at -- bitlen(currentMod), not the final bitlen(p^k) -- so the accounting reflects the real
// shape of the linear lift: cheap early digits, expensive late ones. It is charged BEFORE the
// products of that iteration, so an iteration that would cross the budget does not run.
func henselLiftMetered(f *PolyInt, factorsModP []*PolyModP, p *big.Int, k int, pk *big.Int, meter *factorWorkMeter) ([]*PolyInt, error) {
	if len(factorsModP) == 0 {
		return nil, nil
	}
	if len(factorsModP) == 1 {
		return []*PolyInt{f}, nil
	}

	lc := f.LeadingCoeff()

	// For non-monic polynomials, we need to handle the leading coefficient properly.
	// The standard approach: work with the monic polynomial f' = f / lc(f),
	// lift the monic factors, then scale appropriately at the end.
	//
	// However, our modular factors are already monic (from Cantor-Zassenhaus).
	// For monic f: f = g * h (mod p), and we lift directly.
	// For non-monic f: We have f ≡ lc * product_of_monic_factors (mod p)
	//
	// We use the formula: f = g * h (not lc * g * h)
	// Where g starts as lc * factorsModP[0] (scaled first factor)
	// and h is the product of remaining monic factors.

	// Scale the first modular factor by lc
	scaledFirstMod := factorsModP[0].Scale(lc)
	g := polyModPToPolyInt(scaledFirstMod)

	hMod := factorsModP[1]
	for i := 2; i < len(factorsModP); i++ {
		var mulErr error
		hMod, mulErr = hMod.Mul(factorsModP[i])
		if mulErr != nil {
			return nil, mulErr
		}
	}
	h := polyModPToPolyInt(hMod)

	// Extended GCD for Bézout coefficients: s*g + t*h = 1 (mod p)
	gMod := toModP(g, p)
	sMod, _, gcdMod, err := PolyExtendedGCDModP(gMod, hMod)
	if err != nil {
		return nil, err
	}
	if !gcdMod.IsOne() {
		return nil, errors.New("factors are not coprime mod p")
	}

	currentMod := new(big.Int).Set(p)

	for j := 1; j < k; j++ {
		// Price this iteration at the precision it actually operates at, before its products run.
		if err := meter.charge("hensel", polyWorkUnits(f.Degree(), bitLenOf(currentMod))); err != nil {
			return nil, err
		}
		// Compute error: e = f - g*h
		prod := mulPolyInt(g, h)
		e := subPolyInt(f, prod)

		e, err = divPolyIntByBigInt(e, currentMod)
		if err != nil {
			return nil, fmt.Errorf("hensel lift error: e not divisible by p^%d (mod=%v): %w", j, currentMod, err)
		}

		eMod := toModP(e, p)
		yMod, mulErr := sMod.Mul(eMod)
		if mulErr != nil {
			return nil, mulErr
		}
		_, yMod, _ = yMod.Div(hMod)

		term, mulErr2 := yMod.Mul(gMod)
		if mulErr2 != nil {
			return nil, mulErr2
		}
		zNum, subErr := eMod.Sub(term)
		if subErr != nil {
			return nil, subErr
		}
		zMod, _, _ := zNum.Div(hMod)

		Y := polyModPToPolyInt(yMod)
		Z := polyModPToPolyInt(zMod)

		termZ := scalePolyInt(Z, currentMod)
		termY := scalePolyInt(Y, currentMod)

		g = addPolyInt(g, termZ)
		h = addPolyInt(h, termY)

		// Update gMod for next iteration
		gMod = toModP(g, p)

		currentMod.Mul(currentMod, p)
	}

	restFactors, err := henselLiftMetered(h, factorsModP[1:], p, k, pk, meter)
	if err != nil {
		return nil, err
	}

	return append([]*PolyInt{g}, restFactors...), nil
}

// --- Step 6: Recombination ---

func recombineFactorsWithTracer(f *PolyInt, lifted []*PolyInt, p, pk *big.Int, tracer Tracer) ([]*PolyInt, error) {
	return recombineFactorsMetered(f, lifted, p, pk, tracer, nil)
}

// recombineFactorsMetered is recombineFactorsWithTracer under an optional work meter
// (Ferratica-t5xp). A nil meter, or a zero budget, is the historic behaviour.
//
// METERED EVEN THOUGH THE SEARCH IS ALREADY BOUNDED. The tier ceilings below cap how many subsets
// or lattice iterations are attempted; they do not cap how WIDE the integers in each attempt are.
// Measured, the LLL tier carries real cost of its own -- at 1024-bit coefficients a degree-32
// input takes 172.3s against 10.2s for a degree-16 input in the brute-force tier -- so metering
// only the Hensel lift would leave a large share of the work unaccounted.
func recombineFactorsMetered(f *PolyInt, lifted []*PolyInt, p, pk *big.Int, tracer Tracer, meter *factorWorkMeter) ([]*PolyInt, error) {
	factors, _, err := recombineFactorsMode(f, lifted, p, pk, tracer, meter, factorQMode{})
	return factors, err
}

// recombineFactorsMode is recombineFactorsMetered with the completeness flag of
// factorUnivariateQCore. certified = true means every returned factor is PROVEN irreducible:
//
//   - zero or one lifted factor: f is irreducible modulo p (and p does not divide lc(f));
//   - brute force (<= bruteForceRecombinationMaxFactors): complete, sizes searched in increasing
//     order so each accepted subset is minimal;
//   - trace-pruned (<= tracePrunedRecombinationMaxFactors): complete whenever it returns ok, for
//     every f, monic or not. Its pruning invariant is the lc-normalized one (van Hoeij 2002, Sec 2.3
//     Remark 4; see recombineFactorsTracePruned), which never refutes a true subset, and a subset is
//     accepted only by exact division. (Ferratica-peu9 found that the earlier monic-only
//     invariant under-split non-monic f -- (2x+1)(3x+1)prod_{i<=17}(x-i) came back with the
//     reducible 6x^2+5x+1 -- and Ferratica-86wt replaced it.) On subset-budget exhaustion
//     it degrades to the bounded LLL tier below;
//   - the bounded LLL tier: never complete on its own (the step-10 cofactor is "irreducible" only
//     because no short vector was found, which with Mignotte-sized lifting proves nothing). In
//     mode.certify every factor it returns is re-proved by certifyFactorsByLiftedSubsets; one that
//     cannot be (more than bruteForceRecombinationMaxFactors modular factors) leaves certified =
//     false.
//
// With mode.certify == false the output is the historic one, except in the trace-pruned tier on
// NON-MONIC input (Ferratica-86wt). There the reducible factors the old invariant left
// merged are now split, and even a factorization that was already complete may come back in a
// different ORDER (a true factor whose subset the old invariant refuted used to surface last, as
// the leftover cofactor) and is now certified. Monic input is unchanged, order included. The order
// stays deterministic within a run, which is all the Puiseux BranchIdx convention needs.
func recombineFactorsMode(f *PolyInt, lifted []*PolyInt, p, pk *big.Int, tracer Tracer, meter *factorWorkMeter, mode factorQMode) ([]*PolyInt, bool, error) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}

	if isZeroPolyInt(f) {
		return nil, false, fmt.Errorf("recombination: invalid input polynomial")
	}
	if p == nil || p.Sign() <= 0 || pk == nil || pk.Sign() <= 0 {
		return nil, false, fmt.Errorf("recombination: invalid modulus")
	}

	n := len(lifted)
	if n == 0 {
		return []*PolyInt{f}, true, nil
	}
	if n == 1 {
		return []*PolyInt{f}, true, nil
	}

	// When the number of lifted modular factors is small, use exact classical
	// (Zassenhaus) subset recombination instead of the van Hoeij LLL lattice path.
	// Brute force here is at most 2^n exact divisibility checks (cheap for small n) and
	// avoids the exact-rational LLL Gram-Schmidt, whose coefficients explode in bit-size on
	// higher-degree polynomials with few factors (e.g. the degree-14, n=4 norm polynomial
	// from integrating sqrt(1+x^2+x^4+x^6)). It is correctness-preserving: a subset is
	// accepted only when its balanced product exactly divides f over Z.
	if n <= bruteForceRecombinationMaxFactors && !mode.forceLLLTier {
		// Price the whole brute-force sweep before it starts: at most 2^(n-1) subset products,
		// each a dense product at bitlen(p^k). Conservative by design -- most sweeps stop far
		// earlier, but the guard must decline before the work rather than after it.
		sweeps := uint64(1) << uint(n-1)
		if err := meter.admit("recombine-bruteforce",
			saturatingMul(sweeps, polyWorkUnits(f.Degree(), bitLenOf(pk)))); err != nil {
			return nil, false, err
		}
		return recombineFactorsBruteForce(f, lifted, pk), true, nil
	}
	if n <= tracePrunedRecombinationMaxFactors && !mode.forceLLLTier {
		// Trace-pruned exact Zassenhaus (Ferratica-iin8): complete recombination for
		// the 19..26 factor range, where raw 2^(n-1) divisibility checks are too slow but the
		// additive root-power-sum invariant prunes almost every subset with one integer
		// comparison. Bounded by a subset budget; on exhaustion it degrades like the LLL path.
		if err := meter.charge("recombine-trace",
			saturatingMul(uint64(tracePrunedRecombinationSubsetBudget/1000),
				polyWorkUnits(f.Degree(), bitLenOf(pk))/uint64(f.Degree()+1))); err != nil {
			return nil, false, err
		}
		if factors, ok := recombineFactorsTracePruned(f, lifted, pk, tracer); ok {
			// Complete for every f: the lc-normalized invariant never refutes a true subset
			// (Ferratica-86wt), and acceptance is by exact division.
			return factors, true, nil
		}
	}

	// Algorithm 16.22 step-9 acceptance bound:
	// B = sqrt(n+1) * 2^n * ||f||_inf  (using a safe integer ceil for sqrt).
	step9Bound := recombinationStep9Bound(f)
	fStar := polyIntFromCoeffVector(f.Coeffs)
	if fStar.LeadingCoeff().Sign() < 0 {
		fStar = scalePolyInt(fStar, big.NewInt(-1))
	}

	T := make(map[int]bool, n)
	for i := range lifted {
		T[i] = true
	}
	G := make([]*PolyInt, 0)

	for len(T) > 0 {
		uIdx := chooseMaxDegreeLiftedIndex(T, lifted)
		if uIdx < 0 {
			break
		}
		u := lifted[uIdx]
		d := u.Degree()
		nStar := fStar.Degree()
		found := false
		for j := d + 1; j <= nStar; j++ {
			// Price one lattice reduction before building it. The dimension-j lattice over
			// bitlen(p^k)-wide entries is the dominant cost of this tier, and the existing
			// lllRecombinationMaxBits/lllBoundedMaxIterations guards bound its SHAPE, not the
			// width of the exact rationals inside it.
			if err := meter.charge("lll", polyWorkUnits(j, bitLenOf(pk))); err != nil {
				return nil, false, err
			}
			shortCandidate, ok, guardTripped := shortVectorCandidateForDimensionWithTracer(u, pk, j, tracer)
			if mode.forceLLLGuardTrip {
				guardTripped = true // test hook: the bounded LLL degrade, on demand
			}
			if guardTripped {
				// The bounded LLL guard (bit-size or iteration budget) tripped: this lattice
				// family is ill-conditioned and larger j only builds larger lattices from the
				// same lifted factors, so retrying every remaining j would re-pay the capped
				// reduction cost ~nStar times for nothing. Stop the search for this u; the
				// step-10 fallthrough treats the remaining cofactor as irreducible (under-
				// factorization, correctness-preserving — Ferratica-7nt5/iin8).
				break
			}
			if !ok {
				continue
			}

			gStar := normalizePrimitivePolyInt(polyIntFromCoeffVector(shortCandidate.Coeffs))
			if gStar == nil || gStar.Degree() <= 0 || gStar.Degree() >= nStar {
				continue
			}

			S := modularDivisibilitySet(T, lifted, gStar, p)
			if len(S) == 0 {
				continue
			}

			hStar := reconstructComplementProductModPk(fStar.LeadingCoeff(), T, S, lifted, pk)
			hPrimitive := normalizePrimitivePolyInt(polyIntFromCoeffVector(hStar.Coeffs))
			if hPrimitive == nil {
				continue
			}

			lhs := new(big.Int).Mul(polyIntNorm1(gStar), polyIntNorm1(hPrimitive))
			if lhs.Cmp(step9Bound) > 0 {
				continue
			}

			quotient, divides := polyIntDivide(fStar, gStar)
			if !divides || quotient == nil {
				continue
			}

			nextFStar := normalizePrimitivePolyInt(polyIntFromCoeffVector(quotient.Coeffs))
			if nextFStar == nil {
				continue
			}
			if !polyIntEqualUpToSign(nextFStar, hPrimitive) {
				continue
			}

			G = append(G, gStar)
			for _, idx := range S {
				delete(T, idx)
			}
			fStar = nextFStar
			found = true
			tracer.Progress(fmt.Sprintf("Q-factorization: deterministic recombination accepted factor deg=%d (lattice dim=%d, |S|=%d)", gStar.Degree(), j, len(S)))

			if isConstantPolyInt(fStar) || isUnitPolyInt(fStar) {
				T = map[int]bool{}
			}
			break
		}

		if !found {
			// Step 10: if no split found for selected u, remaining f* is irreducible.
			G = append(G, normalizePrimitivePolyInt(polyIntFromCoeffVector(fStar.Coeffs)))
			T = map[int]bool{}
			tracer.Progress("Q-factorization: deterministic recombination found no further split; appending remaining irreducible factor")
		}
	}

	if len(G) == 0 {
		G = []*PolyInt{f}
	}
	if !mode.certify {
		return G, false, nil
	}
	return certifyFactorsByLiftedSubsets(G, lifted, p, pk, tracer, meter)
}

// lllRecombinationMaxBits bounds the bit-length of the exact-rational Gram-Schmidt coefficients in
// the van Hoeij LLL recombination lattice (Ferratica-7nt5). On an ill-conditioned lattice
// from a high-degree polynomial with >12 modular factors these explode super-polynomially and the
// reduction never finishes; past this bound the bounded LLL bails and the recombination loop
// degrades to "no split" (under-factorization, correctness-preserving) instead of hanging. It is
// far above what a well-conditioned recombination lattice ever reaches, so normal factorizations
// are unaffected. The complete remedy is a precision-controlled floating-point (L2/fplll) LLL with
// exact factor acceptance; this is the bounded-safety stopgap.
const lllRecombinationMaxBits = 100000

// bruteForceRecombinationMaxFactors is the largest number of Hensel-lifted modular factors for
// which exact classical (Zassenhaus) subset recombination is used. Exact recombination is
// COMPLETE — it accepts a subset only when its balanced product exactly divides the cofactor over
// Z, and it finds every true factor — so it is preferred over the van Hoeij single-factor LLL
// lattice path. That lattice path, with the Mignotte-sized Hensel lifting used here
// (2·landauBound·|lc|), can UNDER-factor hard reducible inputs: the lifting is large enough to
// recover a true factor's coefficients directly (what brute force needs) but NOT large enough for
// the lattice's shortest vector to BE the true factor, so it returns spurious large vectors and no
// split (Ferratica-iin8; e.g. the product of two distinct degree-16 Swinnerton-Dyer
// polynomials — 16 modular factors — was returned as a single degree-32 factor). The worst case
// here is an irreducible input, which searches Σ_{i≤n/2} C(n,i) ≈ 2^(n-1) subsets; n=18 bounds
// that to ~131072 exact divisibility checks (~5s, measured), keeping factorization bounded
// (never-hang) while covering the realistic moderate-factor regime correctly. Factor counts
// 19..26 use the trace-pruned exact recombination below (still complete); only counts above that
// fall back to the bounded exact LLL path (Ferratica-7nt5 / Phase B1: terminates but may
// under-factor — correctness-preserving), pending a proper van Hoeij knapsack-lattice
// recombination that would handle very large factor counts with a modest modulus.
const bruteForceRecombinationMaxFactors = 18

// recombineFactorsBruteForce performs exact classical (Zassenhaus) recombination of the
// Hensel-lifted modular factors. It searches subsets S of the still-available factors in
// increasing size and accepts S when the balanced product lc(f*)·∏_{i∈S} u_i (mod pk), made
// primitive, exactly divides the current cofactor f* over Z. No LLL is used.
//
// A true factor and its cofactor partition the lifted factors, so the smaller has size at
// most half the remaining count; searching sizes 1..⌊m/2⌋ therefore suffices, and "no such
// subset divides" implies the remaining cofactor is irreducible. Acceptance is by exact
// integer division, so the result is the unique factorization of f over Q (up to sign).
func recombineFactorsBruteForce(f *PolyInt, lifted []*PolyInt, pk *big.Int) []*PolyInt {
	fStar := polyIntFromCoeffVector(f.Coeffs)
	if fStar.LeadingCoeff().Sign() < 0 {
		fStar = scalePolyInt(fStar, big.NewInt(-1))
	}
	used := make([]bool, len(lifted))
	var G []*PolyInt

	for {
		if isConstantPolyInt(fStar) || isUnitPolyInt(fStar) {
			break
		}
		active := make([]int, 0, len(lifted))
		for i := range used {
			if !used[i] {
				active = append(active, i)
			}
		}
		if len(active) == 0 {
			break
		}
		found := false
		for s := 1; s <= len(active)/2 && !found; s++ {
			forEachCombination(active, s, func(S []int) bool {
				cand := normalizePrimitivePolyInt(subsetProductCandidate(fStar.LeadingCoeff(), S, lifted, pk))
				if cand == nil || cand.Degree() <= 0 || cand.Degree() >= fStar.Degree() {
					return false
				}
				quotient, divides := polyIntDivide(fStar, cand)
				if !divides || quotient == nil {
					return false
				}
				G = append(G, cand)
				for _, idx := range S {
					used[idx] = true
				}
				fStar = normalizePrimitivePolyInt(quotient)
				found = true
				return true // stop the enumeration; restart on the reduced cofactor
			})
		}
		if !found {
			break // remaining cofactor is irreducible
		}
	}

	if rem := normalizePrimitivePolyInt(fStar); rem != nil && rem.Degree() > 0 {
		G = append(G, rem)
	}
	if len(G) == 0 {
		return []*PolyInt{f}
	}
	return G
}

// tracePrunedRecombinationMaxFactors is the largest number of Hensel-lifted modular factors for
// which the trace-pruned exact Zassenhaus recombination is used (19..26; <= 18 uses the plain
// brute force above). The first root power sum is ADDITIVE over factor subsets:
// P1(prod_{i in S} u_i) = sum_{i in S} P1(u_i), with P1(u_i) = -coeff_{d_i-1}(u_i) / lc(u_i) mod
// p^k, the root sum of the MONIC lift of u_i (lifted[0] carries lc(f), so the division is needed
// for non-monic f). A TRUE factor g | f has |P1(g/lc(g))| <= deg(g) * rho with rho the Cauchy
// root bound of f, and lc(f) * P1(g/lc(g)) is an integer (van Hoeij 2002, Sec 2.3 Remark 4). So
// the integer lc(f) * sum_{i in S} P1(u_i) is at most |lc(f)| * deg_S * rho in absolute value —
// microscopic against p^k, which is sized to the COEFFICIENT bound 2*landauBound*|lc| — and a
// balanced(|lc(f)| * sum mod p^k) outside that range refutes the subset with one integer
// comparison, no polynomial multiplication or division. Almost every false subset fails it, so
// complete enumeration up to n=26 (sum of C(26,i), i <= 13, about 33M subsets in the irreducible
// worst case) stays bounded under the subset budget below.
const tracePrunedRecombinationMaxFactors = 26

// tracePrunedRecombinationSubsetBudget bounds the total number of subsets enumerated by the
// trace-pruned recombination (never-hang). The n=26 irreducible worst case enumerates ~33M
// subsets at a few big.Int additions each; on budget exhaustion the routine reports !ok and the
// caller falls through to the bounded LLL path (under-factoring, correctness-preserving).
const tracePrunedRecombinationSubsetBudget = 40_000_000

// polyIntCauchyRootBoundCeil returns an integer upper bound for the absolute value of every
// complex root of f: 1 + max_i |a_i| / |a_n| (Cauchy's bound), with the division rounded up.
func polyIntCauchyRootBoundCeil(f *PolyInt) *big.Int {
	if f == nil || len(f.Coeffs) == 0 {
		return big.NewInt(1)
	}
	lc := new(big.Int).Abs(f.LeadingCoeff())
	if lc.Sign() == 0 {
		return big.NewInt(1)
	}
	maxAbs := big.NewInt(0)
	for i := 0; i < len(f.Coeffs)-1; i++ {
		if f.Coeffs[i] == nil {
			continue
		}
		a := new(big.Int).Abs(f.Coeffs[i])
		if a.Cmp(maxAbs) > 0 {
			maxAbs = a
		}
	}
	// ceil(maxAbs/lc) + 1
	q, r := new(big.Int).QuoRem(maxAbs, lc, new(big.Int))
	if r.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return q.Add(q, big.NewInt(1))
}

// recombineFactorsTracePruned performs exact Zassenhaus subset recombination with root
// power-sum pruning (see tracePrunedRecombinationMaxFactors). Acceptance is identical to the
// plain brute force: a subset is accepted only when its balanced product exactly divides the
// current cofactor over Z, so the result is the unique factorization of f over Q (up to sign)
// whenever the enumeration completes. ok=false means the subset budget was exhausted before the
// enumeration completed (or no sound invariant exists because some lifted leading coefficient is
// not invertible mod p^k); the caller then falls through to the bounded LLL path.
//
// THE PRUNING INVARIANT IS THE LC-NORMALIZED ONE FOR EVERY f, monic or not.
//
// Source: M. van Hoeij, Factoring Polynomials and the Knapsack Problem, J. Number Theory 95
// (2002), Section 2.3 Remark 4 (p.184): for a non-monic f with leading coefficient c_N, a monic
// rational factor g has c_N^i Tr_i(g) in Z, not Tr_i(g) in Z, so every trace Tr_i is replaced by
// c_N^i Tr_i. Here i = 1 (Tr_1 = the root sum = P1), and the size bound is p.174's
// |Tr_i(g)| <= d B^i for a rational factor of degree <= d and B a bound on the absolute values of
// the complex roots of f (here the Cauchy bound rho below).
//
// The mathematics, for one subset S of the lifted factors u_i (lc(u_i) invertible mod p^k):
//
//   - P1(u_i) is the root sum of the MONIC lift monic(u_i) = u_i / lc(u_i), that is
//     -coeff_{d_i-1}(u_i) * lc(u_i)^{-1} mod p^k. This is what the code computes. (The historic code
//     took -coeff_{d_i-1}(u_i) as it stands. lifted[0] is seeded as lc(f)*u_0, so for it that is lc(f)
//     times a root sum, not a root sum.)
//   - A true factor g | f over Z has lc(g) | lc(f), and p does not divide lc(f) (p is a good prime),
//     so lc(g) is a unit mod p^k. By uniqueness of the Hensel lift, g / lc(g) == prod_{i in S}
//     monic(u_i) mod p^k for the subset S of lifts that g reduces to. Root sums are additive over
//     products, so sum_{i in S} P1(u_i) == Tr_1(g/lc(g)) = -g_{m-1}/lc(g) mod p^k, with m = deg g.
//   - Hence lc(f) * sum_{i in S} P1(u_i) == -(lc(f)/lc(g)) * g_{m-1} mod p^k, and the right-hand
//     side is an INTEGER because lc(g) | lc(f). That is Remark 4 with c_N = lc(f), i = 1.
//   - Its size: every root of g is a root of f, so |Tr_1(g/lc(g))| <= deg(g) * rho and the integer
//     is at most |lc(f)| * deg_S * rho in absolute value, with deg_S = sum_{i in S} deg(u_i) = deg g.
//   - Precision, i.e. why the balanced residue IS that integer and the test cannot refute a true
//     subset. rho = ceil(max_{i<n}|a_i| / |lc|) + 1 <= ||f||_inf + 2 (Cauchy), and n = deg f >= 19 in
//     this tier (>= 19 lifted factors, each of degree >= 1), so
//     |lc(f)| * deg_S * rho <= |lc(f)| * n * (||f||_inf + 2) < |lc(f)| * 2^n * ||f||_inf
//     = |lc(f)| * landauBound(f) <= p^k / 2, the Hensel target modulus being
//     2 * landauBound(f) * |lc(f)| (factorUnivariateQCore). So the integer lies strictly inside the
//     balanced range (-p^k/2, p^k/2] and equals its balanced residue.
//   - rho and |lc(f)| are computed once from the INPUT f and kept for later passes. This stays valid
//     for the shrinking cofactor, because every factor of the cofactor is a factor of f, and the
//     lc-normalized sum of a subset of lifts is a property of that subset alone.
//
// So a subset whose balanced |lc(f) * sum P1| exceeds |lc(f)| * deg_S * rho cannot be the residue
// set of a true factor and is refuted with one integer comparison. For monic f every lc(u_i) = 1
// and lc(f) = 1, so this is exactly the historic invariant and monic outputs are unchanged.
//
// History: Ferratica-peu9 found that the historic monic-only invariant refutes true subsets
// for non-monic f ((2x+1)(3x+1) prod_{i<=17}(x-i) came back with the reducible 6x^2+5x+1);
// Ferratica-86wt made the sound lc-normalized invariant the only one.
func recombineFactorsTracePruned(f *PolyInt, lifted []*PolyInt, pk *big.Int, tracer Tracer) ([]*PolyInt, bool) {
	fStar := polyIntFromCoeffVector(f.Coeffs)
	if fStar.LeadingCoeff().Sign() < 0 {
		fStar = scalePolyInt(fStar, big.NewInt(-1))
	}
	rho := polyIntCauchyRootBoundCeil(fStar)
	halfPk := new(big.Int).Rsh(pk, 1)
	lcScale := new(big.Int).Abs(fStar.LeadingCoeff())

	// First root power sum of the MONIC lift of each lifted factor:
	// P1(u_i) = -coeff_{d_i-1}(u_i) * lc(u_i)^{-1} mod p^k.
	p1 := make([]*big.Int, len(lifted))
	for i, u := range lifted {
		p1[i] = big.NewInt(0)
		if u != nil && u.Degree() >= 1 && u.Degree() < len(u.Coeffs) {
			if c := u.Coeffs[u.Degree()-1]; c != nil {
				p1[i] = new(big.Int).Neg(c)
			}
			inv := new(big.Int).ModInverse(new(big.Int).Mod(u.LeadingCoeff(), pk), pk)
			if inv == nil {
				return nil, false // lc not invertible mod p^k: no sound invariant, degrade
			}
			p1[i] = new(big.Int).Mod(new(big.Int).Mul(p1[i], inv), pk)
		}
	}
	balanced := func(v *big.Int) *big.Int {
		out := new(big.Int).Mod(v, pk)
		if out.Cmp(halfPk) > 0 {
			out.Sub(out, pk)
		}
		return out
	}

	used := make([]bool, len(lifted))
	var G []*PolyInt
	budget := tracePrunedRecombinationSubsetBudget

	for {
		if isConstantPolyInt(fStar) || isUnitPolyInt(fStar) {
			break
		}
		active := make([]int, 0, len(lifted))
		for i := range used {
			if !used[i] {
				active = append(active, i)
			}
		}
		if len(active) == 0 {
			break
		}
		found := false
		for size := 1; size <= len(active)/2 && !found; size++ {
			forEachCombination(active, size, func(S []int) bool {
				if budget--; budget < 0 {
					return true // budget exhausted: stop enumerating
				}
				// Power-sum pruning (van Hoeij 2002, Sec 2.3 Remark 4): for a true factor g,
				// |lc(f) * Tr_1(g/lc(g))| <= |lc(f)| * deg_S * rho.
				sum := new(big.Int)
				degS := 0
				for _, idx := range S {
					sum.Add(sum, p1[idx])
					degS += lifted[idx].Degree()
				}
				bound := new(big.Int).Mul(big.NewInt(int64(degS)), rho)
				bound.Mul(bound, lcScale)
				sum.Mul(sum, lcScale)
				if new(big.Int).Abs(balanced(sum)).Cmp(bound) > 0 {
					return false // refuted by the additive power-sum invariant
				}
				cand := normalizePrimitivePolyInt(subsetProductCandidate(fStar.LeadingCoeff(), S, lifted, pk))
				if cand == nil || cand.Degree() <= 0 || cand.Degree() >= fStar.Degree() {
					return false
				}
				quotient, divides := polyIntDivide(fStar, cand)
				if !divides || quotient == nil {
					return false
				}
				G = append(G, cand)
				for _, idx := range S {
					used[idx] = true
				}
				fStar = normalizePrimitivePolyInt(quotient)
				found = true
				return true
			})
			if budget < 0 {
				tracer.Progress(fmt.Sprintf("Q-factorization: trace-pruned recombination subset budget exhausted (n=%d); degrading to LLL path", len(active)))
				return nil, false
			}
		}
		if !found {
			break // no subset divides: remaining cofactor is irreducible
		}
	}

	if rem := normalizePrimitivePolyInt(fStar); rem != nil && rem.Degree() > 0 {
		G = append(G, rem)
	}
	if len(G) == 0 {
		return []*PolyInt{f}, true
	}
	tracer.Progress(fmt.Sprintf("Q-factorization: trace-pruned recombination found %d factor(s)", len(G)))
	return G, true
}

// subsetProductCandidate returns lc·∏_{i∈S} lifted[i] reduced symmetrically mod pk.
func subsetProductCandidate(lc *big.Int, S []int, lifted []*PolyInt, pk *big.Int) *PolyInt {
	prod := &PolyInt{Coeffs: []*big.Int{new(big.Int).Set(lc)}}
	for _, idx := range S {
		if idx < 0 || idx >= len(lifted) || lifted[idx] == nil {
			continue
		}
		prod = reducePolyIntSymmetricMod(mulPolyInt(prod, lifted[idx]), pk)
	}
	return reducePolyIntSymmetricMod(prod, pk)
}

func chooseMaxDegreeLiftedIndex(T map[int]bool, lifted []*PolyInt) int {
	bestIdx := -1
	bestDeg := -1
	for idx := range T {
		if idx < 0 || idx >= len(lifted) || lifted[idx] == nil {
			continue
		}
		d := lifted[idx].Degree()
		if d > bestDeg || (d == bestDeg && idx < bestIdx) {
			bestDeg = d
			bestIdx = idx
		}
	}
	return bestIdx
}

func shortVectorCandidateForDimensionWithTracer(u *PolyInt, modulus *big.Int, j int, tracer Tracer) (*PolyInt, bool, bool) {
	candidate, report, ok := shortVectorCandidateForDimensionWithReducer(u, modulus, j, boundedExactIntLLLReducer{maxBits: lllRecombinationMaxBits})
	traceLLLRecombinationMetrics(tracer, report)
	return candidate, ok, report.Reduction.GuardTripped
}

func shortVectorCandidateForDimensionWithReducer(u *PolyInt, modulus *big.Int, j int, reducer intLLLReducer) (*PolyInt, lllRecombinationReport, bool) {
	report := lllRecombinationReport{
		LatticeDimension: j,
		Status:           "not_built",
	}
	basis, err := buildLLLRecombinationLattice(u, modulus, j)
	if err != nil {
		report.Status = "lattice_error"
		report.Error = err.Error()
		return nil, report, false
	}
	report.LatticeDimension = len(basis)
	report.LatticeColumns = lllBasisColumnCount(basis)
	// Bound the exact-rational LLL: on an ill-conditioned van Hoeij recombination lattice (a
	// high-degree polynomial with >12 modular factors, Ferratica-7nt5) the Gram-Schmidt
	// coefficients explode in bit-size and the reduction never finishes. Cap the bit-length; on
	// overflow LLLReduceIntBasisBounded returns an error, this returns (nil,false), and the van
	// Hoeij loop degrades to "no split for this factor" (treats the remainder as irreducible) —
	// an under-factorization that is correctness-preserving for the Rothstein-Trager log part,
	// never a hang. The bound is generous, so well-conditioned lattices are unaffected.
	reduced, metrics := reduceIntBasisWithMetrics(basis, reducer)
	report.Reduction = metrics
	if metrics.Status == "error" || len(reduced) == 0 {
		report.Status = "reduction_error"
		if metrics.Error != "" {
			report.Error = metrics.Error
		}
		return nil, report, false
	}
	report.Status = "no_candidate"
	for _, row := range reduced {
		candidate := normalizePrimitivePolyInt(polyIntFromCoeffVector(row))
		if candidate == nil || candidate.Degree() <= 0 || candidate.Degree() >= j {
			continue
		}
		report.Status = "candidate"
		report.CandidateDegree = candidate.Degree()
		return candidate, report, true
	}
	return nil, report, false
}

type lllRecombinationReport struct {
	LatticeDimension int
	LatticeColumns   int
	Reduction        lllReductionMetrics
	Status           string
	CandidateDegree  int
	Error            string
}

func traceLLLRecombinationMetrics(tracer Tracer, report lllRecombinationReport) {
	if tracer == nil {
		return
	}
	detail := fmt.Sprintf(
		"Q-factorization: LLL recombination reducer=%s rows=%d cols=%d input_max_bits=%d max_bits=%d status=%s",
		report.Reduction.Reducer,
		report.LatticeDimension,
		report.LatticeColumns,
		report.Reduction.InputMaxBits,
		report.Reduction.MaxBits,
		report.Status,
	)
	if report.CandidateDegree > 0 {
		detail += fmt.Sprintf(" candidate_degree=%d", report.CandidateDegree)
	}
	if report.Reduction.GuardTripped {
		detail += " guard_tripped=true"
	}
	if report.Error != "" {
		detail += " error=" + report.Error
	}
	tracer.Progress(detail)
}

func modularDivisibilitySet(T map[int]bool, lifted []*PolyInt, gStar *PolyInt, p *big.Int) []int {
	gMod := toModP(gStar, p).Monic()
	indices := sortedLiftedIndices(T)
	S := make([]int, 0)
	for _, idx := range indices {
		if idx < 0 || idx >= len(lifted) || lifted[idx] == nil {
			continue
		}
		hMod := toModP(lifted[idx], p).Monic()
		_, rem, err := gMod.Div(hMod)
		if err == nil && rem.IsZero() {
			S = append(S, idx)
		}
	}
	return S
}

func reconstructComplementProductModPk(b *big.Int, T map[int]bool, S []int, lifted []*PolyInt, pk *big.Int) *PolyInt {
	excluded := make(map[int]bool, len(S))
	for _, idx := range S {
		excluded[idx] = true
	}
	prod := &PolyInt{Coeffs: []*big.Int{new(big.Int).Set(b)}}
	for _, idx := range sortedLiftedIndices(T) {
		if excluded[idx] || idx < 0 || idx >= len(lifted) || lifted[idx] == nil {
			continue
		}
		prod = mulPolyInt(prod, lifted[idx])
		prod = reducePolyIntSymmetricMod(prod, pk)
	}
	return reducePolyIntSymmetricMod(prod, pk)
}

func sortedLiftedIndices(T map[int]bool) []int {
	indices := make([]int, 0, len(T))
	for idx := range T {
		indices = append(indices, idx)
	}
	sort.Ints(indices)
	return indices
}

func reducePolyIntSymmetricMod(f *PolyInt, mod *big.Int) *PolyInt {
	if f == nil || mod == nil || mod.Sign() <= 0 {
		return f
	}
	coeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		coeffs[i] = balancedResidue(c, mod)
	}
	return &PolyInt{Coeffs: coeffs}
}

func polyIntNorm1(f *PolyInt) *big.Int {
	sum := big.NewInt(0)
	if f == nil {
		return sum
	}
	for _, c := range f.Coeffs {
		sum.Add(sum, new(big.Int).Abs(c))
	}
	return sum
}

func polyIntEqualUpToSign(a, b *PolyInt) bool {
	if a == nil || b == nil {
		return a == b
	}
	if len(a.Coeffs) != len(b.Coeffs) {
		return false
	}
	same := true
	neg := true
	for i := range a.Coeffs {
		if a.Coeffs[i].Cmp(b.Coeffs[i]) != 0 {
			same = false
		}
		if a.Coeffs[i].Cmp(new(big.Int).Neg(b.Coeffs[i])) != 0 {
			neg = false
		}
		if !same && !neg {
			return false
		}
	}
	return true
}

func recombinationStep9Bound(f *PolyInt) *big.Int {
	if isZeroPolyInt(f) {
		return big.NewInt(0)
	}
	n := f.Degree()
	A := big.NewInt(0)
	for _, c := range f.Coeffs {
		abs := new(big.Int).Abs(c)
		if abs.Cmp(A) > 0 {
			A = abs
		}
	}
	if A.Sign() == 0 {
		return big.NewInt(0)
	}
	twoPowN := new(big.Int).Lsh(big.NewInt(1), uint(max(0, n)))
	sqrtTerm := ceilSqrtBigInt(big.NewInt(int64(n + 1)))
	bound := new(big.Int).Mul(A, twoPowN)
	bound.Mul(bound, sqrtTerm)
	return bound
}

func ceilSqrtBigInt(n *big.Int) *big.Int {
	if n == nil || n.Sign() <= 0 {
		return big.NewInt(0)
	}
	s := new(big.Int).Sqrt(n)
	sq := new(big.Int).Mul(s, s)
	if sq.Cmp(n) < 0 {
		s = s.Add(s, big.NewInt(1))
	}
	return s
}

// tryRecombineByLLL attempts to recover one true factor from remaining using an
// LLL short-vector lattice built from one modular factor u and modulus p^k.
//
// This follows the short-vector idea in MCA Algorithm 16.22 (step 8), with
// final acceptance guarded by exact trial division in Z[x].
func tryRecombineByLLL(remaining *PolyInt, lifted []*PolyInt, modulus *big.Int, maxCoeffBound *big.Int, tracer Tracer) (*PolyInt, *PolyInt, bool) {
	if remaining == nil || remaining.Degree() <= 1 || len(lifted) == 0 || modulus == nil || modulus.Sign() == 0 {
		return nil, nil, false
	}

	ordered := make([]*PolyInt, 0, len(lifted))
	for _, g := range lifted {
		if g == nil || g.Degree() <= 0 {
			continue
		}
		ordered = append(ordered, g)
	}
	sort.Slice(ordered, func(i, j int) bool {
		di := ordered[i].Degree()
		dj := ordered[j].Degree()
		if di != dj {
			return di > dj
		}
		return len(ordered[i].Coeffs) > len(ordered[j].Coeffs)
	})

	for _, u := range ordered {
		d := u.Degree()
		nStar := remaining.Degree()
		if d <= 0 || d >= nStar {
			continue
		}
		for j := d + 1; j <= nStar; j++ {
			basis, err := buildLLLRecombinationLattice(u, modulus, j)
			if err != nil {
				continue
			}
			reduced, err := LLLReduceIntBasis(basis)
			if err != nil || len(reduced) == 0 {
				continue
			}

			limitRows := len(reduced)
			if limitRows > 4 {
				limitRows = 4
			}
			for r := 0; r < limitRows; r++ {
				candidate := normalizePrimitivePolyInt(polyIntFromCoeffVector(reduced[r]))
				if candidate == nil || candidate.Degree() <= 0 || candidate.Degree() >= nStar {
					continue
				}
				if !coefficientsWithinBound(candidate, maxCoeffBound) {
					continue
				}
				quotient, divides := polyIntDivide(remaining, candidate)
				if !divides || quotient == nil {
					continue
				}
				if tracer != nil {
					tracer.Progress(fmt.Sprintf("Q-factorization: LLL recombination found factor deg=%d (lattice dim=%d)", candidate.Degree(), j))
				}
				return candidate, quotient, true
			}
		}
	}

	return nil, nil, false
}

func buildLLLRecombinationLattice(u *PolyInt, modulus *big.Int, j int) ([][]*big.Int, error) {
	if u == nil || modulus == nil || modulus.Sign() == 0 {
		return nil, fmt.Errorf("lll recombination: invalid inputs")
	}
	d := u.Degree()
	if d <= 0 || j <= d {
		return nil, fmt.Errorf("lll recombination: need j > deg(u)")
	}

	zeroRow := func() []*big.Int {
		row := make([]*big.Int, j)
		for i := 0; i < j; i++ {
			row[i] = big.NewInt(0)
		}
		return row
	}

	basis := make([][]*big.Int, 0, j)

	// Coefficient vectors of u*x^i for 0 <= i < j-d.
	for shift := 0; shift < j-d; shift++ {
		row := zeroRow()
		for exp, c := range u.Coeffs {
			idx := exp + shift
			if idx >= j {
				continue
			}
			row[idx] = new(big.Int).Set(c)
		}
		basis = append(basis, row)
	}

	// Coefficient vectors of (p^k)*x^i for 0 <= i < d.
	for i := 0; i < d; i++ {
		row := zeroRow()
		row[i] = new(big.Int).Set(modulus)
		basis = append(basis, row)
	}

	if len(basis) != j {
		return nil, fmt.Errorf("lll recombination: basis rank mismatch (got %d want %d)", len(basis), j)
	}
	return basis, nil
}

func polyIntFromCoeffVector(v []*big.Int) *PolyInt {
	if len(v) == 0 {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	coeffs := make([]*big.Int, len(v))
	for i := range v {
		coeffs[i] = new(big.Int).Set(v[i])
	}
	for len(coeffs) > 1 && coeffs[len(coeffs)-1].Sign() == 0 {
		coeffs = coeffs[:len(coeffs)-1]
	}
	return &PolyInt{Coeffs: coeffs}
}

func normalizePrimitivePolyInt(p *PolyInt) *PolyInt {
	if p == nil || len(p.Coeffs) == 0 {
		return nil
	}
	for len(p.Coeffs) > 1 && p.Coeffs[len(p.Coeffs)-1].Sign() == 0 {
		p.Coeffs = p.Coeffs[:len(p.Coeffs)-1]
	}
	if len(p.Coeffs) == 0 {
		return nil
	}

	content := p.Content()
	if content.Sign() != 0 {
		absContent := new(big.Int).Abs(content)
		if absContent.Cmp(big.NewInt(1)) != 0 {
			p = p.DivByConst(absContent)
		}
	}

	if p.LeadingCoeff().Sign() < 0 {
		p = scalePolyInt(p, big.NewInt(-1))
	}
	return p
}

// forEachCombination iterates over all k-combinations of arr (indices in increasing order)
// and calls cb(subset). If cb returns true, iteration stops early.
func forEachCombination(arr []int, k int, cb func(subset []int) bool) {
	if k <= 0 || k > len(arr) {
		return
	}
	subset := make([]int, k)
	var rec func(start, depth int) bool
	rec = func(start, depth int) bool {
		if depth == k {
			// subset already populated
			return cb(subset)
		}
		// Ensure enough remaining elements to fill subset.
		for i := start; i <= len(arr)-(k-depth); i++ {
			subset[depth] = arr[i]
			if rec(i+1, depth+1) {
				return true
			}
		}
		return false
	}
	_ = rec(0, 0)
}

// coefficientsWithinBound checks if all coefficients are <= bound in absolute value
func coefficientsWithinBound(f *PolyInt, bound *big.Int) bool {
	for _, c := range f.Coeffs {
		abs := new(big.Int).Abs(c)
		if abs.Cmp(bound) > 0 {
			return false
		}
	}
	return true
}

// polyIntDivide performs polynomial division over Z
// Returns (quotient, true) if division is exact, (nil, false) otherwise
func polyIntDivide(a, b *PolyInt) (*PolyInt, bool) {
	if b.Degree() > a.Degree() {
		return nil, false
	}
	if b.Degree() == 0 {
		// b is constant
		bc := b.LeadingCoeff()
		if bc.Sign() == 0 {
			return nil, false
		}
		// Check if bc divides all coefficients of a
		result := make([]*big.Int, len(a.Coeffs))
		for i, c := range a.Coeffs {
			q, r := new(big.Int).QuoRem(c, bc, new(big.Int))
			if r.Sign() != 0 {
				return nil, false
			}
			result[i] = q
		}
		return &PolyInt{Coeffs: result}, true
	}

	// Polynomial long division
	remainder := make([]*big.Int, len(a.Coeffs))
	for i, c := range a.Coeffs {
		remainder[i] = new(big.Int).Set(c)
	}

	quotient := make([]*big.Int, a.Degree()-b.Degree()+1)
	for i := range quotient {
		quotient[i] = big.NewInt(0)
	}

	lcB := b.LeadingCoeff()

	for len(remainder) > 0 && len(remainder)-1 >= b.Degree() {
		// Current degree of remainder
		degR := len(remainder) - 1
		lcR := remainder[degR]

		// Division of leading coefficients must be exact
		if lcR.Sign() == 0 {
			// Remove leading zero and continue
			remainder = remainder[:degR]
			continue
		}

		q, r := new(big.Int).QuoRem(lcR, lcB, new(big.Int))
		if r.Sign() != 0 {
			// Division not exact
			return nil, false
		}

		// Degree of this quotient term
		degQ := degR - b.Degree()
		quotient[degQ] = q

		// Subtract q * b * x^degQ from remainder
		for i := 0; i <= b.Degree(); i++ {
			idx := i + degQ
			term := new(big.Int).Mul(q, b.Coeffs[i])
			remainder[idx].Sub(remainder[idx], term)
		}

		// Remove leading zero
		remainder = remainder[:degR]
	}

	// Check if remainder is zero
	for _, c := range remainder {
		if c.Sign() != 0 {
			return nil, false
		}
	}

	// Trim leading zeros from quotient
	for len(quotient) > 1 && quotient[len(quotient)-1].Sign() == 0 {
		quotient = quotient[:len(quotient)-1]
	}

	return &PolyInt{Coeffs: quotient}, true
}

func isConstantPolyInt(f *PolyInt) bool {
	return f.Degree() == 0
}

func isZeroPolyInt(f *PolyInt) bool {
	return f == nil || (f.Degree() == 0 && len(f.Coeffs) > 0 && f.Coeffs[0].Sign() == 0)
}

func isUnitPolyInt(f *PolyInt) bool {
	if f.Degree() != 0 {
		return false
	}
	if len(f.Coeffs) == 0 {
		return false
	}
	c := f.Coeffs[0]
	return c.Cmp(big.NewInt(1)) == 0 || c.Cmp(big.NewInt(-1)) == 0
}

// --- Additional Helpers ---

func polyModPToPolyInt(f *PolyModP) *PolyInt {
	coeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		coeffs[i] = new(big.Int).Set(c)
	}
	return &PolyInt{Coeffs: coeffs}
}

func scalePolyInt(f *PolyInt, s *big.Int) *PolyInt {
	coeffs := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		coeffs[i] = new(big.Int).Mul(c, s)
	}
	return &PolyInt{Coeffs: coeffs}
}

func addPolyInt(a, b *PolyInt) *PolyInt {
	deg := a.Degree()
	if b.Degree() > deg {
		deg = b.Degree()
	}
	coeffs := make([]*big.Int, deg+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}

	for i := 0; i <= deg; i++ {
		if i <= a.Degree() {
			coeffs[i].Add(coeffs[i], a.Coeffs[i])
		}
		if i <= b.Degree() {
			coeffs[i].Add(coeffs[i], b.Coeffs[i])
		}
	}
	return &PolyInt{Coeffs: coeffs}
}

func subPolyInt(a, b *PolyInt) *PolyInt {
	deg := a.Degree()
	if b.Degree() > deg {
		deg = b.Degree()
	}
	coeffs := make([]*big.Int, deg+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}

	for i := 0; i <= deg; i++ {
		if i <= a.Degree() {
			coeffs[i].Add(coeffs[i], a.Coeffs[i])
		}
		if i <= b.Degree() {
			coeffs[i].Sub(coeffs[i], b.Coeffs[i])
		}
	}
	return &PolyInt{Coeffs: coeffs}
}

func mulPolyInt(a, b *PolyInt) *PolyInt {
	if a == nil || b == nil {
		return &PolyInt{Coeffs: []*big.Int{big.NewInt(0)}}
	}
	coeffs := mulIntCoeffAdaptive(a.Coeffs, b.Coeffs)
	if len(coeffs) == 0 {
		coeffs = []*big.Int{big.NewInt(0)}
	}
	return &PolyInt{Coeffs: coeffs}
}

func divPolyIntByBigInt(f *PolyInt, m *big.Int) (*PolyInt, error) {
	coeffs := make([]*big.Int, len(f.Coeffs))
	rem := new(big.Int)
	for i, c := range f.Coeffs {
		q, r := new(big.Int).QuoRem(c, m, rem)
		if r.Sign() != 0 {
			return nil, fmt.Errorf("division not exact for coeff %d: %v %% %v = %v", i, c, m, r)
		}
		coeffs[i] = q
	}
	return &PolyInt{Coeffs: coeffs}, nil
}

func landauBound(f *PolyInt) *big.Int {
	maxCoeff := big.NewInt(0)
	for _, c := range f.Coeffs {
		abs := new(big.Int).Abs(c)
		if abs.Cmp(maxCoeff) > 0 {
			maxCoeff = abs
		}
	}
	n := f.Degree()
	bound := new(big.Int).Lsh(maxCoeff, uint(n))
	return bound
}

func PolyExtendedGCDModP(a, b *PolyModP) (*PolyModP, *PolyModP, *PolyModP, error) {
	if a.P.Cmp(b.P) != 0 {
		return nil, nil, nil, errors.New("moduli mismatch")
	}

	oldR, r := a, b
	oldS, s := NewPolyModP([]*big.Int{big.NewInt(1)}, a.P), NewPolyModP([]*big.Int{big.NewInt(0)}, a.P)
	oldT, t := NewPolyModP([]*big.Int{big.NewInt(0)}, a.P), NewPolyModP([]*big.Int{big.NewInt(1)}, a.P)

	for !r.IsZero() {
		q, rem, err := oldR.Div(r)
		if err != nil {
			return nil, nil, nil, err
		}

		oldR, r = r, rem

		termS, mulErr := q.Mul(s)
		if mulErr != nil {
			return nil, nil, nil, mulErr
		}
		nextS, subErr := oldS.Sub(termS)
		if subErr != nil {
			return nil, nil, nil, subErr
		}
		oldS, s = s, nextS

		termT, mulErr2 := q.Mul(t)
		if mulErr2 != nil {
			return nil, nil, nil, mulErr2
		}
		nextT, subErr2 := oldT.Sub(termT)
		if subErr2 != nil {
			return nil, nil, nil, subErr2
		}
		oldT, t = t, nextT
	}

	lc := oldR.LeadingCoeff()
	invLc := new(big.Int).ModInverse(lc, a.P)

	scale := NewPolyModP([]*big.Int{invLc}, a.P)
	var mulErr error
	oldR, mulErr = oldR.Mul(scale)
	if mulErr != nil {
		return nil, nil, nil, mulErr
	}
	oldS, mulErr = oldS.Mul(scale)
	if mulErr != nil {
		return nil, nil, nil, mulErr
	}
	oldT, mulErr = oldT.Mul(scale)
	if mulErr != nil {
		return nil, nil, nil, mulErr
	}

	return oldS, oldT, oldR, nil
}
