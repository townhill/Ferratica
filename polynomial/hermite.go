package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

// hermiteSquarefree is a test hook to force squarefree failures and verify
// the linear-algorithm fallback path deterministically.
var hermiteSquarefree = Squarefree

// HermiteReduce performs Hermite reduction (quadratic version) on a rational function A/D.
//
// Given polynomials A and D in K[t] where D is nonzero and coprime with A, and a derivation
// deriv acting on the coefficient field (for example, d/dx with Dt defined), this function
// returns polynomials g_num, g_den, h_num and h_den such that
//
//	A/D = d/dx (g_num/g_den) + h_num/h_den
//
// where the derivative d/dx is computed using the provided DiffOperator on the coefficients
// and with respect to the main variable of A and D.  The remainder h_num/h_den has a
// square‑free denominator.  The caller may then integrate h_num/h_den by partial fraction
// decomposition.  Both g and h are returned as pairs of PolyOverField values representing
// their numerators and denominators.
//
// The algorithm follows the Hermite reduction described by Bronstein.  It repeatedly
// factorises the denominator into square‑free components and removes repeated factors
// from the integrand by solving extended Euclidean problems.  If any exact division
// fails internally, an error is returned.
//
// An optional Tracer can be passed to capture algorithm steps for educational purposes.
func HermiteReduce(A, DPoly *PolyOverField, deriv *DiffOperator, tracers ...Tracer) (
	g_num, g_den, h_num, h_den *PolyOverField, err error) {
	return hermiteReduceStep(A, DPoly, deriv, nil, tracers...)
}

// hermiteReduceStep is HermiteReduce recording its values on step (steps mode,
// Ferratica-k3wnj): SquareFree(D), then for each factor V = D_i the cofactor U = D/V^i and,
// for each j, the solution (B, C) of the box's ExtendedEuclidean and the new A. A nil step records
// nothing.
func hermiteReduceStep(A, DPoly *PolyOverField, deriv *DiffOperator, step *DerivationStep, tracers ...Tracer) (
	g_num, g_den, h_num, h_den *PolyOverField, err error) {
	defer BrownFallbackScope()()
	// Resolve tracer
	var tracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
	}

	tracer.PushSection("Hermite Reduction")
	defer tracer.PopSection()

	// Normalise inputs and check denominator
	A = normalizePolyOverFieldInput(A)
	DPoly = normalizePolyOverFieldInput(DPoly)
	if DPoly.IsZero() {
		return nil, nil, nil, nil, errors.New("hermitereduce: denominator cannot be zero")
	}
	// If no derivation provided, create a default one that differentiates
	// the main field variable with respect to itself.  This corresponds to
	// computing the formal derivative d/dx on polynomials in x with constant
	// coefficients, as needed for basic Hermite reduction.  Additional
	// derivations can be supplied by the caller via the DiffOperator.
	if deriv == nil {
		// Determine the field variable from A or DPoly.  If both are constants,
		// the map will be empty and derivatives of polynomials are zero.
		var fieldVar string
		if A != nil && A.Var != "" {
			fieldVar = A.Var
		} else if DPoly != nil && DPoly.Var != "" {
			fieldVar = DPoly.Var
		}
		if fieldVar != "" {
			deriv = &DiffOperator{VarDeriv: map[string]*RationalFunc{fieldVar: rationalOne}}
		}
	}
	// Initialise g = 0/1
	g_num = NewPolyOverFieldZero()
	g_den = NewPolyOverFieldConst(NewRationalOne())
	// Working copies of A and D
	A_work := A
	D_work := DPoly
	// Compute square‑free factorisation of D_work
	// Squarefree returns [content, A1, A2, ...] such that D = content * A1^1 * A2^2 * ...
	tracer.AddStep("Square-free Factorization", "Computing square-free factors of denominator", DPoly.String())
	factors, err := hermiteSquarefree(D_work)
	if err != nil {
		// Fallback: use Mack's linear Hermite algorithm with full derivation support.
		// This avoids relying on explicit squarefree factorization while preserving the
		// exact differential-field mathematics.
		tracer.AddStep("Linear Hermite Fallback", "Squarefree factorization failed, switching to derivation-aware linear Hermite reduction", err.Error())
		if step != nil {
			step.Deviation = "SquareFree(D) failed (" + err.Error() + "), so Mack's linear version (Bronstein box p.44) ran instead"
		}
		gNum, gDen, hNum, hDen, lerr := HermiteReduceLinearWithDerivation(A_work, D_work, deriv, tracer)
		if lerr != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: squarefree factorisation failed: %w; linear fallback failed: %v", err, lerr)
		}
		return gNum, gDen, hNum, hDen, nil
	}
	// Number of square‑free factors (excluding content)
	m := len(factors) - 1
	if step != nil {
		parts := make([]string, 0, m)
		for _, f := range factors[1:] {
			parts = append(parts, f.String())
		}
		step.AddWork("SquareFree(D) = (D_1, ..., D_m)", "("+strings.Join(parts, ", ")+")")
	}
	if m <= 0 {
		// No repeated factors; return A/D without modification
		tracer.AddStep("No Repeated Factors", "Denominator is already square-free", "")
		return g_num, g_den, A_work, D_work, nil
	}
	// Iterate over each factor with exponent i >= 2
	for i := 2; i <= m; i++ {
		Di := factors[i]
		if Di == nil || Di.IsZero() || Di.Degree() <= 0 {
			continue
		}

		tracer.AddStep("Factor Processing", fmt.Sprintf("Processing factor with multiplicity %d", i), Di.String())

		// V = Di
		V := Di
		if step != nil {
			step.AddWork(fmt.Sprintf("i = %d: V = D_%d", i, i), V.String())
		}
		// Compute V_power = V^i and U = D_work / V_power
		V_power, err := polyPow(V, i)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to compute V^%d: %w", i, err)
		}
		U, rem, err := PolyDivide(D_work, V_power)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to divide D by V^%d: %w", i, err)
		}
		if !rem.IsZero() {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: V^%d does not divide D exactly", i)
		}
		if step != nil {
			step.AddWork(fmt.Sprintf("i = %d: U = D/V^%d", i, i), U.String())
		}
		// Compute dV/dx using the derivation on coefficients (chain rule)
		dVdx, err := deriv.DerivPolyOverField(V)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to compute derivative of V: %w", err)
		}
		// Inner loop j from i-1 down to 1
		// The contributions B/V^j of this factor are summed over their common denominator V^(i-1),
		// as Bronstein's quadratic HermiteReduce writes g <- g + B/V^j (Symbolic Integration I,
		// §2.2 p.41). Multiplying the accumulated denominators instead gave g_den = V^(i(i-1)/2), an
		// unreduced fraction that PolyGCD cannot cancel on parametric coefficients
		// (Ferratica-6zlv7).
		factorNum := NewPolyOverFieldZero()
		for j := i - 1; j >= 1; j-- {
			// Compute U * dV/dx
			U_dV := U.Mul(dVdx)
			// Compute (-A_work) / j as a constant multiple
			// factor = -1/j
			numRat := big.NewRat(-1, 1)
			denRat := big.NewRat(int64(j), 1)
			factor := new(big.Rat).Mul(numRat, new(big.Rat).Inv(denRat))
			// negAoverJ = A_work * factor
			negAoverJ := A_work.Mul(NewPolyOverFieldConst(NewRationalConst(factor)))
			// Solve B*(U_dV) + C*V = negAoverJ
			tracer.AddStep("Extended Euclidean", fmt.Sprintf("Solving Diophantine equation for power %d", j), "")
			B, C, err := PolyExtendedDiophantine(U_dV, V, negAoverJ)
			if err != nil {
				return nil, nil, nil, nil, fmt.Errorf("hermitereduce: extended diophantine failed (U_dV.Var=%q, V.Var=%q, A.Var=%q): %w",
					U_dV.Var, V.Var, A_work.Var, err)
			}
			// Update g: g = g + B / V^j
			// B/V^j = B*V^(i-1-j) / V^(i-1).
			V_lift, err := polyPow(V, i-1-j)
			if err != nil {
				return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to compute V^%d: %w", i-1-j, err)
			}
			factorNum = factorNum.Add(B.Mul(V_lift))
			// Update A_work: A_work = -j * C - U * dB/dx
			// term1 = -j * C
			jRat := big.NewRat(int64(j), 1)
			negJ := new(big.Rat).Neg(jRat)
			term1 := C.Mul(NewPolyOverFieldConst(NewRationalConst(negJ)))
			// Compute dB/dx
			dBdx, err := deriv.DerivPolyOverField(B)
			if err != nil {
				return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to differentiate B: %w", err)
			}
			term2 := U.Mul(dBdx)
			A_work = term1.Sub(term2)
			if step != nil {
				step.AddWork(fmt.Sprintf("i = %d, j = %d: B", i, j), B.String())
				step.AddWork(fmt.Sprintf("i = %d, j = %d: C", i, j), C.String())
				step.AddWork(fmt.Sprintf("i = %d, j = %d: A <- -j*C - U*dB/dx", i, j), A_work.String())
			}
		}
		// Update D_work = U * V
		factorDen, err := polyPow(V, i-1)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: failed to compute V^%d: %w", i-1, err)
		}
		// Distinct squarefree factors are coprime, so the common denominator is the product.
		g_num = g_num.Mul(factorDen).Add(factorNum.Mul(g_den))
		g_den = g_den.Mul(factorDen)
		D_work = U.Mul(V)
	}
	// Normalise results before returning
	g_num = normalizePolyOverFieldInput(g_num)
	g_den = normalizePolyOverFieldInput(g_den)
	A_work = normalizePolyOverFieldInput(A_work)
	D_work = normalizePolyOverFieldInput(D_work)
	return g_num, g_den, A_work, D_work, nil
}

// HermiteReduceLinearWithDerivation implements Mack's linear Hermite reduction
// in a general differential field.
//
// The squarefree chain is still computed from the formal polynomial derivative
// (for multiplicity detection in K[t]), while all differential identities use
// the full derivation D on k(t).
func HermiteReduceLinearWithDerivation(A, D *PolyOverField, deriv *DiffOperator, tracers ...Tracer) (g_num, g_den, h_num, h_den *PolyOverField, err error) {
	var tracer Tracer = NoOpTracer{}
	if len(tracers) > 0 && tracers[0] != nil {
		tracer = tracers[0]
	}

	tracer.PushSection("Hermite Reduction (Linear)")
	defer tracer.PopSection()

	// 1. Normalize inputs
	A = normalizePolyOverFieldInput(A)
	D = normalizePolyOverFieldInput(D)

	if D.IsZero() {
		return nil, nil, nil, nil, errors.New("hermitereduce: denominator cannot be zero")
	}

	if deriv == nil {
		var fieldVar string
		if A != nil && A.Var != "" {
			fieldVar = A.Var
		} else if D != nil && D.Var != "" {
			fieldVar = D.Var
		}
		deriv = &DiffOperator{VarDeriv: map[string]*RationalFunc{}}
		if fieldVar != "" {
			deriv.VarDeriv[fieldVar] = rationalOne
		}
	}

	// Initialize g = 0/1
	gNum := NewPolyOverFieldZero()
	gDen := NewPolyOverFieldConst(NewRationalOne())

	// 2. D- <- gcd(D, dD/dt) using formal polynomial derivative.
	// This identifies repeated factors in K[t].
	dDFormal, err := D.Differentiate()
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("hermitereduce: diff failed: %w", err)
	}

	D_minus, err := PolyGCD(D, dDFormal)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("hermitereduce: gcd failed: %w", err)
	}
	D_minus, err = normalizeGCDForExactDivision(D_minus)
	if err != nil {
		return nil, nil, nil, nil, fmt.Errorf("hermitereduce: gcd normalization failed: %w", err)
	}
	if !polyOverFieldDivides(D, D_minus) {
		fallback, fallbackErr := squarefreeGCD(D, dDFormal)
		if fallbackErr == nil {
			fallback, fallbackErr = normalizeGCDForExactDivision(fallback)
		}
		if fallbackErr == nil && polyOverFieldDivides(D, fallback) {
			D_minus = fallback
		} else {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: GCD returned non-divisor\n%s\nfallback_error=%v",
				exactDivisionDiagnostic("hermitereduce D/D-", D, D_minus, nil, nil),
				fallbackErr)
		}
	}

	// 3. D* <- D / D-
	// This is the square-free part of the original denominator and must remain fixed.
	D_star, err := exactDividePolyOverField("hermitereduce initial D/D-", D, D_minus)
	if err != nil {
		return nil, nil, nil, nil, err
	}

	// 4. while deg(D-) > 0
	for D_minus.Degree() > 0 {
		// D-2 <- gcd(D-, dD-/dt) using formal derivative.
		dD_minus_formal, err := D_minus.Differentiate()
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: inner diff failed: %w", err)
		}

		D_minus_2, err := PolyGCD(D_minus, dD_minus_formal)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: inner gcd failed: %w", err)
		}
		D_minus_2, err = normalizeGCDForExactDivision(D_minus_2)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: inner gcd normalization failed: %w", err)
		}

		// D-* <- D- / D-2
		D_minus_star, err := exactDividePolyOverField("hermitereduce inner D-/D-2", D_minus, D_minus_2)
		if err != nil {
			return nil, nil, nil, nil, err
		}

		// Equation: B * (-D* * D(D-) / D-) + C * (D-*) = A
		// where D is the full derivation on k(t).
		dD_minus, err := deriv.DerivPolyOverField(D_minus)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: derivation of D- failed: %w", err)
		}

		// Term: -D* * D(D-)
		negDStar := D_star.Neg()
		numerator := negDStar.Mul(dD_minus)

		// LHS_B = numerator / D-
		lhs_B, err := exactDividePolyOverField("hermitereduce (-D* * dD-) / D-", numerator, D_minus)
		if err != nil {
			return nil, nil, nil, nil, err
		}

		// LHS_C = D-*
		lhs_C := D_minus_star

		// Solve: B * lhs_B + C * lhs_C = A
		B, C, err := PolyExtendedDiophantine(lhs_B, lhs_C, A)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: diophantine failed: %w", err)
		}

		// Update A for next iteration
		// A <- C - (D(B) * D*) / D-*
		dB, err := deriv.DerivPolyOverField(B)
		if err != nil {
			return nil, nil, nil, nil, fmt.Errorf("hermitereduce: derivation of B failed: %w", err)
		}

		numTerm := dB.Mul(D_star)
		divTerm, err := exactDividePolyOverField("hermitereduce (dB*D*)/D-*", numTerm, D_minus_star)
		if err != nil {
			return nil, nil, nil, nil, err
		}

		A = C.Sub(divTerm)

		// Update g <- g + B / D-
		// g_new = (gNum * D_minus + B * gDen) / (gDen * D_minus)
		nextGNum := gNum.Mul(D_minus).Add(B.Mul(gDen))
		nextGDen := gDen.Mul(D_minus)

		gNum = nextGNum
		gDen = nextGDen

		// Update D- for the next iteration (D* stays fixed)
		D_minus = D_minus_2
	}

	// --- Normalization Step ---
	// Ensure denominators are monic (leading coefficient is 1) for cleaner output.
	gNum, gDen, err = makeMonic(gNum, gDen)
	if err != nil {
		return nil, nil, nil, nil, err
	}

	// A is h_num, D_star is h_den
	hNum, hDen, err := makeMonic(A, D_star)
	if err != nil {
		return nil, nil, nil, nil, err
	}

	return gNum, gDen, hNum, hDen, nil
}

// makeMonic scales numerator and denominator so that the denominator is monic.
func makeMonic(num, den *PolyOverField) (*PolyOverField, *PolyOverField, error) {
	lc := den.LeadingCoeff()
	if lc.IsOne() {
		return num, den, nil
	}

	// Divide both num and den by the leading coefficient of den
	denNorm, err := den.DivByCoeff(lc)
	if err != nil {
		return nil, nil, err
	}
	numNorm, err := num.DivByCoeff(lc)
	if err != nil {
		return nil, nil, err
	}
	return numNorm, denNorm, nil
}
