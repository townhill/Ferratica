package polynomial

// Complete decision for an anti-invariant differential C(x)*y dx on a hyperelliptic curve
// y^2 = Q(x) over K = Q(params) (Ferratica-qjoq).
//
// The pieces already exist:
//
//   - antiInvariantQuadraticIntegral (quadratic_zero_residue_certificate.go) certifies EXACTLY that
//     every finite residue of C*y dx vanishes (each pole of C is a root of Q, where the place is
//     ramified and the parity argument of Schultz Sec 2 gives residue 0), computes the residue at
//     infinity, and, when that vanishes too, decides the integral completely (elementary iff the
//     Risch differential equation B' + (Q'/(2Q))*B = C has a solution B in K(x), Bronstein Ch.6);
//   - parametricInfinityTermResult (parametric_infinity_nontorsion.go) decides the remaining case,
//     a nonzero residue at the two places over infinity, by the torsion of [inf+ - inf-]
//     (Trager Ch.6 Sec 6.1-6.3): non-torsion is a certified non-elementary verdict (Liouville);
//     torsion is finished by subtracting the residue-matched logarithmic derivative of the Pell
//     function f = A + (B/s)*y and deciding the zero-residue remainder.
//
// DecideAntiInvariantHyperellipticIntegral chains them, so that a caller that has reduced its
// integrand to h = h0(x) + C(x)*y (y^0 part h0, y^1 part C) can settle the y^1 part in one call.
// The single-radical algebraic route uses it for a PARAMETRIC radicand whose infinity divisor is
// not handled by the rational-coefficient Pell code (algebraic/infinity_divisor_log.go), e.g.
//
//	int x^2/sqrt(x^6+c^3) dx = (1/3)*log(x^3 + sqrt(x^6+c^3)).
//
// Why the y^1 part alone decides elementarity of h. The automorphism sigma: y -> -y of K(x)(y)
// commutes with D, and h - sigma(h) = 2*C*y. If h = Dv + sum c_i Dw_i/w_i (Liouville) then
// applying (1 - sigma)/2 gives C*y = D((v - sigma v)/2) + sum (c_i/2) D(w_i/sigma w_i)/(w_i/sigma w_i),
// so C*y is elementary; conversely h0 = (h + sigma h)/2 lies in K(x) and is always elementary.
// The caller is responsible for the y^0 part (see IntegrateRationalFunctionPurelyRational).

// DecideAntiInvariantHyperellipticIntegral decides the integral of C(x)*y dx on y^2 = Q(x), y being
// the generator named extVar and baseVar the integration variable. Q must be squarefree of even
// degree >= 4 in baseVar with coefficients in K = Q(params) (checked here).
//
// The result is one of
//
//   - (res, true) with res.IsElementary: the integral is B*y (RationalPartNum = B*extVar,
//     RationalPartDen = 1) when every residue of C*y dx vanishes, or B*y + kappa*log(A + (B'/s)*y)
//     (RationalPartNum plus one RealLogParts term, in the generator extVar) when the residue at
//     infinity is nonzero and [inf+ - inf-] is torsion;
//   - (res, true) with !res.IsElementary: a CERTIFIED non-elementary verdict, NonElementaryReason
//     states why (Liouville plus a vanishing-residue exactness test, or non-torsion of
//     [inf+ - inf-]);
//   - (nil, false): no verdict (Q outside the contract, a finite residue not certified zero, a
//     resource decline of the torsion decision, sqrt(lc Q) outside K, ...). Never a guess.
//
// Sources: Trager, Algebraic Integration, Ch.6 Sec 6.1-6.3 and App. A.1; Bronstein, Symbolic
// Integration I, Ch.6; Schultz Sec 2 (places and residues).
func DecideAntiInvariantHyperellipticIntegral(C *RationalFunc, Q *PolyOverField, baseVar, extVar string, tracer Tracer) (res *IntegrationResult, decided bool) {
	if tracer == nil {
		tracer = NoOpTracer{}
	}
	if C == nil || C.IsZero() || Q == nil || baseVar == "" || extVar == "" || extVar == baseVar {
		return nil, false
	}
	Q = normalizePolyOverFieldInput(Q)
	if Q.Var != baseVar || Q.Degree() < 4 || Q.Degree()%2 != 0 {
		return nil, false
	}
	// Squarefree: gcd(Q, Q') is a constant of K. The residue machinery (ramified places over the
	// roots of Q, two unramified places over infinity) presumes a smooth affine model.
	Qp, err := Q.Differentiate()
	if err != nil || Qp == nil {
		return nil, false
	}
	g, err := PolyGCD(Q, normalizePolyOverFieldInput(Qp))
	if err != nil || g == nil || g.IsZero() || normalizePolyOverFieldInput(g).Degree() > 0 {
		return nil, false
	}

	term := C.Mul(NewRationalFunc(NewPolyVar(extVar), polyOne)).Simplify()

	B, elementary, ok, why := antiInvariantQuadraticIntegral(C, Q, baseVar)
	switch {
	case ok && elementary:
		if B == nil || B.IsZero() {
			return nil, false
		}
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldMonomial(extVar, B, 1),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    true,
		}, true
	case ok && !elementary:
		return &IntegrationResult{IsElementary: false, NonElementaryReason: why, NonElementaryPart: term}, true
	case why == zeroResidueReasonInfinity:
		r := parametricInfinityTermResult(C, Q, baseVar, extVar, term, false, tracer)
		if r == nil {
			return nil, false
		}
		return r, true
	default:
		return nil, false
	}
}

// IntegrateRationalFunctionPurelyRational integrates f in K(x) (K = Q(params), D|K = 0, D(baseVar)
// = 1) and returns the antiderivative ONLY when it is itself a rational function: ok=false when
// the integral has a logarithmic (or arctangent) part, when the base-field integrator declines,
// or when the candidate does not differentiate back to f. The returned R satisfies R' = f, which
// is re-checked exactly here.
func IntegrateRationalFunctionPurelyRational(f *RationalFunc, baseVar string) (R *RationalFunc, ok bool) {
	if baseVar == "" {
		return nil, false
	}
	if f == nil || f.IsZero() {
		return rationalZero, true
	}
	D := CreateBaseDiffOperator(baseVar)
	R, exists, err := integrateInBaseField(f, D)
	if err != nil || !exists || R == nil {
		return nil, false
	}
	R = R.Simplify()
	if !D.DerivRationalFunc(R).Sub(f).Simplify().IsZero() {
		return nil, false
	}
	return R, true
}

// RationalFuncVariableNames lists the variables that occur in r (numerator or denominator), sorted.
func RationalFuncVariableNames(r *RationalFunc) []string {
	if r == nil {
		return nil
	}
	seen := map[string]bool{}
	var out []string
	for _, p := range []*PolyMV{r.Num, r.Den} {
		for _, name := range collectPolyVariables(p) {
			if !seen[name] {
				seen[name] = true
				out = append(out, name)
			}
		}
	}
	return out
}
