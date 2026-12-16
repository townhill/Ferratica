package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Exact decision of the Risch differential equation behind x^m * R(log x)
// (Ferratica-gj4f1).
//
// With u = log(x) and a = m+1 != 0, the substitution x = e^u turns
//
//	integral x^m R(log x) dx   into   integral e^{a u} R(u) du,
//
// and by Bronstein, Symbolic Integration I, Thm 5.9.1 (pp.160-161, eq. 5.16) this is elementary
// iff the Risch DE
//
//	S' + a S = R,   ' = d/du,
//
// has a solution S in Q(u); then the antiderivative is x^{m+1} S(log x). Write R = N/D in
// lowest terms. The DE is decided exactly, with no heuristic and no search:
//
//  1. DENOMINATOR. f = a is a nonzero constant, so it is weakly normalized and Lemma 6.1.1
//     (p.182) gives, for an irreducible p with v_p(S) < 0, v_p(S' + aS) = v_p(S) - 1 <= -2.
//     So S has a pole at p iff R has a pole of order >= 2 at p, and then of order exactly one
//     less. Hence a simple pole of R (an irreducible factor of D of multiplicity exactly 1)
//     leaves NO solution, and otherwise S has denominator exactly E = gcd(D, D').
//  2. DEGREE. Put S = P/E, Q = D/E (the product of the distinct irreducible factors of D) and
//     F = E/Q (a polynomial, since no factor of D is simple). Then
//     S' + aS = (P'E - PE' + aPE)/E^2 and the DE is the polynomial identity
//     P'E - PE' + aPE = N F. Because a != 0 the left side has degree exactly deg P + deg E, so
//     deg P = n := deg N - deg D + deg E; if n < 0 there is NO solution (R != 0).
//  3. LINEAR SYSTEM. The n+1 coefficients of P are the unknowns of the linear system the
//     identity gives, solved exactly over Q. Inconsistent: NO solution. Consistent: P/E solves
//     the DE (the identity is re-checked exactly before the verdict is returned).
//
// "No solution" is the only verdict that proves non-elementarity, and it is returned only by
// one of the three steps above. Anything the code cannot decide returns ok=false (not
// handled), never a verdict.

// logRationalRDEStep names the proof step that showed the Risch DE has no solution.
type logRationalRDEStep string

const (
	logRationalRDEStepNone         logRationalRDEStep = ""
	logRationalRDEStepSimplePole   logRationalRDEStep = "simple pole"
	logRationalRDEStepDegreeBound  logRationalRDEStep = "degree bound"
	logRationalRDEStepInconsistent logRationalRDEStep = "inconsistent linear system"
)

// logRationalRDEVerdict is the exact decision of S' + a S = N/D over Q(u).
type logRationalRDEVerdict struct {
	// Solvable reports that S = P/E in Q(u) solves the DE, i.e. the integral is elementary.
	Solvable bool
	// Step is the proof step that showed there is NO solution (empty when Solvable).
	Step logRationalRDEStep
	// A is the constant a = m+1 of the DE.
	A *big.Rat
	// N and D are the numerator and denominator of R in lowest terms (D monic).
	N, D uPoly
	// E = gcd(D, D') (monic) is the denominator of any solution S; set once step 1 is reached.
	E uPoly
	// SimplePoles is the product of the irreducible factors of D of multiplicity exactly 1
	// (nonconstant exactly when Step is the simple-pole step).
	SimplePoles uPoly
	// Degree is n = deg N - deg D + deg E, the degree of the numerator P of S; set once step 2
	// is reached.
	Degree int
	// P is the numerator of the solution S = P/E when Solvable.
	P uPoly
}

// Reason states which step proved that the Risch DE has no solution (only meaningful when
// Solvable is false and Step is set).
func (v logRationalRDEVerdict) Reason() string {
	head := "with u=log(x) and a=m+1=" + v.A.RatString() +
		", the integral is ∫e^(a*u)*R(u)du with R=N/D in lowest terms, which is elementary iff the Risch DE S'+a*S=R " +
		"has a solution in Q(u) (Bronstein Thm 5.9.1 (pp.160-161) and Lemma 6.1.1 (p.182)); no solution exists: "
	switch v.Step {
	case logRationalRDEStepSimplePole:
		return head + fmt.Sprintf(
			"simple pole: D has the factor %s of multiplicity exactly 1, but every pole of S gives a pole of order >= 2 of S'+a*S (Lemma 6.1.1)",
			uToString(v.SimplePoles, "u"))
	case logRationalRDEStepDegreeBound:
		return head + fmt.Sprintf(
			"degree bound: S has denominator gcd(D,D')=%s, so its numerator has degree deg N - deg D + deg gcd(D,D') = %d < 0",
			uToString(v.E, "u"), v.Degree)
	case logRationalRDEStepInconsistent:
		return head + fmt.Sprintf(
			"inconsistent linear system: S has denominator gcd(D,D')=%s and a numerator P of degree %d, and P'E-PE'+a*P*E=N*E^2/D has no solution over Q in the %d coefficients of P",
			uToString(v.E, "u"), v.Degree, v.Degree+1)
	}
	return head + "(proof step not recorded)"
}

// solveLogRationalRDE decides S' + a S = N/D in Q(u) by the three steps above. ok=false means
// the input is outside the algorithm's preconditions (a = 0, D = 0) or an internal check
// failed; the caller must treat that as "not decided", never as a negative verdict.
func solveLogRationalRDE(a *big.Rat, N, D uPoly) (logRationalRDEVerdict, bool) {
	if a == nil || a.Sign() == 0 || uIsZero(D) {
		return logRationalRDEVerdict{}, false
	}
	verdict := logRationalRDEVerdict{A: new(big.Rat).Set(a)}
	if uIsZero(N) {
		// R = 0: S = 0.
		verdict.Solvable = true
		verdict.N, verdict.D = uZero(), uOne()
		verdict.P, verdict.E = uZero(), uOne()
		return verdict, true
	}

	// R in lowest terms with D monic.
	g := uGCD(N, D)
	N, remN := uDivMod(N, g)
	D, remD := uDivMod(D, g)
	if !uIsZero(remN) || !uIsZero(remD) {
		return logRationalRDEVerdict{}, false
	}
	invLead := new(big.Rat).Inv(uLead(D))
	N, D = uScale(N, invLead), uScale(D, invLead)
	verdict.N, verdict.D = N, D

	// E = gcd(D, D') (monic) and Q = D/E.
	E := uGCD(D, uDeriv(D))
	E = uScale(E, new(big.Rat).Inv(uLead(E)))
	verdict.E = E
	Q, remQ := uDivMod(D, E)
	if !uIsZero(remQ) {
		return logRationalRDEVerdict{}, false
	}

	// Step 1: a simple pole of R. Q is squarefree, an irreducible p | Q has multiplicity >= 2 in
	// D iff p | E, so gcd(Q, E) is the product of the repeated factors and Q/gcd(Q, E) the
	// product of the factors of multiplicity exactly 1.
	simple, remS := uDivMod(Q, uGCD(Q, E))
	if !uIsZero(remS) {
		return logRationalRDEVerdict{}, false
	}
	if uDeg(simple) >= 1 {
		verdict.SimplePoles = simple
		verdict.Step = logRationalRDEStepSimplePole
		return verdict, true
	}

	// Step 2: deg P = n = deg N - deg D + deg E.
	n := uDeg(N) - uDeg(D) + uDeg(E)
	verdict.Degree = n
	if n < 0 {
		verdict.Step = logRationalRDEStepDegreeBound
		return verdict, true
	}

	// Step 3: P'E - PE' + aPE = N F with F = E/Q (exact, no simple pole).
	F, remF := uDivMod(E, Q)
	if !uIsZero(remF) {
		return logRationalRDEVerdict{}, false
	}
	rhs := uMul(N, F)
	degE := uDeg(E)
	rows := n + degE + 1
	if uDeg(rhs) >= rows {
		return logRationalRDEVerdict{}, false
	}
	dE := uDeriv(E)
	aE := uScale(E, a)
	cols := make([]uPoly, n+1)
	for j := 0; j <= n; j++ {
		// image of u^j: j u^{j-1} E - u^j E' + a u^j E.
		image := uMul(uMonomial(j), uSub(aE, dE))
		if j > 0 {
			image = uAdd(image, uScale(uMul(uMonomial(j-1), E), big.NewRat(int64(j), 1)))
		}
		cols[j] = image
	}
	matrix := make([][]*big.Rat, rows)
	rhsVec := make([]*big.Rat, rows)
	for i := 0; i < rows; i++ {
		matrix[i] = make([]*big.Rat, n+1)
		for j := 0; j <= n; j++ {
			matrix[i][j] = new(big.Rat).Set(uAt(cols[j], i))
		}
		rhsVec[i] = new(big.Rat).Set(uAt(rhs, i))
	}
	sol, err := SolveLinearSystemBigRat(matrix, rhsVec)
	if err != nil {
		if errors.Is(err, errBigRatSystemInconsistent) {
			verdict.Step = logRationalRDEStepInconsistent
			return verdict, true
		}
		return logRationalRDEVerdict{}, false
	}
	P := make(uPoly, n+1)
	for j := range P {
		P[j] = new(big.Rat).Set(sol[j])
	}
	P = uTrim(P)
	// Sanity assertion: the identity holds exactly.
	lhs := uAdd(uSub(uMul(uDeriv(P), E), uMul(P, dE)), uMul(uScale(P, a), E))
	if !uEqual(lhs, rhs) {
		return logRationalRDEVerdict{}, false
	}
	verdict.Solvable = true
	verdict.P = P
	return verdict, true
}
