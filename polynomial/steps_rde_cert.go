package polynomial

import (
	"errors"
	"fmt"
)

// Certificates of the Risch differential equation driver and of the hyperexponential integrator
// (steps mode, Ferratica-2tlmv "steps-2c"). A certificate is DATA attached to a result: it
// names the algorithm box, the theorem that turns the failed test into a proof, and the instance's
// failed test (NoSolutionCertificate, coupled_de_ch8.go). It never decides anything: the outcome is
// the decision the driver already made, and a certificate is never read to choose between
// elementary and not. The one certificate whose text becomes a NonElementaryReason is the residue
// criterion's (Theorem 5.6.1(ii)), and only after residueCriterionProofFor has checked that it holds
// at the integrand's values (residue_criterion_verdict.go, Ferratica-i4zj5).
//
// Every theorem and page below is taken from docs/steps_mode/bronstein_theorem_map.md, entries T8
// and E1-E9. Where the map has no entry for the test, the Theorem field says
// "page not in the map: ..." instead of citing anything.

// certValueLimit bounds the characters of one value inside a certificate statement. A certificate
// is built whenever a "no solution" is decided, in the shipped run too, and a parametric
// polynomial can print to megabytes.
const certValueLimit = 2000

// certValue formats v for a certificate statement, cut at certValueLimit characters.
func certValue(v any) string {
	s := fmt.Sprint(v)
	if len(s) > certValueLimit {
		return fmt.Sprintf("%s... (%d characters in all)", s[:certValueLimit], len(s))
	}
	return s
}

// rdeNoSolutionError is the error form of a decided "no solution" of the Risch differential
// equation in the coefficient field (errRischDEDecidedNoSolution) that also carries the
// certificate. errors.Is(err, errRischDEDecidedNoSolution) keeps working; certificates are read
// with errors.As (see certificateOf).
type rdeNoSolutionError struct{ Cert *NoSolutionCertificate }

func (e *rdeNoSolutionError) Error() string { return errRischDEDecidedNoSolution.Error() }

func (e *rdeNoSolutionError) Is(target error) bool { return target == errRischDEDecidedNoSolution }

// certificateOf returns the certificate carried by a decided-no-solution error in err's chain, or
// nil (also when the error carries no certificate).
func certificateOf(err error) *NoSolutionCertificate {
	var e *rdeNoSolutionError
	if errors.As(err, &e) {
		return e.Cert
	}
	return nil
}

// firstCertificate returns the first non-nil certificate.
func firstCertificate(certs ...*NoSolutionCertificate) *NoSolutionCertificate {
	for _, c := range certs {
		if c != nil {
			return c
		}
	}
	return nil
}

// withInner returns cert with Inner set to inner (cert is returned unchanged when inner is nil).
func withInner(cert, inner *NoSolutionCertificate) *NoSolutionCertificate {
	if cert != nil {
		cert.Inner = inner
	}
	return cert
}

// --- Chapter 6 driver ----------------------------------------------------------------------

// constantFieldCertificate is "b = 0 and c != 0" for Dy + b*y = c over a field of constants
// (D = 0 on k, so the equation reads b*y = c).
func constantFieldCertificate(c *RationalFunc) *NoSolutionCertificate {
	return newNoSolution("RischDE over a field of constants", "(6.1) with D = 0 on k (Bronstein p.181)",
		"b = 0 and c = %s != 0", certValue(c))
}

// constantFieldCertificateFG is the same test in the driver's names f, g.
func constantFieldCertificateFG(g *RationalFunc) *NoSolutionCertificate {
	return newNoSolution("RischDE over a field of constants", "(6.1) with D = 0 on k (Bronstein p.181)",
		"f = 0 and g = %s != 0", certValue(g))
}

// coefficientSystemCertificate is the inconsistent coefficient system of an equation with constant
// coefficients, which replaces SPDE there (Ferratica-g797, c9mey). boundTheorem cites the
// degree bound that produced n.
func coefficientSystemCertificate(boundTheorem string, n int) *NoSolutionCertificate {
	return newNoSolution("RischDE, coefficient comparison (Ferratica-g797, in place of SPDE p.203)",
		fmt.Sprintf("%s (deg q <= n = %d)", boundTheorem, n),
		"the linear system for the %d coefficients of q is inconsistent", n+1)
}

// noCancel1Certificate names the failed test of PolyRischDENoCancel1 (p.208): n < 0, m < 0 or
// m > n, where m = deg c - deg b.
func noCancel1Certificate(n, m int) *NoSolutionCertificate {
	return newNoSolution("PolyRischDENoCancel1 (Bronstein p.208)", "Lemma 6.5.1(i), p.206", "%s",
		noCancelFailedTest(n, m, "deg(c) - deg(b)"))
}

// noCancel2Certificate names the failed test of PolyRischDENoCancel2 (p.209), m = deg c - δ + 1.
func noCancel2Certificate(n, m, degC, delta int) *NoSolutionCertificate {
	return newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206", "%s",
		noCancelFailedTest(n, m, fmt.Sprintf("deg(c) - δ(t) + 1 = %d - %d + 1", degC, delta)))
}

// noCancel3Certificate names the failed test of PolyRischDENoCancel3 (p.210), m = max(M, deg c - δ + 1).
func noCancel3Certificate(n, m, degC, delta int) *NoSolutionCertificate {
	return newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)", "Lemma 6.5.1(iii), p.206", "%s",
		noCancelFailedTest(n, m, fmt.Sprintf("max(M, deg(c) - δ(t) + 1), deg(c) = %d, δ(t) = %d", degC, delta)))
}

// noCancelFailedTest is the box's test "n < 0 or m < 0 or m > n", reporting the part that fired.
func noCancelFailedTest(n, m int, mDefinition string) string {
	switch {
	case n < 0:
		return fmt.Sprintf("n = %d < 0", n)
	case m < 0:
		return fmt.Sprintf("m = %d < 0, where m = %s", m, mDefinition)
	default:
		return fmt.Sprintf("m = %d > n = %d, where m = %s", m, n, mDefinition)
	}
}

// noCancel2ContinuationCertificate: NoCancel2 ended in the tuple (h, b0, c0) (p.209), and the
// equation Dy + b0*y = c0 has no solution y in k.
func noCancel2ContinuationCertificate(step *PolyRischDENoCancelResult, inner *NoSolutionCertificate) *NoSolutionCertificate {
	cert := newNoSolution("PolyRischDENoCancel2 (Bronstein p.209)", "Lemma 6.5.1(ii), p.206",
		"m = 0 and deg(b) = 0: Dy + (%s)y = %s has no solution y in k", certValue(step.B0), certValue(step.C0))
	return withInner(cert, inner)
}

// noCancel3ContinuationCertificate: NoCancel3 ended in the tuple (h, m, c-bar) (p.210), and the
// cancellation equation Dy + b*y = c-bar has no solution y in k[t] of degree at most m.
func noCancel3ContinuationCertificate(b *PolyOverField, step *PolyRischDENoCancelResult, inner *NoSolutionCertificate) *NoSolutionCertificate {
	cert := newNoSolution("PolyRischDENoCancel3 (Bronstein p.210)", "Lemma 6.5.1(iii), p.206 and the cancellation case (2), p.211",
		"u = m*λ(t) + lc(b) = 0 for m = %d: Dy + (%s)y = %s has no solution y in k[t] of degree <= %d",
		step.M, certValue(b), certValue(step.CBar), step.M)
	return withInner(cert, inner)
}

// cancelTanCertificate is a failed test of PolyRischDECancelTan (p.215).
func cancelTanCertificate(theorem, format string, args ...any) *NoSolutionCertificate {
	return newNoSolution("PolyRischDECancelTan (Bronstein p.215)", theorem, format, args...)
}

// cancelTanRecursiveCertificate: the n = 0 step of PolyRischDECancelTan is a Risch differential
// equation over k that has no solution (pp.214-215).
func cancelTanRecursiveCertificate(b0, c0 *RationalFunc, inner *NoSolutionCertificate) *NoSolutionCertificate {
	cert := cancelTanCertificate("Hypertangent cancellation, pp.214-215: a recursive RischDE over k with no solution",
		"n = 0: Dy + (%s)y = %s has no solution y in k", certValue(b0), certValue(c0))
	return withInner(cert, inner)
}

// coupledSystemCertificate: the real coupled system (6.28) of PolyRischDECancelTan has no solution
// in k (Chapter 8); inner is Chapter 8's own certificate.
func coupledSystemCertificate(b0, nEta, c0, c1 *RationalFunc, inner *NoSolutionCertificate) *NoSolutionCertificate {
	cert := cancelTanCertificate("(6.28), pp.214-215: the coupled system over k, solved with CoupledDESystem (Chapter 8)",
		"Du + (%s)u + (%s)v = %s, Dv - (%s)u + (%s)v = %s has no solution (u, v) in k",
		certValue(b0), certValue(nEta), certValue(c0), certValue(nEta), certValue(b0), certValue(c1))
	return withInner(cert, inner)
}

// --- hyperexponential integration ----------------------------------------------------------

// hyperexpPolynomialStep is the box of hyperexpPolyCertificate; hasProvedHyperexponentialObstruction
// (integrate.go) reads it.
const hyperexpPolynomialStep = "IntegrateHyperexponentialPolynomial (Bronstein p.162)"

// hyperexpPolyCertificate wraps the certificate of the coefficient equation Dv + f*v = c, f = i*Dt/t,
// as the failed step of IntegrateHyperexponentialPolynomial (box p.162): by Theorem 5.9.1 a term
// c*t^i with i != 0 has an elementary integral over k(t) exactly when that equation has a solution
// v in k. inner may be nil (the equation was decided earlier and its certificate was not kept).
func hyperexpPolyCertificate(fieldVar string, i int, f, c *RationalFunc, inner *NoSolutionCertificate) *NoSolutionCertificate {
	cert := newNoSolution(hyperexpPolynomialStep, "Theorem 5.9.1, pp.160-161",
		"the coefficient of %s^%d: Dv + (%s)·v = %s has no solution in k", fieldVar, i, certValue(f), certValue(c))
	return withInner(cert, inner)
}
