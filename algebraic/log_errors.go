package algebraic

import (
	"errors"
	"fmt"
	"strings"
)

// ErrNonElementaryLogPart indicates the log-part divisor is not principal.
var ErrNonElementaryLogPart = errors.New("non-elementary log part divisor")

// ErrResidueDivisorUnsupported indicates residue divisor construction is not supported.
var ErrResidueDivisorUnsupported = errors.New("residue divisor construction unsupported")

// NonElementaryLogPartError carries concrete non-elementary evidence while
// still matching ErrNonElementaryLogPart via errors.Is.
type NonElementaryLogPartError struct {
	Reason                  string
	Status                  string
	MixedResidueCertificate *MixedResidueCertificate
	NonTorsionCertificate   *NonTorsionCertificate
	// MixedResultantCertificate is the typed proof of Bronstein 1990 Prop 2.9 in the logarithmic
	// case (mixed_resultant_criterion.go): R/lc(R) has a coefficient with a nonzero derivative.
	MixedResultantCertificate *MixedResultantCriterionCertificate
}

func (e *NonElementaryLogPartError) Error() string {
	r := strings.TrimSpace(e.Reason)
	if r == "" {
		return ErrNonElementaryLogPart.Error()
	}
	return ErrNonElementaryLogPart.Error() + ": " + r
}

func (e *NonElementaryLogPartError) Unwrap() error {
	return ErrNonElementaryLogPart
}

// ErrElementaryGeneratorUnsupported indicates the integral is certified ELEMENTARY (every residue
// combination divisor C_j is exactly torsion) but the antiderivative generator g_j has not been
// constructed. It deliberately does NOT wrap ErrNonElementaryLogPart, so the caller reports a
// generic integration failure — never a (false) non-elementary verdict, and never a primitive.
var ErrElementaryGeneratorUnsupported = errors.New("elementary integral: residue-lattice generator construction unsupported")

// ElementaryGeneratorUnsupportedError carries the typed evidence for the
// elementary-but-unconstructed case (matches ErrElementaryGeneratorUnsupported
// via errors.Is, NOT ErrNonElementaryLogPart).
type ElementaryGeneratorUnsupportedError struct {
	Reason      string
	Status      string
	Certificate *ElementaryGeneratorCertificate
	// CandidateTerms preserves the certified residue-correct log terms when only the exact
	// derivative COMPLETENESS check failed (Σ dlog(terms) ≠ h): the residue lattice, combination
	// divisors, and Miller generators are all certificate-backed, so the caller may attempt to
	// complete h = D(G) + Σ dlog(terms) with an exact remainder (and must re-verify).
	CandidateTerms []LogTerm
}

func (e *ElementaryGeneratorUnsupportedError) Error() string {
	r := strings.TrimSpace(e.Reason)
	if r == "" {
		r = elementaryGeneratorUnsupportedReason(e.Certificate)
	}
	if r == "" {
		return ErrElementaryGeneratorUnsupported.Error()
	}
	return ErrElementaryGeneratorUnsupported.Error() + ": " + r
}

func (e *ElementaryGeneratorUnsupportedError) Unwrap() error {
	return ErrElementaryGeneratorUnsupported
}

// ErrResiduePolynomialDegenerate marks a Trager residue polynomial that vanishes identically
// over a non-constant pole denominator: some root x0 of D has D'(x0) = 0 (a repeated root,
// violating Ch.5 Thm 5.2's precondition, or a special root of a non-unit derivation), so no
// residue information was obtained. It is a typed DECLINE, never a non-elementary verdict.
var ErrResiduePolynomialDegenerate = errors.New("residue polynomial vanishes identically (D' vanishes at a root of the pole denominator)")

// ErrInfinityResidueLogPartUnsupported marks reduced differentials whose only nonzero residues
// live at the places at infinity, where the divisor-based logarithmic construction (Trager Ch.5
// infinity places) is not yet implemented. It deliberately does NOT match
// ErrNonElementaryLogPart: such an integrand may well be elementary (Trager's thesis example
// ∫x/√(x⁴+10x²−96x−71)dx is), so the only sound outcome is a typed decline.
var ErrInfinityResidueLogPartUnsupported = errors.New("infinity-residue logarithmic part unsupported")

// InfinityResidueLogPartError carries the infinity residue polynomial evidence for the decline.
type InfinityResidueLogPartError struct {
	Reason string
}

func (e *InfinityResidueLogPartError) Error() string {
	r := strings.TrimSpace(e.Reason)
	if r == "" {
		return ErrInfinityResidueLogPartUnsupported.Error()
	}
	return ErrInfinityResidueLogPartUnsupported.Error() + ": " + r
}

func (e *InfinityResidueLogPartError) Is(target error) bool {
	return target == ErrInfinityResidueLogPartUnsupported
}

// ErrLogPartVerificationFailed marks a constructed logarithmic part whose exact derivative check
// failed and that no completion repaired (Ferratica-tyluj). It is a typed DECLINE: the
// construction did not find the answer, which proves nothing about the integrand, so it never
// matches ErrNonElementaryLogPart, and the polynomial bridge reports it as "not handled" instead of
// aborting the user's integral with a hard error.
var ErrLogPartVerificationFailed = errors.New("constructed logarithmic part failed exact derivative verification")

// LogPartVerificationError carries the reason for that decline; it matches
// ErrLogPartVerificationFailed via errors.Is.
type LogPartVerificationError struct {
	Reason string
}

func (e *LogPartVerificationError) Error() string {
	r := strings.TrimSpace(e.Reason)
	if r == "" {
		return ErrLogPartVerificationFailed.Error()
	}
	return r
}

func (e *LogPartVerificationError) Is(target error) bool {
	return target == ErrLogPartVerificationFailed
}

// ErrResidueDivisorUndecided marks a residue divisor D_c (Trager Ch.5 §5.3, Prop 5.3, printed
// p.277) that could not be computed EXACTLY: the place set over a pole prime is not certified
// complete, a place's order of r*A - c*D' is undecided, or a place carries a ramification the
// residue class does not represent (Ferratica-0y53q.6/.7). It is a typed DECLINE: a
// divisor missing a residue place has a generator whose log term misses that residue, and a
// non-principality proof about it would be a false "not elementary", so callers must neither
// use a partial divisor nor fall back to a cruder construction. It matches
// ErrResidueDivisorUnsupported and never ErrNonElementaryLogPart.
var ErrResidueDivisorUndecided = &residueDivisorUndecidedError{}

type residueDivisorUndecidedError struct{ reason string }

func (e *residueDivisorUndecidedError) Error() string {
	if e.reason == "" {
		return "residue divisor undecided"
	}
	return "residue divisor undecided: " + e.reason
}

func (e *residueDivisorUndecidedError) Is(target error) bool {
	return target == ErrResidueDivisorUndecided || target == ErrResidueDivisorUnsupported
}

func residueDivisorUndecided(format string, args ...interface{}) error {
	return &residueDivisorUndecidedError{reason: strings.TrimSpace(fmt.Sprintf(format, args...))}
}

// errResidueDivisorCandidateOnly accompanies a residue divisor built over a place set that could
// NOT be certified -- a linear pole prime whose Newton certificate failed, or a nonlinear one whose
// residue-field factorization is not certified complete (Ferratica-0y53q.7). The divisor
// is returned alongside it as a CANDIDATE: it may miss or merge places, so nothing may be concluded
// from it (no principality verdict, no non-torsion certificate), but a generator found for it can
// still yield a log term, which the exact derivative gate accepts only if it is right. It matches
// ErrResidueDivisorUndecided, so every caller that does not opt in declines.
type residueDivisorCandidateOnlyError struct{ reason string }

func (e *residueDivisorCandidateOnlyError) Error() string {
	return "residue divisor built over an uncertified place set (candidate only): " + e.reason
}

func (e *residueDivisorCandidateOnlyError) Is(target error) bool {
	return target == errResidueDivisorCandidateOnly || target == ErrResidueDivisorUndecided ||
		target == ErrResidueDivisorUnsupported
}

var errResidueDivisorCandidateOnly = &residueDivisorCandidateOnlyError{}
