package algebraic

import (
	"sync"
	"sync/atomic"

	"ferratica/polynomial"
)

// logTermDerivativeMemoCap bounds logTermDerivativeMemo; past it the memo is emptied.
const logTermDerivativeMemoCap = 64

type logTermDerivativeMemoEntry struct {
	ext  *AlgebraicExtension
	term LogTerm
	val  *AlgebraicFunction
}

// logTermDerivativeMemo shares the exact derivative of a log term between the completion attempts
// of one algebraic-core call (Ferratica-gmasx). integrateWithFieldTracedRouted forms
// h - sum dlog(terms) up to eight times on the same terms (completeLogPartWithExactRemainder,
// completeQuadraticLogPartAtInfinity, certifyQuadraticTorsionLogPartRemainder); on RUBI 1.1.3.4
// x*sqrt(c+d*x^3)/(4*c+d*x^3) each pass was a 4 s compositum solve and the eight were the whole
// 33 s of the row.
//
// Reuse is exact. The string key is a bucket hint; a hit also needs the SAME extension object (the
// value is bound to it, so no re-binding is needed and nothing crosses curve contexts), the same
// nil-ness of the coefficient field (field-less, a relative trace declines) and
// exactSameLogTermForDerivative. Only successes are stored: a decline may be a budget decline.
var logTermDerivativeMemo = struct {
	mu     sync.Mutex
	m      map[string][]logTermDerivativeMemoEntry
	n      int
	hits   atomic.Int64
	misses atomic.Int64
}{m: map[string][]logTermDerivativeMemoEntry{}}

// exactSameLogTermForDerivative is exactSameDifferentiatedTerm plus the flags it does not read.
func exactSameLogTermForDerivative(a, b LogTerm) bool {
	if a.IsArctan != b.IsArctan || a.ExplicitQuadratic != b.ExplicitQuadratic ||
		a.ExplicitRootPair != b.ExplicitRootPair ||
		a.ExplicitRootPairConstantNorm != b.ExplicitRootPairConstantNorm {
		return false
	}
	return exactSameDifferentiatedTerm(a, b)
}

// logTermDerivativeMemoized is logTermDerivative through logTermDerivativeMemo.
func logTermDerivativeMemoized(term LogTerm, basis *IntegralBasis, D *polynomial.DiffOperator, fields ...*polynomial.DifferentialField) (*AlgebraicFunction, bool, error) {
	if basis == nil || basis.Extension == nil || D == nil {
		return logTermDerivative(term, basis, D, fields...)
	}
	field := coefficientFieldArg(fields)
	key := rescuePresentationSignature(basis.Extension, D, field) + "|basis{" + integralBasisSignature(basis.Elements) + "}|"
	if field == nil {
		key += "nofield|"
	}
	key += dlogKey(term)
	logTermDerivativeMemo.mu.Lock()
	for _, e := range logTermDerivativeMemo.m[key] {
		if e.ext == basis.Extension && exactSameLogTermForDerivative(e.term, term) {
			logTermDerivativeMemo.mu.Unlock()
			logTermDerivativeMemo.hits.Add(1)
			return e.val, true, nil
		}
	}
	logTermDerivativeMemo.mu.Unlock()
	logTermDerivativeMemo.misses.Add(1)
	val, ok, err := logTermDerivative(term, basis, D, fields...)
	if err != nil || !ok || val == nil {
		return val, ok, err
	}
	logTermDerivativeMemo.mu.Lock()
	if logTermDerivativeMemo.n >= logTermDerivativeMemoCap {
		logTermDerivativeMemo.m = map[string][]logTermDerivativeMemoEntry{}
		logTermDerivativeMemo.n = 0
	}
	logTermDerivativeMemo.m[key] = append(logTermDerivativeMemo.m[key], logTermDerivativeMemoEntry{ext: basis.Extension, term: term, val: val})
	logTermDerivativeMemo.n++
	logTermDerivativeMemo.mu.Unlock()
	return val, true, nil
}
