package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"
)

// MonomialType represents the type of a monomial extension.
type MonomialType int

const (
	// MonomialTypePrimitive: Dt ∈ k (e.g., t = log(x)), δ(t) = 0
	MonomialTypePrimitive MonomialType = iota
	// MonomialTypeHyperexponential: Dt/t ∈ k (e.g., t = exp(x)), δ(t) = 1
	MonomialTypeHyperexponential
	// MonomialTypeHypertangent: Dt/(t²+1) ∈ k (e.g., t = tan(x)), δ(t) = 2
	MonomialTypeHypertangent
	// MonomialTypeNonlinear: general nonlinear monomial, δ(t) = max(deg(Dt), 1)
	MonomialTypeNonlinear
	// MonomialTypeAlgebraic: algebraic extension y where f(y) = 0
	MonomialTypeAlgebraic
)

// String returns a human-readable name for the monomial type.
func (mt MonomialType) String() string {
	switch mt {
	case MonomialTypePrimitive:
		return "primitive"
	case MonomialTypeHyperexponential:
		return "hyperexponential"
	case MonomialTypeHypertangent:
		return "hypertangent"
	case MonomialTypeNonlinear:
		return "nonlinear"
	case MonomialTypeAlgebraic:
		return "algebraic"
	default:
		return "unknown"
	}
}

// MonomialInfo holds information about a monomial extension.
type MonomialInfo struct {
	Type         MonomialType
	Delta        int           // δ(t) - the degree indicator
	Lambda       *RationalFunc // λ(t) - Dt/t for hyperexp, Dt/(t²±1) for hypertan
	Eta          *RationalFunc // η = Dt for primitive, Dt/t for hyperexp, Dt/(t²±1) for hypertan
	IsHyperbolic bool          // For hypertangent: true if 1-t² (tanh), false if t²+1 (tan)
}

// AnalyzeMonomial determines the type and properties of a monomial t with derivation D.
// The fieldVar is the name of the monomial variable (e.g., "t").
// Returns MonomialInfo containing the type, δ(t), and λ(t).
func AnalyzeMonomial(D *DiffOperator, fieldVar string) (*MonomialInfo, error) {
	if D == nil {
		return nil, fmt.Errorf("AnalyzeMonomial: DiffOperator must not be nil")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("AnalyzeMonomial: fieldVar must not be empty")
	}

	// Get Dt from the derivation
	Dt := rationalZero
	if D.VarDeriv != nil {
		if rf, ok := D.VarDeriv[fieldVar]; ok {
			Dt = rf
		}
	}

	// If Dt is zero, t is a constant with respect to D
	if Dt == nil || Dt.IsZero() {
		return &MonomialInfo{
			Type:   MonomialTypePrimitive,
			Delta:  0,
			Lambda: nil,
			Eta:    rationalZero,
		}, nil
	}

	// Check if Dt ∈ k (primitive case)
	// Dt is in k if it doesn't depend on the field variable t
	if !rationalFuncDependsOnVar(Dt, fieldVar) {
		return &MonomialInfo{
			Type:   MonomialTypePrimitive,
			Delta:  0,
			Lambda: nil,
			Eta:    Dt,
		}, nil
	}

	// Create polynomial t
	tPoly := NewPolyVar(fieldVar)

	// Check if Dt/t ∈ k (hyperexponential case)
	// For hyperexponential, Dt = λ·t where λ doesn't depend on t.
	// This means Dt is linear in t (degree 1) with zero constant term,
	// and the coefficient of t^1 in Dt (as a polynomial in t) is λ ∈ k.
	dtAsPoly, err := polyMVToPolyOverFieldByVar(Dt.Num, fieldVar)
	if err == nil && dtAsPoly != nil {
		dtDenAsPoly, err2 := polyMVToPolyOverFieldByVar(Dt.Den, fieldVar)
		// Dt = λ·t means Dt.Num = η·t (for some η) and Dt.Den doesn't depend on t
		// Then λ = η/Dt.Den
		if err2 == nil && dtDenAsPoly != nil && dtDenAsPoly.Degree() == 0 {
			// Check: Dt.Num must be linear in t with zero constant term
			if dtAsPoly.Degree() == 1 && (dtAsPoly.Const == nil || dtAsPoly.Const.IsZero()) {
				// Extract the coefficient of t^1
				coeff := coeffAtPolyOverField(dtAsPoly, 1)
				if coeff != nil && !coeff.IsZero() {
					// λ = coeff / Dt.Den (but Dt.Den is constant in t)
					dtDenAsRF := NewRationalFunc(Dt.Den, polyOne)
					lambda := coeff.Div(dtDenAsRF).Simplify()
					if !rationalFuncDependsOnVar(lambda, fieldVar) {
						return &MonomialInfo{
							Type:   MonomialTypeHyperexponential,
							Delta:  1,
							Lambda: lambda,
							Eta:    lambda,
						}, nil
					}
				}
			}
		}
	}
	// Fallback: try division-based check
	lambda := Dt.Div(NewRationalFunc(tPoly, polyOne)).Simplify()
	if !rationalFuncDependsOnVar(lambda, fieldVar) {
		return &MonomialInfo{
			Type:   MonomialTypeHyperexponential,
			Delta:  1,
			Lambda: lambda,
			Eta:    lambda,
		}, nil
	}

	// Check if Dt/(t²+1) ∈ k (hypertangent case - standard tangent)
	// t² + 1
	tSquared := tPoly.Mul(tPoly)
	tSquaredPlusOne := tSquared.Add(polyOne)
	lambdaTan := Dt.Div(NewRationalFunc(tSquaredPlusOne, polyOne))
	if !rationalFuncDependsOnVar(lambdaTan, fieldVar) {
		return &MonomialInfo{
			Type:         MonomialTypeHypertangent,
			Delta:        2,
			Lambda:       lambdaTan,
			Eta:          lambdaTan,
			IsHyperbolic: false, // Standard tangent: t² + 1
		}, nil
	}

	// Check if Dt/(1-t²) ∈ k (hyperbolic tangent case)
	// For tanh(x): D(tanh(x)) = 1 - tanh²(x) = 1 - t²
	// So Dt/(1-t²) = 1 ∈ k
	oneMinusTSquared := polyOne.Sub(tSquared)
	lambdaTanh := Dt.Div(NewRationalFunc(oneMinusTSquared, polyOne))
	if !rationalFuncDependsOnVar(lambdaTanh, fieldVar) {
		return &MonomialInfo{
			Type:         MonomialTypeHypertangent, // Treat as hypertangent variant
			Delta:        2,
			Lambda:       lambdaTanh,
			Eta:          lambdaTanh,
			IsHyperbolic: true, // Hyperbolic tangent: 1 - t²
		}, nil
	}

	// Nonlinear case: δ(t) = max(deg(Dt), 1)
	degDt := rationalFuncDegree(Dt, fieldVar)
	delta := degDt
	if delta < 1 {
		delta = 1
	}

	return &MonomialInfo{
		Type:   MonomialTypeNonlinear,
		Delta:  delta,
		Lambda: nil, // λ(t) is not defined for nonlinear
		Eta:    Dt,
	}, nil
}

// AnalyzeMonomialWithField determines the type and properties of a monomial t,
// using both the derivation D and the field structure to detect algebraic extensions.
// This is the preferred function when the DifferentialField is available.
func AnalyzeMonomialWithField(D *DiffOperator, fieldVar string, field *DifferentialField) (*MonomialInfo, error) {
	// First check if this is an algebraic extension by inspecting the field
	if field != nil {
		for _, ext := range field.Extensions {
			if ext.Var == fieldVar && ext.Type == ExtensionAlgebraic {
				deg := 0
				if ext.MinimalPoly != nil {
					deg = ext.MinimalPoly.Degree()
				}
				return &MonomialInfo{
					Type:   MonomialTypeAlgebraic,
					Delta:  deg - 1, // Degree of extension minus 1
					Lambda: nil,
					Eta:    ext.Deriv,
				}, nil
			}
		}
	}

	// Fall back to standard analysis for transcendental cases
	return AnalyzeMonomial(D, fieldVar)
}

// LambdaT computes λ(t) for a monomial t with derivation D.
// For hyperexponential: λ(t) = Dt/t
// For hypertangent: λ(t) = Dt/(t²+1)
// Returns nil for primitive and nonlinear cases.
func LambdaT(D *DiffOperator, fieldVar string) (*RationalFunc, error) {
	info, err := AnalyzeMonomial(D, fieldVar)
	if err != nil {
		return nil, err
	}
	if info.Lambda != nil {
		return info.Lambda.Simplify(), nil
	}

	// Fallback: handle Dt = eta * t when cancellation prevents classification.
	Dt := rationalZero
	if D != nil && D.VarDeriv != nil {
		if rf, ok := D.VarDeriv[fieldVar]; ok {
			Dt = rf
		}
	}
	if Dt == nil || Dt.IsZero() {
		return rationalZero, nil
	}
	numPoly, err := polyMVToPolyOverFieldByVar(Dt.Num, fieldVar)
	if err != nil {
		return nil, nil
	}
	denPoly, err := polyMVToPolyOverFieldByVar(Dt.Den, fieldVar)
	if err != nil {
		return nil, nil
	}
	if denPoly.Degree() > 0 {
		return nil, nil
	}
	if numPoly.Degree() == 1 {
		coeff := coeffAtPolyOverField(numPoly, 1)
		if coeff != nil && !coeff.IsZero() {
			if denPoly.Const != nil && !denPoly.Const.IsZero() {
				coeff = coeff.Div(denPoly.Const)
			}
			if !rationalFuncDependsOnVar(coeff, fieldVar) {
				return coeff.Simplify(), nil
			}
		}
	}
	return nil, nil
}

// EtaT returns η = Dt for the monomial.
// This is the basic derivative of t with respect to D.
func EtaT(D *DiffOperator, fieldVar string) (*RationalFunc, error) {
	if D == nil {
		return nil, fmt.Errorf("EtaT: DiffOperator must not be nil")
	}
	if fieldVar == "" {
		return nil, fmt.Errorf("EtaT: fieldVar must not be empty")
	}

	Dt := rationalZero
	if D.VarDeriv != nil {
		if rf, ok := D.VarDeriv[fieldVar]; ok {
			Dt = rf
		}
	}
	return Dt, nil
}

// rationalFuncDependsOnVar checks if a rational function depends on a given variable.
func rationalFuncDependsOnVar(r *RationalFunc, varName string) bool {
	if r == nil || r.IsZero() {
		return false
	}
	return polyMVDependsOnVar(r.Num, varName) || polyMVDependsOnVar(r.Den, varName)
}

// polyMVDependsOnVar checks if a multivariate polynomial depends on a given variable.
func polyMVDependsOnVar(p *PolyMV, varName string) bool {
	if p == nil || p.IsZero() {
		return false
	}
	if p.Var == varName {
		return true
	}
	// Check coefficients recursively
	for t := p.Head; t != nil; t = t.Next {
		if polyMVDependsOnVar(t.Coeff, varName) {
			return true
		}
	}
	return false
}

// rationalFuncDegree computes the degree of a rational function in a given variable.
// This is max(deg(num), deg(den)) where degrees are with respect to varName.
func rationalFuncDegree(r *RationalFunc, varName string) int {
	if r == nil || r.IsZero() {
		return -1
	}
	numDeg := polyMVDegreeInVar(r.Num, varName)
	denDeg := polyMVDegreeInVar(r.Den, varName)
	if numDeg > denDeg {
		return numDeg
	}
	return denDeg
}

// polyMVDegreeInVar computes the degree of a multivariate polynomial in a specific variable.
func polyMVDegreeInVar(p *PolyMV, varName string) int {
	if p == nil || p.IsZero() {
		return -1
	}
	if p.Var == varName {
		if p.Head == nil {
			return 0
		}
		return p.Head.Exp
	}
	// Check if variable appears in coefficients
	maxDeg := -1
	for t := p.Head; t != nil; t = t.Next {
		deg := polyMVDegreeInVar(t.Coeff, varName)
		if deg > maxDeg {
			maxDeg = deg
		}
	}
	return maxDeg
}

const (
	logDerivativeCacheMaxEntries = 4096
	logDerivativeCacheMaxKeyLen  = 16384
)

// logDerivativeCacheEntry is a memoized (u, ok) result of isDerivativeOfLogUncached.
type logDerivativeCacheEntry struct {
	u  *RationalFunc
	ok bool
}

var (
	logDerivativeCacheMu sync.Mutex
	logDerivativeCache   = map[string]logDerivativeCacheEntry{}
)

// IsDerivativeOfLog checks if f = Du/u for some u ∈ k* (logarithmic derivative).
// Returns (u, true) if f is a logarithmic derivative, (nil, false) otherwise.
// This is used in the cancellation cases of the Risch DE.
//
// MEMOIZED (Ferratica-ue6m, round 2): measured during
// int((a+b*x^2)^p*(c+d*x^2)^q, x), this function was called 200+ times on only
// 8 distinct (f, D) inputs -- coming from tower logs t1 = log(a+b*x^2),
// t3 = log(c+d*x^2), which reach the legacy integrateBaseCase fallback below --
// costing about 17s of a 30s run. IsDerivativeOfLog is a pure function of
// (f, D): nothing on its path (the specialization-based fast test in
// log_derivative_recognition.go, or the legacy integrateBaseCase fallback)
// consults wall-clock budgets or other call-order-dependent state, so caching
// changes no mathematics, only how many times the same answer gets
// recomputed. The actual decision logic is unchanged, in isDerivativeOfLogUncached.
//
// Concurrency-safe and bounded: at most logDerivativeCacheMaxEntries entries;
// the whole cache is cleared (not LRU-evicted) once full, which is simple and
// deterministic. Tests that swap a package-level hook reachable from
// isDerivativeOfLogUncached's legacy fallback path (currently just
// applyRiobooSimplificationFn, called from integrateBaseCase) must call
// resetLogDerivativeCacheForTest() after restoring the hook -- see that
// function's doc comment.
func IsDerivativeOfLog(f *RationalFunc, D *DiffOperator) (*RationalFunc, bool) {
	if f == nil || D == nil {
		return isDerivativeOfLogUncached(f, D)
	}

	key := logDerivativeCacheKey(f, D)
	if len(key) > logDerivativeCacheMaxKeyLen {
		return isDerivativeOfLogUncached(f, D)
	}

	logDerivativeCacheMu.Lock()
	if entry, found := logDerivativeCache[key]; found {
		logDerivativeCacheMu.Unlock()
		return entry.u, entry.ok
	}
	logDerivativeCacheMu.Unlock()

	u, ok := isDerivativeOfLogUncached(f, D)

	logDerivativeCacheMu.Lock()
	if len(logDerivativeCache) >= logDerivativeCacheMaxEntries {
		// Simple, deterministic bound: clear rather than evict piecemeal.
		logDerivativeCache = make(map[string]logDerivativeCacheEntry)
	}
	logDerivativeCache[key] = logDerivativeCacheEntry{u: u, ok: ok}
	logDerivativeCacheMu.Unlock()

	return u, ok
}

// logDerivativeCacheKey builds a deterministic cache key for (f, D):
// f.String() followed by the sorted "var=deriv.String()" pairs of
// D.VarDeriv (nil-derivative entries skipped).
func logDerivativeCacheKey(f *RationalFunc, D *DiffOperator) string {
	var sb strings.Builder
	sb.WriteString(f.String())
	sb.WriteByte('|')

	pairs := make([]string, 0, len(D.VarDeriv))
	for v, dv := range D.VarDeriv {
		if dv == nil {
			continue
		}
		pairs = append(pairs, v+"="+dv.String())
	}
	sort.Strings(pairs)
	for i, p := range pairs {
		if i > 0 {
			sb.WriteByte(',')
		}
		sb.WriteString(p)
	}
	return sb.String()
}

// resetLogDerivativeCacheForTest clears IsDerivativeOfLog's memoization cache.
//
// Caching is sound only because IsDerivativeOfLog is a pure function of its
// (f, D) arguments along every path it can take. That is true of the
// specialization-based fast test in log_derivative_recognition.go
// unconditionally, but the legacy fallback (integrateBaseCase, on
// rtResiduesUndecided) calls applyRiobooSimplificationFn -- a package-level
// var, not a constant, that error_propagation_regression_test.go's
// TestIntegrateBaseCase_PropagatesRiobooError and
// TestIntegrateAlgebraicWrapper_PropagatesRiobooError overwrite for the
// duration of a single test. Neither test currently calls IsDerivativeOfLog
// while the override is active, so there is no live bug today, but any test
// that overrides applyRiobooSimplificationFn and might be reached (directly or
// transitively) by IsDerivativeOfLog must call this after restoring the hook,
// so a result cached under the broken override cannot leak into a later test.
// (Checked and confirmed NOT reachable from IsDerivativeOfLog: the
// hypertangent/hyperexponential hooks integrateHypertangentPolynomialEarlyFn,
// integrateHypertangentPolynomialMainFn, coupledDESystemHypertanFn,
// residueReduceHyperexpFn, and polyMVToPolyOverFieldSafeFn all sit on
// integration branches IsDerivativeOfLog's call graph never enters.)
func resetLogDerivativeCacheForTest() {
	logDerivativeCacheMu.Lock()
	logDerivativeCache = make(map[string]logDerivativeCacheEntry)
	logDerivativeCacheMu.Unlock()
}

// isDerivativeOfLogUncached is IsDerivativeOfLog's actual decision logic (see
// its doc comment); IsDerivativeOfLog is a memoizing wrapper around it.
func isDerivativeOfLogUncached(f *RationalFunc, D *DiffOperator) (*RationalFunc, bool) {
	if f == nil || f.IsZero() {
		// 0 = D(1)/1, so u = 1
		return rationalOne, true
	}

	if D == nil || D.VarDeriv == nil {
		return nil, false
	}

	// This is implemented for the base-case derivation D = d/dx (D(x)=1),
	// using base-field rational integration + residue reduction.
	//
	// For general towers or nontrivial base derivations, this remains incomplete.
	baseVar := findBaseVar(D)
	if dv, ok := D.VarDeriv[baseVar]; !ok || dv == nil || !dv.IsOne() {
		return nil, false
	}

	// A nonzero constant cannot be a logarithmic derivative in Q(x).
	if !polyMVDependsOnVar(f.Num, baseVar) && !polyMVDependsOnVar(f.Den, baseVar) {
		return nil, false
	}

	// Bronstein Sect. 5.12 p.176 (Bronstein/Chapter 5/page_192.png): f = Dv/v
	// requires every root of the Rothstein-Trager resultant to be an INTEGER; this
	// is checked here (cheaply: an elimination plus a univariate factorization over
	// Q) BEFORE running the full LRT residue reduction below. That full reduction
	// performs symbolic-root GCDs over K(z) which, for f =
	// 2*q*d*x/(c+d*x^2) - 2*p*b*x/(a+b*x^2) with parametric a,b,c,d,p,q, do not
	// terminate in practice (Ferratica-ue6m) -- the resultant test proves
	// f is not a logarithmic derivative in well under a second for that case,
	// because its normalized resultant coefficients are non-constant in the
	// parameters (a provable, not merely syntactic, non-rationality).
	if a, d, roots, decision := baseFieldRothsteinTragerResidues(f, D, baseVar); decision != rtResiduesUndecided {
		if decision == rtResiduesNotRational {
			return nil, false
		}

		// decision == rtResiduesRational: every residue is rational. Bronstein
		// requires every residue to be an INTEGER for f itself (as opposed to an
		// integer multiple of f, the k(t)-radical question) to be Dv/v.
		allInt := true
		for _, root := range roots {
			if root == nil || !root.IsInt() || !root.Num().IsInt64() {
				allInt = false
				break
			}
		}
		if !allInt {
			return nil, false
		}

		dPrime, buildErr := d.Differentiate()
		u := rationalOne
		if buildErr == nil {
			for _, root := range roots {
				alpha := int(root.Num().Int64())
				if alpha == 0 {
					continue
				}
				shift := a.Sub(dPrime.Mul(NewPolyOverFieldConst(NewRationalConst(root))))
				gAlpha, gErr := PolyGCD(d, shift)
				if gErr != nil {
					buildErr = gErr
					break
				}
				gRF, cErr := polyOverFieldToRationalFuncMultivariate(gAlpha)
				if cErr != nil {
					buildErr = cErr
					break
				}
				if gRF == nil || gRF.IsZero() {
					buildErr = fmt.Errorf("IsDerivativeOfLog: zero gcd factor for residue %v", root)
					break
				}
				u = u.Mul(rationalFuncPow(gRF, alpha))
			}
		}

		if buildErr == nil {
			got := D.DerivRationalFunc(u).Div(u).Simplify()
			want := f.Simplify()
			if got.Sub(want).Simplify().IsZero() {
				return u.Simplify(), true
			}
			// Bronstein's argument is constructive: with all residues integers,
			// g = Dv/v exactly, so f - g must be 0. It is not, so f is provably
			// not a logarithmic derivative.
			return nil, false
		}
		// A GCD or conversion step failed exactly (not mathematically -- an
		// internal-error case); fall through to the legacy path below.
	}

	// The legacy path below integrates f over K'(baseVar), where K' holds EVERY other variable
	// of f as a constant -- including tower generators such as t1 = log(a+b*x^2), which are not
	// constants of D -- and accepts only when every log part has an INTEGER residue
	// (linearPolyRootAsInt), before verifying the candidate against the true D. When f mentions
	// such a generator, the Rothstein-Trager test above declines (its K must be D-constant),
	// so this full LRT reduction over K' used to run. With six parameters plus t1 it costs
	// seconds per call and made (a+b*x^2)^p*(c+d*x^2)^q/x^2 not terminate
	// (Ferratica-g797).
	//
	// The legacy acceptance condition is itself the base-case criterion of Bronstein Sect. 5.12
	// (p. 176, Bronstein/Chapter 5/page_192.png) over K'(baseVar) with D = d/d(baseVar):
	// simple, no polynomial part, every Rothstein-Trager root an integer. So the same
	// specialization-certified test, run for d/d(baseVar) with the generators as parameters,
	// decides whether the legacy path can accept at all. When it proves some residue is not an
	// integer, the legacy path provably returns false, and skipping it changes no answer.
	if logDerivativeLegacyPathRefuted(f, D, baseVar) {
		return nil, false
	}

	// Compute an integral decomposition in Q(baseVar): f = D(g) + sum(alpha_i * D(log(u_i))).
	fNum := convertPolyMVToPolyOverField(f.Num, baseVar)
	fDen := convertPolyMVToPolyOverField(f.Den, baseVar)

	field := NewDifferentialField(baseVar)
	integral, err := integrateBaseCase(fNum, fDen, field, NoOpTracer{})
	if err != nil || integral == nil || !integral.IsElementary {
		return nil, false
	}

	// For f = D(u)/u with u ∈ Q(x)*, the integral should be purely logarithmic (no rational part).
	if integral.RationalPartNum != nil && !integral.RationalPartNum.IsZero() {
		return nil, false
	}
	if len(integral.ArctanParts) > 0 {
		return nil, false
	}
	if len(integral.LogParts) == 0 {
		// Integral is constant => f = 0 (handled above).
		return nil, false
	}

	u := rationalOne
	for _, lp := range integral.LogParts {
		if lp.IsArctan {
			return nil, false
		}
		exp, ok := linearPolyRootAsInt(lp.CoeffPoly)
		if !ok {
			// Non-rational residue => cannot be log-derivative of a rational function.
			return nil, false
		}
		argAtZ, ok, err := evalPolyOverFieldAtInteger(lp.ArgPoly, lp.CoeffPoly.Var, exp, D)
		if err != nil || !ok {
			return nil, false
		}
		if argAtZ.IsZero() {
			return nil, false
		}
		u = u.Mul(rationalFuncPow(argAtZ, exp))
	}

	// Verify the reconstructed u.
	got := D.DerivRationalFunc(u).Div(u).Simplify()
	want := f.Simplify()
	if !got.Sub(want).Simplify().IsZero() {
		return nil, false
	}
	return u.Simplify(), true
}

// logDerivativeLegacyPathRefuted reports whether the legacy integrateBaseCase path of
// isDerivativeOfLogUncached is PROVABLY unable to accept f. It applies only when f mentions a
// variable other than baseVar that is not a constant of D (a tower generator), because
// otherwise the Rothstein-Trager test in isDerivativeOfLogUncached has already run on the
// identical question.
//
// The legacy path treats every variable but baseVar as a constant and needs each residue of f
// with respect to baseVar to be an integer. baseFieldRothsteinTragerResidues, run for the
// derivation d/d(baseVar) alone, decides exactly that: rtResiduesNotRational, or a rational
// but non-integer residue, means some residue is not an integer and the legacy path fails.
// Anything else -- all residues integers, or undecided -- is left to the legacy path unchanged.
func logDerivativeLegacyPathRefuted(f *RationalFunc, D *DiffOperator, baseVar string) bool {
	if f == nil || D == nil || D.VarDeriv == nil {
		return false
	}
	towerDependent := false
	for _, vars := range [][]string{collectPolyVariables(f.Num), collectPolyVariables(f.Den)} {
		for _, v := range vars {
			if v == baseVar {
				continue
			}
			if dv, ok := D.VarDeriv[v]; ok && dv != nil && !dv.IsZero() {
				towerDependent = true
			}
		}
	}
	if !towerDependent {
		return false
	}
	baseOnly := &DiffOperator{VarDeriv: map[string]*RationalFunc{baseVar: rationalOne}}
	_, _, roots, decision := baseFieldRothsteinTragerResidues(f, baseOnly, baseVar)
	switch decision {
	case rtResiduesNotRational:
		return true
	case rtResiduesRational:
		for _, r := range roots {
			if r == nil || !r.IsInt() || !r.Num().IsInt64() {
				return true
			}
		}
	}
	return false
}

// IsDerivativeOfLogRadical checks whether f is the logarithmic derivative of a
// k-radical, i.e. whether there exist v ∈ k* and n ∈ Z_{>0} such that
// n*f = D(v)/v.
//
// It returns (v, n, true) when such a witness is found.
func IsDerivativeOfLogRadical(f *RationalFunc, D *DiffOperator) (*RationalFunc, int, bool) {
	if f == nil || f.IsZero() {
		return rationalOne, 1, true
	}

	if u, ok := IsDerivativeOfLog(f, D); ok && u != nil {
		return u, 1, true
	}

	if n, u, ok := findPositiveIntegerScaleLogDerivative(f, D, 64); ok && n > 1 && u != nil {
		return u, n, true
	}

	return nil, 0, false
}

// IsDerivativeOfLogPlusMultiple checks if f = Du/u + m*η for some u ∈ k* and m ∈ ℤ.
// This is used in the hyperexponential cancellation case.
// η is typically Dt/t for hyperexponential monomials.
// Returns (u, m, true) if such a decomposition exists, (nil, 0, false) otherwise.
func IsDerivativeOfLogPlusMultiple(f *RationalFunc, eta *RationalFunc, D *DiffOperator) (*RationalFunc, int, bool) {
	if eta == nil || eta.IsZero() {
		// If η = 0, this reduces to checking if f = Du/u
		u, ok := IsDerivativeOfLog(f, D)
		if ok {
			return u, 0, true
		}
		return nil, 0, false
	}

	// Check if f is a constant multiple of η
	if IsConstantWithDerivation(f, D) && IsConstantWithDerivation(eta, D) {
		// Both are constants - check if f/η is an integer
		if !eta.IsZero() {
			ratioRF := f.Div(eta).Simplify()
			if IsConstantWithDerivation(ratioRF, D) {
				if ratio, ok := rationalFuncAsRat(ratioRF); ok && ratio.IsInt() {
					m := int(ratio.Num().Int64())
					return rationalOne, m, true
				}
			}
		}
	}

	// Bronstein §7.3 candidate extraction (restricted to n=1).
	fieldVar := inferParametricLogDerivativeVar(f, eta, D)
	if fieldVar != "" {
		if c, state, err := parametricLogDerivativeCandidateRatio(f, eta, D, fieldVar); err == nil && state == parametricCandidateUnique && c != nil && c.IsInt() {
			if c.Denom().Cmp(big.NewInt(1)) == 0 && c.Num().IsInt64() {
				mInt := c.Num().Int64()
				m := int(mInt)
				mRF := NewRationalConst(big.NewRat(int64(m), 1))
				rem := f.Sub(eta.Mul(mRF)).Simplify()
				if u, logOK := IsDerivativeOfLog(rem, D); logOK {
					return u, m, true
				}
			}
		}
	}

	// Fallback bounded search for small integer shifts.
	for m := -8; m <= 8; m++ {
		mRF := NewRationalConst(big.NewRat(int64(m), 1))
		rem := f.Sub(eta.Mul(mRF)).Simplify()
		if u, ok := IsDerivativeOfLog(rem, D); ok {
			return u, m, true
		}
	}

	return nil, 0, false
}

// rationalFuncAsRat extracts a big.Rat from a constant RationalFunc.
func rationalFuncAsRat(r *RationalFunc) (*big.Rat, bool) {
	if r == nil {
		return nil, false
	}
	if !r.IsConstant() {
		return nil, false
	}
	// Both num and den are constants
	if r.Num.Const == nil || r.Den.Const == nil {
		if r.IsZero() {
			return big.NewRat(0, 1), true
		}
		if r.IsOne() {
			return big.NewRat(1, 1), true
		}
		return nil, false
	}
	return new(big.Rat).Quo(r.Num.Const, r.Den.Const), true
}

// Note: IsConstant for PolyMV is defined in simplification.go

func linearPolyRootAsInt(p *PolyOverField) (int, bool) {
	root, ok := linearPolyRootAsRat(p)
	if !ok || !root.IsInt() {
		return 0, false
	}
	rootNum := root.Num()
	if !rootNum.IsInt64() {
		return 0, false
	}
	return int(rootNum.Int64()), true
}

func linearPolyRootAsRat(p *PolyOverField) (*big.Rat, bool) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() != 1 {
		return nil, false
	}
	if p.Var == "" {
		return nil, false
	}

	a1Rat, ok := rationalFuncAsRat(p.LeadingCoeff())
	if !ok || a1Rat.Sign() == 0 {
		return nil, false
	}

	a0 := p.Const
	if a0 == nil {
		a0 = rationalZero
	}
	a0Rat, ok := rationalFuncAsRat(a0)
	if !ok {
		return nil, false
	}

	// Root of a1*z + a0 is -a0/a1.
	root := new(big.Rat).Neg(new(big.Rat).Quo(a0Rat, a1Rat))
	return root, true
}

func polyOverFieldCoeffsAreConstant(p *PolyOverField, D *DiffOperator) bool {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return true
	}
	if p.Const != nil && !p.Const.IsZero() && !IsConstantWithDerivation(p.Const, D) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if t.Coeff != nil && !t.Coeff.IsZero() && !IsConstantWithDerivation(t.Coeff, D) {
			return false
		}
	}
	return true
}

func substituteInPolyOverFieldCoeffs(p *PolyOverField, subs map[string]*RationalFunc) (*PolyOverField, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil {
		return nil, nil
	}
	if p.IsZero() {
		return NewPolyOverFieldZero(), nil
	}

	// Constant polynomial.
	if p.Var == "" {
		if p.Const == nil {
			return NewPolyOverFieldZero(), nil
		}
		newConst, err := substituteInRational(p.Const, subs)
		if err != nil {
			return nil, err
		}
		return NewPolyOverFieldConst(newConst), nil
	}

	// Allocate a fresh polynomial to avoid mutating shared singletons.
	result := &PolyOverField{
		Var:   p.Var,
		Head:  nil,
		Const: rationalZero,
	}

	if p.Const != nil {
		newConst, err := substituteInRational(p.Const, subs)
		if err != nil {
			return nil, err
		}
		result.Const = newConst
	}

	for term := p.Head; term != nil; term = term.Next {
		if term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		newCoeff, err := substituteInRational(term.Coeff, subs)
		if err != nil {
			return nil, err
		}
		result = result.Add(NewPolyOverFieldMonomial(p.Var, newCoeff, term.Exp))
	}

	if result.IsZero() {
		return NewPolyOverFieldZero(), nil
	}
	return result, nil
}

func evalPolyOverFieldAtInteger(p *PolyOverField, varName string, value int, D *DiffOperator) (*RationalFunc, bool, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() {
		return rationalZero, true, nil
	}

	if varName != "" {
		subs := map[string]*RationalFunc{
			varName: NewRationalConst(big.NewRat(int64(value), 1)),
		}
		var err error
		p, err = substituteInPolyOverFieldCoeffs(p, subs)
		if err != nil {
			return nil, false, err
		}
	}

	if !polyOverFieldCoeffsAreConstant(p, D) {
		return nil, false, nil
	}

	return NewRationalFunc(p.ToPolyMV(), polyOne).Simplify(), true, nil
}
