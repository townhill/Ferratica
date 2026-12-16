package polynomial

// Which components of a function algebra OCCUR on C (Ferratica-81g2, stage 2).
//
// verification_components.go and radical_components.go already split an integrand/answer pair
// with Kummer-dependent square roots into the 2^d components of the function algebra (Schultz §7
// Lemma 7.4). Both files used to treat a FAILING or UNDECIDED component as merely "not yet
// disproved to occur" (Corless-Jeffrey §7's open question) and fall back to a numeric rescue or an
// outright decline. This file DECIDES the question exactly, for generic real parameter values, via
// the open CAD of open_cad.go:
//
//   - Put x = u + i*v, parameters real. For each radicand R that depends on x, Im(N(u+iv) *
//     conj(D(u+iv))) is a real polynomial in (params, u, v); for an x-free radicand, N*D is a
//     polynomial in params. On every open cell of a CAD of these polynomials, every x-dependent
//     Im(...) is nonzero (a nonzero polynomial cannot vanish on an open set), so the cell misses
//     every branch cut {Im R = 0, Re R <= 0} (Corless-Jeffrey p.28) and every zero/pole of an
//     x-free radicand's principal root. So on a connected open cell, sqrt(Z_j)/W_j is continuous
//     and +-1-valued, hence constant: the cell REALIZES exactly one eps.
//   - Open cells cover R^r minus a nowhere-dense set (open_cad.go's header), so for every
//     parameter value off a nowhere-dense set ("generic real parameters"), the eps of every
//     region of the x-plane is the eps of some open cell. Hence the realized components are
//     exactly {eps(sample) : open cell}.
//
// THE REAL AXIS (Ferratica-k0co7). Variables and parameters of this CAS are REAL, and an
// antiderivative must hold at every real x where both sides are defined, including the real
// intervals where a radicand is negative: there the integrand lies ON a branch cut, which no open
// cell of the x-plane contains. The cells above therefore miss a component that occurs only on the
// real axis. sqrt(1/x) = exp(pi*i*K(-ln x))/sqrt(x) (Corless-Jeffrey p.32, Aslaksen test 3) equals
// -1/sqrt(x) exactly for x < 0 and 1/sqrt(x) off the negative real axis, so 2*sqrt(x) passed as an
// antiderivative of sqrt(1/x): the component sqrt(x) = -x*sqrt(1/x) "occurs on no region of C",
// yet it occurs on the whole half line x < 0. So a SECOND open CAD is run over (params, x) alone,
// with x = u real (v = 0), for the numerators and denominators of every x-dependent radicand (and
// N*D of an x-free one):
//
//   - On an open cell of R^(r+1) each of those polynomials is a nonzero polynomial (checked at
//     run time), hence nonvanishing, hence of constant sign (the cell is connected: intermediate
//     value theorem; Collins p.148-149, McCallum-Parusinski-Paunescu p.64: an open cell needs only
//     the contents, ldcf, discr and res). So every radicand, and every basis radical of every
//     witness W, is a REAL number of fixed sign on the cell: each principal root is
//     sqrt(R) = sqrt|R| or i*sqrt|R| (sqrt of a negative real is +i*sqrt|R|, the top of the cut,
//     Corless-Jeffrey p.28), analytic in u, and sqrt(Z_j)/W_j is continuous and +-1-valued, hence
//     constant: the cell realizes exactly one eps.
//   - eps is evaluated at the cell's rational sample with v = 0, EXACTLY (gaussRat, imaginary part
//     0; principalSqrtHP reads a negative real from above), never from a float.
//   - These cells join the result with v = 0 and gapLo = gapHi = 0, flagged onRealAxis, so that the
//     consumers (verification_components.go, radical_components.go, the witness search below)
//     treat a component realized only on a real cut interval as realized. An x-free radicand
//     fixes eps by the parameters alone, which the complex cells already realize: the real axis
//     is run only when some radicand depends on x.
//   - The real-axis CAD must succeed or the whole decision declines (ok=false): a result missing
//     the real cells would again accept an answer that is wrong on a real interval.
//
// Sources: G. E. Collins 1975 and S. McCallum, A. Parusinski, L. Paunescu 2019 (open_cad.go's own
// header cites both in full); R. M. Corless, D. J. Jeffrey, "The Unwinding Number", SIGSAM
// Bulletin 30(2) 1996 pp.28-35 (principal branch: sqrt of a negative real is +i*sqrt(|R|), the
// "top of the cut"; p.32 for sqrt(1/z)); E. Schultz, "Trager's algorithm for integration of
// algebraic functions revisited" (repo: pdf/done/IntegrationOnCurves.md), §7 Lemma 7.4.
import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// componentRealizationCell is one open cell of the CAD used to decide realization: params/u/v are
// the (rational) sample point x = u + i*v at generic parameter values params, and every
// x = u + i*t for t in [gapLo, gapHi] lies in the SAME open cell (open_cad.go's openCADCell
// contract, carried through unchanged since vName is always the last CAD variable -- see
// realizedSqrtComponents below).
//
// A cell with onRealAxis set comes from the real-axis CAD (Ferratica-k0co7): x = u is REAL
// (v = 0, gapLo = gapHi = 0), the cell is an open interval of the real line at the parameter
// values params, and every x = t for t in [uLo, uHi] (u among them) lies in the same open cell of
// R^(r+1), so the same eps holds at all of them.
type componentRealizationCell struct {
	params       map[string]*big.Rat // parameter values at the sample (nil when there are none)
	u, v         *big.Rat            // x = u + i v at the sample
	gapLo, gapHi *big.Rat            // every x = u + i t, t in [gapLo, gapHi], is in the same open cell
	onRealAxis   bool                // a real-axis cell: x = u with v = 0
	uLo, uHi     *big.Rat            // onRealAxis only: every real x = t, t in [uLo, uHi], is in the cell
}

// realizedSqrtComponents maps eps code (epsFromComponentCode's encoding over
// nonExactComponentDeps(split)) to the open-CAD cells realizing it; a code is absent iff that
// component occurs on no region of C AND on no open interval of the real axis (for generic real
// parameters; Ferratica-k0co7). ok=false: cannot decide (guardrail, out of scope, or
// failed validation, in the real-axis CAD as much as in the planar one) -- callers then keep their
// pre-81g2 behaviour unchanged, never guessing.
func realizedSqrtComponents(split sqrtComponentSplit) (map[int][]componentRealizationCell, bool) {
	nonExact := nonExactComponentDeps(split)
	d := len(nonExact)
	if d == 0 || split.variable == "" {
		return nil, false
	}

	allowed := map[string]bool{split.variable: true}
	for _, p := range split.params {
		allowed[p] = true
	}
	rfAllowed := func(rf *RationalFunc) bool {
		if rf == nil || rf.Num == nil || rf.Den == nil {
			return false
		}
		for _, poly := range []*PolyMV{rf.Num, rf.Den} {
			for _, v := range collectPolyVariables(poly) {
				if !allowed[v] {
					return false
				}
			}
		}
		return true
	}

	// --- Step 1: Radicands (deduplicated by value in F = Q(params)(x)). ---
	var radicands []*RationalFunc
	addRadicand := func(rf *RationalFunc) bool {
		if !rfAllowed(rf) {
			return false
		}
		for _, have := range radicands {
			diff := have.Sub(rf)
			if diff != nil && diff.Simplify().IsZero() {
				return true // already present
			}
		}
		radicands = append(radicands, rf)
		return true
	}
	for _, dep := range nonExact {
		if !addRadicand(dep.atom.rf) {
			return nil, false
		}
		// The basis radicals used to build dep's witness W (numeric sqrt(n) generators are
		// silently skipped by collectSqrtRadicalAtoms itself: they are constants, needing no
		// polynomial at all).
		for _, basisAtom := range collectSqrtRadicalAtoms(dep.W, split.variable, split.params, true) {
			if basisAtom.rf == nil || !addRadicand(basisAtom.rf) {
				return nil, false
			}
		}
	}

	// --- Fresh u, v names, distinct from every parameter and from each other. ---
	nameTaken := map[string]bool{split.variable: true}
	for _, p := range split.params {
		nameTaken[p] = true
	}
	freshName := func(base string) string {
		name := base
		for i := 1; nameTaken[name]; i++ {
			name = fmt.Sprintf("%s%d", base, i)
		}
		nameTaken[name] = true
		return name
	}
	uName := freshName("u")
	vName := freshName("v")
	if uName == vName || uName == split.variable || vName == split.variable {
		return nil, false // internal inconsistency: freshName must produce distinct, new names
	}

	// --- Step 2: Polynomials. ---
	uVar := NewPolyVar(uName)
	vVar := NewPolyVar(vName)
	complexPowers := func(maxDeg int) (re, im []*PolyMV) {
		re = make([]*PolyMV, maxDeg+1)
		im = make([]*PolyMV, maxDeg+1)
		re[0] = NewPolyConst(big.NewRat(1, 1))
		im[0] = NewPolyZero()
		for k := 0; k < maxDeg; k++ {
			re[k+1] = re[k].Mul(uVar).Sub(im[k].Mul(vVar))
			im[k+1] = re[k].Mul(vVar).Add(im[k].Mul(uVar))
		}
		return re, im
	}

	var polys []*PolyMV
	for _, rf := range radicands {
		dependsOnVar := false
		for _, v := range collectPolyVariables(rf.Num) {
			if v == split.variable {
				dependsOnVar = true
			}
		}
		for _, v := range collectPolyVariables(rf.Den) {
			if v == split.variable {
				dependsOnVar = true
			}
		}
		if !dependsOnVar {
			// x-free radicand: N*D, when nonconstant (a nonzero rational number needs no
			// polynomial -- its sign is already fixed at every parameter binding).
			poly := rf.Num.Mul(rf.Den)
			if !poly.IsConstant() {
				polys = append(polys, poly)
			}
			continue
		}
		nCoeffs, degN, okN := coeffsByVarVerified(rf.Num, split.variable)
		if !okN {
			return nil, false
		}
		dCoeffs, degD, okD := coeffsByVarVerified(rf.Den, split.variable)
		if !okD {
			return nil, false
		}
		maxDeg := degN
		if degD > maxDeg {
			maxDeg = degD
		}
		re, im := complexPowers(maxDeg)
		NRe, NIm := NewPolyZero(), NewPolyZero()
		for k := 0; k <= degN; k++ {
			if nCoeffs[k] == nil || nCoeffs[k].IsZero() {
				continue
			}
			NRe = NRe.Add(nCoeffs[k].Mul(re[k]))
			NIm = NIm.Add(nCoeffs[k].Mul(im[k]))
		}
		DRe, DIm := NewPolyZero(), NewPolyZero()
		for k := 0; k <= degD; k++ {
			if dCoeffs[k] == nil || dCoeffs[k].IsZero() {
				continue
			}
			DRe = DRe.Add(dCoeffs[k].Mul(re[k]))
			DIm = DIm.Add(dCoeffs[k].Mul(im[k]))
		}
		poly := NIm.Mul(DRe).Sub(NRe.Mul(DIm))
		if poly.IsZero() {
			return nil, false // Im(R) must be a NONZERO polynomial, or the cut argument fails
		}
		polys = append(polys, poly)
	}

	vars := make([]string, 0, len(split.params)+2)
	vars = append(vars, split.params...)
	vars = append(vars, uName, vName)

	cells, ok := openCAD(polys, vars, defaultOpenCADLimits)
	if !ok {
		return nil, false
	}

	// --- Step 4: Exact-branch evaluation at each sample. ---
	result := make(map[int][]componentRealizationCell)
	for _, cell := range cells {
		if len(cell.sample) != len(vars) {
			return nil, false
		}
		paramVals := make(map[string]*big.Rat, len(split.params))
		for i, p := range split.params {
			paramVals[p] = cell.sample[i]
		}
		uVal := cell.sample[len(split.params)]
		vVal := cell.sample[len(split.params)+1]
		code, okCell := componentEpsCodeAt(nonExact, split.variable, paramVals, gaussRat{re: uVal, im: vVal})
		if !okCell {
			return nil, false // a cell whose ratio is not decisively +-1: cannot decide, decline
		}
		var paramsOut map[string]*big.Rat
		if len(paramVals) > 0 {
			paramsOut = paramVals
		}
		result[code] = append(result[code], componentRealizationCell{
			params: paramsOut, u: uVal, v: vVal, gapLo: cell.gapLo, gapHi: cell.gapHi,
		})
	}

	// --- Step 5: The real axis (Ferratica-k0co7), see the file header. ---
	realPolys, anyDependsOnVar, okReal := realAxisCADPolys(radicands, split.variable)
	if !okReal {
		return nil, false
	}
	if !anyDependsOnVar {
		return result, true // eps is fixed by the parameters alone: the cells above realize it
	}
	realVars := make([]string, 0, len(split.params)+1)
	realVars = append(realVars, split.params...)
	realVars = append(realVars, split.variable)
	realCells, ok := openCAD(realPolys, realVars, defaultOpenCADLimits)
	if !ok {
		return nil, false
	}
	zero := big.NewRat(0, 1)
	for _, cell := range realCells {
		if len(cell.sample) != len(realVars) {
			return nil, false
		}
		paramVals := make(map[string]*big.Rat, len(split.params))
		for i, p := range split.params {
			paramVals[p] = cell.sample[i]
		}
		uVal := cell.sample[len(split.params)]
		code, okCell := componentEpsCodeAt(nonExact, split.variable, paramVals, gaussRat{re: uVal, im: new(big.Rat)})
		if !okCell {
			return nil, false
		}
		var paramsOut map[string]*big.Rat
		if len(paramVals) > 0 {
			paramsOut = paramVals
		}
		result[code] = append(result[code], componentRealizationCell{
			params: paramsOut, u: uVal, v: zero, gapLo: zero, gapHi: zero,
			onRealAxis: true, uLo: cell.gapLo, uHi: cell.gapHi,
		})
	}
	return result, true
}

// realAxisCADPolys returns the polynomials whose signs the real-axis CAD makes invariant: the
// numerator and denominator of every x-dependent radicand (each is checked to be a nonzero
// polynomial, or the constant-sign argument of the file header fails), and N*D of an x-free
// radicand when that is not constant. anyDependsOnVar reports whether some radicand depends on
// the variable at all. ok=false: a radicand is the zero function.
func realAxisCADPolys(radicands []*RationalFunc, variable string) (polys []*PolyMV, anyDependsOnVar, ok bool) {
	depends := func(p *PolyMV) bool {
		for _, v := range collectPolyVariables(p) {
			if v == variable {
				return true
			}
		}
		return false
	}
	for _, rf := range radicands {
		if rf == nil || rf.Num == nil || rf.Den == nil || rf.Num.IsZero() || rf.Den.IsZero() {
			return nil, false, false
		}
		if !depends(rf.Num) && !depends(rf.Den) {
			if poly := rf.Num.Mul(rf.Den); !poly.IsConstant() {
				polys = append(polys, poly)
			}
			continue
		}
		anyDependsOnVar = true
		for _, poly := range []*PolyMV{rf.Num, rf.Den} {
			if !poly.IsConstant() {
				polys = append(polys, poly)
			}
		}
	}
	return polys, anyDependsOnVar, true
}

// componentEpsCodeAt evaluates, EXACTLY (Gaussian rationals, principal square roots at 256 bits),
// the sign pattern eps_j = sqrt(Z_j)/W_j of every non-exact dependency at x = xVal with the
// parameters at paramVals, and returns it in epsFromComponentCode's encoding. ok=false when some
// ratio is not decisively +1 or -1 (a radicand that vanishes at the point, or an evaluation the
// exact evaluator cannot do).
func componentEpsCodeAt(nonExact []sqrtDependency, variable string, paramVals map[string]*big.Rat, xVal gaussRat) (int, bool) {
	env := make(map[string]gaussRat, len(paramVals)+1)
	for p, val := range paramVals {
		env[strings.ToLower(p)] = gaussRat{re: val, im: big.NewRat(0, 1)}
	}
	env[strings.ToLower(variable)] = xVal
	one := gaussHP{re: newHPFloat().SetInt64(1), im: newHPFloat().SetInt64(0)}
	negOne := gaussHP{re: newHPFloat().SetInt64(-1), im: newHPFloat().SetInt64(0)}
	code := 0
	for j, dep := range nonExact {
		ratio := ast.NewDiv(ast.NewCall("sqrt", dep.atom.radicand), dep.W)
		val, okEval := evalHPAST(ratio, env)
		if !okEval {
			return 0, false
		}
		switch {
		case gaussHPWithinEps(gaussHPSub(val, one)):
			// eps_j = +1: bit stays 0
		case gaussHPWithinEps(gaussHPSub(val, negOne)):
			code |= 1 << uint(j)
		default:
			return 0, false
		}
	}
	return code, true
}

// componentCodeFromEps is the inverse of epsFromComponentCode (verification_components.go): bit j
// set iff eps[j] < 0.
func componentCodeFromEps(eps []int) int {
	code := 0
	for j, s := range eps {
		if s < 0 {
			code |= 1 << uint(j)
		}
	}
	return code
}

// componentRealizationWitness searches cells (at most 64 of each kind) for a point that DECIDES
// component eps is realized: componentPointRealizesEps holds there (the float re-check) and the
// ORIGINAL, unsplit (integral, integrand) pair disagree there. Candidates are the sample itself
// plus 9 points evenly spaced over [gapLo, gapHi] (task spec, Ferratica-81g2 stage 2), at
// x = u + i*t for each such t.
//
// Real-axis cells (Ferratica-k0co7) are searched separately, so that a long list of
// complex cells never crowds them out; see realAxisComponentWitness.
func componentRealizationWitness(cells []componentRealizationCell, integral, integrand, variable string, deps []sqrtDependency, eps []int) (*componentWitness, bool) {
	var planar, onAxis []componentRealizationCell
	for _, cell := range cells {
		if cell.onRealAxis {
			onAxis = append(onAxis, cell)
		} else {
			planar = append(planar, cell)
		}
	}
	if w, found := planarComponentWitness(planar, integral, integrand, variable, deps, eps); found {
		return w, true
	}
	return realAxisComponentWitness(onAxis, integral, integrand, variable, deps, eps)
}

// planarComponentWitness is the search of componentRealizationWitness over the cells of the
// x-plane (Ferratica-81g2 stage 2).
func planarComponentWitness(cells []componentRealizationCell, integral, integrand, variable string, deps []sqrtDependency, eps []int) (*componentWitness, bool) {
	limit := len(cells)
	if limit > 64 {
		limit = 64
	}
	for _, cell := range cells[:limit] {
		binding := make(map[string]complex128, len(cell.params))
		for k, v := range cell.params {
			f, _ := v.Float64()
			binding[k] = complex(f, 0)
		}
		uF, _ := cell.u.Float64()
		var ts []*big.Rat
		span := new(big.Rat).Sub(cell.gapHi, cell.gapLo)
		for i := 0; i <= 8; i++ {
			t := new(big.Rat).Mul(span, big.NewRat(int64(i), 8))
			t.Add(t, cell.gapLo)
			ts = append(ts, t)
		}
		ts = append(ts, cell.v)
		for _, t := range ts {
			tF, _ := t.Float64()
			p := complex(uF, tF)
			if !componentPointRealizesEps(deps, eps, variable, binding, p) {
				continue
			}
			v, err := verifyByComplexADAt(integral, integrand, variable, binding, []complex128{p})
			if err != nil || v.checked == 0 || v.worst <= 1e-6 {
				continue
			}
			return &componentWitness{point: p, binding: binding, relErr: v.worst}, true
		}
	}
	return nil, false
}

// realAxisComponentWitness is the search of componentRealizationWitness over real-axis cells
// (Ferratica-k0co7). Candidates are the cell's sample and 9 points evenly spaced over its
// certified window [uLo, uHi], all RATIONAL real x. At each, eps is re-evaluated EXACTLY
// (componentEpsCodeAt: the radicands are exact real rationals, a negative one read from above) and
// must be the component's own code; only then is the original (integral, integrand) pair compared
// with the real-axis complex AD (verifyByComplexADAtRealAxis), which reads every negative real
// radicand from above as well, so the comparison is made on the same branch the exact eps was.
func realAxisComponentWitness(cells []componentRealizationCell, integral, integrand, variable string, deps []sqrtDependency, eps []int) (*componentWitness, bool) {
	limit := len(cells)
	if limit > 64 {
		limit = 64
	}
	want := componentCodeFromEps(eps)
	for _, cell := range cells[:limit] {
		binding := make(map[string]complex128, len(cell.params))
		for k, v := range cell.params {
			f, _ := v.Float64()
			binding[k] = complex(f, 0)
		}
		candidates := []*big.Rat{cell.u}
		if cell.uLo != nil && cell.uHi != nil {
			span := new(big.Rat).Sub(cell.uHi, cell.uLo)
			for i := 0; i <= 8; i++ {
				t := new(big.Rat).Mul(span, big.NewRat(int64(i), 8))
				candidates = append(candidates, t.Add(t, cell.uLo))
			}
		}
		for _, u := range candidates {
			code, ok := componentEpsCodeAt(deps, variable, cell.params, gaussRat{re: u, im: new(big.Rat)})
			if !ok || code != want {
				continue
			}
			uF, _ := u.Float64()
			p := complex(uF, 0)
			v, err := verifyByComplexADAtRealAxis(integral, integrand, variable, binding, []complex128{p})
			if err != nil || v.checked == 0 || v.worst <= 1e-6 {
				continue
			}
			return &componentWitness{point: p, binding: binding, relErr: v.worst}, true
		}
	}
	return nil, false
}

// --- Exact Gaussian-rational evaluator ---------------------------------------------------------

// gaussRat is an exact Gaussian rational A + B*i.
type gaussRat struct{ re, im *big.Rat }

func gaussRatAdd(a, b gaussRat) gaussRat {
	return gaussRat{new(big.Rat).Add(a.re, b.re), new(big.Rat).Add(a.im, b.im)}
}
func gaussRatSub(a, b gaussRat) gaussRat {
	return gaussRat{new(big.Rat).Sub(a.re, b.re), new(big.Rat).Sub(a.im, b.im)}
}
func gaussRatMul(a, b gaussRat) gaussRat {
	re := new(big.Rat).Sub(new(big.Rat).Mul(a.re, b.re), new(big.Rat).Mul(a.im, b.im))
	im := new(big.Rat).Add(new(big.Rat).Mul(a.re, b.im), new(big.Rat).Mul(a.im, b.re))
	return gaussRat{re, im}
}
func gaussRatNeg(a gaussRat) gaussRat {
	return gaussRat{new(big.Rat).Neg(a.re), new(big.Rat).Neg(a.im)}
}
func gaussRatIsZero(a gaussRat) bool {
	return a.re.Sign() == 0 && a.im.Sign() == 0
}
func gaussRatDiv(a, b gaussRat) (gaussRat, bool) {
	if gaussRatIsZero(b) {
		return gaussRat{}, false
	}
	denom := new(big.Rat).Add(new(big.Rat).Mul(b.re, b.re), new(big.Rat).Mul(b.im, b.im))
	numRe := new(big.Rat).Add(new(big.Rat).Mul(a.re, b.re), new(big.Rat).Mul(a.im, b.im))
	numIm := new(big.Rat).Sub(new(big.Rat).Mul(a.im, b.re), new(big.Rat).Mul(a.re, b.im))
	return gaussRat{new(big.Rat).Quo(numRe, denom), new(big.Rat).Quo(numIm, denom)}, true
}
func gaussRatPowInt(a gaussRat, n int64) (gaussRat, bool) {
	one := gaussRat{big.NewRat(1, 1), big.NewRat(0, 1)}
	if n == 0 {
		return one, true
	}
	neg := n < 0
	if neg {
		n = -n
	}
	result := one
	base := a
	for n > 0 {
		if n&1 == 1 {
			result = gaussRatMul(result, base)
		}
		base = gaussRatMul(base, base)
		n >>= 1
	}
	if neg {
		return gaussRatDiv(one, result)
	}
	return result, true
}

// evalGaussRatAST evaluates a SQRT-FREE expression exactly over the Gaussian rationals. It
// supports numbers, symbols (env keys lowercased, matching cdEval's convention), unary minus,
// + - * /, and ^ with an integer exponent. Division by zero or anything else (a sqrt, an
// unbound symbol, a non-integer exponent) returns ok=false.
func evalGaussRatAST(e ast.Expr, env map[string]gaussRat) (gaussRat, bool) {
	switch t := e.(type) {
	case *ast.NumberLiteral:
		if t.Value == nil {
			return gaussRat{}, false
		}
		return gaussRat{new(big.Rat).Set(t.Value), big.NewRat(0, 1)}, true
	case *ast.Symbol:
		v, ok := env[strings.ToLower(t.Name)]
		if !ok {
			return gaussRat{}, false
		}
		return v, true
	case *ast.UnaryExpr:
		v, ok := evalGaussRatAST(t.Expr, env)
		if !ok {
			return gaussRat{}, false
		}
		switch t.Op {
		case ast.UnaryMinus:
			return gaussRatNeg(v), true
		case ast.UnaryPlus:
			return v, true
		}
		return gaussRat{}, false
	case *ast.BinaryExpr:
		l, okL := evalGaussRatAST(t.Left, env)
		if !okL {
			return gaussRat{}, false
		}
		if t.Op == ast.BinaryPow {
			expVal, okE := evalGaussRatAST(t.Right, env)
			if !okE || expVal.im.Sign() != 0 || !expVal.re.IsInt() {
				return gaussRat{}, false
			}
			nBig := expVal.re.Num()
			if !nBig.IsInt64() {
				return gaussRat{}, false
			}
			return gaussRatPowInt(l, nBig.Int64())
		}
		r, okR := evalGaussRatAST(t.Right, env)
		if !okR {
			return gaussRat{}, false
		}
		switch t.Op {
		case ast.BinaryAdd:
			return gaussRatAdd(l, r), true
		case ast.BinarySub:
			return gaussRatSub(l, r), true
		case ast.BinaryMul:
			return gaussRatMul(l, r), true
		case ast.BinaryDiv:
			return gaussRatDiv(l, r)
		}
	}
	return gaussRat{}, false
}

// --- High-precision (256-bit) evaluator for expressions containing square roots ----------------

// gaussHPPrec is the working precision (bits) for the high-precision evaluator. The final
// eps_j = +-1 test below compares against 2^-100; every product, quotient and principal square
// root here carries relative error at most about 2^-250 (well within the 256-bit mantissa), so
// the margin is ample.
const gaussHPPrec = 256

func newHPFloat() *big.Float { return new(big.Float).SetPrec(gaussHPPrec) }

// gaussHP is a high-precision Gaussian number A + B*i.
type gaussHP struct{ re, im *big.Float }

func gaussHPFromRat(v gaussRat) gaussHP {
	return gaussHP{newHPFloat().SetRat(v.re), newHPFloat().SetRat(v.im)}
}
func gaussHPSub(a, b gaussHP) gaussHP {
	return gaussHP{newHPFloat().Sub(a.re, b.re), newHPFloat().Sub(a.im, b.im)}
}
func gaussHPNeg(a gaussHP) gaussHP {
	return gaussHP{newHPFloat().Neg(a.re), newHPFloat().Neg(a.im)}
}
func gaussHPMul(a, b gaussHP) gaussHP {
	re := newHPFloat().Sub(newHPFloat().Mul(a.re, b.re), newHPFloat().Mul(a.im, b.im))
	im := newHPFloat().Add(newHPFloat().Mul(a.re, b.im), newHPFloat().Mul(a.im, b.re))
	return gaussHP{re, im}
}
func gaussHPIsZero(a gaussHP) bool {
	return a.re.Sign() == 0 && a.im.Sign() == 0
}
func gaussHPDiv(a, b gaussHP) (gaussHP, bool) {
	if gaussHPIsZero(b) {
		return gaussHP{}, false
	}
	denom := newHPFloat().Add(newHPFloat().Mul(b.re, b.re), newHPFloat().Mul(b.im, b.im))
	numRe := newHPFloat().Add(newHPFloat().Mul(a.re, b.re), newHPFloat().Mul(a.im, b.im))
	numIm := newHPFloat().Sub(newHPFloat().Mul(a.im, b.re), newHPFloat().Mul(a.re, b.im))
	return gaussHP{newHPFloat().Quo(numRe, denom), newHPFloat().Quo(numIm, denom)}, true
}
func gaussHPPowInt(base gaussHP, n int64) (gaussHP, bool) {
	one := gaussHP{newHPFloat().SetInt64(1), newHPFloat().SetInt64(0)}
	if n == 0 {
		return one, true
	}
	neg := n < 0
	if neg {
		n = -n
	}
	result := one
	b := base
	for n > 0 {
		if n&1 == 1 {
			result = gaussHPMul(result, b)
		}
		b = gaussHPMul(b, b)
		n >>= 1
	}
	if neg {
		return gaussHPDiv(one, result)
	}
	return result, true
}

// gaussHPEpsThresholdSq is (2^-100)^2 = 2^-200, so |z| < 2^-100 can be tested as
// |z|^2 < 2^-200 without an extra square root.
var gaussHPEpsThresholdSq = newHPFloat().SetMantExp(big.NewFloat(1), -200)

func gaussHPWithinEps(g gaussHP) bool {
	normSq := newHPFloat().Add(newHPFloat().Mul(g.re, g.re), newHPFloat().Mul(g.im, g.im))
	return normSq.Cmp(gaussHPEpsThresholdSq) < 0
}

// principalSqrtHP takes the principal square root of an EXACT Gaussian rational A+B*i, computed
// at gaussHPPrec bits, using the numerically stable formula from the task spec (equivalent to
// Corless-Jeffrey p.28's principal branch, -pi < arg <= pi, closed on the top of the cut):
//
//	m = sqrt(A^2+B^2); A>=0: s=sqrt((m+A)/2), t=B/(2s); A<0: t=sign(B)*sqrt((m-A)/2) (sign(0)=+1),
//	s=B/(2t).
//
// ok=false only for A=B=0 (sqrt(0) has no well-defined "ratio" use here; callers never hit this
// for a genuine radicand, since the CAD cells are built to avoid every zero of every radicand).
func principalSqrtHP(a gaussRat) (gaussHP, bool) {
	if a.re.Sign() == 0 && a.im.Sign() == 0 {
		return gaussHP{}, false
	}
	aF := newHPFloat().SetRat(a.re)
	bF := newHPFloat().SetRat(a.im)
	m := newHPFloat().Sqrt(newHPFloat().Add(newHPFloat().Mul(aF, aF), newHPFloat().Mul(bF, bF)))
	var s, t *big.Float
	if a.re.Sign() >= 0 {
		half := newHPFloat().Quo(newHPFloat().Add(m, aF), big.NewFloat(2))
		s = newHPFloat().Sqrt(half)
		t = newHPFloat().Quo(bF, newHPFloat().Mul(big.NewFloat(2), s))
	} else {
		half := newHPFloat().Quo(newHPFloat().Sub(m, aF), big.NewFloat(2))
		tMag := newHPFloat().Sqrt(half)
		sign := float64(1)
		if a.im.Sign() < 0 {
			sign = -1
		}
		t = newHPFloat().Mul(tMag, big.NewFloat(sign))
		s = newHPFloat().Quo(bF, newHPFloat().Mul(big.NewFloat(2), t))
	}
	return gaussHP{re: s, im: t}, true
}

// containsSqrtLike reports whether e contains a sqrt(...) call or an R^(k/2) half-integer power
// anywhere, i.e. whether evalHPAST must route through the high-precision path rather than the
// exact rational one.
func containsSqrtLike(e ast.Expr) bool {
	switch t := e.(type) {
	case *ast.CallExpr:
		if _, ok := sqrtCallRadicand(t); ok {
			return true
		}
		for _, a := range t.Args {
			if containsSqrtLike(a) {
				return true
			}
		}
		return false
	case *ast.BinaryExpr:
		if _, _, ok := halfPowerRadicandOf(t); ok {
			return true
		}
		return containsSqrtLike(t.Left) || containsSqrtLike(t.Right)
	case *ast.UnaryExpr:
		return containsSqrtLike(t.Expr)
	}
	return false
}

// evalHPAST evaluates e at gaussHPPrec bits. A SQRT-FREE subtree is evaluated EXACTLY
// (evalGaussRatAST) and only then rounded. sqrt(R) and R^(k/2) evaluate R EXACTLY, take the
// principal square root (principalSqrtHP), and raise it to k. *, /, unary minus and integer
// powers of sqrt-containing subtrees are done in HP. + or - with a sqrt-containing operand
// returns ok=false: W (the only place this is ever called on a sqrt-containing expression) is
// always a product or quotient of rational factors and square roots (scaleRadicalsByRoot), and
// forbidding sums rules out cancellation, which keeps the error bound rigorous (task spec).
func evalHPAST(e ast.Expr, env map[string]gaussRat) (gaussHP, bool) {
	if !containsSqrtLike(e) {
		v, ok := evalGaussRatAST(e, env)
		if !ok {
			return gaussHP{}, false
		}
		return gaussHPFromRat(v), true
	}
	switch t := e.(type) {
	case *ast.CallExpr:
		if radicand, ok := sqrtCallRadicand(t); ok {
			exact, okE := evalGaussRatAST(radicand, env)
			if !okE {
				return gaussHP{}, false
			}
			return principalSqrtHP(exact)
		}
		return gaussHP{}, false
	case *ast.UnaryExpr:
		switch t.Op {
		case ast.UnaryPlus:
			return evalHPAST(t.Expr, env)
		case ast.UnaryMinus:
			v, ok := evalHPAST(t.Expr, env)
			if !ok {
				return gaussHP{}, false
			}
			return gaussHPNeg(v), true
		}
		return gaussHP{}, false
	case *ast.BinaryExpr:
		if radicand, k, ok := halfPowerRadicandOf(t); ok {
			exact, okE := evalGaussRatAST(radicand, env)
			if !okE {
				return gaussHP{}, false
			}
			s, okS := principalSqrtHP(exact)
			if !okS {
				return gaussHP{}, false
			}
			return gaussHPPowInt(s, k)
		}
		switch t.Op {
		case ast.BinaryMul:
			l, okL := evalHPAST(t.Left, env)
			if !okL {
				return gaussHP{}, false
			}
			r, okR := evalHPAST(t.Right, env)
			if !okR {
				return gaussHP{}, false
			}
			return gaussHPMul(l, r), true
		case ast.BinaryDiv:
			l, okL := evalHPAST(t.Left, env)
			if !okL {
				return gaussHP{}, false
			}
			r, okR := evalHPAST(t.Right, env)
			if !okR {
				return gaussHP{}, false
			}
			return gaussHPDiv(l, r)
		case ast.BinaryPow:
			expVal, okE := evalGaussRatAST(t.Right, env)
			if !okE || expVal.im.Sign() != 0 || !expVal.re.IsInt() {
				return gaussHP{}, false
			}
			nBig := expVal.re.Num()
			if !nBig.IsInt64() {
				return gaussHP{}, false
			}
			base, okB := evalHPAST(t.Left, env)
			if !okB {
				return gaussHP{}, false
			}
			return gaussHPPowInt(base, nBig.Int64())
		default:
			// BinaryAdd / BinarySub with a sqrt-containing operand: forbidden (see doc comment).
			return gaussHP{}, false
		}
	}
	return gaussHP{}, false
}
