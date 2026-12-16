package algebraic

import (
	"math"
	"math/big"
	"math/cmplx"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-p04f: conics with NO rational point over Q (y^2 = 3-x^2, 2-3x^2, 5-x-x^2)
// are still genus 0, hence still elementary, but tryRationalConicPullback has nothing to pull
// back through. tryQuadraticTwistIntegration (conic_quadratic_twist.go) closes that gap by
// integrating over a twisted conic that DOES have a rational point and descending the answer to
// the base field by Trager's trace argument (Ch.5 p.274). Every case here is checked three
// independent ways: the exact in-field derivative gate (verifyIntegrationResultExactly, the same
// gate tryRationalConicPullback uses), an independent numeric complex-derivative check that does
// not go through the field arithmetic at all, and a check that the emitted coefficients are
// themselves residues of f dx (computed by numeric contour integration) -- i.e. that the
// construction invents no constant beyond what the residues of the integrand require.

// twistIntegrandCase names an integrand builder shared by every point-free conic in the table
// below, together with an independent complex evaluator of the SAME integrand for the numeric
// checks.
type twistIntegrandCase struct {
	name  string
	build func(e conicElems) *AlgebraicFunction
	f     func(x, y complex128) complex128
}

func twistIntegrandCases(t *testing.T) []twistIntegrandCase {
	return []twistIntegrandCase{
		{"y/(x+2)^2", func(e conicElems) *AlgebraicFunction {
			d := e.lin(1, 2)
			return e.y.Mul(mustInv(t, d.Mul(d)))
		}, func(x, y complex128) complex128 { return y / ((x + 2) * (x + 2)) }},
		{"1/(y+x)", func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.x))
		}, func(x, y complex128) complex128 { return 1 / (y + x) }},
		{"y/(x+2)", func(e conicElems) *AlgebraicFunction {
			return e.y.Mul(mustInv(t, e.lin(1, 2)))
		}, func(x, y complex128) complex128 { return y / (x + 2) }},
		{"y", func(e conicElems) *AlgebraicFunction {
			return e.y
		}, func(x, y complex128) complex128 { return y }},
		{"1/y", func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y)
		}, func(x, y complex128) complex128 { return 1 / y }},
		{"x*y/(x-2)^2", func(e conicElems) *AlgebraicFunction {
			d := e.lin(1, -2)
			return e.x.Mul(e.y).Mul(mustInv(t, d.Mul(d)))
		}, func(x, y complex128) complex128 { return x * y / ((x - 2) * (x - 2)) }},
		{"1/(y+x+1)", func(e conicElems) *AlgebraicFunction {
			return mustInv(t, e.y.Add(e.lin(1, 1)))
		}, func(x, y complex128) complex128 { return 1 / (y + x + 1) }},
		{"(x+y)/(x^2+1)", func(e conicElems) *AlgebraicFunction {
			denom := e.x.Mul(e.x).Add(e.cst(1))
			return e.x.Add(e.y).Mul(mustInv(t, denom))
		}, func(x, y complex128) complex128 { return (x + y) / (x*x + 1) }},
	}
}

// twistPointFreeConics: y^2 = 3-x^2, 2-3x^2, 5-x-x^2. None has a rational point (verified by
// TestGenusZeroConicWithoutRationalPointNeverClaimsNonElementary in the sibling test file, and
// re-checked here).
var twistPointFreeConics = [][3]int64{{3, 0, -1}, {2, 0, -3}, {5, -1, -1}}

func TestQuadraticTwistIntegratesPointFreeConics(t *testing.T) {
	for _, q := range twistPointFreeConics {
		c0, c1, c2 := q[0], q[1], q[2]
		if _, _, status := findRationalConicPoint(big.NewRat(c2, 1), big.NewRat(c1, 1), big.NewRat(c0, 1)); status != conicPointNone {
			t.Fatalf("y^2 = %d + %dx + %dx^2 has a rational point; test fixture assumption violated", c0, c1, c2)
		}
		for _, ic := range twistIntegrandCases(t) {
			t.Run(radicandName(c0, c1, c2)+"/"+ic.name, func(t *testing.T) {
				e, basis, D := conicFixture(t, c0, c1, c2)
				f := ic.build(e)

				res, ok := tryQuadraticTwistIntegration(f, basis, D, nil)
				if !ok {
					t.Fatalf("tryQuadraticTwistIntegration failed")
				}
				if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
					t.Fatalf("exact in-field derivative check rejected the twist result")
				}

				full, err := IntegrateWithField(f, basis, D, nil)
				if err != nil || full == nil || !full.IsElementary {
					t.Fatalf("IntegrateWithField did not return an elementary result: res=%v err=%v", full, err)
				}
				if !verifyIntegrationResultExactly(f, full, basis, D, nil) {
					t.Fatalf("exact in-field derivative check rejected the IntegrateWithField result")
				}

				assertTwistPrimitiveNumerically(t, res, e.ext, c0, c1, c2, ic.f)
				assertTwistConstantsAreResidues(t, res, f, e.ext, c0, c1, c2, ic.f)
			})
		}
	}
}

func radicandName(c0, c1, c2 int64) string {
	return bigRatString(c0) + "+" + bigRatString(c1) + "x+" + bigRatString(c2) + "x2"
}

func bigRatString(v int64) string {
	return big.NewRat(v, 1).RatString()
}

// A conic WITH a rational point still works through the twist: the construction does not depend
// on point-freeness, only on picking a twist point where Q is a non-square.
func TestQuadraticTwistWorksOnConicWithRationalPoint(t *testing.T) {
	e, basis, D := conicFixture(t, 2, 0, -1) // y^2 = 2-x^2, rational point (1,1)
	if _, _, status := findRationalConicPoint(big.NewRat(-1, 1), big.NewRat(0, 1), big.NewRat(2, 1)); status != conicPointFound {
		t.Fatalf("y^2 = 2-x^2 was expected to have a rational point")
	}
	d := e.lin(1, 2)
	f := e.y.Mul(mustInv(t, d.Mul(d)))
	res, ok := tryQuadraticTwistIntegration(f, basis, D, nil)
	if !ok {
		t.Fatalf("tryQuadraticTwistIntegration failed on a conic with a rational point")
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
		t.Fatalf("exact in-field derivative check rejected the twist result")
	}
	assertTwistPrimitiveNumerically(t, res, e.ext, 2, 0, -1, func(x, y complex128) complex128 {
		return y / ((x + 2) * (x + 2))
	})
}

// The exact verifier gating every twist result must reject corrupted results, exactly as it does
// for the rational-point pullback (TestGenusZeroConicVerificationRejectsCorruptedResults).
func TestQuadraticTwistVerificationRejectsCorruptedResults(t *testing.T) {
	e, basis, D := conicFixture(t, 3, 0, -1) // y^2 = 3-x^2, no rational point
	d := e.lin(1, 2)
	f := e.y.Mul(mustInv(t, d.Mul(d)))
	res, ok := tryQuadraticTwistIntegration(f, basis, D, nil)
	if !ok {
		t.Fatalf("tryQuadraticTwistIntegration failed")
	}
	if !verifyIntegrationResultExactly(f, res, basis, D, nil) {
		t.Fatalf("correct result rejected")
	}
	if len(res.LogTerms) == 0 {
		t.Fatalf("expected at least one log term")
	}

	dropped := *res
	dropped.LogTerms = res.LogTerms[1:]
	scaled := *res
	scaled.RationalPart = res.RationalPart.Scale(polynomial.NewRationalConst(big.NewRat(11, 10)))
	for name, bad := range map[string]*IntegrationResult{"dropped log term": &dropped, "scaled rational part": &scaled} {
		if verifyIntegrationResultExactly(f, bad, basis, D, nil) {
			t.Fatalf("%s accepted", name)
		}
	}
	if verifyIntegrationResultExactly(f.Scale(polynomial.NewRationalConst(big.NewRat(2, 1))), res, basis, D, nil) {
		t.Fatalf("result accepted against 2f")
	}
}

// ---------------------------------------------------------------------------------------------
// Numeric verification: a general complex root finder (Durand-Kerner), an independent evaluator
// of a twist result, and a residue computation by numeric contour integration.
// ---------------------------------------------------------------------------------------------

// durandKerner returns the roots of the polynomial with ascending coefficients coeffsAsc
// (coeffsAsc[k] is the coefficient of z^k). It is a general-degree solver: the twist's CoeffPoly
// values can have degree above 2, unlike the quadratic RootSums the sibling test file's
// conicQuadraticRoots handles.
func durandKerner(coeffsAsc []complex128, iters int) []complex128 {
	n := len(coeffsAsc) - 1
	for n > 0 && coeffsAsc[n] == 0 {
		n--
	}
	if n <= 0 {
		return nil
	}
	lead := coeffsAsc[n]
	monic := make([]complex128, n+1)
	for i := range monic {
		monic[i] = coeffsAsc[i] / lead
	}
	evalMonic := func(z complex128) complex128 {
		var result complex128
		for i := n; i >= 0; i-- {
			result = result*z + monic[i]
		}
		return result
	}
	roots := make([]complex128, n)
	base := complex(0.4, 0.9)
	cur := complex(1.0, 0)
	for i := 0; i < n; i++ {
		roots[i] = cur
		cur *= base
	}
	for it := 0; it < iters; it++ {
		maxDelta := 0.0
		next := make([]complex128, n)
		for i := 0; i < n; i++ {
			denom := complex128(1)
			for j := 0; j < n; j++ {
				if j != i {
					denom *= roots[i] - roots[j]
				}
			}
			delta := evalMonic(roots[i]) / denom
			next[i] = roots[i] - delta
			if ad := cmplx.Abs(delta); ad > maxDelta {
				maxDelta = ad
			}
		}
		roots = next
		if maxDelta < 1e-15 {
			break
		}
	}
	return roots
}

// twistCoeffPolyRoots extracts the (rational, x/y-free) coefficients of a RootSum CoeffPoly in
// ascending order and finds its complex roots.
func twistCoeffPolyRoots(p *polynomial.PolyOverField) []complex128 {
	deg := p.Degree()
	if deg < 1 {
		return nil
	}
	coeffs := make([]complex128, deg+1)
	if p.Const != nil {
		coeffs[0] = conicEvalRF(p.Const, nil)
	}
	for term := p.Head; term != nil; term = term.Next {
		coeffs[term.Exp] = conicEvalRF(term.Coeff, nil)
	}
	return durandKerner(coeffs, 300)
}

// twistEvalResult evaluates RationalPart + sum of LogTerms/ArctanTerms of an IntegrationResult
// produced by the twist construction, at a complex point (x, y=yAt(x)), honoring RootCoeffPoly
// and using a general root finder for CoeffPoly (unlike conicQuadraticRoots, which only handles
// degree <= 2).
func twistEvalResult(res *IntegrationResult, x, y complex128) complex128 {
	env := map[string]complex128{"x": x, "y": y}
	s := conicEvalPOF(res.RationalPart.Rep, env)
	for _, lt := range res.LogTerms {
		if lt.CoeffPoly == nil {
			s += conicEvalRF(lt.Coeff, env) * cmplx.Log(conicEvalPOF(lt.Argument.Rep, env))
			continue
		}
		zVar := lt.CoeffPoly.Var
		for _, th := range twistCoeffPolyRoots(lt.CoeffPoly) {
			ez := map[string]complex128{"x": x, "y": y, zVar: th}
			c := th
			if lt.RootCoeffPoly != nil {
				c = conicEvalPOF(lt.RootCoeffPoly, ez)
			}
			s += c * cmplx.Log(conicEvalPOF(lt.Argument.Rep, ez))
		}
	}
	for _, at := range res.ArctanTerms {
		s += conicEvalRF(at.Coeff, env) * cmplx.Atan(conicEvalRF(at.Arg, env))
	}
	return s
}

// assertTwistPrimitiveNumerically checks a central difference of twistEvalResult against the
// integrand at several complex points off the real axis (matching the sibling file's
// assertConicPrimitiveNumerically points and tolerance).
func assertTwistPrimitiveNumerically(t *testing.T, res *IntegrationResult, ext *AlgebraicExtension,
	c0, c1, c2 int64, f func(x, y complex128) complex128) {
	t.Helper()
	yAt := func(x complex128) complex128 {
		return cmplx.Sqrt(complex(float64(c0), 0) + complex(float64(c1), 0)*x + complex(float64(c2), 0)*x*x)
	}
	F := func(x complex128) complex128 { return twistEvalResult(res, x, yAt(x)) }
	for _, x := range []complex128{complex(0.3, 0.2), complex(-0.2, 0.15), complex(0.1, -0.25), complex(-0.35, -0.1), complex(1.7, 0.3)} {
		h := complex(1e-6, 0)
		got := (F(x+h) - F(x-h)) / (2 * h)
		want := f(x, yAt(x))
		if rel := cmplx.Abs(got-want) / cmplx.Abs(want); rel > 1e-6 {
			t.Fatalf("x=%v: d/dx(result) = %v, integrand = %v (rel %.2e)", x, got, want, rel)
		}
	}
}

// ---------------------------------------------------------------------------------------------
// Residue computation by numeric contour integration, and the "no invented constants" check.
// ---------------------------------------------------------------------------------------------

// contourIntegral integrates f(x,y(x)) dx along the circle |x-center| = radius, continuing
// y = sqrt(Q(x)) by branch closeness to the previous sample (starting on the branch startSign *
// sqrt(Q(x(0)))), for as many turns (up to 2) as it takes for y to return to its starting value.
//
// dx is computed from the EXACT tangent i*(x-center)*dtheta rather than the secant between
// consecutive samples: for a periodic analytic integrand, quadrature with equally spaced nodes
// and the analytic weight converges geometrically (the classical "periodic trapezoidal rule"
// result), but replacing the weight with a raw secant breaks that -- it agrees with the tangent
// only to O(dtheta^2) pointwise, and summed over O(n) nodes that degrades the whole contour
// integral to plain O(1/n) accuracy, nowhere near the 1e-6 a residue match needs at reasonable n.
func contourIntegral(f func(x, y complex128) complex128, Q func(x complex128) complex128,
	center complex128, radius float64, startSign float64, n int) complex128 {
	var total complex128
	var yPrev, yStart complex128
	dtheta := 2 * math.Pi / float64(n)
	maxSteps := 2 * n
	for i := 0; i <= maxSteps; i++ {
		theta := float64(i) * dtheta
		x0 := center + complex(radius*math.Cos(theta), radius*math.Sin(theta))
		yc := cmplx.Sqrt(Q(x0))
		var y0 complex128
		if i == 0 {
			y0 = complex(startSign, 0) * yc
			yStart = y0
		} else {
			yp, yn := yc, -yc
			if cmplx.Abs(yp-yPrev) <= cmplx.Abs(yn-yPrev) {
				y0 = yp
			} else {
				y0 = yn
			}
			if i%n == 0 {
				if cmplx.Abs(y0-yStart) < 1e-6*(1+cmplx.Abs(yStart)) {
					break
				}
			}
		}
		if i == maxSteps {
			break
		}
		dx := complex(0, 1) * (x0 - center) * complex(dtheta, 0)
		total += f(x0, y0) * dx
		yPrev = y0
	}
	return total
}

// twistResidues returns every residue of f dx at the finite poles of A and B (the rational and y
// coefficient of f, exactly as tryQuadraticTwistIntegration extracts them) and at x = infinity,
// one per branch. Each finite pole and infinity contribute up to two residues (one per sheet of
// y = sqrt(Q(x)) over that point).
// twistResiduePair is the two residues of f dx at the two places lying over one base point of
// the x-line (a finite pole of A or B, or x = infinity): res(P_+) from continuing y on the
// +sqrt(Q) branch, res(P_-) from -sqrt(Q). Trager's A/B split of f = A(x) + B(x)*y makes the pair
// arithmetic below exact: A is the even part under y -> -y and B*y the odd part, so summing the
// residue formula res(f,P) = res(A,x1) +/- res(B*y,P) over the two branches gives
//
//	res(A,x1)      = (plus + minus) / 2   (a half-SUM -- Trager Ch.5, "residues of A dx ... are
//	                                        half-sums of residues of f dx at the two places")
//	res(B*y,P_+)   = (plus - minus) / 2   (a half-DIFFERENCE: B*y is the part that actually
//	                                        flips sign between the two places)
//
// which is exactly the pair of invariants assertTwistConstantsAreResidues checks the twist
// construction's A-part and B-part coefficients against.
type twistResiduePair struct{ plus, minus complex128 }

func twistResidues(t *testing.T, f *AlgebraicFunction, ext *AlgebraicExtension, c0, c1, c2 int64,
	feval func(x, y complex128) complex128) []twistResiduePair {
	t.Helper()
	Q := func(x complex128) complex128 {
		return complex(float64(c0), 0) + complex(float64(c1), 0)*x + complex(float64(c2), 0)*x*x
	}
	A := f.Rep.Const
	if A == nil {
		A = polynomial.NewRationalZero()
	}
	B := polynomial.NewRationalZero()
	for term := f.Rep.Head; term != nil; term = term.Next {
		if term.Exp == 1 {
			B = term.Coeff
		}
	}

	var poles []complex128
	for _, den := range []*polynomial.PolyMV{A.Den, B.Den} {
		coeffs := polyMVCoeffsAscendingComplex(den, ext.BaseVar)
		for _, r := range durandKerner(coeffs, 300) {
			poles = append(poles, r)
		}
	}
	// Deduplicate.
	var uniquePoles []complex128
	for _, p := range poles {
		dup := false
		for _, q := range uniquePoles {
			if cmplx.Abs(p-q) < 1e-6 {
				dup = true
				break
			}
		}
		if !dup {
			uniquePoles = append(uniquePoles, p)
		}
	}
	// Branch points (roots of Q) stay out of the pole/singularity list used only for radius
	// selection below; they matter as OTHER singularities to steer clear of.
	var branchPoints []complex128
	if c2 != 0 {
		disc := complex(float64(c1*c1-4*c2*c0), 0)
		sq := cmplx.Sqrt(disc)
		branchPoints = append(branchPoints,
			(-complex(float64(c1), 0)+sq)/complex(float64(2*c2), 0),
			(-complex(float64(c1), 0)-sq)/complex(float64(2*c2), 0))
	} else if c1 != 0 {
		branchPoints = append(branchPoints, -complex(float64(c0), 0)/complex(float64(c1), 0))
	}

	var singularities []complex128
	singularities = append(singularities, uniquePoles...)
	singularities = append(singularities, branchPoints...)

	radiusFor := func(center complex128) float64 {
		r := 0.5
		for _, s := range singularities {
			if cmplx.Abs(s-center) < 1e-9 {
				continue
			}
			if d := cmplx.Abs(s-center) * 0.35; d < r {
				r = d
			}
		}
		// No floor override: a nearby branch point or second pole (e.g. a finite pole that
		// happens to sit close to, but not exactly on, a root of Q) can force a genuinely tiny
		// safe radius, and complex128 contour integration is accurate at any radius that keeps
		// the circle clear of other singularities -- clamping it back up here once caused a
		// circle to pass closer to a branch point than the branch point itself was to the pole,
		// corrupting that residue by a large factor.
		if r < 1e-6 {
			r = 1e-6
		}
		return r
	}

	const n = 4000
	var out []twistResiduePair
	for _, pole := range uniquePoles {
		r := radiusFor(pole)
		plus := contourIntegral(feval, Q, pole, r, 1, n) / complex(0, 2*math.Pi)
		minus := contourIntegral(feval, Q, pole, r, -1, n) / complex(0, 2*math.Pi)
		out = append(out, twistResiduePair{plus: plus, minus: minus})
	}

	// Residue at infinity: a large circle enclosing every finite pole and branch point.
	R := 3.0
	for _, s := range singularities {
		if a := cmplx.Abs(s) * 2.5; a > R {
			R = a
		}
	}
	plusInf := -contourIntegral(feval, Q, 0, R, 1, n) / complex(0, 2*math.Pi)
	minusInf := -contourIntegral(feval, Q, 0, R, -1, n) / complex(0, 2*math.Pi)
	out = append(out, twistResiduePair{plus: plusInf, minus: minusInf})
	return out
}

func polyMVCoeffsAscendingComplex(p *polynomial.PolyMV, varName string) []complex128 {
	if p == nil || p.IsZero() {
		return []complex128{1} // no denominator dependence: treat as the nonzero constant 1
	}
	if p.Var == "" {
		return []complex128{conicEvalMV(p, nil)}
	}
	if p.Var != varName {
		return []complex128{conicEvalMV(p, nil)}
	}
	deg := p.Degree()
	out := make([]complex128, deg+1)
	if p.Const != nil {
		f, _ := p.Const.Float64()
		out[0] = complex(f, 0)
	}
	for term := p.Head; term != nil; term = term.Next {
		out[term.Exp] = conicEvalMV(term.Coeff, nil)
	}
	return out
}

// assertTwistConstantsAreResidues is "the answer's constants are no larger than the residues of
// f dx require": every log term's coefficients mention only x, y and the term's own RootSum
// variable (never an internal alpha symbol or any other stray variable), RootCoeffPoly is nil or
// theta/2, and every root theta of every CoeffPoly contributes a coefficient
// (RootCoeffPoly(theta), or theta itself when RootCoeffPoly is nil) that IS -- numerically,
// within 1e-6 -- a residue of f dx, computed independently by contour integration.
func assertTwistConstantsAreResidues(t *testing.T, res *IntegrationResult, f *AlgebraicFunction, ext *AlgebraicExtension,
	c0, c1, c2 int64, feval func(x, y complex128) complex128) {
	t.Helper()

	allowedBase := map[string]bool{ext.BaseVar: true, ext.ExtVar: true}
	for _, lt := range res.LogTerms {
		allowed := map[string]bool{ext.BaseVar: true, ext.ExtVar: true}
		if lt.CoeffPoly != nil {
			allowed[lt.CoeffPoly.Var] = true
			if !polyOverFieldVarsSubset(lt.CoeffPoly, map[string]bool{lt.CoeffPoly.Var: true}) {
				t.Fatalf("CoeffPoly mentions a variable other than its own RootSum variable: %v", lt.CoeffPoly)
			}
		}
		if lt.Argument == nil || lt.Argument.Rep == nil {
			t.Fatalf("log term has no argument")
		}
		if !polyOverFieldVarsSubset(lt.Argument.Rep, allowed) {
			t.Fatalf("log argument mentions a variable outside {%v}: %v", allowed, lt.Argument.Rep)
		}
		if lt.RootCoeffPoly != nil {
			if !isHalfThetaShape(lt.RootCoeffPoly) {
				t.Fatalf("RootCoeffPoly is neither nil nor theta/2: %v", lt.RootCoeffPoly)
			}
		}
		if lt.CoeffPoly == nil && lt.Coeff != nil {
			if !polyMVVarsSubset(lt.Coeff.Num, allowedBase) || !polyMVVarsSubset(lt.Coeff.Den, allowedBase) {
				t.Fatalf("bare coefficient mentions an unexpected variable: %v", lt.Coeff)
			}
		}
	}

	pairs := twistResidues(t, f, ext, c0, c1, c2, feval)

	// matchesSum/matchesDiff check v against, respectively, the half-SUM (plus+minus)/2 and the
	// half-DIFFERENCE +/-(plus-minus)/2 of every residue pair found -- see the twistResiduePair
	// doc comment for why the A-part and the B-part of f = A(x)+B(x)y need different halves.
	matchesSum := func(v complex128) bool {
		for _, p := range pairs {
			if cmplx.Abs(v-(p.plus+p.minus)/2) < 1e-6 {
				return true
			}
		}
		return false
	}
	matchesDiff := func(v complex128) bool {
		for _, p := range pairs {
			d := (p.plus - p.minus) / 2
			if cmplx.Abs(v-d) < 1e-6 || cmplx.Abs(v+d) < 1e-6 {
				return true
			}
		}
		return false
	}

	for _, lt := range res.LogTerms {
		if lt.CoeffPoly == nil {
			// Bare A-part term: Coeff is a rational residue of A dx, a half-sum of residues of
			// f dx at the two places over that pole (Trager Ch.5; see the file doc comment).
			if lt.Coeff == nil {
				continue
			}
			c := conicEvalRF(lt.Coeff, nil)
			if cmplx.Abs(c) < 1e-9 {
				continue
			}
			if !matchesSum(c) {
				t.Fatalf("bare coefficient %v is not a half-sum of a residue pair of f dx; pairs found: %v", c, pairs)
			}
			continue
		}
		for _, th := range twistCoeffPolyRoots(lt.CoeffPoly) {
			if cmplx.Abs(th) < 1e-9 {
				continue // zero root: nothing required of it
			}
			if lt.RootCoeffPoly == nil {
				// A-part algebraic term (mapConicPlaneLogParts, Trager-normalized c(z)=z):
				// same half-sum relationship as the bare-coefficient case above.
				if !matchesSum(th) {
					t.Fatalf("root theta=%v of A-part CoeffPoly is not a half-sum of a residue pair of f dx; pairs found: %v", th, pairs)
				}
				continue
			}
			// B-part descended term (twistSymmetricLogTerm/twistAsymmetricLogTerm): theta is a
			// half-DIFFERENCE, the part of the residue pair that B*y itself (the part of f that
			// actually flips sign between the two places) contributes.
			if !matchesDiff(th) {
				t.Fatalf("root theta=%v of B-part CoeffPoly is not a half-difference of a residue pair of f dx; pairs found: %v", th, pairs)
			}
		}
	}
}

func polyMVVarsSubset(p *polynomial.PolyMV, allowed map[string]bool) bool {
	if p == nil || p.IsZero() {
		return true
	}
	if p.Var != "" && !allowed[p.Var] {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !polyMVVarsSubset(t.Coeff, allowed) {
			return false
		}
	}
	return true
}

func rationalFuncVarsSubset(r *polynomial.RationalFunc, allowed map[string]bool) bool {
	if r == nil {
		return true
	}
	return polyMVVarsSubset(r.Num, allowed) && polyMVVarsSubset(r.Den, allowed)
}

func polyOverFieldVarsSubset(p *polynomial.PolyOverField, allowed map[string]bool) bool {
	if p == nil {
		return true
	}
	if p.Var != "" && !allowed[p.Var] {
		return false
	}
	if !rationalFuncVarsSubset(p.Const, allowed) {
		return false
	}
	for t := p.Head; t != nil; t = t.Next {
		if !rationalFuncVarsSubset(t.Coeff, allowed) {
			return false
		}
	}
	return true
}

// isHalfThetaShape reports whether p is exactly theta/2 for its own variable: degree 1, no
// constant term, leading coefficient 1/2.
func isHalfThetaShape(p *polynomial.PolyOverField) bool {
	if p == nil || p.Degree() != 1 {
		return false
	}
	if p.Const != nil && !p.Const.IsZero() {
		return false
	}
	if p.Head == nil || p.Head.Next != nil || p.Head.Exp != 1 {
		return false
	}
	half := polynomial.NewRationalConst(big.NewRat(1, 2))
	return p.Head.Coeff != nil && p.Head.Coeff.Sub(half).Simplify().IsZero()
}
