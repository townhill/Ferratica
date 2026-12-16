package polynomial

// Branch-free complex verification of a rendered root-sum antiderivative.
//
// WHY THE EXISTING GATE WAS NOT ENOUGH. verifyAntiderivativeNumericVerdict evaluated a root sum via
// evalOneRootSumBlock, which accumulated math.Log(cmplx.Abs(v)) -- the modulus only. For a real
// integrand whose orbit is a COMPLEX-CONJUGATE pair, dropping the argument discards precisely the
// arctangent half of the primitive, so d/dx of what it evaluated was not the integrand and a CORRECT
// answer was reported as a failure (it now keeps the phase of conjugate pairs,
// rootSumRealBranchValue, but samples the real line only). That is what it did to
//
//	Sigma_{z: q(z)=0} ((b1+c1*z)/q'(z))*log(x-z),
//
// which is Rothstein-Trager formula (8) verbatim (Bronstein Thm 2.4.1).
//
// HOW THIS AVOIDS THE PROBLEM. It never evaluates a logarithm. Differentiating the rendered form
// term by term,
//
//	d/dx Sigma_{z: P(z)=0} c(z)*log(v(x,z)) = Sigma_{z: P(z)=0} c(z) * v'(x,z)/v(x,z),
//
// and v is a polynomial in x, so v' is obtained by a central difference of a smooth function with
// no branch cut anywhere. The rational part is differentiated the same way. The result is compared
// against the integrand at real sample points with the symbolic parameters bound to rationals.
//
// The orbit itself is obtained with the existing machinery: the root polynomial's coefficients are
// interpolated on a circle and solved with rootSumRootsComplex, so the roots are exact to numeric
// precision and complex orbits are handled natively.

import (
	"fmt"
	"math"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// preparedRootSumAnswer holds everything that depends only on the answer and the parameter
// bindings, so it is computed ONCE rather than per x sample: the Sigma extraction, the parse of the
// non-Sigma remainder, and each block's orbit with its coefficients. Re-deriving these inside the
// x loop meant re-running Durand-Kerner and the coefficient interpolation for every sample.
type preparedRootSumAnswer struct {
	plainAST ast.Expr // nil when the answer is entirely Sigma blocks
	blocks   []numericRootSumBlock
	roots    [][]complex128
	coeffs   [][]complex128
}

func prepareRootSumAnswer(answer string, binds map[string]float64) (*preparedRootSumAnswer, bool) {
	rest, blocks, err := extractNumericRootSums(answer)
	if err != nil {
		return nil, false
	}
	out := &preparedRootSumAnswer{blocks: blocks}
	plain := strings.ReplaceAll(rest, "%s", "(0)")
	if strings.TrimSpace(plain) != "" {
		ast0, errs := parser.Parse(plain)
		if len(errs) > 0 || ast0 == nil {
			return nil, false
		}
		out.plainAST = ast0
	}
	for _, b := range blocks {
		roots, cs, ok := rootSumOrbitComplex(b, binds)
		if !ok {
			return nil, false
		}
		out.roots = append(out.roots, roots)
		out.coeffs = append(out.coeffs, cs)
	}
	return out, true
}

func complexDerivativeOfPrepared(prep *preparedRootSumAnswer, binds map[string]float64,
	variable string, x, h float64) (complex128, bool) {

	env := func(xv float64) map[string]complex128 {
		e := map[string]complex128{}
		for k, v := range binds {
			e[strings.ToLower(k)] = complex(v, 0)
		}
		e[strings.ToLower(variable)] = complex(xv, 0)
		return e
	}

	total := complex128(0)

	// Rational (non-Sigma) part: central difference of a smooth rational function.
	if prep.plainAST != nil {
		vp, ok1 := evalComplexAST(prep.plainAST, env(x+h))
		vm, ok2 := evalComplexAST(prep.plainAST, env(x-h))
		if !ok1 || !ok2 {
			return 0, false
		}
		total += (vp - vm) / complex(2*h, 0)
	}

	for bi, b := range prep.blocks {
		roots, coeffAt := prep.roots[bi], prep.coeffs[bi]
		for i, z := range roots {
			e := env(x)
			e[strings.ToLower(b.zVar)] = z
			v, okv := evalComplexAST(b.arg, e)
			if !okv || cmplx.Abs(v) < 1e-12 {
				return 0, false
			}
			ep := env(x + h)
			ep[strings.ToLower(b.zVar)] = z
			em := env(x - h)
			em[strings.ToLower(b.zVar)] = z
			vp, ok1 := evalComplexAST(b.arg, ep)
			vm, ok2 := evalComplexAST(b.arg, em)
			if !ok1 || !ok2 {
				return 0, false
			}
			dv := (vp - vm) / complex(2*h, 0)
			total += coeffAt[i] * dv / v
		}
	}
	return total, true
}

// rootSumOrbitComplex returns the orbit of the block's root polynomial and the coefficient c(z)
// evaluated at each root.
func rootSumOrbitComplex(b numericRootSumBlock, binds map[string]float64) ([]complex128, []complex128, bool) {
	deg := rootSumDegreeIn(b.rootPoly, b.zVar)
	if deg < 1 || deg > 12 {
		return nil, nil, false
	}
	env := map[string]complex128{}
	for k, v := range binds {
		env[strings.ToLower(k)] = complex(v, 0)
	}
	n := deg + 1
	nodes := make([]complex128, n)
	vals := make([]complex128, n)
	for i := 0; i < n; i++ {
		th := 2 * math.Pi * float64(i) / float64(n)
		nodes[i] = complex(1.7*math.Cos(th), 1.7*math.Sin(th))
		env[strings.ToLower(b.zVar)] = nodes[i]
		v, ok := evalComplexAST(b.rootPoly, env)
		if !ok {
			return nil, nil, false
		}
		vals[i] = v
	}
	coeffs, ok := interpolateComplexCoeffs(nodes, vals)
	if !ok {
		return nil, nil, false
	}
	roots, ok := rootSumRootsComplex(coeffs)
	if !ok || len(roots) == 0 {
		return nil, nil, false
	}
	// Polish each root by Newton on the EXACT root polynomial (evaluated directly, value and
	// derivative by complex dual numbers), not on the float64-interpolated coefficients above:
	// with coefficients spread over many orders of magnitude, the interpolation alone costs ~1e-8,
	// which the 2e-8 derivative checks cannot absorb. Measured on the n=6,7 symbolic pullbacks of
	// TestRadicalRationalPullbackHigherRootIndex: 4e-8 with the interpolated roots, 1e-15 with
	// exact coefficients and polished roots, so the answers were right and only this evaluator was
	// short (Ferratica-vibh). A step that would move a root farther than a hair is refused,
	// so Newton can never slide one root onto another.
	lz := strings.ToLower(b.zVar)
	for k, z0 := range roots {
		z := z0
		for it := 0; it < 12; it++ {
			env[lz] = z
			pd, err := cdEval(b.rootPoly, lz, env)
			if err != nil || pd.d == 0 {
				break
			}
			step := pd.v / pd.d
			z -= step
			if cmplx.Abs(step) <= 1e-16*(1+cmplx.Abs(z)) {
				break
			}
		}
		if cmplx.Abs(z-z0) <= 1e-6*(1+cmplx.Abs(z0)) {
			roots[k] = z
		}
	}
	cs := make([]complex128, len(roots))
	for i, z := range roots {
		env[strings.ToLower(b.zVar)] = z
		c, ok := evalComplexAST(b.coeff, env)
		if !ok {
			return nil, nil, false
		}
		cs[i] = c
	}
	return roots, cs, true
}

// verifyRenderedAnswerComplex differentiates the rendered answer and compares it with the
// integrand at several sample points. It returns the worst relative error seen.
func verifyRenderedAnswerComplex(t *testing.T, integrand, answer, variable string,
	binds map[string]float64, xs []float64) (float64, bool) {
	t.Helper()
	iast, errs := parser.Parse(integrand)
	if len(errs) > 0 || iast == nil {
		return 0, false
	}
	prep, okPrep := prepareRootSumAnswer(answer, binds)
	if !okPrep {
		return 0, false
	}
	worst := 0.0
	checked := 0
	for _, x := range xs {
		e := map[string]complex128{}
		for k, v := range binds {
			e[strings.ToLower(k)] = complex(v, 0)
		}
		e[strings.ToLower(variable)] = complex(x, 0)
		want, ok := evalComplexAST(iast, e)
		if !ok {
			continue
		}
		got, ok := complexDerivativeOfPrepared(prep, binds, variable, x, 1e-5)
		if !ok {
			continue
		}
		den := cmplx.Abs(want)
		if den < 1e-9 {
			den = 1
		}
		rel := cmplx.Abs(got-want) / den
		if rel > worst {
			worst = rel
		}
		checked++
	}
	return worst, checked > 0
}

// TestRootSumComplexDerivativeSelfCheck pins the verifier itself on a closed form whose root sum is
// known: int 1/(1+x^2) dx = Sigma_{z: z^2+1=0} (1/(2*z))*log(x-z) = arctan(x). The orbit is the
// purely imaginary pair +-i, exactly the case the real-modulus gate cannot handle, and a
// deliberately corrupted coefficient must be REJECTED.
func TestRootSumComplexDerivativeSelfCheck(t *testing.T) {
	xs := []float64{-1.3, -0.4, 0.25, 0.9, 2.1}
	good := "Σ_{z: z^2 + 1 = 0} (1/(2*z))*log(x - z)"
	worst, ok := verifyRenderedAnswerComplex(t, "1/(1+x^2)", good, "x", map[string]float64{}, xs)
	if !ok {
		t.Fatal("verifier could not evaluate the known-good root sum")
	}
	if worst > 1e-6 {
		t.Fatalf("known-good root sum rejected: worst relative error %.3e", worst)
	}
	t.Logf("known-good arctan root sum verified, worst relative error %.3e", worst)

	bad := "Σ_{z: z^2 + 1 = 0} (1/(3*z))*log(x - z)"
	worstBad, ok := verifyRenderedAnswerComplex(t, "1/(1+x^2)", bad, "x", map[string]float64{}, xs)
	if !ok {
		t.Fatal("verifier could not evaluate the corrupted root sum")
	}
	if worstBad < 1e-3 {
		t.Fatalf("corrupted coefficient was NOT rejected: worst relative error %.3e", worstBad)
	}
	t.Logf("corrupted root sum correctly rejected, worst relative error %.3e", worstBad)
}

func mustVerifyRendered(t *testing.T, integrand, answer string, binds map[string]float64) {
	t.Helper()
	xs := []float64{-1.3, -0.4, 0.25, 0.9, 2.1}
	worst, ok := verifyRenderedAnswerComplex(t, integrand, answer, "x", binds, xs)
	if !ok {
		t.Fatalf("%s: rendered answer could not be evaluated for verification:\n  %s", integrand, answer)
	}
	if worst > 1e-6 {
		t.Fatalf("%s: derivative of the rendered answer disagrees with the integrand "+
			"(worst relative error %.3e):\n  %s", integrand, worst, answer)
	}
	t.Logf("%s: verified, worst relative error %.3e", integrand, worst)
}

var _ = fmt.Sprintf
