package polynomial

// Answers that are wrong by little (Ferratica-06h36).
//
// The builder adjoins roots of its own choice: cbrt(-1) becomes -1, although its principal value is (1+i*sqrt(3))/2
// (Corless-Jeffrey 1996, p.28), and cbrt(x^3) becomes x, which is right for x > 0 only. The refuter finds the wrong
// answers that follow, but its float64 screen passes a disagreement below 1e-6 of the integrand, and its 256-bit arbiter
// one below 1e-2. So x^2/2 was returned as verified for x + (cbrt(-1)+1)/1000 and for x + (cbrt(x^3)-x)/1000: the part
// that was lost is small.
//
// 1e-2 is the size of what an evaluation with values lifted from float64, or with terms of 1e19 that cancel, can get
// wrong. Most answers have neither. There both sides are known to nearly 256 bits. So where the refuter has found
// nothing, both sides are compared at 256 bits at a few points, and a difference above smallDifferenceTol is a refutation
// when it keeps its value under the roundings (smallDifferenceStableExp) and with other lifted values (liftsMatter). The
// tests of the arbiter ask less. isRoundingNoise accepts a difference that jumps, which is the quotient by a divisor that
// is 0 up to rounding, and rsLiftErrBound is right for a comparison to 1e-2, but arctan of 1e-18 is lifted to 0, and
// Ei(1,z) with an error of 1e-12. The difference is confirmed at a second point beside the first, because a cut may lie at
// one.
//
// An integrand with a root of a repeated factor is compared at more points first (radicand_kink_refuter.go).
//
// The points are on both sides of 0 on the real line, where cuts are read from above, and off it, unless the answer is one
// for real x only. Agreement certifies nothing.

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

const (
	// smallDifferenceTol is the least relative difference that counts. The evaluator works with 1e-77.
	smallDifferenceTol = 1e-35
	// smallDifferenceStableExp: the roundings, and the shift of the lifted values, move a difference that counts by at
	// most 2^-10 of it.
	smallDifferenceStableExp = -10
	// smallDifferenceLiftShift is the error allowed to a lifted value, absolute and relative. Values of Ei have errors of
	// 1e-12.
	smallDifferenceLiftShift = 1e-6
	// smallDifferenceWork bounds the comparison of one answer, in nodes evaluated. A call of a function of several
	// arguments (polylog, Hypergeometric2F1, GammaInc), which is computed by a series, counts as smallDifferenceSeries
	// nodes. One point is always compared, unless the two sides together have more than smallDifferenceNodes nodes.
	// CLAUDE.md section 7: a work cap, never a clock; the correct version compares every answer at every point.
	smallDifferenceWork   = 5000
	smallDifferenceSeries = 2000
	smallDifferenceNodes  = 6000
	// smallDifferenceNeighbour is the distance of the second point from the first.
	smallDifferenceNeighbour = 1.0 / 1024
)

// smallDifferencePoints are the points compared, the most telling first: a part that vanishes for x > 0 only, one that
// vanishes for real x only. Points on the real line are read in the evaluator's real-axis mode.
var smallDifferencePoints = []complex128{-1.741, 0.671, complex(1.1, 3.0), -0.341, 2.323, complex(-1.7, 0.1), complex(0.35, -0.1)}

// smallDifferenceSearch is the comparison of one answer. blocks are the root sums that the answer refers to.
type smallDifferenceSearch struct {
	answer, integrand ast.Expr
	blocks            []numericRootSumBlock
	variable          string
	names             []string
	realOnly          bool // an answer for real x only: a side calls abs or sign, or the answer holds sqrt(f^2*R)/f
}

// refutedBySmallDifference looks for a point where the derivative of the answer differs from the integrand by more than
// the 256-bit evaluation can be wrong, for real parameters of either sign.
func refutedBySmallDifference(aAST, iAST ast.Expr, variable string, hint []string) preExactRefuterReport {
	return smallDifferenceSearch{answer: aAST, integrand: iAST, variable: variable, names: preExactRefuterParams(aAST, iAST, variable, hint)}.run()
}

// refutedBySmallDifferenceOnRealLine is refutedBySmallDifference for an answer that is one for real x only.
func refutedBySmallDifferenceOnRealLine(aAST, iAST ast.Expr, variable string, hint []string) preExactRefuterReport {
	return smallDifferenceSearch{answer: aAST, integrand: iAST, variable: variable, names: preExactRefuterParams(aAST, iAST, variable, hint), realOnly: true}.run()
}

// rootSumRefutedBySmallDifference is refutedBySmallDifference for an answer with root sums. A sum over the roots of a
// polynomial that holds the variable is not compared.
func rootSumRefutedBySmallDifference(expr, formatted, variable string) preExactRefuterReport {
	iAST := mustParseOrNil(expr)
	template, blocks, err := rsBuildEnvExpr(formatted)
	if iAST == nil || err != nil || len(blocks) == 0 || rsBlocksMentionVariable(blocks, variable) {
		return preExactRefuterReport{}
	}
	parts := []ast.Expr{iAST, template}
	bound := map[string]bool{}
	for _, b := range blocks {
		parts = append(parts, b.rootPoly, b.coeff, b.arg)
		bound[b.zVar] = true
	}
	var names []string
	for _, name := range radicalTransportParams(variable, parts...) {
		if !bound[name] {
			names = append(names, name)
		}
	}
	return smallDifferenceSearch{answer: template, integrand: iAST, blocks: blocks, variable: variable, names: names}.run()
}

func (s smallDifferenceSearch) run() preExactRefuterReport {
	nodes, series := astNodeCount(s.answer)+astNodeCount(s.integrand), callsWithSeveralArguments(s.answer)+callsWithSeveralArguments(s.integrand)
	realOnly := s.realOnly || exprHasRealVariableSemantics(s.answer) || exprHasRealVariableSemantics(s.integrand)
	bindings := radicalTransportBindings(s.names)
	roots := make([][]rsBlockRoots, len(bindings))
	for i, binding := range bindings {
		var ok bool
		if roots[i], ok = rsRecoverBindingRoots(s.blocks, binding, s.variable); !ok {
			return preExactRefuterReport{}
		}
	}
	for i, binding := range bindings {
		if x, rel, wrong := s.refutedBetweenRadicandZeros(binding, roots[i]); wrong {
			return preExactRefuterReport{refuted: true, detail: s.witness(complex(x, 0), rel, binding)}
		}
	}
	for k, b := range s.blocks {
		nodes += len(roots[0][k].r256) * (astNodeCount(b.coeff) + astNodeCount(b.arg))
	}
	if nodes > smallDifferenceNodes {
		return preExactRefuterReport{}
	}
	work, perPoint := 0, nodes+smallDifferenceSeries*series
	for _, x := range smallDifferencePoints {
		if realOnly && imag(x) != 0 {
			continue
		}
		for i, binding := range bindings {
			if work >= smallDifferenceWork {
				return preExactRefuterReport{}
			}
			work += perPoint
			if rel, differs := s.differsNear(x, binding, roots[i]); differs {
				return preExactRefuterReport{refuted: true, detail: s.witness(x, rel, binding)}
			}
		}
	}
	return preExactRefuterReport{}
}

// differsNear reports whether both sides differ at x and at the point beside it, and by how much at x.
func (s smallDifferenceSearch) differsNear(x complex128, binding map[string]complex128, roots []rsBlockRoots) (rel float64, differs bool) {
	for i, at := range []complex128{x, x + smallDifferenceNeighbour} {
		sample, ok := s.at(at, binding, roots)
		if !ok {
			return 0, false
		}
		here, differs := sample.differs()
		if !differs {
			return 0, false
		}
		if i == 0 {
			rel = here
		}
	}
	return rel, true
}

func (s smallDifferenceSearch) witness(x complex128, rel float64, binding map[string]complex128) string {
	if imag(x) == 0 {
		return realLineWitness(s.variable, real(x), rel, binding, s.names)
	}
	return fmt.Sprintf("principal-branch complex AD: |D(answer) - integrand|/|integrand| = %.3g at %s = %s%s (confirmed at 256 bits)",
		rel, s.variable, formatComplexFloat(x, 4), formatPreExactBinding(binding, s.names))
}

func callsWithSeveralArguments(e ast.Expr) int {
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return callsWithSeveralArguments(n.Expr)
	case *ast.BinaryExpr:
		return callsWithSeveralArguments(n.Left) + callsWithSeveralArguments(n.Right)
	case *ast.CallExpr:
		calls := 0
		if len(n.Args) > 1 {
			calls = 1
		}
		for _, a := range n.Args {
			calls += callsWithSeveralArguments(a)
		}
		return calls
	}
	return 0
}

// at is the comparison at x. On the real line a part of a number is dropped as rounding noise only when it is
// realLineFineNoise of the number, and abs(u) is u or -u (signsAt). ok is false where such a u has no known sign.
func (s smallDifferenceSearch) at(x complex128, binding map[string]complex128, roots []rsBlockRoots) (_ preExactBigSample, ok bool) {
	sample := preExactBigSample{
		answer: s.answer, integrand: s.integrand, blocks: s.blocks, roots: roots,
		variable: s.variable, binding: binding, x: x, memo: newBigKernelMemo(),
	}
	if imag(x) != 0 {
		return sample, true
	}
	sample.realAxis, sample.axisNoise = true, realLineFineNoise
	if sample.answer, ok = signsAt(s.answer, s.variable, binding, real(x)); !ok {
		return sample, false
	}
	sample.integrand, ok = signsAt(s.integrand, s.variable, binding, real(x))
	return sample, ok
}

// valuesDifferSlightly reports whether f and g, which agree at float64, have different values at the real point x.
func valuesDifferSlightly(f, g ast.Expr, variable string, binding map[string]complex128, x float64) bool {
	if astNodeCount(f)+astNodeCount(g) > smallDifferenceNodes {
		return false
	}
	sample, ok := smallDifferenceSearch{answer: f, integrand: g, variable: variable}.at(complex(x, 0), binding, nil)
	if !ok {
		return false
	}
	sample.ofValues = true
	_, differs := sample.differs()
	return differs
}

// differs evaluates the sample and reports whether both sides differ by more than the evaluation can be wrong, and by
// how much.
func (s *preExactBigSample) differs() (rel float64, differs bool) {
	if !s.evaluate() {
		return 0, false
	}
	rel, ok := s.rel()
	if !ok || rel <= smallDifferenceTol || s.roundingsMatter() || s.liftsMatter() {
		return 0, false
	}
	return rel, true
}

// roundingsMatter reports whether the roundings of the evaluator, or the errors of the roots, move the difference.
func (s preExactBigSample) roundingsMatter() bool {
	s.roots = perturbedRoots(s.roots)
	moved, ok := s.roundingMovement(rsRoundErrBoundExp)
	return !ok || !s.isStableUnder(moved)
}

// perturbedRoots moves every root by the error that rsRecoverRoots allows it.
func perturbedRoots(blocks []rsBlockRoots) []rsBlockRoots {
	out := make([]rsBlockRoots, len(blocks))
	for i, b := range blocks {
		moved := make([]rsBigComplex, len(b.r256))
		for k, root := range b.r256 {
			by := rsBFloat().SetFloat64(rsRoundWeight(k))
			moved[k] = rsBigAdd(root, rsBigScale(root, by.SetMantExp(by, -rsRootResidualBits)))
		}
		out[i] = rsBlockRoots{r64: b.r64, r256: moved}
	}
	return out
}

// liftsMatter reports whether errors in the values lifted from float64 move the difference. In most answers it holds no
// such value: the derivative of c*erf(u) has none of erf.
func (s preExactBigSample) liftsMatter() bool {
	shifted, _, ok := s.perturbed(func(env *rsBigEnv) { env.liftShift = smallDifferenceLiftShift })
	return !ok || !s.isStableUnder(rsBigAbs(rsBigSub(shifted, s.diff)))
}

// isStableUnder reports whether a movement of the difference is at most 2^smallDifferenceStableExp of it.
func (s preExactBigSample) isStableUnder(moved *big.Float) bool {
	size := rsBigAbs(s.diff)
	return moved.Cmp(size.SetMantExp(size, smallDifferenceStableExp)) <= 0
}
