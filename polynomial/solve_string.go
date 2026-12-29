package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
)

var errSolveNotZeroDimensional = errors.New("solve: system is not zero-dimensional under lex elimination")

type solveRoot struct {
	rf      *RationalFunc
	display string
}

// SolveString solves a polynomial system over Q using lex Groebner elimination.
//
// Expected syntax:
//
//	solve([f1, f2, ...], [x1, x2, ...])
//
// It returns a deterministic list of solutions in assignment form.
func SolveString(polysListExpr, varsListExpr string) (string, error) {
	polyExprs, err := parseBracketCSVList(polysListExpr)
	if err != nil {
		return "", fmt.Errorf("solve: invalid polynomial list: %w", err)
	}
	vars, err := parseBracketCSVList(varsListExpr)
	if err != nil {
		return "", fmt.Errorf("solve: invalid variable list: %w", err)
	}
	for i := range vars {
		vars[i] = strings.TrimSpace(vars[i])
		if vars[i] == "" {
			return "", fmt.Errorf("solve: empty variable at index %d", i)
		}
		if !isStandaloneIdentifier(vars[i]) {
			return "", fmt.Errorf("solve: invalid variable %q", vars[i])
		}
	}
	if len(vars) == 0 {
		return "", fmt.Errorf("solve: variable list must be non-empty")
	}

	polys := make([]*PolyMV, 0, len(polyExprs))
	for _, expr := range polyExprs {
		expr = strings.TrimSpace(expr)
		if expr == "" {
			continue
		}
		p, err := parseStandalonePolyMV(expr, vars[0])
		if err != nil {
			return "", fmt.Errorf("solve: %w", err)
		}
		if p == nil || p.IsZero() {
			continue
		}
		polys = append(polys, p)
	}

	if len(polys) == 0 {
		return "", errSolveNotZeroDimensional
	}

	solutions, err := solveZeroDimensionalRecursive(polys, vars, map[string]*RationalFunc{}, map[string]string{})
	if err != nil {
		return "", err
	}
	return formatSolveSolutions(solutions, vars), nil
}

func solveZeroDimensionalRecursive(original []*PolyMV, vars []string, substitutions map[string]*RationalFunc, display map[string]string) ([]map[string]string, error) {
	if len(vars) == 0 {
		ok, err := solveVerifyOriginalSystem(original, substitutions)
		if err != nil {
			return nil, err
		}
		if !ok {
			return []map[string]string{}, nil
		}
		return []map[string]string{cloneStringMap(display)}, nil
	}

	currentPolys, err := solveApplySubstitutions(original, substitutions)
	if err != nil {
		return nil, err
	}
	if len(currentPolys) == 0 {
		return nil, errSolveNotZeroDimensional
	}

	order := MonomialOrder{Kind: MonomialOrderLex, Vars: vars}
	basis, err := ReducedGroebnerBasis(currentPolys, order)
	if err != nil {
		return nil, err
	}
	if len(basis) == 0 {
		return nil, errSolveNotZeroDimensional
	}
	if solveBasisHasNonZeroConstant(basis) {
		return []map[string]string{}, nil
	}

	targetVar := vars[len(vars)-1]
	eliminationPoly, err := solveSelectUnivariateEliminationPolynomial(basis, targetVar)
	if err != nil {
		return nil, err
	}
	if eliminationPoly == nil || eliminationPoly.IsZero() || eliminationPoly.Degree() <= 0 {
		return nil, errSolveNotZeroDimensional
	}

	roots, err := solveExtractRoots(eliminationPoly)
	if err != nil {
		return nil, err
	}
	if len(roots) == 0 {
		return []map[string]string{}, nil
	}

	nextVars := vars[:len(vars)-1]
	allSolutions := make([]map[string]string, 0)
	for _, root := range roots {
		nextDisplay := cloneStringMap(display)
		nextDisplay[targetVar] = root.display

		if root.rf == nil {
			if len(vars) == 1 {
				allSolutions = append(allSolutions, nextDisplay)
				continue
			}
			return nil, fmt.Errorf("solve: non-rational root branch for %s is not yet supported in multivariate solve", targetVar)
		}

		nextSubs := cloneSubstitutionMap(substitutions)
		nextSubs[targetVar] = root.rf.Simplify()
		branchSolutions, err := solveZeroDimensionalRecursive(original, nextVars, nextSubs, nextDisplay)
		if err != nil {
			return nil, err
		}
		allSolutions = append(allSolutions, branchSolutions...)
	}

	return dedupeSolveSolutions(allSolutions, vars), nil
}

func solveApplySubstitutions(polys []*PolyMV, substitutions map[string]*RationalFunc) ([]*PolyMV, error) {
	out := make([]*PolyMV, 0, len(polys))
	for _, p := range polys {
		if p == nil || p.IsZero() {
			continue
		}
		rf, err := substitutePolyMV(p, substitutions)
		if err != nil {
			return nil, err
		}
		if rf == nil {
			continue
		}
		rf = rf.Simplify()
		if rf.IsZero() {
			continue
		}
		if rf.Num != nil && !rf.Num.IsZero() {
			out = append(out, rf.Num)
		}
	}
	return out, nil
}

func solveBasisHasNonZeroConstant(basis []*PolyMV) bool {
	for _, g := range basis {
		if g == nil || g.IsZero() {
			continue
		}
		vars := collectAllVariablesPolyMV(g)
		if len(vars) == 0 {
			return true
		}
	}
	return false
}

func solveSelectUnivariateEliminationPolynomial(basis []*PolyMV, targetVar string) (*PolyOverField, error) {
	var best *PolyOverField
	for _, g := range basis {
		if g == nil || g.IsZero() {
			continue
		}
		if !solveDependsOnlyOnVar(g, targetVar) {
			continue
		}
		p, err := PolyMVToPolyOverFieldSafe(g, targetVar)
		if err != nil {
			return nil, err
		}
		p = normalizePolyOverFieldInput(p)
		if p == nil || p.IsZero() || p.Degree() <= 0 {
			continue
		}
		if best == nil || p.Degree() < best.Degree() || (p.Degree() == best.Degree() && p.String() < best.String()) {
			best = p
		}
	}
	if best == nil {
		return nil, errSolveNotZeroDimensional
	}
	return best, nil
}

func solveDependsOnlyOnVar(p *PolyMV, varName string) bool {
	vars := collectAllVariablesPolyMV(p)
	for v := range vars {
		if v != varName {
			return false
		}
	}
	return true
}

func solveExtractRoots(p *PolyOverField) ([]solveRoot, error) {
	p = normalizePolyOverFieldInput(p)
	if p == nil || p.IsZero() || p.Degree() <= 0 {
		return nil, nil
	}

	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, err
	}
	if len(factors) == 0 {
		factors = []*PolyOverField{p}
	}

	roots := make([]solveRoot, 0)
	seen := make(map[string]bool)
	for _, factor := range factors {
		factor = normalizePolyOverFieldInput(factor)
		if factor == nil || factor.IsZero() || factor.Degree() <= 0 {
			continue
		}

		if factor.Degree() == 1 {
			root := extractRootFromLinearFactor(factor)
			if root == nil {
				continue
			}
			root = root.Simplify()
			display := root.String()
			if rat, ok := rationalFuncAsRat(root); ok && rat != nil {
				display = rat.RatString()
				root = NewRationalConst(rat)
			}
			if !seen[display] {
				seen[display] = true
				roots = append(roots, solveRoot{rf: root, display: display})
			}
			continue
		}

		if texts, ok := threeRealCubicRoots(factor); ok {
			for _, text := range texts {
				if !seen[text] {
					seen[text] = true
					roots = append(roots, solveRoot{display: text})
				}
			}
			continue
		}

		exact := BuildExactRootExpressions(factor)
		if exact.Supported && len(exact.Roots) > 0 {
			for _, r := range exact.Roots {
				disp := strings.TrimSpace(r.Expr)
				if disp == "" || seen[disp] {
					continue
				}
				seen[disp] = true
				roots = append(roots, solveRoot{rf: nil, display: disp})
			}
			continue
		}

		coefficients, rational := ratCoefficientsOf(factor)
		for i := 0; i < factor.Degree(); i++ {
			disp := fmt.Sprintf("RootOf(%s, %d)", factor.String(), i)
			if rational {
				disp = rootNumberText(coefficients, i)
			}
			if seen[disp] {
				continue
			}
			seen[disp] = true
			roots = append(roots, solveRoot{rf: nil, display: disp})
		}
	}

	// Roots without radicals come last, in the order of their indices.
	sort.SliceStable(roots, func(i, j int) bool {
		a, b := roots[i].display, roots[j].display
		if x, y := strings.HasPrefix(a, "RootOf("), strings.HasPrefix(b, "RootOf("); x || y {
			return !x && y
		}
		return a < b
	})
	return roots, nil
}

// ratCoefficientsOf reads a polynomial with rational coefficients, the constant one first.
func ratCoefficientsOf(p *PolyOverField) ([]*big.Rat, bool) {
	coefficients, degree, ok, _ := monicConstantCoefficients(p)
	if !ok {
		return nil, false
	}
	out := make([]*big.Rat, degree+1)
	for i := range out {
		out[i] = coeffOrZero(coefficients, i)
	}
	out[degree] = big.NewRat(1, 1)
	return out, true
}

// threeRealCubicRoots writes the roots of an irreducible cubic with three real roots by cosines (threeRealCubicRoot). Cardano's formula
// needs cube roots of complex numbers for them.
func threeRealCubicRoots(p *PolyOverField) ([]string, bool) {
	coefficients, ok := ratCoefficientsOf(p)
	if !ok || len(coefficients) != 4 {
		return nil, false
	}
	out := make([]string, 3)
	for i := range out {
		if out[i], ok = threeRealCubicRoot(inequalityRoot{factor: coefficients, index: i}); !ok {
			return nil, false
		}
	}
	return out, true
}

func solveVerifyOriginalSystem(original []*PolyMV, substitutions map[string]*RationalFunc) (bool, error) {
	for _, p := range original {
		if p == nil || p.IsZero() {
			continue
		}
		rf, err := substitutePolyMV(p, substitutions)
		if err != nil {
			return false, err
		}
		if rf == nil {
			continue
		}
		rf = rf.Simplify()
		if rf.IsZero() {
			continue
		}
		if rf.Num != nil && !rf.Num.IsZero() {
			return false, nil
		}
	}
	return true, nil
}

func formatSolveSolutions(solutions []map[string]string, vars []string) string {
	if len(solutions) == 0 {
		return "[]"
	}

	solutions = dedupeSolveSolutions(solutions, vars)
	rendered := make([]string, 0, len(solutions))
	for _, sol := range solutions {
		parts := make([]string, 0, len(vars))
		for _, v := range vars {
			if val, ok := sol[v]; ok {
				parts = append(parts, v+" = "+val)
			}
		}
		rendered = append(rendered, "{"+strings.Join(parts, ", ")+"}")
	}
	sort.Strings(rendered)
	return "[" + strings.Join(rendered, ", ") + "]"
}

func dedupeSolveSolutions(in []map[string]string, vars []string) []map[string]string {
	if len(in) == 0 {
		return nil
	}
	seen := make(map[string]bool, len(in))
	out := make([]map[string]string, 0, len(in))
	for _, sol := range in {
		k := solveSolutionKey(sol, vars)
		if seen[k] {
			continue
		}
		seen[k] = true
		out = append(out, cloneStringMap(sol))
	}
	sort.Slice(out, func(i, j int) bool {
		return solveSolutionKey(out[i], vars) < solveSolutionKey(out[j], vars)
	})
	return out
}

func solveSolutionKey(sol map[string]string, vars []string) string {
	parts := make([]string, 0, len(vars))
	for _, v := range vars {
		parts = append(parts, v+"="+sol[v])
	}
	return strings.Join(parts, ";")
}

func cloneSubstitutionMap(src map[string]*RationalFunc) map[string]*RationalFunc {
	dst := make(map[string]*RationalFunc, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

func cloneStringMap(src map[string]string) map[string]string {
	dst := make(map[string]string, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}
