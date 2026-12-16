package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// componentSampleRealParts and componentSampleImaginaryParts span the points at which sampledSqrtComponents looks for the
// components. The real axis is among them.
var (
	componentSampleRealParts = []*big.Rat{
		big.NewRat(-31, 3), big.NewRat(-17, 5), big.NewRat(-7, 4), big.NewRat(-3, 11), big.NewRat(2, 9), big.NewRat(19, 13), big.NewRat(19, 6), big.NewRat(71, 7),
	}
	componentSampleImaginaryParts = []*big.Rat{
		big.NewRat(0, 1), big.NewRat(3, 7), big.NewRat(-3, 7), big.NewRat(13, 5), big.NewRat(-13, 5),
	}
)

// sampledSqrtComponents is realizedSqrtComponents for the frequent case that EVERY component occurs: it returns one exact
// witness for each, and ok=false when a component has none, which decides nothing (Ferratica-g9bqr). The open CAD is
// needed only to prove that a component does not occur, and its cost explodes with the degree: for sqrt((x+a)^24) it does
// not end.
//
// At a witness the radicands of the dependent radicals and of their W are exact Gaussian rationals, none is 0, and none that
// depends on the variable is a negative real number unless the point is real. So sqrt(Z)/W is analytic in the variable and
// the parameters near the point, or, on the real axis, real-analytic there with every radicand of fixed sign, and the
// component occurs on an open set, as in an open cell (component_realization.go).
func sampledSqrtComponents(split sqrtComponentSplit) (map[int][]componentRealizationCell, bool) {
	nonExact := nonExactComponentDeps(split)
	if len(nonExact) == 0 || split.variable == "" {
		return nil, false
	}
	var radicands []ast.Expr
	for _, dep := range nonExact {
		radicands = append(radicands, dep.atom.radicand)
		for _, atom := range collectSqrtRadicalAtoms(dep.W, split.variable, split.params, true) {
			radicands = append(radicands, atom.radicand)
		}
	}
	found := map[int][]componentRealizationCell{}
	for _, params := range componentSampleParameters(split.params) {
		for _, v := range componentSampleImaginaryParts {
			for _, u := range componentSampleRealParts {
				x := gaussRat{re: u, im: v}
				if !offTheBranchCuts(radicands, split.variable, params, x) {
					continue
				}
				code, ok := componentEpsCodeAt(nonExact, split.variable, params, x)
				if !ok || len(found[code]) > 0 {
					continue
				}
				cell := componentRealizationCell{params: params, u: u, v: v, gapLo: v, gapHi: v}
				if v.Sign() == 0 {
					cell.onRealAxis, cell.uLo, cell.uHi = true, u, u
				}
				found[code] = []componentRealizationCell{cell}
				if len(found) == 1<<uint(len(nonExact)) {
					return found, true
				}
			}
		}
	}
	return nil, false
}

// componentSampleParameters binds the parameters to distinct rational numbers: all positive, all negative, and alternating.
func componentSampleParameters(params []string) []map[string]*big.Rat {
	if len(params) == 0 {
		return []map[string]*big.Rat{nil}
	}
	var bindings []map[string]*big.Rat
	for _, signs := range [][2]int64{{1, 1}, {-1, -1}, {1, -1}, {-1, 1}} {
		binding := map[string]*big.Rat{}
		for i, p := range params {
			binding[p] = big.NewRat(signs[i%2]*int64(7+4*i), int64(3+2*i))
		}
		bindings = append(bindings, binding)
	}
	return bindings
}

// offTheBranchCuts reports that every radicand has an exact nonzero value at x and that none of those that depend on the
// variable lies on the branch cut of the square root there, unless x is real and so are they.
func offTheBranchCuts(radicands []ast.Expr, variable string, params map[string]*big.Rat, x gaussRat) bool {
	env := map[string]gaussRat{}
	for name, value := range params {
		env[strings.ToLower(name)] = gaussRat{re: value, im: new(big.Rat)}
	}
	env[strings.ToLower(variable)] = x
	for _, radicand := range radicands {
		value, ok := evalGaussRatAST(radicand, env)
		if !ok || gaussRatIsZero(value) {
			return false
		}
		if !containsVariable(radicand, variable) {
			continue
		}
		if onAxis := value.im.Sign() == 0; x.im.Sign() == 0 && !onAxis || x.im.Sign() != 0 && onAxis && value.re.Sign() < 0 {
			return false
		}
	}
	return true
}
