package polynomial

// Laurent data of a rational function at a point that is not a rational number
// (Ferratica-pidcf).
//
// The expansion of p/q at a is read from p(s+a)/q(s+a), whose coefficients are constants built
// from a. Three things went wrong at a = i, sqrt(2), exp(2*pi*i/3):
//
//   - the coefficients were never reduced by the relations of the constants, so the constant term
//     i^2 + 1 of (s+i)^2 + 1 counted as nonzero: no pole was seen, and the residue was 0;
//   - a constant such as exp(2*pi*i/3) is an opaque symbol for the builder, so no relation exists;
//   - "formally nonzero" was taken for "nonzero" whatever the generators were.
//
// Here the coefficients are kept canonical over the constant field, the constants with a known
// exact value are written in radicals when the first attempt cannot decide, and the two elements
// the answer depends on (the lowest denominator coefficient and the leading Laurent coefficient)
// must be certified nonzero (laurentCertifiedNonzero). Otherwise the command declines.

import (
	"errors"
	"fmt"
	"sort"
	"strings"

	"ferratica/ast"
)

// laurentUndecidedError: a zero test the expansion depends on could not be decided exactly. It is
// a decline, never a verdict.
type laurentUndecidedError struct{ what string }

func (e *laurentUndecidedError) Error() string {
	return fmt.Sprintf("cannot decide exactly whether %s vanishes at the expansion point", e.what)
}

// laurentRationalExpansion holds the Laurent coefficients of a rational function, by exponent, as
// elements of the builder's constant field.
type laurentRationalExpansion struct {
	coeffs  map[int]*RationalFunc
	builder *FieldBuilder
}

// laurentRationalExpansionAt expands the rational expression parsed about variable = point through
// the given order. label prefixes conversion errors.
func laurentRationalExpansionAt(parsed ast.Expr, variable string, point ast.Expr, order int, label string) (*laurentRationalExpansion, error) {
	expansion, err := laurentRationalExpansionOnce(parsed, variable, point, order, label)
	if err == nil {
		return expansion, nil
	}
	var undecided *laurentUndecidedError
	if !errors.As(err, &undecided) {
		return nil, err
	}
	// Second attempt with the exactly known constants written in radicals.
	foldedExpr, foldedPoint := laurentFoldExactConstants(parsed), laurentFoldExactConstants(point)
	if ast.Format(foldedExpr) == ast.Format(parsed) && ast.Format(foldedPoint) == ast.Format(point) {
		return nil, err
	}
	if folded, foldedErr := laurentRationalExpansionOnce(foldedExpr, variable, foldedPoint, order, label); foldedErr == nil {
		return folded, nil
	}
	return nil, err
}

func laurentRationalExpansionOnce(parsed ast.Expr, variable string, point ast.Expr, order int, label string) (*laurentRationalExpansion, error) {
	shiftVar := chooseFreshAuxVar(ast.NewAdd(parsed, point), "s")
	shifted := substituteSymbolAST(parsed, variable, ast.NewAdd(ast.NewVariable(shiftVar), point))

	shiftedRF, builder, err := parseStandaloneRational(ast.Format(shifted), shiftVar)
	if err != nil {
		return nil, fmt.Errorf("%s conversion error: %w", label, err)
	}
	if shiftedRF == nil {
		return &laurentRationalExpansion{coeffs: map[int]*RationalFunc{}, builder: builder}, nil
	}
	if !seriesBuilderHasConstantDerivation(builder) {
		return nil, fmt.Errorf("%s requires a rational expression in %s", label, variable)
	}
	numPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Num, shiftVar)
	if err != nil {
		return nil, fmt.Errorf("%s numerator conversion failed: %w", label, err)
	}
	denPoly, err := PolyMVToPolyOverFieldSafe(shiftedRF.Den, shiftVar)
	if err != nil {
		return nil, fmt.Errorf("%s denominator conversion failed: %w", label, err)
	}

	coeffs, b0, err := laurentCoefficientsOverConstants(numPoly, denPoly, order, builder.Field)
	if err != nil {
		return nil, err
	}
	if !laurentCertifiedNonzero(b0, builder) {
		return nil, &laurentUndecidedError{what: "the denominator"}
	}
	if lead, ok := laurentLowestCoefficient(coeffs); ok && !laurentCertifiedNonzero(lead, builder) {
		return nil, &laurentUndecidedError{what: "the leading coefficient"}
	}
	return &laurentRationalExpansion{coeffs: coeffs, builder: builder}, nil
}

func laurentLowestCoefficient(coeffs map[int]*RationalFunc) (*RationalFunc, bool) {
	if len(coeffs) == 0 {
		return nil, false
	}
	exponents := make([]int, 0, len(coeffs))
	for exp := range coeffs {
		exponents = append(exponents, exp)
	}
	sort.Ints(exponents)
	return coeffs[exponents[0]], true
}

// fieldHasAlgebraicGenerators reports whether the field has relations to reduce by.
func fieldHasAlgebraicGenerators(field *DifferentialField) bool {
	if field == nil {
		return false
	}
	if field.HasAlgebraicConstants() {
		return true
	}
	for _, ext := range field.Extensions {
		if ext != nil && ext.MinimalPoly != nil {
			return true
		}
	}
	return false
}

// laurentCoefficientsOverConstants is seriesLaurentCoefficients with every coefficient kept
// canonical over the constant field, so that "is zero" is the reduction's answer. Over a field
// without algebraic generators it is seriesLaurentCoefficients itself. It also returns b0, the
// lowest nonzero coefficient of the denominator.
func laurentCoefficientsOverConstants(num, den *PolyOverField, order int, field *DifferentialField) (map[int]*RationalFunc, *RationalFunc, error) {
	if !fieldHasAlgebraicGenerators(field) {
		coeffs, err := seriesLaurentCoefficients(num, den, order)
		if err != nil {
			return nil, nil, err
		}
		denCoeffs, _ := seriesPolyCoeffMap(den)
		minExp, _ := lowestNonzeroExponent(denCoeffs)
		return coeffs, seriesCoeffAt(denCoeffs, minExp), nil
	}
	reduce := func(r *RationalFunc) (*RationalFunc, error) {
		reduced, err := CanonicalizeRationalFuncInConstantField(r, field)
		if err != nil {
			// The relations do not define a field (sqrt(-4) next to i): nothing is decided.
			return nil, &laurentUndecidedError{what: "a coefficient (" + err.Error() + ")"}
		}
		return reduced.Simplify(), nil
	}
	numCoeffs, err := reducedCoefficientMap(num, reduce)
	if err != nil {
		return nil, nil, err
	}
	denCoeffs, err := reducedCoefficientMap(den, reduce)
	if err != nil {
		return nil, nil, err
	}
	minDenExp, ok := lowestNonzeroExponent(denCoeffs)
	if !ok {
		return nil, nil, fmt.Errorf("series expansion has zero denominator")
	}
	series, err := reducedQuotientSeries(numCoeffs, denCoeffs, minDenExp, order, reduce)
	if err != nil {
		return nil, nil, err
	}
	out := make(map[int]*RationalFunc)
	for k, coeff := range series {
		if exp := k - minDenExp; exp <= order && coeff != nil && !coeff.IsZero() {
			out[exp] = coeff
		}
	}
	return out, seriesCoeffAt(denCoeffs, minDenExp), nil
}

func lowestNonzeroExponent(coeffs map[int]*RationalFunc) (int, bool) {
	lowest, found := 0, false
	for exp, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		if !found || exp < lowest {
			lowest, found = exp, true
		}
	}
	return lowest, found
}

func reducedCoefficientMap(p *PolyOverField, reduce func(*RationalFunc) (*RationalFunc, error)) (map[int]*RationalFunc, error) {
	raw, _ := seriesPolyCoeffMap(p)
	out := make(map[int]*RationalFunc, len(raw))
	for exp, c := range raw {
		reduced, err := reduce(c)
		if err != nil {
			return nil, err
		}
		if reduced != nil && !reduced.IsZero() {
			out[exp] = reduced
		}
	}
	return out, nil
}

// reducedQuotientSeries returns s_0..s_K with (sum s_k x^k) * (den / x^minDenExp) = num, where
// K = max(order + minDenExp, 0), by the same recurrence as seriesLaurentCoefficients.
func reducedQuotientSeries(numCoeffs, denCoeffs map[int]*RationalFunc, minDenExp, order int, reduce func(*RationalFunc) (*RationalFunc, error)) ([]*RationalFunc, error) {
	b0 := seriesCoeffAt(denCoeffs, minDenExp)
	maxK := order + minDenExp
	if maxK < 0 {
		maxK = 0
	}
	denMax := 0
	for exp := range denCoeffs {
		if exp > denMax {
			denMax = exp
		}
	}
	series := make([]*RationalFunc, maxK+1)
	for k := 0; k <= maxK; k++ {
		acc := seriesCoeffAt(numCoeffs, k)
		for j := 1; j <= k && j <= denMax-minDenExp; j++ {
			bj := seriesCoeffAt(denCoeffs, minDenExp+j)
			if bj.IsZero() || series[k-j].IsZero() {
				continue
			}
			acc = acc.Sub(bj.Mul(series[k-j]))
		}
		reduced, err := reduce(acc.Div(b0))
		if err != nil {
			return nil, err
		}
		series[k] = reduced
	}
	return series, nil
}

// laurentPointIsInfinite recognises oo, inf and infinity, with an optional sign, as an expansion
// point. They are not numbers: substituting the symbol gave "1/(oo^2 + 1)".
func laurentPointIsInfinite(point ast.Expr) bool {
	switch n := point.(type) {
	case *ast.Symbol:
		return n != nil && isInfiniteBound(n.Name)
	case *ast.UnaryExpr:
		return n != nil && (n.Op == ast.UnaryMinus || n.Op == ast.UnaryPlus) && laurentPointIsInfinite(n.Expr)
	}
	return false
}

// seriesAtInfinityString expands a rational function in powers of 1/variable: the Laurent
// expansion of f(1/t) at t = 0 with t^k written as variable^(-k).
func seriesAtInfinityString(parsed ast.Expr, variable string, order int) (string, error) {
	if isRational, err := isSeriesRationalCandidate(parsed, variable); err != nil || !isRational {
		return "", fmt.Errorf("series at infinity supports rational functions of %s only", variable)
	}
	reciprocalVar := chooseFreshAuxVar(parsed, "t")
	reciprocal := substituteSymbolAST(parsed, variable, ast.NewDiv(pidcfRat(1, 1), ast.NewVariable(reciprocalVar)))
	expansion, err := laurentRationalExpansionAt(reciprocal, reciprocalVar, pidcfRat(0, 1), order, "series")
	if err != nil {
		return "", err
	}
	exponents := make([]int, 0, len(expansion.coeffs))
	for exp := range expansion.coeffs {
		exponents = append(exponents, exp)
	}
	sort.Ints(exponents)
	terms := make([]string, 0, len(exponents))
	for _, exp := range exponents {
		coeffStr := FinalizeOutput(expansion.coeffs[exp].String(), OutputFinalizeOptions{
			Variable:                      variable,
			Builder:                       expansion.builder,
			ApplyLegacyTrigSimplification: true,
			PreserveAdditiveConstants:     true,
		})
		terms = append(terms, formatSeriesTerm(coeffStr, variable, -exp))
	}
	if len(terms) == 0 {
		return "0", nil
	}
	return normalizeSeriesSigns(strings.Join(terms, " + ")), nil
}
