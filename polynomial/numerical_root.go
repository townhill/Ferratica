package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"sort"
	"strings"
)

type numericRootResult struct {
	Approximation float64
	Value         float64
	Iterations    int
}

type realInterval struct {
	Lo    float64
	Hi    float64
	Valid bool
}

type fixedPointDiagnosticResult struct {
	ImageLo             float64
	ImageHi             float64
	K                   float64
	MapsInterval        bool
	P0InInterval        bool
	Theorem24Guaranteed bool
	Corollary25Factor   *float64
	Corollary26Factor   *float64
}

type numericHornerResult struct {
	X0         float64
	Coeffs     []float64
	B          []float64
	Quotient   []float64
	Value      float64
	Derivative float64
}

type numericComplexRootResult struct {
	Approximation complex128
	Value         complex128
	Iterations    int
}

type numericMultiplicityEstimateResult struct {
	Approximation float64
	Value         float64
	Rho           float64
	Estimate      float64
	Multiplicity  int
	Iterations    int
}

type numericAllComplexRootsResult struct {
	Roots         []complex128
	MaxResidual   float64
	MaxCorrection float64
	Iterations    int
}

type numericPolynomialStoppingResult struct {
	Value  float64
	Bound  float64
	Stop   bool
	Base   float64
	Digits int
}

type numericIgarashiResult struct {
	A         float64
	B         float64
	R         float64
	DigitsF   float64
	StepError float64
	Stop      bool
}

type numericGarwickResult struct {
	Delta         float64
	PreviousDelta float64
	EnteredPhase  bool
	Stop          bool
	ErrorEstimate float64
	Index         int
}

type numericPresicSafeStartResult struct {
	Point      complex128
	Value      complex128
	Derivative complex128
	H0         complex128
	M          float64
	LHS        float64
	RHS        float64
	Q          float64
	R          float64
	Safe       bool
}

type numericSmaleAlphaResult struct {
	Point           complex128
	Value           complex128
	Derivative      complex128
	FMax            float64
	Alpha           float64
	Alpha0          float64
	Bound           float64
	TheoremASafe    bool
	TheoremBSafe    bool
	ApproximateZero bool
	WangHanSafe     bool
	WangHanK        float64
	WangHanEta      float64
	WangHanQ        float64
}

type numericShawTraubResult struct {
	Point       complex128
	Derivatives []complex128
	Scaled      []complex128
}

type simultaneousPolynomialRootMethod int

const (
	simultaneousMethodDurandKerner simultaneousPolynomialRootMethod = iota
	simultaneousMethodEhrlichAberth
	simultaneousMethodNourein
	simultaneousMethodImprovedNourein
	simultaneousMethodImprovedDurandKerner
	simultaneousMethodImprovedEhrlichAberth
)

func AitkenDelta2String(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	g, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := aitkenDelta2Iterate(g, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatFixedPointResultString(res, decimalPlaces), nil
}

func FixedPointString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	g, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := fixedPointIterate(g, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatFixedPointResultString(res, decimalPlaces), nil
}

func FixedPointDiagnosticString(expr, aRaw, bRaw, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: fixed_point_diagnostic(g, a, b, p0[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid left endpoint: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right endpoint: %w", err)
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	diag, err := fixedPointDiagnostic(expr, variable, a, b, p0)
	if err != nil {
		return "", err
	}
	return formatFixedPointDiagnosticString(diag, decimalPlaces), nil
}

func SteffensenString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	g, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := steffensenIterate(g, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatFixedPointResultString(res, decimalPlaces), nil
}

func BisectionString(expr, aRaw, bRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid left endpoint: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid right endpoint: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := bisectionRoot(f, a, b, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func NewtonString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	derivative, err := DifferentiateString(expr, variable)
	if err != nil {
		return "", fmt.Errorf("newton requires a differentiable expression: %w", err)
	}
	df, err := compileNumericFunction1D(derivative, variable)
	if err != nil {
		return "", fmt.Errorf("could not evaluate derivative numerically: %w", err)
	}
	res, err := newtonRoot(f, df, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func NewtonMultipleString(expr, p0Raw, mRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	multiplicity, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid multiplicity: %w", err)
	}
	f, df, _, err := compileNumericDerivatives1D(expr, variable, 1)
	if err != nil {
		return "", err
	}
	res, err := correctedNewtonMultipleRoot(f, df, p0, multiplicity, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func SchroderMultipleString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	f, df, d2f, err := compileNumericDerivatives1D(expr, variable, 2)
	if err != nil {
		return "", err
	}
	res, err := schroderMultipleRoot(f, df, d2f, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func EstimateMultiplicityString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	f, df, _, err := compileNumericDerivatives1D(expr, variable, 1)
	if err != nil {
		return "", err
	}
	res, err := estimateMultiplicityNewton(f, df, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericMultiplicityEstimateResultString(res, decimalPlaces), nil
}

func NewtonAitkenMultipleString(expr, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation: %w", err)
	}
	f, df, _, err := compileNumericDerivatives1D(expr, variable, 1)
	if err != nil {
		return "", err
	}
	res, err := aitkenMultipleNewtonRoot(f, df, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func SecantString(expr, p0Raw, p1Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid first initial approximation: %w", err)
	}
	p1, err := parseStandaloneRealFloat(p1Raw)
	if err != nil {
		return "", fmt.Errorf("invalid second initial approximation: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := secantRoot(f, p0, p1, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func FalsePositionString(expr, p0Raw, p1Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	tol, maxIter, variable, err := parseNumericMethodOptionsWithVariable(decimalPlaces, variable, optArgs...)
	if err != nil {
		return "", err
	}
	p0, err := parseStandaloneRealFloat(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid left initial approximation: %w", err)
	}
	p1, err := parseStandaloneRealFloat(p1Raw)
	if err != nil {
		return "", fmt.Errorf("invalid right initial approximation: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := falsePositionRoot(f, p0, p1, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericRootResultString(res, decimalPlaces), nil
}

func HornerString(coeffsRaw, x0Raw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	x0, err := parseStandaloneRealFloat(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid evaluation point: %w", err)
	}
	res, err := hornerEvaluate(coeffs, x0)
	if err != nil {
		return "", err
	}
	return formatHornerResultString(res, decimalPlaces), nil
}

func AdamsStopString(coeffsRaw, xRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	x, err := parseStandaloneRealFloat(xRaw)
	if err != nil {
		return "", fmt.Errorf("invalid evaluation point: %w", err)
	}
	beta := 2.0
	digits := 53
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: adams_stop(coeffs, x[, beta[, t]])")
	}
	if len(optArgs) >= 1 {
		beta, err = parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid base: %w", err)
		}
	}
	if len(optArgs) == 2 {
		digits, err = parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid mantissa digits: %w", err)
		}
	}
	res, err := adamsStoppingReal(coeffs, x, beta, digits)
	if err != nil {
		return "", err
	}
	return formatPolynomialStoppingResultString("RE", res, decimalPlaces), nil
}

func OliverStopString(coeffsRaw, xRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	x, err := parseStandaloneRealFloat(xRaw)
	if err != nil {
		return "", fmt.Errorf("invalid evaluation point: %w", err)
	}
	beta := 2.0
	digits := 53
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: oliver_stop(coeffs, x[, beta[, t]])")
	}
	if len(optArgs) >= 1 {
		beta, err = parseStandaloneRealFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid base: %w", err)
		}
	}
	if len(optArgs) == 2 {
		digits, err = parseStandalonePositiveInt(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid mantissa digits: %w", err)
		}
	}
	res, err := oliverStoppingReal(coeffs, x, beta, digits)
	if err != nil {
		return "", err
	}
	return formatPolynomialStoppingResultString("E", res, decimalPlaces), nil
}

func IgarashiStopString(coeffsRaw, xRaw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	x, err := parseStandaloneRealFloat(xRaw)
	if err != nil {
		return "", fmt.Errorf("invalid evaluation point: %w", err)
	}
	res, err := igarashiStoppingReal(coeffs, x)
	if err != nil {
		return "", err
	}
	return formatIgarashiResultString(res, decimalPlaces), nil
}

func PresicSafeStartString(coeffsRaw, z0Raw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	z0, err := parseStandaloneComplex128(z0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid starting point: %w", err)
	}
	res, err := presicSafeStartPolynomial(coeffs, z0)
	if err != nil {
		return "", err
	}
	return formatPresicSafeStartResultString(res, decimalPlaces), nil
}

func SmaleAlphaString(coeffsRaw, z0Raw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	z0, err := parseStandaloneComplex128(z0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid starting point: %w", err)
	}
	res, err := smaleAlphaPolynomial(coeffs, z0)
	if err != nil {
		return "", err
	}
	return formatSmaleAlphaResultString(res, decimalPlaces), nil
}

func GarwickStopString(iteratesRaw string, decimalPlaces int) (string, error) {
	iterates, err := parseNumericVectorLiteral(iteratesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid iterate vector: %w", err)
	}
	res, err := garwickHeuristic(iterates)
	if err != nil {
		return "", err
	}
	return formatGarwickResultString(res, decimalPlaces), nil
}

func MullerString(coeffsRaw, p0Raw, p1Raw, p2Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	p0, err := parseStandaloneComplex128(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid p0: %w", err)
	}
	p1, err := parseStandaloneComplex128(p1Raw)
	if err != nil {
		return "", fmt.Errorf("invalid p1: %w", err)
	}
	p2, err := parseStandaloneComplex128(p2Raw)
	if err != nil {
		return "", fmt.Errorf("invalid p2: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := mullerRootPolynomial(coeffs, p0, p1, p2, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericComplexRootResultString(res, decimalPlaces), nil
}

func LaguerreString(coeffsRaw, p0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	p0, err := parseStandaloneComplex128(p0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid p0: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := laguerreRootPolynomial(coeffs, p0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericComplexRootResultString(res, decimalPlaces), nil
}

func BairstowString(coeffsRaw, u0Raw, v0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 3 {
		return "", fmt.Errorf("coefficient vector must have degree at least 2")
	}
	u0, err := parseStandaloneRealFloat(u0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid u0: %w", err)
	}
	v0, err := parseStandaloneRealFloat(v0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid v0: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := bairstowRootsPolynomial(coeffs, u0, v0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func DurandKernerString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodDurandKerner)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func EhrlichAberthString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodEhrlichAberth)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func NoureinString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodNourein)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func ImprovedNoureinString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodImprovedNourein)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func ImprovedDurandKernerString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodImprovedDurandKerner)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func ImprovedEhrlichAberthString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodImprovedEhrlichAberth)
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func JenkinsTraubString(coeffsRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	if len(coeffs) < 2 {
		return "", fmt.Errorf("coefficient vector must have degree at least 1")
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	var res *numericAllComplexRootsResult
	if isNearlyRealComplexVector(coeffs, tol) {
		res, err = jenkinsTraubRootsPolynomialReal(complexToRealCoeffVector(coeffs), tol, maxIter)
	} else {
		res, err = jenkinsTraubRootsPolynomial(coeffs, tol, maxIter)
	}
	if err != nil {
		return "", err
	}
	return formatNumericAllComplexRootsResultString(res, decimalPlaces), nil
}

func parseNumericMethodOptionsWithVariable(decimalPlaces int, fallbackVar string, optArgs ...string) (float64, int, string, error) {
	variable := normalizeStandaloneVariable(fallbackVar, "x")
	numericArgs := optArgs
	if len(optArgs) > 0 {
		last := strings.TrimSpace(optArgs[len(optArgs)-1])
		if isPlainIdentifierNumericRoot(last) {
			variable = normalizeStandaloneVariable(last, fallbackVar)
			numericArgs = optArgs[:len(optArgs)-1]
		}
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, numericArgs...)
	if err != nil {
		return 0, 0, "", err
	}
	return tol, maxIter, variable, nil
}

func isPlainIdentifierNumericRoot(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if !(r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')) {
				return false
			}
			continue
		}
		if !(r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9')) {
			return false
		}
	}
	return true
}

func hornerEvaluate(coeffs []float64, x0 float64) (*numericHornerResult, error) {
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	n := len(coeffs) - 1
	b := make([]float64, len(coeffs))
	b[0] = coeffs[0]
	for i := 1; i <= n; i++ {
		b[i] = coeffs[i] + x0*b[i-1]
	}
	derivative := 0.0
	if n > 0 {
		y := coeffs[0]
		z := coeffs[0]
		for j := 1; j < n; j++ {
			y = x0*y + coeffs[j]
			z = x0*z + y
		}
		derivative = z
	}
	return &numericHornerResult{
		X0:         x0,
		Coeffs:     append([]float64(nil), coeffs...),
		B:          b,
		Quotient:   append([]float64(nil), b[:n]...),
		Value:      b[n],
		Derivative: derivative,
	}, nil
}

func hornerEvaluateComplex(coeffs []float64, z complex128) (complex128, error) {
	if len(coeffs) == 0 {
		return 0, fmt.Errorf("coefficient vector must not be empty")
	}
	acc := complex(coeffs[0], 0)
	for i := 1; i < len(coeffs); i++ {
		acc = acc*z + complex(coeffs[i], 0)
	}
	return acc, nil
}

func hornerEvaluateComplexWithDerivative(coeffs []float64, z complex128) (complex128, complex128, error) {
	if len(coeffs) == 0 {
		return 0, 0, fmt.Errorf("coefficient vector must not be empty")
	}
	value := complex(coeffs[0], 0)
	derivative := complex(0, 0)
	for i := 1; i < len(coeffs); i++ {
		derivative = derivative*z + value
		value = value*z + complex(coeffs[i], 0)
	}
	return value, derivative, nil
}

func polynomialDerivativeValuesAt(coeffs []float64, z complex128) ([]complex128, error) {
	return shawTraubDerivativeValuesAt(coeffs, z, len(coeffs)-1)
}

func shawTraubDerivativeValuesAt(coeffs []float64, z complex128, m int) ([]complex128, error) {
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	if m < 0 {
		return nil, fmt.Errorf("derivative order must be >= 0")
	}
	deg := len(coeffs) - 1
	if m > deg {
		m = deg
	}
	if z == 0 {
		values := make([]complex128, m+1)
		factorial := 1.0
		for j := 0; j <= m; j++ {
			if j > 0 {
				factorial *= float64(j)
			}
			values[j] = complex(coeffs[deg-j]*factorial, 0)
		}
		return values, nil
	}

	xPowers := make([]complex128, deg+1)
	xPowers[0] = 1
	for i := 1; i <= deg; i++ {
		xPowers[i] = xPowers[i-1] * z
	}
	leadTerm := complex(coeffs[0], 0) * xPowers[deg]
	table := make([][]complex128, deg+1)
	table[0] = []complex128{leadTerm}
	for i := 1; i <= deg; i++ {
		upper := i
		if upper > m {
			upper = m
		}
		row := make([]complex128, upper+1)
		row[0] = complex(coeffs[i], 0)*xPowers[deg-i] + table[i-1][0]
		for j := 1; j <= upper; j++ {
			if j == i && j <= m {
				row[j] = leadTerm
			} else {
				row[j] = table[i-1][j-1] + table[i-1][j]
			}
		}
		table[i] = row
	}
	values := make([]complex128, m+1)
	factorial := 1.0
	for j := 0; j <= m; j++ {
		if j > 0 {
			factorial *= float64(j)
		}
		values[j] = table[deg][j] / xPowers[j] * complex(factorial, 0)
	}
	return values, nil
}

func ShawTraubString(coeffsRaw, zRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: shaw_traub(coeffs, z[, m])")
	}
	coeffsDesc, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	coeffs := make([]float64, len(coeffsDesc))
	for i, coeff := range coeffsDesc {
		value, _ := coeff.Float64()
		coeffs[i] = value
	}
	z, err := parseStandaloneComplex128(zRaw)
	if err != nil {
		return "", fmt.Errorf("invalid evaluation point: %w", err)
	}
	order := len(coeffs) - 1
	if len(optArgs) == 1 {
		order, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid derivative order: %w", err)
		}
	}
	actual, err := shawTraubDerivativeValuesAt(coeffs, z, order)
	if err != nil {
		return "", err
	}
	scaled := make([]complex128, len(actual))
	factorial := 1.0
	for i := range actual {
		if i > 0 {
			factorial *= float64(i)
		}
		scaled[i] = actual[i] / complex(factorial, 0)
	}
	return formatShawTraubResultString(&numericShawTraubResult{Point: z, Derivatives: actual, Scaled: scaled}, decimalPlaces), nil
}

func presicSafeStartPolynomial(coeffs []float64, z0 complex128) (*numericPresicSafeStartResult, error) {
	derivatives, err := polynomialDerivativeValuesAt(coeffs, z0)
	if err != nil {
		return nil, err
	}
	if len(derivatives) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	fz := derivatives[0]
	dfz := derivatives[1]
	if cmplx.Abs(dfz) == 0 {
		return nil, fmt.Errorf("Presic criterion is undefined when f'(z0) = 0")
	}
	M := 0.0
	for k := 1; k < len(derivatives); k++ {
		if value := cmplx.Abs(derivatives[k]); value > M {
			M = value
		}
	}
	h0 := -fz / dfz
	q := 0.3466
	r := 0.5631
	if math.Abs(imag(z0)) > 1e-12 {
		q = 0.2314
		r = 0.5409
	}
	lhs := M * cmplx.Abs(h0)
	rhs := q * cmplx.Abs(dfz)
	return &numericPresicSafeStartResult{
		Point:      z0,
		Value:      fz,
		Derivative: dfz,
		H0:         h0,
		M:          M,
		LHS:        lhs,
		RHS:        rhs,
		Q:          q,
		R:          r,
		Safe:       lhs <= rhs,
	}, nil
}

func smaleAlphaPolynomial(coeffs []float64, z0 complex128) (*numericSmaleAlphaResult, error) {
	derivatives, err := polynomialDerivativeValuesAt(coeffs, z0)
	if err != nil {
		return nil, err
	}
	if len(derivatives) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	fz := derivatives[0]
	dfz := derivatives[1]
	if cmplx.Abs(dfz) == 0 {
		return nil, fmt.Errorf("Smale alpha-theory is undefined when f'(z0) = 0")
	}
	degree := len(coeffs) - 1
	alpha0 := 0.1307
	alpha := 0.0
	if degree > 1 {
		supTerm := 0.0
		absDf := cmplx.Abs(dfz)
		for k := 2; k <= degree; k++ {
			absDk := cmplx.Abs(derivatives[k])
			if absDk == 0 {
				continue
			}
			lgamma, _ := math.Lgamma(float64(k) + 1)
			logTerm := math.Log(absDk) - lgamma - math.Log(absDf)
			candidate := math.Exp(logTerm / float64(k-1))
			if candidate > supTerm {
				supTerm = candidate
			}
		}
		alpha = cmplx.Abs(fz/dfz) * supTerm
	}
	fMax := 0.0
	for _, coeff := range coeffs {
		if absCoeff := math.Abs(coeff); absCoeff > fMax {
			fMax = absCoeff
		}
	}
	bound := 0.0
	if degree > 1 {
		radius := cmplx.Abs(z0)
		phi, phiPrime := smalePhiAndDerivative(degree, radius)
		bound = fMax * cmplx.Abs(fz) / math.Pow(cmplx.Abs(dfz), 2) * math.Pow(phiPrime, 2) / phi
	}
	theoremASafe := alpha <= alpha0
	theoremBSafe := bound <= alpha0
	approximateZero := theoremASafe || theoremBSafe
	wangHanThreshold := 3 - 2*math.Sqrt(2)
	result := &numericSmaleAlphaResult{
		Point:           z0,
		Value:           fz,
		Derivative:      dfz,
		FMax:            fMax,
		Alpha:           alpha,
		Alpha0:          alpha0,
		Bound:           bound,
		TheoremASafe:    theoremASafe,
		TheoremBSafe:    theoremBSafe,
		ApproximateZero: approximateZero,
		WangHanSafe:     alpha <= wangHanThreshold,
	}
	if result.WangHanSafe {
		K := math.Sqrt((1+alpha)*(1+alpha) - 8*alpha)
		result.WangHanK = K
		result.WangHanEta = (1 + alpha - K) / (1 + alpha + K)
		result.WangHanQ = (1 - alpha - K) / (1 - alpha + K)
	}
	return result, nil
}

func smalePhiAndDerivative(degree int, radius float64) (float64, float64) {
	if degree <= 0 {
		return 1, 0
	}
	phi := 1.0
	phiPrime := 0.0
	power := 1.0
	for i := 1; i <= degree; i++ {
		phiPrime += float64(i) * power
		power *= radius
		phi += power
	}
	return phi, phiPrime
}

func cauchyRootBound(coeffs []float64) (float64, error) {
	if len(coeffs) < 2 {
		return 0, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	lead := math.Abs(coeffs[0])
	if lead == 0 {
		return 0, fmt.Errorf("leading coefficient must be non-zero")
	}
	maxScaled := 0.0
	for _, coeff := range coeffs[1:] {
		v := math.Abs(coeff / coeffs[0])
		if v > maxScaled {
			maxScaled = v
		}
	}
	return 1 + maxScaled, nil
}

func durandKernerInitialGuesses(coeffs []float64) ([]complex128, error) {
	n := len(coeffs) - 1
	if n < 1 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if n == 1 {
		return []complex128{-complex(coeffs[1]/coeffs[0], 0)}, nil
	}
	bound, err := cauchyRootBound(coeffs)
	if err != nil {
		return nil, err
	}
	center := complex(-coeffs[1]/(float64(n)*coeffs[0]), 0)
	radius := math.Max(1, bound+cmplx.Abs(center))
	guesses := make([]complex128, n)
	for k := 0; k < n; k++ {
		theta := 2 * math.Pi * float64(k) / float64(n)
		guesses[k] = center + complex(radius*math.Cos(theta), radius*math.Sin(theta))
	}
	return guesses, nil
}

func durandKernerRootsPolynomial(coeffs []float64, tol float64, maxIter int) (*numericAllComplexRootsResult, error) {
	return simultaneousRootsPolynomial(coeffs, tol, maxIter, simultaneousMethodDurandKerner)
}

func simultaneousRootsPolynomial(coeffs []float64, tol float64, maxIter int, method simultaneousPolynomialRootMethod) (*numericAllComplexRootsResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if coeffs[0] == 0 {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	n := len(coeffs) - 1
	if n == 1 {
		root := -complex(coeffs[1]/coeffs[0], 0)
		val, err := hornerEvaluateComplex(coeffs, root)
		if err != nil {
			return nil, err
		}
		return &numericAllComplexRootsResult{
			Roots:         []complex128{root},
			MaxResidual:   cmplx.Abs(val),
			MaxCorrection: 0,
			Iterations:    0,
		}, nil
	}
	z, err := durandKernerInitialGuesses(coeffs)
	if err != nil {
		return nil, err
	}
	next := make([]complex128, n)
	for iter := 1; iter <= maxIter; iter++ {
		state, err := buildSimultaneousRootState(coeffs, z, tol)
		if err != nil {
			return nil, err
		}
		maxResidual := state.maxResidual()
		maxCorrection := 0.0
		for i := 0; i < n; i++ {
			correction, err := simultaneousRootCorrection(state, i, tol, method)
			if err != nil {
				return nil, err
			}
			next[i] = z[i] - correction
			if delta := cmplx.Abs(correction); delta > maxCorrection {
				maxCorrection = delta
			}
		}
		copy(z, next)
		if maxCorrection <= tol && maxResidual <= tol {
			finalResidual := 0.0
			for i := range z {
				pzi, err := hornerEvaluateComplex(coeffs, z[i])
				if err != nil {
					return nil, err
				}
				if residual := cmplx.Abs(pzi); residual > finalResidual {
					finalResidual = residual
				}
			}
			sorted := append([]complex128(nil), z...)
			sort.Slice(sorted, func(i, j int) bool {
				if math.Abs(real(sorted[i])-real(sorted[j])) > 1e-12 {
					return real(sorted[i]) < real(sorted[j])
				}
				return imag(sorted[i]) < imag(sorted[j])
			})
			return &numericAllComplexRootsResult{
				Roots:         sorted,
				MaxResidual:   finalResidual,
				MaxCorrection: maxCorrection,
				Iterations:    iter,
			}, nil
		}
	}
	return nil, fmt.Errorf("%s failed after N0 iterations, N0 = %d", simultaneousRootMethodName(method), maxIter)
}

type simultaneousRootState struct {
	coeffs []float64
	z      []complex128
	values []complex128
	derivs []complex128
	w      []complex128
}

func buildSimultaneousRootState(coeffs []float64, z []complex128, tol float64) (*simultaneousRootState, error) {
	n := len(z)
	state := &simultaneousRootState{
		coeffs: coeffs,
		z:      append([]complex128(nil), z...),
		values: make([]complex128, n),
		derivs: make([]complex128, n),
		w:      make([]complex128, n),
	}
	for i := 0; i < n; i++ {
		value, deriv, err := hornerEvaluateComplexWithDerivative(coeffs, z[i])
		if err != nil {
			return nil, err
		}
		state.values[i] = value
		state.derivs[i] = deriv
		denom := complex(1, 0)
		for j := 0; j < n; j++ {
			if i == j {
				continue
			}
			diff := z[i] - z[j]
			if cmplx.Abs(diff) <= tol {
				return nil, fmt.Errorf("simultaneous polynomial root method encountered coincident approximations")
			}
			denom *= diff
		}
		state.w[i] = value / denom
	}
	return state, nil
}

func (s *simultaneousRootState) maxResidual() float64 {
	maxResidual := 0.0
	for _, value := range s.values {
		if residual := cmplx.Abs(value); residual > maxResidual {
			maxResidual = residual
		}
	}
	return maxResidual
}

func simultaneousRootCorrection(state *simultaneousRootState, i int, tol float64, method simultaneousPolynomialRootMethod) (complex128, error) {
	if cmplx.Abs(state.values[i]) <= tol {
		return 0, nil
	}
	switch method {
	case simultaneousMethodDurandKerner:
		return state.w[i], nil
	case simultaneousMethodEhrlichAberth:
		return ehrlichAberthCorrection(state, i, tol, false)
	case simultaneousMethodImprovedEhrlichAberth:
		return ehrlichAberthCorrection(state, i, tol, true)
	case simultaneousMethodNourein:
		return noureinCorrection(state, i, false)
	case simultaneousMethodImprovedNourein:
		return noureinCorrection(state, i, true)
	case simultaneousMethodImprovedDurandKerner:
		return improvedDurandKernerCorrection(state, i, tol)
	default:
		return 0, fmt.Errorf("unsupported simultaneous root method")
	}
}

func hornerSequenceReal(coeffs []float64, x float64) ([]float64, error) {
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	n := len(coeffs) - 1
	s := make([]float64, n+1)
	s[n] = coeffs[0]
	for i := n - 1; i >= 0; i-- {
		s[i] = x*s[i+1] + coeffs[n-i]
	}
	return s, nil
}

func ehrlichAberthCorrection(state *simultaneousRootState, i int, tol float64, improved bool) (complex128, error) {
	method := simultaneousMethodEhrlichAberth
	if improved {
		method = simultaneousMethodImprovedEhrlichAberth
	}
	if cmplx.Abs(state.derivs[i]) <= tol && !improved {
		return 0, fmt.Errorf("Ehrlich-Aberth encountered a zero derivative denominator")
	}
	if cmplx.Abs(state.values[i]) <= tol {
		return 0, nil
	}
	denom := state.derivs[i] / state.values[i]
	for j := 0; j < len(state.z); j++ {
		if i == j {
			continue
		}
		diff := state.z[i] - state.z[j]
		if improved {
			if cmplx.Abs(state.derivs[j]) <= tol {
				return 0, fmt.Errorf("improved Ehrlich-Aberth encountered a zero derivative denominator")
			}
			diff += state.values[j] / state.derivs[j]
		}
		if cmplx.Abs(diff) <= tol {
			return 0, fmt.Errorf("%s encountered a zero repulsion denominator", simultaneousRootMethodName(method))
		}
		denom -= 1 / diff
	}
	if cmplx.Abs(denom) <= tol {
		return 0, fmt.Errorf("%s encountered a zero correction denominator", simultaneousRootMethodName(method))
	}
	return 1 / denom, nil
}

func noureinCorrection(state *simultaneousRootState, i int, improved bool) (complex128, error) {
	method := simultaneousMethodNourein
	if improved {
		method = simultaneousMethodImprovedNourein
	}
	denom := complex(1, 0)
	for j := 0; j < len(state.z); j++ {
		if i == j {
			continue
		}
		diff := state.z[i] - state.z[j]
		if improved {
			diff -= state.w[i]
		}
		if cmplx.Abs(diff) <= 1e-15 {
			return 0, fmt.Errorf("%s encountered a zero repulsion denominator", simultaneousRootMethodName(method))
		}
		denom += state.w[j] / diff
	}
	if cmplx.Abs(denom) <= 1e-15 {
		return 0, fmt.Errorf("%s encountered a zero correction denominator", simultaneousRootMethodName(method))
	}
	return state.w[i] / denom, nil
}

func improvedDurandKernerCorrection(state *simultaneousRootState, i int, tol float64) (complex128, error) {
	denom := complex(1, 0)
	for j := 0; j < len(state.z); j++ {
		if i == j {
			continue
		}
		diff := state.z[i] - state.z[j] + state.w[j]
		if cmplx.Abs(diff) <= tol {
			return 0, fmt.Errorf("improved Durand-Kerner encountered a zero denominator")
		}
		denom *= diff
	}
	if cmplx.Abs(denom) <= tol {
		return 0, fmt.Errorf("improved Durand-Kerner encountered a zero denominator")
	}
	return state.values[i] / denom, nil
}

func simultaneousRootMethodName(method simultaneousPolynomialRootMethod) string {
	switch method {
	case simultaneousMethodDurandKerner:
		return "Durand-Kerner"
	case simultaneousMethodEhrlichAberth:
		return "Ehrlich-Aberth"
	case simultaneousMethodNourein:
		return "Nourein"
	case simultaneousMethodImprovedNourein:
		return "Improved Nourein"
	case simultaneousMethodImprovedDurandKerner:
		return "Improved Durand-Kerner"
	case simultaneousMethodImprovedEhrlichAberth:
		return "Improved Ehrlich-Aberth"
	default:
		return "simultaneous root method"
	}
}

func adamsStoppingReal(coeffs []float64, x, beta float64, digits int) (*numericPolynomialStoppingResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if beta <= 1 {
		return nil, fmt.Errorf("base must be greater than 1")
	}
	if digits <= 0 {
		return nil, fmt.Errorf("mantissa digits must be positive")
	}
	s, err := hornerSequenceReal(coeffs, x)
	if err != nil {
		return nil, err
	}
	n := len(coeffs) - 1
	h := make([]float64, n+1)
	h[n] = 0.5 * math.Abs(coeffs[0])
	for i := n - 1; i >= 0; i-- {
		h[i] = math.Abs(x)*h[i+1] + math.Abs(s[i])
	}
	re := math.Pow(beta, 1-float64(digits)) * (h[0] - 0.5*math.Abs(s[0]))
	value := math.Abs(s[0])
	return &numericPolynomialStoppingResult{
		Value:  value,
		Bound:  re,
		Stop:   value <= 2*re,
		Base:   beta,
		Digits: digits,
	}, nil
}

func oliverStoppingReal(coeffs []float64, x, beta float64, digits int) (*numericPolynomialStoppingResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if beta <= 1 {
		return nil, fmt.Errorf("base must be greater than 1")
	}
	if digits <= 0 {
		return nil, fmt.Errorf("mantissa digits must be positive")
	}
	n := len(coeffs) - 1
	absX := math.Abs(x)
	bound := 0.0
	for k := 0; k < n; k++ {
		coeff := math.Abs(coeffs[n-k])
		bound += float64(2*k+1) * coeff * math.Pow(absX, float64(k))
	}
	bound += float64(2*n) * math.Abs(coeffs[0]) * math.Pow(absX, float64(n))
	bound *= 0.5 * math.Pow(beta, 1-float64(digits))
	value, err := hornerEvaluateComplex(coeffs, complex(x, 0))
	if err != nil {
		return nil, err
	}
	return &numericPolynomialStoppingResult{
		Value:  math.Abs(real(value)),
		Bound:  bound,
		Stop:   math.Abs(real(value)) <= 2*bound,
		Base:   beta,
		Digits: digits,
	}, nil
}

func igarashiStoppingReal(coeffs []float64, x float64) (*numericIgarashiResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	aSeq, err := hornerSequenceReal(coeffs, x)
	if err != nil {
		return nil, err
	}
	A := aSeq[0]
	_, derivative, err := hornerEvaluateComplexWithDerivative(coeffs, complex(x, 0))
	if err != nil {
		return nil, err
	}
	df := real(derivative)
	n := len(coeffs) - 1
	G := -coeffs[n]
	for power := 2; power <= n; power++ {
		coeff := coeffs[n-power]
		G += float64(power-1) * coeff * math.Pow(x, float64(power))
	}
	H := x * df
	B := H - G
	minAB := math.Min(math.Abs(A), math.Abs(B))
	diff := math.Abs(A - B)
	R := 0.0
	stop := false
	digitsF := math.Inf(1)
	if minAB > 0 {
		R = diff / minAB
		stop = diff >= minAB
		if R > 0 {
			digitsF = -math.Log10(R)
		}
	}
	stepError := 0.0
	if math.Abs(df) > 0 {
		stepError = math.Abs((A - B) / df)
	}
	return &numericIgarashiResult{
		A:         A,
		B:         B,
		R:         R,
		DigitsF:   digitsF,
		StepError: stepError,
		Stop:      stop,
	}, nil
}

func garwickHeuristic(iterates []float64) (*numericGarwickResult, error) {
	if len(iterates) < 3 {
		return nil, fmt.Errorf("Garwick heuristic requires at least 3 iterates")
	}
	lastDelta := 0.0
	entered := false
	best := &numericGarwickResult{}
	for i := 1; i < len(iterates); i++ {
		delta := math.Abs(iterates[i] - iterates[i-1])
		if i >= 2 {
			entered = entered || delta <= 1e-2*math.Abs(iterates[i])
			stop := entered && delta >= lastDelta
			best = &numericGarwickResult{
				Delta:         delta,
				PreviousDelta: lastDelta,
				EnteredPhase:  entered,
				Stop:          stop,
				ErrorEstimate: delta,
				Index:         i,
			}
			if stop {
				return best, nil
			}
		}
		lastDelta = delta
	}
	if best.Index == 0 {
		best.Index = len(iterates) - 1
		best.Delta = math.Abs(iterates[len(iterates)-1] - iterates[len(iterates)-2])
		best.PreviousDelta = math.Abs(iterates[len(iterates)-2] - iterates[len(iterates)-3])
		best.EnteredPhase = best.Delta <= 1e-2*math.Abs(iterates[len(iterates)-1])
		best.Stop = false
		best.ErrorEstimate = best.Delta
	}
	return best, nil
}

func parseStandaloneComplex128(raw string) (complex128, error) {
	cc, err := parseStandaloneComplexConst(raw)
	if err != nil {
		return 0, err
	}
	re, err := standaloneComplexPartFloat64(cc.Re)
	if err != nil {
		return 0, fmt.Errorf("invalid real part: %w", err)
	}
	im, err := standaloneComplexPartFloat64(cc.Im)
	if err != nil {
		return 0, fmt.Errorf("invalid imaginary part: %w", err)
	}
	return complex(re, im), nil
}

func parseNumericComplexVectorLiteral(raw string) ([]complex128, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("vector must use [...] syntax")
	}
	inner := strings.TrimSpace(raw[1 : len(raw)-1])
	if inner == "" {
		return nil, fmt.Errorf("vector must not be empty")
	}
	parts, err := splitNumericBracketArgs(inner)
	if err != nil {
		return nil, err
	}
	vec := make([]complex128, len(parts))
	for i, part := range parts {
		val, err := parseStandaloneComplex128(strings.TrimSpace(part))
		if err != nil {
			return nil, fmt.Errorf("vector entry %d: %w", i+1, err)
		}
		vec[i] = val
	}
	return vec, nil
}

func standaloneComplexPartFloat64(expr ast.Expr) (float64, error) {
	prec := decimalPrecisionBits(80)
	eps := epsilonForDecimalPlaces(40, prec)
	val, err := evalNumericExpr(expr, prec, eps)
	if err != nil {
		return 0, err
	}
	out, _ := val.Float64()
	if math.IsNaN(out) || math.IsInf(out, 0) {
		return 0, fmt.Errorf("numeric value is not finite")
	}
	return out, nil
}

func mullerRootPolynomial(coeffs []float64, p0, p1, p2 complex128, tol float64, maxIter int) (*numericComplexRootResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	f0, err := hornerEvaluateComplex(coeffs, p0)
	if err != nil {
		return nil, err
	}
	f1, err := hornerEvaluateComplex(coeffs, p1)
	if err != nil {
		return nil, err
	}
	f2, err := hornerEvaluateComplex(coeffs, p2)
	if err != nil {
		return nil, err
	}
	if cmplx.Abs(f2) < tol {
		return &numericComplexRootResult{Approximation: p2, Value: f2, Iterations: 2}, nil
	}
	h1 := p1 - p0
	h2 := p2 - p1
	if cmplx.Abs(h1) == 0 || cmplx.Abs(h2) == 0 {
		return nil, fmt.Errorf("Muller requires distinct starting approximations")
	}
	delta1 := (f1 - f0) / h1
	delta2 := (f2 - f1) / h2
	if cmplx.Abs(h2+h1) == 0 {
		return nil, fmt.Errorf("Muller encountered h1 + h2 = 0")
	}
	d := (delta2 - delta1) / (h2 + h1)
	for i := 3; i <= maxIter; i++ {
		b := delta2 + h2*d
		D := cmplx.Sqrt(b*b - 4*f2*d)
		ePlus := b + D
		eMinus := b - D
		E := eMinus
		if cmplx.Abs(eMinus) < cmplx.Abs(ePlus) {
			E = ePlus
		}
		if cmplx.Abs(E) == 0 {
			return nil, fmt.Errorf("Muller encountered zero denominator")
		}
		h := -2 * f2 / E
		p := p2 + h
		fp, err := hornerEvaluateComplex(coeffs, p)
		if err != nil {
			return nil, err
		}
		if cmplx.Abs(fp) < tol {
			return &numericComplexRootResult{
				Approximation: p,
				Value:         fp,
				Iterations:    i,
			}, nil
		}
		if cmplx.Abs(h) < tol {
			return nil, fmt.Errorf("Muller step stagnated before residual was small: |f(p)| = %g", cmplx.Abs(fp))
		}
		p0, p1, p2 = p1, p2, p
		f0, f1, f2 = f1, f2, fp
		h1 = p1 - p0
		h2 = p2 - p1
		if cmplx.Abs(h1) == 0 || cmplx.Abs(h2) == 0 {
			return nil, fmt.Errorf("Muller encountered repeated successive approximations")
		}
		delta1 = (f1 - f0) / h1
		delta2 = (f2 - f1) / h2
		if cmplx.Abs(h2+h1) == 0 {
			return nil, fmt.Errorf("Muller encountered h1 + h2 = 0")
		}
		d = (delta2 - delta1) / (h2 + h1)
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func laguerreRootPolynomial(coeffs []float64, p0 complex128, tol float64, maxIter int) (*numericComplexRootResult, error) {
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	degree := len(coeffs) - 1
	n := complex(float64(degree), 0)
	z := p0
	for i := 0; i <= maxIter; i++ {
		derivatives, err := shawTraubDerivativeValuesAt(coeffs, z, 2)
		if err != nil {
			return nil, err
		}
		pz := derivatives[0]
		if cmplx.Abs(pz) < tol {
			return &numericComplexRootResult{Approximation: z, Value: pz, Iterations: i}, nil
		}
		if len(derivatives) < 2 {
			return nil, fmt.Errorf("Laguerre requires first derivative data")
		}
		p1 := derivatives[1]
		p2 := complex(0, 0)
		if len(derivatives) >= 3 {
			p2 = derivatives[2]
		}
		radicand := complex(float64(degree-1), 0) * (complex(float64(degree-1), 0)*p1*p1 - n*pz*p2)
		sqrtTerm := cmplx.Sqrt(radicand)
		denomPlus := p1 + sqrtTerm
		denomMinus := p1 - sqrtTerm
		denom := denomPlus
		if cmplx.Abs(denomMinus) > cmplx.Abs(denomPlus) {
			denom = denomMinus
		}
		if cmplx.Abs(denom) == 0 {
			return nil, fmt.Errorf("Laguerre encountered a zero denominator")
		}
		step := n * pz / denom
		next := z - step
		pNext, err := hornerEvaluateComplex(coeffs, next)
		if err != nil {
			return nil, err
		}
		if cmplx.Abs(pNext) < tol {
			return &numericComplexRootResult{
				Approximation: next,
				Value:         pNext,
				Iterations:    i + 1,
			}, nil
		}
		if cmplx.Abs(step) < tol {
			return nil, fmt.Errorf("Laguerre step stagnated before residual was small: |f(p)| = %g", cmplx.Abs(pNext))
		}
		z = next
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func trimLeadingComplexPolynomial(coeffs []complex128, tol float64) []complex128 {
	for len(coeffs) > 1 && cmplx.Abs(coeffs[0]) <= tol {
		coeffs = coeffs[1:]
	}
	return coeffs
}

func normalizeMonicComplexPolynomial(coeffs []complex128, tol float64) ([]complex128, error) {
	coeffs = trimLeadingComplexPolynomial(append([]complex128(nil), coeffs...), tol)
	if len(coeffs) < 2 {
		return nil, fmt.Errorf("coefficient vector must have degree at least 1")
	}
	if cmplx.Abs(coeffs[0]) <= tol {
		return nil, fmt.Errorf("leading coefficient must be non-zero")
	}
	lc := coeffs[0]
	if cmplx.Abs(lc-1) <= tol {
		return coeffs, nil
	}
	out := make([]complex128, len(coeffs))
	for i, c := range coeffs {
		out[i] = c / lc
	}
	return out, nil
}

func evalComplexPolynomial(coeffs []complex128, z complex128) complex128 {
	acc := coeffs[0]
	for i := 1; i < len(coeffs); i++ {
		acc = acc*z + coeffs[i]
	}
	return acc
}

func evalComplexPolynomialAndDerivative(coeffs []complex128, z complex128) (complex128, complex128) {
	value := coeffs[0]
	deriv := complex(0, 0)
	for i := 1; i < len(coeffs); i++ {
		deriv = deriv*z + value
		value = value*z + coeffs[i]
	}
	return value, deriv
}

func derivativeComplexPolynomial(coeffs []complex128) []complex128 {
	degree := len(coeffs) - 1
	if degree <= 0 {
		return []complex128{0}
	}
	out := make([]complex128, degree)
	for i := 0; i < degree; i++ {
		out[i] = complex(float64(degree-i), 0) * coeffs[i]
	}
	return trimLeadingComplexPolynomial(out, 1e-15)
}

func syntheticDivideComplexPolynomial(coeffs []complex128, root complex128) ([]complex128, complex128) {
	if len(coeffs) < 2 {
		return nil, coeffs[0]
	}
	out := make([]complex128, len(coeffs)-1)
	out[0] = coeffs[0]
	for i := 1; i < len(out); i++ {
		out[i] = coeffs[i] + root*out[i-1]
	}
	remainder := coeffs[len(coeffs)-1] + root*out[len(out)-1]
	return out, remainder
}

func complexPolynomialAbsSum(coeffs []complex128, z complex128) float64 {
	absZ := cmplx.Abs(z)
	sum := 0.0
	power := 1.0
	for i := len(coeffs) - 1; i >= 0; i-- {
		sum += cmplx.Abs(coeffs[i]) * power
		power *= absZ
	}
	return sum
}

func jenkinsTraubEvaluationBound(coeffs []complex128, z complex128, tol float64) float64 {
	scale := complexPolynomialAbsSum(coeffs, z)
	bound := 64 * math.Nextafter(1, 2) * math.SmallestNonzeroFloat64
	if scale > 0 {
		bound = 64 * math.Pow(2, -52) * scale
	}
	if bound < tol {
		bound = tol
	}
	return bound
}

func jenkinsTraubStageNumerator(h, p []complex128, alpha complex128) []complex128 {
	numer := make([]complex128, len(p))
	numer[0] = -alpha * p[0]
	for i := 1; i < len(p); i++ {
		var hCoeff complex128
		if i-1 < len(h) {
			hCoeff = h[i-1]
		}
		numer[i] = hCoeff - alpha*p[i]
	}
	return numer
}

func jenkinsTraubZeroShiftStep(h, p []complex128, tol float64) ([]complex128, error) {
	p0 := p[len(p)-1]
	if cmplx.Abs(p0) <= tol {
		return nil, fmt.Errorf("zero-shift step requires non-zero constant term")
	}
	alpha := h[len(h)-1] / p0
	numer := jenkinsTraubStageNumerator(h, p, alpha)
	if cmplx.Abs(numer[len(numer)-1]) > 1e3*tol {
		return nil, fmt.Errorf("zero-shift recurrence lost divisibility at z = 0")
	}
	return append([]complex128(nil), numer[:len(numer)-1]...), nil
}

func jenkinsTraubShiftStep(h, p []complex128, shift complex128, tol float64) ([]complex128, error) {
	ps := evalComplexPolynomial(p, shift)
	if cmplx.Abs(ps) <= jenkinsTraubEvaluationBound(p, shift, tol) {
		return nil, fmt.Errorf("shift is already an approximate root")
	}
	hs := evalComplexPolynomial(h, shift)
	alpha := hs / ps
	numer := jenkinsTraubStageNumerator(h, p, alpha)
	quotient, remainder := syntheticDivideComplexPolynomial(numer, shift)
	if cmplx.Abs(remainder) > 1e4*tol*(1+complexPolynomialAbsSum(numer, shift)) {
		return nil, fmt.Errorf("Jenkins-Traub shift recurrence lost divisibility")
	}
	return quotient, nil
}

func jenkinsTraubNormalizedValue(h []complex128, z complex128, tol float64) (complex128, error) {
	if len(h) == 0 {
		return 0, fmt.Errorf("Jenkins-Traub auxiliary polynomial vanished")
	}
	lc := complex(0, 0)
	for _, c := range h {
		if cmplx.Abs(c) > tol {
			lc = c
			break
		}
	}
	if cmplx.Abs(lc) <= tol {
		return 0, fmt.Errorf("Jenkins-Traub auxiliary polynomial lost leading coefficient")
	}
	return evalComplexPolynomial(h, z) / lc, nil
}

func jenkinsTraubBeta(coeffs []complex128, tol float64) float64 {
	if len(coeffs) < 2 {
		return 0
	}
	n := len(coeffs) - 1
	q := func(x float64) float64 {
		acc := math.Pow(x, float64(n))
		for i := 1; i < n; i++ {
			acc += cmplx.Abs(coeffs[i]) * math.Pow(x, float64(n-i))
		}
		acc -= cmplx.Abs(coeffs[len(coeffs)-1])
		return acc
	}
	if cmplx.Abs(coeffs[len(coeffs)-1]) <= tol {
		return 0
	}
	lo, hi := 0.0, 1.0
	for q(hi) < 0 {
		hi *= 2
		if hi > 1e12 {
			break
		}
	}
	for i := 0; i < 100; i++ {
		mid := 0.5 * (lo + hi)
		if q(mid) < 0 {
			lo = mid
		} else {
			hi = mid
		}
	}
	return 0.5 * (lo + hi)
}

func jenkinsTraubInitialShiftCandidates(coeffs []complex128, beta float64, tol float64) []complex128 {
	if beta <= tol {
		return nil
	}
	sampleCount := nextPowerOfTwo(2 * (len(coeffs) - 1))
	if sampleCount < 32 {
		sampleCount = 32
	}
	if sampleCount > 256 {
		sampleCount = 256
	}
	points := make([]complex128, sampleCount)
	for i := 0; i < sampleCount; i++ {
		angle := 2 * math.Pi * float64(i) / float64(sampleCount)
		points[i] = complex(beta*math.Cos(angle), beta*math.Sin(angle))
	}
	type candidate struct {
		point complex128
		score float64
	}
	candidates := make([]candidate, 0, sampleCount+12)
	if res, err := panMultipointEvaluate(coeffs, points, math.Max(tol, 1e-12)); err == nil {
		for i, value := range res.Values {
			candidates = append(candidates, candidate{point: points[i], score: cmplx.Abs(value)})
		}
	}
	for restart := 0; restart < 12; restart++ {
		angle := (49.0 + 94.0*float64(restart)) * math.Pi / 180.0
		point := complex(beta*math.Cos(angle), beta*math.Sin(angle))
		score := cmplx.Abs(evalComplexPolynomial(coeffs, point))
		candidates = append(candidates, candidate{point: point, score: score})
	}
	sort.Slice(candidates, func(i, j int) bool { return candidates[i].score < candidates[j].score })
	out := make([]complex128, 0, len(candidates))
	for _, cand := range candidates {
		duplicate := false
		for _, existing := range out {
			if cmplx.Abs(existing-cand.point) <= 1e-8*(1+beta) {
				duplicate = true
				break
			}
		}
		if !duplicate {
			out = append(out, cand.point)
		}
	}
	return out
}

func jenkinsTraubSingleRoot(coeffs []complex128, tol float64, maxIter int) (complex128, error) {
	coeffs, err := normalizeMonicComplexPolynomial(coeffs, tol)
	if err != nil {
		return 0, err
	}
	if len(coeffs) == 2 {
		return -coeffs[1], nil
	}
	if cmplx.Abs(coeffs[len(coeffs)-1]) <= tol {
		return 0, nil
	}
	const stage1Iterations = 5
	beta := jenkinsTraubBeta(coeffs, tol)
	if beta <= tol {
		return 0, nil
	}
	beta *= 0.95
	baseH := derivativeComplexPolynomial(coeffs)
	for i := 0; i < stage1Iterations; i++ {
		baseH, err = jenkinsTraubZeroShiftStep(baseH, coeffs, tol)
		if err != nil {
			return 0, err
		}
	}
	for _, s := range jenkinsTraubInitialShiftCandidates(coeffs, beta, tol) {
		ps := evalComplexPolynomial(coeffs, s)
		if cmplx.Abs(ps) <= jenkinsTraubEvaluationBound(coeffs, s, tol) {
			return s, nil
		}
		hFixed := append([]complex128(nil), baseH...)
		tValues := make([]complex128, 0, maxIter+1)
		t0, err := jenkinsTraubNormalizedValue(hFixed, s, tol)
		if err != nil {
			continue
		}
		tValues = append(tValues, s-ps/t0)
		var current complex128
		stage2Passed := false
		for iter := 0; iter < maxIter; iter++ {
			hFixed, err = jenkinsTraubShiftStep(hFixed, coeffs, s, tol)
			if err != nil {
				break
			}
			hVal, err := jenkinsTraubNormalizedValue(hFixed, s, tol)
			if err != nil || cmplx.Abs(hVal) <= tol {
				break
			}
			tNext := s - evalComplexPolynomial(coeffs, s)/hVal
			tValues = append(tValues, tNext)
			if len(tValues) >= 3 {
				n := len(tValues)
				d1 := cmplx.Abs(tValues[n-2] - tValues[n-3])
				d2 := cmplx.Abs(tValues[n-1] - tValues[n-2])
				if d1 <= 0.5*cmplx.Abs(tValues[n-3]) && d2 <= 0.5*cmplx.Abs(tValues[n-2]) {
					current = tValues[n-1]
					stage2Passed = true
					break
				}
			}
		}
		if !stage2Passed && len(tValues) > 0 {
			current = tValues[len(tValues)-1]
			stage2Passed = true
		}
		if !stage2Passed {
			continue
		}
		hVar := append([]complex128(nil), hFixed...)
		for iter := 0; iter < maxIter; iter++ {
			pCurrent := evalComplexPolynomial(coeffs, current)
			if cmplx.Abs(pCurrent) <= jenkinsTraubEvaluationBound(coeffs, current, tol) {
				return current, nil
			}
			hVar, err = jenkinsTraubShiftStep(hVar, coeffs, current, tol)
			if err != nil {
				break
			}
			hNextVal, err := jenkinsTraubNormalizedValue(hVar, current, tol)
			if err != nil || cmplx.Abs(hNextVal) <= tol {
				break
			}
			next := current - pCurrent/hNextVal
			if cmplx.Abs(next-current) <= tol {
				pNext := evalComplexPolynomial(coeffs, next)
				if cmplx.Abs(pNext) <= jenkinsTraubEvaluationBound(coeffs, next, tol) {
					return next, nil
				}
			}
			current = next
		}
	}
	return 0, fmt.Errorf("Jenkins-Traub failed after N0 iterations, N0 = %d", maxIter)
}

func jenkinsTraubRootsPolynomial(coeffs []complex128, tol float64, maxIter int) (*numericAllComplexRootsResult, error) {
	coeffs, err := normalizeMonicComplexPolynomial(coeffs, tol)
	if err != nil {
		return nil, err
	}
	original := append([]complex128(nil), coeffs...)
	roots := make([]complex128, 0, len(coeffs)-1)
	for len(coeffs) > 1 {
		if cmplx.Abs(coeffs[len(coeffs)-1]) <= tol {
			roots = append(roots, 0)
			coeffs = trimLeadingComplexPolynomial(append([]complex128(nil), coeffs[:len(coeffs)-1]...), tol)
			continue
		}
		root, err := jenkinsTraubSingleRoot(coeffs, tol, maxIter)
		if err != nil {
			return nil, err
		}
		coeffsDeflated, remainder := syntheticDivideComplexPolynomial(coeffs, root)
		if cmplx.Abs(remainder) > 100*tol*(1+complexPolynomialAbsSum(coeffs, root)) {
			return nil, fmt.Errorf("Jenkins-Traub deflation residual too large: %g", cmplx.Abs(remainder))
		}
		coeffs = trimLeadingComplexPolynomial(coeffsDeflated, tol)
		roots = append(roots, root)
	}
	sort.Slice(roots, func(i, j int) bool {
		if math.Abs(real(roots[i])-real(roots[j])) > 1e-12 {
			return real(roots[i]) < real(roots[j])
		}
		return imag(roots[i]) < imag(roots[j])
	})
	maxResidual := 0.0
	for _, root := range roots {
		if residual := cmplx.Abs(evalComplexPolynomial(original, root)); residual > maxResidual {
			maxResidual = residual
		}
	}
	return &numericAllComplexRootsResult{
		Roots:         roots,
		MaxResidual:   maxResidual,
		MaxCorrection: tol,
		Iterations:    maxIter,
	}, nil
}

func compileNumericFunction1D(expr, variable string) (func(float64) (float64, error), error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	variable = normalizeStandaloneVariable(variable, "x")
	parsed = normalizeStandaloneExpr(parsed, variable)
	return func(x float64) (float64, error) {
		return evalNumericExprFloat64(parsed, map[string]float64{strings.ToLower(variable): x})
	}, nil
}

func compileNumericFunction1DAST(expr, variable string) (ast.Expr, func(float64) (float64, error), error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	variable = normalizeStandaloneVariable(variable, "x")
	parsed = normalizeStandaloneExpr(parsed, variable)
	fn := func(x float64) (float64, error) {
		return evalNumericExprFloat64(parsed, map[string]float64{strings.ToLower(variable): x})
	}
	return parsed, fn, nil
}

func compileNumericDerivatives1D(expr, variable string, highestOrder int) (func(float64) (float64, error), func(float64) (float64, error), func(float64) (float64, error), error) {
	if highestOrder < 1 || highestOrder > 2 {
		return nil, nil, nil, fmt.Errorf("unsupported derivative order %d", highestOrder)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return nil, nil, nil, err
	}
	firstDerivative, err := DifferentiateString(expr, variable)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("method requires a differentiable expression: %w", err)
	}
	df, err := compileNumericFunction1D(firstDerivative, variable)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("could not evaluate first derivative numerically: %w", err)
	}
	if highestOrder == 1 {
		return f, df, nil, nil
	}
	secondDerivative, err := DifferentiateString(firstDerivative, variable)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("method requires a twice differentiable expression: %w", err)
	}
	d2f, err := compileNumericFunction1D(secondDerivative, variable)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("could not evaluate second derivative numerically: %w", err)
	}
	return f, df, d2f, nil
}

func compileNumericFunction2D(expr, xVar, yVar string) (func(float64, float64) (float64, error), error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	xVar = normalizeStandaloneVariable(xVar, "x")
	yVar = normalizeStandaloneVariable(yVar, "y")
	parsed = normalizeStandaloneExpr(parsed, xVar)
	return func(x, y float64) (float64, error) {
		return evalNumericExprFloat64(parsed, map[string]float64{
			strings.ToLower(xVar): x,
			strings.ToLower(yVar): y,
		})
	}, nil
}

func compileNumericFunction3D(expr, xVar, yVar, zVar string) (func(float64, float64, float64) (float64, error), error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, err
	}
	xVar = normalizeStandaloneVariable(xVar, "x")
	yVar = normalizeStandaloneVariable(yVar, "y")
	zVar = normalizeStandaloneVariable(zVar, "z")
	parsed = normalizeStandaloneExpr(parsed, xVar)
	return func(x, y, z float64) (float64, error) {
		return evalNumericExprFloat64(parsed, map[string]float64{
			strings.ToLower(xVar): x,
			strings.ToLower(yVar): y,
			strings.ToLower(zVar): z,
		})
	}, nil
}

func evalNumericExprFloat64(expr ast.Expr, bindings map[string]float64) (float64, error) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return 0, nil
		}
		f, _ := n.Value.Float64()
		return f, nil
	case *ast.Symbol:
		if n == nil {
			return 0, fmt.Errorf("invalid symbol")
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		if v, ok := bindings[name]; ok {
			return v, nil
		}
		switch name {
		case "pi":
			return math.Pi, nil
		case "e":
			return math.E, nil
		default:
			return 0, fmt.Errorf("non-numeric symbol %q", n.Name)
		}
	case *ast.UnaryExpr:
		v, err := evalNumericExprFloat64(n.Expr, bindings)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v, nil
		case ast.UnaryMinus:
			return -v, nil
		default:
			return 0, fmt.Errorf("unsupported unary operator")
		}
	case *ast.BinaryExpr:
		left, err := evalNumericExprFloat64(n.Left, bindings)
		if err != nil {
			return 0, err
		}
		right, err := evalNumericExprFloat64(n.Right, bindings)
		if err != nil {
			return 0, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return left + right, nil
		case ast.BinarySub:
			return left - right, nil
		case ast.BinaryMul:
			return left * right, nil
		case ast.BinaryDiv:
			if right == 0 {
				return 0, fmt.Errorf("division by zero")
			}
			return left / right, nil
		case ast.BinaryPow:
			val := math.Pow(left, right)
			if math.IsNaN(val) || math.IsInf(val, 0) {
				return 0, fmt.Errorf("power produced a non-real value")
			}
			return val, nil
		default:
			return 0, fmt.Errorf("unsupported binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil {
			return 0, fmt.Errorf("invalid function call")
		}
		if value, handled, err := evalSlaterSpecialFloat64(n, func(expr ast.Expr) (float64, error) {
			return evalNumericExprFloat64(expr, bindings)
		}); handled {
			return value, err
		}
		if len(n.Args) != 1 {
			return 0, fmt.Errorf("function %s requires exactly 1 argument", n.Callee.Name)
		}
		arg, err := evalNumericExprFloat64(n.Args[0], bindings)
		if err != nil {
			return 0, err
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "sin":
			return math.Sin(arg), nil
		case "cos":
			return math.Cos(arg), nil
		case "tan":
			v := math.Tan(arg)
			if math.IsNaN(v) || math.IsInf(v, 0) {
				return 0, fmt.Errorf("tan produced a non-real value")
			}
			return v, nil
		case "sinh":
			return math.Sinh(arg), nil
		case "cosh":
			return math.Cosh(arg), nil
		case "tanh":
			return math.Tanh(arg), nil
		case "coth":
			s := math.Tanh(arg)
			if s == 0 {
				return 0, fmt.Errorf("coth pole")
			}
			return 1 / s, nil
		case "sech":
			return 1 / math.Cosh(arg), nil
		case "csch":
			s := math.Sinh(arg)
			if s == 0 {
				return 0, fmt.Errorf("csch pole")
			}
			return 1 / s, nil
		case "acot", "arccot":
			if arg == 0 {
				return math.Pi / 2, nil
			}
			return math.Atan(1 / arg), nil
		case "sec":
			c := math.Cos(arg)
			if c == 0 {
				return 0, fmt.Errorf("sec pole")
			}
			return 1 / c, nil
		case "csc":
			s := math.Sin(arg)
			if s == 0 {
				return 0, fmt.Errorf("csc pole")
			}
			return 1 / s, nil
		case "cot":
			t := math.Tan(arg)
			if t == 0 || math.IsNaN(t) || math.IsInf(t, 0) {
				return 0, fmt.Errorf("cot pole")
			}
			return 1 / t, nil
		case "abs", "modulus":
			return math.Abs(arg), nil
		case "sgn", "sign":
			switch {
			case arg > 0:
				return 1, nil
			case arg < 0:
				return -1, nil
			default:
				return 0, nil
			}
		case "floor":
			return math.Floor(arg), nil
		case "ceil", "ceiling":
			return math.Ceil(arg), nil
		case "sqrt":
			if arg < 0 {
				return 0, fmt.Errorf("sqrt of negative value")
			}
			return math.Sqrt(arg), nil
		case "cbrt":
			// cbrt is the PRINCIPAL cube root (Ferratica-2je1n): of a negative real it is
			// not real, so this real evaluator has no value for it, exactly as for sqrt and for
			// the power arg^(1/3) (math.Pow gives NaN). It used to return the real root, which
			// let the real-sample verifier pass Cardano answers that are wrong as printed.
			if arg < 0 {
				return 0, fmt.Errorf("cbrt of negative value")
			}
			return math.Cbrt(arg), nil
		case "exp":
			v := math.Exp(arg)
			if math.IsInf(v, 0) || math.IsNaN(v) {
				return 0, fmt.Errorf("exp overflow")
			}
			return v, nil
		case "log", "ln":
			if arg <= 0 {
				return 0, fmt.Errorf("log domain error")
			}
			return math.Log(arg), nil
		case "atan", "arctan":
			return math.Atan(arg), nil
		case "atanh", "arctanh":
			if arg <= -1 || arg >= 1 {
				return 0, fmt.Errorf("atanh domain error")
			}
			return math.Atanh(arg), nil
		case "asinh", "arcsinh":
			return math.Asinh(arg), nil
		case "acosh", "arccosh":
			if arg < 1 {
				return 0, fmt.Errorf("acosh domain error")
			}
			return math.Acosh(arg), nil
		case "cl2", "cl_2", "clausen2", "clausen":
			// The log-sine family's antiderivative special function. Evaluating it lets the
			// verification oracle confirm/refute a Clausen primitive instead of abstaining on
			// an unevaluable call (Ferratica-nt4u); the alias set matches the field
			// builder's (builder.go buildClausen2).
			return clausen2(arg), nil
		case "asin", "arcsin":
			if arg < -1 || arg > 1 {
				return 0, fmt.Errorf("arcsin domain error")
			}
			return math.Asin(arg), nil
		case "acos", "arccos":
			if arg < -1 || arg > 1 {
				return 0, fmt.Errorf("arccos domain error")
			}
			return math.Acos(arg), nil
		case "asec", "arcsec":
			if arg == 0 || math.Abs(arg) < 1 {
				return 0, fmt.Errorf("arcsec domain error")
			}
			return math.Acos(1 / arg), nil
		case "acsc", "arccsc":
			if arg == 0 || math.Abs(arg) < 1 {
				return 0, fmt.Errorf("arccsc domain error")
			}
			return math.Asin(1 / arg), nil
		default:
			return 0, fmt.Errorf("numeric root-finding does not support function %s", name)
		}
	default:
		return 0, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func evalNumericExprInterval(expr ast.Expr, variable string, iv realInterval) (realInterval, error) {
	switch n := expr.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return realInterval{Lo: 0, Hi: 0, Valid: true}, nil
		}
		v, _ := n.Value.Float64()
		return realInterval{Lo: v, Hi: v, Valid: true}, nil
	case *ast.Symbol:
		if n == nil {
			return realInterval{}, fmt.Errorf("invalid symbol")
		}
		name := strings.ToLower(strings.TrimSpace(n.Name))
		switch name {
		case strings.ToLower(variable):
			return iv, nil
		case "pi":
			return realInterval{Lo: math.Pi, Hi: math.Pi, Valid: true}, nil
		case "e":
			return realInterval{Lo: math.E, Hi: math.E, Valid: true}, nil
		default:
			return realInterval{}, fmt.Errorf("interval evaluation does not support symbol %q", n.Name)
		}
	case *ast.UnaryExpr:
		v, err := evalNumericExprInterval(n.Expr, variable, iv)
		if err != nil {
			return realInterval{}, err
		}
		switch n.Op {
		case ast.UnaryPlus:
			return v, nil
		case ast.UnaryMinus:
			return realInterval{Lo: -v.Hi, Hi: -v.Lo, Valid: v.Valid}, nil
		default:
			return realInterval{}, fmt.Errorf("unsupported unary operator")
		}
	case *ast.BinaryExpr:
		left, err := evalNumericExprInterval(n.Left, variable, iv)
		if err != nil {
			return realInterval{}, err
		}
		right, err := evalNumericExprInterval(n.Right, variable, iv)
		if err != nil {
			return realInterval{}, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return realInterval{Lo: left.Lo + right.Lo, Hi: left.Hi + right.Hi, Valid: true}, nil
		case ast.BinarySub:
			return realInterval{Lo: left.Lo - right.Hi, Hi: left.Hi - right.Lo, Valid: true}, nil
		case ast.BinaryMul:
			cands := []float64{
				left.Lo * right.Lo,
				left.Lo * right.Hi,
				left.Hi * right.Lo,
				left.Hi * right.Hi,
			}
			return realInterval{Lo: minFloatSlice(cands), Hi: maxFloatSlice(cands), Valid: true}, nil
		case ast.BinaryDiv:
			if right.Lo <= 0 && right.Hi >= 0 {
				return realInterval{}, fmt.Errorf("division interval crosses zero")
			}
			recip := realInterval{Lo: 1 / right.Hi, Hi: 1 / right.Lo, Valid: true}
			if recip.Lo > recip.Hi {
				recip.Lo, recip.Hi = recip.Hi, recip.Lo
			}
			cands := []float64{
				left.Lo * recip.Lo,
				left.Lo * recip.Hi,
				left.Hi * recip.Lo,
				left.Hi * recip.Hi,
			}
			return realInterval{Lo: minFloatSlice(cands), Hi: maxFloatSlice(cands), Valid: true}, nil
		case ast.BinaryPow:
			expInterval, err := evalNumericExprInterval(n.Right, variable, iv)
			if err != nil {
				return realInterval{}, err
			}
			return evalNumericPowInterval(n.Left, n.Right, left, expInterval, variable, iv)
		default:
			return realInterval{}, fmt.Errorf("unsupported binary operator")
		}
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 {
			return realInterval{}, fmt.Errorf("invalid function call")
		}
		arg, err := evalNumericExprInterval(n.Args[0], variable, iv)
		if err != nil {
			return realInterval{}, err
		}
		name := strings.ToLower(strings.TrimSpace(n.Callee.Name))
		switch name {
		case "abs", "modulus":
			if arg.Lo <= 0 && arg.Hi >= 0 {
				return realInterval{Lo: 0, Hi: math.Max(-arg.Lo, arg.Hi), Valid: true}, nil
			}
			return realInterval{Lo: math.Min(math.Abs(arg.Lo), math.Abs(arg.Hi)), Hi: math.Max(math.Abs(arg.Lo), math.Abs(arg.Hi)), Valid: true}, nil
		case "sgn", "sign":
			switch {
			case arg.Lo > 0:
				return realInterval{Lo: 1, Hi: 1, Valid: true}, nil
			case arg.Hi < 0:
				return realInterval{Lo: -1, Hi: -1, Valid: true}, nil
			default:
				return realInterval{Lo: -1, Hi: 1, Valid: true}, nil
			}
		case "sqrt":
			if arg.Lo < 0 {
				return realInterval{}, fmt.Errorf("sqrt interval crosses negative values")
			}
			return realInterval{Lo: math.Sqrt(arg.Lo), Hi: math.Sqrt(arg.Hi), Valid: true}, nil
		case "exp":
			return realInterval{Lo: math.Exp(arg.Lo), Hi: math.Exp(arg.Hi), Valid: true}, nil
		case "log", "ln":
			if arg.Lo <= 0 {
				return realInterval{}, fmt.Errorf("log interval crosses non-positive values")
			}
			return realInterval{Lo: math.Log(arg.Lo), Hi: math.Log(arg.Hi), Valid: true}, nil
		case "sin":
			return sinInterval(arg), nil
		case "cos":
			return cosInterval(arg), nil
		case "tan":
			return tanInterval(arg)
		case "arctan", "atan":
			return realInterval{Lo: math.Atan(arg.Lo), Hi: math.Atan(arg.Hi), Valid: true}, nil
		case "arcsin", "asin":
			if arg.Lo < -1 || arg.Hi > 1 {
				return realInterval{}, fmt.Errorf("arcsin interval leaves [-1,1]")
			}
			return realInterval{Lo: math.Asin(arg.Lo), Hi: math.Asin(arg.Hi), Valid: true}, nil
		case "arccos", "acos":
			if arg.Lo < -1 || arg.Hi > 1 {
				return realInterval{}, fmt.Errorf("arccos interval leaves [-1,1]")
			}
			return realInterval{Lo: math.Acos(arg.Hi), Hi: math.Acos(arg.Lo), Valid: true}, nil
		default:
			return realInterval{}, fmt.Errorf("interval evaluation does not support function %s", name)
		}
	default:
		return realInterval{}, fmt.Errorf("unsupported expression type %T", expr)
	}
}

func evalNumericExprIntervalRefined(expr ast.Expr, variable string, iv realInterval, depth int) (realInterval, error) {
	base, err := evalNumericExprInterval(expr, variable, iv)
	if err != nil {
		return realInterval{}, err
	}
	if depth <= 0 || !base.Valid || iv.Hi-iv.Lo <= 1e-9 {
		return base, nil
	}
	mid := iv.Lo + (iv.Hi-iv.Lo)/2
	if !(mid > iv.Lo && mid < iv.Hi) {
		return base, nil
	}
	left, err := evalNumericExprIntervalRefined(expr, variable, realInterval{Lo: iv.Lo, Hi: mid, Valid: true}, depth-1)
	if err != nil {
		return base, nil
	}
	right, err := evalNumericExprIntervalRefined(expr, variable, realInterval{Lo: mid, Hi: iv.Hi, Valid: true}, depth-1)
	if err != nil {
		return base, nil
	}
	return realInterval{
		Lo:    math.Min(left.Lo, right.Lo),
		Hi:    math.Max(left.Hi, right.Hi),
		Valid: true,
	}, nil
}

func evalNumericPowInterval(baseExpr, expExpr ast.Expr, base realInterval, exponent realInterval, variable string, iv realInterval) (realInterval, error) {
	if rat, ok := evalNumericRat(expExpr); ok && rat != nil {
		if rat.IsInt() {
			n := int(rat.Num().Int64())
			return intervalPowInt(base, n)
		}
		if rat.Cmp(big.NewRat(1, 2)) == 0 {
			if base.Lo < 0 {
				return realInterval{}, fmt.Errorf("sqrt interval crosses negative values")
			}
			return realInterval{Lo: math.Sqrt(base.Lo), Hi: math.Sqrt(base.Hi), Valid: true}, nil
		}
	}
	if base.Lo == base.Hi && base.Lo > 0 {
		lo := math.Pow(base.Lo, exponent.Lo)
		hi := math.Pow(base.Lo, exponent.Hi)
		if lo <= hi {
			return realInterval{Lo: lo, Hi: hi, Valid: true}, nil
		}
		return realInterval{Lo: hi, Hi: lo, Valid: true}, nil
	}
	return realInterval{}, fmt.Errorf("interval power supports integer exponents and 1/2 only")
}

func intervalPowInt(base realInterval, n int) (realInterval, error) {
	if n == 0 {
		return realInterval{Lo: 1, Hi: 1, Valid: true}, nil
	}
	if n < 0 {
		if base.Lo <= 0 && base.Hi >= 0 {
			return realInterval{}, fmt.Errorf("negative integer power interval crosses zero")
		}
		pos, err := intervalPowInt(base, -n)
		if err != nil {
			return realInterval{}, err
		}
		recip := realInterval{Lo: 1 / pos.Hi, Hi: 1 / pos.Lo, Valid: true}
		if recip.Lo > recip.Hi {
			recip.Lo, recip.Hi = recip.Hi, recip.Lo
		}
		return recip, nil
	}
	if n%2 == 0 {
		loPow := math.Pow(base.Lo, float64(n))
		hiPow := math.Pow(base.Hi, float64(n))
		if base.Lo <= 0 && base.Hi >= 0 {
			return realInterval{Lo: 0, Hi: math.Max(loPow, hiPow), Valid: true}, nil
		}
		return realInterval{Lo: math.Min(loPow, hiPow), Hi: math.Max(loPow, hiPow), Valid: true}, nil
	}
	return realInterval{Lo: math.Pow(base.Lo, float64(n)), Hi: math.Pow(base.Hi, float64(n)), Valid: true}, nil
}

func sinInterval(iv realInterval) realInterval {
	if iv.Hi-iv.Lo >= 2*math.Pi {
		return realInterval{Lo: -1, Hi: 1, Valid: true}
	}
	values := []float64{math.Sin(iv.Lo), math.Sin(iv.Hi)}
	startK := int(math.Ceil((iv.Lo - math.Pi/2) / (2 * math.Pi)))
	endK := int(math.Floor((iv.Hi - math.Pi/2) / (2 * math.Pi)))
	for k := startK; k <= endK; k++ {
		values = append(values, 1)
	}
	startK = int(math.Ceil((iv.Lo - 3*math.Pi/2) / (2 * math.Pi)))
	endK = int(math.Floor((iv.Hi - 3*math.Pi/2) / (2 * math.Pi)))
	for k := startK; k <= endK; k++ {
		values = append(values, -1)
	}
	return realInterval{Lo: minFloatSlice(values), Hi: maxFloatSlice(values), Valid: true}
}

func cosInterval(iv realInterval) realInterval {
	if iv.Hi-iv.Lo >= 2*math.Pi {
		return realInterval{Lo: -1, Hi: 1, Valid: true}
	}
	values := []float64{math.Cos(iv.Lo), math.Cos(iv.Hi)}
	startK := int(math.Ceil(iv.Lo / (2 * math.Pi)))
	endK := int(math.Floor(iv.Hi / (2 * math.Pi)))
	for k := startK; k <= endK; k++ {
		values = append(values, 1)
	}
	startK = int(math.Ceil((iv.Lo - math.Pi) / (2 * math.Pi)))
	endK = int(math.Floor((iv.Hi - math.Pi) / (2 * math.Pi)))
	for k := startK; k <= endK; k++ {
		values = append(values, -1)
	}
	return realInterval{Lo: minFloatSlice(values), Hi: maxFloatSlice(values), Valid: true}
}

func tanInterval(iv realInterval) (realInterval, error) {
	left := (iv.Lo - math.Pi/2) / math.Pi
	right := (iv.Hi - math.Pi/2) / math.Pi
	if math.Ceil(left) <= math.Floor(right) {
		return realInterval{}, fmt.Errorf("tan interval crosses an asymptote")
	}
	a := math.Tan(iv.Lo)
	b := math.Tan(iv.Hi)
	if a <= b {
		return realInterval{Lo: a, Hi: b, Valid: true}, nil
	}
	return realInterval{Lo: b, Hi: a, Valid: true}, nil
}

func minFloatSlice(vals []float64) float64 {
	m := vals[0]
	for _, v := range vals[1:] {
		if v < m {
			m = v
		}
	}
	return m
}

func maxFloatSlice(vals []float64) float64 {
	m := vals[0]
	for _, v := range vals[1:] {
		if v > m {
			m = v
		}
	}
	return m
}

func fixedPointIterate(g func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	for i := 1; i <= maxIter; i++ {
		p, err := g(p0)
		if err != nil {
			return nil, fmt.Errorf("fixed_point could not evaluate g(p0): %w", err)
		}
		if math.Abs(p-p0) < tol {
			gp, err := g(p)
			if err != nil {
				return nil, fmt.Errorf("fixed_point could not evaluate g(p): %w", err)
			}
			return &numericRootResult{Approximation: p, Value: gp - p, Iterations: i}, nil
		}
		p0 = p
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

// Aitken's Δ² method is applied directly to the sliding fixed-point sequence
// p_n, p_{n+1}=g(p_n), p_{n+2}=g(p_{n+1}), matching the source discussion
// before Steffensen's restarted acceleration.
func aitkenDelta2Iterate(g func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	p1, err := g(p0)
	if err != nil {
		return nil, fmt.Errorf("aitken_delta2 could not evaluate g(p0): %w", err)
	}
	p2, err := g(p1)
	if err != nil {
		return nil, fmt.Errorf("aitken_delta2 could not evaluate g(g(p0)): %w", err)
	}
	var prevHat float64
	hasPrev := false
	for i := 1; i <= maxIter; i++ {
		hat, ok := aitkenDelta2Step(p0, p1, p2)
		if !ok {
			return nil, fmt.Errorf("aitken_delta2 encountered Δ² p_n = 0")
		}
		if hasPrev && math.Abs(hat-prevHat) < tol {
			ghat, err := g(hat)
			if err != nil {
				return nil, fmt.Errorf("aitken_delta2 could not evaluate g(p): %w", err)
			}
			return &numericRootResult{Approximation: hat, Value: ghat - hat, Iterations: i}, nil
		}
		prevHat = hat
		hasPrev = true
		p0, p1 = p1, p2
		p2, err = g(p1)
		if err != nil {
			return nil, fmt.Errorf("aitken_delta2 could not evaluate next fixed-point iterate: %w", err)
		}
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func steffensenIterate(g func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	for i := 1; i <= maxIter; i++ {
		p1, err := g(p0)
		if err != nil {
			return nil, fmt.Errorf("steffensen could not evaluate g(p0): %w", err)
		}
		p2, err := g(p1)
		if err != nil {
			return nil, fmt.Errorf("steffensen could not evaluate g(g(p0)): %w", err)
		}
		p, ok := aitkenDelta2Step(p0, p1, p2)
		if !ok {
			// Source algorithm terminates and selects p2^(n-1) as the best approximation.
			gp2, err := g(p2)
			if err != nil {
				return nil, fmt.Errorf("steffensen could not evaluate g(p2): %w", err)
			}
			return &numericRootResult{Approximation: p2, Value: gp2 - p2, Iterations: i}, nil
		}
		if math.Abs(p-p0) < tol {
			gp, err := g(p)
			if err != nil {
				return nil, fmt.Errorf("steffensen could not evaluate g(p): %w", err)
			}
			return &numericRootResult{Approximation: p, Value: gp - p, Iterations: i}, nil
		}
		p0 = p
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func aitkenDelta2Step(p0, p1, p2 float64) (float64, bool) {
	den := p2 - 2*p1 + p0
	if almostZero(den) {
		return 0, false
	}
	delta := p1 - p0
	return p0 - delta*delta/den, true
}

func fixedPointDiagnostic(expr, variable string, a, b, p0 float64) (*fixedPointDiagnosticResult, error) {
	if !(a < b) {
		return nil, fmt.Errorf("fixed_point_diagnostic requires a < b")
	}
	gAST, g, err := compileNumericFunction1DAST(expr, variable)
	if err != nil {
		return nil, err
	}
	derivative, err := DifferentiateString(expr, variable)
	if err != nil {
		return nil, fmt.Errorf("could not differentiate iteration function: %w", err)
	}
	if simplified, err := SimplifyStringWithRenderMode(derivative, variable, OutputSyntaxText); err == nil && strings.TrimSpace(simplified) != "" {
		derivative = simplified
	}
	dAST, err := parseStandaloneExpr(derivative)
	if err != nil {
		return nil, fmt.Errorf("could not parse derivative: %w", err)
	}
	dAST = normalizeStandaloneExpr(dAST, variable)
	iv := realInterval{Lo: a, Hi: b, Valid: true}
	image, err := evalNumericExprIntervalRefined(gAST, variable, iv, 8)
	if err != nil {
		return nil, fmt.Errorf("could not evaluate g on interval: %w", err)
	}
	dImage, err := evalNumericExprIntervalRefined(dAST, variable, iv, 8)
	if err != nil {
		return nil, fmt.Errorf("could not evaluate g' on interval: %w", err)
	}
	k := math.Max(math.Abs(dImage.Lo), math.Abs(dImage.Hi))
	maps := image.Lo >= a && image.Hi <= b
	p0In := p0 >= a && p0 <= b
	theorem := maps && k < 1
	res := &fixedPointDiagnosticResult{
		ImageLo:             image.Lo,
		ImageHi:             image.Hi,
		K:                   k,
		MapsInterval:        maps,
		P0InInterval:        p0In,
		Theorem24Guaranteed: theorem,
	}
	if theorem && p0In {
		f25 := math.Max(p0-a, b-p0)
		res.Corollary25Factor = &f25
		p1, err := g(p0)
		if err == nil {
			f26 := math.Abs(p1-p0) / (1 - k)
			res.Corollary26Factor = &f26
		}
	}
	return res, nil
}

func bisectionRoot(f func(float64) (float64, error), a, b, tol float64, maxIter int) (*numericRootResult, error) {
	if !(a < b) {
		return nil, fmt.Errorf("bisection requires a < b")
	}
	fa, err := f(a)
	if err != nil {
		return nil, fmt.Errorf("bisection could not evaluate f(a): %w", err)
	}
	signA, err := rootSign(fa)
	if err != nil {
		return nil, fmt.Errorf("bisection f(a): %w", err)
	}
	fb, err := f(b)
	if err != nil {
		return nil, fmt.Errorf("bisection could not evaluate f(b): %w", err)
	}
	signB, err := rootSign(fb)
	if err != nil {
		return nil, fmt.Errorf("bisection f(b): %w", err)
	}
	if signA == 0 {
		return &numericRootResult{Approximation: a, Value: fa, Iterations: 0}, nil
	}
	if signB == 0 {
		return &numericRootResult{Approximation: b, Value: fb, Iterations: 0}, nil
	}
	if signA == signB {
		return nil, fmt.Errorf("bisection requires f(a) and f(b) to have opposite signs")
	}
	for i := 1; i <= maxIter; i++ {
		p := a + (b-a)/2
		fp, err := f(p)
		if err != nil {
			return nil, fmt.Errorf("bisection could not evaluate f(p): %w", err)
		}
		signP, err := rootSign(fp)
		if err != nil {
			return nil, fmt.Errorf("bisection f(p): %w", err)
		}
		if signP == 0 || (b-a)/2 < tol {
			return &numericRootResult{Approximation: p, Value: fp, Iterations: i}, nil
		}
		if signA == signP {
			a = p
			fa = fp
			signA = signP
		} else {
			b = p
		}
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func newtonRoot(f, df func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	for i := 1; i <= maxIter; i++ {
		f0, err := f(p0)
		if err != nil {
			return nil, fmt.Errorf("newton could not evaluate f(p0): %w", err)
		}
		df0, err := df(p0)
		if err != nil {
			return nil, fmt.Errorf("newton could not evaluate f'(p0): %w", err)
		}
		if almostZero(df0) {
			return nil, fmt.Errorf("newton encountered f'(p) = 0")
		}
		p := p0 - f0/df0
		if math.Abs(p-p0) < tol {
			fp, err := f(p)
			if err != nil {
				return nil, fmt.Errorf("newton could not evaluate f(p): %w", err)
			}
			if err := validateRealRootResidual("newton", fp, tol); err != nil {
				return nil, err
			}
			return &numericRootResult{Approximation: p, Value: fp, Iterations: i}, nil
		}
		p0 = p
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func correctedNewtonMultipleRoot(f, df func(float64) (float64, error), p0 float64, multiplicity int, tol float64, maxIter int) (*numericRootResult, error) {
	if multiplicity <= 0 {
		return nil, fmt.Errorf("multiplicity must be positive")
	}
	p := p0
	for i := 1; i <= maxIter; i++ {
		fp, err := f(p)
		if err != nil {
			return nil, err
		}
		dfp, err := df(p)
		if err != nil {
			return nil, err
		}
		if dfp == 0 {
			return nil, fmt.Errorf("multiple-root Newton encountered zero derivative")
		}
		step := float64(multiplicity) * fp / dfp
		p -= step
		fpNext, err := f(p)
		if err != nil {
			return nil, err
		}
		if math.Abs(step) <= tol || math.Abs(fpNext) <= tol {
			return &numericRootResult{Approximation: p, Value: fpNext, Iterations: i}, nil
		}
	}
	return nil, fmt.Errorf("multiple-root Newton failed after N0 iterations, N0 = %d", maxIter)
}

func schroderMultipleRoot(f, df, d2f func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	p := p0
	for i := 1; i <= maxIter; i++ {
		fp, err := f(p)
		if err != nil {
			return nil, err
		}
		dfp, err := df(p)
		if err != nil {
			return nil, err
		}
		d2fp, err := d2f(p)
		if err != nil {
			return nil, err
		}
		denom := dfp*dfp - fp*d2fp
		if denom == 0 {
			return nil, fmt.Errorf("Schroder method encountered zero denominator")
		}
		step := (fp * dfp) / denom
		p -= step
		fpNext, err := f(p)
		if err != nil {
			return nil, err
		}
		if math.Abs(step) <= tol || math.Abs(fpNext) <= tol {
			return &numericRootResult{Approximation: p, Value: fpNext, Iterations: i}, nil
		}
	}
	return nil, fmt.Errorf("Schroder method failed after N0 iterations, N0 = %d", maxIter)
}

func estimateMultiplicityNewton(f, df func(float64) (float64, error), p0, tol float64, maxIter int) (*numericMultiplicityEstimateResult, error) {
	p := p0
	var lastEta float64
	var haveLast bool
	var lastRho float64
	var haveRho bool
	result := &numericMultiplicityEstimateResult{Approximation: p0}
	for i := 1; i <= maxIter; i++ {
		fp, err := f(p)
		if err != nil {
			return nil, err
		}
		dfp, err := df(p)
		if err != nil {
			return nil, err
		}
		if dfp == 0 {
			return nil, fmt.Errorf("multiplicity estimate encountered zero derivative")
		}
		eta := -fp / dfp
		pNext := p + eta
		fpNext, err := f(pNext)
		if err != nil {
			return nil, err
		}
		result.Approximation = pNext
		result.Value = fpNext
		result.Iterations = i
		if haveLast && math.Abs(lastEta) > tol {
			rho := eta / lastEta
			result.Rho = rho
			if math.Abs(1-rho) > tol {
				result.Estimate = 1 / (1 - rho)
				result.Multiplicity = int(math.Round(result.Estimate))
			}
			if math.Abs(fpNext) <= tol && result.Multiplicity > 0 {
				return result, nil
			}
			if haveRho && math.Abs(rho-lastRho) <= tol && result.Multiplicity > 0 {
				return result, nil
			}
			lastRho = rho
			haveRho = true
		}
		haveLast = true
		lastEta = eta
		p = pNext
	}
	if result.Multiplicity > 0 {
		return result, nil
	}
	return nil, fmt.Errorf("multiplicity estimate failed after N0 iterations, N0 = %d", maxIter)
}

func aitkenMultipleNewtonRoot(f, df func(float64) (float64, error), p0, tol float64, maxIter int) (*numericRootResult, error) {
	p := p0
	for i := 1; i <= maxIter; i++ {
		x1, err := singleNewtonStep(f, df, p)
		if err != nil {
			return nil, err
		}
		x2, err := singleNewtonStep(f, df, x1)
		if err != nil {
			return nil, err
		}
		denom := x2 - 2*x1 + p
		if math.Abs(denom) <= tol {
			return nil, fmt.Errorf("Aitken-accelerated Newton encountered zero denominator")
		}
		pHat := p - math.Pow(x1-p, 2)/denom
		fpHat, err := f(pHat)
		if err != nil {
			return nil, err
		}
		if math.Abs(pHat-p) <= tol || math.Abs(fpHat) <= tol {
			return &numericRootResult{Approximation: pHat, Value: fpHat, Iterations: i}, nil
		}
		p = pHat
	}
	return nil, fmt.Errorf("Aitken-accelerated Newton failed after N0 iterations, N0 = %d", maxIter)
}

func singleNewtonStep(f, df func(float64) (float64, error), p float64) (float64, error) {
	fp, err := f(p)
	if err != nil {
		return 0, err
	}
	dfp, err := df(p)
	if err != nil {
		return 0, err
	}
	if dfp == 0 {
		return 0, fmt.Errorf("Newton step encountered zero derivative")
	}
	return p - fp/dfp, nil
}

func secantRoot(f func(float64) (float64, error), p0, p1, tol float64, maxIter int) (*numericRootResult, error) {
	q0, err := f(p0)
	if err != nil {
		return nil, fmt.Errorf("secant could not evaluate f(p0): %w", err)
	}
	q1, err := f(p1)
	if err != nil {
		return nil, fmt.Errorf("secant could not evaluate f(p1): %w", err)
	}
	for i := 2; i <= maxIter; i++ {
		den := q1 - q0
		if almostZero(den) {
			return nil, fmt.Errorf("secant encountered q1 - q0 = 0")
		}
		p := p1 - q1*(p1-p0)/den
		if math.Abs(p-p1) < tol {
			fp, err := f(p)
			if err != nil {
				return nil, fmt.Errorf("secant could not evaluate f(p): %w", err)
			}
			if err := validateRealRootResidual("secant", fp, tol); err != nil {
				return nil, err
			}
			return &numericRootResult{Approximation: p, Value: fp, Iterations: i}, nil
		}
		p0 = p1
		q0 = q1
		p1 = p
		q1, err = f(p1)
		if err != nil {
			return nil, fmt.Errorf("secant could not evaluate f(p): %w", err)
		}
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func falsePositionRoot(f func(float64) (float64, error), p0, p1, tol float64, maxIter int) (*numericRootResult, error) {
	q0, err := f(p0)
	if err != nil {
		return nil, fmt.Errorf("false_position could not evaluate f(p0): %w", err)
	}
	sign0, err := rootSign(q0)
	if err != nil {
		return nil, fmt.Errorf("false_position f(p0): %w", err)
	}
	q1, err := f(p1)
	if err != nil {
		return nil, fmt.Errorf("false_position could not evaluate f(p1): %w", err)
	}
	sign1, err := rootSign(q1)
	if err != nil {
		return nil, fmt.Errorf("false_position f(p1): %w", err)
	}
	if sign0 == 0 {
		return &numericRootResult{Approximation: p0, Value: q0, Iterations: 0}, nil
	}
	if sign1 == 0 {
		return &numericRootResult{Approximation: p1, Value: q1, Iterations: 0}, nil
	}
	if sign0 == sign1 {
		return nil, fmt.Errorf("false_position requires f(p0) and f(p1) to have opposite signs")
	}
	for i := 2; i <= maxIter; i++ {
		den := q1 - q0
		if almostZero(den) {
			return nil, fmt.Errorf("false_position encountered q1 - q0 = 0")
		}
		p := p1 - q1*(p1-p0)/den
		if math.Abs(p-p1) < tol {
			fp, err := f(p)
			if err != nil {
				return nil, fmt.Errorf("false_position could not evaluate f(p): %w", err)
			}
			if err := validateRealRootResidual("false_position", fp, tol); err != nil {
				return nil, err
			}
			return &numericRootResult{Approximation: p, Value: fp, Iterations: i}, nil
		}
		q, err := f(p)
		if err != nil {
			return nil, fmt.Errorf("false_position could not evaluate f(p): %w", err)
		}
		signQ, err := rootSign(q)
		if err != nil {
			return nil, fmt.Errorf("false_position f(p): %w", err)
		}
		if signQ != 0 && signQ*sign1 < 0 {
			p0 = p1
			q0 = q1
		}
		p1 = p
		q1 = q
		sign1 = signQ
	}
	return nil, fmt.Errorf("method failed after N0 iterations, N0 = %d", maxIter)
}

func rootSign(v float64) (int, error) {
	const tol = 1e-14
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return 0, fmt.Errorf("function value is not finite")
	}
	if math.Abs(v) <= tol {
		return 0, nil
	}
	if v < 0 {
		return -1, nil
	}
	return 1, nil
}

func validateRealRootResidual(method string, fp, tol float64) error {
	if math.IsNaN(fp) || math.IsInf(fp, 0) {
		return fmt.Errorf("%s produced a non-finite residual", method)
	}
	if math.Abs(fp) > tol {
		return fmt.Errorf("%s step stagnated before residual was small: f(p) = %g", method, fp)
	}
	return nil
}

func formatNumericRootResultString(res *numericRootResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{p = %s, f(p) = %s, iterations = %d}",
		formatEigenFloat(res.Approximation, decimalPlaces),
		formatEigenFloat(res.Value, decimalPlaces),
		res.Iterations,
	)
}

func formatNumericMultiplicityEstimateResultString(res *numericMultiplicityEstimateResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{m = %d, m_hat = %s, rho = %s, p = %s, f(p) = %s, iterations = %d}",
		res.Multiplicity,
		formatEigenFloat(res.Estimate, decimalPlaces),
		formatEigenFloat(res.Rho, decimalPlaces),
		formatEigenFloat(res.Approximation, decimalPlaces),
		formatEigenFloat(res.Value, decimalPlaces),
		res.Iterations,
	)
}

func formatPolynomialStoppingResultString(boundLabel string, res *numericPolynomialStoppingResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{|p| = %s, %s = %s, stop = %t, beta = %s, t = %d}",
		formatEigenFloat(res.Value, decimalPlaces),
		boundLabel,
		formatEigenFloat(res.Bound, decimalPlaces),
		res.Stop,
		formatEigenFloat(res.Base, decimalPlaces),
		res.Digits,
	)
}

func formatIgarashiResultString(res *numericIgarashiResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{A = %s, B = %s, R = %s, digits_f = %s, step_error = %s, stop = %t}",
		formatEigenFloat(res.A, decimalPlaces),
		formatEigenFloat(res.B, decimalPlaces),
		formatEigenFloat(res.R, decimalPlaces),
		formatEigenFloat(res.DigitsF, decimalPlaces),
		formatEigenFloat(res.StepError, decimalPlaces),
		res.Stop,
	)
}

func formatGarwickResultString(res *numericGarwickResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{delta = %s, delta_prev = %s, entered = %t, stop = %t, error_estimate = %s, index = %d}",
		formatEigenFloat(res.Delta, decimalPlaces),
		formatEigenFloat(res.PreviousDelta, decimalPlaces),
		res.EnteredPhase,
		res.Stop,
		formatEigenFloat(res.ErrorEstimate, decimalPlaces),
		res.Index,
	)
}

func formatPresicSafeStartResultString(res *numericPresicSafeStartResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{z0 = %s, f(z0) = %s, f'(z0) = %s, h0 = %s, M = %s, lhs = %s, rhs = %s, q = %s, r = %s, safe = %t}",
		formatComplexFloat(res.Point, decimalPlaces),
		formatComplexFloat(res.Value, decimalPlaces),
		formatComplexFloat(res.Derivative, decimalPlaces),
		formatComplexFloat(res.H0, decimalPlaces),
		formatEigenFloat(res.M, decimalPlaces),
		formatEigenFloat(res.LHS, decimalPlaces),
		formatEigenFloat(res.RHS, decimalPlaces),
		formatEigenFloat(res.Q, decimalPlaces),
		formatEigenFloat(res.R, decimalPlaces),
		res.Safe,
	)
}

func formatSmaleAlphaResultString(res *numericSmaleAlphaResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("z0 = %s", formatComplexFloat(res.Point, decimalPlaces)),
		fmt.Sprintf("alpha = %s", formatEigenFloat(res.Alpha, decimalPlaces)),
		fmt.Sprintf("alpha0 = %s", formatEigenFloat(res.Alpha0, decimalPlaces)),
		fmt.Sprintf("bound = %s", formatEigenFloat(res.Bound, decimalPlaces)),
		fmt.Sprintf("theorem_a = %t", res.TheoremASafe),
		fmt.Sprintf("theorem_b = %t", res.TheoremBSafe),
		fmt.Sprintf("approximate_zero = %t", res.ApproximateZero),
		fmt.Sprintf("wang_han = %t", res.WangHanSafe),
	}
	if res.WangHanSafe {
		parts = append(parts,
			fmt.Sprintf("K = %s", formatEigenFloat(res.WangHanK, decimalPlaces)),
			fmt.Sprintf("eta = %s", formatEigenFloat(res.WangHanEta, decimalPlaces)),
			fmt.Sprintf("q = %s", formatEigenFloat(res.WangHanQ, decimalPlaces)),
		)
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatShawTraubResultString(res *numericShawTraubResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	actual := make([]string, len(res.Derivatives))
	scaled := make([]string, len(res.Scaled))
	for i := range res.Derivatives {
		actual[i] = formatComplexFloat(res.Derivatives[i], decimalPlaces)
		scaled[i] = formatComplexFloat(res.Scaled[i], decimalPlaces)
	}
	return fmt.Sprintf("{z = %s, derivatives = [%s], scaled = [%s]}",
		formatComplexFloat(res.Point, decimalPlaces),
		strings.Join(actual, ", "),
		strings.Join(scaled, ", "),
	)
}

func formatFixedPointResultString(res *numericRootResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{p = %s, g(p)-p = %s, iterations = %d}",
		formatEigenFloat(res.Approximation, decimalPlaces),
		formatEigenFloat(res.Value, decimalPlaces),
		res.Iterations,
	)
}

func formatFixedPointDiagnosticString(res *fixedPointDiagnosticResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := []string{
		fmt.Sprintf("image = [%s, %s]", formatEigenFloat(res.ImageLo, decimalPlaces), formatEigenFloat(res.ImageHi, decimalPlaces)),
		fmt.Sprintf("k = %s", formatEigenFloat(res.K, decimalPlaces)),
		fmt.Sprintf("maps_interval = %t", res.MapsInterval),
		fmt.Sprintf("p0_in_interval = %t", res.P0InInterval),
		fmt.Sprintf("theorem_2_4 = %t", res.Theorem24Guaranteed),
	}
	if res.Corollary25Factor != nil {
		parts = append(parts, fmt.Sprintf("corollary_2_5_factor = %s", formatEigenFloat(*res.Corollary25Factor, decimalPlaces)))
	}
	if res.Corollary26Factor != nil {
		parts = append(parts, fmt.Sprintf("corollary_2_6_factor = %s", formatEigenFloat(*res.Corollary26Factor, decimalPlaces)))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func formatHornerResultString(res *numericHornerResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{x0 = %s, b = %s, q = %s, p = %s, dp = %s}",
		formatEigenFloat(res.X0, decimalPlaces),
		formatNumericVectorString(res.B, decimalPlaces),
		formatNumericVectorString(res.Quotient, decimalPlaces),
		formatEigenFloat(res.Value, decimalPlaces),
		formatEigenFloat(res.Derivative, decimalPlaces),
	)
}

func formatNumericComplexRootResultString(res *numericComplexRootResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{p = %s, f(p) = %s, iterations = %d}",
		formatComplexFloat(res.Approximation, decimalPlaces),
		formatComplexFloat(res.Value, decimalPlaces),
		res.Iterations,
	)
}

func formatComplexVectorString(v []complex128, decimalPlaces int) string {
	parts := make([]string, len(v))
	for i, value := range v {
		parts[i] = formatComplexFloat(value, decimalPlaces)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatNumericAllComplexRootsResultString(res *numericAllComplexRootsResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{roots = %s, max_residual = %s, max_correction = %s, iterations = %d}",
		formatComplexVectorString(res.Roots, decimalPlaces),
		formatEigenFloat(res.MaxResidual, decimalPlaces),
		formatEigenFloat(res.MaxCorrection, decimalPlaces),
		res.Iterations,
	)
}

func formatComplexFloat(z complex128, decimalPlaces int) string {
	re := real(z)
	im := imag(z)
	if math.Abs(re) < 1e-14 {
		re = 0
	}
	if math.Abs(im) < 1e-14 {
		im = 0
	}
	if im == 0 {
		return formatEigenFloat(re, decimalPlaces)
	}
	if re == 0 {
		return formatImaginaryFloat(im, decimalPlaces)
	}
	sign := " + "
	if im < 0 {
		sign = " - "
		im = -im
	}
	return formatEigenFloat(re, decimalPlaces) + sign + formatImaginaryFloat(im, decimalPlaces)
}

func formatImaginaryFloat(im float64, decimalPlaces int) string {
	if math.Abs(im-1) < 1e-14 {
		return "i"
	}
	return formatEigenFloat(im, decimalPlaces) + "*i"
}
