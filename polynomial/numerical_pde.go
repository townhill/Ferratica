package polynomial

import (
	"fmt"
	"math"
	"strings"
)

type numericParabolicGridResult struct {
	H      float64
	K      float64
	Lambda float64
	X      []float64
	Times  []float64
	W      [][]float64
}

type numericFiniteElementResult struct {
	Gamma []float64
	A     [][]float64
	B     []float64
	Basis [][][]float64
}

type numericPoissonResult struct {
	H          float64
	K          float64
	Lambda     float64
	Mu         float64
	X          []float64
	Y          []float64
	W          [][]float64
	Iterations int
}

func HeatForwardString(expr, lRaw, TRaw, alphaRaw, mRaw, NRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: heat_forward(f, l, T, alpha, m, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	l, err := parseStandalonePositiveFloat(lRaw)
	if err != nil {
		return "", fmt.Errorf("invalid endpoint l: %w", err)
	}
	T, err := parseStandalonePositiveFloat(TRaw)
	if err != nil {
		return "", fmt.Errorf("invalid maximum time T: %w", err)
	}
	alpha, err := parseStandalonePositiveFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	N, err := parseStandalonePositiveInt(NRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := heatForwardDifference(f, l, T, alpha, m, N)
	if err != nil {
		return "", err
	}
	return formatParabolicGridResultString(res, decimalPlaces), nil
}

func HeatCrankNicolsonString(expr, lRaw, TRaw, alphaRaw, mRaw, NRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: crank_nicolson(f, l, T, alpha, m, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	l, err := parseStandalonePositiveFloat(lRaw)
	if err != nil {
		return "", fmt.Errorf("invalid endpoint l: %w", err)
	}
	T, err := parseStandalonePositiveFloat(TRaw)
	if err != nil {
		return "", fmt.Errorf("invalid maximum time T: %w", err)
	}
	alpha, err := parseStandalonePositiveFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	N, err := parseStandalonePositiveInt(NRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := heatCrankNicolson(f, l, T, alpha, m, N)
	if err != nil {
		return "", err
	}
	return formatParabolicGridResultString(res, decimalPlaces), nil
}

func WaveEquationFDString(fRaw, gRaw, lRaw, TRaw, alphaRaw, mRaw, NRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: wave_equation_fd(f, g, l, T, alpha, m, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	l, err := parseStandalonePositiveFloat(lRaw)
	if err != nil {
		return "", fmt.Errorf("invalid endpoint l: %w", err)
	}
	T, err := parseStandalonePositiveFloat(TRaw)
	if err != nil {
		return "", fmt.Errorf("invalid maximum time T: %w", err)
	}
	alpha, err := parseStandalonePositiveFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	N, err := parseStandalonePositiveInt(NRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	f, err := compileNumericFunction1D(fRaw, variable)
	if err != nil {
		return "", err
	}
	g, err := compileNumericFunction1D(gRaw, variable)
	if err != nil {
		return "", err
	}
	res, err := waveEquationFiniteDifference(f, g, l, T, alpha, m, N)
	if err != nil {
		return "", err
	}
	return formatParabolicGridResultString(res, decimalPlaces), nil
}

func HeatBackwardString(expr, lRaw, TRaw, alphaRaw, mRaw, NRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: heat_backward(f, l, T, alpha, m, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	l, err := parseStandalonePositiveFloat(lRaw)
	if err != nil {
		return "", fmt.Errorf("invalid endpoint l: %w", err)
	}
	T, err := parseStandalonePositiveFloat(TRaw)
	if err != nil {
		return "", fmt.Errorf("invalid maximum time T: %w", err)
	}
	alpha, err := parseStandalonePositiveFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	N, err := parseStandalonePositiveInt(NRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	f, err := compileNumericFunction1D(expr, variable)
	if err != nil {
		return "", err
	}
	res, err := heatBackwardDifference(f, l, T, alpha, m, N)
	if err != nil {
		return "", err
	}
	return formatParabolicGridResultString(res, decimalPlaces), nil
}

func FiniteElementPDEString(pRaw, qRaw, rRaw, fRaw, gRaw, g1Raw, g2Raw, nodesRaw, trianglesRaw, s1NodesRaw, s2EdgesRaw string, decimalPlaces int) (string, error) {
	nodes, err := parseNodeMatrixLiteral(nodesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid nodes: %w", err)
	}
	triangles, err := parseIndexTriplesLiteral(trianglesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid triangles: %w", err)
	}
	s1Nodes, err := parseIndexVectorLiteral(s1NodesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid s1 node list: %w", err)
	}
	s2Edges, err := parseIndexPairsLiteral(s2EdgesRaw)
	if err != nil {
		return "", fmt.Errorf("invalid s2 edge list: %w", err)
	}
	p, err := compileNumericFunction2D(pRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid p(x,y): %w", err)
	}
	q, err := compileNumericFunction2D(qRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid q(x,y): %w", err)
	}
	r, err := compileNumericFunction2D(rRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid r(x,y): %w", err)
	}
	f, err := compileNumericFunction2D(fRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid f(x,y): %w", err)
	}
	g, err := compileNumericFunction2D(gRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid g(x,y): %w", err)
	}
	g1, err := compileNumericFunction2D(g1Raw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid g1(x,y): %w", err)
	}
	g2, err := compileNumericFunction2D(g2Raw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid g2(x,y): %w", err)
	}
	res, err := finiteElementPDE(p, q, r, f, g, g1, g2, nodes, triangles, s1Nodes, s2Edges)
	if err != nil {
		return "", err
	}
	return formatFiniteElementResultString(res, decimalPlaces), nil
}

func PoissonFDString(fRaw, leftRaw, rightRaw, bottomRaw, topRaw, aRaw, bRaw, cRaw, dRaw, nRaw, mRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: poisson_fd(f,g_left,g_right,g_bottom,g_top,a,b,c,d,n,m[,tol[,N]])")
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	c, err := parseStandaloneRealFloat(cRaw)
	if err != nil {
		return "", fmt.Errorf("invalid c: %w", err)
	}
	d, err := parseStandaloneRealFloat(dRaw)
	if err != nil {
		return "", fmt.Errorf("invalid d: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid n: %w", err)
	}
	m, err := parseStandalonePositiveInt(mRaw)
	if err != nil {
		return "", fmt.Errorf("invalid m: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(fRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid f(x,y): %w", err)
	}
	gLeft, err := compileNumericFunction2D(leftRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid left boundary: %w", err)
	}
	gRight, err := compileNumericFunction2D(rightRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid right boundary: %w", err)
	}
	gBottom, err := compileNumericFunction2D(bottomRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid bottom boundary: %w", err)
	}
	gTop, err := compileNumericFunction2D(topRaw, "x", "y")
	if err != nil {
		return "", fmt.Errorf("invalid top boundary: %w", err)
	}
	res, err := poissonFiniteDifference(f, gLeft, gRight, gBottom, gTop, a, b, c, d, n, m, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatPoissonResultString(res, decimalPlaces), nil
}

func heatBackwardDifference(f func(float64) (float64, error), l, T, alpha float64, m, N int) (*numericParabolicGridResult, error) {
	if f == nil {
		return nil, fmt.Errorf("initial condition must not be nil")
	}
	if !(l > 0) {
		return nil, fmt.Errorf("endpoint l must be > 0")
	}
	if !(T > 0) {
		return nil, fmt.Errorf("maximum time T must be > 0")
	}
	if !(alpha > 0) {
		return nil, fmt.Errorf("alpha must be > 0")
	}
	if m < 3 {
		return nil, fmt.Errorf("m must be at least 3")
	}
	if N < 1 {
		return nil, fmt.Errorf("N must be at least 1")
	}

	h := l / float64(m)
	k := T / float64(N)
	lambda := alpha * alpha * k / (h * h)
	nInterior := m - 1

	xNodes := make([]float64, m+1)
	for i := range xNodes {
		xNodes[i] = float64(i) * h
	}
	tNodes := make([]float64, N+1)
	for j := range tNodes {
		tNodes[j] = float64(j) * k
	}

	wInterior := make([]float64, nInterior)
	initialRow := make([]float64, m+1)
	for i := 1; i <= nInterior; i++ {
		val, err := f(float64(i) * h)
		if err != nil {
			return nil, fmt.Errorf("initial condition evaluation failed at x_%d: %w", i, err)
		}
		wInterior[i-1] = val
		initialRow[i] = val
	}

	lDiag := make([]float64, nInterior)
	uDiag := make([]float64, nInterior)
	lDiag[0] = 1 + 2*lambda
	uDiag[0] = -lambda / lDiag[0]
	for i := 1; i <= nInterior-2; i++ {
		lDiag[i] = 1 + 2*lambda + lambda*uDiag[i-1]
		uDiag[i] = -lambda / lDiag[i]
	}
	lDiag[nInterior-1] = 1 + 2*lambda + lambda*uDiag[nInterior-2]

	values := make([][]float64, N+1)
	values[0] = initialRow
	z := make([]float64, nInterior)
	for j := 1; j <= N; j++ {
		z[0] = wInterior[0] / lDiag[0]
		for i := 1; i < nInterior; i++ {
			z[i] = (wInterior[i] + lambda*z[i-1]) / lDiag[i]
		}
		wInterior[nInterior-1] = z[nInterior-1]
		for i := nInterior - 2; i >= 0; i-- {
			wInterior[i] = z[i] - uDiag[i]*wInterior[i+1]
		}

		row := make([]float64, m+1)
		for i := 1; i <= nInterior; i++ {
			row[i] = wInterior[i-1]
		}
		values[j] = row
	}

	return &numericParabolicGridResult{
		H:      h,
		K:      k,
		Lambda: lambda,
		X:      xNodes,
		Times:  tNodes,
		W:      values,
	}, nil
}

func heatForwardDifference(f func(float64) (float64, error), l, T, alpha float64, m, N int) (*numericParabolicGridResult, error) {
	if f == nil {
		return nil, fmt.Errorf("initial condition must not be nil")
	}
	if !(l > 0) {
		return nil, fmt.Errorf("endpoint l must be > 0")
	}
	if !(T > 0) {
		return nil, fmt.Errorf("maximum time T must be > 0")
	}
	if !(alpha > 0) {
		return nil, fmt.Errorf("alpha must be > 0")
	}
	if m < 2 {
		return nil, fmt.Errorf("m must be at least 2")
	}
	if N < 1 {
		return nil, fmt.Errorf("N must be at least 1")
	}

	h := l / float64(m)
	k := T / float64(N)
	lambda := alpha * alpha * k / (h * h)

	xNodes := make([]float64, m+1)
	for i := range xNodes {
		xNodes[i] = float64(i) * h
	}
	tNodes := make([]float64, N+1)
	for j := range tNodes {
		tNodes[j] = float64(j) * k
	}

	values := make([][]float64, N+1)
	values[0] = make([]float64, m+1)
	for i := 0; i <= m; i++ {
		x := float64(i) * h
		val, err := f(x)
		if err != nil {
			return nil, fmt.Errorf("initial condition evaluation failed at x_%d: %w", i, err)
		}
		values[0][i] = val
	}

	for j := 0; j < N; j++ {
		values[j+1] = make([]float64, m+1)
		values[j+1][0] = 0
		values[j+1][m] = 0
		for i := 1; i <= m-1; i++ {
			values[j+1][i] = (1-2*lambda)*values[j][i] + lambda*(values[j][i+1]+values[j][i-1])
		}
	}

	return &numericParabolicGridResult{
		H:      h,
		K:      k,
		Lambda: lambda,
		X:      xNodes,
		Times:  tNodes,
		W:      values,
	}, nil
}

func heatCrankNicolson(f func(float64) (float64, error), l, T, alpha float64, m, N int) (*numericParabolicGridResult, error) {
	if f == nil {
		return nil, fmt.Errorf("initial condition must not be nil")
	}
	if !(l > 0) {
		return nil, fmt.Errorf("endpoint l must be > 0")
	}
	if !(T > 0) {
		return nil, fmt.Errorf("maximum time T must be > 0")
	}
	if !(alpha > 0) {
		return nil, fmt.Errorf("alpha must be > 0")
	}
	if m < 3 {
		return nil, fmt.Errorf("m must be at least 3")
	}
	if N < 1 {
		return nil, fmt.Errorf("N must be at least 1")
	}

	h := l / float64(m)
	k := T / float64(N)
	lambda := alpha * alpha * k / (h * h)
	nInterior := m - 1

	xNodes := make([]float64, m+1)
	for i := range xNodes {
		xNodes[i] = float64(i) * h
	}
	tNodes := make([]float64, N+1)
	for j := range tNodes {
		tNodes[j] = float64(j) * k
	}

	wInterior := make([]float64, nInterior)
	initialRow := make([]float64, m+1)
	for i := 1; i <= nInterior; i++ {
		val, err := f(float64(i) * h)
		if err != nil {
			return nil, fmt.Errorf("initial condition evaluation failed at x_%d: %w", i, err)
		}
		wInterior[i-1] = val
		initialRow[i] = val
	}

	lDiag := make([]float64, nInterior)
	uDiag := make([]float64, nInterior)
	lDiag[0] = 1 + lambda
	uDiag[0] = -lambda / (2 * lDiag[0])
	for i := 1; i <= nInterior-2; i++ {
		lDiag[i] = 1 + lambda + lambda*uDiag[i-1]/2
		uDiag[i] = -lambda / (2 * lDiag[i])
	}
	lDiag[nInterior-1] = 1 + lambda + lambda*uDiag[nInterior-2]/2

	values := make([][]float64, N+1)
	values[0] = initialRow
	z := make([]float64, nInterior)
	for j := 1; j <= N; j++ {
		if nInterior == 0 {
			break
		}
		z[0] = ((1-lambda)*wInterior[0] + (lambda/2)*wInterior[1]) / lDiag[0]
		for i := 1; i < nInterior; i++ {
			right := 0.0
			if i+1 < nInterior {
				right = wInterior[i+1]
			}
			z[i] = ((1-lambda)*wInterior[i] + (lambda/2)*(right+wInterior[i-1]+z[i-1])) / lDiag[i]
		}
		wInterior[nInterior-1] = z[nInterior-1]
		for i := nInterior - 2; i >= 0; i-- {
			wInterior[i] = z[i] - uDiag[i]*wInterior[i+1]
		}

		row := make([]float64, m+1)
		for i := 1; i <= nInterior; i++ {
			row[i] = wInterior[i-1]
		}
		values[j] = row
	}

	return &numericParabolicGridResult{
		H:      h,
		K:      k,
		Lambda: lambda,
		X:      xNodes,
		Times:  tNodes,
		W:      values,
	}, nil
}

func waveEquationFiniteDifference(f, g func(float64) (float64, error), l, T, alpha float64, m, N int) (*numericParabolicGridResult, error) {
	if f == nil {
		return nil, fmt.Errorf("initial displacement must not be nil")
	}
	if g == nil {
		return nil, fmt.Errorf("initial velocity must not be nil")
	}
	if !(l > 0) {
		return nil, fmt.Errorf("endpoint l must be > 0")
	}
	if !(T > 0) {
		return nil, fmt.Errorf("maximum time T must be > 0")
	}
	if !(alpha > 0) {
		return nil, fmt.Errorf("alpha must be > 0")
	}
	if m < 2 {
		return nil, fmt.Errorf("m must be at least 2")
	}
	if N < 2 {
		return nil, fmt.Errorf("N must be at least 2")
	}

	h := l / float64(m)
	k := T / float64(N)
	lambda := k * alpha / h
	lambdaSq := lambda * lambda

	xNodes := make([]float64, m+1)
	for i := range xNodes {
		xNodes[i] = float64(i) * h
	}
	tNodes := make([]float64, N+1)
	for j := range tNodes {
		tNodes[j] = float64(j) * k
	}

	values := make([][]float64, N+1)
	values[0] = make([]float64, m+1)
	values[1] = make([]float64, m+1)
	for i := 0; i <= m; i++ {
		x := float64(i) * h
		fVal, err := f(x)
		if err != nil {
			return nil, fmt.Errorf("initial displacement evaluation failed at x_%d: %w", i, err)
		}
		values[0][i] = fVal
	}
	values[1][0] = 0
	values[1][m] = 0
	for i := 1; i <= m-1; i++ {
		x := float64(i) * h
		gVal, err := g(x)
		if err != nil {
			return nil, fmt.Errorf("initial velocity evaluation failed at x_%d: %w", i, err)
		}
		values[1][i] = (1-lambdaSq)*values[0][i] + (lambdaSq/2)*(values[0][i+1]+values[0][i-1]) + k*gVal
	}

	for j := 1; j <= N-1; j++ {
		values[j+1] = make([]float64, m+1)
		values[j+1][0] = 0
		values[j+1][m] = 0
		for i := 1; i <= m-1; i++ {
			values[j+1][i] = 2*(1-lambdaSq)*values[j][i] + lambdaSq*(values[j][i+1]+values[j][i-1]) - values[j-1][i]
		}
	}

	return &numericParabolicGridResult{
		H:      h,
		K:      k,
		Lambda: lambda,
		X:      xNodes,
		Times:  tNodes,
		W:      values,
	}, nil
}

func formatParabolicGridResultString(res *numericParabolicGridResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{h = %s, k = %s, lambda = %s, x = %s, t = %s, W = %s}",
		formatEigenFloat(res.H, decimalPlaces),
		formatEigenFloat(res.K, decimalPlaces),
		formatEigenFloat(res.Lambda, decimalPlaces),
		formatNumericVectorString(res.X, decimalPlaces),
		formatNumericVectorString(res.Times, decimalPlaces),
		formatNumericMatrixString(res.W, decimalPlaces),
	)
}

func formatPoissonResultString(res *numericPoissonResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	return fmt.Sprintf("{h = %s, k = %s, lambda = %s, mu = %s, x = %s, y = %s, W = %s, iterations = %d}",
		formatEigenFloat(res.H, decimalPlaces),
		formatEigenFloat(res.K, decimalPlaces),
		formatEigenFloat(res.Lambda, decimalPlaces),
		formatEigenFloat(res.Mu, decimalPlaces),
		formatNumericVectorString(res.X, decimalPlaces),
		formatNumericVectorString(res.Y, decimalPlaces),
		formatNumericMatrixString(res.W, decimalPlaces),
		res.Iterations,
	)
}

func formatFiniteElementResultString(res *numericFiniteElementResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	basisParts := make([]string, len(res.Basis))
	for i := range res.Basis {
		triples := make([]string, len(res.Basis[i]))
		for j := range res.Basis[i] {
			triples[j] = fmt.Sprintf("[%s, %s, %s]",
				formatEigenFloat(res.Basis[i][j][0], decimalPlaces),
				formatEigenFloat(res.Basis[i][j][1], decimalPlaces),
				formatEigenFloat(res.Basis[i][j][2], decimalPlaces))
		}
		basisParts[i] = "[" + strings.Join(triples, ", ") + "]"
	}
	return fmt.Sprintf("{gamma = %s, A = %s, b = %s, basis = [%s]}",
		formatNumericVectorString(res.Gamma, decimalPlaces),
		formatNumericMatrixString(res.A, decimalPlaces),
		formatNumericVectorString(res.B, decimalPlaces),
		strings.Join(basisParts, ", "))
}

func formatNumericVectorString(v []float64, decimalPlaces int) string {
	parts := make([]string, len(v))
	for i, value := range v {
		parts[i] = formatEigenFloat(value, decimalPlaces)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func parseNodeMatrixLiteral(raw string) ([][2]float64, error) {
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	nodes := make([][2]float64, len(rows))
	for i, row := range rows {
		if len(row) != 2 {
			return nil, fmt.Errorf("nodes must use [[x,y], ...] syntax")
		}
		nodes[i] = [2]float64{row[0], row[1]}
	}
	return nodes, nil
}

func parseIndexVectorLiteral(raw string) ([]int, error) {
	vec, err := parseNumericVectorLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(vec))
	for i, v := range vec {
		if math.Abs(v-math.Round(v)) > 1e-12 || v < 1 {
			return nil, fmt.Errorf("index %d must be a positive integer", i+1)
		}
		out[i] = int(math.Round(v))
	}
	return out, nil
}

func parseIndexTriplesLiteral(raw string) ([][3]int, error) {
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([][3]int, len(rows))
	for i, row := range rows {
		if len(row) != 3 {
			return nil, fmt.Errorf("triangles must use [[i,j,k], ...] syntax")
		}
		for j := 0; j < 3; j++ {
			if math.Abs(row[j]-math.Round(row[j])) > 1e-12 || row[j] < 1 {
				return nil, fmt.Errorf("triangle %d entry %d must be a positive integer", i+1, j+1)
			}
			out[i][j] = int(math.Round(row[j]))
		}
	}
	return out, nil
}

func parseIndexPairsLiteral(raw string) ([][2]int, error) {
	if strings.TrimSpace(raw) == "[]" {
		return [][2]int{}, nil
	}
	rows, err := parseNumericRectMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([][2]int, len(rows))
	for i, row := range rows {
		if len(row) != 2 {
			return nil, fmt.Errorf("edge list must use [[i,j], ...] syntax")
		}
		for j := 0; j < 2; j++ {
			if math.Abs(row[j]-math.Round(row[j])) > 1e-12 || row[j] < 1 {
				return nil, fmt.Errorf("edge %d entry %d must be a positive integer", i+1, j+1)
			}
			out[i][j] = int(math.Round(row[j]))
		}
	}
	return out, nil
}

func finiteElementPDE(
	p, q, r, f, g, g1, g2 func(float64, float64) (float64, error),
	nodes [][2]float64,
	triangles [][3]int,
	s1Nodes []int,
	s2Edges [][2]int,
) (*numericFiniteElementResult, error) {
	if len(nodes) == 0 {
		return nil, fmt.Errorf("nodes must not be empty")
	}
	if len(triangles) == 0 {
		return nil, fmt.Errorf("triangles must not be empty")
	}
	s1Set := make(map[int]bool, len(s1Nodes))
	for _, idx := range s1Nodes {
		if idx < 1 || idx > len(nodes) {
			return nil, fmt.Errorf("s1 node index %d out of range", idx)
		}
		s1Set[idx] = true
	}
	unknownMap := make(map[int]int)
	unknownGlobals := make([]int, 0, len(nodes))
	for i := 1; i <= len(nodes); i++ {
		if !s1Set[i] {
			unknownMap[i] = len(unknownGlobals)
			unknownGlobals = append(unknownGlobals, i)
		}
	}

	gamma := make([]float64, len(nodes))
	for idx := range nodes {
		global := idx + 1
		if s1Set[global] {
			val, err := g(nodes[idx][0], nodes[idx][1])
			if err != nil {
				return nil, fmt.Errorf("dirichlet boundary evaluation failed at node %d: %w", global, err)
			}
			gamma[idx] = val
		}
	}

	nUnknown := len(unknownGlobals)
	A := make([][]float64, nUnknown)
	for i := range A {
		A[i] = make([]float64, nUnknown)
	}
	beta := make([]float64, nUnknown)
	basis := make([][][]float64, len(triangles))
	edgeOwners, err := mapBoundaryEdgesToTriangles(triangles)
	if err != nil {
		return nil, err
	}

	for ti, tri := range triangles {
		for _, node := range tri {
			if node < 1 || node > len(nodes) {
				return nil, fmt.Errorf("triangle %d references node %d out of range", ti+1, node)
			}
		}
		coeffs, area, err := triangleBasisData(nodes[tri[0]-1], nodes[tri[1]-1], nodes[tri[2]-1])
		if err != nil {
			return nil, fmt.Errorf("triangle %d: %w", ti+1, err)
		}
		basis[ti] = coeffs

		var z [3][3]float64
		var H [3]float64
		for j := 0; j < 3; j++ {
			for k := 0; k <= j; k++ {
				val, err := integrateTriangleDunavant5(nodes[tri[0]-1], nodes[tri[1]-1], nodes[tri[2]-1], area, func(x, y float64) (float64, error) {
					pv, err := p(x, y)
					if err != nil {
						return 0, err
					}
					qv, err := q(x, y)
					if err != nil {
						return 0, err
					}
					rv, err := r(x, y)
					if err != nil {
						return 0, err
					}
					Nj := coeffs[j][0] + coeffs[j][1]*x + coeffs[j][2]*y
					Nk := coeffs[k][0] + coeffs[k][1]*x + coeffs[k][2]*y
					return coeffs[j][1]*coeffs[k][1]*pv + coeffs[j][2]*coeffs[k][2]*qv - rv*Nj*Nk, nil
				})
				if err != nil {
					return nil, fmt.Errorf("triangle %d local stiffness (%d,%d): %w", ti+1, j+1, k+1, err)
				}
				z[j][k] = val
			}
			hVal, err := integrateTriangleDunavant5(nodes[tri[0]-1], nodes[tri[1]-1], nodes[tri[2]-1], area, func(x, y float64) (float64, error) {
				fv, err := f(x, y)
				if err != nil {
					return 0, err
				}
				Nj := coeffs[j][0] + coeffs[j][1]*x + coeffs[j][2]*y
				return -fv * Nj, nil
			})
			if err != nil {
				return nil, fmt.Errorf("triangle %d local load %d: %w", ti+1, j+1, err)
			}
			H[j] = hVal
		}
		assembleFiniteElementLocal(A, beta, gamma, unknownMap, tri, z, H)
	}

	for ei, edge := range s2Edges {
		if edge[0] < 1 || edge[0] > len(nodes) || edge[1] < 1 || edge[1] > len(nodes) {
			return nil, fmt.Errorf("s2 edge %d references out-of-range node", ei+1)
		}
		owner, ok := edgeOwners[normalizeEdge(edge[0], edge[1])]
		if !ok {
			return nil, fmt.Errorf("s2 edge %d [%d,%d] does not match any triangle edge", ei+1, edge[0], edge[1])
		}
		tri := triangles[owner.triangle]
		coeffs := basis[owner.triangle]
		vA := nodes[edge[0]-1]
		vB := nodes[edge[1]-1]
		var J [3][3]float64
		var I [3]float64
		for j := 0; j < 3; j++ {
			for k := 0; k <= j; k++ {
				val, err := integrateEdgeGauss3(vA, vB, func(x, y float64) (float64, error) {
					g1v, err := g1(x, y)
					if err != nil {
						return 0, err
					}
					Nj := coeffs[j][0] + coeffs[j][1]*x + coeffs[j][2]*y
					Nk := coeffs[k][0] + coeffs[k][1]*x + coeffs[k][2]*y
					return g1v * Nj * Nk, nil
				})
				if err != nil {
					return nil, fmt.Errorf("s2 edge %d local robin (%d,%d): %w", ei+1, j+1, k+1, err)
				}
				J[j][k] = val
			}
			val, err := integrateEdgeGauss3(vA, vB, func(x, y float64) (float64, error) {
				g2v, err := g2(x, y)
				if err != nil {
					return 0, err
				}
				Nj := coeffs[j][0] + coeffs[j][1]*x + coeffs[j][2]*y
				return g2v * Nj, nil
			})
			if err != nil {
				return nil, fmt.Errorf("s2 edge %d local boundary load %d: %w", ei+1, j+1, err)
			}
			I[j] = val
		}
		assembleFiniteElementBoundary(A, beta, gamma, unknownMap, tri, J, I)
	}

	assembledA := cloneNumericMatrix(A)
	assembledB := append([]float64(nil), beta...)
	if nUnknown > 0 {
		solved, err := solveLinearSystemFloat(A, beta)
		if err != nil {
			return nil, err
		}
		for global, local := range unknownMap {
			gamma[global-1] = solved[local]
		}
	}

	return &numericFiniteElementResult{
		Gamma: gamma,
		A:     assembledA,
		B:     assembledB,
		Basis: basis,
	}, nil
}

func assembleFiniteElementLocal(A [][]float64, beta, gamma []float64, unknownMap map[int]int, tri [3]int, z [3][3]float64, H [3]float64) {
	for k := 0; k < 3; k++ {
		lGlobal := tri[k]
		lLocal, lUnknown := unknownMap[lGlobal]
		if k > 0 {
			for j := 0; j < k; j++ {
				tGlobal := tri[j]
				tLocal, tUnknown := unknownMap[tGlobal]
				val := z[k][j]
				if lUnknown {
					if tUnknown {
						A[lLocal][tLocal] += val
						A[tLocal][lLocal] += val
					} else {
						beta[lLocal] -= gamma[tGlobal-1] * val
					}
				} else if tUnknown {
					beta[tLocal] -= gamma[lGlobal-1] * val
				}
			}
		}
		if lUnknown {
			A[lLocal][lLocal] += z[k][k]
			beta[lLocal] += H[k]
		}
	}
}

func assembleFiniteElementBoundary(A [][]float64, beta, gamma []float64, unknownMap map[int]int, tri [3]int, J [3][3]float64, I [3]float64) {
	for k := 0; k < 3; k++ {
		lGlobal := tri[k]
		lLocal, lUnknown := unknownMap[lGlobal]
		if k > 0 {
			for j := 0; j < k; j++ {
				tGlobal := tri[j]
				tLocal, tUnknown := unknownMap[tGlobal]
				val := J[k][j]
				if lUnknown {
					if tUnknown {
						A[lLocal][tLocal] += val
						A[tLocal][lLocal] += val
					} else {
						beta[lLocal] -= gamma[tGlobal-1] * val
					}
				} else if tUnknown {
					beta[tLocal] -= gamma[lGlobal-1] * val
				}
			}
		}
		if lUnknown {
			A[lLocal][lLocal] += J[k][k]
			beta[lLocal] += I[k]
		}
	}
}

func triangleBasisData(v1, v2, v3 [2]float64) ([][]float64, float64, error) {
	delta := determinant3x3(
		1, v1[0], v1[1],
		1, v2[0], v2[1],
		1, v3[0], v3[1],
	)
	if math.Abs(delta) <= 1e-14 {
		return nil, 0, fmt.Errorf("degenerate triangle")
	}
	coeffs := [][]float64{
		{
			(v2[0]*v3[1] - v2[1]*v3[0]) / delta,
			(v2[1] - v3[1]) / delta,
			(v3[0] - v2[0]) / delta,
		},
		{
			(v3[0]*v1[1] - v3[1]*v1[0]) / delta,
			(v3[1] - v1[1]) / delta,
			(v1[0] - v3[0]) / delta,
		},
		{
			(v1[0]*v2[1] - v1[1]*v2[0]) / delta,
			(v1[1] - v2[1]) / delta,
			(v2[0] - v1[0]) / delta,
		},
	}
	return coeffs, math.Abs(delta) / 2, nil
}

func determinant3x3(a11, a12, a13, a21, a22, a23, a31, a32, a33 float64) float64 {
	return a11*(a22*a33-a23*a32) - a12*(a21*a33-a23*a31) + a13*(a21*a32-a22*a31)
}

func integrateTriangleDunavant5(v1, v2, v3 [2]float64, area float64, f func(float64, float64) (float64, error)) (float64, error) {
	type point struct {
		w, l1, l2, l3 float64
	}
	points := []point{
		{0.225, 1.0 / 3, 1.0 / 3, 1.0 / 3},
		{0.132394152788506, 0.059715871789770, 0.470142064105115, 0.470142064105115},
		{0.132394152788506, 0.470142064105115, 0.059715871789770, 0.470142064105115},
		{0.132394152788506, 0.470142064105115, 0.470142064105115, 0.059715871789770},
		{0.125939180544827, 0.797426985353087, 0.101286507323456, 0.101286507323456},
		{0.125939180544827, 0.101286507323456, 0.797426985353087, 0.101286507323456},
		{0.125939180544827, 0.101286507323456, 0.101286507323456, 0.797426985353087},
	}
	sum := 0.0
	for _, p := range points {
		x := p.l1*v1[0] + p.l2*v2[0] + p.l3*v3[0]
		y := p.l1*v1[1] + p.l2*v2[1] + p.l3*v3[1]
		val, err := f(x, y)
		if err != nil {
			return 0, err
		}
		sum += p.w * val
	}
	return area * sum, nil
}

func integrateEdgeGauss3(v1, v2 [2]float64, f func(float64, float64) (float64, error)) (float64, error) {
	points := []struct {
		t float64
		w float64
	}{
		{0.5 - 0.5*math.Sqrt(3.0/5.0), 5.0 / 18.0},
		{0.5, 8.0 / 18.0},
		{0.5 + 0.5*math.Sqrt(3.0/5.0), 5.0 / 18.0},
	}
	length := math.Hypot(v2[0]-v1[0], v2[1]-v1[1])
	sum := 0.0
	for _, p := range points {
		x := (1-p.t)*v1[0] + p.t*v2[0]
		y := (1-p.t)*v1[1] + p.t*v2[1]
		val, err := f(x, y)
		if err != nil {
			return 0, err
		}
		sum += p.w * val
	}
	return length * sum, nil
}

type finiteElementEdgeOwner struct {
	triangle int
}

func mapBoundaryEdgesToTriangles(triangles [][3]int) (map[[2]int]finiteElementEdgeOwner, error) {
	owners := make(map[[2]int]finiteElementEdgeOwner)
	for i, tri := range triangles {
		edges := [][2]int{
			{tri[0], tri[1]},
			{tri[1], tri[2]},
			{tri[2], tri[0]},
		}
		for _, e := range edges {
			key := normalizeEdge(e[0], e[1])
			if _, exists := owners[key]; exists {
				delete(owners, key)
				continue
			}
			owners[key] = finiteElementEdgeOwner{triangle: i}
		}
	}
	return owners, nil
}

func normalizeEdge(a, b int) [2]int {
	if a < b {
		return [2]int{a, b}
	}
	return [2]int{b, a}
}

func poissonFiniteDifference(
	f, gLeft, gRight, gBottom, gTop func(float64, float64) (float64, error),
	a, b, c, d float64,
	n, m int,
	tol float64,
	maxIter int,
) (*numericPoissonResult, error) {
	if !(b > a) {
		return nil, fmt.Errorf("b must be greater than a")
	}
	if !(d > c) {
		return nil, fmt.Errorf("d must be greater than c")
	}
	if n < 3 || m < 3 {
		return nil, fmt.Errorf("n and m must be at least 3")
	}
	if tol <= 0 {
		return nil, fmt.Errorf("tolerance must be > 0")
	}
	if maxIter < 1 {
		return nil, fmt.Errorf("maximum iteration count must be >= 1")
	}

	h := (b - a) / float64(n)
	k := (d - c) / float64(m)
	lambda := (h * h) / (k * k)
	mu := 2 * (1 + lambda)

	xNodes := make([]float64, n+1)
	for i := range xNodes {
		xNodes[i] = a + float64(i)*h
	}
	yNodes := make([]float64, m+1)
	for j := range yNodes {
		yNodes[j] = c + float64(j)*k
	}

	W := make([][]float64, m+1)
	for j := range W {
		W[j] = make([]float64, n+1)
	}
	for j := 0; j <= m; j++ {
		val, err := gLeft(a, yNodes[j])
		if err != nil {
			return nil, fmt.Errorf("left boundary evaluation failed at y_%d: %w", j, err)
		}
		W[j][0] = val
		val, err = gRight(b, yNodes[j])
		if err != nil {
			return nil, fmt.Errorf("right boundary evaluation failed at y_%d: %w", j, err)
		}
		W[j][n] = val
	}
	for i := 1; i < n; i++ {
		val, err := gBottom(xNodes[i], c)
		if err != nil {
			return nil, fmt.Errorf("bottom boundary evaluation failed at x_%d: %w", i, err)
		}
		W[0][i] = val
		val, err = gTop(xNodes[i], d)
		if err != nil {
			return nil, fmt.Errorf("top boundary evaluation failed at x_%d: %w", i, err)
		}
		W[m][i] = val
	}

	for iter := 1; iter <= maxIter; iter++ {
		norm := 0.0
		for j := m - 1; j >= 1; j-- {
			for i := 1; i <= n-1; i++ {
				fv, err := f(xNodes[i], yNodes[j])
				if err != nil {
					return nil, fmt.Errorf("forcing evaluation failed at (%d,%d): %w", i, j, err)
				}
				z := (-h*h*fv + W[j][i-1] + W[j][i+1] + lambda*(W[j+1][i]+W[j-1][i])) / mu
				if diff := math.Abs(z - W[j][i]); diff > norm {
					norm = diff
				}
				W[j][i] = z
			}
		}
		if norm <= tol {
			return &numericPoissonResult{
				H:          h,
				K:          k,
				Lambda:     lambda,
				Mu:         mu,
				X:          xNodes,
				Y:          yNodes,
				W:          W,
				Iterations: iter,
			}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}
