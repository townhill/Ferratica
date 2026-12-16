package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math"
	"strings"
)

type numericVectorResult struct {
	Point      []float64
	Residual   []float64
	Objective  *float64
	Iterations int
}

type compiledNumericSystem struct {
	vars         []string
	exprAsts     []ast.Expr
	jacobianAsts [][]ast.Expr
}

func FixedPointSystemString(systemRaw, varsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, true)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := fixedPointSystem(sys, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericVectorResultString("p", res, "G(p)-p", decimalPlaces), nil
}

func NewtonSystemString(systemRaw, varsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := newtonSystem(sys, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericVectorResultString("x", res, "F(x)", decimalPlaces), nil
}

func BroydenSystemString(systemRaw, varsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := broydenSystem(sys, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericVectorResultString("x", res, "F(x)", decimalPlaces), nil
}

func SteepestDescentSystemString(systemRaw, varsRaw, x0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := steepestDescentSystem(sys, x0, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatNumericVectorResultString("x", res, "F(x)", decimalPlaces), nil
}

func ContinuationSystemString(systemRaw, varsRaw, x0Raw, nRaw string, decimalPlaces int) (string, error) {
	sys, err := compileNumericSystem(systemRaw, varsRaw, false)
	if err != nil {
		return "", err
	}
	x0, err := parseNumericVectorLiteral(x0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid initial approximation vector: %w", err)
	}
	N, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid step count: %w", err)
	}
	res, err := continuationSystem(sys, x0, N)
	if err != nil {
		return "", err
	}
	return formatNumericVectorResultString("x", res, "F(x)", decimalPlaces), nil
}

func compileNumericSystem(systemRaw, varsRaw string, fixedPoint bool) (*compiledNumericSystem, error) {
	vars, err := parseIdentifierList(varsRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid variable list: %w", err)
	}
	exprs, err := parseExprList(systemRaw)
	if err != nil {
		return nil, fmt.Errorf("invalid function list: %w", err)
	}
	if len(vars) == 0 {
		return nil, fmt.Errorf("variable list must not be empty")
	}
	if len(exprs) != len(vars) {
		return nil, fmt.Errorf("number of functions must equal number of variables")
	}
	sys := &compiledNumericSystem{
		vars:         vars,
		exprAsts:     make([]ast.Expr, len(exprs)),
		jacobianAsts: make([][]ast.Expr, len(exprs)),
	}
	baseVar := vars[0]
	for i, expr := range exprs {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			return nil, fmt.Errorf("function %d: %w", i+1, err)
		}
		sys.exprAsts[i] = normalizeStandaloneExpr(parsed, baseVar)
	}
	if fixedPoint {
		return sys, nil
	}
	for i, expr := range exprs {
		sys.jacobianAsts[i] = make([]ast.Expr, len(vars))
		for j, variable := range vars {
			deriv, err := DifferentiateString(expr, variable)
			if err != nil {
				// Fallback to finite-difference Jacobian at evaluation time when
				// symbolic differentiation is unavailable for the source function.
				continue
			}
			parsed, err := parseStandaloneExpr(deriv)
			if err != nil {
				continue
			}
			sys.jacobianAsts[i][j] = normalizeStandaloneExpr(parsed, variable)
		}
	}
	return sys, nil
}

func parseIdentifierList(raw string) ([]string, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("identifier list must use [...] syntax")
	}
	parts, err := splitNumericBracketArgs(strings.TrimSpace(raw[1 : len(raw)-1]))
	if err != nil {
		return nil, err
	}
	out := make([]string, len(parts))
	for i, part := range parts {
		name := normalizeStandaloneVariable(strings.TrimSpace(part), "")
		if name == "" {
			return nil, fmt.Errorf("empty variable at position %d", i+1)
		}
		if !isPlainIdentifierNumericRoot(name) {
			return nil, fmt.Errorf("invalid variable %q", part)
		}
		out[i] = name
	}
	return out, nil
}

func parseExprList(raw string) ([]string, error) {
	raw = strings.TrimSpace(raw)
	if !strings.HasPrefix(raw, "[") || !strings.HasSuffix(raw, "]") {
		return nil, fmt.Errorf("function list must use [...] syntax")
	}
	return splitNumericBracketArgs(strings.TrimSpace(raw[1 : len(raw)-1]))
}

func (s *compiledNumericSystem) evalAt(x []float64) ([]float64, error) {
	if len(x) != len(s.vars) {
		return nil, fmt.Errorf("point dimension must equal system dimension")
	}
	bindings := make(map[string]float64, len(s.vars))
	for i, variable := range s.vars {
		bindings[strings.ToLower(variable)] = x[i]
	}
	out := make([]float64, len(s.exprAsts))
	for i, expr := range s.exprAsts {
		val, err := evalNumericExprFloat64(expr, bindings)
		if err != nil {
			return nil, fmt.Errorf("function %d evaluation failed: %w", i+1, err)
		}
		out[i] = val
	}
	return out, nil
}

func (s *compiledNumericSystem) jacobianAt(x []float64) ([][]float64, error) {
	if len(x) != len(s.vars) {
		return nil, fmt.Errorf("point dimension must equal system dimension")
	}
	bindings := make(map[string]float64, len(s.vars))
	for i, variable := range s.vars {
		bindings[strings.ToLower(variable)] = x[i]
	}
	J := make([][]float64, len(s.exprAsts))
	for i := range J {
		J[i] = make([]float64, len(s.vars))
	}
	for i := range s.exprAsts {
		for j := range s.vars {
			if s.jacobianAsts[i] != nil && s.jacobianAsts[i][j] != nil {
				val, err := evalNumericExprFloat64(s.jacobianAsts[i][j], bindings)
				if err == nil {
					J[i][j] = val
					continue
				}
			}
			approx, err := s.finiteDifferencePartial(i, j, x)
			if err != nil {
				return nil, err
			}
			J[i][j] = approx
		}
	}
	return J, nil
}

func (s *compiledNumericSystem) finiteDifferencePartial(funcIdx, varIdx int, x []float64) (float64, error) {
	h := 1e-6 * math.Max(1, math.Abs(x[varIdx]))
	if h == 0 {
		h = 1e-6
	}
	plus := append([]float64(nil), x...)
	plus[varIdx] += h
	fPlus, err := s.evalAt(plus)
	if err != nil {
		return 0, err
	}
	fBase, err := s.evalAt(x)
	if err != nil {
		return 0, err
	}
	return (fPlus[funcIdx] - fBase[funcIdx]) / h, nil
}

func fixedPointSystem(sys *compiledNumericSystem, x0 []float64, tol float64, maxIter int) (*numericVectorResult, error) {
	if len(x0) != len(sys.vars) {
		return nil, fmt.Errorf("initial vector length must equal system dimension")
	}
	x := append([]float64(nil), x0...)
	for k := 1; k <= maxIter; k++ {
		next, err := sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		residual := make([]float64, len(next))
		for i := range next {
			residual[i] = next[i] - x[i]
		}
		x = next
		if infNorm(residual) < tol {
			obj := dot(residual, residual)
			return &numericVectorResult{Point: x, Residual: residual, Objective: &obj, Iterations: k}, nil
		}
	}
	residual, err := sys.evalAt(x)
	if err != nil {
		return nil, err
	}
	for i := range residual {
		residual[i] -= x[i]
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func newtonSystem(sys *compiledNumericSystem, x0 []float64, tol float64, maxIter int) (*numericVectorResult, error) {
	if len(x0) != len(sys.vars) {
		return nil, fmt.Errorf("initial vector length must equal system dimension")
	}
	x := append([]float64(nil), x0...)
	for k := 1; k <= maxIter; k++ {
		Fx, err := sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		J, err := sys.jacobianAt(x)
		if err != nil {
			return nil, err
		}
		y, err := solveLinearSystemFloat(J, negateVector(Fx))
		if err != nil {
			return nil, fmt.Errorf("newton_system: %w", err)
		}
		x = addVectors(x, y)
		residual, err := sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		if infNorm(y) < tol {
			obj := dot(residual, residual)
			return &numericVectorResult{Point: x, Residual: residual, Objective: &obj, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func broydenSystem(sys *compiledNumericSystem, x0 []float64, tol float64, maxIter int) (*numericVectorResult, error) {
	if len(x0) != len(sys.vars) {
		return nil, fmt.Errorf("initial vector length must equal system dimension")
	}
	x := append([]float64(nil), x0...)
	A0, err := sys.jacobianAt(x)
	if err != nil {
		return nil, err
	}
	v, err := sys.evalAt(x)
	if err != nil {
		return nil, err
	}
	Ainv, err := inverseMatrixFloat(A0)
	if err != nil {
		return nil, fmt.Errorf("broyden: initial Jacobian is singular: %w", err)
	}
	s := negateVector(matVecMul(Ainv, v))
	x = addVectors(x, s)
	if l2Norm(s) < tol {
		residual, err := sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		obj := dot(residual, residual)
		return &numericVectorResult{Point: x, Residual: residual, Objective: &obj, Iterations: 1}, nil
	}
	for k := 2; k <= maxIter; k++ {
		w := append([]float64(nil), v...)
		v, err = sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		y := subVectors(v, w)
		z := negateVector(matVecMul(Ainv, y))
		p := -dot(s, z)
		if almostZero(p) {
			return nil, fmt.Errorf("broyden: Sherman-Morrison denominator vanished")
		}
		u := rowVectorTimesMatrix(s, Ainv)
		sPlusZ := addVectors(s, z)
		Ainv = addMatrices(Ainv, outerProductScale(sPlusZ, u, 1/p))
		s = negateVector(matVecMul(Ainv, v))
		x = addVectors(x, s)
		if l2Norm(s) < tol {
			residual, err := sys.evalAt(x)
			if err != nil {
				return nil, err
			}
			obj := dot(residual, residual)
			return &numericVectorResult{Point: x, Residual: residual, Objective: &obj, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func steepestDescentSystem(sys *compiledNumericSystem, x0 []float64, tol float64, maxIter int) (*numericVectorResult, error) {
	if len(x0) != len(sys.vars) {
		return nil, fmt.Errorf("initial vector length must equal system dimension")
	}
	x := append([]float64(nil), x0...)
	for k := 1; k <= maxIter; k++ {
		Fx, err := sys.evalAt(x)
		if err != nil {
			return nil, err
		}
		g1 := dot(Fx, Fx)
		grad, err := gradientSquaredResidual(sys, x, Fx)
		if err != nil {
			return nil, err
		}
		z0 := l2Norm(grad)
		if almostZero(z0) {
			residual := append([]float64(nil), Fx...)
			return &numericVectorResult{Point: x, Residual: residual, Objective: &g1, Iterations: k - 1}, nil
		}
		z := scaleVector(grad, 1/z0)
		alpha1 := 0.0
		alpha3 := 1.0
		g3, err := objectiveAlong(sys, x, z, alpha3)
		if err != nil {
			return nil, err
		}
		for g3 >= g1 {
			alpha3 /= 2
			g3, err = objectiveAlong(sys, x, z, alpha3)
			if err != nil {
				return nil, err
			}
			if alpha3 < tol/2 {
				residual := append([]float64(nil), Fx...)
				return &numericVectorResult{Point: x, Residual: residual, Objective: &g1, Iterations: k - 1}, nil
			}
		}
		alpha2 := alpha3 / 2
		g2, err := objectiveAlong(sys, x, z, alpha2)
		if err != nil {
			return nil, err
		}
		h1 := (g2 - g1) / (alpha2 - alpha1)
		h2 := (g3 - g2) / (alpha3 - alpha2)
		h3 := (h2 - h1) / alpha3
		alpha := alpha3
		g := g3
		if !almostZero(h3) {
			alpha0 := 0.5 * (alpha2 - h1/h3)
			g0, err := objectiveAlong(sys, x, z, alpha0)
			if err != nil {
				return nil, err
			}
			if g0 < g3 {
				alpha = alpha0
				g = g0
			}
		}
		x = subVectors(x, scaleVector(z, alpha))
		if math.Abs(g-g1) < tol {
			residual, err := sys.evalAt(x)
			if err != nil {
				return nil, err
			}
			return &numericVectorResult{Point: x, Residual: residual, Objective: &g, Iterations: k}, nil
		}
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func continuationSystem(sys *compiledNumericSystem, x0 []float64, N int) (*numericVectorResult, error) {
	if len(x0) != len(sys.vars) {
		return nil, fmt.Errorf("initial vector length must equal system dimension")
	}
	if N <= 0 {
		return nil, fmt.Errorf("step count must be positive")
	}
	x := append([]float64(nil), x0...)
	F0, err := sys.evalAt(x0)
	if err != nil {
		return nil, err
	}
	h := 1 / float64(N)
	b := scaleVector(F0, -h)
	for i := 0; i < N; i++ {
		J1, err := sys.jacobianAt(x)
		if err != nil {
			return nil, err
		}
		k1, err := solveLinearSystemFloat(J1, b)
		if err != nil {
			return nil, fmt.Errorf("continuation_system: %w", err)
		}
		J2, err := sys.jacobianAt(addVectors(x, scaleVector(k1, 0.5)))
		if err != nil {
			return nil, err
		}
		k2, err := solveLinearSystemFloat(J2, b)
		if err != nil {
			return nil, fmt.Errorf("continuation_system: %w", err)
		}
		J3, err := sys.jacobianAt(addVectors(x, scaleVector(k2, 0.5)))
		if err != nil {
			return nil, err
		}
		k3, err := solveLinearSystemFloat(J3, b)
		if err != nil {
			return nil, fmt.Errorf("continuation_system: %w", err)
		}
		J4, err := sys.jacobianAt(addVectors(x, k3))
		if err != nil {
			return nil, err
		}
		k4, err := solveLinearSystemFloat(J4, b)
		if err != nil {
			return nil, fmt.Errorf("continuation_system: %w", err)
		}
		increment := scaleVector(addVectors(addVectors(k1, scaleVector(k2, 2)), addVectors(scaleVector(k3, 2), k4)), 1.0/6.0)
		x = addVectors(x, increment)
	}
	residual, err := sys.evalAt(x)
	if err != nil {
		return nil, err
	}
	obj := dot(residual, residual)
	return &numericVectorResult{Point: x, Residual: residual, Objective: &obj, Iterations: N}, nil
}

func inverseMatrixFloat(A [][]float64) ([][]float64, error) {
	n := len(A)
	if n == 0 {
		return nil, fmt.Errorf("matrix must not be empty")
	}
	aug := make([][]float64, n)
	for i := 0; i < n; i++ {
		if len(A[i]) != n {
			return nil, fmt.Errorf("matrix must be square")
		}
		aug[i] = make([]float64, 2*n)
		copy(aug[i], A[i])
		aug[i][n+i] = 1
	}
	for col := 0; col < n; col++ {
		pivot := col
		maxAbs := math.Abs(aug[col][col])
		for row := col + 1; row < n; row++ {
			if v := math.Abs(aug[row][col]); v > maxAbs {
				maxAbs = v
				pivot = row
			}
		}
		if maxAbs <= 1e-14 {
			return nil, fmt.Errorf("singular matrix")
		}
		if pivot != col {
			aug[col], aug[pivot] = aug[pivot], aug[col]
		}
		pivotVal := aug[col][col]
		for j := 0; j < 2*n; j++ {
			aug[col][j] /= pivotVal
		}
		for row := 0; row < n; row++ {
			if row == col {
				continue
			}
			factor := aug[row][col]
			if almostZero(factor) {
				continue
			}
			for j := 0; j < 2*n; j++ {
				aug[row][j] -= factor * aug[col][j]
			}
		}
	}
	inv := make([][]float64, n)
	for i := range inv {
		inv[i] = append([]float64(nil), aug[i][n:]...)
	}
	return inv, nil
}

func negateVector(v []float64) []float64 {
	out := make([]float64, len(v))
	for i := range v {
		out[i] = -v[i]
	}
	return out
}

func addVectors(a, b []float64) []float64 {
	out := make([]float64, len(a))
	for i := range a {
		out[i] = a[i] + b[i]
	}
	return out
}

func subVectors(a, b []float64) []float64 {
	out := make([]float64, len(a))
	for i := range a {
		out[i] = a[i] - b[i]
	}
	return out
}

func rowVectorTimesMatrix(v []float64, A [][]float64) []float64 {
	out := make([]float64, len(v))
	for j := 0; j < len(out); j++ {
		sum := 0.0
		for i := 0; i < len(v); i++ {
			sum += v[i] * A[i][j]
		}
		out[j] = sum
	}
	return out
}

func outerProductScale(a, b []float64, scale float64) [][]float64 {
	out := make([][]float64, len(a))
	for i := range a {
		out[i] = make([]float64, len(b))
		for j := range b {
			out[i][j] = scale * a[i] * b[j]
		}
	}
	return out
}

func addMatrices(A, B [][]float64) [][]float64 {
	out := make([][]float64, len(A))
	for i := range A {
		out[i] = make([]float64, len(A[i]))
		for j := range A[i] {
			out[i][j] = A[i][j] + B[i][j]
		}
	}
	return out
}

func formatNumericVectorResultString(pointName string, res *numericVectorResult, residualName string, decimalPlaces int) string {
	base := fmt.Sprintf("{%s = %s, %s = %s",
		pointName,
		formatNonlinearVectorString(res.Point, decimalPlaces),
		residualName,
		formatNonlinearVectorString(res.Residual, decimalPlaces))
	if res.Objective != nil {
		base += fmt.Sprintf(", g = %s", formatEigenFloat(*res.Objective, decimalPlaces))
	}
	base += fmt.Sprintf(", iterations = %d}", res.Iterations)
	return base
}

func formatNonlinearVectorString(v []float64, decimalPlaces int) string {
	parts := make([]string, len(v))
	for i, x := range v {
		parts[i] = formatEigenFloat(x, decimalPlaces)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func gradientSquaredResidual(sys *compiledNumericSystem, x, Fx []float64) ([]float64, error) {
	J, err := sys.jacobianAt(x)
	if err != nil {
		return nil, err
	}
	grad := make([]float64, len(x))
	for j := range x {
		sum := 0.0
		for i := range Fx {
			sum += 2 * J[i][j] * Fx[i]
		}
		grad[j] = sum
	}
	return grad, nil
}

func objectiveAlong(sys *compiledNumericSystem, x, z []float64, alpha float64) (float64, error) {
	point := subVectors(x, scaleVector(z, alpha))
	Fx, err := sys.evalAt(point)
	if err != nil {
		return 0, err
	}
	return dot(Fx, Fx), nil
}
