package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
)

func AlphaTheoryString(coeffsRaw, z0Raw string, decimalPlaces int) (string, error) {
	coeffs, err := parseNumericComplexVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	z0, err := parseStandaloneComplex128(z0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid start point: %w", err)
	}
	res, err := smaleAlphaComplexPolynomial(coeffs, z0)
	if err != nil {
		return "", err
	}
	return formatBlumRootCertificationResult(res, decimalPlaces), nil
}

func CertifyRootString(coeffsRaw, z0Raw string, decimalPlaces int) (string, error) {
	return AlphaTheoryString(coeffsRaw, z0Raw, decimalPlaces)
}

func CondLinearString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: cond_linear(A[, tol[, N]])")
	}
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := linearConditionDiagnostics(A, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatBlumLinearConditionResult(res, decimalPlaces, true), nil
}

func DistanceSingularString(matrixRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 2 {
		return "", fmt.Errorf("usage: distance_singular(A[, tol[, N]])")
	}
	A, err := parseNumericMatrixLiteral(matrixRaw)
	if err != nil {
		return "", err
	}
	tol, maxIter, err := parseNumericMethodOptions(decimalPlaces, optArgs...)
	if err != nil {
		return "", err
	}
	res, err := linearConditionDiagnostics(A, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatBlumLinearConditionResult(res, decimalPlaces, false), nil
}

func MuNormString(coeffsRaw, z0Raw string, decimalPlaces int) (string, error) {
	coeffsRat, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	poly := polyOverFieldFromDescendingRationalCoeffs(coeffsRat, "x")
	z0, err := parseStandaloneComplex128(z0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid point: %w", err)
	}
	point := []complex128{z0}
	res, err := blumAffineSystemCondition([]*PolyMV{poly.ToPolyMV()}, []string{"x"}, point, 1e-8)
	if err != nil {
		return "", err
	}
	return formatBlumSystemConditionResult(res, decimalPlaces), nil
}

func SystemConditionString(polysRaw, varsRaw, pointRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: system_condition([polys], [vars], point[, tol])")
	}
	polys, vars, err := parseBlumPolynomialSystem(polysRaw, varsRaw)
	if err != nil {
		return "", err
	}
	point, err := parseNumericComplexVectorLiteral(pointRaw)
	if err != nil {
		return "", fmt.Errorf("invalid point vector: %w", err)
	}
	tol := 1e-8
	if len(optArgs) == 1 {
		tol, err = parseStandalonePositiveFloat(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid tolerance: %w", err)
		}
	}
	res, err := blumAffineSystemCondition(polys, vars, point, tol)
	if err != nil {
		return "", err
	}
	return formatBlumSystemConditionResult(res, decimalPlaces), nil
}

func RootDiagnosticsString(coeffsRaw string) (string, error) {
	coeffsRat, err := parseExactRationalVectorLiteral(coeffsRaw)
	if err != nil {
		return "", fmt.Errorf("invalid coefficient vector: %w", err)
	}
	p := polyOverFieldFromDescendingRationalCoeffs(coeffsRat, "x")
	if p.IsZero() {
		return "", fmt.Errorf("coefficient vector must not define the zero polynomial")
	}
	dp, err := formalDerivativePolyOverFieldInVar(p, "x")
	if err != nil {
		return "", err
	}
	gcd, err := PolyGCD(p, dp)
	if err != nil {
		return "", err
	}
	squarefree, err := blumSquarefreePartPolyOverField(p)
	if err != nil {
		return "", err
	}
	disc, err := Discriminant(p)
	if err != nil {
		return "", err
	}
	resPoly, err := Resultant(p, dp)
	if err != nil {
		return "", err
	}
	res := &blumRootDiagnosticsResult{
		Status:            blumStatusProvedFeasible,
		Degree:            p.Degree(),
		Discriminant:      disc.String(),
		Resultant:         resPoly.String(),
		RepeatedRoot:      gcd != nil && gcd.Degree() > 0,
		SquarefreeDegree:  squarefree.Degree(),
		MultipleRootCount: 0,
	}
	if gcd != nil && gcd.Degree() > 0 {
		res.MultipleRootCount = gcd.Degree()
	}
	if res.RepeatedRoot {
		res.Status = blumStatusProvedInfeasible
	}
	return formatBlumRootDiagnosticsResult(res), nil
}

func HomotopyRootString(startRaw, targetRaw, z0Raw string, decimalPlaces int, optArgs ...string) (string, error) {
	if len(optArgs) > 3 {
		return "", fmt.Errorf("usage: homotopy_root(c0, c1, z0[, steps[, tol[, N]]])")
	}
	startCoeffs, err := parseNumericComplexVectorLiteral(startRaw)
	if err != nil {
		return "", fmt.Errorf("invalid start coefficient vector: %w", err)
	}
	targetCoeffs, err := parseNumericComplexVectorLiteral(targetRaw)
	if err != nil {
		return "", fmt.Errorf("invalid target coefficient vector: %w", err)
	}
	if len(startCoeffs) != len(targetCoeffs) {
		return "", fmt.Errorf("homotopy_root requires equal-degree start and target polynomials")
	}
	z0, err := parseStandaloneComplex128(z0Raw)
	if err != nil {
		return "", fmt.Errorf("invalid start root: %w", err)
	}
	steps := 16
	tol := math.Pow(10, -float64(minInt(decimalPlaces, 12)))
	maxNewton := 12
	if len(optArgs) >= 1 {
		steps, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid step count: %w", err)
		}
	}
	if len(optArgs) >= 2 {
		tol, err = parseStandalonePositiveFloat(optArgs[1])
		if err != nil {
			return "", fmt.Errorf("invalid tolerance: %w", err)
		}
	}
	if len(optArgs) == 3 {
		maxNewton, err = parseStandalonePositiveInt(optArgs[2])
		if err != nil {
			return "", fmt.Errorf("invalid Newton iteration cap: %w", err)
		}
	}
	res, err := certifiedHomotopyRoot(startCoeffs, targetCoeffs, z0, steps, tol, maxNewton)
	if err != nil {
		return "", err
	}
	return formatBlumHomotopyResult(res, decimalPlaces), nil
}

func linearConditionDiagnostics(A [][]float64, tol float64, maxIter int) (*blumLinearConditionResult, error) {
	res, err := singularValueDecomposition(A, tol, maxIter)
	if err != nil {
		return nil, err
	}
	if len(res.SingularValues) == 0 {
		return nil, fmt.Errorf("svd returned no singular values")
	}
	sigmaMax := res.SingularValues[0]
	sigmaMin := res.SingularValues[len(res.SingularValues)-1]
	status := blumStatusProvedFeasible
	cond := math.Inf(1)
	distance := sigmaMin
	recip := math.Inf(1)
	lostDigits := math.Inf(1)
	if sigmaMin > tol {
		cond = sigmaMax / sigmaMin
		recip = 1 / sigmaMin
		lostDigits = math.Log10(cond)
	} else {
		status = blumStatusProvedInfeasible
	}
	return &blumLinearConditionResult{
		Status:             status,
		Condition:          cond,
		SigmaMin:           sigmaMin,
		SigmaMax:           sigmaMax,
		DistanceSingular:   distance,
		ReciprocalDistance: recip,
		LostDigits:         lostDigits,
	}, nil
}

func polynomialDerivativeValuesAtComplex(coeffs []complex128, z complex128) ([]complex128, error) {
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("coefficient vector must not be empty")
	}
	degree := len(coeffs) - 1
	values := make([]complex128, degree+1)
	current := append([]complex128(nil), coeffs...)
	for k := 0; k <= degree; k++ {
		values[k] = evalComplexPolynomial(current, z)
		if len(current) == 1 {
			break
		}
		current = derivativeComplexPolynomial(current)
	}
	return values, nil
}

func smaleAlphaComplexPolynomial(coeffs []complex128, z0 complex128) (*blumRootCertificationResult, error) {
	derivatives, err := polynomialDerivativeValuesAtComplex(coeffs, z0)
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
	beta := cmplx.Abs(fz / dfz)
	gamma := 0.0
	if degree > 1 {
		absDf := cmplx.Abs(dfz)
		for k := 2; k <= degree; k++ {
			absDk := cmplx.Abs(derivatives[k])
			if absDk == 0 {
				continue
			}
			lgamma, _ := math.Lgamma(float64(k) + 1)
			logTerm := math.Log(absDk) - lgamma - math.Log(absDf)
			candidate := math.Exp(logTerm / float64(k-1))
			if candidate > gamma {
				gamma = candidate
			}
		}
	}
	alpha := beta * gamma
	fMax := 0.0
	for _, coeff := range coeffs {
		if absCoeff := cmplx.Abs(coeff); absCoeff > fMax {
			fMax = absCoeff
		}
	}
	bound := 0.0
	if degree > 1 {
		radius := cmplx.Abs(z0)
		phi, phiPrime := smalePhiAndDerivative(degree, radius)
		bound = fMax * cmplx.Abs(fz) / math.Pow(cmplx.Abs(dfz), 2) * math.Pow(phiPrime, 2) / phi
	}
	safe := alpha <= 0.1307 || bound <= 0.1307
	status := blumStatusSemidecidableUnknown
	if safe {
		status = blumStatusCertifiedApproximate
	}
	return &blumRootCertificationResult{
		Status:     status,
		Method:     "smale_alpha",
		Point:      z0,
		Value:      fz,
		Derivative: dfz,
		Alpha:      alpha,
		Beta:       beta,
		Gamma:      gamma,
		Bound:      bound,
		Safe:       safe,
	}, nil
}

func certifiedHomotopyRoot(startCoeffs, targetCoeffs []complex128, z0 complex128, steps int, tol float64, maxNewton int) (*blumHomotopyResult, error) {
	startCert, err := smaleAlphaComplexPolynomial(startCoeffs, z0)
	if err != nil {
		return nil, err
	}
	if !startCert.Safe {
		return nil, fmt.Errorf("homotopy_root: starting point is not Smale-certified for the start polynomial")
	}
	current := z0
	t := 0.0
	dt := 1.0 / float64(steps)
	accepted := 0
	newtonSteps := 0
	minStep := 1.0
	maxStep := 0.0
	for t < 1.0-1e-15 {
		step := dt
		if t+step > 1 {
			step = 1 - t
		}
		acceptedStep := false
		for !acceptedStep {
			if step < 1e-8 {
				return nil, fmt.Errorf("homotopy_root: step size fell below certification threshold before reaching the target")
			}
			nextT := t + step
			coeffs := blendComplexPolynomialCoeffs(startCoeffs, targetCoeffs, nextT)
			trial, iters, err := newtonCorrectComplexPolynomial(coeffs, current, tol, maxNewton)
			if err == nil {
				cert, certErr := smaleAlphaComplexPolynomial(coeffs, trial)
				if certErr == nil && cert.Safe {
					current = trial
					t = nextT
					accepted++
					newtonSteps += iters
					if step < minStep {
						minStep = step
					}
					if step > maxStep {
						maxStep = step
					}
					acceptedStep = true
					if step == dt && dt < 0.25 {
						dt *= 1.5
					}
					continue
				}
			}
			step *= 0.5
			dt = step
		}
	}
	finalCoeffs := blendComplexPolynomialCoeffs(startCoeffs, targetCoeffs, 1)
	finalValue := evalComplexPolynomial(finalCoeffs, current)
	finalCert, err := smaleAlphaComplexPolynomial(finalCoeffs, current)
	if err != nil {
		return nil, err
	}
	status := blumStatusSemidecidableUnknown
	if finalCert.Safe {
		status = blumStatusCertifiedApproximate
	}
	return &blumHomotopyResult{
		Status:        status,
		Method:        "certified_straight_line_homotopy",
		Root:          current,
		Value:         finalValue,
		Alpha:         finalCert.Alpha,
		Bound:         finalCert.Bound,
		AcceptedSteps: accepted,
		NewtonSteps:   newtonSteps,
		MinStep:       minStep,
		MaxStep:       maxStep,
		FinalT:        t,
	}, nil
}

func newtonCorrectComplexPolynomial(coeffs []complex128, z complex128, tol float64, maxNewton int) (complex128, int, error) {
	current := z
	for i := 0; i < maxNewton; i++ {
		value, deriv := evalComplexPolynomialAndDerivative(coeffs, current)
		if cmplx.Abs(deriv) <= tol {
			return 0, i, fmt.Errorf("newton correction encountered a zero derivative")
		}
		step := value / deriv
		current -= step
		if cmplx.Abs(step) <= tol && cmplx.Abs(value) <= tol {
			return current, i + 1, nil
		}
	}
	return current, maxNewton, nil
}

func blendComplexPolynomialCoeffs(a, b []complex128, t float64) []complex128 {
	out := make([]complex128, len(a))
	for i := range a {
		out[i] = complex(1-t, 0)*a[i] + complex(t, 0)*b[i]
	}
	return out
}

func blumAffineSystemCondition(polys []*PolyMV, vars []string, point []complex128, tol float64) (*blumSystemConditionResult, error) {
	if len(polys) != len(vars) {
		return nil, fmt.Errorf("system_condition requires a square system with as many polynomials as variables")
	}
	if len(point) != len(vars) {
		return nil, fmt.Errorf("point dimension must match variable count")
	}
	maxResidual := 0.0
	for _, p := range polys {
		value, err := evalPolyMVComplexAtPoint(p, vars, point)
		if err != nil {
			return nil, err
		}
		if abs := cmplx.Abs(value); abs > maxResidual {
			maxResidual = abs
		}
	}
	if maxResidual > tol {
		return nil, fmt.Errorf("system_condition requires a root or near-root point; residual = %g", maxResidual)
	}
	degrees := make([]int, len(polys))
	for i, p := range polys {
		degrees[i] = blumPolyMVTotalDegree(p)
	}
	systemNorm := blumSystemBombieriNorm(polys, degrees)
	zetaNorm := math.Sqrt(1 + complexVectorNormSquared(point))
	basis, err := affineProjectiveTangentBasis(point)
	if err != nil {
		return nil, err
	}
	jac := make([][]complex128, len(polys))
	for i, p := range polys {
		grad, err := homogenizedGradientAtAffinePoint(p, vars, degrees[i], point)
		if err != nil {
			return nil, err
		}
		jac[i] = make([]complex128, len(vars))
		for j := 0; j < len(vars); j++ {
			jac[i][j] = complexRowDot(grad, basis[j])
		}
	}
	scaledInv, err := invertScaledComplexMatrix(jac, zetaNorm, degrees)
	if err != nil {
		return nil, err
	}
	opNorm, err := complexMatrixOperatorNorm(scaledInv)
	if err != nil {
		return nil, err
	}
	muNorm := systemNorm * opNorm
	rho := math.Inf(1)
	if muNorm > 0 {
		rho = 1 / muNorm
	}
	return &blumSystemConditionResult{
		Status:                 blumStatusCertifiedApproximate,
		Method:                 "blum_smale_mu_norm",
		SystemNorm:             systemNorm,
		ProjectivePointNorm:    zetaNorm,
		Condition:              muNorm,
		DistanceToIllPosedness: rho,
		Degrees:                degrees,
	}, nil
}

func blumSystemBombieriNorm(polys []*PolyMV, degrees []int) float64 {
	sum := 0.0
	for i, p := range polys {
		d := degrees[i]
		dense := polyMVToDense(p)
		for key, coeff := range dense {
			exps := decodeMonomial(key)
			total := 0
			alpha := make([]int, 0, len(exps)+1)
			for _, exp := range exps {
				total += exp
				alpha = append(alpha, exp)
			}
			alpha0 := d - total
			if alpha0 < 0 {
				continue
			}
			alpha = append([]int{alpha0}, alpha...)
			mult := multinomialInt(d, alpha)
			cf, _ := new(big.Float).SetRat(coeff).Float64()
			sum += (cf * cf) / float64(mult)
		}
	}
	return math.Sqrt(sum)
}

func multinomialInt(d int, alpha []int) int64 {
	res := big.NewInt(1)
	res.MulRange(1, int64(d))
	for _, a := range alpha {
		if a <= 1 {
			continue
		}
		den := big.NewInt(1)
		den.MulRange(1, int64(a))
		res.Quo(res, den)
	}
	if !res.IsInt64() {
		return math.MaxInt64
	}
	return res.Int64()
}

func homogenizedGradientAtAffinePoint(p *PolyMV, vars []string, degree int, point []complex128) ([]complex128, error) {
	grad := make([]complex128, len(vars)+1)
	dense := polyMVToDense(p)
	for key, coeff := range dense {
		exps := decodeMonomial(key)
		cf, _ := new(big.Float).SetRat(coeff).Float64()
		term := complex(cf, 0)
		total := 0
		for _, exp := range exps {
			total += exp
		}
		for i, variable := range vars {
			exp := exps[variable]
			if exp == 0 {
				continue
			}
			grad[i+1] += term * complex(float64(exp), 0) * monomialValueAtPoint(exps, vars, point, variable)
		}
		x0Exp := degree - total
		if x0Exp > 0 {
			grad[0] += term * complex(float64(x0Exp), 0) * monomialValueWithoutVar(exps, vars, point, "")
		}
	}
	return grad, nil
}

func monomialValueAtPoint(exps map[string]int, vars []string, point []complex128, skipVar string) complex128 {
	res := complex(1, 0)
	for i, variable := range vars {
		exp := exps[variable]
		if variable == skipVar {
			exp--
		}
		if exp <= 0 {
			continue
		}
		res *= cmplx.Pow(point[i], complex(float64(exp), 0))
	}
	return res
}

func monomialValueWithoutVar(exps map[string]int, vars []string, point []complex128, skip string) complex128 {
	res := complex(1, 0)
	for i, variable := range vars {
		if variable == skip {
			continue
		}
		exp := exps[variable]
		if exp <= 0 {
			continue
		}
		res *= cmplx.Pow(point[i], complex(float64(exp), 0))
	}
	return res
}

func evalPolyMVComplexAtPoint(p *PolyMV, vars []string, point []complex128) (complex128, error) {
	bindings := make(map[string]complex128, len(vars))
	for i, variable := range vars {
		bindings[variable] = point[i]
	}
	return evalPolyMVComplexBindings(p, bindings), nil
}

func evalPolyMVComplexBindings(p *PolyMV, bindings map[string]complex128) complex128 {
	if p == nil || p.IsZero() {
		return 0
	}
	if p.Var == "" {
		if p.Const == nil {
			return 0
		}
		cf, _ := new(big.Float).SetRat(p.Const).Float64()
		return complex(cf, 0)
	}
	value := complex(0, 0)
	x := bindings[p.Var]
	for t := p.Head; t != nil; t = t.Next {
		coeff := evalPolyMVComplexBindings(t.Coeff, bindings)
		value += coeff * cmplx.Pow(x, complex(float64(t.Exp), 0))
	}
	return value
}

func affineProjectiveTangentBasis(point []complex128) ([][]complex128, error) {
	n := len(point)
	basis := make([][]complex128, 0, n)
	for j := 0; j < n; j++ {
		v := make([]complex128, n+1)
		v[0] = -cmplx.Conj(point[j])
		v[j+1] = 1
		for _, q := range basis {
			proj := complexHermitianInner(q, v)
			for k := range v {
				v[k] -= proj * q[k]
			}
		}
		norm := complexVectorNorm(v)
		if norm <= 1e-14 {
			return nil, fmt.Errorf("failed to build tangent basis")
		}
		for k := range v {
			v[k] /= complex(norm, 0)
		}
		basis = append(basis, v)
	}
	return basis, nil
}

func complexRowDot(a, b []complex128) complex128 {
	var sum complex128
	for i := range a {
		sum += a[i] * b[i]
	}
	return sum
}

func complexHermitianInner(a, b []complex128) complex128 {
	var sum complex128
	for i := range a {
		sum += cmplx.Conj(a[i]) * b[i]
	}
	return sum
}

func complexVectorNorm(v []complex128) float64 {
	return math.Sqrt(complexVectorNormSquared(v))
}

func complexVectorNormSquared(v []complex128) float64 {
	sum := 0.0
	for _, value := range v {
		sum += real(value)*real(value) + imag(value)*imag(value)
	}
	return sum
}

func invertScaledComplexMatrix(A [][]complex128, zetaNorm float64, degrees []int) ([][]complex128, error) {
	n := len(A)
	inv := make([][]complex128, n)
	for i := range inv {
		inv[i] = make([]complex128, n)
	}
	for j := 0; j < n; j++ {
		rhs := make([]complex128, n)
		rhs[j] = complex(math.Pow(zetaNorm, float64(degrees[j]-1))*math.Sqrt(float64(degrees[j])), 0)
		col, err := solveLinearSystemComplex(A, rhs)
		if err != nil {
			return nil, err
		}
		for i := 0; i < n; i++ {
			inv[i][j] = col[i]
		}
	}
	return inv, nil
}

func solveLinearSystemComplex(A [][]complex128, b []complex128) ([]complex128, error) {
	n := len(A)
	aug := make([][]complex128, n)
	for i := 0; i < n; i++ {
		aug[i] = make([]complex128, n+1)
		copy(aug[i], A[i])
		aug[i][n] = b[i]
	}
	for col := 0; col < n; col++ {
		pivot := col
		maxAbs := cmplx.Abs(aug[col][col])
		for row := col + 1; row < n; row++ {
			if v := cmplx.Abs(aug[row][col]); v > maxAbs {
				maxAbs = v
				pivot = row
			}
		}
		if maxAbs <= 1e-14 {
			return nil, fmt.Errorf("singular Jacobian")
		}
		if pivot != col {
			aug[col], aug[pivot] = aug[pivot], aug[col]
		}
		for row := col + 1; row < n; row++ {
			factor := aug[row][col] / aug[col][col]
			if cmplx.Abs(factor) == 0 {
				continue
			}
			for j := col; j <= n; j++ {
				aug[row][j] -= factor * aug[col][j]
			}
		}
	}
	x := make([]complex128, n)
	for i := n - 1; i >= 0; i-- {
		sum := aug[i][n]
		for j := i + 1; j < n; j++ {
			sum -= aug[i][j] * x[j]
		}
		if cmplx.Abs(aug[i][i]) <= 1e-14 {
			return nil, fmt.Errorf("singular Jacobian")
		}
		x[i] = sum / aug[i][i]
	}
	return x, nil
}

func complexMatrixOperatorNorm(A [][]complex128) (float64, error) {
	n := len(A)
	block := make([][]float64, 2*n)
	for i := range block {
		block[i] = make([]float64, 2*n)
	}
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			rePart := real(A[i][j])
			imPart := imag(A[i][j])
			block[i][j] = rePart
			block[i][j+n] = -imPart
			block[i+n][j] = imPart
			block[i+n][j+n] = rePart
		}
	}
	res, err := singularValueDecomposition(block, 1e-12, 200)
	if err != nil {
		return 0, err
	}
	if len(res.SingularValues) == 0 {
		return 0, fmt.Errorf("operator norm evaluation failed")
	}
	return res.SingularValues[0], nil
}

func formatBlumRootCertificationResult(res *blumRootCertificationResult, decimalPlaces int) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	return formatBlumFields(
		formatStatus(res.Status),
		fmt.Sprintf("method = %s", res.Method),
		fmt.Sprintf("z0 = %s", formatComplexFloat(res.Point, decimalPlaces)),
		fmt.Sprintf("f(z0) = %s", formatComplexFloat(res.Value, decimalPlaces)),
		fmt.Sprintf("f'(z0) = %s", formatComplexFloat(res.Derivative, decimalPlaces)),
		fmt.Sprintf("beta = %s", formatEigenFloat(res.Beta, decimalPlaces)),
		fmt.Sprintf("gamma = %s", formatEigenFloat(res.Gamma, decimalPlaces)),
		fmt.Sprintf("alpha = %s", formatEigenFloat(res.Alpha, decimalPlaces)),
		fmt.Sprintf("bound = %s", formatEigenFloat(res.Bound, decimalPlaces)),
		fmt.Sprintf("safe = %t", res.Safe),
	)
}

func formatBlumHomotopyResult(res *blumHomotopyResult, decimalPlaces int) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	return formatBlumFields(
		formatStatus(res.Status),
		fmt.Sprintf("method = %s", res.Method),
		fmt.Sprintf("root = %s", formatComplexFloat(res.Root, decimalPlaces)),
		fmt.Sprintf("f(root) = %s", formatComplexFloat(res.Value, decimalPlaces)),
		fmt.Sprintf("alpha = %s", formatEigenFloat(res.Alpha, decimalPlaces)),
		fmt.Sprintf("bound = %s", formatEigenFloat(res.Bound, decimalPlaces)),
		fmt.Sprintf("accepted_steps = %d", res.AcceptedSteps),
		fmt.Sprintf("newton_steps = %d", res.NewtonSteps),
		fmt.Sprintf("min_step = %s", formatEigenFloat(res.MinStep, decimalPlaces)),
		fmt.Sprintf("max_step = %s", formatEigenFloat(res.MaxStep, decimalPlaces)),
		fmt.Sprintf("final_t = %s", formatEigenFloat(res.FinalT, decimalPlaces)),
	)
}

func formatBlumLinearConditionResult(res *blumLinearConditionResult, decimalPlaces int, includeCond bool) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	fields := []string{formatStatus(res.Status)}
	if includeCond {
		fields = append(fields, fmt.Sprintf("condition = %s", formatEigenFloat(res.Condition, decimalPlaces)))
	}
	fields = append(fields,
		fmt.Sprintf("sigma_min = %s", formatEigenFloat(res.SigmaMin, decimalPlaces)),
		fmt.Sprintf("sigma_max = %s", formatEigenFloat(res.SigmaMax, decimalPlaces)),
		fmt.Sprintf("distance_singular = %s", formatEigenFloat(res.DistanceSingular, decimalPlaces)),
		fmt.Sprintf("reciprocal_distance = %s", formatEigenFloat(res.ReciprocalDistance, decimalPlaces)),
		fmt.Sprintf("digits_lost ≈ %s", formatEigenFloat(res.LostDigits, decimalPlaces)),
	)
	return formatBlumFields(fields...)
}

func formatBlumSystemConditionResult(res *blumSystemConditionResult, decimalPlaces int) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	degreeParts := make([]string, len(res.Degrees))
	for i, degree := range res.Degrees {
		degreeParts[i] = fmt.Sprintf("%d", degree)
	}
	return formatBlumFields(
		formatStatus(res.Status),
		fmt.Sprintf("method = %s", res.Method),
		fmt.Sprintf("degrees = [%s]", strings.Join(degreeParts, ", ")),
		fmt.Sprintf("||f|| = %s", formatEigenFloat(res.SystemNorm, decimalPlaces)),
		fmt.Sprintf("||zeta|| = %s", formatEigenFloat(res.ProjectivePointNorm, decimalPlaces)),
		fmt.Sprintf("mu_norm = %s", formatEigenFloat(res.Condition, decimalPlaces)),
		fmt.Sprintf("rho = %s", formatEigenFloat(res.DistanceToIllPosedness, decimalPlaces)),
	)
}

func formatBlumRootDiagnosticsResult(res *blumRootDiagnosticsResult) string {
	if res == nil {
		return formatBlumFields(formatStatus(blumStatusUnsupported))
	}
	return formatBlumFields(
		formatStatus(res.Status),
		fmt.Sprintf("degree = %d", res.Degree),
		fmt.Sprintf("discriminant = %s", res.Discriminant),
		fmt.Sprintf("resultant = %s", res.Resultant),
		fmt.Sprintf("repeated_root = %t", res.RepeatedRoot),
		fmt.Sprintf("squarefree_degree = %d", res.SquarefreeDegree),
		fmt.Sprintf("multiple_root_count = %d", res.MultipleRootCount),
	)
}

func blumSquarefreePartPolyOverField(p *PolyOverField) (*PolyOverField, error) {
	factors, err := Squarefree(p)
	if err != nil {
		return nil, err
	}
	if len(factors) == 0 {
		return NewPolyOverFieldConst(rationalOne), nil
	}
	part := NewPolyOverFieldConst(rationalOne)
	for i := 1; i < len(factors); i++ {
		factor := normalizePolyOverFieldInput(factors[i])
		if factor == nil || factor.IsZero() || factor.IsOne() {
			continue
		}
		part = part.Mul(factor)
	}
	return normalizePolyOverFieldInput(part), nil
}
