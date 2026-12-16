package polynomial

import (
	"fmt"
	"math"
)

type numericBVPResult struct {
	H          float64
	X          []float64
	W          []float64
	WP         []float64
	Iterations int
}

func LinearShootingString(pRaw, qRaw, rRaw, aRaw, bRaw, alphaRaw, betaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: linear_shooting(p, q, r, a, b, alpha, beta, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	alpha, err := parseStandaloneRealFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	beta, err := parseStandaloneRealFloat(betaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid beta: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	p, err := compileNumericFunction1D(pRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid p(%s): %w", variable, err)
	}
	q, err := compileNumericFunction1D(qRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid q(%s): %w", variable, err)
	}
	r, err := compileNumericFunction1D(rRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid r(%s): %w", variable, err)
	}
	res, err := linearShootingBVP(p, q, r, a, b, alpha, beta, n)
	if err != nil {
		return "", err
	}
	return formatBVPResultString(res, decimalPlaces), nil
}

func NonlinearShootingString(fRaw, fyRaw, fypRaw, aRaw, bRaw, alphaRaw, betaRaw, nRaw, tolRaw, maxIterRaw string, decimalPlaces int) (string, error) {
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	alpha, err := parseStandaloneRealFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	beta, err := parseStandaloneRealFloat(betaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid beta: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	tol, err := parseStandalonePositiveFloat(tolRaw)
	if err != nil {
		return "", fmt.Errorf("invalid tolerance: %w", err)
	}
	maxIter, err := parseStandalonePositiveInt(maxIterRaw)
	if err != nil {
		return "", fmt.Errorf("invalid max iteration count: %w", err)
	}
	f, err := compileNumericFunction3D(fRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid f(x,y,yp): %w", err)
	}
	fy, err := compileNumericFunction3D(fyRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid fy(x,y,yp): %w", err)
	}
	fyp, err := compileNumericFunction3D(fypRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid fyp(x,y,yp): %w", err)
	}
	res, err := nonlinearShootingBVP(f, fy, fyp, a, b, alpha, beta, n, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatBVPResultString(res, decimalPlaces), nil
}

func LinearBVPFDString(pRaw, qRaw, rRaw, aRaw, bRaw, alphaRaw, betaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	variable := "x"
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: linear_bvp_fd(p, q, r, a, b, alpha, beta, N[, var])")
	}
	if len(optArgs) == 1 {
		variable = normalizeStandaloneVariable(optArgs[0], "x")
	}
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	alpha, err := parseStandaloneRealFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	beta, err := parseStandaloneRealFloat(betaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid beta: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	p, err := compileNumericFunction1D(pRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid p(%s): %w", variable, err)
	}
	q, err := compileNumericFunction1D(qRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid q(%s): %w", variable, err)
	}
	r, err := compileNumericFunction1D(rRaw, variable)
	if err != nil {
		return "", fmt.Errorf("invalid r(%s): %w", variable, err)
	}
	res, err := linearFiniteDifferenceBVP(p, q, r, a, b, alpha, beta, n)
	if err != nil {
		return "", err
	}
	return formatBVPResultString(res, decimalPlaces), nil
}

func NonlinearBVPFDString(fRaw, fyRaw, fypRaw, aRaw, bRaw, alphaRaw, betaRaw, nRaw, tolRaw, maxIterRaw string, decimalPlaces int) (string, error) {
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return "", fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return "", fmt.Errorf("invalid b: %w", err)
	}
	alpha, err := parseStandaloneRealFloat(alphaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid alpha: %w", err)
	}
	beta, err := parseStandaloneRealFloat(betaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid beta: %w", err)
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid N: %w", err)
	}
	tol, err := parseStandalonePositiveFloat(tolRaw)
	if err != nil {
		return "", fmt.Errorf("invalid tolerance: %w", err)
	}
	maxIter, err := parseStandalonePositiveInt(maxIterRaw)
	if err != nil {
		return "", fmt.Errorf("invalid max iteration count: %w", err)
	}
	f, err := compileNumericFunction3D(fRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid f(x,y,yp): %w", err)
	}
	fy, err := compileNumericFunction3D(fyRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid fy(x,y,yp): %w", err)
	}
	fyp, err := compileNumericFunction3D(fypRaw, "x", "y", "yp")
	if err != nil {
		return "", fmt.Errorf("invalid fyp(x,y,yp): %w", err)
	}
	res, err := nonlinearFiniteDifferenceBVP(f, fy, fyp, a, b, alpha, beta, n, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatBVPResultString(res, decimalPlaces), nil
}

func linearFiniteDifferenceBVP(
	p, q, r func(float64) (float64, error),
	a, b, alpha, beta float64,
	n int,
) (*numericBVPResult, error) {
	if p == nil || q == nil || r == nil {
		return nil, fmt.Errorf("coefficient functions must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 2 {
		return nil, fmt.Errorf("N must be at least 2")
	}
	h := (b - a) / float64(n+1)
	diag := make([]float64, n)
	rhs := make([]float64, n)
	upper := make([]float64, n-1)
	lower := make([]float64, n-1)

	x := a + h
	p1, err := p(x)
	if err != nil {
		return nil, fmt.Errorf("p(x_1): %w", err)
	}
	q1, err := q(x)
	if err != nil {
		return nil, fmt.Errorf("q(x_1): %w", err)
	}
	r1, err := r(x)
	if err != nil {
		return nil, fmt.Errorf("r(x_1): %w", err)
	}
	diag[0] = 2 + h*h*q1
	upper[0] = -1 + (h/2)*p1
	rhs[0] = -h*h*r1 + (1+(h/2)*p1)*alpha

	for i := 2; i <= n-1; i++ {
		x = a + float64(i)*h
		pi, err := p(x)
		if err != nil {
			return nil, fmt.Errorf("p(x_%d): %w", i, err)
		}
		qi, err := q(x)
		if err != nil {
			return nil, fmt.Errorf("q(x_%d): %w", i, err)
		}
		ri, err := r(x)
		if err != nil {
			return nil, fmt.Errorf("r(x_%d): %w", i, err)
		}
		diag[i-1] = 2 + h*h*qi
		upper[i-1] = -1 + (h/2)*pi
		lower[i-2] = -1 - (h/2)*pi
		rhs[i-1] = -h * h * ri
	}

	x = b - h
	pn, err := p(x)
	if err != nil {
		return nil, fmt.Errorf("p(x_%d): %w", n, err)
	}
	qn, err := q(x)
	if err != nil {
		return nil, fmt.Errorf("q(x_%d): %w", n, err)
	}
	rn, err := r(x)
	if err != nil {
		return nil, fmt.Errorf("r(x_%d): %w", n, err)
	}
	diag[n-1] = 2 + h*h*qn
	lower[n-2] = -1 - (h/2)*pn
	rhs[n-1] = -h*h*rn + (1-(h/2)*pn)*beta

	interior, err := solveTridiagonalCrout(diag, upper, lower, rhs)
	if err != nil {
		return nil, err
	}
	return buildBVPResult(a, b, h, alpha, beta, interior, 0), nil
}

func nonlinearFiniteDifferenceBVP(
	f, fy, fyp func(float64, float64, float64) (float64, error),
	a, b, alpha, beta float64,
	n int,
	tol float64,
	maxIter int,
) (*numericBVPResult, error) {
	if f == nil || fy == nil || fyp == nil {
		return nil, fmt.Errorf("nonlinear functions must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 2 {
		return nil, fmt.Errorf("N must be at least 2")
	}
	if !(tol > 0) {
		return nil, fmt.Errorf("tolerance must be > 0")
	}
	if maxIter < 1 {
		return nil, fmt.Errorf("max iteration count must be at least 1")
	}
	h := (b - a) / float64(n+1)
	w := make([]float64, n+2)
	w[0] = alpha
	w[n+1] = beta
	slope := (beta - alpha) / (b - a)
	for i := 1; i <= n; i++ {
		w[i] = alpha + float64(i)*slope*h
	}

	diag := make([]float64, n)
	rhs := make([]float64, n)
	upper := make([]float64, n-1)
	lower := make([]float64, n-1)
	var delta []float64

	for iter := 1; iter <= maxIter; iter++ {
		x := a + h
		t := (w[2] - alpha) / (2 * h)
		fy1, err := fy(x, w[1], t)
		if err != nil {
			return nil, fmt.Errorf("fy(x_1): %w", err)
		}
		fyp1, err := fyp(x, w[1], t)
		if err != nil {
			return nil, fmt.Errorf("fyp(x_1): %w", err)
		}
		f1, err := f(x, w[1], t)
		if err != nil {
			return nil, fmt.Errorf("f(x_1): %w", err)
		}
		diag[0] = 2 + h*h*fy1
		upper[0] = -1 + (h/2)*fyp1
		rhs[0] = -(2*w[1] - w[2] - alpha + h*h*f1)

		for i := 2; i <= n-1; i++ {
			x = a + float64(i)*h
			t = (w[i+1] - w[i-1]) / (2 * h)
			fyi, err := fy(x, w[i], t)
			if err != nil {
				return nil, fmt.Errorf("fy(x_%d): %w", i, err)
			}
			fypi, err := fyp(x, w[i], t)
			if err != nil {
				return nil, fmt.Errorf("fyp(x_%d): %w", i, err)
			}
			fi, err := f(x, w[i], t)
			if err != nil {
				return nil, fmt.Errorf("f(x_%d): %w", i, err)
			}
			diag[i-1] = 2 + h*h*fyi
			upper[i-1] = -1 + (h/2)*fypi
			lower[i-2] = -1 - (h/2)*fypi
			rhs[i-1] = -(2*w[i] - w[i+1] - w[i-1] + h*h*fi)
		}

		x = b - h
		t = (beta - w[n-1]) / (2 * h)
		fyn, err := fy(x, w[n], t)
		if err != nil {
			return nil, fmt.Errorf("fy(x_%d): %w", n, err)
		}
		fypn, err := fyp(x, w[n], t)
		if err != nil {
			return nil, fmt.Errorf("fyp(x_%d): %w", n, err)
		}
		fn, err := f(x, w[n], t)
		if err != nil {
			return nil, fmt.Errorf("f(x_%d): %w", n, err)
		}
		diag[n-1] = 2 + h*h*fyn
		lower[n-2] = -1 - (h/2)*fypn
		rhs[n-1] = -(2*w[n] - w[n-1] - beta + h*h*fn)

		delta, err = solveTridiagonalCrout(diag, upper, lower, rhs)
		if err != nil {
			return nil, err
		}
		maxNorm := 0.0
		for i := 1; i <= n; i++ {
			w[i] += delta[i-1]
			maxNorm = math.Max(maxNorm, math.Abs(delta[i-1]))
		}
		if maxNorm <= tol {
			return buildBVPResult(a, b, h, alpha, beta, w[1:n+1], iter), nil
		}
	}

	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func linearShootingBVP(
	p, q, r func(float64) (float64, error),
	a, b, alpha, beta float64,
	n int,
) (*numericBVPResult, error) {
	if p == nil || q == nil || r == nil {
		return nil, fmt.Errorf("coefficient functions must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 1 {
		return nil, fmt.Errorf("N must be at least 1")
	}
	h := (b - a) / float64(n)
	xs := make([]float64, n+1)
	w := make([]float64, n+1)
	wp := make([]float64, n+1)
	u1Vals := make([]float64, n+1)
	u2Vals := make([]float64, n+1)
	v1Vals := make([]float64, n+1)
	v2Vals := make([]float64, n+1)
	for i := range xs {
		xs[i] = a + float64(i)*h
	}

	u1, u2 := alpha, 0.0
	v1, v2 := 0.0, 1.0
	u1Vals[0] = u1
	u2Vals[0] = u2
	v1Vals[0] = v1
	v2Vals[0] = v2
	for i := 0; i < n; i++ {
		x := xs[i]
		var err error
		u1, u2, err = rk4LinearShootingStep(p, q, r, x, h, u1, u2)
		if err != nil {
			return nil, err
		}
		v1, v2, err = rk4LinearHomogeneousStep(p, q, x, h, v1, v2)
		if err != nil {
			return nil, err
		}
		u1Vals[i+1] = u1
		u2Vals[i+1] = u2
		v1Vals[i+1] = v1
		v2Vals[i+1] = v2
	}
	if math.Abs(v1Vals[n]) <= 1e-14 {
		return nil, fmt.Errorf("linear shooting failed: terminal homogeneous solution is zero")
	}
	c := (beta - u1Vals[n]) / v1Vals[n]
	w[0] = alpha
	wp[0] = c
	for i := 1; i <= n; i++ {
		w[i] = u1Vals[i] + c*v1Vals[i]
		wp[i] = u2Vals[i] + c*v2Vals[i]
	}
	return &numericBVPResult{H: h, X: xs, W: w, WP: wp}, nil
}

func nonlinearShootingBVP(
	f, fy, fyp func(float64, float64, float64) (float64, error),
	a, b, alpha, beta float64,
	n int,
	tol float64,
	maxIter int,
) (*numericBVPResult, error) {
	if f == nil || fy == nil || fyp == nil {
		return nil, fmt.Errorf("nonlinear functions must not be nil")
	}
	if !(b > a) {
		return nil, fmt.Errorf("expected b > a")
	}
	if n < 2 {
		return nil, fmt.Errorf("N must be at least 2")
	}
	if !(tol > 0) {
		return nil, fmt.Errorf("tolerance must be > 0")
	}
	if maxIter < 1 {
		return nil, fmt.Errorf("max iteration count must be at least 1")
	}
	h := (b - a) / float64(n)
	xs := make([]float64, n+1)
	for i := range xs {
		xs[i] = a + float64(i)*h
	}
	tk := (beta - alpha) / (b - a)
	for iter := 1; iter <= maxIter; iter++ {
		w := make([]float64, n+1)
		wp := make([]float64, n+1)
		w[0] = alpha
		wp[0] = tk
		u1, u2 := 0.0, 1.0
		for i := 1; i <= n; i++ {
			nextW, nextWP, nextU1, nextU2, err := rk4NonlinearShootingStep(f, fy, fyp, xs[i-1], h, w[i-1], wp[i-1], u1, u2)
			if err != nil {
				return nil, err
			}
			w[i], wp[i] = nextW, nextWP
			u1, u2 = nextU1, nextU2
		}
		if math.Abs(w[n]-beta) <= tol {
			updates := iter - 1
			if updates < 0 {
				updates = 0
			}
			return &numericBVPResult{H: h, X: xs, W: w, WP: wp, Iterations: updates}, nil
		}
		if math.Abs(u1) <= 1e-14 {
			return nil, fmt.Errorf("nonlinear shooting failed: Newton denominator vanished")
		}
		tk -= (w[n] - beta) / u1
	}
	return nil, fmt.Errorf("maximum number of iterations exceeded")
}

func rk4LinearShootingStep(
	p, q, r func(float64) (float64, error),
	x, h, y, yp float64,
) (float64, float64, error) {
	k11 := h * yp
	p0, err := p(x)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", x, err)
	}
	q0, err := q(x)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", x, err)
	}
	r0, err := r(x)
	if err != nil {
		return 0, 0, fmt.Errorf("r(%g): %w", x, err)
	}
	k12 := h * (p0*yp + q0*y + r0)

	xh := x + h/2
	pm, err := p(xh)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", xh, err)
	}
	qm, err := q(xh)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", xh, err)
	}
	rm, err := r(xh)
	if err != nil {
		return 0, 0, fmt.Errorf("r(%g): %w", xh, err)
	}
	k21 := h * (yp + 0.5*k12)
	k22 := h * (pm*(yp+0.5*k12) + qm*(y+0.5*k11) + rm)
	k31 := h * (yp + 0.5*k22)
	k32 := h * (pm*(yp+0.5*k22) + qm*(y+0.5*k21) + rm)

	xe := x + h
	p1, err := p(xe)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", xe, err)
	}
	q1, err := q(xe)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", xe, err)
	}
	r1, err := r(xe)
	if err != nil {
		return 0, 0, fmt.Errorf("r(%g): %w", xe, err)
	}
	k41 := h * (yp + k32)
	k42 := h * (p1*(yp+k32) + q1*(y+k31) + r1)
	return y + (k11+2*k21+2*k31+k41)/6, yp + (k12+2*k22+2*k32+k42)/6, nil
}

func rk4LinearHomogeneousStep(
	p, q func(float64) (float64, error),
	x, h, y, yp float64,
) (float64, float64, error) {
	k11 := h * yp
	p0, err := p(x)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", x, err)
	}
	q0, err := q(x)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", x, err)
	}
	k12 := h * (p0*yp + q0*y)

	xh := x + h/2
	pm, err := p(xh)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", xh, err)
	}
	qm, err := q(xh)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", xh, err)
	}
	k21 := h * (yp + 0.5*k12)
	k22 := h * (pm*(yp+0.5*k12) + qm*(y+0.5*k11))
	k31 := h * (yp + 0.5*k22)
	k32 := h * (pm*(yp+0.5*k22) + qm*(y+0.5*k21))

	xe := x + h
	p1, err := p(xe)
	if err != nil {
		return 0, 0, fmt.Errorf("p(%g): %w", xe, err)
	}
	q1, err := q(xe)
	if err != nil {
		return 0, 0, fmt.Errorf("q(%g): %w", xe, err)
	}
	k41 := h * (yp + k32)
	k42 := h * (p1*(yp+k32) + q1*(y+k31))
	return y + (k11+2*k21+2*k31+k41)/6, yp + (k12+2*k22+2*k32+k42)/6, nil
}

func rk4NonlinearShootingStep(
	f, fy, fyp func(float64, float64, float64) (float64, error),
	x, h, y, yp, u1, u2 float64,
) (float64, float64, float64, float64, error) {
	k11 := h * yp
	f0, err := f(x, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("f(%g): %w", x, err)
	}
	k12 := h * f0
	k21 := h * (yp + 0.5*k12)
	fm1, err := f(x+h/2, y+0.5*k11, yp+0.5*k12)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("f(%g): %w", x+h/2, err)
	}
	k22 := h * fm1
	k31 := h * (yp + 0.5*k22)
	fm2, err := f(x+h/2, y+0.5*k21, yp+0.5*k22)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("f(%g): %w", x+h/2, err)
	}
	k32 := h * fm2
	k41 := h * (yp + k32)
	f1, err := f(x+h, y+k31, yp+k32)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("f(%g): %w", x+h, err)
	}
	k42 := h * f1
	nextY := y + (k11+2*k21+2*k31+k41)/6
	nextYP := yp + (k12+2*k22+2*k32+k42)/6

	k11p := h * u2
	fy0, err := fy(x, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fy(%g): %w", x, err)
	}
	fyp0, err := fyp(x, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fyp(%g): %w", x, err)
	}
	k12p := h * (fy0*u1 + fyp0*u2)
	k21p := h * (u2 + 0.5*k12p)

	fym, err := fy(x+h/2, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fy(%g): %w", x+h/2, err)
	}
	fypm, err := fyp(x+h/2, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fyp(%g): %w", x+h/2, err)
	}
	k22p := h * (fym*(u1+0.5*k11p) + fypm*(u2+0.5*k12p))
	k31p := h * (u2 + 0.5*k22p)
	k32p := h * (fym*(u1+0.5*k21p) + fypm*(u2+0.5*k22p))
	k41p := h * (u2 + k32p)

	fye, err := fy(x+h, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fy(%g): %w", x+h, err)
	}
	fype, err := fyp(x+h, y, yp)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("fyp(%g): %w", x+h, err)
	}
	k42p := h * (fye*(u1+k31p) + fype*(u2+k32p))
	nextU1 := u1 + (k11p+2*k21p+2*k31p+k41p)/6
	nextU2 := u2 + (k12p+2*k22p+2*k32p+k42p)/6
	return nextY, nextYP, nextU1, nextU2, nil
}

func solveTridiagonalCrout(diag, upper, lower, rhs []float64) ([]float64, error) {
	n := len(diag)
	if n == 0 {
		return nil, fmt.Errorf("tridiagonal system must not be empty")
	}
	if len(rhs) != n {
		return nil, fmt.Errorf("rhs length mismatch")
	}
	if n == 1 {
		if math.Abs(diag[0]) <= 1e-14 {
			return nil, fmt.Errorf("singular tridiagonal system")
		}
		return []float64{rhs[0] / diag[0]}, nil
	}
	if len(upper) != n-1 || len(lower) != n-1 {
		return nil, fmt.Errorf("tridiagonal band length mismatch")
	}

	lDiag := make([]float64, n)
	uDiag := make([]float64, n-1)
	z := make([]float64, n)

	lDiag[0] = diag[0]
	if math.Abs(lDiag[0]) <= 1e-14 {
		return nil, fmt.Errorf("singular tridiagonal system")
	}
	uDiag[0] = upper[0] / lDiag[0]
	z[0] = rhs[0] / lDiag[0]
	for i := 1; i <= n-2; i++ {
		lDiag[i] = diag[i] - lower[i-1]*uDiag[i-1]
		if math.Abs(lDiag[i]) <= 1e-14 {
			return nil, fmt.Errorf("singular tridiagonal system")
		}
		uDiag[i] = upper[i] / lDiag[i]
		z[i] = (rhs[i] - lower[i-1]*z[i-1]) / lDiag[i]
	}
	lDiag[n-1] = diag[n-1] - lower[n-2]*uDiag[n-2]
	if math.Abs(lDiag[n-1]) <= 1e-14 {
		return nil, fmt.Errorf("singular tridiagonal system")
	}
	z[n-1] = (rhs[n-1] - lower[n-2]*z[n-2]) / lDiag[n-1]

	out := make([]float64, n)
	out[n-1] = z[n-1]
	for i := n - 2; i >= 0; i-- {
		out[i] = z[i] - uDiag[i]*out[i+1]
	}
	return out, nil
}

func buildBVPResult(a, b, h, alpha, beta float64, interior []float64, iterations int) *numericBVPResult {
	xs := make([]float64, len(interior)+2)
	ws := make([]float64, len(interior)+2)
	for i := range xs {
		xs[i] = a + float64(i)*h
	}
	ws[0] = alpha
	ws[len(ws)-1] = beta
	copy(ws[1:], interior)
	return &numericBVPResult{
		H:          h,
		X:          xs,
		W:          ws,
		Iterations: iterations,
	}
}

func formatBVPResultString(res *numericBVPResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	wpPart := ""
	if len(res.WP) == len(res.W) && len(res.WP) > 0 {
		wpPart = fmt.Sprintf(", wp = %s", formatNumericVectorString(res.WP, decimalPlaces))
	}
	if res.Iterations > 0 {
		return fmt.Sprintf("{h = %s, x = %s, w = %s%s, iterations = %d}",
			formatEigenFloat(res.H, decimalPlaces),
			formatNumericVectorString(res.X, decimalPlaces),
			formatNumericVectorString(res.W, decimalPlaces),
			wpPart,
			res.Iterations,
		)
	}
	return fmt.Sprintf("{h = %s, x = %s, w = %s%s}",
		formatEigenFloat(res.H, decimalPlaces),
		formatNumericVectorString(res.X, decimalPlaces),
		formatNumericVectorString(res.W, decimalPlaces),
		wpPart,
	)
}
