package polynomial

import (
	"fmt"
	"math"
	"regexp"
	"strings"
)

type numericIVPResult struct {
	H          float64
	T          []float64
	W          []float64
	HUsed      []float64
	ErrorEst   []float64
	Levels     []int
	Iterations []int
	ErrorLabel string
}

func EulerIVPString(expr, aRaw, bRaw, alphaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: euler_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := eulerIVP(f, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func TaylorIVPString(expr, aRaw, bRaw, alphaRaw, nRaw, orderRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: taylor_ivp(f, a, b, alpha, N, order[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	order, err := parseStandalonePositiveInt(orderRaw)
	if err != nil {
		return "", fmt.Errorf("invalid order: %w", err)
	}
	derivs, err := buildTaylorDerivativeFunctions(expr, tVar, yVar, order)
	if err != nil {
		return "", err
	}
	res, err := taylorIVP(derivs, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func MidpointIVPString(expr, aRaw, bRaw, alphaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: midpoint_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := midpointIVP(f, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func ModifiedEulerIVPString(expr, aRaw, bRaw, alphaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: modified_euler_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := modifiedEulerIVP(f, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func RK4IVPString(expr, aRaw, bRaw, alphaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: rk4_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := rk4IVP(f, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func RKF45IVPString(expr, aRaw, bRaw, alphaRaw, tolRaw, hmaxRaw, hminRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: rkf45_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
	}
	a, b, alpha, err := parseIVPAdaptiveBaseArgs(aRaw, bRaw, alphaRaw)
	if err != nil {
		return "", err
	}
	tol, hmax, hmin, err := parseToleranceAndStepBounds(tolRaw, hmaxRaw, hminRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := rkf45IVP(f, a, b, alpha, tol, hmax, hmin)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func AdamsPredictorCorrectorString(expr, aRaw, bRaw, alphaRaw, nRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: adams_pc_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := adamsPredictorCorrectorIVP(f, a, b, alpha, n)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func AdamsVariablePCString(expr, aRaw, bRaw, alphaRaw, tolRaw, hmaxRaw, hminRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: adams_pc_variable_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
	}
	a, b, alpha, err := parseIVPAdaptiveBaseArgs(aRaw, bRaw, alphaRaw)
	if err != nil {
		return "", err
	}
	tol, hmax, hmin, err := parseToleranceAndStepBounds(tolRaw, hmaxRaw, hminRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := adamsVariablePCIVP(f, a, b, alpha, tol, hmax, hmin)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func ImplicitTrapezoidIVPString(expr, aRaw, bRaw, alphaRaw, nRaw, tolRaw, maxIterRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: implicit_trapezoid_ivp(f, a, b, alpha, N, tol, max_iter[, tvar[, yvar]])")
	}
	a, b, alpha, n, err := parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw)
	if err != nil {
		return "", err
	}
	tol, err := parseStandalonePositiveFloat(tolRaw)
	if err != nil {
		return "", fmt.Errorf("invalid tolerance: %w", err)
	}
	maxIter, err := parseStandalonePositiveInt(maxIterRaw)
	if err != nil {
		return "", fmt.Errorf("invalid max iteration count: %w", err)
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	fyExpr, err := DifferentiateString(expr, yVar)
	if err != nil {
		return "", fmt.Errorf("implicit trapezoid requires differentiability in %s: %w", yVar, err)
	}
	fy, err := compileNumericFunction2D(fyExpr, tVar, yVar)
	if err != nil {
		return "", fmt.Errorf("could not evaluate fy numerically: %w", err)
	}
	res, err := implicitTrapezoidIVP(f, fy, a, b, alpha, n, tol, maxIter)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func ExtrapolationIVPString(expr, aRaw, bRaw, alphaRaw, tolRaw, hmaxRaw, hminRaw string, decimalPlaces int, optArgs ...string) (string, error) {
	tVar, yVar, err := parseIVPVariables(optArgs...)
	if err != nil {
		return "", fmt.Errorf("usage: extrapolation_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
	}
	a, b, alpha, err := parseIVPAdaptiveBaseArgs(aRaw, bRaw, alphaRaw)
	if err != nil {
		return "", err
	}
	tol, hmax, hmin, err := parseToleranceAndStepBounds(tolRaw, hmaxRaw, hminRaw)
	if err != nil {
		return "", err
	}
	f, err := compileNumericFunction2D(expr, tVar, yVar)
	if err != nil {
		return "", err
	}
	res, err := extrapolationIVP(f, a, b, alpha, tol, hmax, hmin)
	if err != nil {
		return "", err
	}
	return formatIVPResultString(res, decimalPlaces), nil
}

func parseIVPFixedStepArgs(aRaw, bRaw, alphaRaw, nRaw string) (float64, float64, float64, int, error) {
	a, b, alpha, err := parseIVPAdaptiveBaseArgs(aRaw, bRaw, alphaRaw)
	if err != nil {
		return 0, 0, 0, 0, err
	}
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return 0, 0, 0, 0, fmt.Errorf("invalid N: %w", err)
	}
	if n < 1 {
		return 0, 0, 0, 0, fmt.Errorf("N must be at least 1")
	}
	return a, b, alpha, n, nil
}

func parseIVPAdaptiveBaseArgs(aRaw, bRaw, alphaRaw string) (float64, float64, float64, error) {
	a, err := parseStandaloneRealFloat(aRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid a: %w", err)
	}
	b, err := parseStandaloneRealFloat(bRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid b: %w", err)
	}
	if !(b > a) {
		return 0, 0, 0, fmt.Errorf("expected b > a")
	}
	alpha, err := parseStandaloneRealFloat(alphaRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid alpha: %w", err)
	}
	return a, b, alpha, nil
}

func parseToleranceAndStepBounds(tolRaw, hmaxRaw, hminRaw string) (float64, float64, float64, error) {
	tol, err := parseStandalonePositiveFloat(tolRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid tolerance: %w", err)
	}
	hmax, err := parseStandalonePositiveFloat(hmaxRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid hmax: %w", err)
	}
	hmin, err := parseStandalonePositiveFloat(hminRaw)
	if err != nil {
		return 0, 0, 0, fmt.Errorf("invalid hmin: %w", err)
	}
	if hmin > hmax {
		return 0, 0, 0, fmt.Errorf("expected hmin <= hmax")
	}
	return tol, hmax, hmin, nil
}

func parseIVPVariables(optArgs ...string) (string, string, error) {
	tVar := "t"
	yVar := "y"
	switch len(optArgs) {
	case 0:
		return tVar, yVar, nil
	case 1:
		return normalizeStandaloneVariable(optArgs[0], "t"), yVar, nil
	case 2:
		return normalizeStandaloneVariable(optArgs[0], "t"), normalizeStandaloneVariable(optArgs[1], "y"), nil
	default:
		return "", "", fmt.Errorf("too many variable arguments")
	}
}

func buildTaylorDerivativeFunctions(fExpr, tVar, yVar string, order int) ([]func(float64, float64) (float64, error), error) {
	if order < 1 {
		return nil, fmt.Errorf("order must be at least 1")
	}
	safeT := "ivptempxt"
	safeY := "ivptempyy"
	current := replaceStandaloneIdentifier(fExpr, tVar, safeT)
	current = replaceStandaloneIdentifier(current, yVar, safeY)
	safeFExpr := current
	funcs := make([]func(float64, float64) (float64, error), order)
	for i := 0; i < order; i++ {
		fn, err := compileNumericFunction2D(current, safeT, safeY)
		if err != nil {
			return nil, fmt.Errorf("could not compile Taylor derivative %d: %w", i+1, err)
		}
		funcs[i] = fn
		if i == order-1 {
			break
		}
		dt, err := DifferentiateString(current, safeT)
		if err != nil {
			return nil, fmt.Errorf("could not differentiate derivative %d with respect to %s: %w", i+1, tVar, err)
		}
		dy, err := DifferentiateString(current, safeY)
		if err != nil {
			return nil, fmt.Errorf("could not differentiate derivative %d with respect to %s: %w", i+1, yVar, err)
		}
		current = fmt.Sprintf("((%s) + ((%s) * (%s)))", dt, dy, safeFExpr)
	}
	return funcs, nil
}

func replaceStandaloneIdentifier(expr, oldName, newName string) string {
	oldName = strings.TrimSpace(oldName)
	newName = strings.TrimSpace(newName)
	if oldName == "" || oldName == newName {
		return expr
	}
	pattern := regexp.MustCompile(`\b` + regexp.QuoteMeta(oldName) + `\b`)
	return pattern.ReplaceAllString(expr, newName)
}

func eulerIVP(f func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		fi, err := f(times[i], vals[i])
		if err != nil {
			return nil, fmt.Errorf("step %d: %w", i+1, err)
		}
		times[i+1] = a + float64(i+1)*h
		vals[i+1] = vals[i] + h*fi
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func taylorIVP(derivs []func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	if len(derivs) == 0 {
		return nil, fmt.Errorf("Taylor derivative list must not be empty")
	}
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		t := times[i]
		w := vals[i]
		sum := 0.0
		pow := h
		fact := 1.0
		for j, fn := range derivs {
			if j > 0 {
				pow *= h
				fact *= float64(j + 1)
			}
			v, err := fn(t, w)
			if err != nil {
				return nil, fmt.Errorf("step %d derivative %d: %w", i+1, j+1, err)
			}
			sum += (pow / fact) * v
		}
		times[i+1] = a + float64(i+1)*h
		vals[i+1] = w + sum
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func midpointIVP(f func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		k1, err := f(times[i], vals[i])
		if err != nil {
			return nil, fmt.Errorf("step %d: %w", i+1, err)
		}
		mid, err := f(times[i]+h/2, vals[i]+(h/2)*k1)
		if err != nil {
			return nil, fmt.Errorf("step %d midpoint: %w", i+1, err)
		}
		times[i+1] = a + float64(i+1)*h
		vals[i+1] = vals[i] + h*mid
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func modifiedEulerIVP(f func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		f0, err := f(times[i], vals[i])
		if err != nil {
			return nil, fmt.Errorf("step %d: %w", i+1, err)
		}
		predictor := vals[i] + h*f0
		f1, err := f(times[i]+h, predictor)
		if err != nil {
			return nil, fmt.Errorf("step %d predictor: %w", i+1, err)
		}
		times[i+1] = a + float64(i+1)*h
		vals[i+1] = vals[i] + (h/2)*(f0+f1)
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func rk4Step(f func(float64, float64) (float64, error), t, w, h float64) (float64, error) {
	k1, err := f(t, w)
	if err != nil {
		return 0, err
	}
	k1 *= h
	k2, err := f(t+h/2, w+k1/2)
	if err != nil {
		return 0, err
	}
	k2 *= h
	k3, err := f(t+h/2, w+k2/2)
	if err != nil {
		return 0, err
	}
	k3 *= h
	k4, err := f(t+h, w+k3)
	if err != nil {
		return 0, err
	}
	k4 *= h
	return w + (k1+2*k2+2*k3+k4)/6, nil
}

func rk4StartupValues(f func(float64, float64) (float64, error), t0, w0, h float64) ([4]float64, [4]float64, error) {
	var ts [4]float64
	var ws [4]float64
	ts[0], ws[0] = t0, w0
	for i := 1; i <= 3; i++ {
		next, err := rk4Step(f, ts[i-1], ws[i-1], h)
		if err != nil {
			return ts, ws, fmt.Errorf("RK4 startup step %d: %w", i, err)
		}
		ts[i] = t0 + float64(i)*h
		ws[i] = next
	}
	return ts, ws, nil
}

func rk4IVP(f func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		next, err := rk4Step(f, times[i], vals[i], h)
		if err != nil {
			return nil, fmt.Errorf("step %d: %w", i+1, err)
		}
		times[i+1] = a + float64(i+1)*h
		vals[i+1] = next
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func rkf45IVP(f func(float64, float64) (float64, error), a, b, alpha, tol, hmax, hmin float64) (*numericIVPResult, error) {
	times := []float64{a}
	vals := []float64{alpha}
	hUsed := []float64{0}
	errEst := []float64{0}
	t := a
	w := alpha
	h := hmax
	if h > b-a {
		h = b - a
	}
	for t < b {
		k1, err := f(t, w)
		if err != nil {
			return nil, fmt.Errorf("RKF K1: %w", err)
		}
		k1 *= h
		k2, err := f(t+h/4, w+k1/4)
		if err != nil {
			return nil, fmt.Errorf("RKF K2: %w", err)
		}
		k2 *= h
		k3, err := f(t+3*h/8, w+3*k1/32+9*k2/32)
		if err != nil {
			return nil, fmt.Errorf("RKF K3: %w", err)
		}
		k3 *= h
		k4, err := f(t+12*h/13, w+1932*k1/2197-7200*k2/2197+7296*k3/2197)
		if err != nil {
			return nil, fmt.Errorf("RKF K4: %w", err)
		}
		k4 *= h
		k5, err := f(t+h, w+439*k1/216-8*k2+3680*k3/513-845*k4/4104)
		if err != nil {
			return nil, fmt.Errorf("RKF K5: %w", err)
		}
		k5 *= h
		k6, err := f(t+h/2, w-8*k1/27+2*k2-3544*k3/2565+1859*k4/4104-11*k5/40)
		if err != nil {
			return nil, fmt.Errorf("RKF K6: %w", err)
		}
		k6 *= h
		r := math.Abs(k1/360 - 128*k3/4275 - 2197*k4/75240 + k5/50 + 2*k6/55)
		if h != 0 {
			r /= h
		}
		if r <= tol {
			t += h
			w = w + 25*k1/216 + 1408*k3/2565 + 2197*k4/4104 - k5/5
			times = append(times, t)
			vals = append(vals, w)
			hUsed = append(hUsed, h)
			errEst = append(errEst, r)
			if t >= b {
				break
			}
		}
		delta := 4.0
		if r > 0 {
			delta = 0.84 * math.Pow(tol/r, 0.25)
		}
		switch {
		case delta <= 0.1:
			h *= 0.1
		case delta >= 4:
			h *= 4
		default:
			h *= delta
		}
		if h > hmax {
			h = hmax
		}
		if t >= b {
			break
		}
		if t+h > b {
			h = b - t
		}
		if h < hmin {
			return nil, fmt.Errorf("minimum h exceeded")
		}
	}
	return &numericIVPResult{T: times, W: vals, HUsed: hUsed, ErrorEst: errEst, ErrorLabel: "R"}, nil
}

func adamsPredictorCorrectorIVP(f func(float64, float64) (float64, error), a, b, alpha float64, n int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	times[0], vals[0] = a, alpha
	start := minIntIVP(3, n)
	for i := 1; i <= start; i++ {
		next, err := rk4Step(f, times[i-1], vals[i-1], h)
		if err != nil {
			return nil, fmt.Errorf("RK4 startup step %d: %w", i, err)
		}
		times[i] = a + float64(i)*h
		vals[i] = next
	}
	for i := 4; i <= n; i++ {
		f3, err := f(times[i-1], vals[i-1])
		if err != nil {
			return nil, err
		}
		f2, err := f(times[i-2], vals[i-2])
		if err != nil {
			return nil, err
		}
		f1, err := f(times[i-3], vals[i-3])
		if err != nil {
			return nil, err
		}
		f0, err := f(times[i-4], vals[i-4])
		if err != nil {
			return nil, err
		}
		times[i] = a + float64(i)*h
		wp := vals[i-1] + h*(55*f3-59*f2+37*f1-9*f0)/24
		ftp, err := f(times[i], wp)
		if err != nil {
			return nil, err
		}
		vals[i] = vals[i-1] + h*(9*ftp+19*f3-5*f2+f1)/24
	}
	return &numericIVPResult{H: h, T: times, W: vals}, nil
}

func adamsVariablePCIVP(f func(float64, float64) (float64, error), a, b, alpha, tol, hmax, hmin float64) (*numericIVPResult, error) {
	acceptedT := []float64{a}
	acceptedW := []float64{alpha}
	hLog := []float64{0}
	sigmaLog := []float64{0}
	last := false
	h := hmax
	if a+4*h > b {
		h = (b - a) / 4
		last = true
	}
	if h < hmin {
		return nil, fmt.Errorf("minimum h exceeded")
	}
	ts, ws, err := rk4StartupValues(f, a, alpha, h)
	if err != nil {
		return nil, err
	}
	nflag := true
	for {
		t := ts[3] + h
		f3, err := f(ts[3], ws[3])
		if err != nil {
			return nil, err
		}
		f2, err := f(ts[2], ws[2])
		if err != nil {
			return nil, err
		}
		f1, err := f(ts[1], ws[1])
		if err != nil {
			return nil, err
		}
		f0, err := f(ts[0], ws[0])
		if err != nil {
			return nil, err
		}
		wp := ws[3] + h*(55*f3-59*f2+37*f1-9*f0)/24
		ftp, err := f(t, wp)
		if err != nil {
			return nil, err
		}
		wc := ws[3] + h*(9*ftp+19*f3-5*f2+f1)/24
		sigma := 19 * math.Abs(wc-wp) / (270 * h)
		if sigma <= tol {
			if nflag {
				for i := 1; i <= 3; i++ {
					acceptedT = append(acceptedT, ts[i])
					acceptedW = append(acceptedW, ws[i])
					hLog = append(hLog, h)
					sigmaLog = append(sigmaLog, sigma)
				}
			}
			acceptedT = append(acceptedT, t)
			acceptedW = append(acceptedW, wc)
			hLog = append(hLog, h)
			sigmaLog = append(sigmaLog, sigma)
			if t >= b {
				break
			}
			if last {
				break
			}
			if sigma <= 0.1*tol || t+h > b {
				q := 4.0
				if sigma > 0 {
					q = math.Pow(tol/(2*sigma), 0.25)
				}
				if q > 4 {
					h *= 4
				} else {
					h *= q
				}
				if h > hmax {
					h = hmax
				}
				baseT := t
				baseW := wc
				last = false
				if baseT+4*h > b {
					h = (b - baseT) / 4
					last = true
				}
				if h < hmin {
					return nil, fmt.Errorf("minimum h exceeded")
				}
				ts, ws, err = rk4StartupValues(f, baseT, baseW, h)
				if err != nil {
					return nil, err
				}
				nflag = true
				continue
			}
			ts[0], ts[1], ts[2], ts[3] = ts[1], ts[2], ts[3], t
			ws[0], ws[1], ws[2], ws[3] = ws[1], ws[2], ws[3], wc
			nflag = false
			continue
		}
		baseT := ts[0]
		baseW := ws[0]
		if !nflag {
			baseT = ts[3]
			baseW = ws[3]
		}
		q := math.Pow(tol/(2*sigma), 0.25)
		if q < 0.1 {
			h *= 0.1
		} else {
			h *= q
		}
		if h < hmin {
			return nil, fmt.Errorf("minimum h exceeded")
		}
		last = false
		if baseT+4*h > b {
			h = (b - baseT) / 4
			last = true
		}
		ts, ws, err = rk4StartupValues(f, baseT, baseW, h)
		if err != nil {
			return nil, err
		}
		nflag = true
	}
	return &numericIVPResult{T: acceptedT, W: acceptedW, HUsed: hLog, ErrorEst: sigmaLog, ErrorLabel: "sigma"}, nil
}

func implicitTrapezoidIVP(f, fy func(float64, float64) (float64, error), a, b, alpha float64, n int, tol float64, maxIter int) (*numericIVPResult, error) {
	h := (b - a) / float64(n)
	times := make([]float64, n+1)
	vals := make([]float64, n+1)
	iters := make([]int, n+1)
	times[0], vals[0] = a, alpha
	for i := 0; i < n; i++ {
		fi, err := f(times[i], vals[i])
		if err != nil {
			return nil, fmt.Errorf("step %d: %w", i+1, err)
		}
		k1 := vals[i] + (h/2)*fi
		w0 := k1
		converged := false
		for j := 1; j <= maxIter; j++ {
			fn, err := f(times[i]+h, w0)
			if err != nil {
				return nil, fmt.Errorf("step %d Newton iterate %d: %w", i+1, j, err)
			}
			fyn, err := fy(times[i]+h, w0)
			if err != nil {
				return nil, fmt.Errorf("step %d fy iterate %d: %w", i+1, j, err)
			}
			den := 1 - (h/2)*fyn
			if math.Abs(den) < 1e-14 {
				return nil, fmt.Errorf("step %d Newton denominator vanished", i+1)
			}
			w := w0 - (w0-(h/2)*fn-k1)/den
			if math.Abs(w-w0) < tol {
				times[i+1] = a + float64(i+1)*h
				vals[i+1] = w
				iters[i+1] = j
				converged = true
				break
			}
			w0 = w
		}
		if !converged {
			return nil, fmt.Errorf("maximum number of iterations exceeded")
		}
	}
	return &numericIVPResult{H: h, T: times, W: vals, Iterations: iters}, nil
}

func extrapolationIVP(f func(float64, float64) (float64, error), a, b, alpha, tol, hmax, hmin float64) (*numericIVPResult, error) {
	nk := []int{2, 4, 6, 8, 12, 16, 24, 32}
	to := a
	wo := alpha
	h := hmax
	flag := true
	acceptedT := []float64{a}
	acceptedW := []float64{alpha}
	hLog := []float64{0}
	levels := []int{0}
	if to+h > b {
		h = b - to
	}
	y := make([]float64, len(nk))
	for flag {
		accepted := false
		acceptedK := 0
		for k := 0; k < len(nk) && !accepted; k++ {
			hk := h / float64(nk[k])
			t := to
			w2 := wo
			fv, err := f(t, w2)
			if err != nil {
				return nil, err
			}
			w3 := w2 + hk*fv
			t = to + hk
			for j := 1; j <= nk[k]-1; j++ {
				w1 := w2
				w2 = w3
				fmid, err := f(t, w2)
				if err != nil {
					return nil, err
				}
				w3 = w1 + 2*hk*fmid
				t = to + float64(j+1)*hk
			}
			fend, err := f(t, w3)
			if err != nil {
				return nil, err
			}
			y[k] = (w3 + w2 + hk*fend) / 2
			if k >= 1 {
				v := y[0]
				for j := k; j >= 1; j-- {
					q := float64(nk[k]*nk[k]) / float64(nk[j-1]*nk[j-1])
					y[j-1] = y[j] + (y[j]-y[j-1])/(q-1)
				}
				if math.Abs(y[0]-v) <= tol {
					accepted = true
					acceptedK = k + 1
				}
			}
		}
		if !accepted {
			h /= 2
			if h < hmin {
				return nil, fmt.Errorf("minimum h exceeded")
			}
			continue
		}
		wo = y[0]
		to += h
		acceptedT = append(acceptedT, to)
		acceptedW = append(acceptedW, wo)
		hLog = append(hLog, h)
		levels = append(levels, acceptedK)
		if to >= b {
			flag = false
		} else if to+h > b {
			h = b - to
		} else if acceptedK <= 3 && h < 0.5*hmax {
			h *= 2
		}
	}
	return &numericIVPResult{T: acceptedT, W: acceptedW, HUsed: hLog, Levels: levels}, nil
}

func formatIVPResultString(res *numericIVPResult, decimalPlaces int) string {
	if res == nil {
		return "{}"
	}
	parts := []string{}
	if res.H > 0 {
		parts = append(parts, fmt.Sprintf("h = %s", formatEigenFloat(res.H, decimalPlaces)))
	}
	parts = append(parts,
		fmt.Sprintf("t = %s", formatNumericVectorString(res.T, decimalPlaces)),
		fmt.Sprintf("w = %s", formatNumericVectorString(res.W, decimalPlaces)),
	)
	if len(res.HUsed) == len(res.T) && len(res.HUsed) > 0 {
		parts = append(parts, fmt.Sprintf("h_used = %s", formatNumericVectorString(res.HUsed, decimalPlaces)))
	}
	if len(res.ErrorEst) == len(res.T) && len(res.ErrorEst) > 0 {
		label := res.ErrorLabel
		if strings.TrimSpace(label) == "" {
			label = "error"
		}
		parts = append(parts, fmt.Sprintf("%s = %s", label, formatNumericVectorString(res.ErrorEst, decimalPlaces)))
	}
	if len(res.Levels) == len(res.T) && len(res.Levels) > 0 {
		lvlParts := make([]string, len(res.Levels))
		for i, v := range res.Levels {
			lvlParts[i] = fmt.Sprintf("%d", v)
		}
		parts = append(parts, fmt.Sprintf("k = [%s]", strings.Join(lvlParts, ", ")))
	}
	if len(res.Iterations) == len(res.T) && len(res.Iterations) > 0 {
		iterParts := make([]string, len(res.Iterations))
		for i, v := range res.Iterations {
			iterParts[i] = fmt.Sprintf("%d", v)
		}
		parts = append(parts, fmt.Sprintf("iterations = [%s]", strings.Join(iterParts, ", ")))
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func minIntIVP(a, b int) int {
	if a < b {
		return a
	}
	return b
}
