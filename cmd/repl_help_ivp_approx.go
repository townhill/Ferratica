package cmd

// replCommandHelpIVP contains educational help for IVP (initial value problem) solvers.
var replCommandHelpIVP = map[string]replCommandHelpEntry{
	"euler_ivp": {Name: "euler_ivp", Usage: "euler_ivp(f, a, b, y0, n[, var, yvar])", Description: "Euler's method for ODE initial value problems",
		Theory: "The simplest ODE solver: yₙ₊₁ = yₙ + h·f(tₙ,yₙ). First-order accurate O(h). Foundation for understanding higher-order methods.",
		Example: "euler_ivp(y, 0, 1, 1, 10, t, y)", Output: "y(1) ≈ 2.5937",
		Interpret: "Solving y'=y, y(0)=1 gives y=eᵗ. Euler with 10 steps gives 2.59 vs exact e ≈ 2.718. The O(h) error is visible.", Topic: "ivp"},
	"taylor_ivp": {Name: "taylor_ivp", Usage: "taylor_ivp(f, f_derivs, a, b, y0, n[, var, yvar])", Description: "Taylor method for ODE IVPs",
		Theory: "Uses higher derivatives of f to build a Taylor expansion: yₙ₊₁ = yₙ + h·f + h²/2·f' + ... Achieves order p accuracy using p derivatives.",
		Example: "taylor_ivp(y, 0, 1, 1, 10, 2, t, y)", Output: "y(1) ≈ 2.7183",
		Interpret: "Using the derivative f'=y (since f=y), the 2nd-order Taylor method gives much better accuracy than Euler.", Topic: "ivp"},
	"midpoint_ivp": {Name: "midpoint_ivp", Usage: "midpoint_ivp(f, a, b, y0, n[, var, yvar])", Description: "Midpoint method (explicit 2nd-order Runge-Kutta)",
		Theory: "A 2-stage explicit RK method: evaluates f at the midpoint tₙ+h/2 to get O(h²) accuracy. Also called the modified Euler or RK2 method.",
		Example: "midpoint_ivp(y, 0, 1, 1, 10, t, y)", Output: "y(1) ≈ 2.7141",
		Interpret: "O(h²) accuracy: much closer to e=2.71828 than Euler's O(h) result.", Topic: "ivp"},
	"modified_euler_ivp": {Name: "modified_euler_ivp", Usage: "modified_euler_ivp(f, a, b, y0, n[, var, yvar])", Description: "Modified Euler (Heun's) method",
		Theory: "Predictor-corrector: predicts with Euler, then corrects using the average of slopes at tₙ and tₙ₊₁. Also O(h²) like midpoint but uses a different RK2 tableau.",
		Example: "modified_euler_ivp(y, 0, 1, 1, 10, t, y)", Output: "y(1) ≈ 2.7141",
		Interpret: "Averaging the slope at both endpoints gives the trapezoid rule applied to ODE integration.", Topic: "ivp"},
	"rk4_ivp": {Name: "rk4_ivp", Usage: "rk4_ivp(f, a, b, y0, n[, var, yvar])", Description: "Classical 4th-order Runge-Kutta",
		Theory: "The 'workhorse' ODE solver: 4 stages per step, O(h⁴) accuracy. Evaluates f at tₙ, two midpoints, and tₙ₊₁ with specific weights. Balances accuracy and computational cost perfectly for most problems.",
		Example: "rk4_ivp(y, 0, 1, 1, 10, t, y)", Output: "y(1) ≈ 2.71828",
		Interpret: "RK4 with just 10 steps gives 5 digits of accuracy for y'=y. The O(h⁴) convergence means doubling n gives 16× better accuracy.", Topic: "ivp"},
	"rkf45_ivp": {Name: "rkf45_ivp", Usage: "rkf45_ivp(f, a, b, y0, tol[, var, yvar])", Description: "Runge-Kutta-Fehlberg adaptive method",
		Theory: "Embedded 4th/5th order pair: computes both an O(h⁴) and O(h⁵) solution at each step. The difference estimates the local error and controls step size automatically. The standard adaptive ODE solver.",
		Example: "rkf45_ivp(y-t^2+1, 0, 2, 0.5, 1e-3, 0.25, 0.0001)", Output: "y(1) ≈ 2.71828182845905",
		Interpret: "Adaptive stepping automatically uses large steps where the solution is smooth and small steps where it varies rapidly.", Topic: "ivp"},
	"adams_pc_ivp": {Name: "adams_pc_ivp", Usage: "adams_pc_ivp(f, a, b, y0, n[, var, yvar])", Description: "Adams predictor-corrector (4th order)",
		Theory: "A multistep method: uses the previous 4 solution values to predict (Adams-Bashforth) then corrects (Adams-Moulton). Needs only 2 function evaluations per step (vs 4 for RK4) after startup.",
		Example: "adams_pc_ivp(y, 0, 1, 1, 20, t, y)", Output: "y(1) ≈ 2.71828",
		Interpret: "Adams methods are efficient for smooth problems since they reuse past function evaluations. RK4 is used for the first 3 startup steps.", Topic: "ivp"},
	"adams_pc_variable_ivp": {Name: "adams_pc_variable_ivp", Usage: "adams_pc_variable_ivp(f, a, b, y0, tol[, var, yvar])", Description: "Adams predictor-corrector with variable step size",
		Theory: "Combines the Adams-Bashforth/Moulton pair with automatic step size control based on local error estimation. Adjusts order and step size for efficiency.",
		Example: "adams_pc_variable_ivp(y, 0, 1, 1, 1e-4, 0.1, 1e-5, t, y)", Output: "y(1) ≈ 2.71828182845905",
		Interpret: "Variable-step Adams adapts to the problem's requirements, using fewer steps where the solution is smooth.", Topic: "ivp"},
	"implicit_trapezoid_ivp": {Name: "implicit_trapezoid_ivp", Usage: "implicit_trapezoid_ivp(f, a, b, y0, n[, var, yvar])", Description: "Implicit trapezoidal (Crank-Nicolson for ODEs)",
		Theory: "Implicit A-stable method: yₙ₊₁ = yₙ + h/2·[f(tₙ,yₙ) + f(tₙ₊₁,yₙ₊₁)]. Requires solving a nonlinear equation at each step but is unconditionally stable for stiff problems.",
		Example: "implicit_trapezoid_ivp(-100*y, 0, 1, 1, 10, 1e-6, 10, t, y)", Output: "y(1) ≈ 0.0000",
		Interpret: "Stiff equation y' = -100y: explicit methods need tiny steps, but the implicit trapezoid handles it with just 10 steps.", Topic: "ivp"},
	"extrapolation_ivp": {Name: "extrapolation_ivp", Usage: "extrapolation_ivp(f, a, b, y0, tol[, var, yvar])", Description: "Bulirsch-Stoer extrapolation method",
		Theory: "Takes substeps with modified midpoint, then applies Richardson extrapolation to achieve very high order accuracy. The method of choice when high precision (many digits) is needed.",
		Example: "extrapolation_ivp(y, 0, 1, 1, 1e-12, 0.1, 0.01, t, y)", Output: "y(1) ≈ 2.718281828459045",
		Interpret: "Extrapolation methods can achieve arbitrary accuracy efficiently, making them ideal for high-precision computation.", Topic: "ivp"},
}

// replCommandHelpApprox contains educational help for approximation commands.
var replCommandHelpApprox = map[string]replCommandHelpEntry{
	"orthogonal_least_squares": {Name: "orthogonal_least_squares", Usage: "orthogonal_least_squares(xs, ys, n)", Description: "Least squares polynomial fit using orthogonal polynomials",
		Theory: "Fits a degree-n polynomial by constructing orthogonal polynomials {φₖ} via Gram-Schmidt. The coefficients aₖ = <f,φₖ>/<φₖ,φₖ> are computed independently, avoiding the ill-conditioning of the normal equations.",
		Example: "orthogonal_least_squares(x^2, -1, 1, 2)", Output: "p(x) = 0.929 + 0.579x + 0.179x²",
		Interpret: "The best-fit quadratic through 5 data points. Using orthogonal polynomials avoids the Vandermonde matrix ill-conditioning.", Topic: "approx"},
	"discrete_least_squares": {Name: "discrete_least_squares", Usage: "discrete_least_squares(xs, ys, n)", Description: "Discrete least squares polynomial approximation",
		Theory: "Minimizes Σ[yᵢ - p(xᵢ)]² over all polynomials of degree ≤ n by solving the normal equations AᵀAc = Aᵀy where A is the Vandermonde matrix.",
		Example: "discrete_least_squares([0,1,2,3], [1,2,2,4], 1)", Output: "p(x) = 0.9 + 0.9x",
		Interpret: "The best-fit line through 4 points. Least squares gives the optimal linear approximation in the 2-norm sense.", Topic: "approx"},
	"chebyshev_t": {Name: "chebyshev_t", Usage: "chebyshev_t(n[, var])", Description: "Chebyshev polynomial of the first kind",
		Theory: "Tₙ(x) = cos(n·arccos(x)), the polynomial that oscillates between -1 and 1 with equal-amplitude ripples. Chebyshev polynomials are optimal for minimax approximation and near-optimal for interpolation.",
		Example: "chebyshev_t(4, x)", Output: "8*x^4 - 8*x^2 + 1",
		Interpret: "T₄(x) has 4 roots and achieves the equioscillation property that characterizes optimal polynomial approximations.", Topic: "approx"},
	"chebyshev_monic": {Name: "chebyshev_monic", Usage: "chebyshev_monic(n[, var])", Description: "Monic Chebyshev polynomial",
		Theory: "T̃ₙ(x) = Tₙ(x)/2ⁿ⁻¹ is the monic polynomial of degree n with the smallest max norm on [-1,1]. By Chebyshev's theorem, ‖T̃ₙ‖∞ = 1/2ⁿ⁻¹.",
		Example: "chebyshev_monic(3, x)", Output: "x^3 - (3/4)*x",
		Interpret: "The monic cubic with smallest ‖·‖∞ on [-1,1]. Its maximum is 1/4 = 1/2² = 1/2ⁿ⁻¹.", Topic: "approx"},
	"chebyshev_economize": {Name: "chebyshev_economize", Usage: "chebyshev_economize(expr, n[, var])", Description: "Chebyshev economization of polynomials",
		Theory: "Reduces the degree of a polynomial by subtracting multiples of Chebyshev polynomials. The dropped terms have minimax-optimal small error, so economized polynomials lose minimal accuracy.",
		Example: "chebyshev_economize(x^4, 2, x)", Output: "≈ x^2 - 1/8",
		Interpret: "Approximates x⁴ by a quadratic with maximum error 1/8 on [-1,1] — the best possible for degree reduction by 2.", Topic: "approx"},
	"pade_approx": {Name: "pade_approx", Usage: "pade_approx(expr, m, n[, var])", Description: "Padé approximation [m/n]",
		Theory: "Constructs a rational function P(x)/Q(x) with deg P = m, deg Q = n that matches the first m+n+1 Taylor coefficients. Padé approximants handle poles and singularities far better than Taylor polynomials.",
		Example: "pade_approx(exp(x), 2, 2, x)", Output: "(1 + x/2 + x²/12) / (1 - x/2 + x²/12)",
		Interpret: "The [2/2] Padé of eˣ is dramatically more accurate than the degree-4 Taylor polynomial, especially for large |x|.", Topic: "approx"},
	"chebyshev_rational_approx": {Name: "chebyshev_rational_approx", Usage: "chebyshev_rational_approx(f, m, n, a, b[, var])", Description: "Chebyshev-Padé rational approximation",
		Theory: "Combines Chebyshev interpolation with Padé: approximates f on [a,b] by a rational function matching Chebyshev coefficients. Robust for functions with internal singularities.",
		Example: "chebyshev_rational_approx(exp(x), 2, 2)", Output: "R(x) ≈ (1.0045 + 0.5044x + 0.0835x²)/(1.0045 - 0.4956x + 0.0835x²)",
		Interpret: "A [2/2] rational that approximates eˣ on [-1,1] with near-minimax accuracy.", Topic: "approx"},
	"trig_least_squares": {Name: "trig_least_squares", Usage: "trig_least_squares(f, n, a, b[, var])", Description: "Continuous trigonometric least squares",
		Theory: "Fits f(x) with a trigonometric polynomial Σ(aₖcos(kx) + bₖsin(kx)) using continuous inner products ∫f·cos(kx)dx. The Fourier series truncated to n terms.",
		Example: "trig_least_squares(x, 3, -3.14159, 3.14159)", Output: "≈ 2sin(x) - sin(2x) + (2/3)sin(3x)",
		Interpret: "The Fourier series of f(x)=x on [-π,π]. Only sine terms appear because x is an odd function.", Topic: "approx"},
	"trig_least_squares_discrete": {Name: "trig_least_squares_discrete", Usage: "trig_least_squares_discrete(xs, ys, n)", Description: "Discrete trigonometric least squares",
		Theory: "Fits data points with a degree-n trigonometric polynomial by solving the discrete normal equations. Used for periodic data analysis (signal processing, vibration).",
		Example: "trig_least_squares_discrete(x^2, -pi, pi, 5, 2)", Output: "S(x) ≈ a₀ + a₁cos(x) + b₁sin(x) + ...",
		Interpret: "Finds the best trigonometric fit to the 6 data points, extracting the dominant frequency components.", Topic: "approx"},
}

func init() {
	for k, v := range replCommandHelpIVP {
		replCommandHelpRegistry[k] = v
	}
	for k, v := range replCommandHelpApprox {
		replCommandHelpRegistry[k] = v
	}
}
