package cmd

// replCommandHelpEigen contains educational help for eigenvalue commands.
var replCommandHelpEigen = map[string]replCommandHelpEntry{
	"power_method": {Name: "power_method", Usage: "power_method(A, x0[, tol[, N]])", Description: "Power method for dominant eigenvalue",
		Theory: "Repeatedly multiplies x ← Ax/‖Ax‖, converging to the eigenvector of the largest eigenvalue. Rate depends on |λ₁/λ₂|: the more separated the top two eigenvalues, the faster it converges.",
		Example: "power_method([[2,1],[1,3]], [1,1], 1e-8, 50)", Output: "λ ≈ 3.618, v ≈ [0.526, 0.851]",
		Interpret: "The dominant eigenvalue is (5+√5)/2 ≈ 3.618 with eigenvector pointing toward [1, φ] where φ is the golden ratio.", Topic: "eigen"},
	"power_method_aitken": {Name: "power_method_aitken", Usage: "power_method_aitken(A, x0[, tol[, N]])", Description: "Power method with Aitken acceleration",
		Theory: "Applies Aitken's Δ² extrapolation to the eigenvalue sequence from the power method, accelerating the linear convergence to superlinear.",
		Example: "power_method_aitken([[2,1],[1,3]], [1,1], 1e-8, 50)", Output: "λ ≈ 3.618",
		Interpret: "Aitken acceleration converges in fewer iterations when |λ₁/λ₂| is close to 1 (slow power method).", Topic: "eigen"},
	"symmetric_power_method": {Name: "symmetric_power_method", Usage: "symmetric_power_method(A, x0[, tol[, N]])", Description: "Power method for symmetric matrices",
		Theory: "Exploits symmetry: uses the Rayleigh quotient ρ(x) = xᵀAx/xᵀx for eigenvalue estimates, which converges quadratically for symmetric matrices (vs linear for the general power method).",
		Example: "symmetric_power_method([[4,1],[1,3]], [1,0])", Output: "λ ≈ 4.3028",
		Interpret: "The Rayleigh quotient gives quadratic convergence, reaching machine precision in ~15 iterations.", Topic: "eigen"},
	"symmetric_power_method_aitken": {Name: "symmetric_power_method_aitken", Usage: "symmetric_power_method_aitken(A, x0[, tol[, N]])", Description: "Symmetric power method with Aitken acceleration",
		Theory: "Combines the symmetric power method's Rayleigh quotient with Aitken's Δ² process for even faster convergence.",
		Example: "symmetric_power_method_aitken([[4,1],[1,3]], [1,0])", Output: "λ ≈ 4.3028",
		Interpret: "Accelerated convergence beyond the already-quadratic symmetric power method.", Topic: "eigen"},
	"inverse_power_method": {Name: "inverse_power_method", Usage: "inverse_power_method(A, x0, sigma[, tol[, N]])", Description: "Inverse power method with shift",
		Theory: "Applies the power method to (A-σI)⁻¹, converging to the eigenvalue nearest to σ. Shift σ targets a specific eigenvalue. Uses LU factorization to avoid explicit inversion.",
		Example: "inverse_power_method([[4,1],[1,3]], [1,1])", Output: "λ ≈ 2.6972",
		Interpret: "By shifting to σ=2.5, we find the eigenvalue nearest to 2.5. This can find any eigenvalue given a good initial shift.", Topic: "eigen"},
	"householder_tridiagonal": {Name: "householder_tridiagonal", Usage: "householder_tridiagonal(A)", Description: "Householder reduction to tridiagonal form",
		Theory: "For symmetric A, applies Householder reflections to reduce A to tridiagonal form T = QᵀAQ. Eigenvalues of T equal those of A. This is the first step of the QR eigenvalue algorithm.",
		Example: "householder_tridiagonal([[4,1,-2],[1,3,1],[-2,1,2]])", Output: "T = [[4, √5, 0], [√5, 3.4, ...], [0, ..., ...]]",
		Interpret: "The tridiagonal form preserves eigenvalues while making subsequent QR iterations O(n) per step instead of O(n²).", Topic: "eigen"},
	"qr_eigenvalues": {Name: "qr_eigenvalues", Usage: "qr_eigenvalues(A[, tol[, N]])", Description: "QR algorithm for all eigenvalues of a real matrix, complex ones included",
		Theory: "The standard method for computing all eigenvalues. Repeatedly factors A = QR then updates A ← RQ. With Wilkinson shifts, convergence is cubic (3 digits per iteration per eigenvalue).",
		Example: "qr_eigenvalues([[4,1],[1,3]], 1e-10, 100)", Output: "eigenvalues: [4.3028, 2.6972]",
		Interpret: "Both eigenvalues computed to full precision. The QR algorithm is the backbone of LAPACK/MATLAB eigenvalue routines.", Topic: "eigen"},
	"svd": {Name: "svd", Usage: "svd(A[, tol[, N]])", Description: "Singular Value Decomposition",
		Theory: "Factors A = UΣVᵀ where U, V are orthogonal and Σ is diagonal with singular values σ₁ ≥ σ₂ ≥ ... ≥ 0. The SVD reveals rank, condition number, and optimal low-rank approximations.",
		Example: "svd([[3,2,2],[2,3,-2]])", Output: "σ₁ = 5, σ₂ = 3",
		Interpret: "Singular values 5 and 3 give condition number κ = 5/3 ≈ 1.67 (well-conditioned). The rank is 2 (both σᵢ > 0).", Topic: "eigen"},
}

// replCommandHelpNonlinear contains educational help for nonlinear system commands.
var replCommandHelpNonlinear = map[string]replCommandHelpEntry{
	"newton_system": {Name: "newton_system", Usage: "newton_system([f1,...], x0[, tol[, N[, vars]]])", Description: "Newton's method for nonlinear systems",
		Theory: "Solves F(x)=0 by iterating x ← x - J(x)⁻¹F(x) where J is the Jacobian matrix. Quadratic convergence near a solution. Requires computing and inverting the Jacobian at each step.",
		Example: "newton_system([x^2 + y^2 - 4, x*y - 1], [x,y], [1.5, 0.5])", Output: "x ≈ 1.9319, y ≈ 0.5176",
		Interpret: "Finds an intersection of the circle x²+y²=4 and hyperbola xy=1. Newton converges quadratically from a nearby starting point.", Topic: "nonlinear"},
	"broyden": {Name: "broyden", Usage: "broyden([f1,...], x0[, tol[, N[, vars]]])", Description: "Broyden's quasi-Newton method",
		Theory: "Approximates the Jacobian using rank-1 updates instead of recomputing it each step. Only one function evaluation per step (vs n² for the Jacobian). Superlinear convergence.",
		Example: "broyden([x^2 + y^2 - 4, x*y - 1], [x,y], [1.5, 0.5])", Output: "x ≈ 1.9319, y ≈ 0.5176",
		Interpret: "Broyden gives the same answer as Newton but avoids the expensive Jacobian computation. Ideal for large systems.", Topic: "nonlinear"},
	"fixed_point_system": {Name: "fixed_point_system", Usage: "fixed_point_system([g1,...], x0[, tol[, N[, vars]]])", Description: "Fixed-point iteration for systems",
		Theory: "Iterates x ← G(x) for a vector-valued function G. Converges when the spectral radius ρ(G'(x*)) < 1. The multidimensional generalization of scalar fixed-point iteration.",
		Example: "fixed_point_system([(4-y^2)^(1/2), (4-x^2)^(1/2)/2], [x,y], [1.5, 0.5])", Output: "x ≈ 1.9319, y ≈ 0.5176",
		Interpret: "Converges when the Jacobian of G has spectral radius < 1. Reformulation of the system matters for convergence.", Topic: "nonlinear"},
	"steepest_descent_system": {Name: "steepest_descent_system", Usage: "steepest_descent_system([f1,...], x0[, tol[, N[, vars]]])", Description: "Steepest descent for nonlinear systems",
		Theory: "Minimizes g(x) = ½‖F(x)‖² by following the negative gradient direction. Always converges (for bounded level sets) but only linearly. Good for getting a rough solution to start Newton.",
		Example: "steepest_descent_system([x^2 + y^2 - 4, x*y - 1], [x,y], [1.9, 0.5])", Output: "x ≈ 1.93, y ≈ 0.52",
		Interpret: "Steepest descent finds the answer from a distant starting point where Newton might diverge. Use it to bootstrap Newton.", Topic: "nonlinear"},
	"continuation_system": {Name: "continuation_system", Usage: "continuation_system([f1,...], x0, x_target[, steps[, vars]])", Description: "Homotopy continuation method",
		Theory: "Constructs a homotopy H(x,t) connecting an easy problem (t=0) to the target (t=1), then tracks the solution path as t increases. Robust for problems where Newton's starting point is hard to find.",
		Example: "continuation_system([x^2 + y^2 - 4, x*y - 1], [x,y], [1.9, 0.5], 10)", Output: "x ≈ 1.9319, y ≈ 0.5176",
		Interpret: "Continuation gradually deforms from an easy problem to the hard one, tracking the solution through each intermediate step.", Topic: "nonlinear"},
}

// replCommandHelpBVP contains educational help for BVP commands.
var replCommandHelpBVP = map[string]replCommandHelpEntry{
	"linear_bvp_fd": {Name: "linear_bvp_fd", Usage: "linear_bvp_fd(p, q, r, a, b, alpha, beta, N[, var])", Description: "Linear BVP by finite differences",
		Theory: "Solves y'' = p(x)y' + q(x)y + r(x) on [a,b] with y(a)=α, y(b)=β. Discretizes using central differences on N subintervals, yielding a tridiagonal system solved in O(N) operations. Error is O(h²).",
		Example: "linear_bvp_fd(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 9)", Output: "{h = 0.1, x = [1, 1.1, ...], w = [1, 1.0893, ...]}",
		Interpret: "Approximates the solution on a 9-point grid. Doubling N roughly quadruples the accuracy (O(h²) convergence).", Topic: "bvp"},
	"nonlinear_bvp_fd": {Name: "nonlinear_bvp_fd", Usage: "nonlinear_bvp_fd(f, fy, fyp, a, b, alpha, beta, N, tol, max_iter)", Description: "Nonlinear BVP by finite differences + Newton",
		Theory: "For y'' = f(x,y,y'), discretizes with central differences and solves the resulting nonlinear system using Newton's method. Requires partial derivatives ∂f/∂y and ∂f/∂y'.",
		Example: "nonlinear_bvp_fd(y^2 - yp, 2*y, -1, 0, 1, 0, 1, 10, 1e-6, 25)", Output: "{h = 0.0909, x = [...], w = [...], iterations = N}",
		Interpret: "Newton iteration converges quadratically to the discretized nonlinear BVP solution.", Topic: "bvp"},
	"linear_shooting": {Name: "linear_shooting", Usage: "linear_shooting(p, q, r, a, b, alpha, beta, N[, var])", Description: "Linear shooting method",
		Theory: "Converts the BVP to two IVPs: shoot with (y(a)=α, y'(a)=0) and (y(a)=0, y'(a)=1), then linearly combine to match y(b)=β. Uses RK4 for the IVP solves.",
		Example: "linear_shooting(-2/x, 2/x^2, sin(log(x))/x^2, 1, 2, 1, 2, 10)", Output: "{h = 0.1, x = [...], w = [...], wp = [...]}",
		Interpret: "Shooting converts boundary conditions into an initial value problem, using the linearity of the ODE to combine solutions.", Topic: "bvp"},
	"nonlinear_shooting": {Name: "nonlinear_shooting", Usage: "nonlinear_shooting(f, fy, fyp, a, b, alpha, beta, N, tol, max_iter)", Description: "Nonlinear shooting with Newton iteration",
		Theory: "Guesses the initial slope y'(a)=s, solves the IVP, checks y(b) vs β, and adjusts s using Newton's method (with the variational equation for the Jacobian).",
		Example: "nonlinear_shooting(y^2 - yp, 2*y, -1, 0, 1, 0, 1, 20, 1e-6, 25)", Output: "{h = 0.05, x = [...], w = [...], wp = [...]}",
		Interpret: "Newton iterates on the initial slope to match the boundary condition at the other end.", Topic: "bvp"},
	"rayleigh_ritz_linear": {Name: "rayleigh_ritz_linear", Usage: "rayleigh_ritz_linear(p, q, f, a, b, alpha, beta, n)", Description: "Rayleigh-Ritz method with linear basis",
		Theory: "Approximates the variational form of -d/dx[p(x)y'] + q(x)y = f(x) using piecewise linear basis functions (hat functions). The Galerkin equations yield a tridiagonal system.",
		Example: "rayleigh_ritz_linear(1, 0, x, [0, 0.25, 0.5, 0.75, 1])", Output: "Approximate y values at nodes",
		Interpret: "The Rayleigh-Ritz method finds the best approximation in the finite element space by minimizing the energy functional.", Topic: "bvp"},
	"rayleigh_ritz_cubic_spline": {Name: "rayleigh_ritz_cubic_spline", Usage: "rayleigh_ritz_cubic_spline(p, q, f, a, b, alpha, beta, n)", Description: "Rayleigh-Ritz with cubic spline basis",
		Theory: "Uses cubic B-spline basis functions for higher accuracy. The resulting system is banded (bandwidth 7) and converges as O(h⁴) vs O(h²) for linear elements.",
		Example: "rayleigh_ritz_cubic_spline(1, 0, x, 5)", Output: "Approximate y values at nodes",
		Interpret: "Cubic spline basis gives O(h⁴) convergence — 4th-order accuracy vs 2nd-order for linear elements.", Topic: "bvp"},
}

// replCommandHelpPDE contains educational help for PDE commands.
var replCommandHelpPDE = map[string]replCommandHelpEntry{
	"heat_forward": {Name: "heat_forward", Usage: "heat_forward(f, l, T, alpha, m, N[, var])", Description: "Forward-difference heat equation solver",
		Theory: "Solves uₜ = α²uₓₓ on [0,l]×[0,T] using the explicit FTCS (Forward Time, Central Space) scheme. Conditionally stable: requires α²Δt/Δx² ≤ 1/2. Simple but restrictive on time step.",
		Example: "heat_forward(sin(pi*x), 1, 0.5, 1, 10, 1000)", Output: "{h, k, lambda, x, t, W} grid values",
		Interpret: "Simulates heat diffusion in a rod with initial temperature sin(πx) and zero boundary conditions at x=0 and x=l. The solution decays as e^(-π²t)sin(πx).", Topic: "pde"},
	"heat_backward": {Name: "heat_backward", Usage: "heat_backward(f, l, T, alpha, m, N[, var])", Description: "Backward-difference heat equation solver",
		Theory: "Implicit BTCS scheme: unconditionally stable (any Δt works) but requires solving a tridiagonal system at each time step. O(Δt + Δx²) accuracy.",
		Example: "heat_backward(sin(pi*x), 1, 0.5, 1, 10, 20)", Output: "{h, k, lambda, x, t, W} grid values",
		Interpret: "Unconditional stability means you can use much larger time steps than the explicit method.", Topic: "pde"},
	"crank_nicolson": {Name: "crank_nicolson", Usage: "crank_nicolson(f, l, T, alpha, m, N[, var])", Description: "Crank-Nicolson heat equation solver",
		Theory: "Averages forward and backward Euler in time: O(Δt² + Δx²) accuracy while remaining unconditionally stable. The gold standard for parabolic PDEs.",
		Example: "crank_nicolson(sin(pi*x), 1, 0.5, 1, 10, 20)", Output: "{h, k, lambda, x, t, W} grid values",
		Interpret: "Second-order in time (vs first-order for explicit/implicit Euler) with no stability restriction. Best of both worlds.", Topic: "pde"},
	"wave_equation_fd": {Name: "wave_equation_fd", Usage: "wave_equation_fd(f, g, l, T, alpha, m, N[, var])", Description: "Finite difference wave equation solver",
		Theory: "Solves uₜₜ = α²uₓₓ on [0,l]×[0,T] using centered differences in both space and time. CFL condition: αΔt/Δx ≤ 1. At equality (Courant number = 1), the scheme is exact for d'Alembert solutions.",
		Example: "wave_equation_fd(sin(pi*x), 0, 1, 1, 2, 10, 100)", Output: "{h, k, lambda, x, t, W} grid values",
		Interpret: "Simulates a vibrating string. The wave travels at speed α and reflects off the endpoints.", Topic: "pde"},
	"poisson_fd": {Name: "poisson_fd", Usage: "poisson_fd(f, g_left, g_right, g_bottom, g_top, a, b, c, d, n, m[, tol[, N]])", Description: "Finite difference Poisson equation solver",
		Theory: "Solves ∇²u = f(x,y) on [a,b]×[c,d] using 5-point central differences. The resulting sparse linear system is solved by SOR iteration.",
		Example: "poisson_fd(0, 0, 0, 0, 0, 0, 1, 0, 1, 5, 5)", Output: "{h, k, lambda, mu, x, y, W, iterations}",
		Interpret: "Laplace's equation ∇²u = 0 with zero boundary conditions gives u ≡ 0. Non-trivial BCs produce harmonic functions.", Topic: "pde"},
	"finite_element_pde": {Name: "finite_element_pde", Usage: "finite_element_pde(p, q, r, f, g, g1, g2, nodes, triangles, s1_nodes, s2_edges)", Description: "Finite element method for 2D elliptic PDEs",
		Theory: "Solves -∇·(p∇u) + qu = f on a triangulated domain with Dirichlet (S₁) and Neumann (S₂) boundary conditions using linear basis functions. Assembles the stiffness matrix and load vector.",
		Example: "finite_element_pde(1, 0, 0, 1, 0, 0, 0, [[0,0],[1,0],[0,1]], [[1,2,3]], [1,2,3], [])", Output: "{gamma, A, b, basis}",
		Interpret: "Solves the PDE on a triangular mesh. The gamma vector gives nodal values; A and b are the assembled linear system.", Topic: "pde"},
}

func init() {
	for k, v := range replCommandHelpEigen {
		replCommandHelpRegistry[k] = v
	}
	for k, v := range replCommandHelpNonlinear {
		replCommandHelpRegistry[k] = v
	}
	for k, v := range replCommandHelpBVP {
		replCommandHelpRegistry[k] = v
	}
	for k, v := range replCommandHelpPDE {
		replCommandHelpRegistry[k] = v
	}
}
