package cmd

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"

	_ "ferratica/algebraic"
	"ferratica/polynomial"

	"github.com/chzyer/readline"
	"github.com/spf13/cobra"
)

var replIdentifierPattern = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z0-9_]*$`)

// replHistoryFile returns a portable path for the REPL history file.
func replHistoryFile() string {
	dir, err := os.UserCacheDir()
	if err != nil || dir == "" {
		home, homeErr := os.UserHomeDir()
		if homeErr != nil || home == "" {
			return ""
		}
		dir = home
	}
	return filepath.Join(dir, "ferratica", "repl-history")
}

var replCmd = &cobra.Command{
	Use:   "repl",
	Short: "Start an interactive session",
	Long: `Start an interactive REPL for computing integrals.

Type expressions to integrate them. Use int(expr, var) syntax to specify
the integration variable, int(expr, var, a, b) for definite integrals,
or just type an expression to integrate with respect to x.

Commands:
  int(expr, var)        - Compute integral of expr with respect to var
  int(expr, var, trace) - Compute integral with step-by-step trace output
  int(expr, var, trace=debug) - Trace plus progress lines and unchanged stages
  int(expr, var, steps) - Show how Bronstein's/Trager's algorithm decides the integral
  int(expr, var, a, b)  - Compute definite integral from a to b
  int(expr, var, a, b, trace) - Definite integral with trace output
  simplify(expr)        - Simplify expr with respect to x
  simplify(expr, var)   - Simplify expr using var as the base variable
  simplify(expr, var, trace) - Simplify expr with pipeline trace output
  diff(expr, var)       - Differentiate expr with respect to var
  diff(expr, var, trace) - Differentiate expr with step-by-step trace output
  gcd(p, q, var)        - Compute polynomial gcd in var
  xgcd(p, q, var)       - Extended gcd with Bezout coefficients
  poly_div(f, g, x)     - Exact polynomial quotient and remainder
  poly_gcd(f, g, x)     - Exact polynomial gcd in x
  poly_xgcd(f, g, x)    - Extended polynomial gcd with Bezout coefficients
  poly_coprime(f, g, x) - Test whether gcd(f,g)=1
  lcm(p, q, var)        - Compute polynomial lcm in var
  sqf(p, var)           - Square-free factorization in var
  factor(p, var)        - Factor polynomial over Q in var
  cyclotomic(n[, var])  - Cyclotomic polynomial Φ_n(var)
  groebner([polys...], [vars...], order) - Reduced Groebner basis (order=lex|grlex|grevlex)
  solve([polys...], [vars...]) - Solve zero-dimensional polynomial systems via lex Groebner elimination
  decompose(expr, r[, var]) - Functional decomposition f = g(h) with deg(g)=r
  resultant(p, q, var)  - Compute resultant in var
  disc(p, var)          - Compute polynomial discriminant in var
  apart(expr, var)      - Partial-fraction decomposition in var
  aitken_delta2(g,p0[,tol[,N[,var]]]) - Aitken Δ² acceleration
  fixed_point(g,p0[,tol[,N[,var]]]) - Fixed-point iteration
  fixed_point_diagnostic(g,a,b,p0[,var]) - Theorem 2.4 / Corollary 2.5 diagnostics
  fixed_point_system(G, vars, x0[, tol[, N]]) - Fixed-point iteration for nonlinear systems
  bisection(f,a,b[,tol[,N[,var]]]) - Bisection root finder
  broyden(F, vars, x0[, tol[, N]]) - Broyden quasi-Newton method for nonlinear systems
  continuation_system(F, vars, x0, N) - Homotopy continuation method for nonlinear systems
  euler_ivp(f, a, b, alpha, N[, tvar[, yvar]]) - Euler initial-value solver
  taylor_ivp(f, a, b, alpha, N, order[, tvar[, yvar]]) - Taylor IVP solver
  midpoint_ivp(f, a, b, alpha, N[, tvar[, yvar]]) - Midpoint IVP solver
  modified_euler_ivp(f, a, b, alpha, N[, tvar[, yvar]]) - Modified Euler IVP solver
  rk4_ivp(f, a, b, alpha, N[, tvar[, yvar]]) - Classical RK4 IVP solver
  rkf45_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]]) - Adaptive RKF45 solver
  adams_pc_ivp(f, a, b, alpha, N[, tvar[, yvar]]) - Adams predictor-corrector IVP solver
  adams_pc_variable_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]]) - Variable-step Adams PC IVP solver
  implicit_trapezoid_ivp(f, a, b, alpha, N, tol, M[, tvar[, yvar]]) - Implicit trapezoid IVP solver
  extrapolation_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]]) - Gragg extrapolation IVP solver
  steepest_descent_system(F, vars, x0[, tol[, N]]) - Steepest-descent solver for nonlinear systems
  linear_bvp_fd(p,q,r,a,b,alpha,beta,N[,var]) - Linear finite-difference BVP
  defint(expr, var, a, b) - Definite integral from a to b
  newton_system(F, vars, x0[, tol[, N]]) - Newton method for nonlinear systems
  verify(f, g, var)     - Check whether D(g) = f
  gosper_sum(term, var) - Rational Gosper summation (forward difference)
  wz_verify(summand, rhs, R, n, k) - Verify a Wilf-Zeilberger certificate
  wz_certificate(summand, rhs, n, k) - Discover a WZ certificate with Gosper
  creative_telescoping(summand, n, k[, max_order]) - Zeilberger creative telescoping
  sister_celine(summand, n, k[, max_span | I, J]) - Sister Celine k-free recurrence discovery
  algorithm_hyper([p0,...,pd], n[, all]) - Petkovsek hypergeometric recurrence solver
  cfinite_data(coeffs, initials) - C-finite recurrence, OGF, and closed-form data
  cfinite_term(coeffs, initials, n) - Exact C-finite sequence term
  cfinite_gf(coeffs, initials[, x]) - C-finite ordinary generating function
  dfinite_to_recurrence([q0,...,qr], x, n) - Convert D-finite ODE to P-recursive recurrence
  holonomic_data([topic]) - Holonomic/P-recursive definitions and examples
  holonomic_closure([topic]) - Holonomic closure properties
  algebraic_series_data(poly, x, y) - Algebraic power-series branch and D-finite data
  algebraic_to_dfinite(poly, x, y) - Derive exact D-finite equation for supported algebraic curves
  puiseux_newton(poly, x, y) - Newton polygon/Puiseux leading exponents at x=0
  algebraic_closure_data([topic]) - Resultant closure formulas for algebraic series
  abel_sum(a, b, k, m, n[, M]) - Abel finite summation-by-parts transform
  abel_mean(term, n) - Abel summability mean for exact C-finite terms
  cesaro_mean(term, n, alpha, N) - Finite (C,alpha) Cesaro mean quotient
  fractional_integral(expr, t, alpha[, tau]) - Normalized Riemann-Liouville fractional integral
  lagrange_inversion(phi, f, x, y, N) - Lagrange inversion coefficient expansion
  infinite_product_data(a_n, n) - Infinite-product convergence reductions
  mod(a, m)            - Canonical residue modulo m
  mod_inverse(a, m)    - Multiplicative inverse modulo m
  solve_congruence(a, b, m) - Solve a*x ≡ b (mod m)
  crt([r...], [m...])  - Chinese remainder solver
  linear_diophantine(a, b, c) - Solve a*x + b*y = c over Z
  euler_phi(n)         - Euler totient φ(n)
  units_mod(n)         - List units in Z/nZ
  order_mod(a, n)      - Multiplicative order of a modulo n
  is_cyclic_unit_group(n) - Test whether U(n) is cyclic
  primitive_roots(n)   - Primitive roots modulo n when they exist
  fraction_to_decimal(a, b) - Decimal expansion with repetend data
  decimal_period(a, b) - Decimal repetend length of a/b
  repetend_length(a, b) - Alias for decimal_period
  decimal_to_fraction(d) - Exact fraction from recurring-decimal syntax
  constructible_ngon(n) - Gauss-Wantzel constructibility test
  is_constructible_polygon(n) - Alias for constructible_ngon
  constructible_polygon_data(n) - Rich constructibility certificate
  euler_maclaurin(expr, var, a, n, N[, mode[, M]]) - Euler-Maclaurin finite-sum expansion
  frobenius_solve(ode, y, x, x0, N) - Frobenius/power-series ODE solver
  ode_series(ode, y, x, x0, N) - Alias for frobenius_solve
  greens_function(L, bc, x, a, b) - Green kernel for supported BVPs
  laurent_series(expr, z, z0, left, right) - Truncated Laurent expansion
  laurent_annuli(expr, z, z0) - Certified Laurent annuli about z0
  laurent_series_on(expr, z, z0, inner, outer, left, right) - Laurent expansion on a selected annulus
  residue(expr, z, z0) - Residue coefficient at z0
  pole_order(expr, z, z0) - Pole order at z0
  singularity_type(expr, z, z0) - Local singularity classification
  principal_part(expr, z, z0, k) - Negative Laurent block through order k
  series_coeff(expr, z, z0, n) - Taylor coefficient of (z-z0)^n
  inverse_series(expr, z, a, w, n) - Local inverse-series expansion about f(a)
  local_inverse(expr, z, a, n) - Invertibility test plus inverse series
  laurent_coeff(expr, z, z0, n) - Laurent coefficient of (z-z0)^n
  analytic_part(expr, z, z0, N) - Nonnegative Laurent block through order N
  singular_part(expr, z, z0, N) - Alias for principal_part
  zero_order(expr, z, z0) - Vanishing order at an analytic/removable point
  vanishing_order(expr, z, z0) - Alias for zero_order
  count_zeros_disk(expr, z, center, radius) - Zero count in a supported disk
  count_zeros(expr, z, center, radius) - Alias for count_zeros_disk
  count_zeros_annulus(expr, z, center, inner, outer) - Zero count in a supported annulus
  argument_principle(expr, z, center, radius) - Zero/pole and winding summary
  winding_number(gamma, t, point) - Winding number of a supported path
  rouche_count(f, g, z, center, radius) - Rouché zero count from a certified reference
  dominant_term_zeros(expr, z, center, radius) - Auto Rouché count from a dominant term
  residue_integral(expr, x) - Residue-theorem full-line integral helper
  residue_sum(phi, z) - Residue-based sum Σ_{n>=1} phi(n) for supported even rational phi
  residue_sum_alt(phi, z) - Residue-based alternating sum Σ_{n>=1} (-1)^n phi(n)
  mobius(a, b, c, d, z) - Apply the fractional-linear map (a*z+b)/(c*z+d)
  mobius_inverse(a, b, c, d, w) - Apply the inverse fractional-linear map
  mobius_compose(a1, b1, c1, d1, a2, b2, c2, d2, z) - Compose two Möbius maps
  cross_ratio(z1, z2, z3, z4) - Projective cross-ratio [z1,z2;z3,z4]
  mobius_from_points(z1, z2, z3, w1, w2, w3, z) - Unique map sending z_j to w_j
  circle_image(a, b, c, d, center, radius) - Image of a Euclidean circle under a Möbius map
  line_image(a, b, c, d, alpha, beta) - Image of a Euclidean line under a Möbius map
  mobius_fixed_points(a, b, c, d) - Fixed points of a Möbius map on Ĉ
  complex_potential(flow, z) - Canonical complex potential for a supported model flow
  velocity_from_potential(Omega, z) - Complex velocity dOmega/dz for a supported potential
  velocity_potential(flow, z) - Velocity potential φ for a supported model flow
  stream_function(flow, z) - Stream function ψ for a supported model flow
  uniform_flow(U, alpha, z) - Uniform-flow potential U*exp(-i*alpha)*z
  source_flow(k, z0, z) - Source potential (k/(2*pi))*log(z-z0)
  sink_flow(k, z0, z) - Sink potential -(k/(2*pi))*log(z-z0)
  vortex_flow(k, z0, z) - Vortex potential -(i*k/(2*pi))*log(z-z0)
  doublet_flow(k, z0, z) - Doublet potential k/(z-z0)
  superpose_flows(f1, f2, ...) - Superpose supported model flows
  flow_map(Omega, map, z) - Transport a supported flow through a conformal map
  cylinder_flow(a, U, c, z) - Uniform flow past a circle |z-c|=a
  joukowski(z) - Joukowski map z + 1/z
  joukowski_inverse(w) - Two inverse Joukowski branches
  quadratic_normal_form(a, b, c[, z]) - Conjugate a quadratic az^2+bz+c to w^2+lambda
  quadratic_conjugacy(a, b, c[, z]) - Alias for quadratic_normal_form
  escape_radius(c) - Escape-radius certificate for z^2+c
  orbit(expr, z0, n[, z]) - Forward orbit through n iterates
  iterate(expr, z0, n[, z]) - nth iterate value f^n(z0)
  fixed_points(expr[, z]) - Fixed points of a supported quadratic map
  periodic_points(expr[, z], p) - Exact period-1/2 points of a supported quadratic map
  cycle_multiplier(expr, z0, p[, z]) - Multiplier of a marked orbit/cycle
  cycle_type(expr, z0, p[, z]) - Attracting/repelling/indifferent classification
  mandelbrot_escape_time(c, n) - Escape-time test for z^2+c from z0=0
  mandelbrot_member(c, n) - Bounded-through-n-steps Mandelbrot diagnostic
  julia_orbit(c, z0, n) - Orbit of z0 under z^2+c
  julia_backward_iterates(c, z0, depth) - Backward square-root tree for z^2+c
  gamma_poles() - Pole lattice and residue law for Gamma
  gamma_residue(n) - Residue of Gamma at z=-n for n>=0
  gamma_reflection(z) - Euler reflection formula for Gamma
  gamma_recurrence(z, n) - Shift Gamma(z+n) back to Gamma(z)
  zeta_functional_equation(z) - Symmetric continuation identity for zeta
  zeta_trivial_zeros() - Negative even zeros of zeta
  zeta_even_value(n) - Exact Bernoulli/pi formula for positive even zeta values
  legendre_p(n[, x]) - Exact Legendre polynomial P_n(x)
  associated_legendre(n, m[, x]) - Exact associated Legendre P_n^m(x)
  laguerre_l(n[, x]) - Exact Laguerre polynomial L_n(x)
  besselj_series(nu, x, N) - Truncated power series for BesselJ(nu, x)
  bessely_series(n, x, N) - Truncated power/log series for BesselY(n, x)
  sturm_liouville_solve(L, w, bc, x, a, b) - Classical Sturm-Liouville recognizer
  orthogonal_expand(f, basis, x, a, b, N) - Orthogonal-series coefficient formulas
  fourier_legendre(f, x, N) - Fourier-Legendre expansion on [-1,1]
  fourier_bessel(f, x, N[, alpha]) - Fourier-Bessel expansion on [0,1]
  stirling(expr, N)     - Stirling asymptotic for Gamma(expr+1)
  asymptotic(expr, var, inf, N) - Supported asymptotics at infinity
  watson_lemma(f, x, a, b, z, N) - Watson-lemma asymptotic for Laplace germs
  steepest_descent(g,h,t,t0,z[,mode]) - Leading simple-saddle steepest-descent term
  stationary_phase(g,h,t,a,x[,mode]) - Leading stationary-phase term
  besselj_stationary_phase(n,x) - Dettman stationary-phase Bessel J asymptotic
  airy(z[, N]) / airy_ai(z[, N]) / airy_bi(z[, N]) - Airy functions and asymptotics
  fresnel_c(x[, N]) / fresnel_s(x[, N]) - Fresnel integrals and large-x asymptotics
  laplace(expr[, t[, s]]) - Supported one-sided Laplace transform
  ilaplace(expr[, s[, t[, method]]]) - Alias for inverse_laplace
  inverse_laplace(expr[, s[, t[, method]]]) - Supported inverse one-sided Laplace transform
  laplace_solve_ode([a_n,...,a_0], forcing, initials[, t[, s[, y]]]) - Constant-coefficient ODE solver
  transfer_function(num, den[, s]) or transfer_function(P1,Q1,P2,Q2[, s]) - Transfer-function builder
  laplace_periodic(expr, t, s, p) - Periodic-function Laplace theorem helper
  laplace_transform_derivative(F[, s[, t[, n]]]) - Inverse Laplace of d^nF/ds^n
  laplace_transform_integral(F[, s[, t]]) - Inverse Laplace of ∫_s^∞ F(σ)dσ
  fourier(expr[, t[, w]]) - Supported full-line Fourier transform
  ifourier(expr[, w[, t[, method]]]) - Alias for inverse_fourier
  inverse_fourier(expr[, w[, t[, method]]]) - Supported inverse full-line Fourier transform
  hilbert(expr[, t[, x]]) - Hilbert transform of a rational function
  fourier_series(expr, t, N) - 2*pi-periodic Fourier coefficients and partial sum
  fourier_conv(f, g, t[, tau]) - Full-line convolution plus transform product
  pde_solve_fourier(kind, a, data, x, t[, extra]) - Whole-line heat/wave formulas
  abel_integral(expr, t[, alpha[, tau]]) - Abel/fractional Volterra integral operator
  inverse_abel(expr, t[, alpha[, tau]]) - Inverse Abel/fractional operator
  volterra_convolution(kernel, expr, t[, tau]) - Volterra lag-kernel convolution
  volterra_solve(kernel, forcing, t[, kind[, s[, tau]]]) - Volterra first/second-kind solver
  abel_solve(forcing, t[, alpha[, tau[, s]]]) - Abel and fractional Abel solver
  wiener_hopf(kernel, forcing, t[, w]) - Supported Wiener-Hopf/Fourier convolution solver
  fredholm_resolvent(kernel, x, t, a, b, lambda[, N[, u]]) - Fredholm reciprocal-kernel data
  reciprocal_kernel(kernel, x, t, a, b, lambda[, N[, u]]) - Alias for fredholm_resolvent
  fredholm_solve(kernel, forcing, x, a, b, lambda[, N[, t]]) - Fredholm integral-equation solution data
  cauchy_principal_value(f, z0[, zeta]) - Cauchy principal-value boundary identities
  cauchy_jump(f, z0[, zeta[, z]]) - Cauchy jump-problem transform and traces
  cauchy_singular_solve(g, z0[, zeta]) - Symmetric singular Cauchy equation solver
  poincare_bertrand(f, z0[, zeta[, tau]]) - Poincare-Bertrand composition identity
  cauchy_linear_solve(g, a, b, z[, z0]) - Linear Cauchy singular equation solver
  double_layer_jump(omega, z0) - Double-layer boundary jump theorem
  double_layer_dirichlet(g, z0[, zeta]) - Dirichlet double-layer Fredholm reduction
  series_radius(expr, var, a) - Radius of convergence about var=a
  series_radius_coeffs([c0,c1,...]) - Radius diagnostics from explicit coefficients
  isprime(n)            - Primality test for exact integer expression
  factorint(n)          - Integer prime-power factorization
  tau(n)                - Number of positive divisors of n
  divisor_count(n)      - Alias for tau(n)
  sigma(n)              - Sum of positive divisors of n
  divisor_sum(n)        - Alias for sigma(n)
  divisors(n)           - Enumerate the positive divisors of n
  divisor_structure(n)  - Factorization/exponent/tau report for n
  is_perfect(n)         - Perfect-number classification via sigma(n)
  perfect_number(k)     - Even perfect number from a Mersenne prime exponent
  mersenne(n)           - Exact Mersenne number 2^n-1
  fermat_number(n)      - Exact Fermat number 2^(2^n)+1
  perfect_number_data(n) - Perfect-number data summary
  polygonal(k, n)       - Exact k-gonal number P(k,n)
  pyramidal(k, n)       - Exact k-gonal pyramidal number
  is_triangular(n)      - Triangular-number membership test
  is_polygonal(k, n)    - k-gonal membership test
  primes_upto(n)        - Enumerate primes <= n
  primes_in_range(a, b) - Enumerate primes in [a,b]
  sieve(n)              - Alias for primes_upto(n)
  legendre_symbol(a, p) - Legendre symbol (a/p) for an odd prime p
  jacobi_symbol(a, n)   - Jacobi symbol (a/n) for a positive odd n
  quadratic_residue(a, p) - Test whether a is a square modulo a prime p
  is_quadratic_residue(a, p) - Alias for quadratic_residue(a, p)
  quadratic_residues(p) - Enumerate square classes modulo a prime p
  euler_criterion(a, p) - Euler's criterion value a^((p-1)/2) mod p
  pythagorean_triple(m, n[, k]) - Euclid-parameterized Pythagorean triple
  primitive_pythagorean_triples(limit) - Primitive triples with hypotenuse <= limit
  primitive_pythagorean_triples_by_hypotenuse(limit) - Alias for primitive hypotenuse-bounded triples
  pythagorean_triples_with_leg(x) - All triples having x as one leg
  is_pythagorean_triple(x, y, z) - Test and classify a Pythagorean triple
  gaussian_norm(z)      - Norm N(a+bi)=a^2+b^2 in Z[i]
  gaussian_units()      - Units of Z[i]
  gaussian_div(a, b)    - Division with remainder in Z[i]
  gaussian_gcd(a, b)    - Deterministic gcd in Z[i]
  gaussian_xgcd(a, b)   - Extended gcd in Z[i]
  quadratic_imaginary_norm(a, b, d) - Norm a^2+d*b^2 in Z[sqrt(-d)]
  is_sum_two_squares(n) - Certify whether n = a^2+b^2
  sum_two_squares(n)    - Construct one exact representation n = a^2+b^2
  sum_two_squares_prime(p) - Construct a representation for a prime p
  sum_two_squares_data(n) - Criterion, factorization, and one representation
  quadratic_imaginary_ring_data(d) - Theorem-backed chapter-12 ring data
  solve_a2_plus_2_eq_b3() - Certified positive solutions of a^2+2=b^3
  fermat_n4_obstruction() - Chapter-12 exponent-4 Fermat obstruction
  perm_cycles(perm)     - Canonical disjoint-cycle decomposition
  perm_order(perm)      - Order of a permutation
  perm_sign(perm)       - Parity/sign of a permutation
  group_generated([gens...]) - Subgroup generated by permutation generators
  conjugacy_class([gens...], perm) - Conjugacy class inside the generated group
  centralizer([gens...], perm) - Centralizer of perm in the generated group
  center([gens...])     - Center of the generated permutation group
  sylow_data(n)         - Sylow divisibility/count constraints for order n
  fibonacci(n)          - Exact Fibonacci number F_n
  fibonacci_divides(m, n) - Test whether F_n divides F_m
  fibonacci_multiple_classes(n) - Describe indices m with F_n | F_m
  solve_poly_congruence(poly, var, n) - Solve P(var) ≡ 0 (mod n)
  count_poly_congruence(poly, var, n) - Count solution classes modulo n
  false_position(f,p0,p1[,tol[,N[,var]]]) - False-position root finder
  iterative_refinement(A,b[,tol[,N[,digits]]]) - Iterative refinement for Ax=b
  gaussian_elimination(A,b) - Gaussian elimination with backward substitution
  gaussian_elimination_pp(A,b) - Gaussian elimination with partial pivoting
  gaussian_elimination_spp(A,b) - Gaussian elimination with scaled partial pivoting
  lu_factorization(A[,b]) - Doolittle LU factorization (optionally solve Ax=b)
  ldlt_factorization(A[,b]) - Symmetric LDLᵀ factorization (optionally solve Ax=b)
  cholesky_factorization(A[,b]) - Cholesky factorization (optionally solve Ax=b)
  crout_tridiagonal(A,b) - Crout factorization for tridiagonal systems
  jacobi_iteration(A,b,x0[,tol[,N]]) - Jacobi iteration
  gauss_seidel(A,b,x0[,tol[,N]]) - Gauss-Seidel iteration
  sor(A,b,x0,omega[,tol[,N]]) - Successive over-relaxation
  conjugate_gradient(A,b,x0[,tol[,N]]) - Conjugate gradient for SPD systems
  preconditioned_conjugate_gradient(A,b,Cinv,x0[,tol[,N]]) - Preconditioned conjugate gradient
  discrete_least_squares(x,y,n[,var]) - Discrete least-squares polynomial fit
  chebyshev_t(n[,var]) - Chebyshev polynomial T_n
  chebyshev_monic(n[,var]) - Monic Chebyshev polynomial T̃_n
  chebyshev_economize(poly,tol[,base_err[,var]]) - Chebyshev economization on [-1,1]
  pade_approx(f,n,m[,var]) - Padé rational approximation from Maclaurin series
  chebyshev_rational_approx(f,n,m[,var]) - Chebyshev rational approximation on [-1,1]
  trig_least_squares(f,n[,a,b[,var]]) - Continuous least-squares trigonometric polynomial
  trig_least_squares_discrete(f,a,b,m,n[,var]) - Discrete least-squares trigonometric polynomial
  rayleigh_ritz_linear(p,q,f,nodes[,var]) - Piecewise-linear Rayleigh-Ritz
  rayleigh_ritz_cubic_spline(p,q,f,n[,var]) - Cubic-spline Rayleigh-Ritz
  crank_nicolson(f,l,T,alpha,m,N[,var]) - Crank-Nicolson heat-equation grid
  heat_forward(f,l,T,alpha,m,N[,var]) - Forward-difference heat-equation grid
  householder_tridiagonal(A) - Symmetric Householder tridiagonal form
  newton(f,p0[,tol[,N[,var]]]) - Newton root finder
  nonlinear_bvp_fd(f,fy,fyp,a,b,alpha,beta,N,tol,max_iter) - Nonlinear finite-difference BVP
  qr_eigenvalues(A[, tol[, max_iter]]) - Shifted QR eigenvalues for symmetric matrices
  secant(f,p0,p1[,tol[,N[,var]]]) - Secant root finder
  steffensen(g,p0[,tol[,N[,var]]]) - Steffensen fixed-point acceleration
  svd(A[, tol[, max_iter]]) - Singular value decomposition
  wave_equation_fd(f,g,l,T,alpha,m,N[,var]) - Wave-equation finite-difference grid
  arg(expr)             - Principal argument of a constant complex expression
  bounded_on(expr, set, var) - Certify boundedness on a compact complex set
  continuous(expr, var) - Continuity set in the complex plane
  continuous(expr, var, point) - Check continuity at a complex point
  domain(expr, var)     - Domain in the complex plane
  im(expr)              - Symbolic imaginary part for Cartesian complex forms
  is_bounded(set)       - Boundedness predicate for a supported complex set
  is_closed(set)        - Closedness predicate for a supported complex set
  is_compact(set)       - Compactness predicate for a supported complex set
  is_connected(set)     - Connectedness predicate for a supported complex set
  is_open(set)          - Openness predicate for a supported complex set
  is_region(set)        - Region predicate for a supported complex set
  modulus(expr)         - Modulus of a constant complex expression
  ml_bound(f, M, gamma, z, t[, a, b]) - ML estimate on a smooth path
  polar(expr)           - Polar form of a constant complex expression
  contour_bound(f, M, Gamma, z, t) - ML estimate on a piecewise contour
  contour_int(f, Gamma, z, t) - Contour integral over a piecewise contour
  contour_length(Gamma, t) - Length of a piecewise contour
  path_int(f, gamma, z, t[, a, b]) - Complex path integral via parametrization
  path_length(gamma, t[, a, b]) - Length of a smooth path
  abs(expr)             - Absolute value / modulus of a real or complex expression
  sgn(expr)             - Sign function of a real or supported complex expression
  re(expr)              - Symbolic real part for Cartesian complex forms
  root(expr, n)         - Principal nth root over C for a constant complex expression
  roots(expr, n)        - All nth roots over C for a constant complex expression
  roots_unity(n)        - nth roots of unity in principal-first order
  set_props(set)        - Open/closed/connected/region/bounded/compact summary
  bernoulli(n)          - Exact Bernoulli number B_n
  bernoulli(a, b)       - Bernoulli values B_a..B_b (inclusive)
  bernoulli_poly(n[, var]) - Exact Bernoulli polynomial B_n(var)
  series(expr, var, a, n) - Taylor/Laurent expansion about var=a up to order n
  limit(expr, var, a)   - Symbolic limit as var -> a (supports +/-infinity)
  limit(expr, var, a, dir) - One-sided finite limit (dir = + or -)
  limit(expr, var, a, trace) - Symbolic limit with step-by-step trace output
  limit(expr, var, a, dir, trace) - One-sided finite limit with trace output
  help                  - Show help
  quit                  - Exit the REPL

Examples:
  >>> int(x^2, x)
  ∫ x^2 dx = (1/3)*x^3

  >>> sin(x)
  ∫ sin(x) dx = -cos(x)

  >>> int(1/x, x, trace)
  [Shows integration steps, then result]

  >>> diff(x^3*sin(x), x, trace)
  [Shows differentiation steps, then result]`,
	RunE: func(cmd *cobra.Command, args []string) error {
		output, _ := cmd.Flags().GetString("output")
		switch output {
		case "json":
			return streamCatalogue(cmd)
		case "text":
			runRepl()
			return nil
		default:
			return fmt.Errorf("--output takes text or json")
		}
	},
}

func runRepl() {
	s := newReplSession()

	historyFile := replHistoryFile()
	if historyFile != "" {
		_ = os.MkdirAll(filepath.Dir(historyFile), 0o700)
	}

	rl, err := readline.NewEx(&readline.Config{
		Prompt:          ">>> ",
		HistoryFile:     historyFile,
		InterruptPrompt: "^C",
		EOFPrompt:       "quit",
		AutoComplete:    newREPLCompleter(),
	})
	if err != nil {
		fmt.Printf("Error initializing readline: %v\n", err)
		return
	}
	defer rl.Close()

	fmt.Println("╔════════════════════════════════════════════════════════════╗")
	fmt.Println("║              Ferratica CAS - Interactive Mode              ║")
	fmt.Println("║                                                            ║")
	fmt.Println("║  Type 'help' for usage, 'quit' to exit                     ║")
	fmt.Println("║  Use ↑/↓ arrows for history, Tab for completion            ║")
	fmt.Println("╚════════════════════════════════════════════════════════════╝")
	fmt.Println()

	for {
		line, err := rl.Readline()
		if err == readline.ErrInterrupt {
			if len(line) == 0 {
				break
			}
			continue
		} else if err == io.EOF {
			break
		}

		input := strings.TrimSpace(line)
		if input == "" {
			continue
		}

		if runReplLineGuarded(input, s.handleLine) {
			return
		}
	}
}

// replSession holds the settings a REPL line may change.
type replSession struct {
	displayMode   polynomial.AlgebraicLogDisplayMode
	outputSyntax  polynomial.OutputSyntax
	decimalPlaces int
}

func newReplSession() *replSession {
	return &replSession{
		displayMode:   polynomial.AlgebraicLogDisplayExplicit,
		outputSyntax:  polynomial.OutputSyntaxText,
		decimalPlaces: 50,
	}
}

// runReplLineGuarded runs handle(input) and recovers from a panic, printing an error block
// instead of ending the session (bead Ferratica-ep8cj: one panicking command used to
// end the whole interactive session). The panic is reported, never swallowed silently. The
// depth counters in polynomial/algebraic decrement in defers, so unwinding restores them.
func runReplLineGuarded(input string, handle func(string) bool) (quit bool) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("Error: internal error while running this command: %v\n", r)
			fmt.Printf("The session is still running; this input is worth reporting as a bug.\n\n")
			quit = false
		}
	}()
	return handle(input)
}

// handleLine runs one non-empty REPL input line and reports whether the session should end.
func (s *replSession) handleLine(input string) (quit bool) {
	switch strings.ToLower(input) {
	case "quit", "exit", "q":
		fmt.Println("Goodbye!")
		return true
	case "help", "?":
		printHelp()
		return false
	case "mode":
		fmt.Printf("Display mode: %s\n\n", s.displayMode)
		return false
	case "output":
		fmt.Printf("Output syntax: %s\n\n", s.outputSyntax)
		return false
	case "settings":
		fmt.Printf("Settings: decimal places = %d\n\n", s.decimalPlaces)
		return false
	}
	if strings.HasPrefix(strings.ToLower(input), "help ") {
		printHelpTopic(strings.TrimSpace(input[len("help "):]))
		return false
	}
	if replIdentifierPattern.MatchString(input) {
		if helpText, ok := reservedCommandHelpText(input); ok {
			fmt.Print(helpText)
			return false
		}
	}
	if newDP, handled, err := parseSetDecimalPlacesRepl(input); handled {
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		s.decimalPlaces = newDP
		fmt.Printf("Decimal places set to %d\n\n", s.decimalPlaces)
		return false
	}
	if strings.HasPrefix(strings.ToLower(input), "mode ") {
		modeText := strings.TrimSpace(input[len("mode "):])
		mode, err := polynomial.ParseAlgebraicLogDisplayMode(modeText)
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		s.displayMode = mode
		fmt.Printf("Display mode set to %s\n\n", s.displayMode)
		return false
	}
	if strings.HasPrefix(strings.ToLower(input), "output ") {
		outputText := strings.TrimSpace(input[len("output "):])
		syntax, err := polynomial.ParseOutputSyntax(outputText)
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		s.outputSyntax = syntax
		fmt.Printf("Output syntax set to %s\n\n", s.outputSyntax)
		return false
	}

	if simpExpr, simpVar, simpTrace, matched, parseErr := parseSimplifyArgsRepl(input); matched {
		if parseErr != nil {
			fmt.Printf("Error: %v\n\n", parseErr)
			return false
		}
		var tracer polynomial.Tracer
		if simpTrace {
			tracer = polynomial.NewConsoleTracer()
			fmt.Println()
		}

		result, err := polynomial.SimplifyStringWithRenderMode(simpExpr, simpVar, s.outputSyntax, tracer)
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}

		if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
			fmt.Printf("$%s$\n\n", result)
			return false
		}
		fmt.Printf("simplify(%s) = %s\n\n", simpExpr, result)
		return false
	}

	if out, handled, err := executeStandaloneCommandRepl(input, s.outputSyntax, s.decimalPlaces); handled {
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		fmt.Printf("%s\n\n", out)
		return false
	}
	// Route explicit int(...) calls to the integration parser before
	// generic numeric evaluation. This prevents TryEvaluateNumericString
	// from intercepting int(...) before the integration parser can handle it.
	if isExplicitIntCall(input) {
		req, err := parseIntegralArgsRepl(input)
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		var stepsRep *polynomial.StepsReport
		if req.EnableSteps {
			if stepsRep, err = printIntegrationSteps(req.Expr, req.VarName, s.displayMode); err != nil {
				fmt.Printf("Error: %v\n\n", err)
				return false
			}
		}
		var tracer polynomial.Tracer
		if req.EnableTrace {
			tracer = req.newTracer()
			fmt.Println()
		}
		if req.HasBounds {
			var result string
			if req.EnableTrace {
				result, err = polynomial.DefiniteIntegrateAliasStringWithTrace(req.Expr, req.VarName, req.Lower, req.Upper, tracer)
			} else {
				result, err = polynomial.DefiniteIntegrateAliasString(req.Expr, req.VarName, req.Lower, req.Upper)
			}
			if err != nil {
				fmt.Printf("Error: %v\n\n", err)
				return false
			}
			if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
				exprLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Expr)
				varLaTeX := polynomial.FormatExpressionInlineLaTeX(req.VarName)
				lowerLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Lower)
				upperLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Upper)
				fmt.Printf("$\\int_{%s}^{%s} %s\\,d%s = %s$\n\n", lowerLaTeX, upperLaTeX, exprLaTeX, varLaTeX, polynomial.RenderIntegrationOutput(result, s.outputSyntax))
				return false
			}
			if s.outputSyntax == polynomial.OutputSyntaxPNG {
				fmt.Printf("Error: png output is not supported for definite integrals\n\n")
				return false
			}
			fmt.Printf("∫_{%s}^{%s} %s d%s = %s\n\n", req.Lower, req.Upper, req.Expr, req.VarName, result)
			return false
		}
		result, note, err := integrationAnswer(stepsRep, req.Expr, req.VarName, s.displayMode, s.outputSyntax, req.EnableTrace, tracer)
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
			exprLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Expr)
			varLaTeX := polynomial.FormatExpressionInlineLaTeX(req.VarName)
			fmt.Printf("$\\int %s\\,d%s = %s$\n%s\n", exprLaTeX, varLaTeX, result, noteLine(note, s.outputSyntax))
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxPNG {
			fmt.Printf("PNG saved: %s\n%s\n", result, noteLine(note, s.outputSyntax))
			return false
		}
		fmt.Printf("∫ %s d%s = %s\n%s\n", req.Expr, req.VarName, result, noteLine(note, s.outputSyntax))
		return false
	}
	if numericOut, handled, err := polynomial.TryEvaluateNumericString(input, s.decimalPlaces); handled {
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
			fmt.Printf("$%s$\n\n", polynomial.RenderIntegrationOutput(numericOut, s.outputSyntax))
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxPNG {
			fmt.Printf("Error: png output is not supported for numeric evaluation\n\n")
			return false
		}
		fmt.Printf("%s\n\n", numericOut)
		return false
	}

	req, err := parseIntegralArgsRepl(input)
	if err != nil {
		fmt.Printf("Error: %v\n\n", err)
		return false
	}

	var stepsRep *polynomial.StepsReport
	if req.EnableSteps {
		if stepsRep, err = printIntegrationSteps(req.Expr, req.VarName, s.displayMode); err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
	}
	var tracer polynomial.Tracer
	if req.EnableTrace {
		tracer = req.newTracer()
		fmt.Println()
	}

	if req.HasBounds {
		var result string
		if req.EnableTrace {
			result, err = polynomial.DefiniteIntegrateAliasStringWithTrace(req.Expr, req.VarName, req.Lower, req.Upper, tracer)
		} else {
			result, err = polynomial.DefiniteIntegrateAliasString(req.Expr, req.VarName, req.Lower, req.Upper)
		}
		if err != nil {
			fmt.Printf("Error: %v\n\n", err)
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
			exprLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Expr)
			varLaTeX := polynomial.FormatExpressionInlineLaTeX(req.VarName)
			lowerLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Lower)
			upperLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Upper)
			fmt.Printf("$\\int_{%s}^{%s} %s\\,d%s = %s$\n\n", lowerLaTeX, upperLaTeX, exprLaTeX, varLaTeX, polynomial.RenderIntegrationOutput(result, s.outputSyntax))
			return false
		}
		if s.outputSyntax == polynomial.OutputSyntaxPNG {
			fmt.Printf("Error: png output is not supported for definite integrals\n\n")
			return false
		}
		fmt.Printf("∫_{%s}^{%s} %s d%s = %s\n\n", req.Lower, req.Upper, req.Expr, req.VarName, result)
		return false
	}

	result, note, err := integrationAnswer(stepsRep, req.Expr, req.VarName, s.displayMode, s.outputSyntax, req.EnableTrace, tracer)
	if err != nil {
		fmt.Printf("Error: %v\n\n", err)
		return false
	}

	if s.outputSyntax == polynomial.OutputSyntaxLaTeX {
		exprLaTeX := polynomial.FormatExpressionInlineLaTeX(req.Expr)
		varLaTeX := polynomial.FormatExpressionInlineLaTeX(req.VarName)
		fmt.Printf("$\\int %s\\,d%s = %s$\n%s\n", exprLaTeX, varLaTeX, result, noteLine(note, s.outputSyntax))
		return false
	}
	if s.outputSyntax == polynomial.OutputSyntaxPNG {
		fmt.Printf("PNG saved: %s\n%s\n", result, noteLine(note, s.outputSyntax))
		return false
	}
	fmt.Printf("∫ %s d%s = %s\n%s\n", req.Expr, req.VarName, result, noteLine(note, s.outputSyntax))
	return false
}

type replIntegralRequest struct {
	Expr        string
	VarName     string
	Lower       string
	Upper       string
	HasBounds   bool
	EnableTrace bool
	// TraceDebug is trace=debug: the trace also prints progress lines and simplification stages
	// that changed nothing.
	TraceDebug bool
	// EnableSteps is the steps argument: the steps-mode derivation is printed before the answer.
	EnableSteps bool
}

// newTracer returns the console tracer for the request's trace level.
func (req replIntegralRequest) newTracer() polynomial.Tracer {
	if req.TraceDebug {
		return polynomial.NewDebugConsoleTracer()
	}
	return polynomial.NewConsoleTracer()
}

// parseReplTraceArg reads a trace argument of int(...): "trace" or "trace=debug".
func parseReplTraceArg(arg string) (enabled, debug bool) {
	a := strings.ToLower(strings.TrimSpace(arg))
	if a == "trace" {
		return true, false
	}
	if key, value, ok := strings.Cut(a, "="); ok && strings.TrimSpace(key) == "trace" && strings.TrimSpace(value) == "debug" {
		return true, true
	}
	return false, false
}

// isExplicitIntCall returns true when input looks like an int(...) call.
// It matches "int(" with optional whitespace before the paren, case-insensitive.
func isExplicitIntCall(input string) bool {
	lower := strings.ToLower(strings.TrimSpace(input))
	if !strings.HasPrefix(lower, "int") {
		return false
	}
	rest := strings.TrimSpace(lower[3:])
	return len(rest) > 0 && rest[0] == '('
}

// parseIntegralArgsRepl parses bare integration input or int(...) calls.
// Supported forms:
//   - expr
//   - int(expr, var)
//   - int(expr, var, trace), int(expr, var, trace=debug) and int(expr, var, steps)
//   - int(expr, var, lower, upper)
//   - int(expr, var, lower, upper, trace), (..., trace=debug) and (..., steps)
func parseIntegralArgsRepl(input string) (replIntegralRequest, error) {
	input = strings.TrimSpace(input)
	lower := strings.ToLower(input)
	if strings.HasPrefix(lower, "int") {
		open := strings.Index(input, "(")
		if open > 0 && strings.TrimSpace(strings.ToLower(input[:open])) == "int" {
			close := matchingParenIndex(input, open)
			if close != len(input)-1 || close < 0 {
				return replIntegralRequest{}, fmt.Errorf("invalid int syntax")
			}
			args, err := splitTopLevelCSVArgs(strings.TrimSpace(input[open+1 : close]))
			if err != nil {
				return replIntegralRequest{}, err
			}
			if len(args) < 2 || len(args) > 5 {
				return replIntegralRequest{}, fmt.Errorf("usage: int(expr, var[, trace|steps]) or int(expr, var, lower, upper[, trace|steps]); trace=debug adds progress lines")
			}
			varName := strings.TrimSpace(args[1])
			if err := validateIntegrationVariable(varName); err != nil {
				return replIntegralRequest{}, err
			}
			req := replIntegralRequest{
				Expr:    strings.TrimSpace(args[0]),
				VarName: varName,
			}
			switch len(args) {
			case 2:
				return req, nil
			case 3:
				if a := strings.TrimSpace(strings.ToLower(args[2])); a == "steps" {
					req.EnableSteps = true
				} else if enabled, debug := parseReplTraceArg(args[2]); enabled {
					req.EnableTrace, req.TraceDebug = true, debug
				} else {
					return replIntegralRequest{}, fmt.Errorf("third int argument must be 'trace' (or 'trace=debug') or 'steps', or supply both lower and upper bounds")
				}
				return req, nil
			case 4:
				req.HasBounds = true
				req.Lower = strings.TrimSpace(args[2])
				req.Upper = strings.TrimSpace(args[3])
				return req, nil
			case 5:
				if a := strings.TrimSpace(strings.ToLower(args[4])); a == "steps" {
					req.EnableSteps = true
				} else if enabled, debug := parseReplTraceArg(args[4]); enabled {
					req.EnableTrace, req.TraceDebug = true, debug
				} else {
					return replIntegralRequest{}, fmt.Errorf("fifth int argument must be 'trace' (or 'trace=debug') or 'steps'")
				}
				req.HasBounds = true
				req.Lower = strings.TrimSpace(args[2])
				req.Upper = strings.TrimSpace(args[3])
				return req, nil
			}
		}
	}

	return replIntegralRequest{Expr: input, VarName: "x"}, nil
}

// parseSimplifyArgsRepl parses REPL input supporting:
//   - simplify(expr)
//   - simplify(expr, var)
//   - simplify(expr, var, trace)
//
// and the simp(...) alias.
//
// Returns (expr, varName, enableTrace, matched, error).
func parseSimplifyArgsRepl(input string) (string, string, bool, bool, error) {
	input = strings.TrimSpace(input)
	lower := strings.ToLower(input)

	isCommandPrefix := false
	switch {
	case lower == "simplify" || lower == "simp":
		return "", "", false, true, fmt.Errorf("usage: simplify(expr[, var[, trace]])")
	case strings.HasPrefix(lower, "simplify("), strings.HasPrefix(lower, "simp("):
		isCommandPrefix = true
	case strings.HasPrefix(lower, "simplify "), strings.HasPrefix(lower, "simp "):
		isCommandPrefix = true
	}
	if !isCommandPrefix {
		return "", "", false, false, nil
	}

	if open := strings.Index(input, "("); open >= 0 && strings.HasSuffix(input, ")") && matchingParenIndex(input, open) == len(input)-1 {
		cmdName := strings.TrimSpace(strings.ToLower(input[:open]))
		if cmdName == "simp" || cmdName == "simplify" {
			inside := strings.TrimSpace(input[open+1 : len(input)-1])
			args, splitErr := splitTopLevelCSVArgs(inside)
			if splitErr != nil {
				return "", "", false, true, splitErr
			}
			if len(args) == 0 || len(args) > 3 {
				return "", "", false, true, fmt.Errorf("invalid simplify syntax; use simplify(expr[, var[, trace]])")
			}
			expr := strings.TrimSpace(args[0])
			if expr == "" {
				return "", "", false, true, fmt.Errorf("empty simplify expression")
			}
			varName := "x"
			trace := false
			if len(args) >= 2 {
				varName = strings.TrimSpace(args[1])
				if varName == "" {
					return "", "", false, true, fmt.Errorf("empty simplify variable")
				}
				if ok, _ := regexp.MatchString(`^[a-zA-Z_][a-zA-Z0-9_]*$`, varName); !ok {
					return "", "", false, true, fmt.Errorf("invalid simplify variable %q", varName)
				}
			}
			if len(args) == 3 {
				if strings.TrimSpace(strings.ToLower(args[2])) != "trace" {
					return "", "", false, true, fmt.Errorf("third simplify argument must be 'trace'")
				}
				trace = true
			}
			return expr, varName, trace, true, nil
		}
	}

	if strings.HasPrefix(lower, "simplify ") {
		expr := strings.TrimSpace(input[len("simplify "):])
		if expr == "" {
			return "", "", false, true, fmt.Errorf("empty simplify expression")
		}
		return expr, "x", false, true, nil
	}
	if strings.HasPrefix(lower, "simp ") {
		expr := strings.TrimSpace(input[len("simp "):])
		if expr == "" {
			return "", "", false, true, fmt.Errorf("empty simplify expression")
		}
		return expr, "x", false, true, nil
	}

	return "", "", false, true, fmt.Errorf("invalid simplify syntax; use simplify(expr[, var[, trace]])")
}

func matchingParenIndex(s string, open int) int {
	if open < 0 || open >= len(s) || s[open] != '(' {
		return -1
	}
	depth := 0
	for i := open; i < len(s); i++ {
		switch s[i] {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

func splitTopLevelCSVArgs(s string) ([]string, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, fmt.Errorf("empty argument list")
	}

	parts := make([]string, 0, 3)
	start := 0
	depthParen := 0
	depthBrace := 0
	depthBracket := 0
	inDoubleQuote := false
	escaped := false
	for i := 0; i < len(s); i++ {
		ch := s[i]

		if escaped {
			escaped = false
			continue
		}
		if ch == '\\' && inDoubleQuote {
			escaped = true
			continue
		}

		if ch == '"' {
			inDoubleQuote = !inDoubleQuote
			continue
		}

		if inDoubleQuote {
			continue
		}

		switch ch {
		case '(':
			depthParen++
		case ')':
			depthParen--
			if depthParen < 0 {
				return nil, fmt.Errorf("unbalanced parentheses")
			}
		case '{':
			depthBrace++
		case '}':
			depthBrace--
			if depthBrace < 0 {
				return nil, fmt.Errorf("unbalanced braces")
			}
		case '[':
			depthBracket++
		case ']':
			depthBracket--
			if depthBracket < 0 {
				return nil, fmt.Errorf("unbalanced brackets")
			}
		case ',':
			if depthParen == 0 && depthBrace == 0 && depthBracket == 0 {
				part := strings.TrimSpace(s[start:i])
				parts = append(parts, part)
				start = i + 1
			}
		}
	}
	if depthParen != 0 || depthBrace != 0 || depthBracket != 0 {
		return nil, fmt.Errorf("unbalanced grouping in arguments")
	}
	if inDoubleQuote {
		return nil, fmt.Errorf("unterminated quote in arguments")
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts, nil
}

func executeStandaloneCommandRepl(input string, outputSyntax polynomial.OutputSyntax, decimalPlacesOpt ...int) (string, bool, error) {
	name, args, matched, err := parseStandaloneCallRepl(input)
	if !matched {
		return "", false, nil
	}
	if err != nil {
		return "", true, err
	}
	return dispatchStandalone(name, args, outputSyntax, nil, decimalPlacesOpt...)
}

func dispatchStandalone(name string, args []string, outputSyntax polynomial.OutputSyntax, capture polynomial.Tracer, decimalPlacesOpt ...int) (string, bool, error) {
	var err error
	decimalPlaces := 50
	if len(decimalPlacesOpt) > 0 && decimalPlacesOpt[0] > 0 {
		decimalPlaces = decimalPlacesOpt[0]
	}
	// An argument such as 0/0 or 0*(1/0) has no value anywhere, whatever the command
	// (Ferratica-ptw84). Arguments that are not expressions are left to the command.
	switch name {
	case "latex", "from_latex", "parse_latex":
	default:
		for _, a := range args {
			if err := polynomial.CheckExpressionDefinedString(a); err != nil {
				return "", true, err
			}
		}
	}

	switch name {
	case "latex":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: latex(expr)")
		}
		res, err := polynomial.LaTeXString(args[0])
		if err != nil {
			return "", true, err
		}
		return "latex(" + args[0] + ") = " + res, true, nil

	case "from_latex", "parse_latex":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: from_latex(latex_expr)")
		}
		res, err := polynomial.ParseLaTeXString(args[0])
		if err != nil {
			return "", true, err
		}
		return "from_latex(" + args[0] + ") = " + res, true, nil

	case "assume":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: assume(symbol, predicate) or assume(symbol relation 0)")
		}
		res, err := polynomial.AssumeString(args...)
		if err != nil {
			return "", true, err
		}
		return res, true, nil

	case "assumptions":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: assumptions()")
		}
		return polynomial.AssumptionsString(), true, nil

	case "clear_assumptions":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: clear_assumptions()")
		}
		return polynomial.ClearAssumptionsString(), true, nil

	case "diff":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: diff(expr[, var[, trace]])")
		}
		varName := "x"
		enableTrace := false
		if len(args) >= 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "diff")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			if strings.TrimSpace(strings.ToLower(args[2])) != "trace" {
				return "", true, fmt.Errorf("third diff argument must be 'trace'")
			}
			enableTrace = true
		}
		var tracer polynomial.Tracer
		if enableTrace {
			tracer = standaloneTracer(capture, true)
		}
		res, err := polynomial.DifferentiateFunctionString(args[0], varName, tracer)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("diff("+args[0]+", "+varName+")", res, outputSyntax)

	case "partial":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: partial(expr, var)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "partial")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PartialString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partial("+args[0]+", "+varName+")", res, outputSyntax)

	case "gradient":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gradient(expr, [vars])")
		}
		res, err := polynomial.GradientString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("gradient(%s, %s) = %s", args[0], args[1], res), true, nil

	case "divergence":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: divergence([field], [vars])")
		}
		res, err := polynomial.DivergenceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("divergence("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "curl":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: curl([field], [vars])")
		}
		res, err := polynomial.CurlString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		if strings.HasPrefix(strings.TrimSpace(res), "[") {
			return fmt.Sprintf("curl(%s, %s) = %s", args[0], args[1], res), true, nil
		}
		return handledAssignmentRepl("curl("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "hessian":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: hessian(expr, [vars])")
		}
		res, err := polynomial.HessianString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("hessian(%s, %s) = %s", args[0], args[1], res), true, nil

	case "jacobian":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: jacobian([functions], [vars])")
		}
		res, err := polynomial.JacobianString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("jacobian(%s, %s) = %s", args[0], args[1], res), true, nil

	case "laplacian":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: laplacian(expr, [vars])")
		}
		res, err := polynomial.LaplacianString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laplacian("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "conservative_field", "is_conservative_field":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: conservative_field([field], [vars])")
		}
		res, err := polynomial.ConservativeFieldString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s, %s): %s", name, args[0], args[1], res), true, nil

	case "iterated_integral":
		if len(args) < 4 || (len(args)-1)%3 != 0 {
			return "", true, fmt.Errorf("usage: iterated_integral(expr, var1, a1, b1[, var2, a2, b2...])")
		}
		res, err := polynomial.IteratedIntegralString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("iterated_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "double_integral":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: double_integral(expr, var1, a1, b1, var2, a2, b2)")
		}
		res, err := polynomial.DoubleIntegralString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("double_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "triple_integral", "volume_integral":
		if len(args) != 10 {
			return "", true, fmt.Errorf("usage: %s(expr, var1, a1, b1, var2, a2, b2, var3, a3, b3)", name)
		}
		res, err := polynomial.TripleIntegralString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "line_integral_scalar":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: line_integral_scalar(expr, [vars], [path], t, a, b)")
		}
		param, err := parseStandaloneVariableRepl(args[3], "line_integral_scalar")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LineIntegralScalarString(args[0], args[1], args[2], param, args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("line_integral_scalar(%s): %s", strings.Join(args, ", "), res), true, nil

	case "line_integral_vector":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: line_integral_vector([field], [vars], [path], t, a, b)")
		}
		param, err := parseStandaloneVariableRepl(args[3], "line_integral_vector")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LineIntegralVectorString(args[0], args[1], args[2], param, args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("line_integral_vector(%s): %s", strings.Join(args, ", "), res), true, nil

	case "matrix_det":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_det([[...], ...])")
		}
		res, err := polynomial.MatrixDetString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("matrix_det("+args[0]+")", res, outputSyntax)

	case "matrix_trace":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_trace([[...], ...])")
		}
		res, err := polynomial.MatrixTraceString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("matrix_trace("+args[0]+")", res, outputSyntax)

	case "matrix_transpose":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_transpose([[...], ...])")
		}
		res, err := polynomial.MatrixTransposeString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_transpose(%s) = %s", args[0], res), true, nil

	case "matrix_inverse":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_inverse([[...], ...])")
		}
		res, err := polynomial.MatrixInverseString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_inverse(%s) = %s", args[0], res), true, nil

	case "matrix_rref":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_rref([[...], ...])")
		}
		res, err := polynomial.MatrixRREFString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_rref(%s) = %s", args[0], res), true, nil

	case "matrix_rank":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_rank([[...], ...])")
		}
		res, err := polynomial.MatrixRankString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("matrix_rank("+args[0]+")", res, outputSyntax)

	case "matrix_nullspace":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_nullspace([[...], ...])")
		}
		res, err := polynomial.MatrixNullspaceString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_nullspace(%s) = %s", args[0], res), true, nil

	case "matrix_rowspace":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_rowspace([[...], ...])")
		}
		res, err := polynomial.MatrixRowspaceString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_rowspace(%s) = %s", args[0], res), true, nil

	case "matrix_colspace":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: matrix_colspace([[...], ...])")
		}
		res, err := polynomial.MatrixColspaceString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_colspace(%s) = %s", args[0], res), true, nil

	case "matrix_charpoly":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: matrix_charpoly([[...], ...][, lambda])")
		}
		var res string
		if len(args) == 2 {
			res, err = polynomial.MatrixCharpolyString(args[0], args[1])
		} else {
			res, err = polynomial.MatrixCharpolyString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("matrix_charpoly("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "matrix_diagonalization", "matrix_diagonalize":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: %s([[...], ...][, lambda])", name)
		}
		var res string
		if len(args) == 2 {
			res, err = polynomial.MatrixDiagonalizationString(args[0], args[1])
		} else {
			res, err = polynomial.MatrixDiagonalizationString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "matrix_jordan_diagnostics":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: matrix_jordan_diagnostics([[...], ...][, lambda])")
		}
		var res string
		if len(args) == 2 {
			res, err = polynomial.MatrixJordanDiagnosticsString(args[0], args[1])
		} else {
			res, err = polynomial.MatrixJordanDiagnosticsString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("matrix_jordan_diagnostics(%s): %s", strings.Join(args, ", "), res), true, nil

	case "smith_normal_form", "smith_form", "integer_smith_normal_form":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s([[...], ...])", name)
		}
		res, err := polynomial.SmithNormalFormString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, args[0], res), true, nil

	case "abelian_group_decomposition", "fg_abelian_group":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(relation_matrix)", name)
		}
		res, err := polynomial.AbelianGroupDecompositionString(args[0])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, args[0], res), true, nil

	case "chain_complex_homology":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: chain_complex_homology(d1[, d2, ...][, reduced])")
		}
		reduced := false
		if strings.EqualFold(strings.TrimSpace(args[len(args)-1]), "reduced") {
			reduced = true
			args = args[:len(args)-1]
		}
		if len(args) == 0 {
			return "", true, fmt.Errorf("usage: chain_complex_homology(d1[, d2, ...][, reduced])")
		}
		res, err := polynomial.ChainComplexHomologyString(args, reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("chain_complex_homology(%s): %s", strings.Join(args, ", "), res), true, nil

	case "cubical_homology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: cubical_homology(unit_cube_coordinates[, reduced])")
		}
		reduced := len(args) == 2 && strings.EqualFold(strings.TrimSpace(args[1]), "reduced")
		if len(args) == 2 && !reduced {
			return "", true, fmt.Errorf("usage: cubical_homology(unit_cube_coordinates[, reduced])")
		}
		res, err := polynomial.CubicalHomologyString(args[0], reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("cubical_homology(%s): %s", strings.Join(args, ", "), res), true, nil

	case "cubical_boundary":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cubical_boundary(unit_cube_coordinates, degree)")
		}
		res, err := polynomial.CubicalBoundaryString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("cubical_boundary(%s, %s) = %s", args[0], args[1], res), true, nil

	case "abelian_tensor", "abelian_tor", "abelian_ext", "abelian_hom", "abelian_derived_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(groupA, groupB)", name)
		}
		var res string
		switch name {
		case "abelian_tensor":
			res, err = polynomial.AbelianTensorString(args[0], args[1])
		case "abelian_tor":
			res, err = polynomial.AbelianTorString(args[0], args[1])
		case "abelian_ext":
			res, err = polynomial.AbelianExtString(args[0], args[1])
		case "abelian_hom":
			res, err = polynomial.AbelianHomString(args[0], args[1])
		default:
			res, err = polynomial.AbelianDerivedDataString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s, %s): %s", name, args[0], args[1], res), true, nil

	case "simplicial_homology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: simplicial_homology(facets[, reduced])")
		}
		reduced := len(args) == 2 && strings.EqualFold(strings.TrimSpace(args[1]), "reduced")
		if len(args) == 2 && !reduced {
			return "", true, fmt.Errorf("usage: simplicial_homology(facets[, reduced])")
		}
		res, err := polynomial.SimplicialHomologyString(args[0], reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("simplicial_homology(%s): %s", strings.Join(args, ", "), res), true, nil

	case "simplicial_boundary":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: simplicial_boundary(facets, degree)")
		}
		res, err := polynomial.SimplicialBoundaryString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("simplicial_boundary(%s, %s) = %s", args[0], args[1], res), true, nil

	case "relative_homology", "relative_chain_homology":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s([d1, d2, ...], subcomplex_indices[, reduced])", name)
		}
		reduced := len(args) == 3 && strings.EqualFold(strings.TrimSpace(args[2]), "reduced")
		if len(args) == 3 && !reduced {
			return "", true, fmt.Errorf("usage: %s([d1, d2, ...], subcomplex_indices[, reduced])", name)
		}
		res, err := polynomial.RelativeChainHomologyString(args[0], args[1], reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "relative_simplicial_homology", "simplicial_relative_homology":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s(X_facets, A_facets[, reduced])", name)
		}
		reduced := len(args) == 3 && strings.EqualFold(strings.TrimSpace(args[2]), "reduced")
		if len(args) == 3 && !reduced {
			return "", true, fmt.Errorf("usage: %s(X_facets, A_facets[, reduced])", name)
		}
		res, err := polynomial.RelativeSimplicialHomologyString(args[0], args[1], reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "mayer_vietoris_simplicial", "simplicial_mayer_vietoris", "mayer_vietoris_homology":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s(A_facets, B_facets[, reduced])", name)
		}
		reduced := len(args) == 3 && strings.EqualFold(strings.TrimSpace(args[2]), "reduced")
		if len(args) == 3 && !reduced {
			return "", true, fmt.Errorf("usage: %s(A_facets, B_facets[, reduced])", name)
		}
		res, err := polynomial.MayerVietorisSimplicialString(args[0], args[1], reduced)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "chain_map_validate":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: chain_map_validate(source_boundaries, target_boundaries, chain_maps)")
		}
		res, err := polynomial.ChainMapValidateString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("chain_map_validate(%s): %s", strings.Join(args, ", "), res), true, nil

	case "induced_homology_map":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: induced_homology_map(source_boundaries, target_boundaries, chain_maps)")
		}
		res, err := polynomial.InducedHomologyMapString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("induced_homology_map(%s): %s", strings.Join(args, ", "), res), true, nil

	case "chain_homotopy_validate":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: chain_homotopy_validate(source_boundaries, target_boundaries, f_maps, g_maps, homotopies)")
		}
		res, err := polynomial.ChainHomotopyValidateString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("chain_homotopy_validate(%s): %s", strings.Join(args, ", "), res), true, nil

	case "lie_algebra_cohomology", "chevalley_eilenberg_cohomology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: %s(structure_constants[, max_degree])", name)
		}
		maxDegree := 2
		if len(args) == 2 {
			maxDegree, err = strconv.Atoi(strings.TrimSpace(args[1]))
			if err != nil {
				return "", true, fmt.Errorf("max_degree must be an integer")
			}
		}
		res, err := polynomial.LieAlgebraCohomologyString(args[0], maxDegree)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "lie_algebra_structure", "lie_algebra_data", "lie_algebra_validate", "lie_bracket_table", "lie_center", "lie_commutator_ideal", "lie_derived_series", "lie_lower_central_series", "lie_adjoint_matrices", "lie_killing_form", "lie_low_dimensional_classification":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(structure_constants)", name)
		}
		var res string
		switch name {
		case "lie_algebra_structure", "lie_algebra_data":
			res, err = polynomial.LieAlgebraStructureString(args[0])
		case "lie_algebra_validate":
			res, err = polynomial.LieAlgebraValidateString(args[0])
		case "lie_bracket_table":
			res, err = polynomial.LieBracketTableString(args[0])
		case "lie_center":
			res, err = polynomial.LieCenterString(args[0])
		case "lie_commutator_ideal":
			res, err = polynomial.LieCommutatorIdealString(args[0])
		case "lie_derived_series":
			res, err = polynomial.LieDerivedSeriesString(args[0])
		case "lie_lower_central_series":
			res, err = polynomial.LieLowerCentralSeriesString(args[0])
		case "lie_adjoint_matrices":
			res, err = polynomial.LieAdjointMatricesString(args[0])
		case "lie_killing_form":
			res, err = polynomial.LieKillingFormString(args[0])
		case "lie_low_dimensional_classification":
			res, err = polynomial.LieLowDimensionalClassificationString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, args[0], res), true, nil

	case "lie_group_membership", "lie_algebra_membership", "lie_tangent_algebra",
		"lie_matrix_adjoint", "lie_matrix_bracket", "lie_homomorphism_check":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(arg1, arg2)", name)
		}
		var res string
		switch name {
		case "lie_group_membership":
			res, err = polynomial.LieMatrixGroupMembershipString(args[0], args[1])
		case "lie_algebra_membership":
			res, err = polynomial.LieMatrixAlgebraMembershipString(args[0], args[1])
		case "lie_tangent_algebra":
			res, err = polynomial.LieTangentAlgebraString(args[0], args[1])
		case "lie_matrix_adjoint":
			res, err = polynomial.LieMatrixAdjointString(args[0], args[1])
		case "lie_matrix_bracket":
			res, err = polynomial.LieMatrixBracketString(args[0], args[1])
		case "lie_homomorphism_check":
			res, err = polynomial.LieHomomorphismCheckString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "algebraic_integral_classification":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: algebraic_integral_classification(expr, variable)")
		}
		variable := "x"
		if len(args) == 2 {
			variable = args[1]
		}
		res, cerr := polynomial.AlgebraicIntegralClassificationString(args[0], variable)
		if cerr != nil {
			return "", true, cerr
		}
		return fmt.Sprintf("algebraic_integral_classification(%s): %s", strings.Join(args, ", "), res), true, nil

	case "young_diagram", "hook_length_dimension", "symmetric_group_character_table",
		"symmetric_group_branching":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(argument)", name)
		}
		var res string
		switch name {
		case "young_diagram":
			res, err = polynomial.YoungDiagramString(args[0])
		case "hook_length_dimension":
			res, err = polynomial.HookLengthDimensionString(args[0])
		case "symmetric_group_character_table":
			res, err = polynomial.SymmetricGroupCharacterTableString(args[0])
		case "symmetric_group_branching":
			res, err = polynomial.SymmetricGroupBranchingString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, args[0], res), true, nil

	case "symmetric_group_character", "symmetric_group_character_inner_product",
		"schur_functor_dimension":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(arg1, arg2)", name)
		}
		var res string
		switch name {
		case "symmetric_group_character":
			res, err = polynomial.SymmetricGroupCharacterString(args[0], args[1])
		case "symmetric_group_character_inner_product":
			res, err = polynomial.SymmetricGroupCharacterInnerProductString(args[0], args[1])
		case "schur_functor_dimension":
			res, err = polynomial.SchurFunctorDimensionString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "lie_compact_group_data", "lie_maximal_torus", "lie_weyl_group_order",
		"lie_weyl_integral_formula":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(family, rank) or %s(familyRank)", name, name)
		}
		rankArg := ""
		if len(args) == 2 {
			rankArg = args[1]
		}
		var res string
		switch name {
		case "lie_compact_group_data":
			res, err = polynomial.LieCompactGroupDataString(args[0], rankArg)
		case "lie_maximal_torus":
			res, err = polynomial.LieMaximalTorusString(args[0], rankArg)
		case "lie_weyl_group_order":
			res, err = polynomial.LieWeylGroupOrderString(args[0], rankArg)
		case "lie_weyl_integral_formula":
			res, err = polynomial.LieWeylIntegralFormulaString(args[0], rankArg)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "lie_fundamental_group":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: lie_fundamental_group(group, n)")
		}
		res, ferr := polynomial.LieFundamentalGroupString(args[0], args[1])
		if ferr != nil {
			return "", true, ferr
		}
		return fmt.Sprintf("lie_fundamental_group(%s): %s", strings.Join(args, ", "), res), true, nil

	case "lie_analytic_integrality":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf(
				"usage: lie_analytic_integrality(family, rank, form, weight) or lie_analytic_integrality(familyRank, form, weight)")
		}
		rankArg, form, weight := "", args[1], args[2]
		if len(args) == 4 {
			rankArg, form, weight = args[1], args[2], args[3]
		}
		res, aerr := polynomial.LieAnalyticIntegralityString(args[0], rankArg, form, weight)
		if aerr != nil {
			return "", true, aerr
		}
		return fmt.Sprintf("lie_analytic_integrality(%s): %s", strings.Join(args, ", "), res), true, nil

	case "lie_character_orthogonality":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf(
				"usage: lie_character_orthogonality(family, rank, weight1, weight2) or lie_character_orthogonality(familyRank, weight1, weight2)")
		}
		rankArg, w1, w2 := "", args[1], args[2]
		if len(args) == 4 {
			rankArg, w1, w2 = args[1], args[2], args[3]
		}
		res, cerr := polynomial.LieCharacterOrthogonalityString(args[0], rankArg, w1, w2)
		if cerr != nil {
			return "", true, cerr
		}
		return fmt.Sprintf("lie_character_orthogonality(%s): %s", strings.Join(args, ", "), res), true, nil

	case "lie_standard_representation", "lie_spin_representation", "lie_small_rank_isomorphism":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(family, rank) or %s(familyRank)", name, name)
		}
		rankArg := ""
		if len(args) == 2 {
			rankArg = args[1]
		}
		var res string
		switch name {
		case "lie_standard_representation":
			res, err = polynomial.LieStandardRepresentationString(args[0], rankArg)
		case "lie_spin_representation":
			res, err = polynomial.LieSpinRepresentationString(args[0], rankArg)
		case "lie_small_rank_isomorphism":
			res, err = polynomial.LieSmallRankIsomorphismString(args[0], rankArg)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "lie_exterior_power", "lie_symmetric_power", "lie_dual_representation":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(family, rank, arg) or %s(familyRank, arg)", name, name)
		}
		rankArg, tail := "", args[1]
		if len(args) == 3 {
			rankArg, tail = args[1], args[2]
		}
		var res string
		switch name {
		case "lie_exterior_power":
			res, err = polynomial.LieExteriorPowerString(args[0], rankArg, tail)
		case "lie_symmetric_power":
			res, err = polynomial.LieSymmetricPowerString(args[0], rankArg, tail)
		case "lie_dual_representation":
			res, err = polynomial.LieDualRepresentationString(args[0], rankArg, tail)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "lie_tensor_product":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf(
				"usage: lie_tensor_product(family, rank, weight1, weight2) or lie_tensor_product(familyRank, weight1, weight2)")
		}
		rankArg, w1, w2 := "", args[1], args[2]
		if len(args) == 4 {
			rankArg, w1, w2 = args[1], args[2], args[3]
		}
		res, terr := polynomial.LieTensorProductString(args[0], rankArg, w1, w2)
		if terr != nil {
			return "", true, terr
		}
		return fmt.Sprintf("lie_tensor_product(%s): %s", strings.Join(args, ", "), res), true, nil

	case "lie_matrix_exp_metadata", "lie_one_parameter_subgroup", "bch_expansion":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(argument)", name)
		}
		var res string
		switch name {
		case "lie_matrix_exp_metadata":
			res, err = polynomial.LieMatrixExponentialMetadataString(args[0])
		case "lie_one_parameter_subgroup":
			res, err = polynomial.LieOneParameterSubgroupString(args[0])
		case "bch_expansion":
			res, err = polynomial.BCHExpansionString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, args[0], res), true, nil

	case "lie_algebra_bracket":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: lie_algebra_bracket(structure_constants, left_vector, right_vector)")
		}
		res, err := polynomial.LieBracketByConstantsString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("lie_algebra_bracket(%s): %s", strings.Join(args, ", "), res), true, nil

	case "highest_weight_data", "weight_lattice_data", "dominant_weight", "is_dominant_weight", "weyl_orbit", "verma_module_data", "root_string_data", "weyl_character_formula", "weyl_dimension_formula", "kostant_partition":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(family, rank, weight) or %s(familyRank, weight)", name, name)
		}
		familyArg := args[0]
		rankArg := ""
		weightArg := args[1]
		if len(args) == 3 {
			rankArg = args[1]
			weightArg = args[2]
		}
		var res string
		switch name {
		case "highest_weight_data":
			res, err = polynomial.HighestWeightDataString(familyArg, rankArg, weightArg)
		case "weight_lattice_data":
			res, err = polynomial.WeightLatticeDataString(familyArg, rankArg, weightArg)
		case "dominant_weight", "is_dominant_weight":
			res, err = polynomial.DominantWeightString(familyArg, rankArg, weightArg)
		case "weyl_orbit":
			res, err = polynomial.WeylOrbitString(familyArg, rankArg, weightArg)
		case "verma_module_data":
			res, err = polynomial.VermaModuleDataString(familyArg, rankArg, weightArg)
		case "root_string_data":
			res, err = polynomial.RootStringDataString(familyArg, rankArg, weightArg)
		case "weyl_character_formula":
			res, err = polynomial.WeylCharacterFormulaString(familyArg, rankArg, weightArg)
		case "weyl_dimension_formula":
			res, err = polynomial.WeylDimensionFormulaString(familyArg, rankArg, weightArg)
		case "kostant_partition":
			res, err = polynomial.KostantPartitionString(familyArg, rankArg, weightArg)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "root_system_data", "root_system_validate", "cartan_matrix", "root_system_cartan", "dynkin_diagram", "root_system_dynkin", "dual_root_system", "root_system_classification":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(family, rank) or %s(familyRank)", name, name)
		}
		familyArg := args[0]
		rankArg := ""
		if len(args) == 2 {
			rankArg = args[1]
		}
		var res string
		switch name {
		case "root_system_data":
			res, err = polynomial.RootSystemDataString(familyArg, rankArg)
		case "root_system_validate":
			res, err = polynomial.RootSystemValidateString(familyArg, rankArg)
		case "cartan_matrix", "root_system_cartan":
			res, err = polynomial.RootSystemCartanMatrixString(familyArg, rankArg)
		case "dynkin_diagram", "root_system_dynkin":
			res, err = polynomial.RootSystemDynkinDiagramString(familyArg, rankArg)
		case "dual_root_system":
			res, err = polynomial.DualRootSystemString(familyArg, rankArg)
		case "root_system_classification":
			res, err = polynomial.RootSystemClassificationString(familyArg, rankArg)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "root_reflection":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: root_reflection(family, rank, root_vector, simple_index) or root_reflection(familyRank, root_vector, simple_index)")
		}
		familyArg := args[0]
		rankArg := ""
		vectorArg := args[1]
		indexArg := args[2]
		if len(args) == 4 {
			rankArg = args[1]
			vectorArg = args[2]
			indexArg = args[3]
		}
		res, err := polynomial.RootReflectionString(familyArg, rankArg, vectorArg, indexArg)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("root_reflection(%s): %s", strings.Join(args, ", "), res), true, nil

	case "weyl_action", "root_system_weyl_action":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s(family, rank, word, root_vector) or %s(familyRank, word, root_vector)", name, name)
		}
		familyArg := args[0]
		rankArg := ""
		wordArg := args[1]
		vectorArg := args[2]
		if len(args) == 4 {
			rankArg = args[1]
			wordArg = args[2]
			vectorArg = args[3]
		}
		res, err := polynomial.WeylActionString(familyArg, rankArg, wordArg, vectorArg)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "weight_multiplicity", "kostant_multiplicity", "freudenthal_multiplicity":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s(family, rank, highest_weight, weight) or %s(familyRank, highest_weight, weight)", name, name)
		}
		familyArg := args[0]
		rankArg := ""
		highestArg := args[1]
		weightArg := args[2]
		if len(args) == 4 {
			rankArg = args[1]
			highestArg = args[2]
			weightArg = args[3]
		}
		var res string
		switch name {
		case "weight_multiplicity", "kostant_multiplicity":
			res, err = polynomial.WeightMultiplicityString(familyArg, rankArg, highestArg, weightArg)
		case "freudenthal_multiplicity":
			res, err = polynomial.FreudenthalMultiplicityString(familyArg, rankArg, highestArg, weightArg)
		}
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "group_cohomology", "finite_group_cohomology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: %s(multiplication_table[, max_degree])", name)
		}
		maxDegree := 2
		if len(args) == 2 {
			maxDegree, err = strconv.Atoi(strings.TrimSpace(args[1]))
			if err != nil {
				return "", true, fmt.Errorf("max_degree must be an integer")
			}
		}
		res, err := polynomial.GroupCohomologyString(args[0], maxDegree)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "spectral_sequence_page", "spectral_sequence_advance":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(entries, r, differentials)", name)
		}
		res, err := polynomial.SpectralSequencePageString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("%s(%s): %s", name, strings.Join(args, ", "), res), true, nil

	case "hochschild_homology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: hochschild_homology(algebra_structure_constants[, max_degree])")
		}
		maxDegree := 2
		if len(args) == 2 {
			maxDegree, err = strconv.Atoi(strings.TrimSpace(args[1]))
			if err != nil {
				return "", true, fmt.Errorf("max_degree must be an integer")
			}
		}
		res, err := polynomial.HochschildHomologyString(args[0], maxDegree)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("hochschild_homology(%s): %s", strings.Join(args, ", "), res), true, nil

	case "cyclic_operator_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cyclic_operator_data(algebra_structure_constants, degree)")
		}
		res, err := polynomial.CyclicOperatorDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("cyclic_operator_data(%s): %s", strings.Join(args, ", "), res), true, nil

	case "cyclic_homology":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: cyclic_homology(algebra_structure_constants[, max_degree])")
		}
		maxDegree := 2
		if len(args) == 2 {
			maxDegree, err = strconv.Atoi(strings.TrimSpace(args[1]))
			if err != nil {
				return "", true, fmt.Errorf("max_degree must be an integer")
			}
		}
		res, err := polynomial.CyclicHomologyString(args[0], maxDegree)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("cyclic_homology(%s): %s", strings.Join(args, ", "), res), true, nil

	case "gcd":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: gcd(p, q[, var])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "gcd")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.GCDString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gcd("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "xgcd":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: xgcd(p, q[, var])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "xgcd")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.XGCDString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		renderedG, err := renderStandaloneExprRepl(res.GCD, outputSyntax)
		if err != nil {
			return "", true, err
		}
		renderedS, err := renderStandaloneExprRepl(res.S, outputSyntax)
		if err != nil {
			return "", true, err
		}
		renderedT, err := renderStandaloneExprRepl(res.T, outputSyntax)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("xgcd(%s, %s, %s): gcd=%s, s=%s, t=%s", args[0], args[1], varName, renderedG, renderedS, renderedT), true, nil

	case "poly_div":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: poly_div(f, g[, x])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "poly_div")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.PolyDivString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		renderedQ, err := renderStandaloneExprRepl(res.Quotient, outputSyntax)
		if err != nil {
			return "", true, err
		}
		renderedR, err := renderStandaloneExprRepl(res.Remainder, outputSyntax)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("poly_div(%s, %s, %s): quotient=%s, remainder=%s", args[0], args[1], varName, renderedQ, renderedR), true, nil

	case "poly_gcd":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: poly_gcd(f, g[, x])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "poly_gcd")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.PolyGCDString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poly_gcd("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "poly_xgcd":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: poly_xgcd(f, g[, x])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "poly_xgcd")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.PolyXGCDString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		renderedG, err := renderStandaloneExprRepl(res.GCD, outputSyntax)
		if err != nil {
			return "", true, err
		}
		renderedS, err := renderStandaloneExprRepl(res.S, outputSyntax)
		if err != nil {
			return "", true, err
		}
		renderedT, err := renderStandaloneExprRepl(res.T, outputSyntax)
		if err != nil {
			return "", true, err
		}
		return fmt.Sprintf("poly_xgcd(%s, %s, %s): gcd=%s, s=%s, t=%s", args[0], args[1], varName, renderedG, renderedS, renderedT), true, nil

	case "poly_coprime":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: poly_coprime(f, g[, x])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "poly_coprime")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.PolyCoprimeString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poly_coprime("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "lcm":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: lcm(p, q[, var])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "lcm")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LCMString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lcm("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "sqf":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: sqf(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "sqf")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.SquarefreeString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sqf("+args[0]+", "+varName+")", res, outputSyntax)

	case "factor":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: factor(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "factor")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.FactorString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("factor("+args[0]+", "+varName+")", res, outputSyntax)

	case "resultant":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: resultant(p, q[, var])")
		}
		varName := "x"
		if len(args) == 3 {
			varName, err = parseStandaloneVariableRepl(args[2], "resultant")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.ResultantString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("resultant("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "disc":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: disc(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "disc")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.DiscriminantString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("disc("+args[0]+", "+varName+")", res, outputSyntax)

	case "galois_group":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: galois_group(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "galois_group")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.GaloisGroupString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("galois_group("+args[0]+", "+varName+")", res, outputSyntax)

	case "is_solvable_by_radicals":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: is_solvable_by_radicals(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "is_solvable_by_radicals")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.SolvableByRadicalsString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_solvable_by_radicals("+args[0]+", "+varName+")", res, outputSyntax)

	case "polynomial_automorphism_group":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: polynomial_automorphism_group(p[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "polynomial_automorphism_group")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.PolynomialAutomorphismGroupString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("polynomial_automorphism_group("+args[0]+", "+varName+")", res, outputSyntax)

	case "apart":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: apart(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "apart")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.ApartString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("apart("+args[0]+", "+varName+")", polynomial.TidyDisplayString(res), outputSyntax)

	case "expand":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: expand(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "expand")
			if err != nil {
				return "", true, err
			}
		}
		// The REPL reads the result as an identity, so no radical is merged or dropped unless that
		// is exact on principal branches (Ferratica-82v4w).
		res, err := polynomial.ExpandStringBranchSafe(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("expand("+args[0]+", "+varName+")", res, outputSyntax)

	case "trig_expand":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: trig_expand(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "trig_expand")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.TrigExpandString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("trig_expand("+args[0]+", "+varName+")", res, outputSyntax)

	case "trig_simplify":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: trig_simplify(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "trig_simplify")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.TrigSimplifyString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("trig_simplify("+args[0]+", "+varName+")", res, outputSyntax)

	case "normal":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: normal(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "normal")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.NormalString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("normal("+args[0]+", "+varName+")", res, outputSyntax)

	case "rationalize":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: rationalize(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "rationalize")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.RationalizeString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rationalize("+args[0]+", "+varName+")", res, outputSyntax)

	case "collect":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: collect(expr[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "collect")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.CollectString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("collect("+args[0]+", "+varName+")", res, outputSyntax)

	case "queue_notation":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: queue_notation(arrival_code, service_code, servers)")
		}
		res, err := polynomial.QueueNotationString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("queue_notation("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mm1_queue":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mm1_queue(lambda, epsilon)")
		}
		res, err := polynomial.MM1QueueDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mm1_queue("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mmn_queue":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: mmn_queue(lambda, epsilon, n)")
		}
		res, err := polynomial.MMnQueueDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mmn_queue("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mminf_queue":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: mminf_queue(lambda, epsilon[, t])")
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.MMInfQueueDataString(args[0], args[1], args[2])
		} else {
			res, err = polynomial.MMInfQueueDataString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mminf_queue("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "markov_queue_equilibrium":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: markov_queue_equilibrium([beta_0,...,beta_{N-1}], [nu_1,...,nu_N])")
		}
		res, err := polynomial.MarkovQueueFiniteEquilibriumString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_queue_equilibrium("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mg1_pollaczek":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: mg1_pollaczek(lambda, mean_service_time, variance_service_time)")
		}
		res, err := polynomial.MG1PollaczekString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mg1_pollaczek("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_birth_waiting":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: simple_birth_waiting(beta, initial_population, births)")
		}
		res, err := polynomial.SimpleBirthWaitingString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_birth_waiting("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_birth_process":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: simple_birth_process(beta, initial_population, t)")
		}
		res, err := polynomial.SimpleBirthProcessString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_birth_process("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pure_death_process":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: pure_death_process(nu, initial_population, t)")
		}
		res, err := polynomial.PureDeathProcessString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pure_death_process("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_birth_death_process":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: simple_birth_death_process(beta, nu, initial_population, t)")
		}
		res, err := polynomial.SimpleBirthDeathProcessString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_birth_death_process("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_birth_death_embedded":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: simple_birth_death_embedded(beta, nu, initial_population[, threshold])")
		}
		var res string
		if len(args) == 4 {
			res, err = polynomial.SimpleBirthDeathEmbeddedString(args[0], args[1], args[2], args[3])
		} else {
			res, err = polynomial.SimpleBirthDeathEmbeddedString(args[0], args[1], args[2])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_birth_death_embedded("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "immigration_death_process":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: immigration_death_process(lambda, nu, initial_population, t)")
		}
		res, err := polynomial.ImmigrationDeathProcessString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("immigration_death_process("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "birth_death_forward":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: birth_death_forward(beta_x, nu_x[, t])")
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.BirthDeathForwardString(args[0], args[1], args[2])
		} else {
			res, err = polynomial.BirthDeathForwardString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("birth_death_forward("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pgf_characteristics", "pgf_characteristic":
		if len(args) < 4 {
			return "", true, fmt.Errorf("usage: %s(model, rates..., initial_population, t)", name)
		}
		res, err := polynomial.PGFCharacteristicString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "substitute", "subs":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: %s(expr, target, replacement[, var])", name)
		}
		varName := "x"
		if len(args) == 4 {
			varName, err = parseStandaloneVariableRepl(args[3], name)
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.SubstituteString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args[:3], ", ")+", "+varName+")", res, outputSyntax)

	case "cfeas":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cfeas([polys], [vars])")
		}
		res, err := polynomial.CFeasibilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cfeas("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rfeas":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: rfeas([polys], [vars])")
		}
		res, err := polynomial.RFeasibilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rfeas("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "feasibility":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: feasibility([polys], [vars][, domain])")
		}
		res, err := polynomial.FeasibilityString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("feasibility("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nullstellensatz":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: nullstellensatz([polys], [vars][, max_degree])")
		}
		res, err := polynomial.NullstellensatzString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nullstellensatz("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "truth_table", "boolean_truth_table":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanTruthTableString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "bool_simplify", "boolean_simplify":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanSimplifyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "to_cnf", "boolean_cnf":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanCNFString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "to_dnf", "boolean_dnf":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanDNFString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "sat", "boolean_sat":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanSATString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "tautology", "is_tautology":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanTautologyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "contradiction", "is_contradiction":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(formula)", name)
		}
		res, err := polynomial.BooleanContradictionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "implies", "logic_implies":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(formula1, formula2)", name)
		}
		res, err := polynomial.BooleanImpliesString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "equivalent", "logic_equiv":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(formula1, formula2)", name)
		}
		res, err := polynomial.BooleanEquivalentString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_data":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: graph_data(edges[, directed])")
		}
		res, err := polynomial.GraphDataString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_adjacency_matrix":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: graph_adjacency_matrix(vertices, edges[, directed])")
		}
		res, err := polynomial.GraphAdjacencyMatrixString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_adjacency_matrix("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_incidence_matrix":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: graph_incidence_matrix(vertices, edges[, directed])")
		}
		res, err := polynomial.GraphIncidenceMatrixString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_incidence_matrix("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_components":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: graph_components(edges)")
		}
		res, err := polynomial.GraphComponentsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_components("+args[0]+")", res, outputSyntax)

	case "graph_bfs":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: graph_bfs(edges, start[, directed])")
		}
		res, err := polynomial.GraphBFSString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_bfs("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_dfs":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: graph_dfs(edges, start[, directed])")
		}
		res, err := polynomial.GraphDFSString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_dfs("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_shortest_path":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: graph_shortest_path(edges, start, target[, directed])")
		}
		res, err := polynomial.GraphShortestPathString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_shortest_path("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_mst":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: graph_mst(vertices, weighted_edges)")
		}
		res, err := polynomial.GraphMSTString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_mst("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graph_chromatic_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: graph_chromatic_number(edges)")
		}
		res, err := polynomial.GraphChromaticNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_chromatic_number("+args[0]+")", res, outputSyntax)

	case "graph_max_matching":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: graph_max_matching(edges)")
		}
		res, err := polynomial.GraphMaxMatchingString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_max_matching("+args[0]+")", res, outputSyntax)

	case "graph_max_flow":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: graph_max_flow(vertices, capacity_edges, source, sink)")
		}
		res, err := polynomial.GraphMaxFlowString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graph_max_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hamming_weight":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: hamming_weight(vector[, p])")
		}
		res, err := polynomial.HammingWeightString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hamming_weight("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hamming_distance":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: hamming_distance(left, right[, p])")
		}
		res, err := polynomial.HammingDistanceString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hamming_distance("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_code_encode":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: linear_code_encode(generator, message, p)")
		}
		res, err := polynomial.LinearCodeEncodeString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_code_encode("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_code_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: linear_code_data(generator, p[, max_codewords])")
		}
		res, err := polynomial.LinearCodeDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_code_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "syndrome":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: syndrome(H, received, p)")
		}
		res, err := polynomial.SyndromeString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("syndrome("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "syndrome_decode":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: syndrome_decode(H, received, p[, max_weight])")
		}
		res, err := polynomial.SyndromeDecodeString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("syndrome_decode("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hamming_code_data":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: hamming_code_data(r[, p])")
		}
		res, err := polynomial.HammingCodeDataString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hamming_code_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "reed_solomon_data":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: reed_solomon_data(n, k, p[, evaluation_points])")
		}
		res, err := polynomial.ReedSolomonDataString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("reed_solomon_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bch_code_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bch_code_data(n, delta, q)")
		}
		res, err := polynomial.BCHCodeDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bch_code_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "coordinate_chart_data":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: coordinate_chart_data(coords[, domain])")
		}
		res, err := polynomial.CoordinateChartDataString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("coordinate_chart_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "vector_field_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: vector_field_data(vector, coords)")
		}
		res, err := polynomial.VectorFieldDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("vector_field_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "one_form_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: one_form_data(form, coords)")
		}
		res, err := polynomial.OneFormDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("one_form_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "exterior_derivative":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: exterior_derivative(form, degree, coords)")
		}
		res, err := polynomial.ExteriorDerivativeString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exterior_derivative("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "wedge_product":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: wedge_product(alpha, degree_alpha, beta, degree_beta, coords)")
		}
		res, err := polynomial.WedgeProductString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wedge_product("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "interior_product":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: interior_product(vector, form, degree, coords)")
		}
		res, err := polynomial.InteriorProductString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("interior_product("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lie_bracket":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: lie_bracket(X, Y, coords)")
		}
		res, err := polynomial.LieBracketString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lie_bracket("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "metric_tensor_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: metric_tensor_data(metric, coords)")
		}
		res, err := polynomial.MetricTensorDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("metric_tensor_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "christoffel_symbols":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: christoffel_symbols(metric, coords)")
		}
		res, err := polynomial.ChristoffelSymbolsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("christoffel_symbols("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "riemann_curvature":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: riemann_curvature(metric, coords)")
		}
		res, err := polynomial.RiemannCurvatureString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("riemann_curvature("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ricci_tensor":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: ricci_tensor(metric, coords)")
		}
		res, err := polynomial.RicciTensorString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ricci_tensor("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "scalar_curvature":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: scalar_curvature(metric, coords)")
		}
		res, err := polynomial.ScalarCurvatureString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("scalar_curvature("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "curvature_diagnostics":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: curvature_diagnostics(metric, coords)")
		}
		res, err := polynomial.CurvatureDiagnosticsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("curvature_diagnostics("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "defint":
		if len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: defint(expr, var, lower, upper[, trace])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "defint")
		if err != nil {
			return "", true, err
		}
		enableTrace := false
		if len(args) == 5 {
			if strings.TrimSpace(strings.ToLower(args[4])) != "trace" {
				return "", true, fmt.Errorf("fifth defint argument must be 'trace'")
			}
			enableTrace = true
		}
		var tracer polynomial.Tracer
		if enableTrace {
			tracer = standaloneTracer(capture, true)
		}
		var res string
		if enableTrace {
			res, err = polynomial.DefiniteIntegrateStringWithTrace(args[0], varName, args[2], args[3], tracer)
		} else {
			res, err = polynomial.DefiniteIntegrateString(args[0], varName, args[2], args[3])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("defint("+args[0]+", "+varName+", "+args[2]+", "+args[3]+")", res, outputSyntax)

	case "verify":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: verify(integrand, antiderivative, var)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "verify")
		if err != nil {
			return "", true, err
		}
		return formatVerifyRepl(polynomial.VerifyByDifferentiation(args[0], args[1], varName)), true, nil

	case "gosper_sum":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: gosper_sum(term[, var])")
		}
		varName := "n"
		if len(args) == 2 {
			varName, err = parseStandaloneVariableRepl(args[1], "gosper_sum")
			if err != nil {
				return "", true, err
			}
		}
		res, ok, err := polynomial.GosperSummationString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		if !ok {
			return "gosper_sum = no rational antidifference found", true, nil
		}
		return handledAssignmentRepl("gosper_sum("+args[0]+", "+varName+")", res, outputSyntax)

	case "dfinite_to_recurrence":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: dfinite_to_recurrence([q0,...,qr], x, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "dfinite_to_recurrence")
		if err != nil {
			return "", true, err
		}
		indexName, err := parseStandaloneVariableRepl(args[2], "dfinite_to_recurrence")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DFiniteToRecurrenceString(args[0], varName, indexName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dfinite_to_recurrence("+args[0]+", "+varName+", "+indexName+")", res, outputSyntax)

	case "wz_verify":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: wz_verify(summand, rhs, R, n, k)")
		}
		nName, err := parseStandaloneVariableRepl(args[3], "wz_verify")
		if err != nil {
			return "", true, err
		}
		kName, err := parseStandaloneVariableRepl(args[4], "wz_verify")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.WZVerifyString(args[0], args[1], args[2], nName, kName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wz_verify("+args[0]+", "+args[1]+", "+args[2]+", "+nName+", "+kName+")", res, outputSyntax)

	case "wz_certificate", "wz_generate":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s(summand, rhs, n, k)", name)
		}
		nName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		kName, err := parseStandaloneVariableRepl(args[3], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.WZCertificateString(args[0], args[1], nName, kName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+args[1]+", "+nName+", "+kName+")", res, outputSyntax)

	case "creative_telescoping", "zeilberger":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: %s(summand, n, k[, max_order])", name)
		}
		nName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		kName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		var opts []string
		if len(args) == 4 {
			opts = append(opts, args[3])
		}
		res, err := polynomial.CreativeTelescopingString(args[0], nName, kName, opts...)
		if err != nil {
			return "", true, err
		}
		renderArgs := args[0] + ", " + nName + ", " + kName
		if len(args) == 4 {
			renderArgs += ", " + args[3]
		}
		return handledAssignmentRepl(name+"("+renderArgs+")", res, outputSyntax)

	case "sister_celine", "fasenmyer":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: %s(summand, n, k[, max_span | I, J])", name)
		}
		nName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		kName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		opts := append([]string(nil), args[3:]...)
		res, err := polynomial.SisterCelineString(args[0], nName, kName, opts...)
		if err != nil {
			return "", true, err
		}
		renderArgs := args[0] + ", " + nName + ", " + kName
		if len(opts) > 0 {
			renderArgs += ", " + strings.Join(opts, ", ")
		}
		return handledAssignmentRepl(name+"("+renderArgs+")", res, outputSyntax)

	case "algorithm_hyper", "hyper_recurrence_solve":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s([p0,...,pd], n[, all])", name)
		}
		indexName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		var opts []string
		if len(args) == 3 {
			opts = append(opts, args[2])
		}
		res, err := polynomial.AlgorithmHyperString(args[0], indexName, opts...)
		if err != nil {
			return "", true, err
		}
		renderArgs := args[0] + ", " + indexName
		if len(args) == 3 {
			renderArgs += ", " + args[2]
		}
		return handledAssignmentRepl(name+"("+renderArgs+")", res, outputSyntax)

	case "cfinite_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cfinite_data(coeffs, initials)")
		}
		res, err := polynomial.CFiniteDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cfinite_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "cfinite_term":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: cfinite_term(coeffs, initials, n)")
		}
		res, err := polynomial.CFiniteTermString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cfinite_term("+args[0]+", "+args[1]+", "+args[2]+")", res, outputSyntax)

	case "cfinite_gf", "cfinite_generating_function":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s(coeffs, initials[, x])", name)
		}
		variable := "x"
		if len(args) == 3 {
			variable, err = parseStandaloneVariableRepl(args[2], name)
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.CFiniteGeneratingFunctionString(args[0], args[1], variable)
		if err != nil {
			return "", true, err
		}
		renderArgs := args[0] + ", " + args[1]
		if len(args) == 3 {
			renderArgs += ", " + variable
		}
		return handledAssignmentRepl(name+"("+renderArgs+")", res, outputSyntax)

	case "cfinite_from_gf":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: cfinite_from_gf(num, den[, x])")
		}
		variable := "x"
		if len(args) == 3 {
			variable, err = parseStandaloneVariableRepl(args[2], name)
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.CFiniteFromGeneratingFunctionString(args[0], args[1], variable)
		if err != nil {
			return "", true, err
		}
		renderArgs := args[0] + ", " + args[1]
		if len(args) == 3 {
			renderArgs += ", " + variable
		}
		return handledAssignmentRepl("cfinite_from_gf("+renderArgs+")", res, outputSyntax)

	case "cfinite_closure":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: cfinite_closure(kind, ...)")
		}
		res, err := polynomial.CFiniteClosureString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cfinite_closure("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "holonomic_data", "p_recursive_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: %s([topic])", name)
		}
		var res string
		var err error
		if name == "p_recursive_data" {
			res, err = polynomial.PRecursiveDataString(args...)
		} else {
			res, err = polynomial.HolonomicDataString(args...)
		}
		if err != nil {
			return "", true, err
		}
		render := name + "()"
		if len(args) == 1 {
			render = name + "(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "holonomic_closure":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: holonomic_closure([topic])")
		}
		res, err := polynomial.HolonomicClosureString(args...)
		if err != nil {
			return "", true, err
		}
		render := "holonomic_closure()"
		if len(args) == 1 {
			render = "holonomic_closure(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "algebraic_series_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: algebraic_series_data(poly, x, y)")
		}
		xName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		yName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AlgebraicSeriesDataString(args[0], xName, yName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("algebraic_series_data("+args[0]+", "+xName+", "+yName+")", res, outputSyntax)

	case "algebraic_to_dfinite":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: algebraic_to_dfinite(poly, x, y)")
		}
		xName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		yName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AlgebraicToDFiniteString(args[0], xName, yName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("algebraic_to_dfinite("+args[0]+", "+xName+", "+yName+")", res, outputSyntax)

	case "puiseux_newton", "newton_polygon":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(poly, x, y)", name)
		}
		xName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		yName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PuiseuxNewtonString(args[0], xName, yName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+xName+", "+yName+")", res, outputSyntax)

	case "algebraic_closure_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: algebraic_closure_data([topic])")
		}
		res, err := polynomial.AlgebraicClosureDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "algebraic_closure_data()"
		if len(args) == 1 {
			render = "algebraic_closure_data(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "abel_sum":
		if len(args) < 5 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: abel_sum(a, b, k, m, n[, M])")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "abel_sum")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AbelSummationString(args[0], args[1], varName, args[3], args[4], args[5:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], varName, args[3], args[4]}
		if len(args) == 6 {
			renderArgs = append(renderArgs, args[5])
		}
		return handledAssignmentRepl("abel_sum("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "abel_mean":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: abel_mean(term, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "abel_mean")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AbelMeanString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("abel_mean("+args[0]+", "+varName+")", res, outputSyntax)

	case "cesaro_mean":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: cesaro_mean(term, n, alpha, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "cesaro_mean")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.CesaroMeanString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cesaro_mean("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "fractional_integral":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: fractional_integral(expr, t, alpha[, tau])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "fractional_integral")
		if err != nil {
			return "", true, err
		}
		var extras []string
		if len(args) == 4 {
			tauName, err := parseStandaloneVariableRepl(args[3], "fractional_integral")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauName)
		}
		res, err := polynomial.FractionalIntegralString(args[0], varName, args[2], extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], varName, args[2]}
		renderArgs = append(renderArgs, extras...)
		return handledAssignmentRepl("fractional_integral("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "lagrange_inversion":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: lagrange_inversion(phi, f, x, y, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "lagrange_inversion")
		if err != nil {
			return "", true, err
		}
		targetName, err := parseStandaloneVariableRepl(args[3], "lagrange_inversion")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LagrangeInversionString(args[0], args[1], varName, targetName, args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lagrange_inversion("+strings.Join([]string{args[0], args[1], varName, targetName, args[4]}, ", ")+")", res, outputSyntax)

	case "infinite_product_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: infinite_product_data(a_n, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "infinite_product_data")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.InfiniteProductDataString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("infinite_product_data("+args[0]+", "+varName+")", res, outputSyntax)

	case "mod":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mod(a, m)")
		}
		res, err := polynomial.ModString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mod("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "mod_inverse":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mod_inverse(a, m)")
		}
		res, err := polynomial.ModInverseString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mod_inverse("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "solve_congruence":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: solve_congruence(a, b, m)")
		}
		res, err := polynomial.SolveCongruenceString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("solve_congruence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "crt":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: crt([r1,r2,...], [m1,m2,...])")
		}
		res, err := polynomial.CRTString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("crt("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "linear_diophantine":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: linear_diophantine(a, b, c)")
		}
		res, err := polynomial.LinearDiophantineString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_diophantine("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "euler_phi":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: euler_phi(n)")
		}
		res, err := polynomial.EulerPhiString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("euler_phi("+args[0]+")", res, outputSyntax)

	case "factorial":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: factorial(n)")
		}
		res, err := polynomial.FactorialString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("factorial("+args[0]+")", res, outputSyntax)

	case "choose", "binomial":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.ChooseString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "permutation_count", "permutations_count":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.PermutationCountString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "combination_count", "combinations_count":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.CombinationCountString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "partition_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: partition_number(n)")
		}
		res, err := polynomial.PartitionNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_number("+args[0]+")", res, outputSyntax)

	case "integer_partitions":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: integer_partitions(n)")
		}
		res, err := polynomial.IntegerPartitionsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("integer_partitions("+args[0]+")", res, outputSyntax)

	case "partition_gf":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: partition_gf(kind[, args...])")
		}
		res, err := polynomial.PartitionGeneratingFunctionString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_gf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "partition_identity":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: partition_identity(name[, args...])")
		}
		res, err := polynomial.PartitionIdentityString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_identity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "partition_omega_rule":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: partition_omega_rule(rule)")
		}
		res, err := polynomial.PartitionOmegaRuleString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_omega_rule("+args[0]+")", res, outputSyntax)

	case "partition_omega_reduce":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: partition_omega_reduce(expr)")
		}
		res, err := polynomial.PartitionOmegaReduceString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_omega_reduce("+args[0]+")", res, outputSyntax)

	case "partition_gf_check":
		if len(args) < 2 {
			return "", true, fmt.Errorf("usage: partition_gf_check(kind, order[, args...])")
		}
		res, err := polynomial.PartitionGFCheckString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_gf_check("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "partition_graphical_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: partition_graphical_data(topic)")
		}
		res, err := polynomial.PartitionGraphicalDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_graphical_data("+args[0]+")", res, outputSyntax)

	case "partition_congruence":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: partition_congruence(modulus)")
		}
		res, err := polynomial.PartitionCongruenceString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("partition_congruence("+args[0]+")", res, outputSyntax)

	case "q_pochhammer":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: q_pochhammer(a, q, n)")
		}
		res, err := polynomial.QPochhammerString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_pochhammer("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_binomial":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: q_binomial(n, k)")
		}
		res, err := polynomial.QBinomialString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_binomial("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_binomial_theorem":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: q_binomial_theorem(n)")
		}
		res, err := polynomial.QBinomialTheoremString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_binomial_theorem("+args[0]+")", res, outputSyntax)

	case "q_binomial_theorem_verify":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: q_binomial_theorem_verify(n)")
		}
		res, err := polynomial.QBinomialTheoremVerifyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_binomial_theorem_verify("+args[0]+")", res, outputSyntax)

	case "jackson_q_integral":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: jackson_q_integral(kind[, args...])")
		}
		res, err := polynomial.JacksonQIntegralString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jackson_q_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_gamma":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: q_gamma(x, q)")
		}
		res, err := polynomial.QGammaString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_gamma("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_beta":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: q_beta(alpha, beta, q)")
		}
		res, err := polynomial.QBetaString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_beta("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ramanujan_1psi1":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: ramanujan_1psi1(a, b, q, x)")
		}
		res, err := polynomial.Ramanujan1Psi1String(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ramanujan_1psi1("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "basic_hypergeometric":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: basic_hypergeometric([upper...], [lower...], q, z)")
		}
		res, err := polynomial.BasicHypergeometricString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("basic_hypergeometric("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_ultraspherical_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: q_ultraspherical_data(n, beta, q)")
		}
		res, err := polynomial.QUltrasphericalDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_ultraspherical_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_mellin_link":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: q_mellin_link(topic)")
		}
		res, err := polynomial.QMellinLinkString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_mellin_link("+args[0]+")", res, outputSyntax)

	case "q_derivative":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: q_derivative(kind[, f, z, q])")
		}
		res, err := polynomial.QDerivativeString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_derivative("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_elementary":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: q_elementary(name[, x, q])")
		}
		res, err := polynomial.QElementaryFunctionString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_elementary("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bilateral_basic_hypergeometric", "basic_hypergeometric_bilateral":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s([upper...], [lower...], q, z)", name)
		}
		res, err := polynomial.BilateralBasicHypergeometricString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_hypergeometric_classification":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: q_hypergeometric_classification([upper...], [lower...], q, z)")
		}
		res, err := polynomial.QHypergeometricClassificationString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_hypergeometric_classification("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_orthogonal_family":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: q_orthogonal_family(name|list)")
		}
		res, err := polynomial.QOrthogonalFamilyDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_orthogonal_family("+args[0]+")", res, outputSyntax)

	case "hypergeometric_2f1":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: hypergeometric_2f1(a, b, c, z)")
		}
		res, err := polynomial.Hypergeometric2F1DataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_2f1("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hypergeometric_pfq":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: hypergeometric_pfq([upper...], [lower...], z)")
		}
		res, err := polynomial.HypergeometricPFQDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_pfq("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hypergeometric_transform":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: hypergeometric_transform(kind, a, b, c, z)")
		}
		res, err := polynomial.Hypergeometric2F1TransformString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_transform("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hypergeometric_reduction":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: hypergeometric_reduction(topic)")
		}
		res, err := polynomial.Hypergeometric2F1ReductionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_reduction("+args[0]+")", res, outputSyntax)

	case "hypergeometric_identity":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: hypergeometric_identity(name[, args...])")
		}
		res, err := polynomial.HypergeometricAndrewsIdentityString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_identity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hypergeometric_identity_match":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: hypergeometric_identity_match([upper...], [lower...], z)")
		}
		res, err := polynomial.HypergeometricIdentityMatchString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_identity_match("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hypergeometric_wz_certificate":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: hypergeometric_wz_certificate(name[, a, b, c, n, k])")
		}
		res, err := polynomial.HypergeometricWZCertificateString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hypergeometric_wz_certificate("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "meijer_g_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: meijer_g_data(m, n, [upper...], [lower...], z)")
		}
		res, err := polynomial.MeijerGDataString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("meijer_g_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "meijer_g_hypergeometric_link":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: meijer_g_hypergeometric_link([upper...], [lower...], z)")
		}
		res, err := polynomial.MeijerGHypergeometricLinkString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("meijer_g_hypergeometric_link("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "q_series_identity":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: q_series_identity(name)")
		}
		res, err := polynomial.QSeriesIdentityString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("q_series_identity("+args[0]+")", res, outputSyntax)

	case "bailey_transform":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: bailey_transform()")
		}
		return handledAssignmentRepl("bailey_transform()", polynomial.BaileyTransformString(), outputSyntax)

	case "bailey_lemma":
		if len(args) != 0 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: bailey_lemma([a, rho1, rho2])")
		}
		res, err := polynomial.BaileyLemmaString(args...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bailey_lemma("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bailey_pair":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: bailey_pair(name)")
		}
		res, err := polynomial.BaileyPairString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bailey_pair("+args[0]+")", res, outputSyntax)

	case "bailey_chain":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: bailey_chain(seed, steps)")
		}
		res, err := polynomial.BaileyChainString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bailey_chain("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rogers_ramanujan":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: rogers_ramanujan(1|2)")
		}
		res, err := polynomial.RogersRamanujanString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rogers_ramanujan("+args[0]+")", res, outputSyntax)

	case "rogers_ramanujan_verify":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: rogers_ramanujan_verify(1|2, order)")
		}
		res, err := polynomial.RogersRamanujanVerifyString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rogers_ramanujan_verify("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "watson_8phi7":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: watson_8phi7()")
		}
		return handledAssignmentRepl("watson_8phi7()", polynomial.Watson8Phi7String(), outputSyntax)

	case "jackson_q_dougall":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: jackson_q_dougall()")
		}
		return handledAssignmentRepl("jackson_q_dougall()", polynomial.JacksonQDougallString(), outputSyntax)

	case "andrews_gordon":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: andrews_gordon(k)")
		}
		res, err := polynomial.AndrewsGordonString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("andrews_gordon("+args[0]+")", res, outputSyntax)

	case "bell_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: bell_number(n)")
		}
		res, err := polynomial.BellNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bell_number("+args[0]+")", res, outputSyntax)

	case "catalan_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: catalan_number(n)")
		}
		res, err := polynomial.CatalanNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("catalan_number("+args[0]+")", res, outputSyntax)

	case "stirling1", "stirling_first":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.Stirling1String(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stirling1_unsigned", "stirling_first_unsigned":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.Stirling1UnsignedString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stirling2", "stirling_second":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, k)", name)
		}
		res, err := polynomial.Stirling2String(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "derangements":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: derangements(n)")
		}
		res, err := polynomial.DerangementsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("derangements("+args[0]+")", res, outputSyntax)

	case "combinatorics_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: combinatorics_data(topic)")
		}
		res, err := polynomial.CombinatoricsDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("combinatorics_data("+args[0]+")", res, outputSyntax)

	case "units_mod":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: units_mod(n)")
		}
		res, err := polynomial.UnitsModString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("units_mod("+args[0]+")", res, outputSyntax)

	case "order_mod":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: order_mod(a, n)")
		}
		res, err := polynomial.OrderModString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("order_mod("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "is_cyclic_unit_group":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_cyclic_unit_group(n)")
		}
		res, err := polynomial.IsCyclicUnitGroupString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_cyclic_unit_group("+args[0]+")", res, outputSyntax)

	case "primitive_roots":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: primitive_roots(n)")
		}
		res, err := polynomial.PrimitiveRootsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("primitive_roots("+args[0]+")", res, outputSyntax)

	case "probability_complement":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: probability_complement(p)")
		}
		res, err := polynomial.ProbabilityComplementString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("probability_complement("+args[0]+")", res, outputSyntax)

	case "probability_union":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: probability_union(PA, PB, PAB)")
		}
		res, err := polynomial.ProbabilityUnionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("probability_union("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "probability_rules_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: probability_rules_data(PA, PB, PAB)")
		}
		res, err := polynomial.ProbabilityRulesDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("probability_rules_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conditional_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: conditional_probability(PAB, PB)")
		}
		res, err := polynomial.ConditionalProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conditional_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "joint_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: joint_probability(PA_given_B, PB)")
		}
		res, err := polynomial.JointProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "bayes_probability":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bayes_probability(PB_given_A, PA, PB)")
		}
		res, err := polynomial.BayesProbabilityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bayes_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bayes_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bayes_data(PB_given_A, PA, PB)")
		}
		res, err := polynomial.BayesDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bayes_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "independent_events":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: independent_events(PA, PB, PAB)")
		}
		res, err := polynomial.IndependentEventsString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("independent_events("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "total_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: total_probability([P(A|B_i)], [P(B_i)])")
		}
		res, err := polynomial.TotalProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("total_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "total_probability_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: total_probability_data([P(A|B_i)], [P(B_i)])")
		}
		res, err := polynomial.TotalProbabilityDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("total_probability_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "joint_discrete_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: joint_discrete_data([x_i], [y_j], [[p_ij]])")
		}
		res, err := polynomial.JointDiscreteDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_discrete_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joint_marginal_x":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: joint_marginal_x([x_i], [y_j], [[p_ij]])")
		}
		res, err := polynomial.JointMarginalXString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_marginal_x("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joint_marginal_y":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: joint_marginal_y([x_i], [y_j], [[p_ij]])")
		}
		res, err := polynomial.JointMarginalYString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_marginal_y("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conditional_y_given_x":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: conditional_y_given_x([x_i], [y_j], [[p_ij]], x)")
		}
		res, err := polynomial.ConditionalYGivenXString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conditional_y_given_x("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conditional_x_given_y":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: conditional_x_given_y([x_i], [y_j], [[p_ij]], y)")
		}
		res, err := polynomial.ConditionalXGivenYString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conditional_x_given_y("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conditional_expectation_y_given_x":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: conditional_expectation_y_given_x([x_i], [y_j], [[p_ij]], x)")
		}
		res, err := polynomial.ConditionalExpectationYGivenXString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conditional_expectation_y_given_x("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conditional_expectation_x_given_y":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: conditional_expectation_x_given_y([x_i], [y_j], [[p_ij]], y)")
		}
		res, err := polynomial.ConditionalExpectationXGivenYString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conditional_expectation_x_given_y("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joint_independent":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: joint_independent([x_i], [y_j], [[p_ij]])")
		}
		res, err := polynomial.JointIndependentString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_independent("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joint_expectation_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: joint_expectation_data([x_i], [y_j], [[p_ij]])")
		}
		res, err := polynomial.JointExpectationDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joint_expectation_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "total_expectation":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: total_expectation([E_i], [P_i])")
		}
		res, err := polynomial.TotalExpectationString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("total_expectation("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "total_expectation_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: total_expectation_data([E_i], [P_i])")
		}
		res, err := polynomial.TotalExpectationDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("total_expectation_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "bivariate_continuous_formulas":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bivariate_continuous_formulas(f_xy, x, y)")
		}
		res, err := polynomial.BivariateContinuousFormulasString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bivariate_continuous_formulas("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "markov_chain_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: markov_chain_data([[p_ij]])")
		}
		res, err := polynomial.MarkovTransitionMatrixDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_chain_data("+args[0]+")", res, outputSyntax)

	case "markov_path_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: markov_path_probability([[p_ij]], [state_path])")
		}
		res, err := polynomial.MarkovPathProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_path_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "markov_n_step_matrix":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: markov_n_step_matrix([[p_ij]], n)")
		}
		res, err := polynomial.MarkovNStepMatrixString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_n_step_matrix("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "markov_n_step_probability":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: markov_n_step_probability([[p_ij]], i, j, n)")
		}
		res, err := polynomial.MarkovNStepProbabilityString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_n_step_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "markov_absolute_distribution":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: markov_absolute_distribution([[p_ij]], [a_i], n)")
		}
		res, err := polynomial.MarkovAbsoluteDistributionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_absolute_distribution("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "markov_stationary_distribution":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: markov_stationary_distribution([[p_ij]])")
		}
		res, err := polynomial.MarkovStationaryDistributionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_stationary_distribution("+args[0]+")", res, outputSyntax)

	case "markov_classify":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: markov_classify([[p_ij]])")
		}
		res, err := polynomial.MarkovClassifyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_classify("+args[0]+")", res, outputSyntax)

	case "markov_limiting_distribution":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: markov_limiting_distribution([[p_ij]])")
		}
		res, err := polynomial.MarkovLimitingDistributionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("markov_limiting_distribution("+args[0]+")", res, outputSyntax)

	case "gambler_ruin_probability":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gambler_ruin_probability(p, j, a)")
		}
		res, err := polynomial.GamblerRuinProbabilityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gambler_ruin_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gambler_win_probability":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gambler_win_probability(p, j, a)")
		}
		res, err := polynomial.GamblerWinProbabilityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gambler_win_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gambler_duration":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gambler_duration(p, j, a)")
		}
		res, err := polynomial.GamblerDurationString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gambler_duration("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "casino_ruin_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: casino_ruin_probability(p, j)")
		}
		res, err := polynomial.CasinoRuinProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("casino_ruin_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "casino_duration":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: casino_duration(p, j)")
		}
		res, err := polynomial.CasinoDurationString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("casino_duration("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "simple_random_walk_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: simple_random_walk_data(p, n)")
		}
		res, err := polynomial.SimpleRandomWalkDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_random_walk_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "simple_random_walk_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: simple_random_walk_pmf(p, n, x)")
		}
		res, err := polynomial.SimpleRandomWalkPMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_random_walk_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_random_walk_return_probability":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: simple_random_walk_return_probability(p)")
		}
		res, err := polynomial.SimpleRandomWalkReturnProbabilityString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_random_walk_return_probability("+args[0]+")", res, outputSyntax)

	case "simple_random_walk_return_probability_n":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: simple_random_walk_return_probability_n(p, n)")
		}
		res, err := polynomial.SimpleRandomWalkReturnProbabilityNString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_random_walk_return_probability_n("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "simple_random_walk_first_return_probability":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: simple_random_walk_first_return_probability(p, n)")
		}
		res, err := polynomial.SimpleRandomWalkFirstReturnProbabilityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_random_walk_first_return_probability("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "reflecting_walk_limiting_distribution":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: reflecting_walk_limiting_distribution(p, a)")
		}
		res, err := polynomial.ReflectingWalkLimitingDistributionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("reflecting_walk_limiting_distribution("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_offspring_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: branching_offspring_data([p_0,p_1,...])")
		}
		res, err := polynomial.BranchingOffspringDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_offspring_data("+args[0]+")", res, outputSyntax)

	case "branching_random_sum_pgf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: branching_random_sum_pgf([p_N], [p_X])")
		}
		res, err := polynomial.BranchingRandomSumPGFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_random_sum_pgf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_generation_pgf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: branching_generation_pgf([p_0,p_1,...], n)")
		}
		res, err := polynomial.BranchingGenerationPGFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_generation_pgf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_generation_distribution":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: branching_generation_distribution([p_0,p_1,...], n)")
		}
		res, err := polynomial.BranchingGenerationDistributionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_generation_distribution("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_generation_moments":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: branching_generation_moments([p_0,p_1,...], n)")
		}
		res, err := polynomial.BranchingGenerationMomentsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_generation_moments("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_extinction":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: branching_extinction([p_0,p_1,...], n)")
		}
		res, err := polynomial.BranchingExtinctionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_extinction("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "branching_eventual_extinction":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: branching_eventual_extinction([p_0,p_1,...])")
		}
		res, err := polynomial.BranchingEventualExtinctionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("branching_eventual_extinction("+args[0]+")", res, outputSyntax)

	case "discrete_uniform_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: discrete_uniform_data(n)")
		}
		res, err := polynomial.DiscreteUniformDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("discrete_uniform_data("+args[0]+")", res, outputSyntax)

	case "bernoulli_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: bernoulli_data(p)")
		}
		res, err := polynomial.BernoulliDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bernoulli_data("+args[0]+")", res, outputSyntax)

	case "binomial_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: binomial_data(n, p)")
		}
		res, err := polynomial.BinomialDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("binomial_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "geometric_g1_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: geometric_g1_data(p)")
		}
		res, err := polynomial.GeometricG1DataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_g1_data("+args[0]+")", res, outputSyntax)

	case "geometric_g0_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: geometric_g0_data(p)")
		}
		res, err := polynomial.GeometricG0DataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_g0_data("+args[0]+")", res, outputSyntax)

	case "negative_binomial_g1_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: negative_binomial_g1_data(k, p)")
		}
		res, err := polynomial.NegativeBinomialG1DataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("negative_binomial_g1_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "negative_binomial_g0_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: negative_binomial_g0_data(r, p)")
		}
		res, err := polynomial.NegativeBinomialG0DataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("negative_binomial_g0_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: poisson_data(mu)")
		}
		res, err := polynomial.PoissonDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_data("+args[0]+")", res, outputSyntax)

	case "poisson_rare_event_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_rare_event_data(n, p)")
		}
		res, err := polynomial.PoissonRareEventDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_rare_event_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "discrete_uniform_pmf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: discrete_uniform_pmf(n, x)")
		}
		res, err := polynomial.DiscreteUniformPMFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("discrete_uniform_pmf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "bernoulli_pmf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: bernoulli_pmf(p, x)")
		}
		res, err := polynomial.BernoulliPMFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bernoulli_pmf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "binomial_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: binomial_pmf(n, p, x)")
		}
		res, err := polynomial.BinomialPMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("binomial_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_g1_pmf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: geometric_g1_pmf(p, x)")
		}
		res, err := polynomial.GeometricG1PMFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_g1_pmf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "geometric_g0_pmf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: geometric_g0_pmf(p, z)")
		}
		res, err := polynomial.GeometricG0PMFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_g0_pmf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "negative_binomial_g1_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: negative_binomial_g1_pmf(k, p, x)")
		}
		res, err := polynomial.NegativeBinomialG1PMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("negative_binomial_g1_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "negative_binomial_g0_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: negative_binomial_g0_pmf(r, p, z)")
		}
		res, err := polynomial.NegativeBinomialG0PMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("negative_binomial_g0_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_pmf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_pmf(mu, z)")
		}
		res, err := polynomial.PoissonPMFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_pmf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pgf_from_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: pgf_from_pmf([x_i], [p_i], s)")
		}
		res, err := polynomial.PGFFromPMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_from_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pgf_coeff":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: pgf_coeff(Pi, s, k)")
		}
		res, err := polynomial.PGFCoeffString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_coeff("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pgf_mean_variance":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pgf_mean_variance(Pi, s)")
		}
		res, err := polynomial.PGFMeanVarianceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_mean_variance("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pgf_sum_independent":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pgf_sum_independent([Pi_i], s)")
		}
		res, err := polynomial.PGFSumIndependentString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_sum_independent("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pgf_scale":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: pgf_scale(Pi, s, k)")
		}
		res, err := polynomial.PGFScaleString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_scale("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pgf_identify":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pgf_identify(Pi, s)")
		}
		res, err := polynomial.PGFIdentifyString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pgf_identify("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "renewal_occurrence_pgf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: renewal_occurrence_pgf([values], [probabilities], s)")
		}
		res, err := polynomial.RenewalOccurrencePGFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_occurrence_pgf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_occurrence_probability":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: renewal_occurrence_probability([values], [probabilities], n)")
		}
		res, err := polynomial.RenewalOccurrenceProbabilityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_occurrence_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_limit":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: renewal_limit([values], [probabilities])")
		}
		res, err := polynomial.RenewalLimitString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_limit("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "renewal_rth_waiting_pgf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: renewal_rth_waiting_pgf([values], [probabilities], r, s)")
		}
		res, err := polynomial.RenewalRthWaitingPGFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_rth_waiting_pgf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_rth_waiting_pmf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: renewal_rth_waiting_pmf([values], [probabilities], r, n)")
		}
		res, err := polynomial.RenewalRthWaitingPMFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_rth_waiting_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_count_at_least":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: renewal_count_at_least([values], [probabilities], r, n)")
		}
		res, err := polynomial.RenewalCountAtLeastString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_count_at_least("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_count_exact":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: renewal_count_exact([values], [probabilities], x, n)")
		}
		res, err := polynomial.RenewalCountExactString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_count_exact("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hardy_weinberg_two_allele":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: hardy_weinberg_two_allele(AA, Aa, aa)")
		}
		res, err := polynomial.HardyWeinbergTwoAlleleString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hardy_weinberg_two_allele("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hardy_weinberg_three_allele":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: hardy_weinberg_three_allele(A1A1, A1A2, A1A3, A2A2, A2A3, A3A3)")
		}
		res, err := polynomial.HardyWeinbergThreeAlleleString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hardy_weinberg_three_allele("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hardy_weinberg_unequal_sex":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: hardy_weinberg_unequal_sex(male_AA, male_Aa, male_aa, female_AA, female_Aa, female_aa)")
		}
		res, err := polynomial.HardyWeinbergUnequalSexString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hardy_weinberg_unequal_sex("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sex_linked_generation":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: sex_linked_generation(female_CC, female_Cc, female_cc, male_C, generation)")
		}
		res, err := polynomial.SexLinkedGenerationString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sex_linked_generation("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "self_fertilization_generation":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: self_fertilization_generation(n)")
		}
		res, err := polynomial.SelfFertilizationGenerationString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("self_fertilization_generation("+args[0]+")", res, outputSyntax)

	case "mendelian_single_cross":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: mendelian_single_cross(parent1, parent2, dominance)")
		}
		res, err := polynomial.MendelianSingleCrossString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mendelian_single_cross("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mendelian_distribution_cross":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: mendelian_distribution_cross([parent1_genotypes], [parent1_probabilities], [parent2_genotypes], [parent2_probabilities], dominance)")
		}
		res, err := polynomial.MendelianDistributionCrossString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mendelian_distribution_cross("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mendelian_sibling_joint":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: mendelian_sibling_joint([latent_parent_genotypes], [probabilities], fixed_parent, child1, child2)")
		}
		res, err := polynomial.MendelianSiblingJointString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mendelian_sibling_joint("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mendelian_conditioned_sibling":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: mendelian_conditioned_sibling([latent_parent_genotypes], [probabilities], fixed_parent, observed_child, target_child)")
		}
		res, err := polynomial.MendelianConditionedSiblingString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mendelian_conditioned_sibling("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mendelian_independent_assortment":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: mendelian_independent_assortment(parent1, parent2, dominant_alleles)")
		}
		res, err := polynomial.MendelianIndependentAssortmentString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mendelian_independent_assortment("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linkage_gametes":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: linkage_gametes(parental1, parental2, r)")
		}
		res, err := polynomial.LinkageGametesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linkage_gametes("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linkage_backcross_expected":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: linkage_backcross_expected(parental1, parental2, r, total)")
		}
		res, err := polynomial.LinkageBackcrossExpectedString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linkage_backcross_expected("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linkage_recombinant_fraction":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: linkage_recombinant_fraction(parental1, parental2, [phenotypes], [counts])")
		}
		res, err := polynomial.LinkageRecombinantFractionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linkage_recombinant_fraction("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linkage_backcross_compare":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: linkage_backcross_compare(parental1, parental2, [phenotypes], [counts])")
		}
		res, err := polynomial.LinkageBackcrossCompareString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linkage_backcross_compare("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sex_linked_cross":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: sex_linked_cross(father_X_allele, mother_genotype)")
		}
		res, err := polynomial.SexLinkedCrossString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sex_linked_cross("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sex_linked_conditioned_child":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: sex_linked_conditioned_child([mother_genotypes], [probabilities], father_X_allele, observed_sex, observed_genotype, target_sex, target_genotype)")
		}
		res, err := polynomial.SexLinkedConditionedChildString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sex_linked_conditioned_child("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_epidemic_rate":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: simple_epidemic_rate(beta, total_size, y)")
		}
		res, err := polynomial.SimpleEpidemicRateString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_epidemic_rate("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_epidemic_waiting_moments":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: simple_epidemic_waiting_moments(beta, total_size, initial_infectives, new_infections)")
		}
		res, err := polynomial.SimpleEpidemicWaitingMomentsString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_epidemic_waiting_moments("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_epidemic_duration":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: simple_epidemic_duration(beta, total_size, initial_infectives)")
		}
		res, err := polynomial.SimpleEpidemicDurationString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_epidemic_duration("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_epidemic_deterministic":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: simple_epidemic_deterministic(beta, total_size, initial_infectives, variable)")
		}
		res, err := polynomial.SimpleEpidemicDeterministicString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_epidemic_deterministic("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_epidemic_state_pmf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: simple_epidemic_state_pmf(beta, total_size, initial_infectives, variable)")
		}
		res, err := polynomial.SimpleEpidemicStatePMFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_epidemic_state_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_parameter":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: general_epidemic_parameter(beta, gamma, total_size)")
		}
		res, err := polynomial.GeneralEpidemicParameterString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_parameter("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_deterministic":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: general_epidemic_deterministic(beta, gamma, total_size, x0, y0, iterations)")
		}
		res, err := polynomial.GeneralEpidemicDeterministicString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_deterministic("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_transition":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: general_epidemic_transition(rho, x, y)")
		}
		res, err := polynomial.GeneralEpidemicTransitionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_transition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_path_probability":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: general_epidemic_path_probability(rho, x0, y0, path)")
		}
		res, err := polynomial.GeneralEpidemicPathProbabilityString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_path_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_survivor_distribution":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: general_epidemic_survivor_distribution(rho, x0, y0)")
		}
		res, err := polynomial.GeneralEpidemicSurvivorDistributionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_survivor_distribution("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "general_epidemic_outbreak_approx":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: general_epidemic_outbreak_approx(rho, x0, y0)")
		}
		res, err := polynomial.GeneralEpidemicOutbreakApproxString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("general_epidemic_outbreak_approx("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "continuous_uniform_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: continuous_uniform_data(a, b)")
		}
		res, err := polynomial.ContinuousUniformDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("continuous_uniform_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "continuous_uniform_quantile":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: continuous_uniform_quantile(a, b, u)")
		}
		res, err := polynomial.ContinuousUniformQuantileString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("continuous_uniform_quantile("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "exponential_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: exponential_data(lambda)")
		}
		res, err := polynomial.ExponentialDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exponential_data("+args[0]+")", res, outputSyntax)

	case "exponential_quantile":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: exponential_quantile(lambda, u)")
		}
		res, err := polynomial.ExponentialQuantileString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exponential_quantile("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "gamma_integer_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gamma_integer_data(n, lambda)")
		}
		res, err := polynomial.GammaIntegerDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gamma_integer_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "normal_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: normal_data(mu, sigma)")
		}
		res, err := polynomial.NormalDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("normal_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "standard_normal_data":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: standard_normal_data()")
		}
		res := polynomial.StandardNormalDataString()
		return handledAssignmentRepl("standard_normal_data()", res, outputSyntax)

	case "brownian_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: brownian_data(sigma2)")
		}
		res, err := polynomial.BrownianDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_data("+args[0]+")", res, outputSyntax)

	case "brownian_path":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: brownian_path(sigma2, delta, [z_i][, x0])")
		}
		res, err := polynomial.BrownianPathString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_path("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_interval_probability":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: brownian_interval_probability(sigma2, t, lower, upper)")
		}
		res, err := polynomial.BrownianIntervalProbabilityString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_markov_interval_probability":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: brownian_markov_interval_probability(sigma2, t1, x1, t2, lower, upper)")
		}
		res, err := polynomial.BrownianMarkovIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_markov_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_bridge_data":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: brownian_bridge_data(sigma2, t1, x1, t2, x2, t)")
		}
		res, err := polynomial.BrownianBridgeDataString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_bridge_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_bridge_interval_probability":
		if len(args) != 8 {
			return "", true, fmt.Errorf("usage: brownian_bridge_interval_probability(sigma2, t1, x1, t2, x2, t, lower, upper)")
		}
		res, err := polynomial.BrownianBridgeIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_bridge_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_hitting_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: brownian_hitting_data(sigma2, a)")
		}
		res, err := polynomial.BrownianHittingDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_hitting_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "brownian_hitting_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: brownian_hitting_cdf(sigma2, a, t)")
		}
		res, err := polynomial.BrownianHittingCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_hitting_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_hitting_survival":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: brownian_hitting_survival(sigma2, a, t)")
		}
		res, err := polynomial.BrownianHittingSurvivalString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_hitting_survival("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_hitting_pdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: brownian_hitting_pdf(sigma2, a, t)")
		}
		res, err := polynomial.BrownianHittingPDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_hitting_pdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "brownian_maximum_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: brownian_maximum_data(sigma2, t)")
		}
		res, err := polynomial.BrownianMaximumDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_maximum_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "brownian_maximum_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: brownian_maximum_cdf(sigma2, t, x)")
		}
		res, err := polynomial.BrownianMaximumCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("brownian_maximum_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "drifted_brownian_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: drifted_brownian_data(mu, sigma2)")
		}
		res, err := polynomial.DriftedBrownianDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("drifted_brownian_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "drifted_brownian_path":
		if len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: drifted_brownian_path(mu, sigma2, delta, [z_i][, d0])")
		}
		res, err := polynomial.DriftedBrownianPathString(args[0], args[1], args[2], args[3], args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("drifted_brownian_path("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "drifted_brownian_interval_probability":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: drifted_brownian_interval_probability(mu, sigma2, t, lower, upper)")
		}
		res, err := polynomial.DriftedBrownianIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("drifted_brownian_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "drifted_brownian_markov_interval_probability":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: drifted_brownian_markov_interval_probability(mu, sigma2, t1, d1, t2, lower, upper)")
		}
		res, err := polynomial.DriftedBrownianMarkovIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("drifted_brownian_markov_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "drifted_brownian_bridge_interval_probability":
		if len(args) != 9 {
			return "", true, fmt.Errorf("usage: drifted_brownian_bridge_interval_probability(mu, sigma2, t1, d1, t2, d2, t, lower, upper)")
		}
		res, err := polynomial.DriftedBrownianBridgeIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("drifted_brownian_bridge_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: geometric_brownian_data(sigma2)")
		}
		res, err := polynomial.GeometricBrownianDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_data("+args[0]+")", res, outputSyntax)

	case "geometric_brownian_path":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: geometric_brownian_path(sigma2, delta, initial, [z_i])")
		}
		res, err := polynomial.GeometricBrownianPathString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_path("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_interval_probability":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: geometric_brownian_interval_probability(sigma2, t, lower, upper)")
		}
		res, err := polynomial.GeometricBrownianIntervalProbabilityString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_markov_interval_probability":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: geometric_brownian_markov_interval_probability(sigma2, t1, z1, t2, lower, upper)")
		}
		res, err := polynomial.GeometricBrownianMarkovIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_markov_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_bridge_interval_probability":
		if len(args) != 8 {
			return "", true, fmt.Errorf("usage: geometric_brownian_bridge_interval_probability(sigma2, t1, z1, t2, z2, t, lower, upper)")
		}
		res, err := polynomial.GeometricBrownianBridgeIntervalProbabilityString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_bridge_interval_probability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_hitting_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: geometric_brownian_hitting_cdf(sigma2, level, t)")
		}
		res, err := polynomial.GeometricBrownianHittingCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_hitting_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "geometric_brownian_hitting_survival":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: geometric_brownian_hitting_survival(sigma2, level, t)")
		}
		res, err := polynomial.GeometricBrownianHittingSurvivalString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("geometric_brownian_hitting_survival("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "diffusion_process_data", "is_diffusion_process":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: diffusion_process_data(process)")
		}
		res, err := polynomial.DiffusionProcessDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "stopping_time_data", "is_stopping_time":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: stopping_time_data(time, process)")
		}
		res, err := polynomial.StoppingTimeDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "strong_markov_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: strong_markov_data(process, time)")
		}
		res, err := polynomial.StrongMarkovDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("strong_markov_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "chi_square_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: chi_square_data(nu)")
		}
		res, err := polynomial.ChiSquareDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("chi_square_data("+args[0]+")", res, outputSyntax)

	case "clt_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: clt_data(n, mu, variance)")
		}
		res, err := polynomial.CLTDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("clt_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "exponential_memoryless_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: exponential_memoryless_data(lambda, s, t)")
		}
		res, err := polynomial.ExponentialMemorylessDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exponential_memoryless_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "exponential_minimum_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: exponential_minimum_data([lambda_i])")
		}
		res, err := polynomial.ExponentialMinimumDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exponential_minimum_data("+args[0]+")", res, outputSyntax)

	case "probability_integral_transform":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: probability_integral_transform(F, x, u)")
		}
		res, err := polynomial.ProbabilityIntegralTransformString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("probability_integral_transform("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "normal_simulation_transform":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: normal_simulation_transform(mu, sigma, z)")
		}
		res, err := polynomial.NormalSimulationTransformString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("normal_simulation_transform("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "exponential_table_transform":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: exponential_table_transform(lambda, y)")
		}
		res, err := polynomial.ExponentialTableTransformString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("exponential_table_transform("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "discrete_inverse_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: discrete_inverse_cdf([x_i], [p_i], u)")
		}
		res, err := polynomial.DiscreteInverseCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("discrete_inverse_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "binomial_inverse_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: binomial_inverse_cdf(n, p, u)")
		}
		res, err := polynomial.BinomialInverseCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("binomial_inverse_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "survival_from_pdf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: survival_from_pdf(f(x), x)")
		}
		res, err := polynomial.SurvivalFromPDFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("survival_from_pdf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "life_expectancy_from_survival":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: life_expectancy_from_survival(Q(x), x[, upper])")
		}
		res, err := polynomial.LifeExpectancyFromSurvivalString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("life_expectancy_from_survival("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mortality_from_survival":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mortality_from_survival(Q(x), x)")
		}
		res, err := polynomial.MortalityFromSurvivalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mortality_from_survival("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "survival_from_mortality":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: survival_from_mortality(h(x), x)")
		}
		res, err := polynomial.SurvivalFromMortalityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("survival_from_mortality("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pdf_from_survival":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pdf_from_survival(Q(t), t)")
		}
		res, err := polynomial.PDFFromSurvivalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pdf_from_survival("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pdf_from_hazard":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pdf_from_hazard(h(t), t)")
		}
		res, err := polynomial.PDFFromHazardString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pdf_from_hazard("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "remaining_lifetime_survival":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: remaining_lifetime_survival(Q(t), t, age, future)")
		}
		res, err := polynomial.RemainingLifetimeSurvivalString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("remaining_lifetime_survival("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lifetime_aging_criterion":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: lifetime_aging_criterion(Q(t), t, z, u)")
		}
		res, err := polynomial.LifetimeAgingCriterionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lifetime_aging_criterion("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lifetime_exponential_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: lifetime_exponential_data(lambda)")
		}
		res, err := polynomial.LifetimeExponentialDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lifetime_exponential_data("+args[0]+")", res, outputSyntax)

	case "lifetime_gamma2_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: lifetime_gamma2_data(lambda)")
		}
		res, err := polynomial.LifetimeGamma2DataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lifetime_gamma2_data("+args[0]+")", res, outputSyntax)

	case "lifetime_uniform_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: lifetime_uniform_data(a)")
		}
		res, err := polynomial.LifetimeUniformDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lifetime_uniform_data("+args[0]+")", res, outputSyntax)

	case "lifetime_pareto_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: lifetime_pareto_data(beta, c)")
		}
		res, err := polynomial.LifetimeParetoDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lifetime_pareto_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "survival_with_extra_poisson_hazard":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: survival_with_extra_poisson_hazard(Q0(t), lambda, t)")
		}
		res, err := polynomial.SurvivalWithExtraPoissonHazardString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("survival_with_extra_poisson_hazard("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_length_biased_discrete":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: renewal_length_biased_discrete([values], [probabilities])")
		}
		res, err := polynomial.RenewalLengthBiasedDiscreteString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_length_biased_discrete("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "renewal_total_lifetime_density":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: renewal_total_lifetime_density(g(t), t, mu)")
		}
		res, err := polynomial.RenewalTotalLifetimeDensityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_total_lifetime_density("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "renewal_residual_lifetime_density":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: renewal_residual_lifetime_density(Q(t), t, mu)")
		}
		res, err := polynomial.RenewalResidualLifetimeDensityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_residual_lifetime_density("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "equilibrium_first_renewal_density":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: equilibrium_first_renewal_density(Q(t), t, mu)")
		}
		res, err := polynomial.EquilibriumFirstRenewalDensityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("equilibrium_first_renewal_density("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "equilibrium_renewal_function":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: equilibrium_renewal_function(mu, t)")
		}
		res, err := polynomial.EquilibriumRenewalFunctionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("equilibrium_renewal_function("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "renewal_total_residual_means":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: renewal_total_residual_means(mu, variance)")
		}
		res, err := polynomial.RenewalTotalResidualMeansString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("renewal_total_residual_means("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "life_table_expectation":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: life_table_expectation([ages], [l_i], scale)")
		}
		res, err := polynomial.LifeTableExpectationString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("life_table_expectation("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "life_table_interval_mortality":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: life_table_interval_mortality([ages], [l_i])")
		}
		res, err := polynomial.LifeTableIntervalMortalityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("life_table_interval_mortality("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "stationary_age_density":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: stationary_age_density(Q(x), x[, e0])")
		}
		res, err := polynomial.StationaryAgeDensityString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stationary_age_density("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stable_age_density":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: stable_age_density(Q(x), x, theta)")
		}
		res, err := polynomial.StableAgeDensityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stable_age_density("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "population_pyramid_bins":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: population_pyramid_bins(g(x), x, [bounds])")
		}
		res, err := polynomial.PopulationPyramidBinsString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("population_pyramid_bins("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spatial_dispersion_statistic":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: spatial_dispersion_statistic([x_i])")
		}
		res, err := polynomial.SpatialDispersionStatisticString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_dispersion_statistic("+args[0]+")", res, outputSyntax)

	case "spatial_dispersion_test":
		if len(args) != 1 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: spatial_dispersion_test([x_i][, lower, upper])")
		}
		res, err := polynomial.SpatialDispersionTestString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_dispersion_test("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hopkins_statistic":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: hopkins_statistic([R_i], [S_i])")
		}
		res, err := polynomial.HopkinsStatisticString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hopkins_statistic("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "hopkins_test":
		if len(args) != 2 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: hopkins_test([R_i], [S_i][, lower, upper])")
		}
		res, err := polynomial.HopkinsTestString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hopkins_test("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spatial_poisson_count_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: spatial_poisson_count_data(lambda, area)")
		}
		res, err := polynomial.SpatialPoissonCountDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_poisson_count_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "spatial_poisson_count_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: spatial_poisson_count_pmf(lambda, area, n)")
		}
		res, err := polynomial.SpatialPoissonCountPMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_poisson_count_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spatial_poisson_count_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: spatial_poisson_count_cdf(lambda, area, n)")
		}
		res, err := polynomial.SpatialPoissonCountCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_poisson_count_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spatial_poisson_count_at_least":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: spatial_poisson_count_at_least(lambda, area, n)")
		}
		res, err := polynomial.SpatialPoissonCountAtLeastString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_poisson_count_at_least("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spatial_rectangle_points":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: spatial_rectangle_points(width, height, [u_x_i], [u_y_i])")
		}
		res, err := polynomial.SpatialRectanglePointsString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spatial_rectangle_points("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rayleigh_nearest_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: rayleigh_nearest_data(lambda)")
		}
		res, err := polynomial.RayleighNearestDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_nearest_data("+args[0]+")", res, outputSyntax)

	case "rayleigh_nearest_cdf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: rayleigh_nearest_cdf(lambda, x)")
		}
		res, err := polynomial.RayleighNearestCDFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_nearest_cdf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "rayleigh_nearest_survival":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: rayleigh_nearest_survival(lambda, x)")
		}
		res, err := polynomial.RayleighNearestSurvivalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_nearest_survival("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "rayleigh_nearest_between":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: rayleigh_nearest_between(lambda, lower, upper)")
		}
		res, err := polynomial.RayleighNearestBetweenString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_nearest_between("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nearest_neighbor_1d_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: nearest_neighbor_1d_data(lambda)")
		}
		res, err := polynomial.NearestNeighbor1DDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nearest_neighbor_1d_data("+args[0]+")", res, outputSyntax)

	case "nearest_neighbor_3d_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: nearest_neighbor_3d_data(lambda)")
		}
		res, err := polynomial.NearestNeighbor3DDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nearest_neighbor_3d_data("+args[0]+")", res, outputSyntax)

	case "event_size_moments":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: event_size_moments([y_i], [p_i])")
		}
		res, err := polynomial.EventSizeMomentsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("event_size_moments("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "compound_poisson_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: compound_poisson_data(lambda, t, mu, variance)")
		}
		res, err := polynomial.CompoundPoissonDataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "compound_poisson_from_table":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: compound_poisson_from_table(lambda, t, [y_i], [p_i])")
		}
		res, err := polynomial.CompoundPoissonFromTableString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_from_table("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "compound_poisson_index":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: compound_poisson_index(mu, variance)")
		}
		res, err := polynomial.CompoundPoissonIndexString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_index("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "point_process_dispersion":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: point_process_dispersion(mean, variance)")
		}
		res, err := polynomial.PointProcessDispersionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("point_process_dispersion("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "compound_poisson_geometric_g1_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: compound_poisson_geometric_g1_data(lambda, t, p)")
		}
		res, err := polynomial.CompoundPoissonGeometricG1DataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_geometric_g1_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "compound_poisson_geometric_g0_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: compound_poisson_geometric_g0_data(lambda, t, alpha)")
		}
		res, err := polynomial.CompoundPoissonGeometricG0DataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_geometric_g0_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "compound_poisson_bernoulli_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: compound_poisson_bernoulli_data(lambda, t, p)")
		}
		res, err := polynomial.CompoundPoissonBernoulliDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_bernoulli_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "compound_poisson_poisson_size_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: compound_poisson_poisson_size_data(lambda, t, mu)")
		}
		res, err := polynomial.CompoundPoissonPoissonSizeDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("compound_poisson_poisson_size_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_process_count_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_process_count_data(lambda, t)")
		}
		res, err := polynomial.PoissonProcessCountDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_count_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_process_interval_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: poisson_process_interval_data(lambda, lower, upper)")
		}
		res, err := polynomial.PoissonProcessIntervalDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_interval_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_process_count_pmf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: poisson_process_count_pmf(lambda, t, n)")
		}
		res, err := polynomial.PoissonProcessCountPMFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_count_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_process_count_cdf":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: poisson_process_count_cdf(lambda, t, n)")
		}
		res, err := polynomial.PoissonProcessCountCDFString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_count_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_process_count_at_least":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: poisson_process_count_at_least(lambda, t, n)")
		}
		res, err := polynomial.PoissonProcessCountAtLeastString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_count_at_least("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_process_interval_pmf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: poisson_process_interval_pmf(lambda, lower, upper, n)")
		}
		res, err := polynomial.PoissonProcessIntervalPMFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_process_interval_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_waiting_time_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: poisson_waiting_time_data(lambda)")
		}
		res, err := polynomial.PoissonWaitingTimeDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_waiting_time_data("+args[0]+")", res, outputSyntax)

	case "poisson_waiting_survival":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_waiting_survival(lambda, t)")
		}
		res, err := polynomial.PoissonWaitingSurvivalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_waiting_survival("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_waiting_cdf":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_waiting_cdf(lambda, t)")
		}
		res, err := polynomial.PoissonWaitingCDFString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_waiting_cdf("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_nth_arrival_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_nth_arrival_data(lambda, n)")
		}
		res, err := polynomial.PoissonNthArrivalDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_nth_arrival_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_simulation_scale":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: poisson_simulation_scale(lambda, [e_i])")
		}
		res, err := polynomial.PoissonSimulationScaleString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_simulation_scale("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "poisson_rate_from_mean_interval":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: poisson_rate_from_mean_interval(mean)")
		}
		res, err := polynomial.PoissonRateFromMeanIntervalString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_rate_from_mean_interval("+args[0]+")", res, outputSyntax)

	case "poisson_mean_interval":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: poisson_mean_interval(lambda)")
		}
		res, err := polynomial.PoissonMeanIntervalString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_mean_interval("+args[0]+")", res, outputSyntax)

	case "multivariate_poisson_split":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: multivariate_poisson_split(lambda, [p_i])")
		}
		res, err := polynomial.MultivariatePoissonSplitString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("multivariate_poisson_split("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "multivariate_poisson_superpose":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: multivariate_poisson_superpose([lambda_i])")
		}
		res, err := polynomial.MultivariatePoissonSuperposeString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("multivariate_poisson_superpose("+args[0]+")", res, outputSyntax)

	case "multivariate_poisson_type_probabilities":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: multivariate_poisson_type_probabilities([lambda_i])")
		}
		res, err := polynomial.MultivariatePoissonTypeProbabilitiesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("multivariate_poisson_type_probabilities("+args[0]+")", res, outputSyntax)

	case "multivariate_poisson_type_pmf":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: multivariate_poisson_type_pmf(lambda, [p_i], i, t, n)")
		}
		res, err := polynomial.MultivariatePoissonTypePMFString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("multivariate_poisson_type_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "multivariate_poisson_joint_pmf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: multivariate_poisson_joint_pmf(lambda, [p_i], t, [n_i])")
		}
		res, err := polynomial.MultivariatePoissonJointPMFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("multivariate_poisson_joint_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_intensity":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: nhpp_intensity(lambda(t), t, upper)")
		}
		res, err := polynomial.NHPPIntensityString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_intensity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_interval_intensity":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_interval_intensity(lambda(t), t, lower, upper)")
		}
		res, err := polynomial.NHPPIntervalIntensityString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_interval_intensity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_count_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: nhpp_count_data(lambda(t), t, upper)")
		}
		res, err := polynomial.NHPPCountDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_count_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_interval_count_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_interval_count_data(lambda(t), t, lower, upper)")
		}
		res, err := polynomial.NHPPIntervalCountDataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_interval_count_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_count_pmf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_count_pmf(lambda(t), t, upper, n)")
		}
		res, err := polynomial.NHPPCountPMFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_count_pmf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_count_cdf":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_count_cdf(lambda(t), t, upper, n)")
		}
		res, err := polynomial.NHPPCountCDFString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_count_cdf("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_first_event_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: nhpp_first_event_data(lambda(t), t, time)")
		}
		res, err := polynomial.NHPPFirstEventDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_first_event_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_next_event_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_next_event_data(lambda(t), t, after, time)")
		}
		res, err := polynomial.NHPPNextEventDataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_next_event_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nhpp_simulation_recurrence":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nhpp_simulation_recurrence(mu(w), w, previous, u)")
		}
		res, err := polynomial.NHPPSimulationRecurrenceString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nhpp_simulation_recurrence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fraction_to_decimal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: fraction_to_decimal(a, b)")
		}
		res, err := polynomial.FractionToDecimalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fraction_to_decimal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "decimal_period", "repetend_length":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(a, b)", name)
		}
		res, err := polynomial.DecimalPeriodString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "decimal_to_fraction":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: decimal_to_fraction(d)")
		}
		res, err := polynomial.DecimalToFractionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("decimal_to_fraction("+args[0]+")", res, outputSyntax)

	case "constructible_ngon", "is_constructible_polygon":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(n)", name)
		}
		res, err := polynomial.ConstructibleNgonString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "constructible_polygon_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: constructible_polygon_data(n)")
		}
		res, err := polynomial.ConstructiblePolygonDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("constructible_polygon_data("+args[0]+")", res, outputSyntax)

	case "is_constructible_number", "constructibility_degree_data", "constructibility_obstruction":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(expr[, base_field])", name)
		}
		var res string
		var err error
		switch name {
		case "is_constructible_number":
			res, err = polynomial.IsConstructibleNumberString(args[0], args[1:]...)
		case "constructibility_degree_data":
			res, err = polynomial.ConstructibilityDegreeDataString(args[0], args[1:]...)
		case "constructibility_obstruction":
			res, err = polynomial.ConstructibilityObstructionString(args[0], args[1:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "classical_construction_impossible", "is_constructible_angle":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(arg)", name)
		}
		var res string
		var err error
		if name == "classical_construction_impossible" {
			res, err = polynomial.ClassicalConstructionImpossibleString(args[0])
		} else {
			res, err = polynomial.IsConstructibleAngleString(args[0])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "is_constructible_point":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_constructible_point(point[, base_field])")
		}
		res, err := polynomial.IsConstructiblePointString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_constructible_point("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "field_generated_by":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: field_generated_by(base_field, generators)")
		}
		res, err := polynomial.FieldGeneratedByString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("field_generated_by("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "polynomial_for_element", "algebraic_element_data", "generated_field_basis":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(expr[, base_field])", name)
		}
		var res string
		var err error
		switch name {
		case "polynomial_for_element":
			res, err = polynomial.PolynomialForElementString(args[0], args[1:]...)
		case "algebraic_element_data":
			res, err = polynomial.AlgebraicElementDataString(args[0], args[1:]...)
		case "generated_field_basis":
			res, err = polynomial.GeneratedFieldBasisString(args[0], args[1:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_integral_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: elliptic_integral_data(kind)")
		}
		res, err := polynomial.EllipticIntegralDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_integral_data("+args[0]+")", res, outputSyntax)

	case "carlson_integral_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: carlson_integral_data(kind)")
		}
		res, err := polynomial.CarlsonIntegralDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("carlson_integral_data("+args[0]+")", res, outputSyntax)

	case "theta_function_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: theta_function_data(1|2|3|4|all)")
		}
		res, err := polynomial.ThetaFunctionDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("theta_function_data("+args[0]+")", res, outputSyntax)

	case "jacobi_elliptic_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: jacobi_elliptic_data(sn|cn|dn|all)")
		}
		res, err := polynomial.JacobiEllipticDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_elliptic_data("+args[0]+")", res, outputSyntax)

	case "jacobi_elliptic_identity":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: jacobi_elliptic_identity(name)")
		}
		res, err := polynomial.JacobiEllipticIdentityString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_elliptic_identity("+args[0]+")", res, outputSyntax)

	case "weierstrass_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: weierstrass_data(p|zeta|sigma|all)")
		}
		res, err := polynomial.WeierstrassDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("weierstrass_data("+args[0]+")", res, outputSyntax)

	case "weierstrass_invariants":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: weierstrass_invariants(g2, g3)")
		}
		res, err := polynomial.WeierstrassInvariantsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("weierstrass_invariants("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "modular_function_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: modular_function_data(lambda|j|eta|all)")
		}
		res, err := polynomial.ModularFunctionDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("modular_function_data("+args[0]+")", res, outputSyntax)

	case "elliptic_curve_weierstrass_link":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: elliptic_curve_weierstrass_link(a, b)")
		}
		res, err := polynomial.EllipticCurveWeierstrassLinkString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_curve_weierstrass_link("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_curve":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: elliptic_curve(a, b[, field])")
		}
		res, err := polynomial.EllipticCurveString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_curve("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_add":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: elliptic_add(a, b, P, Q, p)")
		}
		res, err := polynomial.EllipticAddString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_add("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_double":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: elliptic_double(a, b, P, p)")
		}
		res, err := polynomial.EllipticDoubleString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_double("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_neg":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: elliptic_neg(P, p)")
		}
		res, err := polynomial.EllipticNegString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_neg("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_mul":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: elliptic_mul(a, b, n, P, p)")
		}
		res, err := polynomial.EllipticMulString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_mul("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_points", "elliptic_group_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(a, b, p)", name)
		}
		var res string
		var err error
		if name == "elliptic_points" {
			res, err = polynomial.EllipticPointsString(args[0], args[1], args[2])
		} else {
			res, err = polynomial.EllipticGroupDataString(args[0], args[1], args[2])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_tangent_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: elliptic_tangent_data(a, b, P, p)")
		}
		res, err := polynomial.EllipticTangentDataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_tangent_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ecc_public_key", "ecc_shared_secret":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: %s(a, b, base_or_secret, secret_or_public, p)", name)
		}
		var res string
		var err error
		if name == "ecc_public_key" {
			res, err = polynomial.ECCPublicKeyString(args[0], args[1], args[2], args[3], args[4])
		} else {
			res, err = polynomial.ECCSharedSecretString(args[0], args[1], args[2], args[3], args[4])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ecc_elgamal_encrypt":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: ecc_elgamal_encrypt(a, b, G, Y, M, k, p)")
		}
		res, err := polynomial.ECCElGamalEncryptString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ecc_elgamal_encrypt("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ecc_elgamal_decrypt":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: ecc_elgamal_decrypt(a, b, secret, ciphertext, p)")
		}
		res, err := polynomial.ECCElGamalDecryptString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ecc_elgamal_decrypt("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "menezes_vanstone_encrypt":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: menezes_vanstone_encrypt(a, b, G, Y, pair, k, p)")
		}
		res, err := polynomial.MenezesVanstoneEncryptString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("menezes_vanstone_encrypt("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "menezes_vanstone_decrypt":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: menezes_vanstone_decrypt(a, b, secret, ciphertext, p)")
		}
		res, err := polynomial.MenezesVanstoneDecryptString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("menezes_vanstone_decrypt("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_discrete_log_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: elliptic_discrete_log_data(a, b, P, Q, p)")
		}
		res, err := polynomial.EllipticDiscreteLogDataString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_discrete_log_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_find_point":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: elliptic_find_point(a, b, p[, seed])")
		}
		res, err := polynomial.EllipticFindPointString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_find_point("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_encode_integer":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: elliptic_encode_integer(a, b, n, window, p)")
		}
		res, err := polynomial.EllipticEncodeIntegerString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_encode_integer("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_decode_integer":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: elliptic_decode_integer(P, window)")
		}
		res, err := polynomial.EllipticDecodeIntegerString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_decode_integer("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "elliptic_quadratic_residue_scan":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: elliptic_quadratic_residue_scan(a, b, x0, steps, p)")
		}
		res, err := polynomial.EllipticQuadraticResidueScanString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("elliptic_quadratic_residue_scan("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "isprime":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: isprime(n)")
		}
		res, err := polynomial.IsPrimeString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("isprime("+args[0]+")", res, outputSyntax)

	case "factorint":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: factorint(n)")
		}
		res, err := polynomial.FactorIntString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("factorint("+args[0]+")", res, outputSyntax)

	case "tau", "divisor_count":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(n)", name)
		}
		res, err := polynomial.TauString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "sigma", "divisor_sum":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(n)", name)
		}
		res, err := polynomial.SigmaString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "divisors":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: divisors(n)")
		}
		res, err := polynomial.DivisorsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("divisors("+args[0]+")", res, outputSyntax)

	case "divisor_structure":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: divisor_structure(n)")
		}
		res, err := polynomial.DivisorStructureString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("divisor_structure("+args[0]+")", res, outputSyntax)

	case "is_perfect":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_perfect(n)")
		}
		res, err := polynomial.IsPerfectString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_perfect("+args[0]+")", res, outputSyntax)

	case "perfect_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: perfect_number(k)")
		}
		res, err := polynomial.PerfectNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("perfect_number("+args[0]+")", res, outputSyntax)

	case "mersenne":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: mersenne(n)")
		}
		res, err := polynomial.MersenneString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mersenne("+args[0]+")", res, outputSyntax)

	case "fermat_number":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: fermat_number(n)")
		}
		res, err := polynomial.FermatNumberString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fermat_number("+args[0]+")", res, outputSyntax)

	case "perfect_number_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: perfect_number_data(n)")
		}
		res, err := polynomial.PerfectNumberDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("perfect_number_data("+args[0]+")", res, outputSyntax)

	case "polygonal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: polygonal(k, n)")
		}
		res, err := polynomial.PolygonalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("polygonal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pyramidal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: pyramidal(k, n)")
		}
		res, err := polynomial.PyramidalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pyramidal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "is_triangular":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_triangular(n)")
		}
		res, err := polynomial.IsTriangularString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_triangular("+args[0]+")", res, outputSyntax)

	case "is_polygonal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_polygonal(k, n)")
		}
		res, err := polynomial.IsPolygonalString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_polygonal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "primes_upto", "sieve":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(n)", name)
		}
		res, err := polynomial.PrimesUptoString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "primes_in_range":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: primes_in_range(a, b)")
		}
		res, err := polynomial.PrimesInRangeString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("primes_in_range("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "prime_pi":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: prime_pi(n)")
		}
		res, err := polynomial.PrimePiString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("prime_pi("+args[0]+")", res, outputSyntax)

	case "continued_fraction":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: continued_fraction(x)")
		}
		res, err := polynomial.ContinuedFractionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("continued_fraction("+args[0]+")", res, outputSyntax)

	case "continued_fraction_sqrt":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: continued_fraction_sqrt(D)")
		}
		res, err := polynomial.ContinuedFractionSqrtString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("continued_fraction_sqrt("+args[0]+")", res, outputSyntax)

	case "pell":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: pell(D[, count])")
		}
		res, err := polynomial.PellString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pell("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius_mu", "moebius_mu":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(n)", name)
		}
		res, err := polynomial.MobiusMuString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "liouville_lambda":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: liouville_lambda(n)")
		}
		res, err := polynomial.LiouvilleLambdaString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("liouville_lambda("+args[0]+")", res, outputSyntax)

	case "arith_function":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: arith_function(name, n)")
		}
		res, err := polynomial.ArithmeticFunctionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("arith_function("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "dirichlet_convolution":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: dirichlet_convolution(f, g, n)")
		}
		res, err := polynomial.DirichletConvolutionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_convolution("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_multiplicative_arith":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_multiplicative_arith(name)")
		}
		res, err := polynomial.IsMultiplicativeArithmeticFunctionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_multiplicative_arith("+args[0]+")", res, outputSyntax)

	case "dirichlet_character":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: dirichlet_character(kind, q, n)")
		}
		res, err := polynomial.DirichletCharacterString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_character("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "dirichlet_principal_character":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: dirichlet_principal_character(q, n)")
		}
		res, err := polynomial.DirichletPrincipalCharacterString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_principal_character("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "dirichlet_character_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: dirichlet_character_data(q)")
		}
		res, err := polynomial.DirichletCharacterDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_character_data("+args[0]+")", res, outputSyntax)

	case "dirichlet_l_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: dirichlet_l_data(kind, q)")
		}
		res, err := polynomial.DirichletLDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_l_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "finite_field_character_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: finite_field_character_data(p)")
		}
		res, err := polynomial.FiniteFieldCharacterDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("finite_field_character_data("+args[0]+")", res, outputSyntax)

	case "gauss_sum_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gauss_sum_data(p, chi_index, psi_index)")
		}
		res, err := polynomial.GaussSumDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gauss_sum_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "jacobi_sum_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: jacobi_sum_data(p, chi_index, eta_index)")
		}
		res, err := polynomial.JacobiSumDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_sum_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "constant_term_identity":
		if len(args) < 1 {
			return "", true, fmt.Errorf("usage: constant_term_identity(kind, args...)")
		}
		res, err := polynomial.ConstantTermIdentityString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("constant_term_identity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hasse_davenport_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: hasse_davenport_data(q, s[, chi])")
		}
		res, err := polynomial.HasseDavenportDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hasse_davenport_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "finite_field_selberg_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: finite_field_selberg_data(q, n, alpha, beta, gamma)")
		}
		res, err := polynomial.FiniteFieldSelbergDataString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("finite_field_selberg_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "legendre_symbol":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: legendre_symbol(a, p)")
		}
		res, err := polynomial.LegendreSymbolString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("legendre_symbol("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "jacobi_symbol":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: jacobi_symbol(a, n)")
		}
		res, err := polynomial.JacobiSymbolString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_symbol("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "quadratic_residue", "is_quadratic_residue":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(a, p)", name)
		}
		res, err := polynomial.QuadraticResidueString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "quadratic_residues":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: quadratic_residues(p)")
		}
		res, err := polynomial.QuadraticResiduesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("quadratic_residues("+args[0]+")", res, outputSyntax)

	case "euler_criterion":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: euler_criterion(a, p)")
		}
		res, err := polynomial.EulerCriterionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("euler_criterion("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "pythagorean_triple":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: pythagorean_triple(m, n[, k])")
		}
		res, err := polynomial.PythagoreanTripleString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pythagorean_triple("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "primitive_pythagorean_triples", "primitive_pythagorean_triples_by_hypotenuse":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(limit)", name)
		}
		res, err := polynomial.PrimitivePythagoreanTriplesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "pythagorean_triples_with_leg":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: pythagorean_triples_with_leg(x)")
		}
		res, err := polynomial.PythagoreanTriplesWithLegString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pythagorean_triples_with_leg("+args[0]+")", res, outputSyntax)

	case "is_pythagorean_triple":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: is_pythagorean_triple(x, y, z)")
		}
		res, err := polynomial.IsPythagoreanTripleString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_pythagorean_triple("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_norm":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: gaussian_norm(z)")
		}
		res, err := polynomial.GaussianNormString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_norm("+args[0]+")", res, outputSyntax)

	case "gaussian_units":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: gaussian_units()")
		}
		res, err := polynomial.GaussianUnitsString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_units()", res, outputSyntax)

	case "gaussian_div":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_div(a, b)")
		}
		res, err := polynomial.GaussianDivString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_div("+args[0]+", "+args[1]+")", fmt.Sprintf("quotient=%s, remainder=%s", res.Quotient, res.Remainder), outputSyntax)

	case "gaussian_gcd":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_gcd(a, b)")
		}
		res, err := polynomial.GaussianGCDString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_gcd("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "gaussian_xgcd":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_xgcd(a, b)")
		}
		res, err := polynomial.GaussianXGCDString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_xgcd("+args[0]+", "+args[1]+")", fmt.Sprintf("gcd=%s, s=%s, t=%s", res.GCD, res.S, res.T), outputSyntax)

	case "quadratic_imaginary_norm":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: quadratic_imaginary_norm(a, b, d)")
		}
		res, err := polynomial.QuadraticImaginaryNormString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("quadratic_imaginary_norm("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_sum_two_squares":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_sum_two_squares(n)")
		}
		res, err := polynomial.IsSumTwoSquaresString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_sum_two_squares("+args[0]+")", res, outputSyntax)

	case "sum_two_squares":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sum_two_squares(n)")
		}
		res, err := polynomial.SumTwoSquaresString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sum_two_squares("+args[0]+")", res, outputSyntax)

	case "sum_two_squares_prime":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sum_two_squares_prime(p)")
		}
		res, err := polynomial.SumTwoSquaresPrimeString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sum_two_squares_prime("+args[0]+")", res, outputSyntax)

	case "sum_two_squares_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sum_two_squares_data(n)")
		}
		res, err := polynomial.SumTwoSquaresDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sum_two_squares_data("+args[0]+")", res, outputSyntax)

	case "quadratic_imaginary_ring_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: quadratic_imaginary_ring_data(d)")
		}
		res, err := polynomial.QuadraticImaginaryRingDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("quadratic_imaginary_ring_data("+args[0]+")", res, outputSyntax)

	case "solve_a2_plus_2_eq_b3":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: solve_a2_plus_2_eq_b3()")
		}
		res, err := polynomial.SolveA2Plus2EqB3String()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("solve_a2_plus_2_eq_b3()", res, outputSyntax)

	case "fermat_n4_obstruction":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: fermat_n4_obstruction()")
		}
		res, err := polynomial.FermatN4ObstructionString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fermat_n4_obstruction()", res, outputSyntax)

	case "perm_cycles":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: perm_cycles(perm)")
		}
		res, err := polynomial.PermCyclesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("perm_cycles("+args[0]+")", res, outputSyntax)

	case "perm_order":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: perm_order(perm)")
		}
		res, err := polynomial.PermOrderString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("perm_order("+args[0]+")", res, outputSyntax)

	case "perm_sign":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: perm_sign(perm)")
		}
		res, err := polynomial.PermSignString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("perm_sign("+args[0]+")", res, outputSyntax)

	case "group_generated":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: group_generated([gens...])")
		}
		res, err := polynomial.GroupGeneratedString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("group_generated("+args[0]+")", res, outputSyntax)

	case "conjugacy_class":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: conjugacy_class([gens...], perm)")
		}
		res, err := polynomial.ConjugacyClassString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conjugacy_class("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "centralizer":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: centralizer([gens...], perm)")
		}
		res, err := polynomial.CentralizerString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("centralizer("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "center":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: center([gens...])")
		}
		res, err := polynomial.CenterString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("center("+args[0]+")", res, outputSyntax)

	case "sylow_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sylow_data(n)")
		}
		res, err := polynomial.SylowDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sylow_data("+args[0]+")", res, outputSyntax)

	case "fibonacci":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: fibonacci(n)")
		}
		res, err := polynomial.FibonacciString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fibonacci("+args[0]+")", res, outputSyntax)

	case "fibonacci_divides":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: fibonacci_divides(m, n)")
		}
		res, err := polynomial.FibonacciDividesString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fibonacci_divides("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "fibonacci_multiple_classes":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: fibonacci_multiple_classes(n)")
		}
		res, err := polynomial.FibonacciMultipleClassesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fibonacci_multiple_classes("+args[0]+")", res, outputSyntax)

	case "solve_poly_congruence":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: solve_poly_congruence(poly, var, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "solve_poly_congruence")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SolvePolyCongruenceString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("solve_poly_congruence("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	case "count_poly_congruence":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: count_poly_congruence(poly, var, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "count_poly_congruence")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.CountPolyCongruenceString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("count_poly_congruence("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	case "sup_norm":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: sup_norm(expr, a, b[, x])")
		}
		res, err := polynomial.SupNormString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sup_norm("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "max_metric":
		if len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: max_metric(f, g, a, b[, x])")
		}
		res, err := polynomial.MaxMetricString(args[0], args[1], args[2], args[3], args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("max_metric("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pointwise_limit_data":
		if len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: pointwise_limit_data(f_n, n, a, b[, x])")
		}
		res, err := polynomial.PointwiseLimitDataString(args[0], args[1], args[2], args[3], args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pointwise_limit_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "uniform_convergence_data":
		if len(args) != 5 && len(args) != 6 {
			return "", true, fmt.Errorf("usage: uniform_convergence_data(f_n, f, n, a, b[, x])")
		}
		res, err := polynomial.UniformConvergenceDataString(args[0], args[1], args[2], args[3], args[4], args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("uniform_convergence_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "function_space_limit_data":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: function_space_limit_data(f_n, f, metric, a, b[, n[, x]])")
		}
		res, err := polynomial.FunctionSpaceLimitDataString(args[0], args[1], args[2], args[3], args[4], args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("function_space_limit_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ivt_certify":
		if len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: ivt_certify(f, a, b, k[, x])")
		}
		res, err := polynomial.IVTCertifyString(args[0], args[1], args[2], args[3], args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ivt_certify("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fixed_point_theorem":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: fixed_point_theorem(f, a, b[, x])")
		}
		res, err := polynomial.FixedPointTheoremString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fixed_point_theorem("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "boundedness_theorem":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: boundedness_theorem(f, a, b[, x])")
		}
		res, err := polynomial.BoundednessTheoremString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("boundedness_theorem("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "extreme_value_theorem":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: extreme_value_theorem(f, a, b[, x])")
		}
		res, err := polynomial.ExtremeValueTheoremString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("extreme_value_theorem("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sequence_limit":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: sequence_limit(a_n, n)")
		}
		res, err := polynomial.SequenceLimitString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sequence_limit("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_null_sequence":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_null_sequence(a_n, n)")
		}
		res, err := polynomial.IsNullSequenceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_null_sequence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sequence_convergence_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: sequence_convergence_data(a_n, n)")
		}
		res, err := polynomial.SequenceConvergenceDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sequence_convergence_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "metric_sequence_converges":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: metric_sequence_converges(seq, metric, limit, n)")
		}
		res, err := polynomial.MetricSequenceConvergesString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("metric_sequence_converges("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "eventually_constant":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: eventually_constant(a_n, n[, L])")
		}
		res, err := polynomial.EventuallyConstantString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("eventually_constant("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "product_sequence_convergence_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: product_sequence_convergence_data(seq, n)")
		}
		res, err := polynomial.ProductSequenceConvergenceDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("product_sequence_convergence_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cantor_distance":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cantor_distance(x, y)")
		}
		res, err := polynomial.CantorDistanceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cantor_distance("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cantor_ball":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: cantor_ball(x, r)")
		}
		res, err := polynomial.CantorBallString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cantor_ball("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "shift_map":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: shift_map(x)")
		}
		res, err := polynomial.ShiftMapString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("shift_map("+args[0]+")", res, outputSyntax)

	case "lipschitz_check":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: lipschitz_check(f, a, b[, x])")
		}
		res, err := polynomial.LipschitzCheckString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lipschitz_check("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "equivalent_metrics_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: equivalent_metrics_data(metric1, metric2[, domain])")
		}
		res, err := polynomial.EquivalentMetricsDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("equivalent_metrics_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "distance2d":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: distance2d([x1,y1], [x2,y2])")
		}
		res, err := polynomial.Distance2DString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("distance2d("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "norm2d":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: norm2d([x,y])")
		}
		res, err := polynomial.Norm2DString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("norm2d("+args[0]+")", res, outputSyntax)

	case "distance_nd":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: distance_nd(a, b)")
		}
		res, err := polynomial.DistanceNDString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("distance_nd("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "taxicab_distance":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: taxicab_distance(a, b)")
		}
		res, err := polynomial.TaxicabDistanceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("taxicab_distance("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "discrete_metric":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: discrete_metric(a, b)")
		}
		res, err := polynomial.DiscreteMetricString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("discrete_metric("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "mixed_metric2d":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mixed_metric2d([x1,y1], [x2,y2])")
		}
		res, err := polynomial.MixedMetric2DString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mixed_metric2d("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "open_ball":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: open_ball(metric, center, r)")
		}
		res, err := polynomial.OpenBallString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("open_ball("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "closed_ball":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: closed_ball(metric, center, r)")
		}
		res, err := polynomial.ClosedBallString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("closed_ball("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pullback_metric_data":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: pullback_metric_data(f, metric[, domain[, x]])")
		}
		res, err := polynomial.PullbackMetricDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pullback_metric_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "product_metric_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: product_metric_data(metric)")
		}
		res, err := polynomial.ProductMetricDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("product_metric_data("+args[0]+")", res, outputSyntax)

	case "is_connected_set":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_connected_set(set[, metric])")
		}
		res, err := polynomial.IsConnectedSetString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_connected_set("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_path_connected":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_path_connected(set[, metric])")
		}
		res, err := polynomial.IsPathConnectedString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_path_connected("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "components":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: components(set[, metric])")
		}
		res, err := polynomial.ComponentsString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("components("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "connected_component":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: connected_component(set, point[, metric])")
		}
		res, err := polynomial.ConnectedComponentString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("connected_component("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_totally_disconnected":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_totally_disconnected(set[, metric])")
		}
		res, err := polynomial.IsTotallyDisconnectedString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_totally_disconnected("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "connected_image_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: connected_image_data(f, domain[, metric])")
		}
		res, err := polynomial.ConnectedImageDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("connected_image_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "homeomorphism_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: homeomorphism_data(space_a, space_b)")
		}
		res, err := polynomial.HomeomorphismDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("homeomorphism_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_compact_set", "is_sequentially_compact", "compactness_data", "is_totally_bounded":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(set[, metric])", name)
		}
		var res string
		var err error
		switch name {
		case "is_compact_set":
			res, err = polynomial.IsCompactSetString(args[0], args[1:]...)
		case "is_sequentially_compact":
			res, err = polynomial.IsSequentiallyCompactString(args[0], args[1:]...)
		case "compactness_data":
			res, err = polynomial.CompactnessDataString(args[0], args[1:]...)
		case "is_totally_bounded":
			res, err = polynomial.IsTotallyBoundedString(args[0], args[1:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "epsilon_net":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: epsilon_net(set, epsilon[, metric])")
		}
		res, err := polynomial.EpsilonNetString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("epsilon_net("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lebesgue_number_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: lebesgue_number_data(cover, set[, metric])")
		}
		res, err := polynomial.LebesgueNumberDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lebesgue_number_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "arzela_ascoli_data", "is_equicontinuous":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(family, domain)", name)
		}
		var res string
		var err error
		if name == "arzela_ascoli_data" {
			res, err = polynomial.ArzelaAscoliDataString(args[0], args[1])
		} else {
			res, err = polynomial.IsEquicontinuousString(args[0], args[1])
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_cauchy_sequence":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_cauchy_sequence(a_n, n)")
		}
		res, err := polynomial.IsCauchySequenceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_cauchy_sequence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_complete_metric_space", "complete_subspace_data":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(space[, metric])", name)
		}
		var res string
		var err error
		if name == "is_complete_metric_space" {
			res, err = polynomial.IsCompleteMetricSpaceString(args[0], args[1:]...)
		} else {
			res, err = polynomial.CompleteSubspaceDataString(args[0], args[1:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_contraction", "contraction_ratio":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: %s(f, domain[, metric])", name)
		}
		var res string
		var err error
		if name == "is_contraction" {
			res, err = polynomial.IsContractionString(args[0], args[1], args[2:]...)
		} else {
			res, err = polynomial.ContractionRatioString(args[0], args[1], args[2:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "banach_fixed_point_data":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: banach_fixed_point_data(f, start, domain[, metric])")
		}
		res, err := polynomial.BanachFixedPointDataString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("banach_fixed_point_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fixed_point_error_bound":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: fixed_point_error_bound(f, start, n[, metric])")
		}
		res, err := polynomial.FixedPointErrorBoundString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fixed_point_error_bound("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "point_set_distance", "set_distance", "hausdorff_distance", "compact_set_metric_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(a, b[, metric])", name)
		}
		var res string
		var err error
		switch name {
		case "point_set_distance":
			res, err = polynomial.PointSetDistanceString(args[0], args[1], args[2:]...)
		case "set_distance":
			res, err = polynomial.SetDistanceString(args[0], args[1], args[2:]...)
		case "hausdorff_distance":
			res, err = polynomial.HausdorffDistanceString(args[0], args[1], args[2:]...)
		case "compact_set_metric_data":
			res, err = polynomial.CompactSetMetricDataString(args[0], args[1], args[2:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_hausdorff_cauchy":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_hausdorff_cauchy(seq[, metric])")
		}
		res, err := polynomial.IsHausdorffCauchyString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_hausdorff_cauchy("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "similarity_ratio", "similarity_dimension", "self_similar_dimension", "box_dimension_data", "open_set_condition_data", "fractal_dimension_certificate", "ifs_data", "invariant_set_data", "standard_fractal":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: %s(arg[, optional])", name)
		}
		var res string
		var err error
		switch name {
		case "similarity_ratio":
			res, err = polynomial.SimilarityRatioString(args[0])
		case "similarity_dimension":
			res, err = polynomial.SimilarityDimensionString(args[0])
		case "self_similar_dimension":
			res, err = polynomial.SelfSimilarDimensionString(args[0])
		case "box_dimension_data":
			res, err = polynomial.BoxDimensionDataString(args[0])
		case "open_set_condition_data":
			res, err = polynomial.OpenSetConditionDataString(args[0], args[1:]...)
		case "fractal_dimension_certificate":
			res, err = polynomial.FractalDimensionCertificateString(args[0])
		case "ifs_data":
			res, err = polynomial.IFSDataString(args[0])
		case "invariant_set_data":
			res, err = polynomial.InvariantSetDataString(args[0], args[1:]...)
		case "standard_fractal":
			res, err = polynomial.StandardFractalString(args[0], args[1:]...)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ifs_iterate":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ifs_iterate(system, seed, n)")
		}
		res, err := polynomial.IFSIterateString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ifs_iterate("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_self_similar":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_self_similar(set, similarities)")
		}
		res, err := polynomial.IsSelfSimilarString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_self_similar("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "closure":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: closure(set[, metric])")
		}
		res, err := polynomial.ClosureString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("closure("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "interior":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: interior(set[, metric])")
		}
		res, err := polynomial.InteriorString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("interior("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "boundary":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: boundary(set[, metric])")
		}
		res, err := polynomial.BoundaryString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("boundary("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_open_set":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_open_set(set[, metric])")
		}
		res, err := polynomial.IsOpenSetString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_open_set("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_closed_set":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_closed_set(set[, metric])")
		}
		res, err := polynomial.IsClosedSetString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_closed_set("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_dense":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_dense(set[, ambient])")
		}
		res, err := polynomial.IsDenseString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_dense("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_nowhere_dense":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_nowhere_dense(set[, ambient])")
		}
		res, err := polynomial.IsNowhereDenseString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_nowhere_dense("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ideal_generated_by":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: ideal_generated_by(ring, generators)")
		}
		res, err := polynomial.IdealGeneratedByString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ideal_generated_by("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "ideal_sum":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ideal_sum(ring, I, J)")
		}
		res, err := polynomial.IdealSumString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ideal_sum("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ideal_product":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ideal_product(ring, I, J)")
		}
		res, err := polynomial.IdealProductString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ideal_product("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_principal_ideal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_principal_ideal(ring, generators)")
		}
		res, err := polynomial.IsPrincipalIdealString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_principal_ideal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "principal_ideal_generator":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: principal_ideal_generator(ring, generators)")
		}
		res, err := polynomial.PrincipalIdealGeneratorString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("principal_ideal_generator("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "ideal_membership":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ideal_membership(ring, generators, element)")
		}
		res, err := polynomial.IdealMembershipString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ideal_membership("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "quotient_ring_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: quotient_ring_data(ring, ideal)")
		}
		res, err := polynomial.QuotientRingDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("quotient_ring_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "coset_reduce":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: coset_reduce(ring, ideal, element)")
		}
		res, err := polynomial.CosetReduceString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("coset_reduce("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "evaluation_hom_data":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: evaluation_hom_data(poly, point[, ring])")
		}
		res, err := polynomial.EvaluationHomDataString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("evaluation_hom_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_prime_ideal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_prime_ideal(ring, ideal)")
		}
		res, err := polynomial.IsPrimeIdealString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_prime_ideal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "is_maximal_ideal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_maximal_ideal(ring, ideal)")
		}
		res, err := polynomial.IsMaximalIdealString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_maximal_ideal("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "prime_ideal_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: prime_ideal_data(ring, ideal)")
		}
		res, err := polynomial.PrimeIdealDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("prime_ideal_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "field_characteristic":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: field_characteristic(field)")
		}
		res, err := polynomial.FieldCharacteristicString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("field_characteristic("+args[0]+")", res, outputSyntax)

	case "prime_field":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: prime_field(field)")
		}
		res, err := polynomial.PrimeFieldString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("prime_field("+args[0]+")", res, outputSyntax)

	case "extension_degree":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: extension_degree(field, base_field)")
		}
		res, err := polynomial.ExtensionDegreeString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("extension_degree("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "extension_basis":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: extension_basis(field, base_field)")
		}
		res, err := polynomial.ExtensionBasisString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("extension_basis("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "minimal_polynomial":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: minimal_polynomial(expr[, base_field])")
		}
		res, err := polynomial.MinimalPolynomialString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("minimal_polynomial("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_algebraic_over":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_algebraic_over(expr, base_field)")
		}
		res, err := polynomial.IsAlgebraicOverString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_algebraic_over("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "is_transcendental_over":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: is_transcendental_over(expr, base_field)")
		}
		res, err := polynomial.IsTranscendentalOverString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_transcendental_over("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "quotient_field_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: quotient_field_data(base_field, irreducible_poly)")
		}
		res, err := polynomial.QuotientFieldDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("quotient_field_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "splitting_field_data":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: splitting_field_data(poly[, base_field])")
		}
		res, err := polynomial.SplittingFieldDataString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("splitting_field_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "finite_field_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: finite_field_data(p, n)")
		}
		res, err := polynomial.FiniteFieldDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("finite_field_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "finite_field_isomorphism_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: finite_field_isomorphism_data(field_a, field_b)")
		}
		res, err := polynomial.FiniteFieldIsomorphismDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("finite_field_isomorphism_data("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "primitive_element":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: primitive_element(field)")
		}
		res, err := polynomial.PrimitiveElementString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("primitive_element("+args[0]+")", res, outputSyntax)

	case "field_of_fractions_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: field_of_fractions_data(ring)")
		}
		res, err := polynomial.FieldOfFractionsDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("field_of_fractions_data("+args[0]+")", res, outputSyntax)

	case "fraction_lowest_terms":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: fraction_lowest_terms(a, b[, ring])")
		}
		res, err := polynomial.FractionLowestTermsString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fraction_lowest_terms("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poly_content":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: poly_content(f[, ring])")
		}
		res, err := polynomial.PolyContentString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poly_content("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "primitive_part":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: primitive_part(f[, ring])")
		}
		res, err := polynomial.PrimitivePartString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("primitive_part("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "is_countable":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: is_countable(set_family)")
		}
		res, err := polynomial.IsCountableString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_countable("+args[0]+")", res, outputSyntax)

	case "cardinality_class":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: cardinality_class(set_family)")
		}
		res, err := polynomial.CardinalityClassString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cardinality_class("+args[0]+")", res, outputSyntax)

	case "countability_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: countability_data(set_family)")
		}
		res, err := polynomial.CountabilityDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("countability_data("+args[0]+")", res, outputSyntax)

	case "aitken_delta2":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: aitken_delta2(g, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.AitkenDelta2String(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("aitken_delta2("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fixed_point":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: fixed_point(g, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.FixedPointString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fixed_point("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fixed_point_diagnostic":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: fixed_point_diagnostic(g, a, b, p0[, var])")
		}
		res, err := polynomial.FixedPointDiagnosticString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fixed_point_diagnostic("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "fixed_point_system":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: fixed_point_system(G, vars, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.FixedPointSystemString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fixed_point_system("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "steffensen":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: steffensen(g, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.SteffensenString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("steffensen("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bisection":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: bisection(expr, a, b[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.BisectionString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bisection("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton", "find_root", "nsolve":
		if len(args) < 2 || len(args) > 5 {
			switch name {
			case "find_root":
				return "", true, fmt.Errorf("usage: find_root(expr, p0[, tol[, max_iter[, var]]])")
			case "nsolve":
				return "", true, fmt.Errorf("usage: nsolve(expr, p0[, tol[, max_iter[, var]]])")
			default:
				return "", true, fmt.Errorf("usage: newton(expr, p0[, tol[, max_iter[, var]]])")
			}
		}
		res, err := polynomial.NewtonString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_multiple":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: newton_multiple(expr, p0, m[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.NewtonMultipleString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_multiple("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "schroder_multiple":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: schroder_multiple(expr, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.SchroderMultipleString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("schroder_multiple("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "estimate_multiplicity":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: estimate_multiplicity(expr, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.EstimateMultiplicityString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("estimate_multiplicity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_aitken_multiple":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: newton_aitken_multiple(expr, p0[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.NewtonAitkenMultipleString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_aitken_multiple("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_system":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: newton_system(F, vars, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.NewtonSystemString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_system("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "secant":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: secant(expr, p0, p1[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.SecantString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("secant("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "false_position":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: false_position(expr, p0, p1[, tol[, max_iter[, var]]])")
		}
		res, err := polynomial.FalsePositionString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("false_position("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "horner":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: horner(coeffs, x0)")
		}
		res, err := polynomial.HornerString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("horner("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "shaw_traub":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: shaw_traub(coeffs, z[, m])")
		}
		res, err := polynomial.ShawTraubString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("shaw_traub("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pan_multipoint":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: pan_multipoint(coeffs, points[, eps])")
		}
		res, err := polynomial.PanMultipointString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pan_multipoint("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "adams_stop":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: adams_stop(coeffs, x[, beta[, t]])")
		}
		res, err := polynomial.AdamsStopString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("adams_stop("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "oliver_stop":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: oliver_stop(coeffs, x[, beta[, t]])")
		}
		res, err := polynomial.OliverStopString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("oliver_stop("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "igarashi_stop":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: igarashi_stop(coeffs, x)")
		}
		res, err := polynomial.IgarashiStopString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("igarashi_stop("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "garwick_stop":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: garwick_stop(iterates)")
		}
		res, err := polynomial.GarwickStopString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("garwick_stop("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "presic_safe_start":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: presic_safe_start(coeffs, z0)")
		}
		res, err := polynomial.PresicSafeStartString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("presic_safe_start("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "smale_alpha":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: smale_alpha(coeffs, z0)")
		}
		res, err := polynomial.SmaleAlphaString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("smale_alpha("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "alpha_theory", "certify_root":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(coeffs, z0)", name)
		}
		res, err := polynomial.AlphaTheoryString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "homotopy_root":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: homotopy_root(c0, c1, z0[, steps[, tol[, N]]])")
		}
		res, err := polynomial.HomotopyRootString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("homotopy_root("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "wilf_count":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: wilf_count(coeffs, xmin, xmax, ymin, ymax)")
		}
		res, err := polynomial.WilfCountString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wilf_count("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "wilf_isolate":
		if len(args) < 5 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: wilf_isolate(coeffs, xmin, xmax, ymin, ymax[, max_depth])")
		}
		res, err := polynomial.WilfIsolateString(args[0], args[1], args[2], args[3], args[4], args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wilf_isolate("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mu_norm":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mu_norm(coeffs, z0)")
		}
		res, err := polynomial.MuNormString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mu_norm("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "system_condition":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: system_condition([polys], [vars], point[, tol])")
		}
		res, err := polynomial.SystemConditionString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("system_condition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "root_diagnostics":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: root_diagnostics(coeffs)")
		}
		res, err := polynomial.RootDiagnosticsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("root_diagnostics("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sturm_sequence":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sturm_sequence(coeffs)")
		}
		res, err := polynomial.SturmSequenceString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sturm_sequence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sturm_count":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: sturm_count(coeffs, a, b)")
		}
		res, err := polynomial.SturmCountString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sturm_count("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sturm_isolate", "real_roots":
		if len(args) < 1 || len(args) > 2 {
			if name == "real_roots" {
				return "", true, fmt.Errorf("usage: real_roots(coeffs[, bound])")
			}
			return "", true, fmt.Errorf("usage: sturm_isolate(coeffs[, bound])")
		}
		res, err := polynomial.SturmIsolateString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "descartes_variations":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: descartes_variations(coeffs)")
		}
		res, err := polynomial.DescartesVariationsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("descartes_variations("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "budan_count":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: budan_count(coeffs, a, b)")
		}
		res, err := polynomial.BudanCountString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("budan_count("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cauchy_upper_bound":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: cauchy_upper_bound(coeffs)")
		}
		res, err := polynomial.CauchyUpperBoundString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cauchy_upper_bound("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "vincent_isolate":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: vincent_isolate(coeffs)")
		}
		res, err := polynomial.VincentIsolateString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("vincent_isolate("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "routh_hurwitz":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: routh_hurwitz(coeffs)")
		}
		res, err := polynomial.RouthHurwitzString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("routh_hurwitz("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hurwitz_stable":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: hurwitz_stable(coeffs)")
		}
		res, err := polynomial.HurwitzStableString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hurwitz_stable("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nyquist_stable":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: nyquist_stable(coeffs)")
		}
		res, err := polynomial.NyquistStableString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nyquist_stable("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "feedback_stability":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: feedback_stability(P1, Q1, P2, Q2)")
		}
		res, err := polynomial.FeedbackStabilityString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("feedback_stability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "schur_stability":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: schur_stability(coeffs)")
		}
		res, err := polynomial.SchurStabilityString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("schur_stability("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bernoulli_root":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: bernoulli_root(coeffs[, tol[, N]])")
		}
		res, err := polynomial.BernoulliRootString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bernoulli_root("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "qd_roots":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: qd_roots(coeffs[, N])")
		}
		res, err := polynomial.QDRootsString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("qd_roots("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lehmer_schur":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: lehmer_schur(coeffs[, tol])")
		}
		res, err := polynomial.LehmerSchurString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lehmer_schur("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graeffe_square":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: graeffe_square(coeffs[, k])")
		}
		res, err := polynomial.GraeffeSquareString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graeffe_square("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "graeffe_moduli":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: graeffe_moduli(coeffs[, k])")
		}
		res, err := polynomial.GraeffeModuliString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("graeffe_moduli("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "root_radii":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: root_radii(coeffs[, center[, k]])")
		}
		res, err := polynomial.RootRadiiString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("root_radii("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "recursive_radius_split":
		if len(args) < 1 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: recursive_radius_split(coeffs[, k[, samples[, gap]]])")
		}
		res, err := polynomial.RecursiveRadiusSplitString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("recursive_radius_split("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "muller":
		if len(args) < 4 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: muller(coeffs, p0, p1, p2[, tol[, N]])")
		}
		res, err := polynomial.MullerString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("muller("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "laguerre":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: laguerre(coeffs, p0[, tol[, N]])")
		}
		res, err := polynomial.LaguerreString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laguerre("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bairstow":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: bairstow(coeffs, u0, v0[, tol[, N]])")
		}
		res, err := polynomial.BairstowString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bairstow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "jenkins_traub", "nroots", "all_roots", "poly_roots":
		if len(args) < 1 || len(args) > 3 {
			switch name {
			case "nroots":
				return "", true, fmt.Errorf("usage: nroots(coeffs[, tol[, N]])")
			case "all_roots":
				return "", true, fmt.Errorf("usage: all_roots(coeffs[, tol[, N]])")
			case "poly_roots":
				return "", true, fmt.Errorf("usage: poly_roots(coeffs[, tol[, N]])")
			default:
				return "", true, fmt.Errorf("usage: jenkins_traub(coeffs[, tol[, N]])")
			}
		}
		res, err := polynomial.JenkinsTraubString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "durand_kerner":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: durand_kerner(coeffs[, tol[, N]])")
		}
		res, err := polynomial.DurandKernerString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("durand_kerner("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ehrlich_aberth":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: ehrlich_aberth(coeffs[, tol[, N]])")
		}
		res, err := polynomial.EhrlichAberthString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ehrlich_aberth("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nourein":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: nourein(coeffs[, tol[, N]])")
		}
		res, err := polynomial.NoureinString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nourein("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nourein_improved":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: nourein_improved(coeffs[, tol[, N]])")
		}
		res, err := polynomial.ImprovedNoureinString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nourein_improved("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "durand_kerner_improved":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: durand_kerner_improved(coeffs[, tol[, N]])")
		}
		res, err := polynomial.ImprovedDurandKernerString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("durand_kerner_improved("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ehrlich_aberth_improved":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: ehrlich_aberth_improved(coeffs[, tol[, N]])")
		}
		res, err := polynomial.ImprovedEhrlichAberthString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ehrlich_aberth_improved("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "divided_differences":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: divided_differences(x, y[, var])")
		}
		res, err := polynomial.DividedDifferencesString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("divided_differences("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lagrange_interp":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: lagrange_interp(x, y[, var])")
		}
		res, err := polynomial.LagrangeInterpolationString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lagrange_interp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lagrange_interp_eval":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: lagrange_interp_eval(x, y, point)")
		}
		res, err := polynomial.LagrangeInterpolationEvalString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lagrange_interp_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "neville_interp":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: neville_interp(x, y, point)")
		}
		res, err := polynomial.NevilleInterpolationString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("neville_interp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_interp":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: newton_interp(x, y[, var])")
		}
		res, err := polynomial.NewtonInterpolationString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_interp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_interp_eval":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: newton_interp_eval(x, y, point[, degree[, var]])")
		}
		res, err := polynomial.NewtonInterpolationEvalString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_interp_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_forward":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: newton_forward(x, y, point[, degree])")
		}
		res, err := polynomial.NewtonForwardString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_forward("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_backward":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: newton_backward(x, y, point[, degree])")
		}
		res, err := polynomial.NewtonBackwardString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_backward("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hermite_interp":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: hermite_interp(x, y, yp[, var])")
		}
		res, err := polynomial.HermiteInterpolationString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hermite_interp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hermite_interp_eval":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: hermite_interp_eval(x, y, yp, point[, var])")
		}
		res, err := polynomial.HermiteInterpolationEvalString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hermite_interp_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "natural_cubic_spline":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: natural_cubic_spline(x, y[, var])")
		}
		res, err := polynomial.NaturalCubicSplineString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("natural_cubic_spline("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "natural_cubic_spline_eval":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: natural_cubic_spline_eval(x, y, point)")
		}
		res, err := polynomial.NaturalCubicSplineEvalString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("natural_cubic_spline_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "clamped_cubic_spline":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: clamped_cubic_spline(x, y, fp0, fpn[, var])")
		}
		res, err := polynomial.ClampedCubicSplineString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("clamped_cubic_spline("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "clamped_cubic_spline_eval":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: clamped_cubic_spline_eval(x, y, fp0, fpn, point)")
		}
		res, err := polynomial.ClampedCubicSplineEvalString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("clamped_cubic_spline_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "parametric_lagrange":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: parametric_lagrange(t, x, y[, var])")
		}
		res, err := polynomial.ParametricLagrangeString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("parametric_lagrange("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "parametric_lagrange_eval":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: parametric_lagrange_eval(t, x, y, point)")
		}
		res, err := polynomial.ParametricLagrangeEvalString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("parametric_lagrange_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "parametric_hermite_curve":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: parametric_hermite_curve(p0, p1, g0, g1[, var])")
		}
		res, err := polynomial.ParametricHermiteCurveString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("parametric_hermite_curve("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "parametric_hermite_eval":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: parametric_hermite_eval(p0, p1, g0, g1, point)")
		}
		res, err := polynomial.ParametricHermiteEvalString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("parametric_hermite_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bezier_curve":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: bezier_curve(nodes, left_guides, right_guides[, var])")
		}
		res, err := polynomial.BezierCurveString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bezier_curve("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bezier_curve_eval":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: bezier_curve_eval(nodes, left_guides, right_guides, segment, point)")
		}
		res, err := polynomial.BezierCurveEvalString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bezier_curve_eval("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "endpoint_diff3":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: endpoint_diff3(f, x0, h[, var])")
		}
		res, err := polynomial.EndpointDiff3String(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("endpoint_diff3("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "midpoint_diff3":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: midpoint_diff3(f, x0, h[, var])")
		}
		res, err := polynomial.MidpointDiff3String(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("midpoint_diff3("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "midpoint_diff5":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: midpoint_diff5(f, x0, h[, var])")
		}
		res, err := polynomial.MidpointDiff5String(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("midpoint_diff5("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "endpoint_diff5":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: endpoint_diff5(f, x0, h[, var])")
		}
		res, err := polynomial.EndpointDiff5String(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("endpoint_diff5("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "second_derivative_midpoint":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: second_derivative_midpoint(f, x0, h[, var])")
		}
		res, err := polynomial.SecondDerivativeMidpointString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("second_derivative_midpoint("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "richardson_diff":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: richardson_diff(f, x0, h[, levels[, var]])")
		}
		res, err := polynomial.RichardsonDiffString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("richardson_diff("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "trapezoid_rule":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: trapezoid_rule(f, a, b[, var])")
		}
		res, err := polynomial.TrapezoidRuleString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("trapezoid_rule("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simpson_rule":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: simpson_rule(f, a, b[, var])")
		}
		res, err := polynomial.SimpsonRuleString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simpson_rule("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_cotes_closed":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: newton_cotes_closed(f, a, b, n[, var])")
		}
		res, err := polynomial.NewtonCotesClosedString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_cotes_closed("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "newton_cotes_open":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: newton_cotes_open(f, a, b, n[, var])")
		}
		res, err := polynomial.NewtonCotesOpenString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("newton_cotes_open("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "composite_trapezoid":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: composite_trapezoid(f, a, b, n[, var])")
		}
		res, err := polynomial.CompositeTrapezoidString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("composite_trapezoid("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "composite_midpoint":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: composite_midpoint(f, a, b, n[, var])")
		}
		res, err := polynomial.CompositeMidpointString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("composite_midpoint("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "composite_simpson":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: composite_simpson(f, a, b, n[, var])")
		}
		res, err := polynomial.CompositeSimpsonString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("composite_simpson("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "romberg":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: romberg(f, a, b, n[, var])")
		}
		res, err := polynomial.RombergString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("romberg("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "adaptive_quadrature":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: adaptive_quadrature(f, a, b[, tol[, max_levels[, var]]])")
		}
		res, err := polynomial.AdaptiveQuadratureString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("adaptive_quadrature("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_quadrature":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: gaussian_quadrature(f, a, b, n[, var])")
		}
		res, err := polynomial.GaussianQuadratureString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_quadrature("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_double_integral":
		if len(args) < 7 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: gaussian_double_integral(f, a, b, c(x), d(x), m, n[, xvar[, yvar]])")
		}
		res, err := polynomial.GaussianDoubleIntegralString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_double_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "improper_endpoint":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: improper_endpoint(g, a, b, p, n[, var[, side]])")
		}
		res, err := polynomial.ImproperEndpointString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("improper_endpoint("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "improper_infinite":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: improper_infinite(f, a, p, n[, var])")
		}
		res, err := polynomial.ImproperInfiniteString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("improper_infinite("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "iterative_refinement":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: iterative_refinement(A, b[, tol[, max_iter[, digits]]])")
		}
		res, err := polynomial.IterativeRefinementString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("iterative_refinement("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cond_linear":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: cond_linear(A[, tol[, N]])")
		}
		res, err := polynomial.CondLinearString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cond_linear("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "distance_singular":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: distance_singular(A[, tol[, N]])")
		}
		res, err := polynomial.DistanceSingularString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("distance_singular("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "root_condition_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: root_condition_data(f, alpha[, var])")
		}
		res, err := polynomial.RootConditionDataString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("root_condition_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "expression_condition_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: expression_condition_data(f, x0[, var])")
		}
		res, err := polynomial.ExpressionConditionDataString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("expression_condition_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_residual_bound_data":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: linear_residual_bound_data(A, b, xhat[, tol[, N]])")
		}
		res, err := polynomial.LinearResidualBoundDataString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_residual_bound_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "p_figure_round_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: p_figure_round_data(x, p[, exact])")
		}
		res, err := polynomial.PFigureRoundDataString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("p_figure_round_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "induced_instability_data":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: induced_instability_data(f, x0, dx[, var])")
		}
		res, err := polynomial.InducedInstabilityDataString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("induced_instability_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nonlinear_jacobian_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: nonlinear_jacobian_data(F, vars, point)")
		}
		res, err := polynomial.NonlinearJacobianDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nonlinear_jacobian_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nonlinear_contraction_box_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: nonlinear_contraction_box_data(G, vars, box)")
		}
		res, err := polynomial.NonlinearContractionBoxDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nonlinear_contraction_box_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "add_nx_system_iteration":
		if len(args) < 4 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: add_nx_system_iteration(F, vars, x0, N[, tol[, max_iter]])")
		}
		res, err := polynomial.AddNxSystemIterationString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("add_nx_system_iteration("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nonlinear_stopping_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: nonlinear_stopping_data(prev, curr, residual, L)")
		}
		res, err := polynomial.NonlinearStoppingDataString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nonlinear_stopping_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "vector_norm_data":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: vector_norm_data(v[, norm])")
		}
		res, err := polynomial.VectorNormDataString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("vector_norm_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "matrix_norm_data":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: matrix_norm_data(A[, norm])")
		}
		res, err := polynomial.MatrixNormDataString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("matrix_norm_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_iteration_matrix_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: linear_iteration_matrix_data(A, method[, omega])")
		}
		res, err := polynomial.LinearIterationMatrixDataString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_iteration_matrix_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "diagonal_dominance_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: diagonal_dominance_data(A)")
		}
		res, err := polynomial.DiagonalDominanceDataString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("diagonal_dominance_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_iteration_convergence_data":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: linear_iteration_convergence_data(G[, norm])")
		}
		res, err := polynomial.LinearIterationConvergenceDataString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_iteration_convergence_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_iteration_stopping_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: linear_iteration_stopping_data(prev, curr, lambda)")
		}
		res, err := polynomial.LinearIterationStoppingDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_iteration_stopping_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_simplex_data":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: lp_simplex_data(A, b, c[, max_iter])")
		}
		res, err := polynomial.LPSimplexDataString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_simplex_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_basis_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: lp_basis_data(A, b, c, basis)")
		}
		res, err := polynomial.LPBasisDataString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_basis_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_dual_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: lp_dual_data(A, b, c)")
		}
		res, err := polynomial.LPDualDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_dual_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_complementary_slackness_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: lp_complementary_slackness_data(A, b, c, x, w)")
		}
		res, err := polynomial.LPComplementarySlacknessDataString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_complementary_slackness_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_rhs_range_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: lp_rhs_range_data(A, b, c, basis, row)")
		}
		res, err := polynomial.LPRHSRangeDataString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_rhs_range_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_cost_range_data":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: lp_cost_range_data(A, b, c, basis, column)")
		}
		res, err := polynomial.LPCostRangeDataString(args[0], args[1], args[2], args[3], args[4], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_cost_range_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lp_two_phase_data":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: lp_two_phase_data(A, b, c, senses[, max_iter])")
		}
		res, err := polynomial.LPTwoPhaseDataString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lp_two_phase_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ip_branch_bound_data":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: ip_branch_bound_data(A, b, c, int_indices[, max_nodes])")
		}
		res, err := polynomial.IPBranchBoundDataString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ip_branch_bound_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "either_or_model_data":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: either_or_model_data(G, b, k, mode[, M])")
		}
		res, err := polynomial.EitherOrModelDataString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("either_or_model_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "piecewise_linear_model_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: piecewise_linear_model_data(bounds, slopes, intercepts, kind)")
		}
		res, err := polynomial.PiecewiseLinearModelDataString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("piecewise_linear_model_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "goal_programming_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: goal_programming_data(G, targets, under_weights, over_weights)")
		}
		res, err := polynomial.GoalProgrammingDataString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("goal_programming_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "tsp_mtz_model_data":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: tsp_mtz_model_data(D[, max_exact_n])")
		}
		res, err := polynomial.TSPMTZModelDataString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("tsp_mtz_model_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "root_tolerance_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: root_tolerance_data(kind, digits)")
		}
		res, err := polynomial.RootToleranceDataString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("root_tolerance_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "simple_iteration_stopping_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: simple_iteration_stopping_data(L, target_error)")
		}
		res, err := polynomial.SimpleIterationStoppingDataString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("simple_iteration_stopping_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "add_nx_iteration":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: add_nx_iteration(f, x0, n[, tol[, max_iter]])")
		}
		res, err := polynomial.AddNxIterationString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("add_nx_iteration("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "contraction_interval_data":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: contraction_interval_data(g, a, b[, var])")
		}
		res, err := polynomial.ContractionIntervalDataString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("contraction_interval_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "iteration_rate_data":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: iteration_rate_data(g, alpha[, var])")
		}
		res, err := polynomial.IterationRateDataString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("iteration_rate_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stationary_point_classify":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: stationary_point_classify(f, x0, y0[, xvar[, yvar]])")
		}
		res, err := polynomial.StationaryPointClassifyString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stationary_point_classify("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "normal_equations_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: normal_equations_data(xs, ys, degree)")
		}
		res, err := polynomial.NormalEquationsDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("normal_equations_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "model_sensitivity_data":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: model_sensitivity_data(f, x0, dx[, var])")
		}
		res, err := polynomial.ModelSensitivityDataString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("model_sensitivity_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "dimensional_consistency_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: dimensional_consistency_data(left_units, right_units)")
		}
		res, err := polynomial.DimensionalConsistencyDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dimensional_consistency_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "inventory_eoq_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: inventory_eoq_data(demand, setup_cost, holding_cost)")
		}
		res, err := polynomial.InventoryEOQDataString(args[0], args[1], args[2], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("inventory_eoq_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_elimination":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_elimination(A, b)")
		}
		res, err := polynomial.GaussianEliminationString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_elimination("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_elimination_pp":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_elimination_pp(A, b)")
		}
		res, err := polynomial.GaussianEliminationPPString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_elimination_pp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gaussian_elimination_spp":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gaussian_elimination_spp(A, b)")
		}
		res, err := polynomial.GaussianEliminationSPPString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gaussian_elimination_spp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "lu_factorization":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: lu_factorization(A[, b])")
		}
		res, err := polynomial.LUFactorizationString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("lu_factorization("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ldlt_factorization":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: ldlt_factorization(A[, b])")
		}
		res, err := polynomial.LDLTFactorizationString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ldlt_factorization("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cholesky_factorization":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: cholesky_factorization(A[, b])")
		}
		res, err := polynomial.CholeskyFactorizationString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cholesky_factorization("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "crout_tridiagonal":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: crout_tridiagonal(A, b)")
		}
		res, err := polynomial.CroutTridiagonalString(args[0], args[1], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("crout_tridiagonal("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "jacobi_iteration":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: jacobi_iteration(A, b, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.JacobiIterationString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_iteration("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gauss_seidel":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: gauss_seidel(A, b, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.GaussSeidelIterationString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gauss_seidel("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sor":
		if len(args) < 4 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: sor(A, b, x0, omega[, tol[, max_iter]])")
		}
		res, err := polynomial.SORString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sor("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "conjugate_gradient":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: conjugate_gradient(A, b, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.ConjugateGradientString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("conjugate_gradient("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "preconditioned_conjugate_gradient":
		if len(args) < 4 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: preconditioned_conjugate_gradient(A, b, Cinv, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.PreconditionedConjugateGradientString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("preconditioned_conjugate_gradient("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "broyden":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: broyden(F, vars, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.BroydenSystemString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("broyden("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "continuation_system":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: continuation_system(F, vars, x0, N)")
		}
		res, err := polynomial.ContinuationSystemString(args[0], args[1], args[2], args[3], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("continuation_system("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "euler_ivp":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: euler_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
		}
		res, err := polynomial.EulerIVPString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("euler_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "taylor_ivp":
		if len(args) < 6 || len(args) > 8 {
			return "", true, fmt.Errorf("usage: taylor_ivp(f, a, b, alpha, N, order[, tvar[, yvar]])")
		}
		res, err := polynomial.TaylorIVPString(args[0], args[1], args[2], args[3], args[4], args[5], decimalPlaces, args[6:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("taylor_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "midpoint_ivp":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: midpoint_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
		}
		res, err := polynomial.MidpointIVPString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("midpoint_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "modified_euler_ivp":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: modified_euler_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
		}
		res, err := polynomial.ModifiedEulerIVPString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("modified_euler_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rk4_ivp":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: rk4_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
		}
		res, err := polynomial.RK4IVPString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rk4_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rkf45_ivp":
		if len(args) < 7 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: rkf45_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
		}
		res, err := polynomial.RKF45IVPString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rkf45_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "adams_pc_ivp":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: adams_pc_ivp(f, a, b, alpha, N[, tvar[, yvar]])")
		}
		res, err := polynomial.AdamsPredictorCorrectorString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("adams_pc_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "adams_pc_variable_ivp":
		if len(args) < 7 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: adams_pc_variable_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
		}
		res, err := polynomial.AdamsVariablePCString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("adams_pc_variable_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "implicit_trapezoid_ivp":
		if len(args) < 7 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: implicit_trapezoid_ivp(f, a, b, alpha, N, tol, max_iter[, tvar[, yvar]])")
		}
		res, err := polynomial.ImplicitTrapezoidIVPString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("implicit_trapezoid_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "extrapolation_ivp":
		if len(args) < 7 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: extrapolation_ivp(f, a, b, alpha, tol, hmax, hmin[, tvar[, yvar]])")
		}
		res, err := polynomial.ExtrapolationIVPString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("extrapolation_ivp("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "steepest_descent_system":
		if len(args) < 3 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: steepest_descent_system(F, vars, x0[, tol[, max_iter]])")
		}
		res, err := polynomial.SteepestDescentSystemString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("steepest_descent_system("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_bvp_fd":
		if len(args) < 8 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: linear_bvp_fd(p, q, r, a, b, alpha, beta, N[, var])")
		}
		res, err := polynomial.LinearBVPFDString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], decimalPlaces, args[8:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_bvp_fd("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nonlinear_bvp_fd":
		if len(args) != 10 {
			return "", true, fmt.Errorf("usage: nonlinear_bvp_fd(f, fy, fyp, a, b, alpha, beta, N, tol, max_iter)")
		}
		res, err := polynomial.NonlinearBVPFDString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nonlinear_bvp_fd("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "linear_shooting":
		if len(args) < 8 || len(args) > 9 {
			return "", true, fmt.Errorf("usage: linear_shooting(p, q, r, a, b, alpha, beta, N[, var])")
		}
		res, err := polynomial.LinearShootingString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], decimalPlaces, args[8:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("linear_shooting("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "nonlinear_shooting":
		if len(args) != 10 {
			return "", true, fmt.Errorf("usage: nonlinear_shooting(f, fy, fyp, a, b, alpha, beta, N, tol, max_iter)")
		}
		res, err := polynomial.NonlinearShootingString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("nonlinear_shooting("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "orthogonal_least_squares":
		if len(args) < 4 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: orthogonal_least_squares(f, a, b, n[, w[, var]])")
		}
		res, err := polynomial.OrthogonalLeastSquaresString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_least_squares("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "discrete_least_squares":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: discrete_least_squares(x, y, n[, var])")
		}
		res, err := polynomial.DiscreteLeastSquaresString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("discrete_least_squares("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "chebyshev_t":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: chebyshev_t(n[, var])")
		}
		res, err := polynomial.ChebyshevPolynomialString(args[0], false, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("chebyshev_t("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "chebyshev_monic":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: chebyshev_monic(n[, var])")
		}
		res, err := polynomial.ChebyshevPolynomialString(args[0], true, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("chebyshev_monic("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "chebyshev_economize":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: chebyshev_economize(poly, tol[, base_err[, var]])")
		}
		res, err := polynomial.ChebyshevEconomizeString(args[0], args[1], args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("chebyshev_economize("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "pade_approx":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: pade_approx(f, n, m[, var])")
		}
		res, err := polynomial.PadeApproximationString(args[0], args[1], args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pade_approx("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "chebyshev_rational_approx":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: chebyshev_rational_approx(f, n, m[, var])")
		}
		res, err := polynomial.ChebyshevRationalApproximationString(args[0], args[1], args[2], decimalPlaces, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("chebyshev_rational_approx("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "trig_least_squares":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: trig_least_squares(f, n[, a, b[, var]])")
		}
		res, err := polynomial.TrigLeastSquaresString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("trig_least_squares("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "trig_least_squares_discrete":
		if len(args) < 5 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: trig_least_squares_discrete(f, a, b, m, n[, var])")
		}
		res, err := polynomial.TrigLeastSquaresDiscreteString(args[0], args[1], args[2], args[3], args[4], decimalPlaces, args[5:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("trig_least_squares_discrete("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rayleigh_ritz_linear":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: rayleigh_ritz_linear(p, q, f, nodes[, var])")
		}
		res, err := polynomial.RayleighRitzLinearString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_ritz_linear("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "rayleigh_ritz_cubic_spline":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: rayleigh_ritz_cubic_spline(p, q, f, n[, var])")
		}
		res, err := polynomial.RayleighRitzCubicSplineString(args[0], args[1], args[2], args[3], decimalPlaces, args[4:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rayleigh_ritz_cubic_spline("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "heat_backward":
		if len(args) < 6 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: heat_backward(f, l, T, alpha, m, N[, var])")
		}
		res, err := polynomial.HeatBackwardString(args[0], args[1], args[2], args[3], args[4], args[5], decimalPlaces, args[6:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("heat_backward("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "heat_forward":
		if len(args) < 6 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: heat_forward(f, l, T, alpha, m, N[, var])")
		}
		res, err := polynomial.HeatForwardString(args[0], args[1], args[2], args[3], args[4], args[5], decimalPlaces, args[6:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("heat_forward("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "crank_nicolson":
		if len(args) < 6 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: crank_nicolson(f, l, T, alpha, m, N[, var])")
		}
		res, err := polynomial.HeatCrankNicolsonString(args[0], args[1], args[2], args[3], args[4], args[5], decimalPlaces, args[6:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("crank_nicolson("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "wave_equation_fd":
		if len(args) < 7 || len(args) > 8 {
			return "", true, fmt.Errorf("usage: wave_equation_fd(f, g, l, T, alpha, m, N[, var])")
		}
		res, err := polynomial.WaveEquationFDString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], decimalPlaces, args[7:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wave_equation_fd("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "finite_element_pde":
		if len(args) != 11 {
			return "", true, fmt.Errorf("usage: finite_element_pde(p,q,r,f,g,g1,g2,nodes,triangles,s1_nodes,s2_edges)")
		}
		res, err := polynomial.FiniteElementPDEString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("finite_element_pde("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "poisson_fd":
		if len(args) < 11 || len(args) > 13 {
			return "", true, fmt.Errorf("usage: poisson_fd(f,g_left,g_right,g_bottom,g_top,a,b,c,d,n,m[,tol[,N]])")
		}
		res, err := polynomial.PoissonFDString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8], args[9], args[10], decimalPlaces, args[11:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_fd("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "power_method":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: power_method(matrix, vector[, tol[, max_iter]])")
		}
		res, err := polynomial.PowerMethodString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("power_method("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "symmetric_power_method":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: symmetric_power_method(matrix, vector[, tol[, max_iter]])")
		}
		res, err := polynomial.SymmetricPowerMethodString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("symmetric_power_method("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "inverse_power_method":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: inverse_power_method(matrix, vector[, tol[, max_iter]])")
		}
		res, err := polynomial.InversePowerMethodString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("inverse_power_method("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "power_method_aitken":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: power_method_aitken(matrix, vector[, tol[, max_iter]])")
		}
		res, err := polynomial.PowerMethodAitkenString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("power_method_aitken("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "symmetric_power_method_aitken":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: symmetric_power_method_aitken(matrix, vector[, tol[, max_iter]])")
		}
		res, err := polynomial.SymmetricPowerMethodAitkenString(args[0], args[1], decimalPlaces, args[2:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("symmetric_power_method_aitken("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "householder_tridiagonal":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: householder_tridiagonal(matrix)")
		}
		res, err := polynomial.HouseholderTridiagonalString(args[0], decimalPlaces)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("householder_tridiagonal("+args[0]+")", res, outputSyntax)

	case "qr_eigenvalues":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: qr_eigenvalues(matrix[, tol[, max_iter]])")
		}
		res, err := polynomial.QREigenvaluesString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("qr_eigenvalues("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "svd":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: svd(matrix[, tol[, max_iter]])")
		}
		res, err := polynomial.SVDString(args[0], decimalPlaces, args[1:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("svd("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "kummer_route_corpus", "kummer_corpus":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: %s()", name)
		}
		return fmt.Sprintf("%s() = %s", name, polynomial.KummerRouteCorpusString()), true, nil

	case "kummer_recurrences":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: kummer_recurrences(a, b, x)")
		}
		res, err := polynomial.KummerRecurrencesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("kummer_recurrences("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "tricomi_recurrences":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: tricomi_recurrences(a, b, x)")
		}
		res, err := polynomial.TricomiRecurrencesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("tricomi_recurrences("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "kummer_addition":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: kummer_addition(a, b, x, y)")
		}
		res, err := polynomial.KummerAdditionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("kummer_addition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "tricomi_addition":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: tricomi_addition(a, b, x, y)")
		}
		res, err := polynomial.TricomiAdditionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("tricomi_addition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "kummer_multiplication":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: kummer_multiplication(a, b, x, y)")
		}
		res, err := polynomial.KummerMultiplicationString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("kummer_multiplication("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "tricomi_multiplication":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: tricomi_multiplication(a, b, x, y)")
		}
		res, err := polynomial.TricomiMultiplicationString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("tricomi_multiplication("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_m_recurrences":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: whittaker_m_recurrences(k, m, x)")
		}
		res, err := polynomial.WhittakerMRecurrencesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_m_recurrences("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_w_recurrences":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: whittaker_w_recurrences(k, m, x)")
		}
		res, err := polynomial.WhittakerWRecurrencesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_w_recurrences("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_m_addition":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: whittaker_m_addition(k, m, x, y)")
		}
		res, err := polynomial.WhittakerMAdditionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_m_addition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_w_addition":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: whittaker_w_addition(k, m, x, y)")
		}
		res, err := polynomial.WhittakerWAdditionString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_w_addition("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_m_multiplication":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: whittaker_m_multiplication(k, m, x, y)")
		}
		res, err := polynomial.WhittakerMMultiplicationString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_m_multiplication("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "whittaker_w_multiplication":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: whittaker_w_multiplication(k, m, x, y)")
		}
		res, err := polynomial.WhittakerWMultiplicationString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("whittaker_w_multiplication("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bernoulli":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: bernoulli(n) or bernoulli(start, end)")
		}
		if len(args) == 1 {
			res, err := polynomial.BernoulliString(args[0])
			if err != nil {
				return "", true, err
			}
			return handledAssignmentRepl("bernoulli("+args[0]+")", res, outputSyntax)
		}
		res, err := polynomial.BernoulliRangeString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bernoulli("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "bernoulli_poly":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: bernoulli_poly(n[, var])")
		}
		if len(args) == 1 {
			res, err := polynomial.BernoulliPolynomialString(args[0])
			if err != nil {
				return "", true, err
			}
			return handledAssignmentRepl("bernoulli_poly("+args[0]+")", res, outputSyntax)
		}
		varName, err := parseStandaloneVariableRepl(args[1], "bernoulli_poly")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.BernoulliPolynomialString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bernoulli_poly("+args[0]+", "+varName+")", res, outputSyntax)

	case "arg":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: arg(expr)")
		}
		res, err := polynomial.ComplexArgString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("arg("+args[0]+")", res, outputSyntax)

	case "re":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: re(expr)")
		}
		res, err := polynomial.ComplexRealPartString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("re("+args[0]+")", res, outputSyntax)

	case "im":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: im(expr)")
		}
		res, err := polynomial.ComplexImagPartString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("im("+args[0]+")", res, outputSyntax)

	case "complex_diff":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: complex_diff(expr, z)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "complex_diff")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ComplexDifferentiateString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("complex_diff("+args[0]+", "+varName+")", res, outputSyntax)

	case "complex_diff_info":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: complex_diff_info(expr, z)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "complex_diff_info")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ComplexDifferentiateInfoString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("complex_diff_info("+args[0]+", "+varName+")", res, outputSyntax)

	case "cr_test":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: cr_test(expr, z[, point])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "cr_test")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.CRTestString(args[0], varName, args[2])
		} else {
			res, err = polynomial.CRTestString(args[0], varName)
		}
		if err != nil {
			return "", true, err
		}
		if len(args) == 3 {
			return handledAssignmentRepl("cr_test("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)
		}
		return handledAssignmentRepl("cr_test("+args[0]+", "+varName+")", res, outputSyntax)

	case "is_holomorphic":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: is_holomorphic(expr, z[, point])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "is_holomorphic")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.HolomorphicString(args[0], varName, args[2])
		} else {
			res, err = polynomial.HolomorphicString(args[0], varName)
		}
		if err != nil {
			return "", true, err
		}
		if len(args) == 3 {
			return handledAssignmentRepl("is_holomorphic("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)
		}
		return handledAssignmentRepl("is_holomorphic("+args[0]+", "+varName+")", res, outputSyntax)

	case "is_analytic":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: is_analytic(expr, z[, point])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "is_analytic")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.AnalyticString(args[0], varName, args[2])
		} else {
			res, err = polynomial.AnalyticString(args[0], varName)
		}
		if err != nil {
			return "", true, err
		}
		if len(args) == 3 {
			return handledAssignmentRepl("is_analytic("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)
		}
		return handledAssignmentRepl("is_analytic("+args[0]+", "+varName+")", res, outputSyntax)

	case "is_differentiable":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: is_differentiable(expr, z, point)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "is_differentiable")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DifferentiableAtString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_differentiable("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	case "line_path":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: line_path(alpha, beta)")
		}
		res, err := polynomial.LinePathString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("line_path("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "segment_path":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: segment_path(alpha, beta)")
		}
		res, err := polynomial.SegmentPathString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("segment_path("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "circle_path":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: circle_path(center, radius)")
		}
		res, err := polynomial.CirclePathString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("circle_path("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "arc_path":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: arc_path(center, radius, start, end)")
		}
		res, err := polynomial.ArcPathString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("arc_path("+args[0]+", "+args[1]+", "+args[2]+", "+args[3]+")", res, outputSyntax)

	case "ellipse_path":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: ellipse_path(a, b)")
		}
		res, err := polynomial.EllipsePathString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ellipse_path("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "parabola_path":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: parabola_path(a)")
		}
		res, err := polynomial.ParabolaPathString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("parabola_path("+args[0]+")", res, outputSyntax)

	case "hyperbola_path":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: hyperbola_path(a, b)")
		}
		res, err := polynomial.HyperbolaPathString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hyperbola_path("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "image_path":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: image_path(f(z), gamma(t), z, t)")
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], "image_path")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[3], "image_path")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ImagePathString(args[0], args[1], mapVar, param)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("image_path("+args[0]+", "+args[1]+", "+mapVar+", "+param+")", res, outputSyntax)

	case "path_int":
		if len(args) != 4 && len(args) != 6 {
			return "", true, fmt.Errorf("usage: path_int(f(z), gamma(t), z, t[, a, b])")
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], "path_int")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[3], "path_int")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 6 {
			res, err = polynomial.PathIntegralString(args[0], args[1], mapVar, param, args[4], args[5])
		} else {
			res, err = polynomial.PathIntegralString(args[0], args[1], mapVar, param)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("path_int("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "contour_int":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: contour_int(f(z), Gamma, z, t)")
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], "contour_int")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[3], "contour_int")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ContourIntegralString(args[0], args[1], mapVar, param)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("contour_int("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "path_length":
		if len(args) != 2 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: path_length(gamma(t), t[, a, b])")
		}
		param, err := parseStandaloneVariableRepl(args[1], "path_length")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 4 {
			res, err = polynomial.PathLengthString(args[0], param, args[2], args[3])
		} else {
			res, err = polynomial.PathLengthString(args[0], param)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("path_length("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "contour_length":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: contour_length(Gamma, t)")
		}
		param, err := parseStandaloneVariableRepl(args[1], "contour_length")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ContourLengthString(args[0], param)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("contour_length("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "ml_bound":
		if len(args) != 5 && len(args) != 7 {
			return "", true, fmt.Errorf("usage: ml_bound(f(z), M, gamma(t), z, t[, a, b])")
		}
		mapVar, err := parseStandaloneVariableRepl(args[3], "ml_bound")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[4], "ml_bound")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 7 {
			res, err = polynomial.MLBoundString(args[0], args[1], args[2], mapVar, param, args[5], args[6])
		} else {
			res, err = polynomial.MLBoundString(args[0], args[1], args[2], mapVar, param)
		}
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ml_bound("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "contour_bound":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: contour_bound(f(z), M, Gamma, z, t)")
		}
		mapVar, err := parseStandaloneVariableRepl(args[3], "contour_bound")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[4], "contour_bound")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ContourBoundString(args[0], args[1], args[2], mapVar, param)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("contour_bound("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "path_tangent":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: path_tangent(gamma(t), t, c)")
		}
		param, err := parseStandaloneVariableRepl(args[1], "path_tangent")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PathTangentString(args[0], param, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("path_tangent("+args[0]+", "+param+", "+args[2]+")", res, outputSyntax)

	case "path_angle":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: path_angle(gamma1, gamma2, t1, t2, c1, c2)")
		}
		param1, err := parseStandaloneVariableRepl(args[2], "path_angle")
		if err != nil {
			return "", true, err
		}
		param2, err := parseStandaloneVariableRepl(args[3], "path_angle")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PathAngleString(args[0], args[1], param1, param2, args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("path_angle("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "image_tangent":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: image_tangent(f(z), gamma(t), z, t, c)")
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], "image_tangent")
		if err != nil {
			return "", true, err
		}
		param, err := parseStandaloneVariableRepl(args[3], "image_tangent")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ImageTangentString(args[0], args[1], mapVar, param, args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("image_tangent("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: mobius(a, b, c, d, z)")
		}
		res, err := polynomial.MobiusString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mobius("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius_inverse":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: mobius_inverse(a, b, c, d, w)")
		}
		res, err := polynomial.MobiusInverseString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mobius_inverse("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius_compose":
		if len(args) != 9 {
			return "", true, fmt.Errorf("usage: mobius_compose(a1, b1, c1, d1, a2, b2, c2, d2, z)")
		}
		res, err := polynomial.MobiusComposeString(args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mobius_compose("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cross_ratio":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: cross_ratio(z1, z2, z3, z4)")
		}
		res, err := polynomial.CrossRatioString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cross_ratio("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius_from_points":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: mobius_from_points(z1, z2, z3, w1, w2, w3, z)")
		}
		res, err := polynomial.MobiusFromPointsString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mobius_from_points("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "circle_image":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: circle_image(a, b, c, d, center, radius)")
		}
		res, err := polynomial.CircleImageString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("circle_image("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "line_image":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: line_image(a, b, c, d, alpha, beta)")
		}
		res, err := polynomial.LineImageString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("line_image("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mobius_fixed_points":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: mobius_fixed_points(a, b, c, d)")
		}
		res, err := polynomial.MobiusFixedPointsString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mobius_fixed_points("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "schwarz_christoffel", "sc_map":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: %s([u_i], [alpha_i], w[, A[, B[, w0]]])", name)
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], mapVar}
		renderArgs = append(renderArgs, args[3:]...)
		res, err := polynomial.SchwarzChristoffelString(args[0], args[1], mapVar, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "schwarz_christoffel_derivative", "sc_derivative":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s([u_i], [alpha_i], w[, A])", name)
		}
		mapVar, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], mapVar}
		renderArgs = append(renderArgs, args[3:]...)
		res, err := polynomial.SchwarzChristoffelDerivativeString(args[0], args[1], mapVar, args[3:]...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "poisson_kernel_disk":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: poisson_kernel_disk(R, r, theta, phi)")
		}
		phiVar, err := parseStandaloneVariableRepl(args[3], "poisson_kernel_disk")
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2], phiVar}
		res, err := polynomial.PoissonKernelDiskString(args[0], args[1], args[2], phiVar)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_kernel_disk("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "poisson_integral":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: poisson_integral(g(phi), R, r, theta, phi)")
		}
		phiVar, err := parseStandaloneVariableRepl(args[4], "poisson_integral")
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2], args[3], phiVar}
		res, err := polynomial.PoissonIntegralString(args[0], args[1], args[2], args[3], phiVar)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poisson_integral("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "dirichlet_disk_solve":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: dirichlet_disk_solve(g(phi), R, r, theta, phi)")
		}
		phiVar, err := parseStandaloneVariableRepl(args[4], "dirichlet_disk_solve")
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2], args[3], phiVar}
		res, err := polynomial.DirichletDiskSolveString(args[0], args[1], args[2], args[3], phiVar)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_disk_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "dirichlet_conformal_disk":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: dirichlet_conformal_disk(f(z), g(phi), rho, tau, phi)")
		}
		phiVar, err := parseStandaloneVariableRepl(args[4], "dirichlet_conformal_disk")
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2], args[3], phiVar}
		res, err := polynomial.ConformalDirichletDiskString(args[0], args[1], args[2], args[3], phiVar)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_conformal_disk("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "greens_function_disk":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: greens_function_disk(R, z, z0)")
		}
		res, err := polynomial.GreensFunctionDiskString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("greens_function_disk("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "dirichlet_semidisk_example":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: dirichlet_semidisk_example()")
		}
		res, err := polynomial.DirichletSemidiskExampleString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_semidisk_example()", res, outputSyntax)

	case "complex_potential":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: complex_potential(flow, z)")
		}
		res, err := polynomial.ComplexPotentialString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("complex_potential("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "velocity_from_potential":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: velocity_from_potential(Omega, z)")
		}
		res, err := polynomial.VelocityFromPotentialString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("velocity_from_potential("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "velocity_potential":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: velocity_potential(flow, z)")
		}
		res, err := polynomial.VelocityPotentialString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("velocity_potential("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stream_function":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: stream_function(flow, z)")
		}
		res, err := polynomial.StreamFunctionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stream_function("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "uniform_flow":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: uniform_flow(U, alpha, z)")
		}
		res, err := polynomial.UniformFlowString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("uniform_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "source_flow":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: source_flow(k, z0, z)")
		}
		res, err := polynomial.SourceFlowString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("source_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "sink_flow":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: sink_flow(k, z0, z)")
		}
		res, err := polynomial.SinkFlowString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sink_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "vortex_flow":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: vortex_flow(k, z0, z)")
		}
		res, err := polynomial.VortexFlowString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("vortex_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "doublet_flow":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: doublet_flow(k, z0, z)")
		}
		res, err := polynomial.DoubletFlowString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("doublet_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "superpose_flows":
		if len(args) == 0 {
			return "", true, fmt.Errorf("usage: superpose_flows(f1, f2, ...)")
		}
		res, err := polynomial.SuperposeFlowsString(args...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("superpose_flows("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "flow_map":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: flow_map(Omega, map, z)")
		}
		res, err := polynomial.FlowMapString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("flow_map("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "cylinder_flow":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: cylinder_flow(a, U, c, z)")
		}
		res, err := polynomial.CylinderFlowString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cylinder_flow("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joukowski":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: joukowski(z)")
		}
		res, err := polynomial.JoukowskiString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joukowski("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "joukowski_inverse":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: joukowski_inverse(w)")
		}
		res, err := polynomial.JoukowskiInverseString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("joukowski_inverse("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "quadratic_normal_form":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: quadratic_normal_form(a, b, c[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "quadratic_normal_form")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.QuadraticNormalFormString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("quadratic_normal_form("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "quadratic_conjugacy":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: quadratic_conjugacy(a, b, c[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "quadratic_conjugacy")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.QuadraticConjugacyString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("quadratic_conjugacy("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "escape_radius":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: escape_radius(c)")
		}
		res, err := polynomial.EscapeRadiusString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("escape_radius("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "orbit":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: orbit(expr, z0, n[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "orbit")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.OrbitString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("orbit("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "iterate":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: iterate(expr, z0, n[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "iterate")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.IterateString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("iterate("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "fixed_points":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: fixed_points(expr[, z])")
		}
		varName := "z"
		if len(args) == 2 {
			parsedVar, err := parseStandaloneVariableRepl(args[1], "fixed_points")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.FixedPointsString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0]}
		if len(args) == 2 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("fixed_points("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "periodic_points":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: periodic_points(expr[, z], p)")
		}
		varName := "z"
		period := args[len(args)-1]
		callArgs := []string{args[0]}
		if len(args) == 3 {
			parsedVar, err := parseStandaloneVariableRepl(args[1], "periodic_points")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
			callArgs = append(callArgs, varName)
		}
		callArgs = append(callArgs, period)
		res, err := polynomial.PeriodicPointsString(args[0], varName, period)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("periodic_points("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "cycle_multiplier":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: cycle_multiplier(expr, z0, p[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "cycle_multiplier")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.CycleMultiplierString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("cycle_multiplier("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "cycle_type":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: cycle_type(expr, z0, p[, z])")
		}
		varName := "z"
		if len(args) == 4 {
			parsedVar, err := parseStandaloneVariableRepl(args[3], "cycle_type")
			if err != nil {
				return "", true, err
			}
			varName = parsedVar
		}
		res, err := polynomial.CycleTypeString(args[0], args[1], args[2], varName)
		if err != nil {
			return "", true, err
		}
		callArgs := []string{args[0], args[1], args[2]}
		if len(args) == 4 {
			callArgs = append(callArgs, varName)
		}
		return handledAssignmentRepl("cycle_type("+strings.Join(callArgs, ", ")+")", res, outputSyntax)

	case "mandelbrot_escape_time":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mandelbrot_escape_time(c, n)")
		}
		res, err := polynomial.MandelbrotEscapeTimeString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mandelbrot_escape_time("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mandelbrot_member":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mandelbrot_member(c, n)")
		}
		res, err := polynomial.MandelbrotMemberString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mandelbrot_member("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "julia_orbit":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: julia_orbit(c, z0, n)")
		}
		res, err := polynomial.JuliaOrbitString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("julia_orbit("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "julia_backward_iterates":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: julia_backward_iterates(c, z0, depth)")
		}
		res, err := polynomial.JuliaBackwardIteratesString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("julia_backward_iterates("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gamma_poles":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: gamma_poles()")
		}
		res, err := polynomial.GammaPolesString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gamma_poles()", res, outputSyntax)

	case "gamma_residue":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: gamma_residue(n)")
		}
		res, err := polynomial.GammaResidueString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gamma_residue("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gamma_reflection":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: gamma_reflection(z)")
		}
		res, err := polynomial.GammaReflectionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gamma_reflection("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gamma_recurrence":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: gamma_recurrence(z, n)")
		}
		res, err := polynomial.GammaRecurrenceString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gamma_recurrence("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "zeta_functional_equation":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: zeta_functional_equation(z)")
		}
		res, err := polynomial.ZetaFunctionalEquationString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("zeta_functional_equation("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "zeta_trivial_zeros":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: zeta_trivial_zeros()")
		}
		res, err := polynomial.ZetaTrivialZerosString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("zeta_trivial_zeros()", res, outputSyntax)

	case "zeta_even_value":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: zeta_even_value(n)")
		}
		res, err := polynomial.ZetaEvenValueString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("zeta_even_value("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "zeta_related_data", "zeta_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: %s([name|list])", name)
		}
		res, err := polynomial.ZetaRelatedDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := name + "()"
		if len(args) == 1 {
			render = name + "(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "winding_number":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: winding_number(gamma(t), t, point)")
		}
		param, err := parseStandaloneVariableRepl(args[1], "winding_number")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.WindingNumberString(args[0], param, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("winding_number("+args[0]+", "+param+", "+args[2]+")", res, outputSyntax)

	case "domain":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: domain(expr, var)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "domain")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DomainString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("domain("+args[0]+", "+varName+")", res, outputSyntax)

	case "set_props":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: set_props(set)")
		}
		res, err := polynomial.ComplexSetPropertiesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("set_props("+args[0]+")", res, outputSyntax)

	case "is_open", "is_closed", "is_bounded", "is_connected", "is_region", "is_compact":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: %s(set)", name)
		}
		prop := strings.TrimPrefix(name, "is_")
		res, err := polynomial.ComplexSetPredicateString(args[0], prop)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+")", res, outputSyntax)

	case "continuous":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: continuous(expr, var[, point])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "continuous")
		if err != nil {
			return "", true, err
		}
		var res string
		if len(args) == 3 {
			res, err = polynomial.ContinuityString(args[0], varName, args[2])
		} else {
			res, err = polynomial.ContinuityString(args[0], varName)
		}
		if err != nil {
			return "", true, err
		}
		if len(args) == 3 {
			return handledAssignmentRepl("continuous("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)
		}
		return handledAssignmentRepl("continuous("+args[0]+", "+varName+")", res, outputSyntax)

	case "is_conformal":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: is_conformal(f, z, a)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "is_conformal")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.IsConformalString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("is_conformal("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	case "bounded_on":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bounded_on(expr, set, var)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "bounded_on")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ComplexBoundedOnString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bounded_on("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "abs":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: abs(expr)")
		}
		res, err := polynomial.AbsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("abs("+args[0]+")", res, outputSyntax)

	case "sgn", "sign":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: sgn(expr)")
		}
		res, err := polynomial.SignString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sgn("+args[0]+")", res, outputSyntax)

	case "modulus":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: modulus(expr)")
		}
		res, err := polynomial.ModulusString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("modulus("+args[0]+")", res, outputSyntax)

	case "polar":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: polar(expr)")
		}
		res, err := polynomial.PolarString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("polar("+args[0]+")", res, outputSyntax)

	case "root":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: root(expr, n)")
		}
		res, err := polynomial.RootString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("root("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "roots":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: roots(expr, n)")
		}
		res, err := polynomial.RootsString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("roots("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "roots_unity":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: roots_unity(n)")
		}
		res, err := polynomial.RootsOfUnityString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("roots_unity("+args[0]+")", res, outputSyntax)

	case "cyclotomic":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: cyclotomic(n[, var])")
		}
		varName := "x"
		if len(args) == 2 {
			var err error
			varName, err = parseStandaloneVariableRepl(args[1], "cyclotomic")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.CyclotomicString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		if len(args) == 2 {
			return handledAssignmentRepl("cyclotomic("+args[0]+", "+varName+")", res, outputSyntax)
		}
		return handledAssignmentRepl("cyclotomic("+args[0]+")", res, outputSyntax)

	case "groebner":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: groebner([p1, p2, ...], [x1, x2, ...], order)")
		}
		res, err := polynomial.GroebnerString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("groebner("+args[0]+", "+args[1]+", "+args[2]+")", res, outputSyntax)

	case "solve":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: solve([p1, p2, ...], [x1, x2, ...])")
		}
		res, err := polynomial.SolveString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("solve("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "decompose":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: decompose(expr, r[, var])")
		}
		varName := "x"
		if len(args) == 3 {
			var err error
			varName, err = parseStandaloneVariableRepl(args[2], "decompose")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.DecomposeString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		if len(args) == 3 {
			return handledAssignmentRepl("decompose("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)
		}
		return handledAssignmentRepl("decompose("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "series":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: series(expr, var, a, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SeriesString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("series("+args[0]+", "+varName+", "+args[2]+", "+args[3]+")", res, outputSyntax)

	case "inverse_series":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: inverse_series(expr, z, a, w, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "inverse_series")
		if err != nil {
			return "", true, err
		}
		targetVar, err := parseStandaloneVariableRepl(args[3], "inverse_series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.InverseSeriesString(args[0], varName, args[2], targetVar, args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("inverse_series("+strings.Join([]string{args[0], varName, args[2], targetVar, args[4]}, ", ")+")", res, outputSyntax)

	case "local_inverse":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: local_inverse(expr, z, a, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "local_inverse")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LocalInverseString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("local_inverse("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "laurent_series":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: laurent_series(expr, z, z0, left_order, right_order)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "laurent_series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LaurentSeriesString(args[0], varName, args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laurent_series("+strings.Join([]string{args[0], varName, args[2], args[3], args[4]}, ", ")+")", res, outputSyntax)

	case "laurent_annuli":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: laurent_annuli(expr, z, z0)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "laurent_annuli")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LaurentAnnuliString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laurent_annuli("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "laurent_series_on":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: laurent_series_on(expr, z, z0, inner, outer, left_order, right_order)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "laurent_series_on")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LaurentSeriesOnString(args[0], varName, args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laurent_series_on("+strings.Join([]string{args[0], varName, args[2], args[3], args[4], args[5], args[6]}, ", ")+")", res, outputSyntax)

	case "residue":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: residue(expr, z, z0)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "residue")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ResidueString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("residue("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "pole_order":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: pole_order(expr, z, z0)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "pole_order")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PoleOrderString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("pole_order("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "singularity_type":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: singularity_type(expr, z, z0)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "singularity_type")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SingularityTypeString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("singularity_type("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "principal_part":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: principal_part(expr, z, z0, k)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "principal_part")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.PrincipalPartString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("principal_part("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "series_coeff":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: series_coeff(expr, z, z0, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "series_coeff")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SeriesCoeffString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("series_coeff("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "laurent_coeff":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: laurent_coeff(expr, z, z0, n)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "laurent_coeff")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LaurentCoeffString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laurent_coeff("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "analytic_part":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: analytic_part(expr, z, z0, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "analytic_part")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AnalyticPartString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("analytic_part("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "singular_part":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: singular_part(expr, z, z0, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "singular_part")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SingularPartString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("singular_part("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "zero_order", "vanishing_order":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: %s(expr, z, z0)", name)
		}
		varName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ZeroOrderString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "count_zeros_disk", "count_zeros":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: %s(expr, z, center, radius)", name)
		}
		varName, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.CountZerosDiskString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "count_zeros_annulus":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: count_zeros_annulus(expr, z, center, inner, outer)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "count_zeros_annulus")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.CountZerosAnnulusString(args[0], varName, args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("count_zeros_annulus("+strings.Join([]string{args[0], varName, args[2], args[3], args[4]}, ", ")+")", res, outputSyntax)

	case "argument_principle":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: argument_principle(expr, z, center, radius)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "argument_principle")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ArgumentPrincipleString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("argument_principle("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "rouche_count":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: rouche_count(f, g, z, center, radius)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "rouche_count")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.RoucheCountString(args[0], args[1], varName, args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("rouche_count("+strings.Join([]string{args[0], args[1], varName, args[3], args[4]}, ", ")+")", res, outputSyntax)

	case "dominant_term_zeros":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: dominant_term_zeros(expr, z, center, radius)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "dominant_term_zeros")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DominantTermZerosString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dominant_term_zeros("+strings.Join([]string{args[0], varName, args[2], args[3]}, ", ")+")", res, outputSyntax)

	case "residue_integral":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: residue_integral(expr, x)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "residue_integral")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ResidueIntegralString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("residue_integral("+strings.Join([]string{args[0], varName}, ", ")+")", res, outputSyntax)

	case "residue_sum":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: residue_sum(phi, z)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "residue_sum")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ResidueSumString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("residue_sum("+strings.Join([]string{args[0], varName}, ", ")+")", res, outputSyntax)

	case "residue_sum_alt":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: residue_sum_alt(phi, z)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "residue_sum_alt")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ResidueSumAltString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("residue_sum_alt("+strings.Join([]string{args[0], varName}, ", ")+")", res, outputSyntax)

	case "legendre_p":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: legendre_p(n[, x])")
		}
		varName := "x"
		if len(args) == 2 {
			var err error
			varName, err = parseStandaloneVariableRepl(args[1], "legendre_p")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LegendrePString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) == 2 {
			renderArgs = append(renderArgs, varName)
		}
		return handledAssignmentRepl("legendre_p("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "associated_legendre":
		if len(args) != 2 && len(args) != 3 {
			return "", true, fmt.Errorf("usage: associated_legendre(n, m[, x])")
		}
		varName := "x"
		if len(args) == 3 {
			var err error
			varName, err = parseStandaloneVariableRepl(args[2], "associated_legendre")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.AssociatedLegendreString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1]}
		if len(args) == 3 {
			renderArgs = append(renderArgs, varName)
		}
		return handledAssignmentRepl("associated_legendre("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "harmonic_dimension":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: harmonic_dimension(k, n)")
		}
		res, err := polynomial.HarmonicDimensionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("harmonic_dimension("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "harmonic_polynomial_data", "is_harmonic_polynomial":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: harmonic_polynomial_data(expr, [vars])")
		}
		res, err := polynomial.HarmonicPolynomialDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "spherical_harmonic":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: spherical_harmonic(l, m[, theta[, phi]])")
		}
		optionalAngles := make([]string, 0, 2)
		for i := 2; i < len(args); i++ {
			angleName, err := parseStandaloneVariableRepl(args[i], "spherical_harmonic")
			if err != nil {
				return "", true, err
			}
			optionalAngles = append(optionalAngles, angleName)
		}
		res, err := polynomial.SphericalHarmonicString(args[0], args[1], optionalAngles...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{args[0], args[1]}, optionalAngles...)
		return handledAssignmentRepl("spherical_harmonic("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "spherical_harmonic_data":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: spherical_harmonic_data(l, m[, theta[, phi]])")
		}
		optionalAngles := make([]string, 0, 2)
		for i := 2; i < len(args); i++ {
			angleName, err := parseStandaloneVariableRepl(args[i], "spherical_harmonic_data")
			if err != nil {
				return "", true, err
			}
			optionalAngles = append(optionalAngles, angleName)
		}
		res, err := polynomial.SphericalHarmonicDataString(args[0], args[1], optionalAngles...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{args[0], args[1]}, optionalAngles...)
		return handledAssignmentRepl("spherical_harmonic_data("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "spherical_orthogonality":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: spherical_orthogonality(k, n)")
		}
		res, err := polynomial.SphericalOrthogonalityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_orthogonality("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "spherical_orthogonal_action":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: spherical_orthogonal_action(k, n)")
		}
		res, err := polynomial.SphericalOrthogonalActionString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_orthogonal_action("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "spherical_addition_theorem":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: spherical_addition_theorem(l)")
		}
		res, err := polynomial.SphericalAdditionTheoremString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_addition_theorem("+args[0]+")", res, outputSyntax)

	case "funk_hecke_formula":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: funk_hecke_formula(k, n)")
		}
		res, err := polynomial.FunkHeckeFormulaString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("funk_hecke_formula("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "spherical_poisson_kernel":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: spherical_poisson_kernel(n)")
		}
		res, err := polynomial.SphericalPoissonKernelString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_poisson_kernel("+args[0]+")", res, outputSyntax)

	case "spherical_dirichlet_formula":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: spherical_dirichlet_formula(n)")
		}
		res, err := polynomial.SphericalDirichletFormulaString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_dirichlet_formula("+args[0]+")", res, outputSyntax)

	case "spherical_fourier_transform":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: spherical_fourier_transform(k, n)")
		}
		res, err := polynomial.SphericalFourierTransformFormulaString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_fourier_transform("+strings.Join([]string{args[0], args[1]}, ", ")+")", res, outputSyntax)

	case "spherical_gaussian_fourier_eigen":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: spherical_gaussian_fourier_eigen(k)")
		}
		res, err := polynomial.SphericalGaussianFourierEigenString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_gaussian_fourier_eigen("+args[0]+")", res, outputSyntax)

	case "su2_representation_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: su2_representation_data(ell)")
		}
		res, err := polynomial.SU2RepresentationDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("su2_representation_data("+args[0]+")", res, outputSyntax)

	case "dirichlet_beta_integral":
		if len(args) < 2 {
			return "", true, fmt.Errorf("usage: dirichlet_beta_integral(alpha0, alpha1[, ...])")
		}
		res, err := polynomial.DirichletBetaIntegralString(args...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dirichlet_beta_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "selberg_integral":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: selberg_integral(n, alpha, beta, gamma)")
		}
		res, err := polynomial.SelbergIntegralString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("selberg_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "selberg_recurrence_data":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: selberg_recurrence_data(n, alpha, beta, gamma)")
		}
		res, err := polynomial.SelbergRecurrenceDataString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("selberg_recurrence_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "selberg_anderson_data":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: selberg_anderson_data()")
		}
		res := polynomial.SelbergAndersonProofDataString()
		return handledAssignmentRepl("selberg_anderson_data()", res, outputSyntax)

	case "aomoto_integral":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: aomoto_integral(n, k, alpha, beta, gamma)")
		}
		res, err := polynomial.AomotoIntegralString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("aomoto_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "aomoto_extension":
		if len(args) != 7 {
			return "", true, fmt.Errorf("usage: aomoto_extension(n, j, k, ell, alpha, beta, gamma)")
		}
		res, err := polynomial.AomotoExtensionString(args[0], args[1], args[2], args[3], args[4], args[5], args[6])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("aomoto_extension("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "laguerre_selberg_integral":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: laguerre_selberg_integral(n, k, alpha, gamma)")
		}
		res, err := polynomial.LaguerreSelbergIntegralString(args[0], args[1], args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laguerre_selberg_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "mehta_dyson_integral":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: mehta_dyson_integral(n, gamma)")
		}
		res, err := polynomial.MehtaDysonIntegralString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("mehta_dyson_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "selberg_simplex_integral":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: selberg_simplex_integral(n, k, alpha, beta, gamma)")
		}
		res, err := polynomial.SelbergSimplexIntegralString(args[0], args[1], args[2], args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("selberg_simplex_integral("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "stieltjes_jacobi_equilibrium":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: stieltjes_jacobi_equilibrium(n, p, q)")
		}
		res, err := polynomial.StieltjesJacobiEquilibriumString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stieltjes_jacobi_equilibrium("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "jacobi_discriminant":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: jacobi_discriminant(n, alpha, beta)")
		}
		res, err := polynomial.JacobiDiscriminantString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_discriminant("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "laguerre_discriminant":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: laguerre_discriminant(n, alpha)")
		}
		res, err := polynomial.LaguerreDiscriminantString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laguerre_discriminant("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hermite_discriminant":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: hermite_discriminant(n)")
		}
		res, err := polynomial.HermiteDiscriminantString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hermite_discriminant("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "laguerre_l":
		if len(args) != 1 && len(args) != 2 {
			return "", true, fmt.Errorf("usage: laguerre_l(n[, x])")
		}
		varName := "x"
		if len(args) == 2 {
			var err error
			varName, err = parseStandaloneVariableRepl(args[1], "laguerre_l")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LaguerreLString(args[0], varName)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) == 2 {
			renderArgs = append(renderArgs, varName)
		}
		return handledAssignmentRepl("laguerre_l("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "besselj_series":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: besselj_series(nu, x, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "besselj_series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.BesselJSeriesString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("besselj_series("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "bessely_series":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bessely_series(n, x, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "bessely_series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.BesselYSeriesString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bessely_series("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "bessel_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bessel_data(kind, nu, z)")
		}
		res, err := polynomial.BesselFamilyDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bessel_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "parabolic_cylinder_data":
		if len(args) > 3 {
			return "", true, fmt.Errorf("usage: parabolic_cylinder_data([U|V|D|W|list][, a_or_nu, z])")
		}
		res, err := polynomial.ParabolicCylinderDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "parabolic_cylinder_data()"
		if len(args) > 0 {
			render = "parabolic_cylinder_data(" + strings.Join(args, ", ") + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "struve_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: struve_data([H|K|L|M|list])")
		}
		res, err := polynomial.StruveFamilyDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "struve_data()"
		if len(args) == 1 {
			render = "struve_data(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "lommel_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: lommel_data([s|S|list])")
		}
		res, err := polynomial.LommelFamilyDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "lommel_data()"
		if len(args) == 1 {
			render = "lommel_data(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "anger_weber_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: anger_weber_data([J|E|A|list])")
		}
		res, err := polynomial.AngerWeberFamilyDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "anger_weber_data()"
		if len(args) == 1 {
			render = "anger_weber_data(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "bessel_asymptotic":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: bessel_asymptotic(kind, nu, z)")
		}
		res, err := polynomial.BesselAsymptoticString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bessel_asymptotic("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "bessel_zero_data":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: bessel_zero_data(kind, nu)")
		}
		res, err := polynomial.BesselZeroDataString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("bessel_zero_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "spherical_bessel_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: spherical_bessel_data(kind, n, z)")
		}
		res, err := polynomial.SphericalBesselDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("spherical_bessel_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "kelvin_data":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: kelvin_data(kind, nu, x)")
		}
		res, err := polynomial.KelvinFunctionDataString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("kelvin_data("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hankel_transform_data":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: hankel_transform_data(nu)")
		}
		res, err := polynomial.HankelTransformDataString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hankel_transform_data("+args[0]+")", res, outputSyntax)

	case "special_function_registry", "special_function_data":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: %s([name|list])", name)
		}
		res, err := polynomial.SpecialFunctionRegistryString(args...)
		if err != nil {
			return "", true, err
		}
		render := name + "()"
		if len(args) == 1 {
			render = name + "(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "special_function_strategy", "special_function_strategies":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: %s([name|list])", name)
		}
		res, err := polynomial.SpecialFunctionStrategyString(args...)
		if err != nil {
			return "", true, err
		}
		render := name + "()"
		if len(args) == 1 {
			render = name + "(" + args[0] + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "special_function_identity":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: special_function_identity(name, topic)")
		}
		res, err := polynomial.SpecialFunctionIdentityString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("special_function_identity("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "special_function_aliases":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: special_function_aliases(name)")
		}
		res, err := polynomial.SpecialFunctionAliasesString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("special_function_aliases("+args[0]+")", res, outputSyntax)

	case "frobenius_solve", "ode_series":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: %s(ode, y, x, x0, N)", name)
		}
		varName, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.FrobeniusSolveString(args[0], args[1], varName, args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+args[1]+", "+varName+", "+args[3]+", "+args[4]+")", res, outputSyntax)

	case "dsolve":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: dsolve(ode, y, x)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "dsolve")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DSolveString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("dsolve("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "ode_classify":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ode_classify(ode, y, x)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "ode_classify")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.ODEClassifyString(args[0], args[1], varName)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ode_classify("+args[0]+", "+args[1]+", "+varName+")", res, outputSyntax)

	case "special_ode_family":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: special_ode_family(name)")
		}
		res, err := polynomial.SpecialODEFamilyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("special_ode_family("+args[0]+")", res, outputSyntax)

	case "greens_function":
		if len(args) != 5 {
			return "", true, fmt.Errorf("usage: greens_function(L, bc, x, a, b)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "greens_function")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.GreensFunctionString(args[0], args[1], varName, args[3], args[4])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("greens_function("+strings.Join([]string{args[0], args[1], varName, args[3], args[4]}, ", ")+")", res, outputSyntax)

	case "sturm_liouville_solve":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: sturm_liouville_solve(L, w, bc, x, a, b)")
		}
		varName, err := parseStandaloneVariableRepl(args[3], "sturm_liouville_solve")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SturmLiouvilleSolveString(args[0], args[1], args[2], varName, args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("sturm_liouville_solve("+strings.Join([]string{args[0], args[1], args[2], varName, args[4], args[5]}, ", ")+")", res, outputSyntax)

	case "orthogonal_expand":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: orthogonal_expand(f, basis, x, a, b, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[2], "orthogonal_expand")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.OrthogonalExpandString(args[0], args[1], varName, args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_expand("+strings.Join([]string{args[0], args[1], varName, args[3], args[4], args[5]}, ", ")+")", res, outputSyntax)

	case "orthogonal_families":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: orthogonal_families()")
		}
		res, err := polynomial.OrthogonalPolynomialFamiliesString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_families()", res, outputSyntax)

	case "orthogonal_family":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_family(family)")
		}
		res, err := polynomial.OrthogonalPolynomialFamilyString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_family("+args[0]+")", res, outputSyntax)

	case "orthogonal_recurrence":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_recurrence(family)")
		}
		res, err := polynomial.OrthogonalPolynomialRecurrenceString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_recurrence("+args[0]+")", res, outputSyntax)

	case "orthogonal_orthogonality":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_orthogonality(family)")
		}
		res, err := polynomial.OrthogonalPolynomialOrthogonalityString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_orthogonality("+args[0]+")", res, outputSyntax)

	case "orthogonal_weight":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_weight(family)")
		}
		res, err := polynomial.OrthogonalPolynomialWeightString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_weight("+args[0]+")", res, outputSyntax)

	case "orthogonal_norm":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_norm(family)")
		}
		res, err := polynomial.OrthogonalPolynomialNormString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_norm("+args[0]+")", res, outputSyntax)

	case "orthogonal_derivative":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_derivative(family)")
		}
		res, err := polynomial.OrthogonalPolynomialDerivativeString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_derivative("+args[0]+")", res, outputSyntax)

	case "orthogonal_differential_equation":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_differential_equation(family)")
		}
		res, err := polynomial.OrthogonalPolynomialDifferentialEquationString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_differential_equation("+args[0]+")", res, outputSyntax)

	case "orthogonal_difference_equation":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_difference_equation(family)")
		}
		res, err := polynomial.OrthogonalPolynomialDifferenceEquationString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_difference_equation("+args[0]+")", res, outputSyntax)

	case "orthogonal_generating_function":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: orthogonal_generating_function(family)")
		}
		res, err := polynomial.OrthogonalPolynomialGeneratingFunctionString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("orthogonal_generating_function("+args[0]+")", res, outputSyntax)

	case "christoffel_darboux":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: christoffel_darboux([family])")
		}
		family := "general"
		if len(args) == 1 {
			family = args[0]
		}
		res, err := polynomial.OrthogonalPolynomialChristoffelDarbouxString(family)
		if err != nil {
			return "", true, err
		}
		render := "christoffel_darboux()"
		if len(args) == 1 {
			render = "christoffel_darboux(" + family + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "askey_scheme":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: askey_scheme()")
		}
		res, err := polynomial.OrthogonalPolynomialAskeySchemeString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("askey_scheme()", res, outputSyntax)

	case "op_application":
		if len(args) > 1 {
			return "", true, fmt.Errorf("usage: op_application([topic])")
		}
		topic := "all"
		if len(args) == 1 {
			topic = args[0]
		}
		res, err := polynomial.OrthogonalApplicationString(topic)
		if err != nil {
			return "", true, err
		}
		render := "op_application()"
		if len(args) == 1 {
			render = "op_application(" + topic + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "jacobi_connection_coeff":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: jacobi_connection_coeff(n, k, alpha, beta, gamma, delta)")
		}
		res, err := polynomial.JacobiConnectionCoeffString(args[0], args[1], args[2], args[3], args[4], args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("jacobi_connection_coeff("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gegenbauer_connection":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gegenbauer_connection(n, lambda, mu)")
		}
		res, err := polynomial.GegenbauerConnectionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gegenbauer_connection("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "laguerre_connection":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: laguerre_connection(n, beta, alpha)")
		}
		res, err := polynomial.LaguerreConnectionString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laguerre_connection("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "hermite_linearization":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: hermite_linearization(m, n)")
		}
		res, err := polynomial.HermiteLinearizationString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("hermite_linearization("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "gegenbauer_linearization":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: gegenbauer_linearization(m, n, lambda)")
		}
		res, err := polynomial.GegenbauerLinearizationString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("gegenbauer_linearization("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "wilson_recurrence_data":
		if len(args) > 4 {
			return "", true, fmt.Errorf("usage: wilson_recurrence_data([a, b, c, d])")
		}
		res, err := polynomial.WilsonRecurrenceDataString(args...)
		if err != nil {
			return "", true, err
		}
		render := "wilson_recurrence_data()"
		if len(args) > 0 {
			render = "wilson_recurrence_data(" + strings.Join(args, ", ") + ")"
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "ultraspherical_positive_sum":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: ultraspherical_positive_sum(n, nu, x)")
		}
		res, err := polynomial.UltrasphericalPositiveSumString(args[0], args[1], args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("ultraspherical_positive_sum("+strings.Join(args, ", ")+")", res, outputSyntax)

	case "vietoris_inequality_data":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: vietoris_inequality_data()")
		}
		res, err := polynomial.VietorisInequalityDataString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("vietoris_inequality_data()", res, outputSyntax)

	case "turan_theorem_data":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: turan_theorem_data()")
		}
		res, err := polynomial.TuranTheoremDataString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("turan_theorem_data()", res, outputSyntax)

	case "apery_zeta3_data":
		if len(args) != 0 {
			return "", true, fmt.Errorf("usage: apery_zeta3_data()")
		}
		res, err := polynomial.AperyZeta3DataString()
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("apery_zeta3_data()", res, outputSyntax)

	case "matching_polynomial":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: matching_polynomial(edge_list[, x])")
		}
		opts := []string{}
		render := "matching_polynomial(" + args[0] + ")"
		if len(args) == 2 {
			opts = append(opts, args[1])
			render = "matching_polynomial(" + args[0] + ", " + args[1] + ")"
		}
		res, err := polynomial.MatchingPolynomialString(args[0], opts...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(render, res, outputSyntax)

	case "fourier_legendre":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: fourier_legendre(f, x, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "fourier_legendre")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.FourierLegendreString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fourier_legendre("+strings.Join([]string{args[0], varName, args[2]}, ", ")+")", res, outputSyntax)

	case "fourier_bessel":
		if len(args) != 3 && len(args) != 4 {
			return "", true, fmt.Errorf("usage: fourier_bessel(f, x, N[, alpha])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "fourier_bessel")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.FourierBesselString(args[0], varName, args[2], args[3:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], varName, args[2]}
		if len(args) == 4 {
			renderArgs = append(renderArgs, args[3])
		}
		return handledAssignmentRepl("fourier_bessel("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "euler_maclaurin":
		if len(args) < 5 || len(args) > 7 {
			return "", true, fmt.Errorf("usage: euler_maclaurin(expr, var, a, n, N[, mode[, M]])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "euler_maclaurin")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.EulerMaclaurinString(args[0], varName, args[2], args[3], args[4], args[5:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], varName, args[2], args[3], args[4]}
		if len(args) > 5 {
			renderArgs = append(renderArgs, args[5:]...)
		}
		return handledAssignmentRepl("euler_maclaurin("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "stirling":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: stirling(expr, N)")
		}
		res, err := polynomial.StirlingString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("stirling("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "asymptotic":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: asymptotic(expr, var, inf, N)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "asymptotic")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.AsymptoticString(args[0], varName, args[2], args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("asymptotic("+args[0]+", "+varName+", "+args[2]+", "+args[3]+")", res, outputSyntax)

	case "watson_lemma":
		if len(args) != 6 {
			return "", true, fmt.Errorf("usage: watson_lemma(f, x, a, b, z, N)")
		}
		germVar, err := parseStandaloneVariableRepl(args[1], "watson_lemma")
		if err != nil {
			return "", true, err
		}
		asymVar, err := parseStandaloneVariableRepl(args[4], "watson_lemma")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.WatsonLemmaString(args[0], germVar, args[2], args[3], asymVar, args[5])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("watson_lemma("+args[0]+", "+germVar+", "+args[2]+", "+args[3]+", "+asymVar+", "+args[5]+")", res, outputSyntax)

	case "steepest_descent":
		if len(args) != 5 && len(args) != 6 {
			return "", true, fmt.Errorf("usage: steepest_descent(g, h, t, t0, z[, endpoint|interior])")
		}
		localVar, err := parseStandaloneVariableRepl(args[2], "steepest_descent")
		if err != nil {
			return "", true, err
		}
		asymVar, err := parseStandaloneVariableRepl(args[4], "steepest_descent")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SteepestDescentString(args[0], args[1], localVar, args[3], asymVar, args[5:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], localVar, args[3], asymVar}
		if len(args) == 6 {
			renderArgs = append(renderArgs, args[5])
		}
		return handledAssignmentRepl("steepest_descent("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "stationary_phase":
		if len(args) != 5 && len(args) != 6 {
			return "", true, fmt.Errorf("usage: stationary_phase(g, h, t, a, x[, endpoint|interior])")
		}
		localVar, err := parseStandaloneVariableRepl(args[2], "stationary_phase")
		if err != nil {
			return "", true, err
		}
		asymVar, err := parseStandaloneVariableRepl(args[4], "stationary_phase")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.StationaryPhaseString(args[0], args[1], localVar, args[3], asymVar, args[5:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], localVar, args[3], asymVar}
		if len(args) == 6 {
			renderArgs = append(renderArgs, args[5])
		}
		return handledAssignmentRepl("stationary_phase("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "besselj_stationary_phase", "stationary_phase_bessel":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: %s(n, x)", name)
		}
		res, err := polynomial.BesselJStationaryPhaseString(args[0], args[1])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl(name+"("+args[0]+", "+args[1]+")", res, outputSyntax)

	case "airy", "airy_ai":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: airy_ai(z[, N])")
		}
		res, err := polynomial.AiryAiString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		renderName := "airy_ai"
		if name == "airy" {
			renderName = "airy"
		}
		renderArgs := append([]string{args[0]}, args[1:]...)
		return handledAssignmentRepl(renderName+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "airy_bi":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: airy_bi(z[, N])")
		}
		res, err := polynomial.AiryBiString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{args[0]}, args[1:]...)
		return handledAssignmentRepl("airy_bi("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "fresnel_c":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: fresnel_c(x[, N])")
		}
		res, err := polynomial.FresnelCString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{args[0]}, args[1:]...)
		return handledAssignmentRepl("fresnel_c("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "fresnel_s":
		if len(args) < 1 || len(args) > 2 {
			return "", true, fmt.Errorf("usage: fresnel_s(x[, N])")
		}
		res, err := polynomial.FresnelSString(args[0], args[1:]...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{args[0]}, args[1:]...)
		return handledAssignmentRepl("fresnel_s("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "series_radius":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: series_radius(expr, var, a)")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "series_radius")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.SeriesRadiusString(args[0], varName, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("series_radius("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	case "series_radius_coeffs":
		if len(args) != 1 {
			return "", true, fmt.Errorf("usage: series_radius_coeffs([c0,c1,...])")
		}
		res, err := polynomial.SeriesRadiusCoefficientsString(args[0])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("series_radius_coeffs("+args[0]+")", res, outputSyntax)

	case "laplace":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: laplace(expr[, t[, s]])")
		}
		timeVar := "t"
		transformVar := "s"
		if len(args) >= 2 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[1], "laplace")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[2], "laplace")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LaplaceString(args[0], timeVar, transformVar)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) == 3 {
			renderArgs = append(renderArgs, transformVar)
		}
		return handledAssignmentRepl("laplace("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "inverse_laplace", "ilaplace":
		if len(args) < 1 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: %s(expr[, s[, t[, method]]])", name)
		}
		transformVar := "s"
		timeVar := "t"
		method := "auto"
		if len(args) >= 2 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[1], name)
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[2], name)
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 4 {
			method = strings.TrimSpace(args[3])
		}
		res, err := polynomial.InverseLaplaceMethodString(args[0], transformVar, timeVar, method)
		if err != nil {
			return "", true, err
		}
		res = polynomial.TidyDisplayString(res)
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, transformVar)
		}
		if len(args) >= 3 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) == 4 {
			renderArgs = append(renderArgs, method)
		}
		return handledAssignmentRepl(name+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "laplace_solve_ode":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: laplace_solve_ode([a_n,...,a_0], forcing, initials[, t[, s[, y]]])")
		}
		timeVar := "t"
		transformVar := "s"
		depName := "y"
		if len(args) >= 4 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[3], "laplace_solve_ode")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) >= 5 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[4], "laplace_solve_ode")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 6 {
			var err error
			depName, err = parseStandaloneVariableRepl(args[5], "laplace_solve_ode")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LaplaceSolveODEString(args[0], args[1], args[2], timeVar, transformVar, depName)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2]}
		if len(args) >= 4 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) >= 5 {
			renderArgs = append(renderArgs, transformVar)
		}
		if len(args) == 6 {
			renderArgs = append(renderArgs, depName)
		}
		return handledAssignmentRepl("laplace_solve_ode("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "transfer_function":
		if !(len(args) == 2 || len(args) == 3 || len(args) == 4 || len(args) == 5) {
			return "", true, fmt.Errorf("usage: transfer_function(num, den[, s]) or transfer_function(P1, Q1, P2, Q2[, s])")
		}
		transformVar := "s"
		raws := args
		if len(args) == 3 || len(args) == 5 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[len(args)-1], "transfer_function")
			if err != nil {
				return "", true, err
			}
			raws = args[:len(args)-1]
		}
		res, err := polynomial.TransferFunctionString(transformVar, raws...)
		if err != nil {
			return "", true, err
		}
		renderArgs := append([]string{}, raws...)
		if len(args) == 3 || len(args) == 5 {
			renderArgs = append(renderArgs, transformVar)
		}
		return handledAssignmentRepl("transfer_function("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "laplace_periodic":
		if len(args) != 4 {
			return "", true, fmt.Errorf("usage: laplace_periodic(expr, t, s, p)")
		}
		timeVar, err := parseStandaloneVariableRepl(args[1], "laplace_periodic")
		if err != nil {
			return "", true, err
		}
		transformVar, err := parseStandaloneVariableRepl(args[2], "laplace_periodic")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.LaplacePeriodicString(args[0], timeVar, transformVar, args[3])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("laplace_periodic("+strings.Join([]string{args[0], timeVar, transformVar, args[3]}, ", ")+")", res, outputSyntax)

	case "laplace_transform_derivative":
		if len(args) < 1 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: laplace_transform_derivative(expr[, s[, t[, n]]])")
		}
		transformVar := "s"
		timeVar := "t"
		orderExpr := "1"
		if len(args) >= 2 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[1], "laplace_transform_derivative")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) >= 3 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[2], "laplace_transform_derivative")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 4 {
			orderExpr = args[3]
		}
		res, err := polynomial.LaplaceTransformDerivativeOperatorString(args[0], transformVar, timeVar, orderExpr)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, transformVar)
		}
		if len(args) >= 3 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) == 4 {
			renderArgs = append(renderArgs, orderExpr)
		}
		return handledAssignmentRepl("laplace_transform_derivative("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "laplace_transform_integral":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: laplace_transform_integral(expr[, s[, t]])")
		}
		transformVar := "s"
		timeVar := "t"
		if len(args) >= 2 {
			var err error
			transformVar, err = parseStandaloneVariableRepl(args[1], "laplace_transform_integral")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[2], "laplace_transform_integral")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.LaplaceTransformIntegralOperatorString(args[0], transformVar, timeVar)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, transformVar)
		}
		if len(args) == 3 {
			renderArgs = append(renderArgs, timeVar)
		}
		return handledAssignmentRepl("laplace_transform_integral("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "hilbert":
		return hilbertCommandRepl(args, outputSyntax)

	case "fourier":
		if len(args) < 1 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: fourier(expr[, t[, w]])")
		}
		timeVar := "t"
		freqVar := "w"
		if len(args) >= 2 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[1], "fourier")
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			var err error
			freqVar, err = parseStandaloneVariableRepl(args[2], "fourier")
			if err != nil {
				return "", true, err
			}
		}
		res, err := polynomial.FourierString(args[0], timeVar, freqVar)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) == 3 {
			renderArgs = append(renderArgs, freqVar)
		}
		return handledAssignmentRepl("fourier("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "inverse_fourier", "ifourier":
		if len(args) < 1 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: %s(expr[, w[, t[, method]]])", name)
		}
		freqVar := "w"
		timeVar := "t"
		method := "auto"
		if len(args) >= 2 {
			var err error
			freqVar, err = parseStandaloneVariableRepl(args[1], name)
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 3 {
			var err error
			timeVar, err = parseStandaloneVariableRepl(args[2], name)
			if err != nil {
				return "", true, err
			}
		}
		if len(args) == 4 {
			method = strings.TrimSpace(args[3])
		}
		res, err := polynomial.InverseFourierMethodString(args[0], freqVar, timeVar, method)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0]}
		if len(args) >= 2 {
			renderArgs = append(renderArgs, freqVar)
		}
		if len(args) >= 3 {
			renderArgs = append(renderArgs, timeVar)
		}
		if len(args) == 4 {
			renderArgs = append(renderArgs, method)
		}
		return handledAssignmentRepl(name+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "fourier_series":
		if len(args) != 3 {
			return "", true, fmt.Errorf("usage: fourier_series(expr, t, N)")
		}
		timeVar, err := parseStandaloneVariableRepl(args[1], "fourier_series")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.FourierSeriesString(args[0], timeVar, args[2])
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("fourier_series("+strings.Join([]string{args[0], timeVar, args[2]}, ", ")+")", res, outputSyntax)

	case "fourier_conv":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: fourier_conv(f, g, t[, tau])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[2], "fourier_conv")
		if err != nil {
			return "", true, err
		}
		extras := []string{}
		if len(args) == 4 {
			extras = append(extras, args[3])
		}
		res, err := polynomial.FourierConvolutionString(args[0], args[1], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], timeVar}
		if len(args) == 4 {
			renderArgs = append(renderArgs, args[3])
		}
		return handledAssignmentRepl("fourier_conv("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "pde_solve_fourier":
		if len(args) < 5 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: pde_solve_fourier(kind, a, data, x, t[, extra])")
		}
		xVar, err := parseStandaloneVariableRepl(args[3], "pde_solve_fourier")
		if err != nil {
			return "", true, err
		}
		tVar, err := parseStandaloneVariableRepl(args[4], "pde_solve_fourier")
		if err != nil {
			return "", true, err
		}
		extras := []string{}
		if len(args) == 6 {
			extras = append(extras, args[5])
		}
		res, err := polynomial.FourierPDESolveString(args[0], args[1], args[2], xVar, tVar, extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], args[2], xVar, tVar}
		if len(args) == 6 {
			renderArgs = append(renderArgs, args[5])
		}
		return handledAssignmentRepl("pde_solve_fourier("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "abel_integral":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: abel_integral(expr, t[, alpha[, tau]])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[1], "abel_integral")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-2)
		if len(args) >= 3 {
			extras = append(extras, args[2])
		}
		if len(args) == 4 {
			tauVar, err := parseStandaloneVariableRepl(args[3], "abel_integral")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
		}
		res, err := polynomial.AbelIntegralString(args[0], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], timeVar}
		if len(args) >= 3 {
			renderArgs = append(renderArgs, args[2])
		}
		if len(args) == 4 {
			renderArgs = append(renderArgs, extras[1])
		}
		return handledAssignmentRepl("abel_integral("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "inverse_abel":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: inverse_abel(expr, t[, alpha[, tau]])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[1], "inverse_abel")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-2)
		if len(args) >= 3 {
			extras = append(extras, args[2])
		}
		if len(args) == 4 {
			tauVar, err := parseStandaloneVariableRepl(args[3], "inverse_abel")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
		}
		res, err := polynomial.InverseAbelString(args[0], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], timeVar}
		if len(args) >= 3 {
			renderArgs = append(renderArgs, args[2])
		}
		if len(args) == 4 {
			renderArgs = append(renderArgs, extras[1])
		}
		return handledAssignmentRepl("inverse_abel("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "volterra_convolution":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: volterra_convolution(kernel, expr, t[, tau])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[2], "volterra_convolution")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		if len(args) == 4 {
			tauVar, err := parseStandaloneVariableRepl(args[3], "volterra_convolution")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
		}
		res, err := polynomial.VolterraConvolutionString(args[0], args[1], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], timeVar}
		if len(args) == 4 {
			renderArgs = append(renderArgs, extras[0])
		}
		return handledAssignmentRepl("volterra_convolution("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "volterra_solve":
		if len(args) < 3 || len(args) > 6 {
			return "", true, fmt.Errorf("usage: volterra_solve(kernel, forcing, t[, kind[, s[, tau]]])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[2], "volterra_solve")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-3)
		renderArgs := []string{args[0], args[1], timeVar}
		if len(args) >= 4 {
			mode := strings.ToLower(strings.TrimSpace(args[3]))
			if mode == "first" || mode == "second" {
				extras = append(extras, mode)
				renderArgs = append(renderArgs, mode)
			} else {
				transformVar, err := parseStandaloneVariableRepl(args[3], "volterra_solve")
				if err != nil {
					return "", true, err
				}
				extras = append(extras, transformVar)
				renderArgs = append(renderArgs, transformVar)
			}
		}
		if len(args) >= 5 {
			transformVar, err := parseStandaloneVariableRepl(args[4], "volterra_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, transformVar)
			renderArgs = append(renderArgs, transformVar)
		}
		if len(args) == 6 {
			tauVar, err := parseStandaloneVariableRepl(args[5], "volterra_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
			renderArgs = append(renderArgs, tauVar)
		}
		res, err := polynomial.VolterraSolveString(args[0], args[1], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("volterra_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "abel_solve":
		if len(args) < 2 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: abel_solve(forcing, t[, alpha[, tau[, s]]])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[1], "abel_solve")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-2)
		renderArgs := []string{args[0], timeVar}
		if len(args) >= 3 {
			extras = append(extras, args[2])
			renderArgs = append(renderArgs, args[2])
		}
		if len(args) >= 4 {
			tauVar, err := parseStandaloneVariableRepl(args[3], "abel_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
			renderArgs = append(renderArgs, tauVar)
		}
		if len(args) == 5 {
			transformVar, err := parseStandaloneVariableRepl(args[4], "abel_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, transformVar)
			renderArgs = append(renderArgs, transformVar)
		}
		res, err := polynomial.AbelSolveString(args[0], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("abel_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "wiener_hopf":
		if len(args) < 3 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: wiener_hopf(kernel, forcing, t[, w])")
		}
		timeVar, err := parseStandaloneVariableRepl(args[2], "wiener_hopf")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		renderArgs := []string{args[0], args[1], timeVar}
		if len(args) == 4 {
			freqVar, err := parseStandaloneVariableRepl(args[3], "wiener_hopf")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, freqVar)
			renderArgs = append(renderArgs, freqVar)
		}
		res, err := polynomial.WienerHopfString(args[0], args[1], timeVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("wiener_hopf("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "fredholm_resolvent", "reciprocal_kernel":
		if len(args) < 6 || len(args) > 8 {
			return "", true, fmt.Errorf("usage: %s(kernel, x, t, a, b, lambda[, N[, u]])", name)
		}
		xVar, err := parseStandaloneVariableRepl(args[1], name)
		if err != nil {
			return "", true, err
		}
		tVar, err := parseStandaloneVariableRepl(args[2], name)
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-6)
		if len(args) >= 7 {
			extras = append(extras, args[6])
		}
		if len(args) == 8 {
			auxVar, err := parseStandaloneVariableRepl(args[7], name)
			if err != nil {
				return "", true, err
			}
			extras = append(extras, auxVar)
		}
		res, err := polynomial.FredholmResolventString(args[0], xVar, tVar, args[3], args[4], args[5], extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], xVar, tVar, args[3], args[4], args[5]}
		if len(args) >= 7 {
			renderArgs = append(renderArgs, args[6])
		}
		if len(args) == 8 {
			renderArgs = append(renderArgs, extras[1])
		}
		return handledAssignmentRepl(name+"("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "fredholm_solve":
		if len(args) < 6 || len(args) > 8 {
			return "", true, fmt.Errorf("usage: fredholm_solve(kernel, forcing, x, a, b, lambda[, N[, t]])")
		}
		xVar, err := parseStandaloneVariableRepl(args[2], "fredholm_solve")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, len(args)-6)
		if len(args) >= 7 {
			extras = append(extras, args[6])
		}
		if len(args) == 8 {
			tVar, err := parseStandaloneVariableRepl(args[7], "fredholm_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tVar)
		}
		res, err := polynomial.FredholmSolveString(args[0], args[1], xVar, args[3], args[4], args[5], extras...)
		if err != nil {
			return "", true, err
		}
		renderArgs := []string{args[0], args[1], xVar, args[3], args[4], args[5]}
		if len(args) >= 7 {
			renderArgs = append(renderArgs, args[6])
		}
		if len(args) == 8 {
			renderArgs = append(renderArgs, extras[1])
		}
		return handledAssignmentRepl("fredholm_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "cauchy_principal_value":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: cauchy_principal_value(f, z0[, zeta])")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "cauchy_principal_value")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		renderArgs := []string{args[0], boundaryVar}
		if len(args) == 3 {
			integrVar, err := parseStandaloneVariableRepl(args[2], "cauchy_principal_value")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		res, err := polynomial.CauchyPrincipalValueString(args[0], boundaryVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cauchy_principal_value("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "cauchy_jump":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: cauchy_jump(f, z0[, zeta[, z]])")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "cauchy_jump")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 2)
		renderArgs := []string{args[0], boundaryVar}
		if len(args) >= 3 {
			integrVar, err := parseStandaloneVariableRepl(args[2], "cauchy_jump")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		if len(args) == 4 {
			analyticVar, err := parseStandaloneVariableRepl(args[3], "cauchy_jump")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, analyticVar)
			renderArgs = append(renderArgs, analyticVar)
		}
		res, err := polynomial.CauchyJumpString(args[0], boundaryVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cauchy_jump("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "cauchy_singular_solve":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: cauchy_singular_solve(g, z0[, zeta])")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "cauchy_singular_solve")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		renderArgs := []string{args[0], boundaryVar}
		if len(args) == 3 {
			integrVar, err := parseStandaloneVariableRepl(args[2], "cauchy_singular_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		res, err := polynomial.CauchySingularSolveString(args[0], boundaryVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cauchy_singular_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "poincare_bertrand":
		if len(args) < 2 || len(args) > 4 {
			return "", true, fmt.Errorf("usage: poincare_bertrand(f, z0[, zeta[, tau]])")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "poincare_bertrand")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 2)
		renderArgs := []string{args[0], boundaryVar}
		if len(args) >= 3 {
			integrVar, err := parseStandaloneVariableRepl(args[2], "poincare_bertrand")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		if len(args) == 4 {
			tauVar, err := parseStandaloneVariableRepl(args[3], "poincare_bertrand")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, tauVar)
			renderArgs = append(renderArgs, tauVar)
		}
		res, err := polynomial.PoincareBertrandString(args[0], boundaryVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("poincare_bertrand("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "cauchy_linear_solve":
		if len(args) < 4 || len(args) > 5 {
			return "", true, fmt.Errorf("usage: cauchy_linear_solve(g, a, b, z[, z0])")
		}
		variable, err := parseStandaloneVariableRepl(args[3], "cauchy_linear_solve")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		renderArgs := []string{args[0], args[1], args[2], variable}
		if len(args) == 5 {
			integrVar, err := parseStandaloneVariableRepl(args[4], "cauchy_linear_solve")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		res, err := polynomial.CauchyLinearSolveString(args[0], args[1], args[2], variable, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("cauchy_linear_solve("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "double_layer_jump":
		if len(args) != 2 {
			return "", true, fmt.Errorf("usage: double_layer_jump(omega, z0)")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "double_layer_jump")
		if err != nil {
			return "", true, err
		}
		res, err := polynomial.DoubleLayerJumpString(args[0], boundaryVar)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("double_layer_jump("+args[0]+", "+boundaryVar+")", res, outputSyntax)

	case "double_layer_dirichlet":
		if len(args) < 2 || len(args) > 3 {
			return "", true, fmt.Errorf("usage: double_layer_dirichlet(g, z0[, zeta])")
		}
		boundaryVar, err := parseStandaloneVariableRepl(args[1], "double_layer_dirichlet")
		if err != nil {
			return "", true, err
		}
		extras := make([]string, 0, 1)
		renderArgs := []string{args[0], boundaryVar}
		if len(args) == 3 {
			integrVar, err := parseStandaloneVariableRepl(args[2], "double_layer_dirichlet")
			if err != nil {
				return "", true, err
			}
			extras = append(extras, integrVar)
			renderArgs = append(renderArgs, integrVar)
		}
		res, err := polynomial.DoubleLayerDirichletString(args[0], boundaryVar, extras...)
		if err != nil {
			return "", true, err
		}
		return handledAssignmentRepl("double_layer_dirichlet("+strings.Join(renderArgs, ", ")+")", res, outputSyntax)

	case "limit":
		if len(args) != 3 && len(args) != 4 && len(args) != 5 {
			return "", true, fmt.Errorf("usage: limit(expr, var, a[, dir][, trace])")
		}
		varName, err := parseStandaloneVariableRepl(args[1], "limit")
		if err != nil {
			return "", true, err
		}
		enableTrace := false
		dir := ""
		switch len(args) {
		case 4:
			if strings.TrimSpace(strings.ToLower(args[3])) == "trace" {
				enableTrace = true
			} else {
				dir = args[3]
			}
		case 5:
			if strings.TrimSpace(strings.ToLower(args[4])) != "trace" {
				return "", true, fmt.Errorf("fifth limit argument must be 'trace'")
			}
			enableTrace = true
			dir = args[3]
		}
		var tracer polynomial.Tracer
		if enableTrace {
			tracer = standaloneTracer(capture, false)
		}
		var res string
		if enableTrace {
			res, err = polynomial.LimitStringWithTrace(args[0], varName, args[2], dir, tracer)
		} else if dir != "" {
			res, err = polynomial.LimitString(args[0], varName, args[2], args[3])
		} else {
			res, err = polynomial.LimitString(args[0], varName, args[2])
		}
		if err != nil {
			return "", true, err
		}
		if dir != "" {
			return handledAssignmentRepl("limit("+args[0]+", "+varName+", "+args[2]+", "+dir+")", res, outputSyntax)
		}
		return handledAssignmentRepl("limit("+args[0]+", "+varName+", "+args[2]+")", res, outputSyntax)

	default:
		return "", false, nil
	}
}

type replCommandHelp struct {
	Name        string
	Usage       string
	Description string
	Example     string
	Topic       string
}

var replStandaloneCommands = map[string]bool{
	"latex":                                   true,
	"from_latex":                              true,
	"parse_latex":                             true,
	"assume":                                  true,
	"assumptions":                             true,
	"clear_assumptions":                       true,
	"int":                                     true,
	"diff":                                    true,
	"partial":                                 true,
	"gradient":                                true,
	"divergence":                              true,
	"curl":                                    true,
	"hessian":                                 true,
	"jacobian":                                true,
	"laplacian":                               true,
	"conservative_field":                      true,
	"is_conservative_field":                   true,
	"iterated_integral":                       true,
	"double_integral":                         true,
	"triple_integral":                         true,
	"volume_integral":                         true,
	"line_integral_scalar":                    true,
	"line_integral_vector":                    true,
	"matrix_det":                              true,
	"matrix_trace":                            true,
	"matrix_transpose":                        true,
	"matrix_inverse":                          true,
	"matrix_rref":                             true,
	"matrix_rank":                             true,
	"matrix_nullspace":                        true,
	"matrix_rowspace":                         true,
	"matrix_colspace":                         true,
	"matrix_charpoly":                         true,
	"matrix_diagonalization":                  true,
	"matrix_diagonalize":                      true,
	"matrix_jordan_diagnostics":               true,
	"smith_normal_form":                       true,
	"smith_form":                              true,
	"integer_smith_normal_form":               true,
	"abelian_group_decomposition":             true,
	"fg_abelian_group":                        true,
	"chain_complex_homology":                  true,
	"cubical_homology":                        true,
	"cubical_boundary":                        true,
	"abelian_tensor":                          true,
	"abelian_tor":                             true,
	"abelian_ext":                             true,
	"abelian_hom":                             true,
	"abelian_derived_data":                    true,
	"simplicial_homology":                     true,
	"simplicial_boundary":                     true,
	"relative_homology":                       true,
	"relative_chain_homology":                 true,
	"relative_simplicial_homology":            true,
	"simplicial_relative_homology":            true,
	"mayer_vietoris_simplicial":               true,
	"simplicial_mayer_vietoris":               true,
	"mayer_vietoris_homology":                 true,
	"chain_map_validate":                      true,
	"induced_homology_map":                    true,
	"chain_homotopy_validate":                 true,
	"lie_algebra_cohomology":                  true,
	"chevalley_eilenberg_cohomology":          true,
	"lie_algebra_structure":                   true,
	"lie_algebra_data":                        true,
	"lie_algebra_validate":                    true,
	"lie_algebra_bracket":                     true,
	"lie_bracket_table":                       true,
	"lie_center":                              true,
	"lie_commutator_ideal":                    true,
	"lie_derived_series":                      true,
	"lie_lower_central_series":                true,
	"lie_adjoint_matrices":                    true,
	"lie_killing_form":                        true,
	"lie_group_membership":                    true,
	"lie_standard_representation":             true,
	"lie_compact_group_data":                  true,
	"young_diagram":                           true,
	"algebraic_integral_classification":       true,
	"hook_length_dimension":                   true,
	"symmetric_group_character_table":         true,
	"symmetric_group_branching":               true,
	"symmetric_group_character":               true,
	"symmetric_group_character_inner_product": true,
	"schur_functor_dimension":                 true,
	"lie_maximal_torus":                       true,
	"lie_weyl_group_order":                    true,
	"lie_weyl_integral_formula":               true,
	"lie_fundamental_group":                   true,
	"lie_analytic_integrality":                true,
	"lie_character_orthogonality":             true,
	"lie_exterior_power":                      true,
	"lie_symmetric_power":                     true,
	"lie_dual_representation":                 true,
	"lie_spin_representation":                 true,
	"lie_small_rank_isomorphism":              true,
	"lie_tensor_product":                      true,
	"lie_algebra_membership":                  true,
	"lie_tangent_algebra":                     true,
	"lie_matrix_adjoint":                      true,
	"lie_matrix_bracket":                      true,
	"lie_matrix_exp_metadata":                 true,
	"lie_one_parameter_subgroup":              true,
	"lie_homomorphism_check":                  true,
	"bch_expansion":                           true,
	"lie_low_dimensional_classification":      true,
	"highest_weight_data":                     true,
	"weight_lattice_data":                     true,
	"dominant_weight":                         true,
	"is_dominant_weight":                      true,
	"weyl_orbit":                              true,
	"verma_module_data":                       true,
	"root_string_data":                        true,
	"weyl_character_formula":                  true,
	"weyl_dimension_formula":                  true,
	"kostant_partition":                       true,
	"root_system_data":                        true,
	"root_system_validate":                    true,
	"cartan_matrix":                           true,
	"root_system_cartan":                      true,
	"dynkin_diagram":                          true,
	"root_system_dynkin":                      true,
	"dual_root_system":                        true,
	"root_system_classification":              true,
	"root_reflection":                         true,
	"weyl_action":                             true,
	"root_system_weyl_action":                 true,
	"weight_multiplicity":                     true,
	"kostant_multiplicity":                    true,
	"freudenthal_multiplicity":                true,
	"group_cohomology":                        true,
	"finite_group_cohomology":                 true,
	"spectral_sequence_page":                  true,
	"spectral_sequence_advance":               true,
	"hochschild_homology":                     true,
	"cyclic_operator_data":                    true,
	"cyclic_homology":                         true,
	"gcd":                                     true,
	"xgcd":                                    true,
	"poly_div":                                true,
	"poly_gcd":                                true,
	"poly_xgcd":                               true,
	"poly_coprime":                            true,
	"lcm":                                     true,
	"sqf":                                     true,
	"factor":                                  true,
	"cyclotomic":                              true,
	"groebner":                                true,
	"solve":                                   true,
	"expand":                                  true,
	"trig_expand":                             true,
	"trig_simplify":                           true,
	"collect":                                 true,
	"queue_notation":                          true,
	"mm1_queue":                               true,
	"mmn_queue":                               true,
	"mminf_queue":                             true,
	"markov_queue_equilibrium":                true,
	"mg1_pollaczek":                           true,
	"simple_birth_waiting":                    true,
	"simple_birth_process":                    true,
	"pure_death_process":                      true,
	"simple_birth_death_process":              true,
	"simple_birth_death_embedded":             true,
	"immigration_death_process":               true,
	"birth_death_forward":                     true,
	"pgf_characteristics":                     true,
	"pgf_characteristic":                      true,
	"normal":                                  true,
	"rationalize":                             true,
	"substitute":                              true,
	"subs":                                    true,
	"decompose":                               true,
	"resultant":                               true,
	"disc":                                    true,
	"galois_group":                            true,
	"is_solvable_by_radicals":                 true,
	"polynomial_automorphism_group":           true,
	"apart":                                   true,
	"cfeas":                                   true,
	"rfeas":                                   true,
	"feasibility":                             true,
	"nullstellensatz":                         true,
	"truth_table":                             true,
	"boolean_truth_table":                     true,
	"bool_simplify":                           true,
	"boolean_simplify":                        true,
	"to_cnf":                                  true,
	"boolean_cnf":                             true,
	"to_dnf":                                  true,
	"boolean_dnf":                             true,
	"sat":                                     true,
	"boolean_sat":                             true,
	"tautology":                               true,
	"is_tautology":                            true,
	"contradiction":                           true,
	"is_contradiction":                        true,
	"implies":                                 true,
	"logic_implies":                           true,
	"equivalent":                              true,
	"logic_equiv":                             true,
	"graph_data":                              true,
	"graph_adjacency_matrix":                  true,
	"graph_incidence_matrix":                  true,
	"graph_components":                        true,
	"graph_bfs":                               true,
	"graph_dfs":                               true,
	"graph_shortest_path":                     true,
	"graph_mst":                               true,
	"graph_chromatic_number":                  true,
	"graph_max_matching":                      true,
	"graph_max_flow":                          true,
	"defint":                                  true,
	"verify":                                  true,
	"gosper_sum":                              true,
	"wz_verify":                               true,
	"wz_certificate":                          true,
	"wz_generate":                             true,
	"creative_telescoping":                    true,
	"zeilberger":                              true,
	"sister_celine":                           true,
	"fasenmyer":                               true,
	"algorithm_hyper":                         true,
	"hyper_recurrence_solve":                  true,
	"cfinite_data":                            true,
	"cfinite_term":                            true,
	"cfinite_gf":                              true,
	"cfinite_generating_function":             true,
	"cfinite_from_gf":                         true,
	"cfinite_closure":                         true,
	"dfinite_to_recurrence":                   true,
	"holonomic_data":                          true,
	"p_recursive_data":                        true,
	"holonomic_closure":                       true,
	"algebraic_series_data":                   true,
	"algebraic_to_dfinite":                    true,
	"puiseux_newton":                          true,
	"newton_polygon":                          true,
	"algebraic_closure_data":                  true,
	"abel_sum":                                true,
	"abel_mean":                               true,
	"cesaro_mean":                             true,
	"fractional_integral":                     true,
	"lagrange_inversion":                      true,
	"infinite_product_data":                   true,
	"mod":                                     true,
	"mod_inverse":                             true,
	"solve_congruence":                        true,
	"crt":                                     true,
	"linear_diophantine":                      true,
	"euler_phi":                               true,
	"factorial":                               true,
	"choose":                                  true,
	"binomial":                                true,
	"permutation_count":                       true,
	"permutations_count":                      true,
	"combination_count":                       true,
	"combinations_count":                      true,
	"partition_number":                        true,
	"integer_partitions":                      true,
	"partition_gf":                            true,
	"partition_identity":                      true,
	"partition_omega_rule":                    true,
	"partition_omega_reduce":                  true,
	"partition_gf_check":                      true,
	"partition_graphical_data":                true,
	"partition_congruence":                    true,
	"q_pochhammer":                            true,
	"q_binomial":                              true,
	"q_binomial_theorem":                      true,
	"q_binomial_theorem_verify":               true,
	"jackson_q_integral":                      true,
	"q_gamma":                                 true,
	"q_beta":                                  true,
	"ramanujan_1psi1":                         true,
	"basic_hypergeometric":                    true,
	"q_ultraspherical_data":                   true,
	"q_mellin_link":                           true,
	"q_derivative":                            true,
	"q_elementary":                            true,
	"bilateral_basic_hypergeometric":          true,
	"basic_hypergeometric_bilateral":          true,
	"q_hypergeometric_classification":         true,
	"q_orthogonal_family":                     true,
	"hypergeometric_2f1":                      true,
	"hypergeometric_pfq":                      true,
	"hypergeometric_transform":                true,
	"hypergeometric_reduction":                true,
	"hypergeometric_identity":                 true,
	"hypergeometric_identity_match":           true,
	"hypergeometric_wz_certificate":           true,
	"meijer_g_data":                           true,
	"meijer_g_hypergeometric_link":            true,
	"q_series_identity":                       true,
	"bailey_transform":                        true,
	"bailey_lemma":                            true,
	"bailey_pair":                             true,
	"bailey_chain":                            true,
	"rogers_ramanujan":                        true,
	"rogers_ramanujan_verify":                 true,
	"watson_8phi7":                            true,
	"jackson_q_dougall":                       true,
	"andrews_gordon":                          true,
	"bell_number":                             true,
	"catalan_number":                          true,
	"stirling1":                               true,
	"stirling_first":                          true,
	"stirling1_unsigned":                      true,
	"stirling_first_unsigned":                 true,
	"stirling2":                               true,
	"stirling_second":                         true,
	"derangements":                            true,
	"combinatorics_data":                      true,
	"units_mod":                               true,
	"order_mod":                               true,
	"is_cyclic_unit_group":                    true,
	"primitive_roots":                         true,
	"continued_fraction":                      true,
	"continued_fraction_sqrt":                 true,
	"pell":                                    true,
	"prime_pi":                                true,
	"mobius_mu":                               true,
	"moebius_mu":                              true,
	"liouville_lambda":                        true,
	"arith_function":                          true,
	"dirichlet_convolution":                   true,
	"is_multiplicative_arith":                 true,
	"dirichlet_character":                     true,
	"dirichlet_principal_character":           true,
	"dirichlet_character_data":                true,
	"dirichlet_l_data":                        true,
	"finite_field_character_data":             true,
	"gauss_sum_data":                          true,
	"jacobi_sum_data":                         true,
	"constant_term_identity":                  true,
	"hasse_davenport_data":                    true,
	"finite_field_selberg_data":               true,
	"probability_complement":                  true,
	"probability_union":                       true,
	"probability_rules_data":                  true,
	"conditional_probability":                 true,
	"joint_probability":                       true,
	"bayes_probability":                       true,
	"bayes_data":                              true,
	"independent_events":                      true,
	"total_probability":                       true,
	"total_probability_data":                  true,
	"joint_discrete_data":                     true,
	"joint_marginal_x":                        true,
	"joint_marginal_y":                        true,
	"conditional_y_given_x":                   true,
	"conditional_x_given_y":                   true,
	"conditional_expectation_y_given_x":       true,
	"conditional_expectation_x_given_y":       true,
	"joint_independent":                       true,
	"joint_expectation_data":                  true,
	"total_expectation":                       true,
	"total_expectation_data":                  true,
	"bivariate_continuous_formulas":           true,
	"markov_chain_data":                       true,
	"markov_path_probability":                 true,
	"markov_n_step_matrix":                    true,
	"markov_n_step_probability":               true,
	"markov_absolute_distribution":            true,
	"markov_stationary_distribution":          true,
	"markov_classify":                         true,
	"markov_limiting_distribution":            true,
	"gambler_ruin_probability":                true,
	"gambler_win_probability":                 true,
	"gambler_duration":                        true,
	"casino_ruin_probability":                 true,
	"casino_duration":                         true,
	"simple_random_walk_data":                 true,
	"simple_random_walk_pmf":                  true,
	"simple_random_walk_return_probability":   true,
	"simple_random_walk_return_probability_n": true,
	"simple_random_walk_first_return_probability":    true,
	"reflecting_walk_limiting_distribution":          true,
	"branching_offspring_data":                       true,
	"branching_random_sum_pgf":                       true,
	"branching_generation_pgf":                       true,
	"branching_generation_distribution":              true,
	"branching_generation_moments":                   true,
	"branching_extinction":                           true,
	"branching_eventual_extinction":                  true,
	"discrete_uniform_data":                          true,
	"bernoulli_data":                                 true,
	"binomial_data":                                  true,
	"geometric_g1_data":                              true,
	"geometric_g0_data":                              true,
	"negative_binomial_g1_data":                      true,
	"negative_binomial_g0_data":                      true,
	"poisson_data":                                   true,
	"poisson_rare_event_data":                        true,
	"discrete_uniform_pmf":                           true,
	"bernoulli_pmf":                                  true,
	"binomial_pmf":                                   true,
	"geometric_g1_pmf":                               true,
	"geometric_g0_pmf":                               true,
	"negative_binomial_g1_pmf":                       true,
	"negative_binomial_g0_pmf":                       true,
	"poisson_pmf":                                    true,
	"pgf_from_pmf":                                   true,
	"pgf_coeff":                                      true,
	"pgf_mean_variance":                              true,
	"pgf_sum_independent":                            true,
	"pgf_scale":                                      true,
	"pgf_identify":                                   true,
	"renewal_occurrence_pgf":                         true,
	"renewal_occurrence_probability":                 true,
	"renewal_limit":                                  true,
	"renewal_rth_waiting_pgf":                        true,
	"renewal_rth_waiting_pmf":                        true,
	"renewal_count_at_least":                         true,
	"renewal_count_exact":                            true,
	"hardy_weinberg_two_allele":                      true,
	"hardy_weinberg_three_allele":                    true,
	"hardy_weinberg_unequal_sex":                     true,
	"sex_linked_generation":                          true,
	"self_fertilization_generation":                  true,
	"mendelian_single_cross":                         true,
	"mendelian_distribution_cross":                   true,
	"mendelian_sibling_joint":                        true,
	"mendelian_conditioned_sibling":                  true,
	"mendelian_independent_assortment":               true,
	"linkage_gametes":                                true,
	"linkage_backcross_expected":                     true,
	"linkage_recombinant_fraction":                   true,
	"linkage_backcross_compare":                      true,
	"sex_linked_cross":                               true,
	"sex_linked_conditioned_child":                   true,
	"simple_epidemic_rate":                           true,
	"simple_epidemic_waiting_moments":                true,
	"simple_epidemic_duration":                       true,
	"simple_epidemic_deterministic":                  true,
	"simple_epidemic_state_pmf":                      true,
	"general_epidemic_parameter":                     true,
	"general_epidemic_deterministic":                 true,
	"general_epidemic_transition":                    true,
	"general_epidemic_path_probability":              true,
	"general_epidemic_survivor_distribution":         true,
	"general_epidemic_outbreak_approx":               true,
	"continuous_uniform_data":                        true,
	"continuous_uniform_quantile":                    true,
	"exponential_data":                               true,
	"exponential_quantile":                           true,
	"gamma_integer_data":                             true,
	"normal_data":                                    true,
	"standard_normal_data":                           true,
	"brownian_data":                                  true,
	"brownian_path":                                  true,
	"brownian_interval_probability":                  true,
	"brownian_markov_interval_probability":           true,
	"brownian_bridge_data":                           true,
	"brownian_bridge_interval_probability":           true,
	"brownian_hitting_data":                          true,
	"brownian_hitting_cdf":                           true,
	"brownian_hitting_survival":                      true,
	"brownian_hitting_pdf":                           true,
	"brownian_maximum_data":                          true,
	"brownian_maximum_cdf":                           true,
	"drifted_brownian_data":                          true,
	"drifted_brownian_path":                          true,
	"drifted_brownian_interval_probability":          true,
	"drifted_brownian_markov_interval_probability":   true,
	"drifted_brownian_bridge_interval_probability":   true,
	"geometric_brownian_data":                        true,
	"geometric_brownian_path":                        true,
	"geometric_brownian_interval_probability":        true,
	"geometric_brownian_markov_interval_probability": true,
	"geometric_brownian_bridge_interval_probability": true,
	"geometric_brownian_hitting_cdf":                 true,
	"geometric_brownian_hitting_survival":            true,
	"chi_square_data":                                true,
	"clt_data":                                       true,
	"exponential_memoryless_data":                    true,
	"exponential_minimum_data":                       true,
	"probability_integral_transform":                 true,
	"normal_simulation_transform":                    true,
	"exponential_table_transform":                    true,
	"discrete_inverse_cdf":                           true,
	"binomial_inverse_cdf":                           true,
	"survival_from_pdf":                              true,
	"life_expectancy_from_survival":                  true,
	"mortality_from_survival":                        true,
	"survival_from_mortality":                        true,
	"pdf_from_survival":                              true,
	"pdf_from_hazard":                                true,
	"remaining_lifetime_survival":                    true,
	"lifetime_aging_criterion":                       true,
	"lifetime_exponential_data":                      true,
	"lifetime_gamma2_data":                           true,
	"lifetime_uniform_data":                          true,
	"lifetime_pareto_data":                           true,
	"survival_with_extra_poisson_hazard":             true,
	"renewal_length_biased_discrete":                 true,
	"renewal_total_lifetime_density":                 true,
	"renewal_residual_lifetime_density":              true,
	"equilibrium_first_renewal_density":              true,
	"equilibrium_renewal_function":                   true,
	"renewal_total_residual_means":                   true,
	"life_table_expectation":                         true,
	"life_table_interval_mortality":                  true,
	"stationary_age_density":                         true,
	"stable_age_density":                             true,
	"population_pyramid_bins":                        true,
	"spatial_dispersion_statistic":                   true,
	"spatial_dispersion_test":                        true,
	"hopkins_statistic":                              true,
	"hopkins_test":                                   true,
	"spatial_poisson_count_data":                     true,
	"spatial_poisson_count_pmf":                      true,
	"spatial_poisson_count_cdf":                      true,
	"spatial_poisson_count_at_least":                 true,
	"spatial_rectangle_points":                       true,
	"rayleigh_nearest_data":                          true,
	"rayleigh_nearest_cdf":                           true,
	"rayleigh_nearest_survival":                      true,
	"rayleigh_nearest_between":                       true,
	"nearest_neighbor_1d_data":                       true,
	"nearest_neighbor_3d_data":                       true,
	"event_size_moments":                             true,
	"compound_poisson_data":                          true,
	"compound_poisson_from_table":                    true,
	"compound_poisson_index":                         true,
	"point_process_dispersion":                       true,
	"compound_poisson_geometric_g1_data":             true,
	"compound_poisson_geometric_g0_data":             true,
	"compound_poisson_bernoulli_data":                true,
	"compound_poisson_poisson_size_data":             true,
	"poisson_process_count_data":                     true,
	"poisson_process_interval_data":                  true,
	"poisson_process_count_pmf":                      true,
	"poisson_process_count_cdf":                      true,
	"poisson_process_count_at_least":                 true,
	"poisson_process_interval_pmf":                   true,
	"poisson_waiting_time_data":                      true,
	"poisson_waiting_survival":                       true,
	"poisson_waiting_cdf":                            true,
	"poisson_nth_arrival_data":                       true,
	"poisson_simulation_scale":                       true,
	"poisson_rate_from_mean_interval":                true,
	"poisson_mean_interval":                          true,
	"multivariate_poisson_split":                     true,
	"multivariate_poisson_superpose":                 true,
	"multivariate_poisson_type_probabilities":        true,
	"multivariate_poisson_type_pmf":                  true,
	"multivariate_poisson_joint_pmf":                 true,
	"nhpp_intensity":                                 true,
	"nhpp_interval_intensity":                        true,
	"nhpp_count_data":                                true,
	"nhpp_interval_count_data":                       true,
	"nhpp_count_pmf":                                 true,
	"nhpp_count_cdf":                                 true,
	"nhpp_first_event_data":                          true,
	"nhpp_next_event_data":                           true,
	"nhpp_simulation_recurrence":                     true,
	"fraction_to_decimal":                            true,
	"decimal_period":                                 true,
	"repetend_length":                                true,
	"decimal_to_fraction":                            true,
	"constructible_ngon":                             true,
	"is_constructible_polygon":                       true,
	"constructible_polygon_data":                     true,
	"is_constructible_number":                        true,
	"constructibility_degree_data":                   true,
	"constructibility_obstruction":                   true,
	"classical_construction_impossible":              true,
	"is_constructible_angle":                         true,
	"is_constructible_point":                         true,
	"field_generated_by":                             true,
	"polynomial_for_element":                         true,
	"algebraic_element_data":                         true,
	"generated_field_basis":                          true,
	"elliptic_curve":                                 true,
	"elliptic_add":                                   true,
	"elliptic_double":                                true,
	"elliptic_neg":                                   true,
	"elliptic_mul":                                   true,
	"elliptic_points":                                true,
	"elliptic_group_data":                            true,
	"elliptic_tangent_data":                          true,
	"ecc_public_key":                                 true,
	"ecc_shared_secret":                              true,
	"ecc_elgamal_encrypt":                            true,
	"ecc_elgamal_decrypt":                            true,
	"menezes_vanstone_encrypt":                       true,
	"menezes_vanstone_decrypt":                       true,
	"elliptic_discrete_log_data":                     true,
	"elliptic_find_point":                            true,
	"elliptic_encode_integer":                        true,
	"elliptic_decode_integer":                        true,
	"elliptic_quadratic_residue_scan":                true,
	"euler_maclaurin":                                true,
	"laurent_series":                                 true,
	"laurent_annuli":                                 true,
	"laurent_series_on":                              true,
	"residue":                                        true,
	"pole_order":                                     true,
	"singularity_type":                               true,
	"principal_part":                                 true,
	"series_coeff":                                   true,
	"inverse_series":                                 true,
	"local_inverse":                                  true,
	"laurent_coeff":                                  true,
	"analytic_part":                                  true,
	"singular_part":                                  true,
	"zero_order":                                     true,
	"vanishing_order":                                true,
	"legendre_p":                                     true,
	"associated_legendre":                            true,
	"harmonic_dimension":                             true,
	"harmonic_polynomial_data":                       true,
	"is_harmonic_polynomial":                         true,
	"spherical_harmonic":                             true,
	"spherical_harmonic_data":                        true,
	"spherical_orthogonality":                        true,
	"spherical_orthogonal_action":                    true,
	"spherical_addition_theorem":                     true,
	"funk_hecke_formula":                             true,
	"spherical_poisson_kernel":                       true,
	"spherical_dirichlet_formula":                    true,
	"spherical_fourier_transform":                    true,
	"spherical_gaussian_fourier_eigen":               true,
	"su2_representation_data":                        true,
	"dirichlet_beta_integral":                        true,
	"selberg_integral":                               true,
	"selberg_recurrence_data":                        true,
	"selberg_anderson_data":                          true,
	"aomoto_integral":                                true,
	"aomoto_extension":                               true,
	"laguerre_selberg_integral":                      true,
	"mehta_dyson_integral":                           true,
	"selberg_simplex_integral":                       true,
	"stieltjes_jacobi_equilibrium":                   true,
	"jacobi_discriminant":                            true,
	"laguerre_discriminant":                          true,
	"hermite_discriminant":                           true,
	"laguerre_l":                                     true,
	"besselj_series":                                 true,
	"bessely_series":                                 true,
	"bessel_data":                                    true,
	"parabolic_cylinder_data":                        true,
	"struve_data":                                    true,
	"lommel_data":                                    true,
	"anger_weber_data":                               true,
	"bessel_asymptotic":                              true,
	"bessel_zero_data":                               true,
	"spherical_bessel_data":                          true,
	"kelvin_data":                                    true,
	"hankel_transform_data":                          true,
	"special_function_registry":                      true,
	"special_function_data":                          true,
	"special_function_strategy":                      true,
	"special_function_strategies":                    true,
	"special_function_identity":                      true,
	"special_function_aliases":                       true,
	"elliptic_integral_data":                         true,
	"carlson_integral_data":                          true,
	"theta_function_data":                            true,
	"jacobi_elliptic_data":                           true,
	"jacobi_elliptic_identity":                       true,
	"weierstrass_data":                               true,
	"weierstrass_invariants":                         true,
	"modular_function_data":                          true,
	"elliptic_curve_weierstrass_link":                true,
	"frobenius_solve":                                true,
	"ode_series":                                     true,
	"greens_function":                                true,
	"sturm_liouville_solve":                          true,
	"orthogonal_expand":                              true,
	"orthogonal_families":                            true,
	"orthogonal_family":                              true,
	"orthogonal_recurrence":                          true,
	"orthogonal_orthogonality":                       true,
	"orthogonal_weight":                              true,
	"orthogonal_norm":                                true,
	"orthogonal_derivative":                          true,
	"orthogonal_differential_equation":               true,
	"orthogonal_difference_equation":                 true,
	"orthogonal_generating_function":                 true,
	"christoffel_darboux":                            true,
	"askey_scheme":                                   true,
	"fourier_legendre":                               true,
	"fourier_bessel":                                 true,
	"stirling":                                       true,
	"asymptotic":                                     true,
	"watson_lemma":                                   true,
	"steepest_descent":                               true,
	"stationary_phase":                               true,
	"besselj_stationary_phase":                       true,
	"stationary_phase_bessel":                        true,
	"airy":                                           true,
	"airy_ai":                                        true,
	"airy_bi":                                        true,
	"fresnel_c":                                      true,
	"fresnel_s":                                      true,
	"laplace":                                        true,
	"hilbert":                                        true,
	"ilaplace":                                       true,
	"inverse_laplace":                                true,
	"laplace_solve_ode":                              true,
	"transfer_function":                              true,
	"laplace_periodic":                               true,
	"laplace_transform_derivative":                   true,
	"laplace_transform_integral":                     true,
	"fourier":                                        true,
	"ifourier":                                       true,
	"inverse_fourier":                                true,
	"fourier_series":                                 true,
	"fourier_conv":                                   true,
	"pde_solve_fourier":                              true,
	"abel_integral":                                  true,
	"inverse_abel":                                   true,
	"volterra_convolution":                           true,
	"volterra_solve":                                 true,
	"abel_solve":                                     true,
	"wiener_hopf":                                    true,
	"fredholm_resolvent":                             true,
	"reciprocal_kernel":                              true,
	"fredholm_solve":                                 true,
	"cauchy_principal_value":                         true,
	"cauchy_jump":                                    true,
	"cauchy_singular_solve":                          true,
	"poincare_bertrand":                              true,
	"cauchy_linear_solve":                            true,
	"double_layer_jump":                              true,
	"double_layer_dirichlet":                         true,
	"series_radius":                                  true,
	"series_radius_coeffs":                           true,
	"isprime":                                        true,
	"factorint":                                      true,
	"tau":                                            true,
	"divisor_count":                                  true,
	"sigma":                                          true,
	"divisor_sum":                                    true,
	"divisors":                                       true,
	"divisor_structure":                              true,
	"is_perfect":                                     true,
	"perfect_number":                                 true,
	"mersenne":                                       true,
	"fermat_number":                                  true,
	"perfect_number_data":                            true,
	"polygonal":                                      true,
	"pyramidal":                                      true,
	"is_triangular":                                  true,
	"is_polygonal":                                   true,
	"primes_upto":                                    true,
	"primes_in_range":                                true,
	"sieve":                                          true,
	"legendre_symbol":                                true,
	"jacobi_symbol":                                  true,
	"quadratic_residue":                              true,
	"is_quadratic_residue":                           true,
	"quadratic_residues":                             true,
	"euler_criterion":                                true,
	"pythagorean_triple":                             true,
	"primitive_pythagorean_triples":                  true,
	"primitive_pythagorean_triples_by_hypotenuse":    true,
	"pythagorean_triples_with_leg":                   true,
	"is_pythagorean_triple":                          true,
	"gaussian_norm":                                  true,
	"gaussian_units":                                 true,
	"gaussian_div":                                   true,
	"gaussian_gcd":                                   true,
	"gaussian_xgcd":                                  true,
	"quadratic_imaginary_norm":                       true,
	"is_sum_two_squares":                             true,
	"sum_two_squares":                                true,
	"sum_two_squares_prime":                          true,
	"sum_two_squares_data":                           true,
	"quadratic_imaginary_ring_data":                  true,
	"solve_a2_plus_2_eq_b3":                          true,
	"fermat_n4_obstruction":                          true,
	"perm_cycles":                                    true,
	"perm_order":                                     true,
	"perm_sign":                                      true,
	"group_generated":                                true,
	"conjugacy_class":                                true,
	"centralizer":                                    true,
	"center":                                         true,
	"sylow_data":                                     true,
	"fibonacci":                                      true,
	"fibonacci_divides":                              true,
	"fibonacci_multiple_classes":                     true,
	"solve_poly_congruence":                          true,
	"count_poly_congruence":                          true,
	"sup_norm":                                       true,
	"max_metric":                                     true,
	"pointwise_limit_data":                           true,
	"uniform_convergence_data":                       true,
	"function_space_limit_data":                      true,
	"ivt_certify":                                    true,
	"fixed_point_theorem":                            true,
	"boundedness_theorem":                            true,
	"extreme_value_theorem":                          true,
	"sequence_limit":                                 true,
	"is_null_sequence":                               true,
	"sequence_convergence_data":                      true,
	"metric_sequence_converges":                      true,
	"eventually_constant":                            true,
	"product_sequence_convergence_data":              true,
	"cantor_distance":                                true,
	"cantor_ball":                                    true,
	"shift_map":                                      true,
	"lipschitz_check":                                true,
	"equivalent_metrics_data":                        true,
	"distance2d":                                     true,
	"norm2d":                                         true,
	"distance_nd":                                    true,
	"taxicab_distance":                               true,
	"discrete_metric":                                true,
	"mixed_metric2d":                                 true,
	"open_ball":                                      true,
	"closed_ball":                                    true,
	"pullback_metric_data":                           true,
	"product_metric_data":                            true,
	"is_connected_set":                               true,
	"is_path_connected":                              true,
	"components":                                     true,
	"connected_component":                            true,
	"is_totally_disconnected":                        true,
	"connected_image_data":                           true,
	"homeomorphism_data":                             true,
	"is_compact_set":                                 true,
	"is_sequentially_compact":                        true,
	"compactness_data":                               true,
	"is_totally_bounded":                             true,
	"epsilon_net":                                    true,
	"lebesgue_number_data":                           true,
	"arzela_ascoli_data":                             true,
	"is_equicontinuous":                              true,
	"is_cauchy_sequence":                             true,
	"is_complete_metric_space":                       true,
	"complete_subspace_data":                         true,
	"is_contraction":                                 true,
	"contraction_ratio":                              true,
	"banach_fixed_point_data":                        true,
	"fixed_point_error_bound":                        true,
	"point_set_distance":                             true,
	"set_distance":                                   true,
	"hausdorff_distance":                             true,
	"compact_set_metric_data":                        true,
	"is_hausdorff_cauchy":                            true,
	"similarity_ratio":                               true,
	"similarity_dimension":                           true,
	"self_similar_dimension":                         true,
	"box_dimension_data":                             true,
	"open_set_condition_data":                        true,
	"fractal_dimension_certificate":                  true,
	"ifs_data":                                       true,
	"ifs_iterate":                                    true,
	"invariant_set_data":                             true,
	"is_self_similar":                                true,
	"standard_fractal":                               true,
	"closure":                                        true,
	"interior":                                       true,
	"boundary":                                       true,
	"is_open_set":                                    true,
	"is_closed_set":                                  true,
	"is_dense":                                       true,
	"is_nowhere_dense":                               true,
	"ideal_generated_by":                             true,
	"ideal_sum":                                      true,
	"ideal_product":                                  true,
	"is_principal_ideal":                             true,
	"principal_ideal_generator":                      true,
	"ideal_membership":                               true,
	"quotient_ring_data":                             true,
	"coset_reduce":                                   true,
	"evaluation_hom_data":                            true,
	"is_prime_ideal":                                 true,
	"is_maximal_ideal":                               true,
	"prime_ideal_data":                               true,
	"field_characteristic":                           true,
	"prime_field":                                    true,
	"extension_degree":                               true,
	"extension_basis":                                true,
	"minimal_polynomial":                             true,
	"is_algebraic_over":                              true,
	"is_transcendental_over":                         true,
	"quotient_field_data":                            true,
	"splitting_field_data":                           true,
	"finite_field_data":                              true,
	"finite_field_isomorphism_data":                  true,
	"primitive_element":                              true,
	"field_of_fractions_data":                        true,
	"fraction_lowest_terms":                          true,
	"poly_content":                                   true,
	"primitive_part":                                 true,
	"is_countable":                                   true,
	"cardinality_class":                              true,
	"countability_data":                              true,
	"aitken_delta2":                                  true,
	"fixed_point":                                    true,
	"fixed_point_diagnostic":                         true,
	"fixed_point_system":                             true,
	"bisection":                                      true,
	"find_root":                                      true,
	"routh_hurwitz":                                  true,
	"hurwitz_stable":                                 true,
	"nyquist_stable":                                 true,
	"feedback_stability":                             true,
	"schur_stability":                                true,
	"bernoulli_root":                                 true,
	"qd_roots":                                       true,
	"lehmer_schur":                                   true,
	"graeffe_square":                                 true,
	"graeffe_moduli":                                 true,
	"root_radii":                                     true,
	"recursive_radius_split":                         true,
	"durand_kerner":                                  true,
	"ehrlich_aberth":                                 true,
	"nourein":                                        true,
	"nourein_improved":                               true,
	"durand_kerner_improved":                         true,
	"ehrlich_aberth_improved":                        true,
	"jenkins_traub":                                  true,
	"nroots":                                         true,
	"all_roots":                                      true,
	"poly_roots":                                     true,
	"laguerre":                                       true,
	"bairstow":                                       true,
	"newton_multiple":                                true,
	"schroder_multiple":                              true,
	"estimate_multiplicity":                          true,
	"newton_aitken_multiple":                         true,
	"sturm_sequence":                                 true,
	"sturm_count":                                    true,
	"sturm_isolate":                                  true,
	"real_roots":                                     true,
	"nsolve":                                         true,
	"descartes_variations":                           true,
	"budan_count":                                    true,
	"cauchy_upper_bound":                             true,
	"vincent_isolate":                                true,
	"adams_stop":                                     true,
	"oliver_stop":                                    true,
	"igarashi_stop":                                  true,
	"garwick_stop":                                   true,
	"presic_safe_start":                              true,
	"smale_alpha":                                    true,
	"alpha_theory":                                   true,
	"certify_root":                                   true,
	"homotopy_root":                                  true,
	"wilf_count":                                     true,
	"wilf_isolate":                                   true,
	"horner":                                         true,
	"shaw_traub":                                     true,
	"pan_multipoint":                                 true,
	"muller":                                         true,
	"divided_differences":                            true,
	"lagrange_interp":                                true,
	"lagrange_interp_eval":                           true,
	"neville_interp":                                 true,
	"parametric_lagrange":                            true,
	"parametric_lagrange_eval":                       true,
	"parametric_hermite_curve":                       true,
	"parametric_hermite_eval":                        true,
	"bezier_curve":                                   true,
	"bezier_curve_eval":                              true,
	"hermite_interp":                                 true,
	"hermite_interp_eval":                            true,
	"natural_cubic_spline":                           true,
	"natural_cubic_spline_eval":                      true,
	"clamped_cubic_spline":                           true,
	"clamped_cubic_spline_eval":                      true,
	"endpoint_diff3":                                 true,
	"midpoint_diff3":                                 true,
	"midpoint_diff5":                                 true,
	"endpoint_diff5":                                 true,
	"second_derivative_midpoint":                     true,
	"richardson_diff":                                true,
	"trapezoid_rule":                                 true,
	"simpson_rule":                                   true,
	"newton_cotes_closed":                            true,
	"newton_cotes_open":                              true,
	"composite_trapezoid":                            true,
	"composite_midpoint":                             true,
	"composite_simpson":                              true,
	"romberg":                                        true,
	"adaptive_quadrature":                            true,
	"gaussian_quadrature":                            true,
	"gaussian_double_integral":                       true,
	"improper_endpoint":                              true,
	"improper_infinite":                              true,
	"broyden":                                        true,
	"continuation_system":                            true,
	"euler_ivp":                                      true,
	"taylor_ivp":                                     true,
	"midpoint_ivp":                                   true,
	"modified_euler_ivp":                             true,
	"rk4_ivp":                                        true,
	"rkf45_ivp":                                      true,
	"adams_pc_ivp":                                   true,
	"adams_pc_variable_ivp":                          true,
	"implicit_trapezoid_ivp":                         true,
	"extrapolation_ivp":                              true,
	"newton":                                         true,
	"newton_interp":                                  true,
	"newton_interp_eval":                             true,
	"newton_forward":                                 true,
	"newton_backward":                                true,
	"newton_system":                                  true,
	"steepest_descent_system":                        true,
	"secant":                                         true,
	"false_position":                                 true,
	"iterative_refinement":                           true,
	"gaussian_elimination":                           true,
	"gaussian_elimination_pp":                        true,
	"gaussian_elimination_spp":                       true,
	"lu_factorization":                               true,
	"ldlt_factorization":                             true,
	"cholesky_factorization":                         true,
	"crout_tridiagonal":                              true,
	"cond_linear":                                    true,
	"distance_singular":                              true,
	"jacobi_iteration":                               true,
	"gauss_seidel":                                   true,
	"sor":                                            true,
	"conjugate_gradient":                             true,
	"preconditioned_conjugate_gradient":              true,
	"linear_bvp_fd":                                  true,
	"nonlinear_bvp_fd":                               true,
	"linear_shooting":                                true,
	"nonlinear_shooting":                             true,
	"orthogonal_least_squares":                       true,
	"discrete_least_squares":                         true,
	"chebyshev_t":                                    true,
	"chebyshev_monic":                                true,
	"chebyshev_economize":                            true,
	"pade_approx":                                    true,
	"chebyshev_rational_approx":                      true,
	"trig_least_squares":                             true,
	"trig_least_squares_discrete":                    true,
	"rayleigh_ritz_linear":                           true,
	"rayleigh_ritz_cubic_spline":                     true,
	"heat_forward":                                   true,
	"heat_backward":                                  true,
	"crank_nicolson":                                 true,
	"wave_equation_fd":                               true,
	"finite_element_pde":                             true,
	"poisson_fd":                                     true,
	"steffensen":                                     true,
	"power_method":                                   true,
	"power_method_aitken":                            true,
	"symmetric_power_method":                         true,
	"symmetric_power_method_aitken":                  true,
	"inverse_power_method":                           true,
	"mu_norm":                                        true,
	"system_condition":                               true,
	"root_diagnostics":                               true,
	"householder_tridiagonal":                        true,
	"qr_eigenvalues":                                 true,
	"svd":                                            true,
	"kummer_route_corpus":                            true,
	"kummer_corpus":                                  true,
	"kummer_recurrences":                             true,
	"tricomi_recurrences":                            true,
	"kummer_addition":                                true,
	"tricomi_addition":                               true,
	"kummer_multiplication":                          true,
	"tricomi_multiplication":                         true,
	"whittaker_m_recurrences":                        true,
	"whittaker_w_recurrences":                        true,
	"whittaker_m_addition":                           true,
	"whittaker_w_addition":                           true,
	"whittaker_m_multiplication":                     true,
	"whittaker_w_multiplication":                     true,
	"image_path":                                     true,
	"image_tangent":                                  true,
	"mobius":                                         true,
	"mobius_inverse":                                 true,
	"mobius_compose":                                 true,
	"cross_ratio":                                    true,
	"mobius_from_points":                             true,
	"circle_image":                                   true,
	"line_image":                                     true,
	"mobius_fixed_points":                            true,
	"schwarz_christoffel":                            true,
	"sc_map":                                         true,
	"schwarz_christoffel_derivative":                 true,
	"sc_derivative":                                  true,
	"poisson_kernel_disk":                            true,
	"poisson_integral":                               true,
	"dirichlet_disk_solve":                           true,
	"dirichlet_conformal_disk":                       true,
	"greens_function_disk":                           true,
	"dirichlet_semidisk_example":                     true,
	"complex_potential":                              true,
	"velocity_from_potential":                        true,
	"velocity_potential":                             true,
	"stream_function":                                true,
	"uniform_flow":                                   true,
	"source_flow":                                    true,
	"sink_flow":                                      true,
	"vortex_flow":                                    true,
	"doublet_flow":                                   true,
	"superpose_flows":                                true,
	"flow_map":                                       true,
	"cylinder_flow":                                  true,
	"joukowski":                                      true,
	"joukowski_inverse":                              true,
	"quadratic_normal_form":                          true,
	"quadratic_conjugacy":                            true,
	"escape_radius":                                  true,
	"orbit":                                          true,
	"iterate":                                        true,
	"fixed_points":                                   true,
	"periodic_points":                                true,
	"cycle_multiplier":                               true,
	"cycle_type":                                     true,
	"mandelbrot_escape_time":                         true,
	"mandelbrot_member":                              true,
	"julia_orbit":                                    true,
	"julia_backward_iterates":                        true,
	"gamma_poles":                                    true,
	"gamma_residue":                                  true,
	"gamma_reflection":                               true,
	"gamma_recurrence":                               true,
	"zeta_functional_equation":                       true,
	"zeta_trivial_zeros":                             true,
	"zeta_even_value":                                true,
	"zeta_related_data":                              true,
	"zeta_data":                                      true,
	"winding_number":                                 true,
	"count_zeros_annulus":                            true,
	"rouche_count":                                   true,
	"dominant_term_zeros":                            true,
	"residue_integral":                               true,
	"residue_sum":                                    true,
	"residue_sum_alt":                                true,
	"arg":                                            true,
	"abs":                                            true,
	"sgn":                                            true,
	"sign":                                           true,
	"arc_path":                                       true,
	"bounded_on":                                     true,
	"circle_path":                                    true,
	"continuous":                                     true,
	"domain":                                         true,
	"ellipse_path":                                   true,
	"hyperbola_path":                                 true,
	"im":                                             true,
	"is_bounded":                                     true,
	"is_closed":                                      true,
	"is_compact":                                     true,
	"is_conformal":                                   true,
	"is_connected":                                   true,
	"is_open":                                        true,
	"is_region":                                      true,
	"line_path":                                      true,
	"ml_bound":                                       true,
	"modulus":                                        true,
	"parabola_path":                                  true,
	"path_angle":                                     true,
	"path_int":                                       true,
	"path_length":                                    true,
	"path_tangent":                                   true,
	"polar":                                          true,
	"re":                                             true,
	"complex_diff":                                   true,
	"complex_diff_info":                              true,
	"contour_bound":                                  true,
	"contour_int":                                    true,
	"contour_length":                                 true,
	"cr_test":                                        true,
	"is_analytic":                                    true,
	"is_differentiable":                              true,
	"is_holomorphic":                                 true,
	"root":                                           true,
	"roots":                                          true,
	"roots_unity":                                    true,
	"set_props":                                      true,
	"segment_path":                                   true,
	"bernoulli":                                      true,
	"bernoulli_poly":                                 true,
	"series":                                         true,
	"count_zeros_disk":                               true,
	"count_zeros":                                    true,
	"argument_principle":                             true,
	"limit":                                          true,
	// Commands below were unreachable because they had switch cases in
	// executeStandaloneCommandRepl but were missing from this map.
	"lp_simplex_data":                   true,
	"lp_basis_data":                     true,
	"lp_dual_data":                      true,
	"lp_complementary_slackness_data":   true,
	"lp_rhs_range_data":                 true,
	"lp_cost_range_data":                true,
	"lp_two_phase_data":                 true,
	"ip_branch_bound_data":              true,
	"add_nx_iteration":                  true,
	"add_nx_system_iteration":           true,
	"stationary_point_classify":         true,
	"normal_equations_data":             true,
	"matrix_norm_data":                  true,
	"vector_norm_data":                  true,
	"diagonal_dominance_data":           true,
	"root_tolerance_data":               true,
	"root_condition_data":               true,
	"linear_iteration_matrix_data":      true,
	"linear_iteration_convergence_data": true,
	"linear_iteration_stopping_data":    true,
	"simple_iteration_stopping_data":    true,
	"iteration_rate_data":               true,
	"contraction_interval_data":         true,
	"nonlinear_contraction_box_data":    true,
	"nonlinear_jacobian_data":           true,
	"nonlinear_stopping_data":           true,
	"linear_residual_bound_data":        true,
	"induced_instability_data":          true,
	"expression_condition_data":         true,
	"dimensional_consistency_data":      true,
	"model_sensitivity_data":            true,
	"either_or_model_data":              true,
	"piecewise_linear_model_data":       true,
	"goal_programming_data":             true,
	"tsp_mtz_model_data":                true,
	"p_figure_round_data":               true,
	"inventory_eoq_data":                true,
}

var replCommandTopics = map[string]string{
	"truth_table":                   "logic",
	"boolean_truth_table":           "logic",
	"bool_simplify":                 "logic",
	"boolean_simplify":              "logic",
	"to_cnf":                        "logic",
	"boolean_cnf":                   "logic",
	"to_dnf":                        "logic",
	"boolean_dnf":                   "logic",
	"sat":                           "logic",
	"boolean_sat":                   "logic",
	"tautology":                     "logic",
	"is_tautology":                  "logic",
	"contradiction":                 "logic",
	"is_contradiction":              "logic",
	"implies":                       "logic",
	"logic_implies":                 "logic",
	"equivalent":                    "logic",
	"logic_equiv":                   "logic",
	"graph_data":                    "graph",
	"graph_adjacency_matrix":        "graph",
	"graph_incidence_matrix":        "graph",
	"graph_components":              "graph",
	"graph_bfs":                     "graph",
	"graph_dfs":                     "graph",
	"graph_shortest_path":           "graph",
	"graph_mst":                     "graph",
	"graph_chromatic_number":        "graph",
	"graph_max_matching":            "graph",
	"graph_max_flow":                "graph",
	"continued_fraction":            "number",
	"continued_fraction_sqrt":       "number",
	"pell":                          "number",
	"prime_pi":                      "number",
	"mobius_mu":                     "number",
	"moebius_mu":                    "number",
	"liouville_lambda":              "number",
	"arith_function":                "number",
	"dirichlet_convolution":         "number",
	"is_multiplicative_arith":       "number",
	"dirichlet_character":           "number",
	"dirichlet_principal_character": "number",
	"dirichlet_character_data":      "number",
	"dirichlet_l_data":              "number",
	"finite_field_character_data":   "number",
	"gauss_sum_data":                "number",
	"jacobi_sum_data":               "number",
	"constant_term_identity":        "number",
	"hasse_davenport_data":          "number",
	"finite_field_selberg_data":     "number",
	"probability_complement":        "probability", "probability_union": "probability", "probability_rules_data": "probability", "conditional_probability": "probability", "joint_probability": "probability", "bayes_probability": "probability", "bayes_data": "probability", "independent_events": "probability", "total_probability": "probability", "total_probability_data": "probability", "joint_discrete_data": "probability", "joint_marginal_x": "probability", "joint_marginal_y": "probability", "conditional_y_given_x": "probability", "conditional_x_given_y": "probability", "conditional_expectation_y_given_x": "probability", "conditional_expectation_x_given_y": "probability", "joint_independent": "probability", "joint_expectation_data": "probability", "total_expectation": "probability", "total_expectation_data": "probability", "bivariate_continuous_formulas": "probability", "markov_chain_data": "probability", "markov_path_probability": "probability", "markov_n_step_matrix": "probability", "markov_n_step_probability": "probability", "markov_absolute_distribution": "probability", "markov_stationary_distribution": "probability", "markov_classify": "probability", "markov_limiting_distribution": "probability", "gambler_ruin_probability": "probability", "gambler_win_probability": "probability", "gambler_duration": "probability", "casino_ruin_probability": "probability", "casino_duration": "probability", "simple_random_walk_data": "probability", "simple_random_walk_pmf": "probability", "simple_random_walk_return_probability": "probability", "simple_random_walk_return_probability_n": "probability", "simple_random_walk_first_return_probability": "probability", "reflecting_walk_limiting_distribution": "probability", "branching_offspring_data": "probability", "branching_random_sum_pgf": "probability", "branching_generation_pgf": "probability", "branching_generation_distribution": "probability", "branching_generation_moments": "probability", "branching_extinction": "probability", "branching_eventual_extinction": "probability", "discrete_uniform_data": "probability", "bernoulli_data": "probability", "binomial_data": "probability", "geometric_g1_data": "probability", "geometric_g0_data": "probability", "negative_binomial_g1_data": "probability", "negative_binomial_g0_data": "probability", "poisson_data": "probability", "poisson_rare_event_data": "probability", "discrete_uniform_pmf": "probability", "bernoulli_pmf": "probability", "binomial_pmf": "probability", "geometric_g1_pmf": "probability", "geometric_g0_pmf": "probability", "negative_binomial_g1_pmf": "probability", "negative_binomial_g0_pmf": "probability", "poisson_pmf": "probability", "pgf_from_pmf": "probability", "pgf_coeff": "probability", "pgf_mean_variance": "probability", "pgf_sum_independent": "probability", "pgf_scale": "probability", "pgf_identify": "probability", "simple_epidemic_rate": "probability", "simple_epidemic_waiting_moments": "probability", "simple_epidemic_duration": "probability", "simple_epidemic_deterministic": "probability", "simple_epidemic_state_pmf": "probability", "general_epidemic_parameter": "probability", "general_epidemic_deterministic": "probability", "general_epidemic_transition": "probability", "general_epidemic_path_probability": "probability", "general_epidemic_survivor_distribution": "probability", "general_epidemic_outbreak_approx": "probability", "continuous_uniform_data": "probability", "continuous_uniform_quantile": "probability", "exponential_data": "probability", "exponential_quantile": "probability", "gamma_integer_data": "probability", "normal_data": "probability", "standard_normal_data": "probability", "brownian_data": "probability", "brownian_path": "probability", "brownian_interval_probability": "probability", "brownian_markov_interval_probability": "probability", "brownian_bridge_data": "probability", "brownian_bridge_interval_probability": "probability", "brownian_hitting_data": "probability", "brownian_hitting_cdf": "probability", "brownian_hitting_survival": "probability", "brownian_hitting_pdf": "probability", "brownian_maximum_data": "probability", "brownian_maximum_cdf": "probability", "drifted_brownian_data": "probability", "drifted_brownian_path": "probability", "drifted_brownian_interval_probability": "probability", "drifted_brownian_markov_interval_probability": "probability", "drifted_brownian_bridge_interval_probability": "probability", "geometric_brownian_data": "probability", "geometric_brownian_path": "probability", "geometric_brownian_interval_probability": "probability", "geometric_brownian_markov_interval_probability": "probability", "geometric_brownian_bridge_interval_probability": "probability", "geometric_brownian_hitting_cdf": "probability", "geometric_brownian_hitting_survival": "probability", "chi_square_data": "probability", "clt_data": "probability", "exponential_memoryless_data": "probability", "exponential_minimum_data": "probability", "probability_integral_transform": "probability", "normal_simulation_transform": "probability", "exponential_table_transform": "probability", "discrete_inverse_cdf": "probability", "binomial_inverse_cdf": "probability", "survival_from_pdf": "probability", "life_expectancy_from_survival": "probability", "mortality_from_survival": "probability", "survival_from_mortality": "probability", "life_table_expectation": "probability", "life_table_interval_mortality": "probability", "stationary_age_density": "probability", "stable_age_density": "probability", "population_pyramid_bins": "probability", "spatial_dispersion_statistic": "probability", "spatial_dispersion_test": "probability", "hopkins_statistic": "probability", "hopkins_test": "probability", "spatial_poisson_count_data": "probability", "spatial_poisson_count_pmf": "probability", "spatial_poisson_count_cdf": "probability", "spatial_poisson_count_at_least": "probability", "spatial_rectangle_points": "probability", "rayleigh_nearest_data": "probability", "rayleigh_nearest_cdf": "probability", "rayleigh_nearest_survival": "probability", "rayleigh_nearest_between": "probability", "nearest_neighbor_1d_data": "probability", "nearest_neighbor_3d_data": "probability", "event_size_moments": "probability", "compound_poisson_data": "probability", "compound_poisson_from_table": "probability", "compound_poisson_index": "probability", "point_process_dispersion": "probability", "compound_poisson_geometric_g1_data": "probability", "compound_poisson_geometric_g0_data": "probability", "compound_poisson_bernoulli_data": "probability", "compound_poisson_poisson_size_data": "probability", "poisson_process_count_data": "probability", "poisson_process_interval_data": "probability", "poisson_process_count_pmf": "probability", "poisson_process_count_cdf": "probability", "poisson_process_count_at_least": "probability", "poisson_process_interval_pmf": "probability", "poisson_waiting_time_data": "probability", "poisson_waiting_survival": "probability", "poisson_waiting_cdf": "probability", "poisson_nth_arrival_data": "probability", "poisson_simulation_scale": "probability", "poisson_rate_from_mean_interval": "probability", "poisson_mean_interval": "probability", "multivariate_poisson_split": "probability", "multivariate_poisson_superpose": "probability", "multivariate_poisson_type_probabilities": "probability", "multivariate_poisson_type_pmf": "probability", "multivariate_poisson_joint_pmf": "probability", "nhpp_intensity": "probability", "nhpp_interval_intensity": "probability", "nhpp_count_data": "probability", "nhpp_interval_count_data": "probability", "nhpp_count_pmf": "probability", "nhpp_count_cdf": "probability", "nhpp_first_event_data": "probability", "nhpp_next_event_data": "probability", "nhpp_simulation_recurrence": "probability",
	"linkage_gametes": "probability", "linkage_backcross_expected": "probability", "linkage_recombinant_fraction": "probability", "linkage_backcross_compare": "probability",
	"assume": "calculus", "assumptions": "calculus", "clear_assumptions": "calculus", "int": "calculus", "diff": "calculus", "partial": "calculus", "gradient": "calculus", "divergence": "calculus", "curl": "calculus", "hessian": "calculus", "jacobian": "calculus", "laplacian": "calculus", "conservative_field": "calculus", "is_conservative_field": "calculus", "iterated_integral": "calculus", "double_integral": "calculus", "triple_integral": "calculus", "volume_integral": "calculus", "line_integral_scalar": "calculus", "line_integral_vector": "calculus", "apart": "calculus", "defint": "calculus", "verify": "calculus", "series": "calculus", "series_coeff": "calculus", "inverse_series": "calculus", "local_inverse": "calculus", "legendre_p": "calculus", "associated_legendre": "calculus", "harmonic_dimension": "calculus", "harmonic_polynomial_data": "calculus", "is_harmonic_polynomial": "calculus", "spherical_harmonic": "calculus", "spherical_harmonic_data": "calculus", "spherical_orthogonality": "calculus", "spherical_orthogonal_action": "calculus", "spherical_addition_theorem": "calculus", "funk_hecke_formula": "calculus", "spherical_poisson_kernel": "calculus", "spherical_dirichlet_formula": "calculus", "spherical_fourier_transform": "calculus", "spherical_gaussian_fourier_eigen": "calculus", "su2_representation_data": "calculus", "dirichlet_beta_integral": "calculus", "selberg_integral": "calculus", "selberg_recurrence_data": "calculus", "selberg_anderson_data": "calculus", "aomoto_integral": "calculus", "aomoto_extension": "calculus", "laguerre_selberg_integral": "calculus", "mehta_dyson_integral": "calculus", "selberg_simplex_integral": "calculus", "stieltjes_jacobi_equilibrium": "calculus", "jacobi_discriminant": "calculus", "laguerre_discriminant": "calculus", "hermite_discriminant": "calculus", "laguerre_l": "calculus", "besselj_series": "calculus", "bessely_series": "calculus", "bessel_data": "calculus", "parabolic_cylinder_data": "calculus", "struve_data": "calculus", "lommel_data": "calculus", "anger_weber_data": "calculus", "bessel_asymptotic": "calculus", "bessel_zero_data": "calculus", "spherical_bessel_data": "calculus", "kelvin_data": "calculus", "hankel_transform_data": "calculus", "special_function_registry": "calculus", "special_function_data": "calculus", "special_function_identity": "calculus", "special_function_aliases": "calculus", "special_function_strategy": "calculus", "special_function_strategies": "calculus", "elliptic_integral_data": "calculus", "carlson_integral_data": "calculus", "theta_function_data": "calculus", "jacobi_elliptic_data": "calculus", "jacobi_elliptic_identity": "calculus", "weierstrass_data": "calculus", "weierstrass_invariants": "calculus", "modular_function_data": "calculus", "elliptic_curve_weierstrass_link": "calculus", "frobenius_solve": "calculus", "ode_series": "calculus", "greens_function": "calculus", "sturm_liouville_solve": "calculus", "orthogonal_expand": "calculus", "fourier_legendre": "calculus", "fourier_bessel": "calculus", "limit": "calculus", "abel_sum": "calculus", "abel_mean": "calculus", "cesaro_mean": "calculus", "fractional_integral": "calculus", "lagrange_inversion": "calculus", "infinite_product_data": "calculus", "euler_maclaurin": "calculus", "stirling": "calculus", "asymptotic": "calculus", "steepest_descent": "calculus", "stationary_phase": "calculus", "besselj_stationary_phase": "calculus", "stationary_phase_bessel": "calculus", "laplace": "calculus", "ilaplace": "calculus", "inverse_laplace": "calculus", "laplace_solve_ode": "calculus", "transfer_function": "calculus", "laplace_periodic": "calculus", "laplace_transform_derivative": "calculus", "laplace_transform_integral": "calculus", "fourier": "calculus", "hilbert": "calculus", "ifourier": "calculus", "inverse_fourier": "calculus", "fourier_series": "calculus", "fourier_conv": "calculus", "pde_solve_fourier": "calculus", "abel_integral": "calculus", "inverse_abel": "calculus", "volterra_convolution": "calculus", "volterra_solve": "calculus", "abel_solve": "calculus", "wiener_hopf": "calculus", "series_radius": "calculus", "series_radius_coeffs": "calculus", "kummer_route_corpus": "calculus", "kummer_corpus": "calculus", "cauchy_principal_value": "complex", "cauchy_jump": "complex", "cauchy_singular_solve": "complex", "poincare_bertrand": "complex", "cauchy_linear_solve": "complex", "double_layer_jump": "complex", "double_layer_dirichlet": "complex",
	"poisson_kernel_disk": "complex", "poisson_integral": "complex", "dirichlet_disk_solve": "complex", "dirichlet_conformal_disk": "complex", "greens_function_disk": "complex", "dirichlet_semidisk_example": "complex",
	"matrix_det": "algebra", "matrix_trace": "algebra", "matrix_transpose": "algebra", "matrix_inverse": "algebra", "matrix_rref": "algebra", "matrix_rank": "algebra", "matrix_nullspace": "algebra", "matrix_rowspace": "algebra", "matrix_colspace": "algebra", "matrix_charpoly": "algebra", "matrix_diagonalization": "algebra", "matrix_diagonalize": "algebra", "matrix_jordan_diagnostics": "algebra", "smith_normal_form": "algebra", "smith_form": "algebra", "integer_smith_normal_form": "algebra", "abelian_group_decomposition": "algebra", "fg_abelian_group": "algebra", "chain_complex_homology": "algebra", "cubical_homology": "algebra", "cubical_boundary": "algebra", "abelian_tensor": "algebra", "abelian_tor": "algebra", "abelian_ext": "algebra", "abelian_hom": "algebra", "abelian_derived_data": "algebra", "simplicial_homology": "algebra", "simplicial_boundary": "algebra", "relative_homology": "algebra", "relative_chain_homology": "algebra", "relative_simplicial_homology": "algebra", "simplicial_relative_homology": "algebra", "mayer_vietoris_simplicial": "algebra", "simplicial_mayer_vietoris": "algebra", "mayer_vietoris_homology": "algebra", "chain_map_validate": "algebra", "induced_homology_map": "algebra", "chain_homotopy_validate": "algebra", "lie_algebra_cohomology": "algebra", "chevalley_eilenberg_cohomology": "algebra", "lie_algebra_structure": "algebra", "lie_algebra_data": "algebra", "lie_algebra_validate": "algebra", "lie_algebra_bracket": "algebra", "lie_bracket_table": "algebra", "lie_center": "algebra", "lie_commutator_ideal": "algebra", "lie_derived_series": "algebra", "lie_lower_central_series": "algebra", "lie_adjoint_matrices": "algebra", "lie_killing_form": "algebra", "lie_group_membership": "algebra", "lie_standard_representation": "algebra", "lie_compact_group_data": "algebra", "young_diagram": "algebra", "algebraic_integral_classification": "calculus", "hook_length_dimension": "algebra", "symmetric_group_character_table": "algebra", "symmetric_group_branching": "algebra", "symmetric_group_character": "algebra", "symmetric_group_character_inner_product": "algebra", "schur_functor_dimension": "algebra", "lie_maximal_torus": "algebra", "lie_weyl_group_order": "algebra", "lie_weyl_integral_formula": "algebra", "lie_fundamental_group": "algebra", "lie_analytic_integrality": "algebra", "lie_character_orthogonality": "algebra", "lie_exterior_power": "algebra", "lie_symmetric_power": "algebra", "lie_dual_representation": "algebra", "lie_spin_representation": "algebra", "lie_small_rank_isomorphism": "algebra", "lie_tensor_product": "algebra", "lie_algebra_membership": "algebra", "lie_tangent_algebra": "algebra", "lie_matrix_adjoint": "algebra", "lie_matrix_bracket": "algebra", "lie_matrix_exp_metadata": "algebra", "lie_one_parameter_subgroup": "algebra", "lie_homomorphism_check": "algebra", "bch_expansion": "algebra", "lie_low_dimensional_classification": "algebra", "group_cohomology": "algebra", "finite_group_cohomology": "algebra", "spectral_sequence_page": "algebra", "spectral_sequence_advance": "algebra", "hochschild_homology": "algebra", "cyclic_operator_data": "algebra", "cyclic_homology": "algebra",
	"gcd": "polynomial", "xgcd": "polynomial", "poly_div": "polynomial", "poly_gcd": "polynomial", "poly_xgcd": "polynomial", "poly_coprime": "polynomial", "lcm": "polynomial", "sqf": "polynomial", "factor": "polynomial", "cyclotomic": "polynomial", "groebner": "polynomial", "solve": "polynomial", "expand": "polynomial", "collect": "polynomial", "queue_notation": "probability", "mm1_queue": "probability", "mmn_queue": "probability", "mminf_queue": "probability", "markov_queue_equilibrium": "probability", "mg1_pollaczek": "probability", "normal": "polynomial", "rationalize": "polynomial", "substitute": "polynomial", "subs": "polynomial", "decompose": "polynomial", "resultant": "polynomial", "disc": "polynomial", "galois_group": "polynomial", "is_solvable_by_radicals": "polynomial", "polynomial_automorphism_group": "polynomial", "cfeas": "polynomial", "rfeas": "polynomial", "feasibility": "polynomial", "nullstellensatz": "polynomial",
	"gosper_sum": "number", "wz_verify": "number", "wz_certificate": "number", "wz_generate": "number", "creative_telescoping": "number", "zeilberger": "number", "sister_celine": "number", "fasenmyer": "number", "algorithm_hyper": "number", "hyper_recurrence_solve": "number", "cfinite_data": "number", "cfinite_term": "number", "cfinite_gf": "number", "cfinite_generating_function": "number", "cfinite_from_gf": "number", "cfinite_closure": "number", "dfinite_to_recurrence": "number", "holonomic_data": "number", "p_recursive_data": "number", "holonomic_closure": "number", "algebraic_series_data": "number", "algebraic_to_dfinite": "number", "puiseux_newton": "number", "newton_polygon": "number", "algebraic_closure_data": "number", "mod": "number", "mod_inverse": "number", "solve_congruence": "number", "crt": "number", "linear_diophantine": "number", "euler_phi": "number", "factorial": "number", "choose": "number", "binomial": "number", "permutation_count": "number", "permutations_count": "number", "combination_count": "number", "combinations_count": "number", "partition_number": "number", "integer_partitions": "number", "partition_gf": "number", "partition_identity": "number", "partition_omega_rule": "number", "partition_omega_reduce": "number", "partition_gf_check": "number", "partition_graphical_data": "number", "partition_congruence": "number", "q_pochhammer": "number", "q_binomial": "number", "q_binomial_theorem": "number", "q_binomial_theorem_verify": "number", "jackson_q_integral": "number", "q_gamma": "number", "q_beta": "number", "ramanujan_1psi1": "number", "basic_hypergeometric": "number", "q_ultraspherical_data": "number", "q_mellin_link": "number", "q_derivative": "number", "q_elementary": "number", "bilateral_basic_hypergeometric": "number", "basic_hypergeometric_bilateral": "number", "q_hypergeometric_classification": "number", "q_orthogonal_family": "number", "hypergeometric_2f1": "number", "hypergeometric_pfq": "number", "hypergeometric_transform": "number", "hypergeometric_reduction": "number", "hypergeometric_identity": "number", "hypergeometric_identity_match": "number", "hypergeometric_wz_certificate": "number", "meijer_g_data": "number", "meijer_g_hypergeometric_link": "number", "q_series_identity": "number", "bailey_transform": "number", "bailey_lemma": "number", "bailey_pair": "number", "bailey_chain": "number", "rogers_ramanujan": "number", "rogers_ramanujan_verify": "number", "watson_8phi7": "number", "jackson_q_dougall": "number", "andrews_gordon": "number", "bell_number": "number", "catalan_number": "number", "stirling1": "number", "stirling_first": "number", "stirling1_unsigned": "number", "stirling_first_unsigned": "number", "stirling2": "number", "stirling_second": "number", "derangements": "number", "combinatorics_data": "number", "units_mod": "number", "order_mod": "number", "is_cyclic_unit_group": "number", "primitive_roots": "number", "fraction_to_decimal": "number", "decimal_period": "number", "repetend_length": "number", "decimal_to_fraction": "number", "constructible_ngon": "number", "is_constructible_polygon": "number", "constructible_polygon_data": "number", "isprime": "number", "factorint": "number", "tau": "number", "divisor_count": "number", "sigma": "number", "divisor_sum": "number", "divisors": "number", "divisor_structure": "number", "is_perfect": "number", "perfect_number": "number", "mersenne": "number", "fermat_number": "number", "perfect_number_data": "number", "polygonal": "number", "pyramidal": "number", "is_triangular": "number", "is_polygonal": "number", "primes_upto": "number", "primes_in_range": "number", "sieve": "number", "legendre_symbol": "number", "jacobi_symbol": "number", "quadratic_residue": "number", "is_quadratic_residue": "number", "quadratic_residues": "number", "euler_criterion": "number", "pythagorean_triple": "number", "primitive_pythagorean_triples": "number", "primitive_pythagorean_triples_by_hypotenuse": "number", "pythagorean_triples_with_leg": "number", "is_pythagorean_triple": "number", "is_sum_two_squares": "number", "sum_two_squares": "number", "sum_two_squares_prime": "number", "sum_two_squares_data": "number", "solve_a2_plus_2_eq_b3": "number", "fermat_n4_obstruction": "number", "fibonacci": "number", "fibonacci_divides": "number", "fibonacci_multiple_classes": "number", "solve_poly_congruence": "number", "count_poly_congruence": "number", "bernoulli": "number", "bernoulli_poly": "number", "gaussian_norm": "algebra", "gaussian_units": "algebra", "gaussian_div": "algebra", "gaussian_gcd": "algebra", "gaussian_xgcd": "algebra", "quadratic_imaginary_norm": "algebra", "quadratic_imaginary_ring_data": "algebra", "perm_cycles": "algebra", "perm_order": "algebra", "perm_sign": "algebra", "group_generated": "algebra", "conjugacy_class": "algebra", "centralizer": "algebra", "center": "algebra", "sylow_data": "algebra", "ideal_generated_by": "algebra", "ideal_sum": "algebra", "ideal_product": "algebra", "is_principal_ideal": "algebra", "principal_ideal_generator": "algebra", "ideal_membership": "algebra", "quotient_ring_data": "algebra", "coset_reduce": "algebra", "evaluation_hom_data": "algebra", "is_prime_ideal": "algebra", "is_maximal_ideal": "algebra", "prime_ideal_data": "algebra", "field_characteristic": "algebra", "prime_field": "algebra", "extension_degree": "algebra", "extension_basis": "algebra", "minimal_polynomial": "algebra", "is_algebraic_over": "algebra", "is_transcendental_over": "algebra", "quotient_field_data": "algebra", "splitting_field_data": "algebra", "finite_field_data": "algebra", "finite_field_isomorphism_data": "algebra", "primitive_element": "algebra", "field_of_fractions_data": "algebra", "fraction_lowest_terms": "algebra", "poly_content": "algebra", "primitive_part": "algebra", "sup_norm": "calculus", "max_metric": "calculus", "pointwise_limit_data": "calculus", "uniform_convergence_data": "calculus", "function_space_limit_data": "calculus", "ivt_certify": "calculus", "fixed_point_theorem": "calculus", "boundedness_theorem": "calculus", "extreme_value_theorem": "calculus", "sequence_limit": "calculus", "is_null_sequence": "calculus", "sequence_convergence_data": "calculus", "metric_sequence_converges": "calculus", "eventually_constant": "calculus", "product_sequence_convergence_data": "calculus", "cantor_distance": "calculus", "cantor_ball": "calculus", "shift_map": "calculus", "lipschitz_check": "calculus", "equivalent_metrics_data": "calculus", "distance2d": "calculus", "norm2d": "calculus", "distance_nd": "calculus", "taxicab_distance": "calculus", "discrete_metric": "calculus", "mixed_metric2d": "calculus", "open_ball": "calculus", "closed_ball": "calculus", "pullback_metric_data": "calculus", "product_metric_data": "calculus", "closure": "calculus", "interior": "calculus", "boundary": "calculus", "is_open_set": "calculus", "is_closed_set": "calculus", "is_dense": "calculus", "is_nowhere_dense": "calculus", "is_countable": "calculus", "cardinality_class": "calculus", "countability_data": "calculus",
	"bisection": "roots", "find_root": "roots", "newton": "roots", "nsolve": "roots", "newton_multiple": "roots", "schroder_multiple": "roots", "estimate_multiplicity": "roots", "newton_aitken_multiple": "roots", "sturm_sequence": "roots", "sturm_count": "roots", "sturm_isolate": "roots", "real_roots": "roots", "descartes_variations": "roots", "budan_count": "roots", "cauchy_upper_bound": "roots", "vincent_isolate": "roots", "adams_stop": "roots", "oliver_stop": "roots", "igarashi_stop": "roots", "garwick_stop": "roots", "presic_safe_start": "roots", "smale_alpha": "roots", "alpha_theory": "roots", "certify_root": "roots", "homotopy_root": "roots", "wilf_count": "roots", "wilf_isolate": "roots", "mu_norm": "roots", "system_condition": "roots", "root_diagnostics": "roots", "secant": "roots", "false_position": "roots", "fixed_point": "roots", "fixed_point_diagnostic": "roots", "aitken_delta2": "roots", "steffensen": "roots", "horner": "roots", "shaw_traub": "roots", "pan_multipoint": "roots", "routh_hurwitz": "roots", "hurwitz_stable": "roots", "nyquist_stable": "roots", "feedback_stability": "roots", "schur_stability": "roots", "bernoulli_root": "roots", "qd_roots": "roots", "lehmer_schur": "roots", "graeffe_square": "roots", "graeffe_moduli": "roots", "root_radii": "roots", "recursive_radius_split": "roots", "muller": "roots", "laguerre": "roots", "bairstow": "roots", "jenkins_traub": "roots", "nroots": "roots", "all_roots": "roots", "poly_roots": "roots", "durand_kerner": "roots", "ehrlich_aberth": "roots", "nourein": "roots", "nourein_improved": "roots", "durand_kerner_improved": "roots", "ehrlich_aberth_improved": "roots",
	"divided_differences": "interp", "lagrange_interp": "interp", "lagrange_interp_eval": "interp", "neville_interp": "interp", "hermite_interp": "interp", "hermite_interp_eval": "interp", "parametric_lagrange": "interp", "parametric_lagrange_eval": "interp", "parametric_hermite_curve": "interp", "parametric_hermite_eval": "interp", "bezier_curve": "interp", "bezier_curve_eval": "interp", "natural_cubic_spline": "interp", "natural_cubic_spline_eval": "interp", "clamped_cubic_spline": "interp", "clamped_cubic_spline_eval": "interp", "newton_interp": "interp", "newton_interp_eval": "interp", "newton_forward": "interp", "newton_backward": "interp",
	"endpoint_diff3": "quadrature", "midpoint_diff3": "quadrature", "midpoint_diff5": "quadrature", "endpoint_diff5": "quadrature", "second_derivative_midpoint": "quadrature", "richardson_diff": "quadrature", "trapezoid_rule": "quadrature", "simpson_rule": "quadrature", "newton_cotes_closed": "quadrature", "newton_cotes_open": "quadrature", "composite_trapezoid": "quadrature", "composite_midpoint": "quadrature", "composite_simpson": "quadrature", "romberg": "quadrature", "adaptive_quadrature": "quadrature", "gaussian_quadrature": "quadrature", "gaussian_double_integral": "quadrature", "improper_endpoint": "quadrature", "improper_infinite": "quadrature",
	"gaussian_elimination": "linear", "gaussian_elimination_pp": "linear", "gaussian_elimination_spp": "linear", "lu_factorization": "linear", "ldlt_factorization": "linear", "cholesky_factorization": "linear", "crout_tridiagonal": "linear", "cond_linear": "linear", "distance_singular": "linear", "iterative_refinement": "linear", "jacobi_iteration": "linear", "gauss_seidel": "linear", "sor": "linear", "conjugate_gradient": "linear", "preconditioned_conjugate_gradient": "linear",
	"euler_ivp": "ivp", "taylor_ivp": "ivp", "midpoint_ivp": "ivp", "modified_euler_ivp": "ivp", "rk4_ivp": "ivp", "rkf45_ivp": "ivp", "adams_pc_ivp": "ivp", "adams_pc_variable_ivp": "ivp", "implicit_trapezoid_ivp": "ivp", "extrapolation_ivp": "ivp",
	"orthogonal_least_squares": "approx", "discrete_least_squares": "approx", "chebyshev_t": "approx", "chebyshev_monic": "approx", "chebyshev_economize": "approx", "pade_approx": "approx", "chebyshev_rational_approx": "approx", "trig_least_squares": "approx", "trig_least_squares_discrete": "approx",
	"power_method": "eigen", "power_method_aitken": "eigen", "symmetric_power_method": "eigen", "symmetric_power_method_aitken": "eigen", "inverse_power_method": "eigen", "householder_tridiagonal": "eigen", "qr_eigenvalues": "eigen", "svd": "eigen",
	"fixed_point_system": "nonlinear", "newton_system": "nonlinear", "broyden": "nonlinear", "steepest_descent_system": "nonlinear", "continuation_system": "nonlinear",
	"linear_bvp_fd": "bvp", "nonlinear_bvp_fd": "bvp", "linear_shooting": "bvp", "nonlinear_shooting": "bvp", "rayleigh_ritz_linear": "bvp", "rayleigh_ritz_cubic_spline": "bvp",
	"heat_forward": "pde", "heat_backward": "pde", "crank_nicolson": "pde", "wave_equation_fd": "pde", "poisson_fd": "pde", "finite_element_pde": "pde",
	"domain": "complex", "continuous": "complex", "bounded_on": "complex", "complex_diff": "complex", "complex_diff_info": "complex", "cr_test": "complex", "is_analytic": "complex", "is_differentiable": "complex", "is_holomorphic": "complex", "is_conformal": "complex", "re": "complex", "im": "complex", "arg": "complex", "abs": "complex", "sgn": "complex", "sign": "complex", "modulus": "complex", "polar": "complex", "root": "complex", "roots": "complex", "roots_unity": "complex", "laurent_series": "complex", "laurent_annuli": "complex", "laurent_series_on": "complex", "residue": "complex", "pole_order": "complex", "singularity_type": "complex", "principal_part": "complex", "laurent_coeff": "complex", "analytic_part": "complex", "singular_part": "complex", "zero_order": "complex", "vanishing_order": "complex", "count_zeros_disk": "complex", "count_zeros": "complex", "count_zeros_annulus": "complex", "argument_principle": "complex", "winding_number": "complex", "rouche_count": "complex", "dominant_term_zeros": "complex", "residue_integral": "complex", "residue_sum": "complex", "residue_sum_alt": "complex", "mobius": "complex", "mobius_inverse": "complex", "mobius_compose": "complex", "cross_ratio": "complex", "mobius_from_points": "complex", "circle_image": "complex", "line_image": "complex", "mobius_fixed_points": "complex", "schwarz_christoffel": "complex", "sc_map": "complex", "schwarz_christoffel_derivative": "complex", "sc_derivative": "complex", "complex_potential": "complex", "velocity_from_potential": "complex", "velocity_potential": "complex", "stream_function": "complex", "uniform_flow": "complex", "source_flow": "complex", "sink_flow": "complex", "vortex_flow": "complex", "doublet_flow": "complex", "superpose_flows": "complex", "flow_map": "complex", "cylinder_flow": "complex", "joukowski": "complex", "joukowski_inverse": "complex", "quadratic_normal_form": "complex", "quadratic_conjugacy": "complex", "escape_radius": "complex", "orbit": "complex", "iterate": "complex", "fixed_points": "complex", "periodic_points": "complex", "cycle_multiplier": "complex", "cycle_type": "complex", "mandelbrot_escape_time": "complex", "mandelbrot_member": "complex", "julia_orbit": "complex", "julia_backward_iterates": "complex", "gamma_poles": "complex", "gamma_residue": "complex", "gamma_reflection": "complex", "gamma_recurrence": "complex", "zeta_functional_equation": "complex", "zeta_trivial_zeros": "complex", "zeta_even_value": "complex", "zeta_related_data": "complex", "zeta_data": "complex", "kummer_recurrences": "complex", "tricomi_recurrences": "complex", "kummer_addition": "complex", "tricomi_addition": "complex", "kummer_multiplication": "complex", "tricomi_multiplication": "complex", "whittaker_m_recurrences": "complex", "whittaker_w_recurrences": "complex", "whittaker_m_addition": "complex", "whittaker_w_addition": "complex", "whittaker_m_multiplication": "complex", "whittaker_w_multiplication": "complex", "is_open": "complex", "is_closed": "complex", "is_connected": "complex", "is_region": "complex", "is_bounded": "complex", "is_compact": "complex", "set_props": "complex", "line_path": "complex", "segment_path": "complex", "circle_path": "complex", "arc_path": "complex", "ellipse_path": "complex", "parabola_path": "complex", "hyperbola_path": "complex", "image_path": "complex", "path_int": "complex", "contour_int": "complex", "path_length": "complex", "contour_length": "complex", "ml_bound": "complex", "contour_bound": "complex", "path_tangent": "complex", "image_tangent": "complex", "path_angle": "complex",
}

var replCommandHelpEntries = map[string]replCommandHelp{
	"assume":                                      {Name: "assume", Usage: "assume(symbol, predicate) or assume(symbol relation 0)", Description: "Record symbolic domain assumptions used by guarded simplification.", Example: "assume(x > 0)", Topic: "calculus"},
	"assumptions":                                 {Name: "assumptions", Usage: "assumptions()", Description: "List current symbolic domain assumptions.", Example: "assumptions()", Topic: "calculus"},
	"clear_assumptions":                           {Name: "clear_assumptions", Usage: "clear_assumptions()", Description: "Clear all symbolic domain assumptions.", Example: "clear_assumptions()", Topic: "calculus"},
	"partial":                                     {Name: "partial", Usage: "partial(expr, var)", Description: "Exact partial derivative with respect to one variable.", Example: "partial(x^2*y, x)", Topic: "calculus"},
	"gradient":                                    {Name: "gradient", Usage: "gradient(expr, [vars])", Description: "Exact gradient vector.", Example: "gradient(x^2+y^2, [x,y])", Topic: "calculus"},
	"divergence":                                  {Name: "divergence", Usage: "divergence([field], [vars])", Description: "Exact divergence of a vector field.", Example: "divergence([x^2,y^2], [x,y])", Topic: "calculus"},
	"curl":                                        {Name: "curl", Usage: "curl([field], [vars])", Description: "Exact scalar 2D curl or 3D curl vector.", Example: "curl([-y,x], [x,y])", Topic: "calculus"},
	"hessian":                                     {Name: "hessian", Usage: "hessian(expr, [vars])", Description: "Exact Hessian matrix.", Example: "hessian(x^2*y+y^3, [x,y])", Topic: "calculus"},
	"jacobian":                                    {Name: "jacobian", Usage: "jacobian([functions], [vars])", Description: "Exact Jacobian matrix.", Example: "jacobian([x*y,x^2+y], [x,y])", Topic: "calculus"},
	"laplacian":                                   {Name: "laplacian", Usage: "laplacian(expr, [vars])", Description: "Exact scalar Laplacian.", Example: "laplacian(x^2+y^2, [x,y])", Topic: "calculus"},
	"conservative_field":                          {Name: "conservative_field", Usage: "conservative_field([field], [vars])", Description: "Curl-based conservative-field certificate.", Example: "conservative_field([2*x*y,x^2], [x,y])", Topic: "calculus"},
	"is_conservative_field":                       {Name: "is_conservative_field", Usage: "is_conservative_field([field], [vars])", Description: "Alias for conservative_field.", Example: "is_conservative_field([2*x*y,x^2], [x,y])", Topic: "calculus"},
	"iterated_integral":                           {Name: "iterated_integral", Usage: "iterated_integral(expr, var1, a1, b1[, ...])", Description: "Sequential exact definite integrals.", Example: "iterated_integral(x*y, x, 0, 1, y, 0, 2)", Topic: "calculus"},
	"double_integral":                             {Name: "double_integral", Usage: "double_integral(expr, x, a, b, y, c, d)", Description: "Exact two-variable iterated integral.", Example: "double_integral(x*y, x, 0, 1, y, 0, 2)", Topic: "calculus"},
	"triple_integral":                             {Name: "triple_integral", Usage: "triple_integral(expr, x, a, b, y, c, d, z, e, f)", Description: "Exact three-variable iterated integral.", Example: "triple_integral(x*y*z, x,0,1,y,0,1,z,0,1)", Topic: "calculus"},
	"volume_integral":                             {Name: "volume_integral", Usage: "volume_integral(expr, x, a, b, y, c, d, z, e, f)", Description: "Alias for triple_integral.", Example: "volume_integral(1, x,0,1,y,0,1,z,0,1)", Topic: "calculus"},
	"line_integral_scalar":                        {Name: "line_integral_scalar", Usage: "line_integral_scalar(expr, [vars], [path], t, a, b)", Description: "Exact scalar line integral int_C f ds for supported curves.", Example: "line_integral_scalar(1, [x,y], [t,0], t, 0, 2)", Topic: "calculus"},
	"line_integral_vector":                        {Name: "line_integral_vector", Usage: "line_integral_vector([field], [vars], [path], t, a, b)", Description: "Exact vector line integral int_C F dot dr for supported curves.", Example: "line_integral_vector([y,x], [x,y], [t,t], t, 0, 1)", Topic: "calculus"},
	"matrix_det":                                  {Name: "matrix_det", Usage: "matrix_det([[...], ...])", Description: "Exact symbolic matrix determinant.", Example: "matrix_det([[a,b],[c,d]])", Topic: "algebra"},
	"matrix_trace":                                {Name: "matrix_trace", Usage: "matrix_trace([[...], ...])", Description: "Exact symbolic matrix trace.", Example: "matrix_trace([[a,b],[c,d]])", Topic: "algebra"},
	"matrix_transpose":                            {Name: "matrix_transpose", Usage: "matrix_transpose([[...], ...])", Description: "Symbolic matrix transpose.", Example: "matrix_transpose([[1,2],[3,4]])", Topic: "algebra"},
	"matrix_inverse":                              {Name: "matrix_inverse", Usage: "matrix_inverse([[...], ...])", Description: "Adjugate/determinant symbolic inverse.", Example: "matrix_inverse([[1,2],[3,4]])", Topic: "algebra"},
	"matrix_rref":                                 {Name: "matrix_rref", Usage: "matrix_rref([[...], ...])", Description: "Symbolic row-reduced echelon form.", Example: "matrix_rref([[1,2,3],[2,4,6]])", Topic: "algebra"},
	"matrix_rank":                                 {Name: "matrix_rank", Usage: "matrix_rank([[...], ...])", Description: "Generic symbolic rank from RREF.", Example: "matrix_rank([[1,2,3],[2,4,6]])", Topic: "algebra"},
	"matrix_nullspace":                            {Name: "matrix_nullspace", Usage: "matrix_nullspace([[...], ...])", Description: "Exact nullspace basis from RREF.", Example: "matrix_nullspace([[1,2,3],[2,4,6]])", Topic: "algebra"},
	"matrix_rowspace":                             {Name: "matrix_rowspace", Usage: "matrix_rowspace([[...], ...])", Description: "Exact rowspace basis from RREF.", Example: "matrix_rowspace([[1,2,3],[2,4,6]])", Topic: "algebra"},
	"matrix_colspace":                             {Name: "matrix_colspace", Usage: "matrix_colspace([[...], ...])", Description: "Pivot-column basis for the column space.", Example: "matrix_colspace([[1,2,3],[2,4,6]])", Topic: "algebra"},
	"matrix_charpoly":                             {Name: "matrix_charpoly", Usage: "matrix_charpoly([[...], ...][, lambda])", Description: "Exact characteristic polynomial det(lambda I-A).", Example: "matrix_charpoly([[1,2],[3,4]])", Topic: "algebra"},
	"matrix_diagonalization":                      {Name: "matrix_diagonalization", Usage: "matrix_diagonalization([[...], ...][, lambda])", Description: "Characteristic polynomial plus diagonalization support status.", Example: "matrix_diagonalization([[1,2],[3,4]])", Topic: "algebra"},
	"matrix_diagonalize":                          {Name: "matrix_diagonalize", Usage: "matrix_diagonalize([[...], ...][, lambda])", Description: "Alias for matrix_diagonalization.", Example: "matrix_diagonalize([[1,2],[3,4]])", Topic: "algebra"},
	"matrix_jordan_diagnostics":                   {Name: "matrix_jordan_diagnostics", Usage: "matrix_jordan_diagnostics([[...], ...][, lambda])", Description: "Characteristic polynomial plus Jordan support status.", Example: "matrix_jordan_diagnostics([[1,1],[0,1]])", Topic: "algebra"},
	"smith_normal_form":                           {Name: "smith_normal_form", Usage: "smith_normal_form([[...], ...])", Description: "Exact integer Smith normal form D = U*A*V.", Example: "smith_normal_form([[2,0],[0,3]])", Topic: "algebra"},
	"smith_form":                                  {Name: "smith_form", Usage: "smith_form([[...], ...])", Description: "Alias for smith_normal_form.", Example: "smith_form([[2,0],[0,3]])", Topic: "algebra"},
	"integer_smith_normal_form":                   {Name: "integer_smith_normal_form", Usage: "integer_smith_normal_form([[...], ...])", Description: "Alias for smith_normal_form.", Example: "integer_smith_normal_form([[2,0],[0,3]])", Topic: "algebra"},
	"abelian_group_decomposition":                 {Name: "abelian_group_decomposition", Usage: "abelian_group_decomposition(relation_matrix)", Description: "Finitely generated abelian group decomposition from an integer relation matrix.", Example: "abelian_group_decomposition([[2,0],[0,3]])", Topic: "algebra"},
	"fg_abelian_group":                            {Name: "fg_abelian_group", Usage: "fg_abelian_group(relation_matrix)", Description: "Alias for abelian_group_decomposition.", Example: "fg_abelian_group([[2,0],[0,3]])", Topic: "algebra"},
	"chain_complex_homology":                      {Name: "chain_complex_homology", Usage: "chain_complex_homology(d1[, d2, ...][, reduced])", Description: "Exact homology of finite free chain complexes over Z.", Example: "chain_complex_homology([[-1],[1]])", Topic: "algebra"},
	"cubical_homology":                            {Name: "cubical_homology", Usage: "cubical_homology(unit_cube_coordinates[, reduced])", Description: "Exact cubical homology over Z from unit-cube coordinates.", Example: "cubical_homology([[0,0]])", Topic: "algebra"},
	"cubical_boundary":                            {Name: "cubical_boundary", Usage: "cubical_boundary(unit_cube_coordinates, degree)", Description: "Oriented cubical boundary matrix d_k.", Example: "cubical_boundary([[0]], 1)", Topic: "algebra"},
	"abelian_tensor":                              {Name: "abelian_tensor", Usage: "abelian_tensor(groupA, groupB)", Description: "Tensor product of finitely generated abelian groups.", Example: "abelian_tensor(Z/6Z, Z/10Z)", Topic: "algebra"},
	"abelian_tor":                                 {Name: "abelian_tor", Usage: "abelian_tor(groupA, groupB)", Description: "Tor_1 over Z for finitely generated abelian groups.", Example: "abelian_tor(Z/6Z, Z/10Z)", Topic: "algebra"},
	"abelian_ext":                                 {Name: "abelian_ext", Usage: "abelian_ext(groupA, groupB)", Description: "Ext^1_Z(A,B) for finitely generated abelian groups.", Example: "abelian_ext(Z/4Z, Z^2 + Z/6Z)", Topic: "algebra"},
	"abelian_hom":                                 {Name: "abelian_hom", Usage: "abelian_hom(groupA, groupB)", Description: "Hom_Z(A,B) for finitely generated abelian groups.", Example: "abelian_hom(Z + Z/4Z, Z/6Z)", Topic: "algebra"},
	"abelian_derived_data":                        {Name: "abelian_derived_data", Usage: "abelian_derived_data(groupA, groupB)", Description: "Tensor, Tor, Ext, and Hom summary for finitely generated abelian groups.", Example: "abelian_derived_data(Z/2Z, Z/4Z)", Topic: "algebra"},
	"simplicial_homology":                         {Name: "simplicial_homology", Usage: "simplicial_homology(facets[, reduced])", Description: "Exact simplicial homology over Z from facet vertex lists.", Example: "simplicial_homology([[0,1],[1,2],[0,2]])", Topic: "algebra"},
	"simplicial_boundary":                         {Name: "simplicial_boundary", Usage: "simplicial_boundary(facets, degree)", Description: "Oriented simplicial boundary matrix d_k.", Example: "simplicial_boundary([[0,1]], 1)", Topic: "algebra"},
	"relative_homology":                           {Name: "relative_homology", Usage: "relative_homology([d1,d2,...], subcomplex_indices[, reduced])", Description: "Exact relative homology H_*(X,A) for a chain subcomplex spanned by basis indices.", Example: "relative_homology([[[-1],[1]]], [[0,1],[]])", Topic: "algebra"},
	"relative_chain_homology":                     {Name: "relative_chain_homology", Usage: "relative_chain_homology([d1,d2,...], subcomplex_indices[, reduced])", Description: "Alias for relative_homology.", Example: "relative_chain_homology([[[-1],[1]]], [[0,1],[]])", Topic: "algebra"},
	"relative_simplicial_homology":                {Name: "relative_simplicial_homology", Usage: "relative_simplicial_homology(X_facets, A_facets[, reduced])", Description: "Relative simplicial homology for a pair A subset X.", Example: "relative_simplicial_homology([[0,1,2]], [[0,1],[1,2],[0,2]])", Topic: "algebra"},
	"simplicial_relative_homology":                {Name: "simplicial_relative_homology", Usage: "simplicial_relative_homology(X_facets, A_facets[, reduced])", Description: "Alias for relative_simplicial_homology.", Example: "simplicial_relative_homology([[0,1,2]], [[0,1],[1,2],[0,2]])", Topic: "algebra"},
	"mayer_vietoris_simplicial":                   {Name: "mayer_vietoris_simplicial", Usage: "mayer_vietoris_simplicial(A_facets, B_facets[, reduced])", Description: "Mayer-Vietoris homology bookkeeping for a simplicial cover X=A union B.", Example: "mayer_vietoris_simplicial([[0,1],[1,2]], [[0,2]])", Topic: "algebra"},
	"simplicial_mayer_vietoris":                   {Name: "simplicial_mayer_vietoris", Usage: "simplicial_mayer_vietoris(A_facets, B_facets[, reduced])", Description: "Alias for mayer_vietoris_simplicial.", Example: "simplicial_mayer_vietoris([[0,1],[1,2]], [[0,2]])", Topic: "algebra"},
	"mayer_vietoris_homology":                     {Name: "mayer_vietoris_homology", Usage: "mayer_vietoris_homology(A_facets, B_facets[, reduced])", Description: "Alias for mayer_vietoris_simplicial.", Example: "mayer_vietoris_homology([[0,1],[1,2]], [[0,2]])", Topic: "algebra"},
	"chain_map_validate":                          {Name: "chain_map_validate", Usage: "chain_map_validate(source_boundaries, target_boundaries, chain_maps)", Description: "Verify d_T f = f d_S for finite free chain complexes.", Example: "chain_map_validate([[[-1],[1]]], [[[-1],[1]]], [[[1,0],[0,1]],[[1]]])", Topic: "algebra"},
	"induced_homology_map":                        {Name: "induced_homology_map", Usage: "induced_homology_map(source_boundaries, target_boundaries, chain_maps)", Description: "Compute exact induced maps on homology presentations.", Example: "induced_homology_map([[[0]]], [[[0]]], [[[1]],[[2]]])", Topic: "algebra"},
	"chain_homotopy_validate":                     {Name: "chain_homotopy_validate", Usage: "chain_homotopy_validate(source_boundaries, target_boundaries, f_maps, g_maps, homotopies)", Description: "Verify f-g = d h + h d for two chain maps.", Example: "chain_homotopy_validate([[[-1],[1]]], [[[-1],[1]]], [[[1,0],[0,1]],[[1]]], [[[1,1],[0,0]],[[0]]], [[[0,1]]])", Topic: "algebra"},
	"lie_algebra_cohomology":                      {Name: "lie_algebra_cohomology", Usage: "lie_algebra_cohomology(structure_constants[, max_degree])", Description: "Low-degree Chevalley-Eilenberg cohomology over Q.", Example: "lie_algebra_cohomology([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"chevalley_eilenberg_cohomology":              {Name: "chevalley_eilenberg_cohomology", Usage: "chevalley_eilenberg_cohomology(structure_constants[, max_degree])", Description: "Alias for lie_algebra_cohomology.", Example: "chevalley_eilenberg_cohomology([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_algebra_structure":                       {Name: "lie_algebra_structure", Usage: "lie_algebra_structure(structure_constants)", Description: "Finite-dimensional Lie algebra invariants from exact rational structure constants.", Example: "lie_algebra_structure([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_algebra_data":                            {Name: "lie_algebra_data", Usage: "lie_algebra_data(structure_constants)", Description: "Alias for lie_algebra_structure.", Example: "lie_algebra_data([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_algebra_validate":                        {Name: "lie_algebra_validate", Usage: "lie_algebra_validate(structure_constants)", Description: "Verify skew-symmetry and Jacobi identity for structure constants.", Example: "lie_algebra_validate([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_algebra_bracket":                         {Name: "lie_algebra_bracket", Usage: "lie_algebra_bracket(structure_constants, left_vector, right_vector)", Description: "Evaluate the abstract Lie bracket from structure constants.", Example: "lie_algebra_bracket([[[0,0],[0,0]],[[0,1],[-1,0]]], [1,0], [0,1])", Topic: "algebra"},
	"lie_bracket_table":                           {Name: "lie_bracket_table", Usage: "lie_bracket_table(structure_constants)", Description: "Return the bracket table in the chosen basis.", Example: "lie_bracket_table([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_center":                                  {Name: "lie_center", Usage: "lie_center(structure_constants)", Description: "Compute the center as an exact rational subspace.", Example: "lie_center([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_commutator_ideal":                        {Name: "lie_commutator_ideal", Usage: "lie_commutator_ideal(structure_constants)", Description: "Compute the commutator ideal [g,g] as an exact rational subspace.", Example: "lie_commutator_ideal([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_derived_series":                          {Name: "lie_derived_series", Usage: "lie_derived_series(structure_constants)", Description: "Compute the derived series and solvability flag.", Example: "lie_derived_series([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_lower_central_series":                    {Name: "lie_lower_central_series", Usage: "lie_lower_central_series(structure_constants)", Description: "Compute the lower central series and nilpotency flag.", Example: "lie_lower_central_series([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_adjoint_matrices":                        {Name: "lie_adjoint_matrices", Usage: "lie_adjoint_matrices(structure_constants)", Description: "Compute matrices of ad(e_i) in the chosen basis.", Example: "lie_adjoint_matrices([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_killing_form":                            {Name: "lie_killing_form", Usage: "lie_killing_form(structure_constants)", Description: "Compute the Killing form and Cartan semisimplicity diagnostic.", Example: "lie_killing_form([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"lie_group_membership":                        {Name: "lie_group_membership", Usage: "lie_group_membership(group, matrix)", Description: "Test membership in a classical matrix Lie group (gl, sl, o, so, sp) exactly over Q.", Example: "lie_group_membership(so, [[0,-1],[1,0]])", Topic: "algebra"},
	"lie_standard_representation":                 {Name: "lie_standard_representation", Usage: "lie_standard_representation(family, rank)", Description: "Defining module of a classical Lie algebra, with its Weyl dimension.", Example: "lie_standard_representation(sl3)", Topic: "algebra"},
	"lie_compact_group_data":                      {Name: "lie_compact_group_data", Usage: "lie_compact_group_data(family, rank)", Description: "Compact form summary: maximal torus, roots, dimension, |W|, centre P/Q and fundamental groups.", Example: "lie_compact_group_data(A, 2)", Topic: "algebra"},
	"young_diagram":                               {Name: "young_diagram", Usage: "young_diagram(partition)", Description: "Young diagram data: size, conjugate, hook lengths and the S_n irreducible dimension.", Example: "young_diagram([3,1])", Topic: "algebra"},
	"algebraic_integral_classification":           {Name: "algebraic_integral_classification", Usage: "algebraic_integral_classification(expr, variable)", Description: "Name a non-elementary hyperelliptic integral: genus of the curve and kind (first/second/third) of the differential.", Example: "algebraic_integral_classification(1/sqrt(x^3+x+1), x)", Topic: "calculus"},
	"hook_length_dimension":                       {Name: "hook_length_dimension", Usage: "hook_length_dimension(partition)", Description: "Dimension of the irreducible S_n representation, equivalently the number of standard Young tableaux.", Example: "hook_length_dimension([3,1])", Topic: "algebra"},
	"symmetric_group_character_table":             {Name: "symmetric_group_character_table", Usage: "symmetric_group_character_table(n)", Description: "Character table of S_n with class sizes, computed by Murnaghan-Nakayama.", Example: "symmetric_group_character_table(4)", Topic: "algebra"},
	"symmetric_group_branching":                   {Name: "symmetric_group_branching", Usage: "symmetric_group_branching(partition)", Description: "Restriction to S_(n-1) and induction to S_(n+1) by the branching rule.", Example: "symmetric_group_branching([3,1])", Topic: "algebra"},
	"symmetric_group_character":                   {Name: "symmetric_group_character", Usage: "symmetric_group_character(lambda, mu)", Description: "Irreducible character of S_n evaluated on a cycle type, by Murnaghan-Nakayama.", Example: "symmetric_group_character([3,1], [2,1,1])", Topic: "algebra"},
	"symmetric_group_character_inner_product":     {Name: "symmetric_group_character_inner_product", Usage: "symmetric_group_character_inner_product(lambda, mu)", Description: "Inner product of two irreducible S_n characters, averaged over the conjugacy classes.", Example: "symmetric_group_character_inner_product([3,1], [2,2])", Topic: "algebra"},
	"schur_functor_dimension":                     {Name: "schur_functor_dimension", Usage: "schur_functor_dimension(partition, k)", Description: "Dimension of the Schur functor S_lambda(C^k) by the hook content formula.", Example: "schur_functor_dimension([2,1], 3)", Topic: "algebra"},
	"lie_maximal_torus":                           {Name: "lie_maximal_torus", Usage: "lie_maximal_torus(family, rank)", Description: "Maximal torus of the compact form and dim K/T (Hall Ch.11 torus theorem).", Example: "lie_maximal_torus(A, 2)", Topic: "algebra"},
	"lie_weyl_group_order":                        {Name: "lie_weyl_group_order", Usage: "lie_weyl_group_order(family, rank)", Description: "Order of the Weyl group, computed as the orbit of the regular weight rho.", Example: "lie_weyl_group_order(B, 3)", Topic: "algebra"},
	"lie_weyl_integral_formula":                   {Name: "lie_weyl_integral_formula", Usage: "lie_weyl_integral_formula(family, rank)", Description: "Hall Theorem 11.30, the Weyl integral formula, with the Weyl order filled in.", Example: "lie_weyl_integral_formula(A, 2)", Topic: "algebra"},
	"lie_fundamental_group":                       {Name: "lie_fundamental_group", Usage: "lie_fundamental_group(group, n)", Description: "Fundamental group of a classical compact group (SU, U, SO, Sp, Spin), with its Hall citation.", Example: "lie_fundamental_group(SO, 3)", Topic: "algebra"},
	"lie_analytic_integrality":                    {Name: "lie_analytic_integrality", Usage: "lie_analytic_integrality(family, rank, form, weight)", Description: "Whether a weight is analytically integral for the simply connected or adjoint compact form.", Example: "lie_analytic_integrality(A, 1, adjoint, [1])", Topic: "algebra"},
	"lie_character_orthogonality":                 {Name: "lie_character_orthogonality", Usage: "lie_character_orthogonality(family, rank, weight1, weight2)", Description: "Inner product of two irreducible characters, computed from the tensor decomposition.", Example: "lie_character_orthogonality(A, 2, [1,0], [0,1])", Topic: "algebra"},
	"lie_exterior_power":                          {Name: "lie_exterior_power", Usage: "lie_exterior_power(family, rank, k)", Description: "Lambda^k of the standard module, with the decomposition when it is reducible.", Example: "lie_exterior_power(sl4, 2)", Topic: "algebra"},
	"lie_symmetric_power":                         {Name: "lie_symmetric_power", Usage: "lie_symmetric_power(family, rank, k)", Description: "Sym^k of the standard module, with the trace decomposition for orthogonal families.", Example: "lie_symmetric_power(sl3, 2)", Topic: "algebra"},
	"lie_dual_representation":                     {Name: "lie_dual_representation", Usage: "lie_dual_representation(family, rank, weight)", Description: "Highest weight of the dual module V(lambda)* = V(-w0 lambda), and whether it is self-dual.", Example: "lie_dual_representation(sl3, [1,0])", Topic: "algebra"},
	"lie_spin_representation":                     {Name: "lie_spin_representation", Usage: "lie_spin_representation(family, rank)", Description: "Spin and half-spin modules of the orthogonal families, with the Clifford algebra dimension.", Example: "lie_spin_representation(B, 3)", Topic: "algebra"},
	"lie_small_rank_isomorphism":                  {Name: "lie_small_rank_isomorphism", Usage: "lie_small_rank_isomorphism(family, rank)", Description: "Exceptional low-rank isomorphisms among the classical algebras.", Example: "lie_small_rank_isomorphism(B, 2)", Topic: "algebra"},
	"lie_tensor_product":                          {Name: "lie_tensor_product", Usage: "lie_tensor_product(family, rank, weight1, weight2)", Description: "Decompose a tensor product of irreducibles into irreducibles by character peeling.", Example: "lie_tensor_product(A, 2, [1,0], [0,1])", Topic: "algebra"},
	"lie_algebra_membership":                      {Name: "lie_algebra_membership", Usage: "lie_algebra_membership(group, matrix)", Description: "Test membership in the Lie algebra of a classical group, i.e. whether e^(tX) stays in the group.", Example: "lie_algebra_membership(so, [[0,1],[-1,0]])", Topic: "algebra"},
	"lie_tangent_algebra":                         {Name: "lie_tangent_algebra", Usage: "lie_tangent_algebra(group, n)", Description: "Basis of the Lie algebra of a classical group, computed as the nullspace of its defining conditions.", Example: "lie_tangent_algebra(so, 3)", Topic: "algebra"},
	"lie_matrix_adjoint":                          {Name: "lie_matrix_adjoint", Usage: "lie_matrix_adjoint(g, X)", Description: "Adjoint action Ad_g(X) = g X g^-1 of a matrix Lie group element.", Example: "lie_matrix_adjoint([[0,-1],[1,0]], [[1,0],[0,-1]])", Topic: "algebra"},
	"lie_matrix_bracket":                          {Name: "lie_matrix_bracket", Usage: "lie_matrix_bracket(X, Y)", Description: "Matrix commutator [X,Y] = XY - YX.", Example: "lie_matrix_bracket([[0,1],[0,0]], [[0,0],[1,0]])", Topic: "algebra"},
	"lie_matrix_exp_metadata":                     {Name: "lie_matrix_exp_metadata", Usage: "lie_matrix_exp_metadata(X)", Description: "Exact facts about e^X: nilpotency, the terminating series when nilpotent, and det(e^X) = e^(tr X).", Example: "lie_matrix_exp_metadata([[0,1],[0,0]])", Topic: "algebra"},
	"lie_one_parameter_subgroup":                  {Name: "lie_one_parameter_subgroup", Usage: "lie_one_parameter_subgroup(X)", Description: "Which classical groups the one-parameter subgroup t -> e^(tX) lies in.", Example: "lie_one_parameter_subgroup([[0,1],[-1,0]])", Topic: "algebra"},
	"lie_homomorphism_check":                      {Name: "lie_homomorphism_check", Usage: "lie_homomorphism_check(basis, images)", Description: "Check that a linear map given by basis images preserves the bracket.", Example: "lie_homomorphism_check([[0,1],[0,0]]; [[0,0],[1,0]]; [[1,0],[0,-1]], [[0,1],[0,0]]; [[0,0],[1,0]]; [[1,0],[0,-1]])", Topic: "algebra"},
	"bch_expansion":                               {Name: "bch_expansion", Usage: "bch_expansion(degree)", Description: "Baker-Campbell-Hausdorff expansion of log(e^X e^Y) to the requested bracket degree, exact over Q.", Example: "bch_expansion(3)", Topic: "algebra"},
	"lie_low_dimensional_classification":          {Name: "lie_low_dimensional_classification", Usage: "lie_low_dimensional_classification(structure_constants)", Description: "Conservative low-dimensional classification summary.", Example: "lie_low_dimensional_classification([[[0,0],[0,0]],[[0,1],[-1,0]]])", Topic: "algebra"},
	"group_cohomology":                            {Name: "group_cohomology", Usage: "group_cohomology(multiplication_table[, max_degree])", Description: "Low-degree finite-group cohomology over trivial Q coefficients.", Example: "group_cohomology([[0,1],[1,0]])", Topic: "algebra"},
	"finite_group_cohomology":                     {Name: "finite_group_cohomology", Usage: "finite_group_cohomology(multiplication_table[, max_degree])", Description: "Alias for group_cohomology.", Example: "finite_group_cohomology([[0,1],[1,0]])", Topic: "algebra"},
	"spectral_sequence_page":                      {Name: "spectral_sequence_page", Usage: "spectral_sequence_page(entries, r, differentials)", Description: "Advance a finite-dimensional spectral-sequence page over Q.", Example: "spectral_sequence_page([[0,0,1],[1,0,1]], 1, [[1,0,[[1]]]])", Topic: "algebra"},
	"spectral_sequence_advance":                   {Name: "spectral_sequence_advance", Usage: "spectral_sequence_advance(entries, r, differentials)", Description: "Alias for spectral_sequence_page.", Example: "spectral_sequence_advance([[0,0,1],[1,0,1]], 1, [[1,0,[[1]]]])", Topic: "algebra"},
	"hochschild_homology":                         {Name: "hochschild_homology", Usage: "hochschild_homology(algebra_structure_constants[, max_degree])", Description: "Low-degree Hochschild homology over Q from finite-dimensional algebra structure constants.", Example: "hochschild_homology([[[1]]])", Topic: "algebra"},
	"cyclic_operator_data":                        {Name: "cyclic_operator_data", Usage: "cyclic_operator_data(algebra_structure_constants, degree)", Description: "Cyclic operator t_n on Hochschild chains and t_n^(n+1)=1 verification.", Example: "cyclic_operator_data([[[1]]], 2)", Topic: "algebra"},
	"cyclic_homology":                             {Name: "cyclic_homology", Usage: "cyclic_homology(algebra_structure_constants[, max_degree])", Description: "Low-degree cyclic homology over Q using Connes B and the b/B total complex.", Example: "cyclic_homology([[[1]]], 2)", Topic: "algebra"},
	"probability_complement":                      {Name: "probability_complement", Usage: "probability_complement(p)", Description: "Return 1-p for an exact probability.", Example: "probability_complement(2/5)", Topic: "probability"},
	"probability_union":                           {Name: "probability_union", Usage: "probability_union(PA,PB,PAB)", Description: "Apply inclusion-exclusion P(A union B)=P(A)+P(B)-P(A intersect B).", Example: "probability_union(9/20,3/4,3/10)", Topic: "probability"},
	"probability_rules_data":                      {Name: "probability_rules_data", Usage: "probability_rules_data(PA,PB,PAB)", Description: "Summarize complement, union, exclusive parts, disjointness, and independence for two events.", Example: "probability_rules_data(9/20,3/4,3/10)", Topic: "probability"},
	"conditional_probability":                     {Name: "conditional_probability", Usage: "conditional_probability(PAB,PB)", Description: "Compute P(A|B)=P(A intersect B)/P(B) over exact rational probabilities.", Example: "conditional_probability(1/6,1/2)", Topic: "probability"},
	"joint_probability":                           {Name: "joint_probability", Usage: "joint_probability(PA_given_B,PB)", Description: "Compute the product rule P(A intersect B)=P(A|B)P(B).", Example: "joint_probability(1/3,1/2)", Topic: "probability"},
	"bayes_probability":                           {Name: "bayes_probability", Usage: "bayes_probability(PB_given_A,PA,PB)", Description: "Compute Bayes' posterior P(A|B)=P(B|A)P(A)/P(B).", Example: "bayes_probability(0.55,0.4,0.25)", Topic: "probability"},
	"bayes_data":                                  {Name: "bayes_data", Usage: "bayes_data(PB_given_A,PA,PB)", Description: "Show Bayes' formula with numerator, evidence, joint probability, and posterior.", Example: "bayes_data(0.55,0.4,0.25)", Topic: "probability"},
	"independent_events":                          {Name: "independent_events", Usage: "independent_events(PA,PB,PAB)", Description: "Test exact event independence via P(A intersect B)=P(A)P(B).", Example: "independent_events(1/2,1/2,1/4)", Topic: "probability"},
	"total_probability":                           {Name: "total_probability", Usage: "total_probability([P(A|B_i)],[P(B_i)])", Description: "Compute the theorem of total probability over an exact finite partition.", Example: "total_probability([4/5,3/20],[9/10,1/10])", Topic: "probability"},
	"total_probability_data":                      {Name: "total_probability_data", Usage: "total_probability_data([P(A|B_i)],[P(B_i)])", Description: "Show branch products and the exact total-probability sum for a finite partition.", Example: "total_probability_data([4/5,3/20],[9/10,1/10])", Topic: "probability"},
	"joint_discrete_data":                         {Name: "joint_discrete_data", Usage: "joint_discrete_data([x_i],[y_j],[[p_ij]])", Description: "Validate an exact discrete joint p.m.f. and derive marginals plus independence.", Example: "joint_discrete_data([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]])", Topic: "probability"},
	"joint_marginal_x":                            {Name: "joint_marginal_x", Usage: "joint_marginal_x([x_i],[y_j],[[p_ij]])", Description: "Sum each joint-p.m.f. row to obtain the marginal p_X.", Example: "joint_marginal_x([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]])", Topic: "probability"},
	"joint_marginal_y":                            {Name: "joint_marginal_y", Usage: "joint_marginal_y([x_i],[y_j],[[p_ij]])", Description: "Sum each joint-p.m.f. column to obtain the marginal p_Y.", Example: "joint_marginal_y([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]])", Topic: "probability"},
	"conditional_y_given_x":                       {Name: "conditional_y_given_x", Usage: "conditional_y_given_x([x_i],[y_j],[[p_ij]],x)", Description: "Compute the conditional p.m.f. p(y|x) from an exact joint table.", Example: "conditional_y_given_x([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]],3)", Topic: "probability"},
	"conditional_x_given_y":                       {Name: "conditional_x_given_y", Usage: "conditional_x_given_y([x_i],[y_j],[[p_ij]],y)", Description: "Compute the conditional p.m.f. p(x|y) from an exact joint table.", Example: "conditional_x_given_y([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]],1)", Topic: "probability"},
	"conditional_expectation_y_given_x":           {Name: "conditional_expectation_y_given_x", Usage: "conditional_expectation_y_given_x([x_i],[y_j],[[p_ij]],x)", Description: "Compute E(Y|X=x) from an exact joint table.", Example: "conditional_expectation_y_given_x([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]],3)", Topic: "probability"},
	"conditional_expectation_x_given_y":           {Name: "conditional_expectation_x_given_y", Usage: "conditional_expectation_x_given_y([x_i],[y_j],[[p_ij]],y)", Description: "Compute E(X|Y=y) from an exact joint table.", Example: "conditional_expectation_x_given_y([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]],1)", Topic: "probability"},
	"joint_independent":                           {Name: "joint_independent", Usage: "joint_independent([x_i],[y_j],[[p_ij]])", Description: "Check p(x,y)=p_X(x)p_Y(y) for every cell of an exact joint p.m.f.", Example: "joint_independent([0,1],[0,1,2],[[1/5,2/5,1/5],[1/20,1/10,1/20]])", Topic: "probability"},
	"joint_expectation_data":                      {Name: "joint_expectation_data", Usage: "joint_expectation_data([x_i],[y_j],[[p_ij]])", Description: "Compute E(X), E(Y), conditional expectation vectors, and total-expectation checks.", Example: "joint_expectation_data([0,3],[0,1,2],[[1/10,2/5,1/10],[0,1/5,1/5]])", Topic: "probability"},
	"total_expectation":                           {Name: "total_expectation", Usage: "total_expectation([E_i],[P_i])", Description: "Compute the exact law of total expectation over a finite partition.", Example: "total_expectation([1,3/2],[3/5,2/5])", Topic: "probability"},
	"total_expectation_data":                      {Name: "total_expectation_data", Usage: "total_expectation_data([E_i],[P_i])", Description: "Show branch products for the exact law of total expectation.", Example: "total_expectation_data([1,3/2],[3/5,2/5])", Topic: "probability"},
	"bivariate_continuous_formulas":               {Name: "bivariate_continuous_formulas", Usage: "bivariate_continuous_formulas(f_xy,x,y)", Description: "Return formal marginal, conditional-density, and conditional-expectation integral formulas for a continuous joint p.d.f.", Example: "bivariate_continuous_formulas(x+y,x,y)", Topic: "probability"},
	"brownian_path":                               {Name: "brownian_path", Usage: "brownian_path(sigma2,delta,[z_i][,x0])", Description: "Accumulate an exact ordinary Brownian path from supplied standard-normal observations.", Example: "brownian_path(18,1/2,[-1621/1250,4751/5000])", Topic: "probability"},
	"drifted_brownian_path":                       {Name: "drifted_brownian_path", Usage: "drifted_brownian_path(mu,sigma2,delta,[z_i][,d0])", Description: "Accumulate an exact Brownian path with deterministic drift increment mu*delta.", Example: "drifted_brownian_path(6/5,18,1/2,[-1621/1250])", Topic: "probability"},
	"geometric_brownian_path":                     {Name: "geometric_brownian_path", Usage: "geometric_brownian_path(sigma2,delta,initial,[z_i])", Description: "Build exact geometric Brownian values initial*exp(X_t) from the underlying Brownian path.", Example: "geometric_brownian_path(1/4,1/4,100,[1419/5000])", Topic: "probability"},
	"markov_chain_data":                           {Name: "markov_chain_data", Usage: "markov_chain_data([[p_ij]])", Description: "Validate a finite Markov transition matrix and summarize classes and absorbing states.", Example: "markov_chain_data([[4/5,1/5],[3/10,7/10]])", Topic: "probability"},
	"markov_path_probability":                     {Name: "markov_path_probability", Usage: "markov_path_probability([[p_ij]],[state_path])", Description: "Compute an exact finite Markov-chain path probability as a product of transition probabilities.", Example: "markov_path_probability([[4/5,1/5],[3/10,7/10]],[0,1,0])", Topic: "probability"},
	"markov_n_step_matrix":                        {Name: "markov_n_step_matrix", Usage: "markov_n_step_matrix([[p_ij]],n)", Description: "Compute the exact n-step transition matrix P^n.", Example: "markov_n_step_matrix([[4/5,1/5],[3/10,7/10]],2)", Topic: "probability"},
	"markov_n_step_probability":                   {Name: "markov_n_step_probability", Usage: "markov_n_step_probability([[p_ij]],i,j,n)", Description: "Return the exact n-step transition probability p_ij^(n).", Example: "markov_n_step_probability([[4/5,1/5],[3/10,7/10]],1,0,2)", Topic: "probability"},
	"markov_absolute_distribution":                {Name: "markov_absolute_distribution", Usage: "markov_absolute_distribution([[p_ij]],[a_i],n)", Description: "Compute the exact absolute distribution a^(n)=a^(0)P^n.", Example: "markov_absolute_distribution([[4/5,1/5],[3/10,7/10]],[1,0],2)", Topic: "probability"},
	"markov_stationary_distribution":              {Name: "markov_stationary_distribution", Usage: "markov_stationary_distribution([[p_ij]])", Description: "Solve pi=piP and sum pi_i=1 for a finite Markov-chain stationary distribution when it is unique.", Example: "markov_stationary_distribution([[4/5,1/5],[3/10,7/10]])", Topic: "probability"},
	"markov_classify":                             {Name: "markov_classify", Usage: "markov_classify([[p_ij]])", Description: "Classify finite Markov communicating classes, closure, recurrence, periodicity, and limiting-distribution criteria.", Example: "markov_classify([[0,1],[1,0]])", Topic: "probability"},
	"markov_limiting_distribution":                {Name: "markov_limiting_distribution", Usage: "markov_limiting_distribution([[p_ij]])", Description: "Return the limiting distribution certified by the finite irreducible aperiodic Markov-chain theorem.", Example: "markov_limiting_distribution([[4/5,1/5],[3/10,7/10]])", Topic: "probability"},
	"gambler_ruin_probability":                    {Name: "gambler_ruin_probability", Usage: "gambler_ruin_probability(p,j,a)", Description: "Compute the exact finite gambler's-ruin probability and complementary win probability.", Example: "gambler_ruin_probability(2/5,2,5)", Topic: "probability"},
	"gambler_win_probability":                     {Name: "gambler_win_probability", Usage: "gambler_win_probability(p,j,a)", Description: "Compute the exact complementary win probability for finite gambler's ruin.", Example: "gambler_win_probability(2/5,2,5)", Topic: "probability"},
	"gambler_duration":                            {Name: "gambler_duration", Usage: "gambler_duration(p,j,a)", Description: "Compute the exact expected duration of the finite gambler's-ruin match.", Example: "gambler_duration(2/5,2,5)", Topic: "probability"},
	"casino_ruin_probability":                     {Name: "casino_ruin_probability", Usage: "casino_ruin_probability(p,j)", Description: "Compute the exact casino-limit ruin probability against an unlimited opponent.", Example: "casino_ruin_probability(3/5,3)", Topic: "probability"},
	"casino_duration":                             {Name: "casino_duration", Usage: "casino_duration(p,j)", Description: "Compute or classify the expected casino-limit duration.", Example: "casino_duration(2/5,3)", Topic: "probability"},
	"simple_random_walk_data":                     {Name: "simple_random_walk_data", Usage: "simple_random_walk_data(p,n)", Description: "Summarize exact support, mean, and variance for the simple random-walk position X_n.", Example: "simple_random_walk_data(3/5,10)", Topic: "probability"},
	"simple_random_walk_pmf":                      {Name: "simple_random_walk_pmf", Usage: "simple_random_walk_pmf(p,n,x)", Description: "Compute the exact simple random-walk position probability P(X_n=x).", Example: "simple_random_walk_pmf(3/5,7,3)", Topic: "probability"},
	"simple_random_walk_return_probability":       {Name: "simple_random_walk_return_probability", Usage: "simple_random_walk_return_probability(p)", Description: "Compute the eventual return probability f=1-|p-q| and recurrence classification.", Example: "simple_random_walk_return_probability(3/5)", Topic: "probability"},
	"simple_random_walk_return_probability_n":     {Name: "simple_random_walk_return_probability_n", Usage: "simple_random_walk_return_probability_n(p,n)", Description: "Compute the exact return probability u_n for a simple random walk.", Example: "simple_random_walk_return_probability_n(3/5,4)", Topic: "probability"},
	"simple_random_walk_first_return_probability": {Name: "simple_random_walk_first_return_probability", Usage: "simple_random_walk_first_return_probability(p,n)", Description: "Compute the exact first-return probability f_n for a simple random walk.", Example: "simple_random_walk_first_return_probability(3/5,4)", Topic: "probability"},
	"reflecting_walk_limiting_distribution":       {Name: "reflecting_walk_limiting_distribution", Usage: "reflecting_walk_limiting_distribution(p,a)", Description: "Compute the exact limiting distribution for the simple walk with reflecting barriers on states 1..a-1.", Example: "reflecting_walk_limiting_distribution(3/5,5)", Topic: "probability"},
	"branching_offspring_data":                    {Name: "branching_offspring_data", Usage: "branching_offspring_data([p_0,p_1,...])", Description: "Summarize an exact finite Galton-Watson offspring distribution and its p.g.f. moments.", Example: "branching_offspring_data([1/4,1/2,1/4])", Topic: "probability"},
	"branching_random_sum_pgf":                    {Name: "branching_random_sum_pgf", Usage: "branching_random_sum_pgf([p_N],[p_X])", Description: "Compose p.g.f.s for a random sum Z=X_1+...+X_N.", Example: "branching_random_sum_pgf([1/2,1/2],[1/4,3/4])", Topic: "probability"},
	"branching_generation_pgf":                    {Name: "branching_generation_pgf", Usage: "branching_generation_pgf([p_0,p_1,...],n)", Description: "Compute the exact iterated p.g.f. Pi_n(s) for generation n in a finite Galton-Watson process.", Example: "branching_generation_pgf([1/4,1/2,1/4],2)", Topic: "probability"},
	"branching_generation_distribution":           {Name: "branching_generation_distribution", Usage: "branching_generation_distribution([p_0,p_1,...],n)", Description: "Expand Pi_n(s) to the exact finite distribution of generation size Z_n.", Example: "branching_generation_distribution([1/4,1/2,1/4],2)", Topic: "probability"},
	"branching_generation_moments":                {Name: "branching_generation_moments", Usage: "branching_generation_moments([p_0,p_1,...],n)", Description: "Compute exact mean and variance of Z_n from the Galton-Watson moment formulas.", Example: "branching_generation_moments([1/4,1/2,1/4],3)", Topic: "probability"},
	"branching_extinction":                        {Name: "branching_extinction", Usage: "branching_extinction([p_0,p_1,...],n)", Description: "Compute theta_n and theta_n-theta_{n-1} for extinction by/at generation n.", Example: "branching_extinction([1/4,1/2,1/4],2)", Topic: "probability"},
	"branching_eventual_extinction":               {Name: "branching_eventual_extinction", Usage: "branching_eventual_extinction([p_0,p_1,...])", Description: "Classify eventual extinction from the offspring mean and fixed-point equation theta=Pi(theta).", Example: "branching_eventual_extinction([1/4,0,3/4])", Topic: "probability"},
	"renewal_occurrence_pgf":                      {Name: "renewal_occurrence_pgf", Usage: "renewal_occurrence_pgf([values],[probabilities],s)", Description: "Build F(s) and U(s)=1/(1-F(s)) for a finite-support discrete renewal waiting-time law.", Example: "renewal_occurrence_pgf([1,2],[1/2,1/2],s)", Topic: "probability"},
	"renewal_occurrence_probability":              {Name: "renewal_occurrence_probability", Usage: "renewal_occurrence_probability([values],[probabilities],n)", Description: "Compute the exact renewal occurrence probability u_n from the recurrence generated by U(s).", Example: "renewal_occurrence_probability([1,2],[1/2,1/2],10)", Topic: "probability"},
	"renewal_limit":                               {Name: "renewal_limit", Usage: "renewal_limit([values],[probabilities])", Description: "Compute mu_T and the limiting renewal occurrence probability 1/mu_T=1/F'(1).", Example: "renewal_limit([1,4],[0.3,0.7])", Topic: "probability"},
	"renewal_rth_waiting_pgf":                     {Name: "renewal_rth_waiting_pgf", Usage: "renewal_rth_waiting_pgf([values],[probabilities],r,s)", Description: "Build the p.g.f. Pi_W_r(s)=F(s)^r for the waiting time to the rth renewal.", Example: "renewal_rth_waiting_pgf([1,2],[1/2,1/2],7,s)", Topic: "probability"},
	"renewal_rth_waiting_pmf":                     {Name: "renewal_rth_waiting_pmf", Usage: "renewal_rth_waiting_pmf([values],[probabilities],r,n)", Description: "Extract P(W_r=n) exactly from F(s)^r by finite convolution.", Example: "renewal_rth_waiting_pmf([1,2],[1/2,1/2],7,12)", Topic: "probability"},
	"renewal_count_at_least":                      {Name: "renewal_count_at_least", Usage: "renewal_count_at_least([values],[probabilities],r,n)", Description: "Compute P(X_n>=r) through the renewal identity P(X_n>=r)=P(W_r<=n).", Example: "renewal_count_at_least([1,2],[1/2,1/2],5,7)", Topic: "probability"},
	"renewal_count_exact":                         {Name: "renewal_count_exact", Usage: "renewal_count_exact([values],[probabilities],x,n)", Description: "Compute P(X_n=x) as P(W_x<=n)-P(W_{x+1}<=n), with P(W_0<=n)=1.", Example: "renewal_count_exact([1,2],[1/2,1/2],5,7)", Topic: "probability"},
	"hardy_weinberg_two_allele":                   {Name: "hardy_weinberg_two_allele", Usage: "hardy_weinberg_two_allele(AA,Aa,aa)", Description: "Compute two-allele Hardy-Weinberg allele frequencies and next/equilibrium genotype proportions.", Example: "hardy_weinberg_two_allele(0.65,0.3,0.05)", Topic: "probability"},
	"hardy_weinberg_three_allele":                 {Name: "hardy_weinberg_three_allele", Usage: "hardy_weinberg_three_allele(A1A1,A1A2,A1A3,A2A2,A2A3,A3A3)", Description: "Compute three-allele Hardy-Weinberg allele frequencies and p^2:2pq:2pr:q^2:2qr:r^2 equilibrium proportions.", Example: "hardy_weinberg_three_allele(0.1,0.2,0.2,0.3,0.1,0.1)", Topic: "probability"},
	"hardy_weinberg_unequal_sex":                  {Name: "hardy_weinberg_unequal_sex", Usage: "hardy_weinberg_unequal_sex(male_AA,male_Aa,male_aa,female_AA,female_Aa,female_aa)", Description: "Compute first-generation autosomal genotype proportions when male and female genotype proportions differ.", Example: "hardy_weinberg_unequal_sex(1,0,0,0,0,1)", Topic: "probability"},
	"sex_linked_generation":                       {Name: "sex_linked_generation", Usage: "sex_linked_generation(female_CC,female_Cc,female_cc,male_C,n)", Description: "Iterate sex-linked allele proportions x_{n+1}=p_n, p_{n+1}=(x_n+p_n)/2 and report female genotype proportions.", Example: "sex_linked_generation(1/4,1/2,1/4,1,2)", Topic: "probability"},
	"self_fertilization_generation":               {Name: "self_fertilization_generation", Usage: "self_fertilization_generation(n)", Description: "Return F_n self-fertilization genotype proportions P(Aa)=1/2^(n-1), P(AA)=P(aa)=half the remainder.", Example: "self_fertilization_generation(4)", Topic: "probability"},
	"mendelian_single_cross":                      {Name: "mendelian_single_cross", Usage: "mendelian_single_cross(parent1,parent2,dominance)", Description: "Compute exact single-locus offspring genotype and phenotype probabilities from Mendel's first law.", Example: "mendelian_single_cross(Tt,Tt,T)", Topic: "probability"},
	"mendelian_distribution_cross":                {Name: "mendelian_distribution_cross", Usage: "mendelian_distribution_cross([g1_i],[p1_i],[g2_j],[p2_j],dominance)", Description: "Cross two parent genotype distributions and aggregate exact offspring genotype/phenotype probabilities by total probability.", Example: "mendelian_distribution_cross([MM,MN],[1/2,1/2],[MN],[1],codominant)", Topic: "probability"},
	"mendelian_sibling_joint":                     {Name: "mendelian_sibling_joint", Usage: "mendelian_sibling_joint([latent_genotypes],[probabilities],fixed_parent,child1,child2)", Description: "Compute the joint probability of two siblings' genotypes by conditioning on a latent parent genotype.", Example: "mendelian_sibling_joint([MM,MN],[1/2,1/2],MN,MM,MM)", Topic: "probability"},
	"mendelian_conditioned_sibling":               {Name: "mendelian_conditioned_sibling", Usage: "mendelian_conditioned_sibling([latent_genotypes],[probabilities],fixed_parent,observed_child,target_child)", Description: "Bayes-update a latent parent genotype distribution from one observed child, then predict a target sibling genotype.", Example: "mendelian_conditioned_sibling([MM,MN],[1/2,1/2],MN,MM,MM)", Topic: "probability"},
	"mendelian_independent_assortment":            {Name: "mendelian_independent_assortment", Usage: "mendelian_independent_assortment(parent1,parent2,dominant_alleles)", Description: "Compute multilocus gamete, genotype, and phenotype probabilities under Mendel's independent assortment law.", Example: "mendelian_independent_assortment(AaCc,AaCc,AC)", Topic: "probability"},
	"linkage_gametes":                             {Name: "linkage_gametes", Usage: "linkage_gametes(parental1,parental2,r)", Description: "Compute two-locus linked gamete probabilities from parental phase and recombinant fraction r.", Example: "linkage_gametes(CS,cs,123/403)", Topic: "probability"},
	"linkage_backcross_expected":                  {Name: "linkage_backcross_expected", Usage: "linkage_backcross_expected(parental1,parental2,r,total)", Description: "Compute exact expected phenotype counts for a double-recessive linkage backcross.", Example: "linkage_backcross_expected(CS,cs,123/403,403)", Topic: "probability"},
	"linkage_recombinant_fraction":                {Name: "linkage_recombinant_fraction", Usage: "linkage_recombinant_fraction(parental1,parental2,[phenotypes],[counts])", Description: "Estimate the recombinant fraction from backcross phenotype counts.", Example: "linkage_recombinant_fraction(CS,cs,[CS,Cs,cS,cs],[147,65,58,133])", Topic: "probability"},
	"linkage_backcross_compare":                   {Name: "linkage_backcross_compare", Usage: "linkage_backcross_compare(parental1,parental2,[phenotypes],[counts])", Description: "Compare exact backcross counts with the independent r=1/2 model and fitted linkage model.", Example: "linkage_backcross_compare(CS,cs,[CS,Cs,cS,cs],[147,65,58,133])", Topic: "probability"},
	"sex_linked_cross":                            {Name: "sex_linked_cross", Usage: "sex_linked_cross(father_X_allele,mother_genotype)", Description: "Compute son and daughter genotype probabilities for a single X-linked locus.", Example: "sex_linked_cross(C,Cc)", Topic: "probability"},
	"sex_linked_conditioned_child":                {Name: "sex_linked_conditioned_child", Usage: "sex_linked_conditioned_child([mother_genotypes],[probabilities],father_X_allele,observed_sex,observed_genotype,target_sex,target_genotype)", Description: "Bayes-update possible mother genotypes from X-linked child evidence and predict another child conditional on sex.", Example: "sex_linked_conditioned_child([CC,Cc],[1/2,1/2],c,son,c,daughter,Cc)", Topic: "probability"},
	"simple_epidemic_rate":                        {Name: "simple_epidemic_rate", Usage: "simple_epidemic_rate(beta,total_size,y)", Description: "Compute the exact simple-epidemic infection rate beta_y=beta*y*(n+1-y)/n for a given state y.", Example: "simple_epidemic_rate(2,5,3)", Topic: "probability"},
	"simple_epidemic_waiting_moments":             {Name: "simple_epidemic_waiting_moments", Usage: "simple_epidemic_waiting_moments(beta,total_size,initial_infectives,new_infections)", Description: "Sum independent exponential waiting times to get exact mean and variance through a specified number of new infections.", Example: "simple_epidemic_waiting_moments(2,5,3,2)", Topic: "probability"},
	"simple_epidemic_duration":                    {Name: "simple_epidemic_duration", Usage: "simple_epidemic_duration(beta,total_size,initial_infectives)", Description: "Compute the exact mean and variance of the total duration of a stochastic simple epidemic.", Example: "simple_epidemic_duration(2,5,3)", Topic: "probability"},
	"simple_epidemic_deterministic":               {Name: "simple_epidemic_deterministic", Usage: "simple_epidemic_deterministic(beta,total_size,initial_infectives,variable)", Description: "Return the logistic deterministic approximation y(t) for the simple epidemic.", Example: "simple_epidemic_deterministic(4,112,1,t)", Topic: "probability"},
	"simple_epidemic_state_pmf":                   {Name: "simple_epidemic_state_pmf", Usage: "simple_epidemic_state_pmf(beta,total_size,initial_infectives,variable)", Description: "Solve the finite Kolmogorov forward equations for the exact transient p.m.f. of Y(t).", Example: "simple_epidemic_state_pmf(2,5,3,t)", Topic: "probability"},
	"general_epidemic_parameter":                  {Name: "general_epidemic_parameter", Usage: "general_epidemic_parameter(beta,gamma,total_size)", Description: "Compute the general-epidemic threshold parameter rho=n*gamma/beta.", Example: "general_epidemic_parameter(3,6/5,31)", Topic: "probability"},
	"general_epidemic_deterministic":              {Name: "general_epidemic_deterministic", Usage: "general_epidemic_deterministic(beta,gamma,total_size,x0,y0,iterations)", Description: "Report the deterministic trajectory relation, peak infectives, and survivor fixed-point iterates for the general epidemic.", Example: "general_epidemic_deterministic(3,6/5,31,29,2,8)", Topic: "probability"},
	"general_epidemic_transition":                 {Name: "general_epidemic_transition", Usage: "general_epidemic_transition(rho,x,y)", Description: "Compute the embedded-chain infection and removal probabilities from state (x,y).", Example: "general_epidemic_transition(3,4,2)", Topic: "probability"},
	"general_epidemic_path_probability":           {Name: "general_epidemic_path_probability", Usage: "general_epidemic_path_probability(rho,x0,y0,path)", Description: "Multiply embedded-chain transition probabilities along a named infection/removal path.", Example: "general_epidemic_path_probability(3,4,2,IRRR)", Topic: "probability"},
	"general_epidemic_survivor_distribution":      {Name: "general_epidemic_survivor_distribution", Usage: "general_epidemic_survivor_distribution(rho,x0,y0)", Description: "Compute the exact finite survivor distribution of X_infinity by dynamic programming over epidemic paths.", Example: "general_epidemic_survivor_distribution(2,3,1)", Topic: "probability"},
	"general_epidemic_outbreak_approx":            {Name: "general_epidemic_outbreak_approx", Usage: "general_epidemic_outbreak_approx(rho,x0,y0)", Description: "Apply the textbook minor/major outbreak approximation for large populations.", Example: "general_epidemic_outbreak_approx(15,33,3)", Topic: "probability"},
	"survival_from_pdf":                           {Name: "survival_from_pdf", Usage: "survival_from_pdf(f(x),x)", Description: "Return the life-table survival function formula Q(x)=int_x^inf f(u)du.", Example: "survival_from_pdf(1/100,x)", Topic: "probability"},
	"life_expectancy_from_survival":               {Name: "life_expectancy_from_survival", Usage: "life_expectancy_from_survival(Q(x),x[,upper])", Description: "Return e0=int_0^inf Q(x)dx, with exact finite-upper evaluation when an upper endpoint is supplied.", Example: "life_expectancy_from_survival(1-x/100,x,100)", Topic: "probability"},
	"mortality_from_survival":                     {Name: "mortality_from_survival", Usage: "mortality_from_survival(Q(x),x)", Description: "Compute the force of mortality h(x)=-(1/Q(x))*dQ/dx.", Example: "mortality_from_survival(1-x/100,x)", Topic: "probability"},
	"survival_from_mortality":                     {Name: "survival_from_mortality", Usage: "survival_from_mortality(h(x),x)", Description: "Return Q(x)=exp(-int_0^x h(u)du) for an age-specific death rate.", Example: "survival_from_mortality(5/(90-x),x)", Topic: "probability"},
	"pdf_from_survival":                           {Name: "pdf_from_survival", Usage: "pdf_from_survival(Q(t),t)", Description: "Compute the lifetime density g(t)=-Q'(t) from a survivor function.", Example: "pdf_from_survival(1/(1+t)^3,t)", Topic: "probability"},
	"pdf_from_hazard":                             {Name: "pdf_from_hazard", Usage: "pdf_from_hazard(h(t),t)", Description: "Return Q(t)=exp(-int_0^t h(u)du) and g(t)=h(t)Q(t) from a hazard function.", Example: "pdf_from_hazard(4*t/(1+2*t),t)", Topic: "probability"},
	"remaining_lifetime_survival":                 {Name: "remaining_lifetime_survival", Usage: "remaining_lifetime_survival(Q(t),t,z,u)", Description: "Compute the residual-life survivor P(T_z>u)=Q(z+u)/Q(z).", Example: "remaining_lifetime_survival(1/(1+t)^3,t,z,u)", Topic: "probability"},
	"lifetime_aging_criterion":                    {Name: "lifetime_aging_criterion", Usage: "lifetime_aging_criterion(Q(t),t,z,u)", Description: "Display the NBU/NWU/memoryless comparison Q(z)Q(u)-Q(z+u).", Example: "lifetime_aging_criterion(1/(1+t)^3,t,z,u)", Topic: "probability"},
	"lifetime_exponential_data":                   {Name: "lifetime_exponential_data", Usage: "lifetime_exponential_data(lambda)", Description: "Summarize exponential lifetime pdf, survivor, mean, variance, hazard, and memoryless ageing class.", Example: "lifetime_exponential_data(lambda)", Topic: "probability"},
	"lifetime_gamma2_data":                        {Name: "lifetime_gamma2_data", Usage: "lifetime_gamma2_data(lambda)", Description: "Summarize Gamma(2,lambda) lifetime survivor, hazard, moments, and NBU proof.", Example: "lifetime_gamma2_data(lambda)", Topic: "probability"},
	"lifetime_uniform_data":                       {Name: "lifetime_uniform_data", Usage: "lifetime_uniform_data(a)", Description: "Summarize U(0,a) lifetime survivor, hazard, moments, and NBU proof.", Example: "lifetime_uniform_data(1)", Topic: "probability"},
	"lifetime_pareto_data":                        {Name: "lifetime_pareto_data", Usage: "lifetime_pareto_data(beta,c)", Description: "Summarize Pareto-style lifetime survivor, hazard, mean condition, and NWU proof.", Example: "lifetime_pareto_data(1,3)", Topic: "probability"},
	"survival_with_extra_poisson_hazard":          {Name: "survival_with_extra_poisson_hazard", Usage: "survival_with_extra_poisson_hazard(Q0(t),lambda,t)", Description: "Compose an independent Poisson surge hazard: Q1(t)=Q0(t)exp(-lambda*t), h1(t)=h0(t)+lambda.", Example: "survival_with_extra_poisson_hazard(exp(-t^2),lambda,t)", Topic: "probability"},
	"renewal_length_biased_discrete":              {Name: "renewal_length_biased_discrete", Usage: "renewal_length_biased_discrete([values],[probabilities])", Description: "Compute the length-biased total-lifetime distribution P(W=w)=w f_w/mu_T for a discrete renewal lifetime law.", Example: "renewal_length_biased_discrete([1,4],[1/4,3/4])", Topic: "probability"},
	"renewal_total_lifetime_density":              {Name: "renewal_total_lifetime_density", Usage: "renewal_total_lifetime_density(g(t),t,mu)", Description: "Return the observer-biased total-lifetime density f_W(w)=w g(w)/mu_T.", Example: "renewal_total_lifetime_density(lambda*exp(-lambda*t),t,1/lambda)", Topic: "probability"},
	"renewal_residual_lifetime_density":           {Name: "renewal_residual_lifetime_density", Usage: "renewal_residual_lifetime_density(Q(t),t,mu)", Description: "Return the residual-lifetime density f_V(v)=Q(v)/mu_T at an independent observer arrival.", Example: "renewal_residual_lifetime_density(exp(-lambda*t),t,1/lambda)", Topic: "probability"},
	"equilibrium_first_renewal_density":           {Name: "equilibrium_first_renewal_density", Usage: "equilibrium_first_renewal_density(Q(t),t,mu)", Description: "Return the equilibrium renewal-process first-renewal density g*(t)=Q(t)/mu_T.", Example: "equilibrium_first_renewal_density(exp(-lambda*t),t,1/lambda)", Topic: "probability"},
	"equilibrium_renewal_function":                {Name: "equilibrium_renewal_function", Usage: "equilibrium_renewal_function(mu,t)", Description: "Compute the equilibrium renewal function mu*(t)=t/mu_T.", Example: "equilibrium_renewal_function(2/5,24)", Topic: "probability"},
	"renewal_total_residual_means":                {Name: "renewal_total_residual_means", Usage: "renewal_total_residual_means(mu,variance)", Description: "Compute E(W)=mu_T+sigma_T^2/mu_T and E(V)=E(W)/2 for observer-biased renewal lifetimes.", Example: "renewal_total_residual_means(1/2,1/12)", Topic: "probability"},
	"life_table_expectation":                      {Name: "life_table_expectation", Usage: "life_table_expectation([ages],[l_i],scale)", Description: "Compute the exact trapezoid-rule expectation of life at birth from a tabulated life table.", Example: "life_table_expectation([0,6,16],[100,64,40],100)", Topic: "probability"},
	"life_table_interval_mortality":               {Name: "life_table_interval_mortality", Usage: "life_table_interval_mortality([ages],[l_i])", Description: "Compute interval force-of-mortality estimates m_x=2(l_x-l_{x+k})/(k(l_x+l_{x+k})).", Example: "life_table_interval_mortality([0,6,16],[100,64,40])", Topic: "probability"},
	"stationary_age_density":                      {Name: "stationary_age_density", Usage: "stationary_age_density(Q(x),x[,e0])", Description: "Return the stationary population age density g(x)=Q(x)/e0.", Example: "stationary_age_density(1-x/100,x,50)", Topic: "probability"},
	"stable_age_density":                          {Name: "stable_age_density", Usage: "stable_age_density(Q(x),x,theta)", Description: "Return the stable population age density normalized from exp(-theta*x)Q(x).", Example: "stable_age_density(1-x/100,x,theta)", Topic: "probability"},
	"population_pyramid_bins":                     {Name: "population_pyramid_bins", Usage: "population_pyramid_bins(g(x),x,[bounds])", Description: "Compute exact population-pyramid bin proportions by integrating an age-density over age bands.", Example: "population_pyramid_bins((1/50)*(1-x/100),x,[0,10,100])", Topic: "probability"},
	"spatial_dispersion_statistic":                {Name: "spatial_dispersion_statistic", Usage: "spatial_dispersion_statistic([x_i])", Description: "Compute the exact chi-squared spatial dispersion statistic from equal-area quadrat counts.", Example: "spatial_dispersion_statistic([9,7,10,9])", Topic: "probability"},
	"spatial_dispersion_test":                     {Name: "spatial_dispersion_test", Usage: "spatial_dispersion_test([x_i][,lower,upper])", Description: "Summarize the spatial chi-squared dispersion test, validity checks, null distribution, and optional fixed-level decision.", Example: "spatial_dispersion_test([9,7,10,9],27/125,187/20)", Topic: "probability"},
	"hopkins_statistic":                           {Name: "hopkins_statistic", Usage: "hopkins_statistic([R_i],[S_i])", Description: "Compute Hopkins' exact ratio of squared point-to-object and object-to-object nearest-neighbour distances.", Example: "hopkins_statistic([14/10,4/10,15/10,9/10,12/10,8/10],[2,13/10,23/10,33/10,15/10,2])", Topic: "probability"},
	"hopkins_test":                                {Name: "hopkins_test", Usage: "hopkins_test([R_i],[S_i][,lower,upper])", Description: "Summarize Hopkins' spatial randomness test, F(2n,2n) null distribution, and optional fixed-level decision.", Example: "hopkins_test([14/10,4/10,15/10,9/10,12/10,8/10],[2,13/10,23/10,33/10,15/10,2],61/200,3277/1000)", Topic: "probability"},
	"spatial_poisson_count_data":                  {Name: "spatial_poisson_count_data", Usage: "spatial_poisson_count_data(lambda,area)", Description: "Summarize two-dimensional Poisson process region counts N(A)~Poisson(lambda*A).", Example: "spatial_poisson_count_data(16/10,9/4)", Topic: "probability"},
	"spatial_poisson_count_pmf":                   {Name: "spatial_poisson_count_pmf", Usage: "spatial_poisson_count_pmf(lambda,area,n)", Description: "Compute the exact Poisson region-count probability P(N=n).", Example: "spatial_poisson_count_pmf(16/10,9/4,0)", Topic: "probability"},
	"spatial_poisson_count_cdf":                   {Name: "spatial_poisson_count_cdf", Usage: "spatial_poisson_count_cdf(lambda,area,n)", Description: "Compute P(N<=n) for a spatial Poisson region count.", Example: "spatial_poisson_count_cdf(16/10,9/4,2)", Topic: "probability"},
	"spatial_poisson_count_at_least":              {Name: "spatial_poisson_count_at_least", Usage: "spatial_poisson_count_at_least(lambda,area,n)", Description: "Compute P(N>=n) for a spatial Poisson region count.", Example: "spatial_poisson_count_at_least(16/10,9/4,3)", Topic: "probability"},
	"spatial_rectangle_points":                    {Name: "spatial_rectangle_points", Usage: "spatial_rectangle_points(width,height,[u_x_i],[u_y_i])", Description: "Map paired U(0,1) observations to exact coordinates in a rectangular spatial Poisson simulation region.", Example: "spatial_rectangle_points(20,20,[463/1000,230/1000],[4/1000,567/1000])", Topic: "probability"},
	"rayleigh_nearest_data":                       {Name: "rayleigh_nearest_data", Usage: "rayleigh_nearest_data(lambda)", Description: "Return cdf, pdf, survival, mean, and variance for 2D Poisson nearest-neighbour R and S distances.", Example: "rayleigh_nearest_data(60)", Topic: "probability"},
	"rayleigh_nearest_cdf":                        {Name: "rayleigh_nearest_cdf", Usage: "rayleigh_nearest_cdf(lambda,x)", Description: "Compute P(X<=x) for the 2D Poisson Rayleigh nearest-neighbour distribution.", Example: "rayleigh_nearest_cdf(60,1/20)", Topic: "probability"},
	"rayleigh_nearest_survival":                   {Name: "rayleigh_nearest_survival", Usage: "rayleigh_nearest_survival(lambda,x)", Description: "Compute P(X>x) for the 2D Poisson Rayleigh nearest-neighbour distribution.", Example: "rayleigh_nearest_survival(60,1/10)", Topic: "probability"},
	"rayleigh_nearest_between":                    {Name: "rayleigh_nearest_between", Usage: "rayleigh_nearest_between(lambda,lower,upper)", Description: "Compute P(lower<X<=upper) for 2D Poisson nearest-neighbour distances.", Example: "rayleigh_nearest_between(60,0,1/20)", Topic: "probability"},
	"nearest_neighbor_1d_data":                    {Name: "nearest_neighbor_1d_data", Usage: "nearest_neighbor_1d_data(lambda)", Description: "Return the one-dimensional Poisson nearest-neighbour R/S exponential distribution formulas.", Example: "nearest_neighbor_1d_data(lambda)", Topic: "probability"},
	"nearest_neighbor_3d_data":                    {Name: "nearest_neighbor_3d_data", Usage: "nearest_neighbor_3d_data(lambda)", Description: "Return the three-dimensional Poisson nearest-neighbour distance cdf, survival, pdf, and median formula.", Example: "nearest_neighbor_3d_data(lambda)", Topic: "probability"},
	"event_size_moments":                          {Name: "event_size_moments", Usage: "event_size_moments([y_i],[p_i])", Description: "Compute exact mean, second moment, and variance for a finite event-size distribution.", Example: "event_size_moments([0,1,2,3],[1/5,3/10,2/5,1/10])", Topic: "probability"},
	"compound_poisson_data":                       {Name: "compound_poisson_data", Usage: "compound_poisson_data(lambda,t,mu,variance)", Description: "Compute exact mean, variance, and dispersion index for a compound Poisson process.", Example: "compound_poisson_data(15,2,5/2,15/4)", Topic: "probability"},
	"compound_poisson_from_table":                 {Name: "compound_poisson_from_table", Usage: "compound_poisson_from_table(lambda,t,[y_i],[p_i])", Description: "Compute compound-Poisson summary data after deriving event-size moments from a finite table.", Example: "compound_poisson_from_table(12,3,[0,1,2,3],[1/5,3/10,2/5,1/10])", Topic: "probability"},
	"compound_poisson_index":                      {Name: "compound_poisson_index", Usage: "compound_poisson_index(mu,variance)", Description: "Compute the compound-Poisson dispersion index sigma^2/mu+mu.", Example: "compound_poisson_index(5/2,15/4)", Topic: "probability"},
	"point_process_dispersion":                    {Name: "point_process_dispersion", Usage: "point_process_dispersion(mean,variance)", Description: "Compute the point-process index of dispersion V[X(t)]/E[X(t)] and classify it against the Poisson reference.", Example: "point_process_dispersion(3996/10,5076/10)", Topic: "probability"},
	"compound_poisson_geometric_g1_data":          {Name: "compound_poisson_geometric_g1_data", Usage: "compound_poisson_geometric_g1_data(lambda,t,p)", Description: "Compound-Poisson summary when event sizes follow the G1 geometric law.", Example: "compound_poisson_geometric_g1_data(15,2,2/5)", Topic: "probability"},
	"compound_poisson_geometric_g0_data":          {Name: "compound_poisson_geometric_g0_data", Usage: "compound_poisson_geometric_g0_data(lambda,t,alpha)", Description: "Compound-Poisson summary when event sizes follow the G0 geometric law.", Example: "compound_poisson_geometric_g0_data(lambda,t,alpha)", Topic: "probability"},
	"compound_poisson_bernoulli_data":             {Name: "compound_poisson_bernoulli_data", Usage: "compound_poisson_bernoulli_data(lambda,t,p)", Description: "Compound-Poisson thinning summary for Bernoulli recorded/unrecorded event sizes.", Example: "compound_poisson_bernoulli_data(10,3,2/5)", Topic: "probability"},
	"compound_poisson_poisson_size_data":          {Name: "compound_poisson_poisson_size_data", Usage: "compound_poisson_poisson_size_data(lambda,t,mu)", Description: "Compound-Poisson summary when event sizes are Poisson with mean mu.", Example: "compound_poisson_poisson_size_data(60,4,4/5)", Topic: "probability"},
	"poisson_process_count_data":                  {Name: "poisson_process_count_data", Usage: "poisson_process_count_data(lambda,t)", Description: "Summarize X(t) for a homogeneous Poisson process with X(t)~Poisson(lambda*t).", Example: "poisson_process_count_data(1/10,60)", Topic: "probability"},
	"poisson_process_interval_data":               {Name: "poisson_process_interval_data", Usage: "poisson_process_interval_data(lambda,lower,upper)", Description: "Summarize X(lower,upper] for a homogeneous Poisson process.", Example: "poisson_process_interval_data(2,1,3)", Topic: "probability"},
	"poisson_process_count_pmf":                   {Name: "poisson_process_count_pmf", Usage: "poisson_process_count_pmf(lambda,t,n)", Description: "Compute P(X(t)=n) for a homogeneous Poisson process.", Example: "poisson_process_count_pmf(1/10,60,3)", Topic: "probability"},
	"poisson_process_count_cdf":                   {Name: "poisson_process_count_cdf", Usage: "poisson_process_count_cdf(lambda,t,n)", Description: "Compute P(X(t)<=n) for a homogeneous Poisson process.", Example: "poisson_process_count_cdf(1/10,60,2)", Topic: "probability"},
	"poisson_process_count_at_least":              {Name: "poisson_process_count_at_least", Usage: "poisson_process_count_at_least(lambda,t,n)", Description: "Compute P(X(t)>=n) for a homogeneous Poisson process.", Example: "poisson_process_count_at_least(1/10,60,2)", Topic: "probability"},
	"poisson_process_interval_pmf":                {Name: "poisson_process_interval_pmf", Usage: "poisson_process_interval_pmf(lambda,lower,upper,n)", Description: "Compute P(X(lower,upper]=n) for a homogeneous Poisson interval count.", Example: "poisson_process_interval_pmf(2,1,3,0)", Topic: "probability"},
	"poisson_waiting_time_data":                   {Name: "poisson_waiting_time_data", Usage: "poisson_waiting_time_data(lambda)", Description: "Return the exponential waiting-time law for homogeneous Poisson inter-event times.", Example: "poisson_waiting_time_data(1/10)", Topic: "probability"},
	"poisson_waiting_survival":                    {Name: "poisson_waiting_survival", Usage: "poisson_waiting_survival(lambda,t)", Description: "Compute P(T>t)=exp(-lambda*t) for a Poisson waiting time.", Example: "poisson_waiting_survival(1/10,10)", Topic: "probability"},
	"poisson_waiting_cdf":                         {Name: "poisson_waiting_cdf", Usage: "poisson_waiting_cdf(lambda,t)", Description: "Compute P(T<=t)=1-exp(-lambda*t) for a Poisson waiting time.", Example: "poisson_waiting_cdf(1/10,10)", Topic: "probability"},
	"poisson_nth_arrival_data":                    {Name: "poisson_nth_arrival_data", Usage: "poisson_nth_arrival_data(lambda,n)", Description: "Return the Gamma(shape=n, rate=lambda) law for the nth Poisson arrival time W_n.", Example: "poisson_nth_arrival_data(1/10,3)", Topic: "probability"},
	"poisson_simulation_scale":                    {Name: "poisson_simulation_scale", Usage: "poisson_simulation_scale(lambda,[e_i])", Description: "Scale M(1) exponential table values by 1/lambda and accumulate arrival times.", Example: "poisson_simulation_scale(1/10,[2316/10000,18293/10000,11956/10000])", Topic: "probability"},
	"poisson_rate_from_mean_interval":             {Name: "poisson_rate_from_mean_interval", Usage: "poisson_rate_from_mean_interval(mean)", Description: "Convert mean inter-event time to homogeneous Poisson rate lambda=1/mean.", Example: "poisson_rate_from_mean_interval(10)", Topic: "probability"},
	"poisson_mean_interval":                       {Name: "poisson_mean_interval", Usage: "poisson_mean_interval(lambda)", Description: "Convert homogeneous Poisson rate to mean inter-event time 1/lambda.", Example: "poisson_mean_interval(1/10)", Topic: "probability"},
	"multivariate_poisson_split":                  {Name: "multivariate_poisson_split", Usage: "multivariate_poisson_split(lambda,[p_i])", Description: "Thin a total Poisson process into independent type processes with rates lambda*p_i.", Example: "multivariate_poisson_split(100,[3/5,3/10,2/25,1/50])", Topic: "probability"},
	"multivariate_poisson_superpose":              {Name: "multivariate_poisson_superpose", Usage: "multivariate_poisson_superpose([lambda_i])", Description: "Superpose independent type Poisson processes and return the total rate plus event-type probabilities.", Example: "multivariate_poisson_superpose([2/3,1/3,1])", Topic: "probability"},
	"multivariate_poisson_type_probabilities":     {Name: "multivariate_poisson_type_probabilities", Usage: "multivariate_poisson_type_probabilities([lambda_i])", Description: "Compute p_i=lambda_i/sum(lambda_j) for a superposed multivariate Poisson process.", Example: "multivariate_poisson_type_probabilities([2/3,1/3,1])", Topic: "probability"},
	"multivariate_poisson_type_pmf":               {Name: "multivariate_poisson_type_pmf", Usage: "multivariate_poisson_type_pmf(lambda,[p_i],i,t,n)", Description: "Compute the exact Poisson count probability for one event type in a thinned multivariate Poisson process.", Example: "multivariate_poisson_type_pmf(100,[3/5,3/10,2/25,1/50],2,1/6,4)", Topic: "probability"},
	"multivariate_poisson_joint_pmf":              {Name: "multivariate_poisson_joint_pmf", Usage: "multivariate_poisson_joint_pmf(lambda,[p_i],t,[n_i])", Description: "Compute the exact independent joint count probability across all event types.", Example: "multivariate_poisson_joint_pmf(10,[3/5,3/10,1/10],1,[6,3,0])", Topic: "probability"},
	"nhpp_intensity":                              {Name: "nhpp_intensity", Usage: "nhpp_intensity(lambda(t),t,upper)", Description: "Compute the integrated intensity mu(upper)=int_0^upper lambda(t)dt for a non-homogeneous Poisson process.", Example: "nhpp_intensity(2*t,t,t)", Topic: "probability"},
	"nhpp_interval_intensity":                     {Name: "nhpp_interval_intensity", Usage: "nhpp_interval_intensity(lambda(t),t,lower,upper)", Description: "Compute the NHPP interval intensity int_lower^upper lambda(t)dt.", Example: "nhpp_interval_intensity(3*t^2,t,1,3)", Topic: "probability"},
	"nhpp_count_data":                             {Name: "nhpp_count_data", Usage: "nhpp_count_data(lambda(t),t,upper)", Description: "Summarize the NHPP count law X(upper)~Poisson(mu(upper)).", Example: "nhpp_count_data(2*t,t,t)", Topic: "probability"},
	"nhpp_interval_count_data":                    {Name: "nhpp_interval_count_data", Usage: "nhpp_interval_count_data(lambda(t),t,lower,upper)", Description: "Summarize the NHPP interval count law X(lower,upper]~Poisson(mu(lower,upper)).", Example: "nhpp_interval_count_data(3*t^2,t,1,3)", Topic: "probability"},
	"nhpp_count_pmf":                              {Name: "nhpp_count_pmf", Usage: "nhpp_count_pmf(lambda(t),t,upper,n)", Description: "Compute P(X(upper)=n) for a non-homogeneous Poisson process.", Example: "nhpp_count_pmf(3*t^2,t,2,0)", Topic: "probability"},
	"nhpp_count_cdf":                              {Name: "nhpp_count_cdf", Usage: "nhpp_count_cdf(lambda(t),t,upper,n)", Description: "Compute P(X(upper)<=n) for a non-homogeneous Poisson process.", Example: "nhpp_count_cdf(3*t^2,t,2,1)", Topic: "probability"},
	"nhpp_first_event_data":                       {Name: "nhpp_first_event_data", Usage: "nhpp_first_event_data(lambda(t),t,time)", Description: "Return NHPP first-event survival and cdf formulas from the integrated intensity.", Example: "nhpp_first_event_data(2*t,t,t)", Topic: "probability"},
	"nhpp_next_event_data":                        {Name: "nhpp_next_event_data", Usage: "nhpp_next_event_data(lambda(t),t,after,time)", Description: "Return NHPP next-event survival and cdf formulas conditioned on the previous event time.", Example: "nhpp_next_event_data(3*t^2,t,1,3)", Topic: "probability"},
	"nhpp_simulation_recurrence":                  {Name: "nhpp_simulation_recurrence", Usage: "nhpp_simulation_recurrence(mu(w),w,previous,u)", Description: "Build the inverse-CDF simulation recurrence mu(w_next)=mu(previous)-log(1-u).", Example: "nhpp_simulation_recurrence(log(1+w^2),w,w_j,u)", Topic: "probability"},
	"is_open":                                     {Name: "is_open", Usage: "is_open(S)", Description: "Check whether a supported complex set is open.", Example: "is_open(open_disc(0,1))", Topic: "complex"},
	"is_closed":                                   {Name: "is_closed", Usage: "is_closed(S)", Description: "Check whether a supported complex set is closed.", Example: "is_closed(closed_disc(0,1))", Topic: "complex"},
	"is_connected":                                {Name: "is_connected", Usage: "is_connected(S)", Description: "Check whether a supported complex set is connected.", Example: "is_connected(slit_plane(nonpositive_real))", Topic: "complex"},
	"is_region":                                   {Name: "is_region", Usage: "is_region(S)", Description: "Check whether a supported complex set is both open and connected.", Example: "is_region(open_disc(0,1))", Topic: "complex"},
	"is_bounded":                                  {Name: "is_bounded", Usage: "is_bounded(S)", Description: "Check whether a supported complex set is bounded.", Example: "is_bounded(closed_rectangle(-1,1,-1,1))", Topic: "complex"},
	"is_compact":                                  {Name: "is_compact", Usage: "is_compact(S)", Description: "Check whether a supported complex set is compact.", Example: "is_compact(closed_disc(0,1))", Topic: "complex"},
	"set_props":                                   {Name: "set_props", Usage: "set_props(S)", Description: "Summarize open/closed/connected/region/bounded/compact properties.", Example: "set_props(closed_rectangle(-1,1,-1,1))", Topic: "complex"},
	"plane":                                       {Name: "plane", Usage: "plane()", Description: "Construct the whole complex plane as a set argument.", Example: "is_open(plane())", Topic: "complex"},
	"open_disc":                                   {Name: "open_disc", Usage: "open_disc(center,radius)", Description: "Construct an open disc in the complex plane.", Example: "is_open(open_disc(0,1))", Topic: "complex"},
	"closed_disc":                                 {Name: "closed_disc", Usage: "closed_disc(center,radius)", Description: "Construct a closed disc in the complex plane.", Example: "is_compact(closed_disc(0,1))", Topic: "complex"},
	"open_rectangle":                              {Name: "open_rectangle", Usage: "open_rectangle(xmin,xmax,ymin,ymax)", Description: "Construct an open rectangle in the complex plane.", Example: "is_region(open_rectangle(-1,1,-1,1))", Topic: "complex"},
	"closed_rectangle":                            {Name: "closed_rectangle", Usage: "closed_rectangle(xmin,xmax,ymin,ymax)", Description: "Construct a closed rectangle in the complex plane.", Example: "set_props(closed_rectangle(-1,1,-1,1))", Topic: "complex"},
	"open_annulus":                                {Name: "open_annulus", Usage: "open_annulus(inner,outer)", Description: "Construct an open annulus centered at the origin.", Example: "is_open(open_annulus(1,2))", Topic: "complex"},
	"slit_plane":                                  {Name: "slit_plane", Usage: "slit_plane(nonpositive_real|negative_real)", Description: "Construct a slit plane for branch-sensitive complex functions.", Example: "is_region(slit_plane(nonpositive_real))", Topic: "complex"},
	"domain":                                      {Name: "domain", Usage: "domain(f,z)", Description: "Describe the complex domain of a supported expression.", Example: "domain((z^2+1)/(z^2-1),z)", Topic: "complex"},
	"continuous":                                  {Name: "continuous", Usage: "continuous(f,z[,a])", Description: "Describe continuity set or test continuity at a point.", Example: "continuous(log(z),z,-1)", Topic: "complex"},
	"complex_diff":                                {Name: "complex_diff", Usage: "complex_diff(f,z)", Description: "Differentiate a holomorphic complex expression with respect to z.", Example: "complex_diff(log(z),z)", Topic: "complex"},
	"complex_diff_info":                           {Name: "complex_diff_info", Usage: "complex_diff_info(f,z)", Description: "Differentiate a complex expression and show the branch-sensitive holomorphic domain.", Example: "complex_diff_info(log(1+i*z),z)", Topic: "complex"},
	"cr_test":                                     {Name: "cr_test", Usage: "cr_test(f,z[,a])", Description: "Compute the Cauchy-Riemann equalities symbolically or at a point.", Example: "cr_test(exp(z),z)", Topic: "complex"},
	"is_analytic":                                 {Name: "is_analytic", Usage: "is_analytic(f,z[,a])", Description: "Alias for analytic-on-region / analytic-at-point tests from Unit A4.", Example: "is_analytic(log(z+1),z)", Topic: "complex"},
	"is_differentiable":                           {Name: "is_differentiable", Usage: "is_differentiable(f,z,a)", Description: "Test pointwise complex differentiability, which is weaker than analyticity.", Example: "is_differentiable(abs(z)^2,z,0)", Topic: "complex"},
	"is_holomorphic":                              {Name: "is_holomorphic", Usage: "is_holomorphic(f,z[,a])", Description: "Describe the holomorphic set or test holomorphicity at a point.", Example: "is_holomorphic(log(z),z)", Topic: "complex"},
	"is_conformal":                                {Name: "is_conformal", Usage: "is_conformal(f,z,a)", Description: "Check conformality at a point from holomorphicity and nonzero derivative.", Example: "is_conformal(z^2,z,1+i)", Topic: "complex"},
	"bounded_on":                                  {Name: "bounded_on", Usage: "bounded_on(f,S,z)", Description: "Check boundedness of a complex function on a supported compact set.", Example: "bounded_on(log(z),closed_disc(2,1/2),z)", Topic: "complex"},
	"re":                                          {Name: "re", Usage: "re(f)", Description: "Symbolic real part for supported Cartesian complex forms.", Example: "re(exp(x+i*y))", Topic: "complex"},
	"im":                                          {Name: "im", Usage: "im(f)", Description: "Symbolic imaginary part for supported Cartesian complex forms.", Example: "im(exp(x+i*y))", Topic: "complex"},
	"arg":                                         {Name: "arg", Usage: "arg(z)", Description: "Principal argument of a complex expression.", Example: "arg(-2)", Topic: "complex"},
	"abs":                                         {Name: "abs", Usage: "abs(z)", Description: "Absolute value of a real expression, or modulus of a supported complex expression.", Example: "abs(x+i)", Topic: "complex"},
	"sgn":                                         {Name: "sgn", Usage: "sgn(z)", Description: "Sign of a real expression, or z/abs(z) for supported nonzero complex expressions.", Example: "sgn(i)", Topic: "complex"},
	"sign":                                        {Name: "sign", Usage: "sign(z)", Description: "Alias for sgn(z).", Example: "sign(-3)", Topic: "complex"},
	"modulus":                                     {Name: "modulus", Usage: "modulus(z)", Description: "Modulus of a complex expression.", Example: "modulus(-1-i)", Topic: "complex"},
	"polar":                                       {Name: "polar", Usage: "polar(z)", Description: "Polar form of a complex expression.", Example: "polar(-1-i)", Topic: "complex"},
	"root":                                        {Name: "root", Usage: "root(z,n)", Description: "Principal nth root over C.", Example: "root(i,2)", Topic: "complex"},
	"roots":                                       {Name: "roots", Usage: "roots(z,n)", Description: "All nth roots over C.", Example: "roots(-1,4)", Topic: "complex"},
	"roots_unity":                                 {Name: "roots_unity", Usage: "roots_unity(n)", Description: "nth roots of unity.", Example: "roots_unity(4)", Topic: "complex"},
	"line_path":                                   {Name: "line_path", Usage: "line_path(a,b)", Description: "Parametrize the line through two complex points.", Example: "line_path(-2,i)", Topic: "complex"},
	"segment_path":                                {Name: "segment_path", Usage: "segment_path(a,b)", Description: "Parametrize the line segment from a to b.", Example: "segment_path(0,1+i)", Topic: "complex"},
	"circle_path":                                 {Name: "circle_path", Usage: "circle_path(c,r)", Description: "Parametrize a circle centered at c with radius r.", Example: "circle_path(1+i,2)", Topic: "complex"},
	"arc_path":                                    {Name: "arc_path", Usage: "arc_path(c,r,t1,t2)", Description: "Parametrize a circular arc.", Example: "arc_path(0,1,0,pi/2)", Topic: "complex"},
	"ellipse_path":                                {Name: "ellipse_path", Usage: "ellipse_path(a,b)", Description: "Parametrize the standard ellipse.", Example: "ellipse_path(2,1)", Topic: "complex"},
	"parabola_path":                               {Name: "parabola_path", Usage: "parabola_path(a)", Description: "Parametrize the standard parabola.", Example: "parabola_path(2)", Topic: "complex"},
	"hyperbola_path":                              {Name: "hyperbola_path", Usage: "hyperbola_path(a,b)", Description: "Parametrize the right-half hyperbola.", Example: "hyperbola_path(2,1)", Topic: "complex"},
	"image_path":                                  {Name: "image_path", Usage: "image_path(f,g,z,t)", Description: "Compose a complex map with a path and simplify the image path.", Example: "image_path(z^2,cos(t)+i*sin(t),z,t)", Topic: "complex"},
	"mobius":                                      {Name: "mobius", Usage: "mobius(a,b,c,d,z)", Description: "Apply the fractional-linear map (a*z+b)/(c*z+d), including z=inf when the denominator vanishes.", Example: "mobius(0,1,1,0,z)", Topic: "complex"},
	"mobius_inverse":                              {Name: "mobius_inverse", Usage: "mobius_inverse(a,b,c,d,w)", Description: "Apply the inverse fractional-linear map associated to mobius(a,b,c,d,·).", Example: "mobius_inverse(0,1,1,0,w)", Topic: "complex"},
	"mobius_compose":                              {Name: "mobius_compose", Usage: "mobius_compose(a1,b1,c1,d1,a2,b2,c2,d2,z)", Description: "Compose two Möbius maps and report the resulting coefficients and action.", Example: "mobius_compose(1,1,0,1,0,1,1,0,z)", Topic: "complex"},
	"cross_ratio":                                 {Name: "cross_ratio", Usage: "cross_ratio(z1,z2,z3,z4)", Description: "Compute the projective cross-ratio [z1,z2;z3,z4], allowing one point at infinity.", Example: "cross_ratio(0,1,2,inf)", Topic: "complex"},
	"mobius_from_points":                          {Name: "mobius_from_points", Usage: "mobius_from_points(z1,z2,z3,w1,w2,w3,z)", Description: "Build the unique Möbius map sending z1,z2,z3 to w1,w2,w3 and evaluate it at z.", Example: "mobius_from_points(0,1,inf,2,3,inf,z)", Topic: "complex"},
	"circle_image":                                {Name: "circle_image", Usage: "circle_image(a,b,c,d,center,radius)", Description: "Map a Euclidean circle under a Möbius transform and classify the image as a circle or line.", Example: "circle_image(0,1,1,0,0,1)", Topic: "complex"},
	"line_image":                                  {Name: "line_image", Usage: "line_image(a,b,c,d,alpha,beta)", Description: "Map the line through alpha and beta under a Möbius transform and classify the generalized-circle image.", Example: "line_image(0,1,1,0,1+i,1-i)", Topic: "complex"},
	"mobius_fixed_points":                         {Name: "mobius_fixed_points", Usage: "mobius_fixed_points(a,b,c,d)", Description: "Solve the fixed-point equation (a*z+b)/(c*z+d)=z on the extended plane.", Example: "mobius_fixed_points(0,1,1,0)", Topic: "complex"},
	"schwarz_christoffel":                         {Name: "schwarz_christoffel", Usage: "schwarz_christoffel([u_i],[alpha_i],w[,A[,B[,w0]]])", Description: "Build the formal Schwarz-Christoffel polygon-map derivative and integral.", Example: "schwarz_christoffel([-1,0,1],[pi/3,pi/3,pi/3],w)", Topic: "complex"},
	"schwarz_christoffel_derivative":              {Name: "schwarz_christoffel_derivative", Usage: "schwarz_christoffel_derivative([u_i],[alpha_i],w[,A])", Description: "Build the Schwarz-Christoffel derivative product.", Example: "schwarz_christoffel_derivative([-1,1],[pi/4,pi/4,pi/2],w)", Topic: "complex"},
	"poisson_kernel_disk":                         {Name: "poisson_kernel_disk", Usage: "poisson_kernel_disk(R,r,theta,phi)", Description: "Return Dettman's Poisson kernel for the disk |z| < R.", Example: "poisson_kernel_disk(R,r,theta,phi)", Topic: "complex"},
	"poisson_integral":                            {Name: "poisson_integral", Usage: "poisson_integral(g(phi),R,r,theta,phi)", Description: "Build the Poisson integral solution of the disk Dirichlet problem.", Example: "poisson_integral(g(phi),R,r,theta,phi)", Topic: "complex"},
	"dirichlet_disk_solve":                        {Name: "dirichlet_disk_solve", Usage: "dirichlet_disk_solve(g(phi),R,r,theta,phi)", Description: "Solve the disk Dirichlet problem symbolically with Poisson's formula and uniqueness metadata.", Example: "dirichlet_disk_solve(g(phi),1,r,theta,phi)", Topic: "complex"},
	"dirichlet_conformal_disk":                    {Name: "dirichlet_conformal_disk", Usage: "dirichlet_conformal_disk(f(z),g(phi),rho,tau,phi)", Description: "Record Dettman's conformal reduction of a Dirichlet problem to the unit disk.", Example: "dirichlet_conformal_disk(f(z),g(phi),rho,tau,phi)", Topic: "complex"},
	"greens_function_disk":                        {Name: "greens_function_disk", Usage: "greens_function_disk(R,z,z0)", Description: "Return the Dirichlet Green function for a disk using the unit-disk automorphism.", Example: "greens_function_disk(R,z,z0)", Topic: "complex"},
	"dirichlet_semidisk_example":                  {Name: "dirichlet_semidisk_example", Usage: "dirichlet_semidisk_example()", Description: "Return Dettman's semidisk Dirichlet example map and Poisson integral.", Example: "dirichlet_semidisk_example()", Topic: "complex"},
	"complex_potential":                           {Name: "complex_potential", Usage: "complex_potential(flow,z)", Description: "Return the canonical complex potential for a supported model-flow expression.", Example: "complex_potential(source_flow(k,0,z),z)", Topic: "complex"},
	"velocity_from_potential":                     {Name: "velocity_from_potential", Usage: "velocity_from_potential(Omega,z)", Description: "Differentiate a supported complex potential to obtain the complex velocity.", Example: "velocity_from_potential(uniform_flow(U,0,z),z)", Topic: "complex"},
	"velocity_potential":                          {Name: "velocity_potential", Usage: "velocity_potential(flow,z)", Description: "Extract the real velocity potential φ from a supported model-flow expression.", Example: "velocity_potential(source_flow(k,0,z),z)", Topic: "complex"},
	"stream_function":                             {Name: "stream_function", Usage: "stream_function(flow,z)", Description: "Extract the stream function ψ from a supported model-flow expression.", Example: "stream_function(vortex_flow(k,0,z),z)", Topic: "complex"},
	"uniform_flow":                                {Name: "uniform_flow", Usage: "uniform_flow(U,alpha,z)", Description: "Uniform-flow complex potential U*exp(-i*alpha)*z.", Example: "uniform_flow(U,0,z)", Topic: "complex"},
	"source_flow":                                 {Name: "source_flow", Usage: "source_flow(k,z0,z)", Description: "Source potential (k/(2*pi))*log(z-z0).", Example: "source_flow(k,0,z)", Topic: "complex"},
	"sink_flow":                                   {Name: "sink_flow", Usage: "sink_flow(k,z0,z)", Description: "Sink potential -(k/(2*pi))*log(z-z0).", Example: "sink_flow(k,0,z)", Topic: "complex"},
	"vortex_flow":                                 {Name: "vortex_flow", Usage: "vortex_flow(k,z0,z)", Description: "Vortex potential -(i*k/(2*pi))*log(z-z0).", Example: "vortex_flow(k,0,z)", Topic: "complex"},
	"doublet_flow":                                {Name: "doublet_flow", Usage: "doublet_flow(k,z0,z)", Description: "Doublet potential k/(z-z0).", Example: "doublet_flow(k,0,z)", Topic: "complex"},
	"superpose_flows":                             {Name: "superpose_flows", Usage: "superpose_flows(f1,f2,...)", Description: "Superpose supported model-flow potentials by addition.", Example: "superpose_flows(uniform_flow(U,0,z),source_flow(k,0,z))", Topic: "complex"},
	"flow_map":                                    {Name: "flow_map", Usage: "flow_map(Omega,map,z)", Description: "Transport a supported flow through a supported conformal map by substitution.", Example: "flow_map(uniform_flow(U,0,z),joukowski(z),z)", Topic: "complex"},
	"cylinder_flow":                               {Name: "cylinder_flow", Usage: "cylinder_flow(a,U,c,z)", Description: "Uniform flow past the circle |z-c|=a.", Example: "cylinder_flow(a,U,0,z)", Topic: "complex"},
	"joukowski":                                   {Name: "joukowski", Usage: "joukowski(z)", Description: "Joukowski map z + 1/z.", Example: "joukowski(z)", Topic: "complex"},
	"joukowski_inverse":                           {Name: "joukowski_inverse", Usage: "joukowski_inverse(w)", Description: "Return the two inverse Joukowski branches solving z + 1/z = w.", Example: "joukowski_inverse(w)", Topic: "complex"},
	"quadratic_normal_form":                       {Name: "quadratic_normal_form", Usage: "quadratic_normal_form(a,b,c[,z])", Description: "Conjugate az^2+bz+c to the centered family w^2+lambda.", Example: "quadratic_normal_form(1,0,c,z)", Topic: "complex"},
	"quadratic_conjugacy":                         {Name: "quadratic_conjugacy", Usage: "quadratic_conjugacy(a,b,c[,z])", Description: "Alias for quadratic_normal_form with the same conjugacy data.", Example: "quadratic_conjugacy(2,4,1,z)", Topic: "complex"},
	"escape_radius":                               {Name: "escape_radius", Usage: "escape_radius(c)", Description: "Return a certified escape radius for the quadratic family z^2+c.", Example: "escape_radius(c)", Topic: "complex"},
	"orbit":                                       {Name: "orbit", Usage: "orbit(expr,z0,n[,z])", Description: "Forward orbit [z0, f(z0), ..., f^n(z0)] for a supported self-map.", Example: "orbit(z^2-1,0,4,z)", Topic: "complex"},
	"iterate":                                     {Name: "iterate", Usage: "iterate(expr,z0,n[,z])", Description: "Return the nth iterate value f^n(z0) for a supported self-map.", Example: "iterate(z^2-1,0,3,z)", Topic: "complex"},
	"fixed_points":                                {Name: "fixed_points", Usage: "fixed_points(expr[,z])", Description: "Solve f(z)=z for a supported quadratic polynomial.", Example: "fixed_points(z^2-1,z)", Topic: "complex"},
	"periodic_points":                             {Name: "periodic_points", Usage: "periodic_points(expr[,z],p)", Description: "Return exact period-1 or period-2 points for a supported quadratic family.", Example: "periodic_points(z^2-1,z,2)", Topic: "complex"},
	"cycle_multiplier":                            {Name: "cycle_multiplier", Usage: "cycle_multiplier(expr,z0,p[,z])", Description: "Multiplier product over the marked orbit segment of length p.", Example: "cycle_multiplier(z^2-1,0,2,z)", Topic: "complex"},
	"cycle_type":                                  {Name: "cycle_type", Usage: "cycle_type(expr,z0,p[,z])", Description: "Classify a marked cycle as attracting, repelling, indifferent, or parameter-dependent.", Example: "cycle_type(z^2-1,0,2,z)", Topic: "complex"},
	"mandelbrot_escape_time":                      {Name: "mandelbrot_escape_time", Usage: "mandelbrot_escape_time(c,n)", Description: "Escape-time diagnostic for the critical orbit of z^2+c.", Example: "mandelbrot_escape_time(1,10)", Topic: "complex"},
	"mandelbrot_member":                           {Name: "mandelbrot_member", Usage: "mandelbrot_member(c,n)", Description: "Bounded-through-n-steps Mandelbrot membership summary.", Example: "mandelbrot_member(0,10)", Topic: "complex"},
	"julia_orbit":                                 {Name: "julia_orbit", Usage: "julia_orbit(c,z0,n)", Description: "Forward orbit of z0 under the quadratic Julia family z^2+c.", Example: "julia_orbit(-1,0,4)", Topic: "complex"},
	"julia_backward_iterates":                     {Name: "julia_backward_iterates", Usage: "julia_backward_iterates(c,z0,depth)", Description: "Backward square-root tree for z^2+c through the chosen depth.", Example: "julia_backward_iterates(-1,0,2)", Topic: "complex"},
	"gamma_poles":                                 {Name: "gamma_poles", Usage: "gamma_poles()", Description: "Report the pole lattice and residue law for Gamma.", Example: "gamma_poles()", Topic: "complex"},
	"gamma_residue":                               {Name: "gamma_residue", Usage: "gamma_residue(n)", Description: "Residue of Gamma at the pole z=-n for n>=0.", Example: "gamma_residue(3)", Topic: "complex"},
	"gamma_reflection":                            {Name: "gamma_reflection", Usage: "gamma_reflection(z)", Description: "Euler reflection formula Gamma(z)Gamma(1-z)=pi/sin(pi*z).", Example: "gamma_reflection(z)", Topic: "complex"},
	"gamma_recurrence":                            {Name: "gamma_recurrence", Usage: "gamma_recurrence(z,n)", Description: "Shift Gamma(z+n) back to Gamma(z) using the recurrence law.", Example: "gamma_recurrence(z,3)", Topic: "complex"},
	"zeta_functional_equation":                    {Name: "zeta_functional_equation", Usage: "zeta_functional_equation(z)", Description: "Symmetric continuation identity for the Riemann zeta function.", Example: "zeta_functional_equation(s)", Topic: "complex"},
	"zeta_trivial_zeros":                          {Name: "zeta_trivial_zeros", Usage: "zeta_trivial_zeros()", Description: "List the negative even trivial zeros of zeta.", Example: "zeta_trivial_zeros()", Topic: "complex"},
	"zeta_even_value":                             {Name: "zeta_even_value", Usage: "zeta_even_value(n)", Description: "Exact Bernoulli/pi formula for positive even zeta values.", Example: "zeta_even_value(6)", Topic: "complex"},
	"zeta_related_data":                           {Name: "zeta_related_data", Usage: "zeta_related_data([name|list])", Description: "NIST Chapter 25 registry data for zeta, Hurwitz zeta, polylog, Lerch transcendent, and Dirichlet L-functions.", Example: "zeta_related_data(PolyLog)", Topic: "complex"},
	"zeta_data":                                   {Name: "zeta_data", Usage: "zeta_data([name|list])", Description: "Alias for zeta_related_data.", Example: "zeta_data(HurwitzZeta)", Topic: "complex"},
	"path_int":                                    {Name: "path_int", Usage: "path_int(f,gamma,z,t[,a,b])", Description: "Evaluate a smooth path integral by substituting z=gamma(t) and integrating f(gamma(t))*gamma'(t). Path constructors such as segment_path and circle_path can supply their own default bounds.", Example: "path_int(conj(z),segment_path(0,1+i),z,t)", Topic: "complex"},
	"contour_int":                                 {Name: "contour_int", Usage: "contour_int(f,Gamma,z,t)", Description: "Evaluate a piecewise contour integral by summing path integrals over a list of path segments, with reverse-path cancellation and entire primitive endpoint shortcuts when they apply.", Example: "contour_int(z,[segment_path(0,1),segment_path(1,1+i)],z,t)", Topic: "complex"},
	"path_length":                                 {Name: "path_length", Usage: "path_length(gamma,t[,a,b])", Description: "Compute L(gamma)=int |gamma'(t)| dt for a smooth path, using default constructor bounds when available.", Example: "path_length(circle_path(0,2),t)", Topic: "complex"},
	"contour_length":                              {Name: "contour_length", Usage: "contour_length(Gamma,t)", Description: "Compute the additive length of a piecewise contour.", Example: "contour_length([segment_path(0,1),segment_path(1,1+i)],t)", Topic: "complex"},
	"ml_bound":                                    {Name: "ml_bound", Usage: "ml_bound(f,M,gamma,z,t[,a,b])", Description: "Apply the ML estimate |int_gamma f(z) dz| <= M*L once a nonnegative bound M on |f| along the path is supplied.", Example: "ml_bound(exp(i*z),1,circle_path(0,2),z,t)", Topic: "complex"},
	"contour_bound":                               {Name: "contour_bound", Usage: "contour_bound(f,M,Gamma,z,t)", Description: "Apply the ML estimate to a piecewise contour using the contour length.", Example: "contour_bound(z,2,[segment_path(0,1),segment_path(1,1+i)],z,t)", Topic: "complex"},
	"path_tangent":                                {Name: "path_tangent", Usage: "path_tangent(gamma,t,c)", Description: "Differentiate a parametrization and evaluate its tangent vector at c.", Example: "path_tangent(exp(i*t),t,0)", Topic: "complex"},
	"image_tangent":                               {Name: "image_tangent", Usage: "image_tangent(f,gamma,z,t,c)", Description: "Apply the tangent-image rule (f∘gamma)'(c)=f'(gamma(c))*gamma'(c).", Example: "image_tangent(z^2,exp(i*t),z,t,0)", Topic: "complex"},
	"count_zeros_disk":                            {Name: "count_zeros_disk", Usage: "count_zeros_disk(expr,z,center,radius)", Description: "Count zeros of a supported analytic expression inside a disk.", Example: "count_zeros_disk(z^3-z^2,z,0,2)", Topic: "complex"},
	"count_zeros":                                 {Name: "count_zeros", Usage: "count_zeros(expr,z,center,radius)", Description: "Alias for count_zeros_disk.", Example: "count_zeros(z^2+1,z,0,2)", Topic: "complex"},
	"count_zeros_annulus":                         {Name: "count_zeros_annulus", Usage: "count_zeros_annulus(expr,z,center,inner,outer)", Description: "Count zeros in a supported annulus by subtracting exact disk counts.", Example: "count_zeros_annulus(z*(z-2),z,0,1,3)", Topic: "complex"},
	"argument_principle":                          {Name: "argument_principle", Usage: "argument_principle(expr,z,center,radius)", Description: "Report zeros, poles, and induced winding for a supported disk.", Example: "argument_principle((z^2)/(z-2),z,0,3)", Topic: "complex"},
	"winding_number":                              {Name: "winding_number", Usage: "winding_number(gamma,t,point)", Description: "Winding number of a supported circle or image path around a point.", Example: "winding_number(image_path(z^3-z^2,circle_path(0,2),z,t),t,0)", Topic: "complex"},
	"rouche_count":                                {Name: "rouche_count", Usage: "rouche_count(f,g,z,center,radius)", Description: "Apply a certified polynomial Rouché comparison on a rational circle.", Example: "rouche_count(z^3+3*z^2+1,z^3,z,0,4)", Topic: "complex"},
	"dominant_term_zeros":                         {Name: "dominant_term_zeros", Usage: "dominant_term_zeros(expr,z,center,radius)", Description: "Auto-select a dominant shifted monomial and inherit its zero count.", Example: "dominant_term_zeros(z^3+3*z^2+1,z,0,4)", Topic: "complex"},
	"residue_integral":                            {Name: "residue_integral", Usage: "residue_integral(expr,x)", Description: "Residue-theorem full-line integral for supported rational and oscillatory families.", Example: "residue_integral(cos(x)/(x^2+1),x)", Topic: "complex"},
	"residue_sum":                                 {Name: "residue_sum", Usage: "residue_sum(phi,z)", Description: "Residue-based even meromorphic sum Σ_{n>=1} phi(n).", Example: "residue_sum(1/z^2,z)", Topic: "complex"},
	"residue_sum_alt":                             {Name: "residue_sum_alt", Usage: "residue_sum_alt(phi,z)", Description: "Residue-based alternating even meromorphic sum Σ_{n>=1} (-1)^n phi(n).", Example: "residue_sum_alt(1/(4*z^2-1),z)", Topic: "complex"},
	"path_angle":                                  {Name: "path_angle", Usage: "path_angle(gamma1,gamma2,t1,t2,c1,c2)", Description: "Compute the oriented angle between two smooth paths from their tangent vectors.", Example: "path_angle(exp(t)+i*(1+3*t),(t+2)+i*t^2,t,t,0,-1)", Topic: "complex"},
	"durand_kerner":                               {Name: "durand_kerner", Usage: "durand_kerner(c[,tol[,N]])", Description: "Compute all roots of a polynomial simultaneously using the Weierstrass-Durand-Kerner iteration.", Example: "durand_kerner([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"cfeas":                                       {Name: "cfeas", Usage: "cfeas([polys],[vars])", Description: "Decide exact complex feasibility for a polynomial system using a reduced Groebner basis and explicit Blum-style statuses.", Example: "cfeas([x^2+1],[x])", Topic: "polynomial"},
	"rfeas":                                       {Name: "rfeas", Usage: "rfeas([polys],[vars])", Description: "Decide exact real feasibility for a polynomial system where the current exact methods are complete, otherwise return a model-limited status.", Example: "rfeas([x^2+1],[x])", Topic: "polynomial"},
	"feasibility":                                 {Name: "feasibility", Usage: "feasibility([polys],[vars][,domain])", Description: "Unified polynomial-system feasibility command over C or R with explicit proved/unknown statuses.", Example: "feasibility([x^2+1],[x],R)", Topic: "polynomial"},
	"nullstellensatz":                             {Name: "nullstellensatz", Usage: "nullstellensatz([polys],[vars][,max_degree])", Description: "Search for a Nullstellensatz infeasibility certificate Σ g_i f_i = 1 for an exact complex polynomial system.", Example: "nullstellensatz([x,x-1],[x])", Topic: "polynomial"},
	"inverse_series":                              {Name: "inverse_series", Usage: "inverse_series(expr,z,a,w,n)", Description: "Local inverse-function series in powers of w-f(a).", Example: "inverse_series(exp(z),z,0,w,4)", Topic: "calculus"},
	"local_inverse":                               {Name: "local_inverse", Usage: "local_inverse(expr,z,a,n)", Description: "Invertibility test f'(a) != 0 plus supported inverse series.", Example: "local_inverse(exp(z),z,0,4)", Topic: "calculus"},
	"jenkins_traub":                               {Name: "jenkins_traub", Usage: "jenkins_traub(c[,tol[,N]])", Description: "Compute all roots of a polynomial by repeated Jenkins-Traub Stage 1/2/3 deflation.", Example: "jenkins_traub([1,0,0,-1],1e-10,50)", Topic: "roots"},
	"find_root":                                   {Name: "find_root", Usage: "find_root(f,p0[,tol[,N[,v]]])", Description: "Friendly alias for a single numerical root near the starting guess, using the Newton backend by default.", Example: "find_root(cos(x)-x,pi/4,1e-8,20)", Topic: "roots"},
	"nsolve":                                      {Name: "nsolve", Usage: "nsolve(f,p0[,tol[,N[,v]]])", Description: "Friendly alias for a single numerical solve step, using the Newton backend by default.", Example: "nsolve(cos(x)-x,pi/4,1e-8,20)", Topic: "roots"},
	"nroots":                                      {Name: "nroots", Usage: "nroots(c[,tol[,N]])", Description: "Friendly alias for all polynomial roots, using the Jenkins-Traub backend by default.", Example: "nroots([1,0,0,-1],1e-10,50)", Topic: "roots"},
	"all_roots":                                   {Name: "all_roots", Usage: "all_roots(c[,tol[,N]])", Description: "Friendly alias for computing all polynomial roots, using Jenkins-Traub deflation underneath.", Example: "all_roots([1,0,0,-1],1e-10,50)", Topic: "roots"},
	"poly_roots":                                  {Name: "poly_roots", Usage: "poly_roots(c[,tol[,N]])", Description: "Friendly alias for the default all-roots polynomial solver.", Example: "poly_roots([1,0,0,-1],1e-10,50)", Topic: "roots"},
	"bairstow":                                    {Name: "bairstow", Usage: "bairstow(c,u0,v0[,tol[,N]])", Description: "Extract quadratic factors x^2 + u x + v from a real polynomial with Bairstow's Newton iteration and deflation.", Example: "bairstow([1,0,0,-1],1,1,1e-10,50)", Topic: "roots"},
	"ehrlich_aberth":                              {Name: "ehrlich_aberth", Usage: "ehrlich_aberth(c[,tol[,N]])", Description: "Compute all polynomial roots simultaneously using the cubic Ehrlich-Aberth correction.", Example: "ehrlich_aberth([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"nourein":                                     {Name: "nourein", Usage: "nourein(c[,tol[,N]])", Description: "Compute all polynomial roots simultaneously using the cubic Nourein / Borsch-Supan method.", Example: "nourein([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"nourein_improved":                            {Name: "nourein_improved", Usage: "nourein_improved(c[,tol[,N]])", Description: "Compute all polynomial roots simultaneously using Nourein's fourth-order improved method.", Example: "nourein_improved([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"durand_kerner_improved":                      {Name: "durand_kerner_improved", Usage: "durand_kerner_improved(c[,tol[,N]])", Description: "Compute all polynomial roots simultaneously using Nourein's improved Durand-Kerner variant.", Example: "durand_kerner_improved([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"ehrlich_aberth_improved":                     {Name: "ehrlich_aberth_improved", Usage: "ehrlich_aberth_improved(c[,tol[,N]])", Description: "Compute all polynomial roots simultaneously using the improved fourth-order Ehrlich-Aberth formula.", Example: "ehrlich_aberth_improved([1,0,0,-1],1e-10,100)", Topic: "roots"},
	"laguerre":                                    {Name: "laguerre", Usage: "laguerre(c,p0[,tol[,N]])", Description: "Apply Laguerre's polynomial iteration using p, p', and p'' at the current approximation.", Example: "laguerre([1,0,1],1,1e-10,50)", Topic: "roots"},
	"newton_multiple":                             {Name: "newton_multiple", Usage: "newton_multiple(f,p0,m[,tol[,N[,v]]])", Description: "Apply corrected Newton iteration with known multiplicity m for a repeated root.", Example: "newton_multiple((x-1)^3,2,3,1e-10,10)", Topic: "roots"},
	"schroder_multiple":                           {Name: "schroder_multiple", Usage: "schroder_multiple(f,p0[,tol[,N[,v]]])", Description: "Apply Schroder's multiple-root correction without supplying multiplicity explicitly.", Example: "schroder_multiple((x-1)^3,2,1e-10,10)", Topic: "roots"},
	"estimate_multiplicity":                       {Name: "estimate_multiplicity", Usage: "estimate_multiplicity(f,p0[,tol[,N[,v]]])", Description: "Estimate repeated-root multiplicity from the asymptotic Newton correction ratio.", Example: "estimate_multiplicity((x-1)^3,2,1e-10,10)", Topic: "roots"},
	"newton_aitken_multiple":                      {Name: "newton_aitken_multiple", Usage: "newton_aitken_multiple(f,p0[,tol[,N[,v]]])", Description: "Accelerate the linearly convergent repeated-root Newton sequence with Aitken's Δ² process.", Example: "newton_aitken_multiple((x-1)^3,2,1e-10,10)", Topic: "roots"},
	"sturm_sequence":                              {Name: "sturm_sequence", Usage: "sturm_sequence(c)", Description: "Build the squarefree Sturm sequence for a coefficient-form polynomial.", Example: "sturm_sequence([1,0,-2])", Topic: "roots"},
	"sturm_count":                                 {Name: "sturm_count", Usage: "sturm_count(c,a,b)", Description: "Count distinct real roots in an interval by Sturm sign variations.", Example: "sturm_count([1,0,-2],-2,2)", Topic: "roots"},
	"sturm_isolate":                               {Name: "sturm_isolate", Usage: "sturm_isolate(c[,B])", Description: "Isolate distinct real roots using the Chapter 2 Sturm bisection method.", Example: "sturm_isolate([1,0,-2])", Topic: "roots"},
	"real_roots":                                  {Name: "real_roots", Usage: "real_roots(c[,B])", Description: "Friendly alias for isolating real roots as intervals, using the Sturm isolation backend.", Example: "real_roots([1,0,-2])", Topic: "roots"},
	"descartes_variations":                        {Name: "descartes_variations", Usage: "descartes_variations(c)", Description: "Count sign variations in polynomial coefficients, giving Descartes' positive-root bound.", Example: "descartes_variations([1,-5,0,3])", Topic: "roots"},
	"budan_count":                                 {Name: "budan_count", Usage: "budan_count(c,a,b)", Description: "Compute the Budan/Fourier variation difference upper bound on real roots in (a,b).", Example: "budan_count([1,-5,0,3],0,1)", Topic: "roots"},
	"cauchy_upper_bound":                          {Name: "cauchy_upper_bound", Usage: "cauchy_upper_bound(c)", Description: "Compute Cauchy's positive-root upper bound for a coefficient-form polynomial.", Example: "cauchy_upper_bound([1,-5,0,3])", Topic: "roots"},
	"vincent_isolate":                             {Name: "vincent_isolate", Usage: "vincent_isolate(c)", Description: "Isolate real roots with Vincent's continued-fraction recursion and Cauchy-based shifts.", Example: "vincent_isolate([1,0,-2])", Topic: "roots"},
	"shaw_traub":                                  {Name: "shaw_traub", Usage: "shaw_traub(c,z[,m])", Description: "Evaluate a polynomial and its first m derivatives at z using the Shaw-Traub triangular scheme.", Example: "shaw_traub([2,0,-3,3,-4],-2,4)", Topic: "roots"},
	"pan_multipoint":                              {Name: "pan_multipoint", Usage: "pan_multipoint(c,points[,eps])", Description: "Approximate many polynomial values using Pan's FFT-based transformed multipoint scheme.", Example: "pan_multipoint([1,2,3,4],[0,1/4,1/2,3/4],1e-8)", Topic: "roots"},
	"routh_hurwitz":                               {Name: "routh_hurwitz", Usage: "routh_hurwitz(c)", Description: "Build the Routh array and count right-half-plane roots for a real-coefficient polynomial.", Example: "routh_hurwitz([1,6,11,6])", Topic: "roots"},
	"hurwitz_stable":                              {Name: "hurwitz_stable", Usage: "hurwitz_stable(c)", Description: "Apply Dettman's Hurwitz determinant criterion to test left-half-plane stability.", Example: "hurwitz_stable([1,6,11,6])", Topic: "roots"},
	"nyquist_stable":                              {Name: "nyquist_stable", Usage: "nyquist_stable(c)", Description: "Apply the Nyquist argument-change criterion Δarg Q(i y)=nπ for a real-coefficient polynomial.", Example: "nyquist_stable([1,2,1,1])", Topic: "roots"},
	"feedback_stability":                          {Name: "feedback_stability", Usage: "feedback_stability(P1,Q1,P2,Q2)", Description: "Analyze closed-loop stability for Dettman's feedback system from the open- and closed-loop characteristic polynomials.", Example: "feedback_stability([1],[1,1],[1],[1,2])", Topic: "roots"},
	"schur_stability":                             {Name: "schur_stability", Usage: "schur_stability(c)", Description: "Apply the Schur-Cohn recursion to test whether all roots lie in the open unit disc.", Example: "schur_stability([1,-0.5,0.2])", Topic: "roots"},
	"bernoulli_root":                              {Name: "bernoulli_root", Usage: "bernoulli_root(c[,tol[,N]])", Description: "Approximate the dominant root by Bernoulli's linear recurrence and quotient convergence.", Example: "bernoulli_root([1,-3,2],1e-10,40)", Topic: "roots"},
	"qd_roots":                                    {Name: "qd_roots", Usage: "qd_roots(c[,N])", Description: "Iterate the quotient-difference recurrence and report the current root estimates from the G-sequence.", Example: "qd_roots([1,-3,2],20)", Topic: "roots"},
	"lehmer_schur":                                {Name: "lehmer_schur", Usage: "lehmer_schur(c[,tol])", Description: "Apply the Lehmer-Schur T-transform sequence and classify whether the unit disc contains a root.", Example: "lehmer_schur([1,0,2])", Topic: "roots"},
	"graeffe_square":                              {Name: "graeffe_square", Usage: "graeffe_square(c[,k])", Description: "Apply k stabilized Graeffe root-squaring steps to a coefficient-form polynomial.", Example: "graeffe_square([1,-3,2],3)", Topic: "roots"},
	"graeffe_moduli":                              {Name: "graeffe_moduli", Usage: "graeffe_moduli(c[,k])", Description: "Estimate root moduli from k Graeffe root-squaring steps via consecutive coefficient ratios.", Example: "graeffe_moduli([1,-3,2],6)", Topic: "roots"},
	"root_radii":                                  {Name: "root_radii", Usage: "root_radii(c[,center[,k]])", Description: "Approximate all root radii with the Chapter 15 Newton-polygon method, optionally after shifting the center and applying k Graeffe steps.", Example: "root_radii([1,0,-5,0,4],0,6)", Topic: "roots"},
	"recursive_radius_split":                      {Name: "recursive_radius_split", Usage: "recursive_radius_split(c[,k[,samples[,gap]]])", Description: "Recursively split a polynomial across zero-free annuli chosen from Chapter 15 root-radii gaps, building approximate factors from contour power sums.", Example: "recursive_radius_split([1,0,-5,0,4],6,128,2)", Topic: "roots"},
	"adams_stop":                                  {Name: "adams_stop", Usage: "adams_stop(c,x[,beta[,t]])", Description: "Compute Adams' Horner-based rounding-error bound and stopping test for a real polynomial value.", Example: "adams_stop([1,-3,3,-1],1.000001,10,7)", Topic: "roots"},
	"oliver_stop":                                 {Name: "oliver_stop", Usage: "oliver_stop(c,x[,beta[,t]])", Description: "Compute Oliver's coefficient-based polynomial evaluation error bound and stopping test.", Example: "oliver_stop([1,-3,3,-1],1.000001,10,7)", Topic: "roots"},
	"igarashi_stop":                               {Name: "igarashi_stop", Usage: "igarashi_stop(c,x)", Description: "Compare Horner evaluations A(x) and B(x) to estimate when polynomial evaluation has lost all significant digits.", Example: "igarashi_stop([1,-3,3,-1],1.000001)", Topic: "roots"},
	"garwick_stop":                                {Name: "garwick_stop", Usage: "garwick_stop(xs)", Description: "Apply Garwick's delta-growth heuristic to a sequence of iterates.", Example: "garwick_stop([2,1.5,1.2,1.11,1.101,1.1009,1.10091])", Topic: "roots"},
	"presic_safe_start":                           {Name: "presic_safe_start", Usage: "presic_safe_start(c,z0)", Description: "Evaluate Presic's computable Newton safe-start inequality for a polynomial at a real or complex point.", Example: "presic_safe_start([1,0,-2],1.4)", Topic: "roots"},
	"smale_alpha":                                 {Name: "smale_alpha", Usage: "smale_alpha(c,z0)", Description: "Compute Smale's alpha value, theorem-B bound, and Wang-Han diagnostics for a polynomial start point.", Example: "smale_alpha([1,0,-2],1.4)", Topic: "roots"},
	"alpha_theory":                                {Name: "alpha_theory", Usage: "alpha_theory(c,z0)", Description: "Friendly alias for Blum-Smale alpha-theory certification of an approximate polynomial root.", Example: "alpha_theory([1,0,-2],1.4)", Topic: "roots"},
	"certify_root":                                {Name: "certify_root", Usage: "certify_root(c,z0)", Description: "Friendly alias for alpha-theory root certification with explicit certified-approximate status output.", Example: "certify_root([1,0,-2],1.4)", Topic: "roots"},
	"homotopy_root":                               {Name: "homotopy_root", Usage: "homotopy_root(c0,c1,z0[,steps[,tol[,N]]])", Description: "Track a certified approximate root from a start polynomial to a target polynomial with a straight-line homotopy and Newton corrections.", Example: "homotopy_root([1,0,-1],[1,0,-2],1,16,1e-10,12)", Topic: "roots"},
	"cond_linear":                                 {Name: "cond_linear", Usage: "cond_linear(A[, tol[, N]])", Description: "Estimate the matrix condition number, smallest singular value, and Blum-style distance to singularity.", Example: "cond_linear([[1,0],[0,2]])", Topic: "linear"},
	"distance_singular":                           {Name: "distance_singular", Usage: "distance_singular(A[, tol[, N]])", Description: "Report the smallest singular value as the distance to the nearest singular matrix.", Example: "distance_singular([[1,0],[0,2]])", Topic: "linear"},
	"wilf_count":                                  {Name: "wilf_count", Usage: "wilf_count(c,xmin,xmax,ymin,ymax)", Description: "Count roots in a root-free boundary rectangle using Wilf's argument-principle/Sturm formula.", Example: "wilf_count([1,0,1],-2,1,-3/2,3/2)", Topic: "roots"},
	"wilf_isolate":                                {Name: "wilf_isolate", Usage: "wilf_isolate(c,xmin,xmax,ymin,ymax[,D])", Description: "Bisect a rectangle into Wilf boxes that each contain at most one root, stopping after depth D.", Example: "wilf_isolate([1,0,1],-2,1,-3/2,3/2,1)", Topic: "roots"},
	"mu_norm":                                     {Name: "mu_norm", Usage: "mu_norm(c,z0)", Description: "Estimate Blum's normalized condition number μ_norm for a univariate polynomial root at z0.", Example: "mu_norm([1,0,-1],1)", Topic: "roots"},
	"system_condition":                            {Name: "system_condition", Usage: "system_condition([polys],[vars],point[,tol])", Description: "Estimate the normalized condition number and distance to ill-posedness for a square polynomial system at a root.", Example: "system_condition([x1-1,x2-1],[x1,x2],[1,1])", Topic: "roots"},
	"root_diagnostics":                            {Name: "root_diagnostics", Usage: "root_diagnostics(c)", Description: "Report discriminant/resultant-based repeated-root diagnostics and squarefree degree for a coefficient-form polynomial.", Example: "root_diagnostics([1,-2,1])", Topic: "roots"},
}

func reservedCommandHelpText(name string) (string, bool) {
	key := strings.ToLower(strings.TrimSpace(name))

	// Check new educational help registry first.
	if eduEntry, ok := replCommandHelpRegistry[key]; ok {
		return formatCommandHelp(eduEntry), true
	}

	// Use explicit compact entries next, but render them through the same
	// educational card formatter so the command help style stays consistent.
	if entry, ok := replCommandHelpEntries[key]; ok {
		return formatCommandHelp(replCommandHelpEntry{
			Name:        entry.Name,
			Usage:       entry.Usage,
			Description: entry.Description,
			Example:     entry.Example,
			Topic:       entry.Topic,
		}), true
	}

	// Finally, synthesize a command card for any remaining standalone
	// command that is covered by the command-topic registry.
	if entry, ok := autogeneratedCommandHelpEntry(key); ok {
		return formatCommandHelp(entry), true
	}
	if !replStandaloneCommands[key] {
		return "", false
	}
	topic := replCommandTopics[key]
	if topic == "" {
		topic = "help"
	}
	return fmt.Sprintf("%s is a reserved command and expects arguments. Try `%s(...)` or `help %s`.\n\n", key, key, topic), true
}

func parseStandaloneCallRepl(input string) (string, []string, bool, error) {
	input = strings.TrimSpace(input)
	open := strings.Index(input, "(")
	if open <= 0 {
		return "", nil, false, nil
	}

	name := strings.TrimSpace(strings.ToLower(input[:open]))
	if !replStandaloneCommands[name] {
		return "", nil, false, nil
	}

	close := matchingParenIndex(input, open)
	if close != len(input)-1 || close < 0 {
		return "", nil, true, fmt.Errorf("invalid %s syntax", name)
	}

	inside := strings.TrimSpace(input[open+1 : close])
	if inside == "" {
		return name, []string{}, true, nil
	}
	args, err := splitTopLevelCSVArgs(inside)
	if err != nil {
		return "", nil, true, err
	}
	return name, args, true, nil
}

func parseStandaloneVariableRepl(raw, cmdName string) (string, error) {
	name := strings.TrimSpace(raw)
	if name == "" {
		return "", fmt.Errorf("empty %s variable", cmdName)
	}
	if !replIdentifierPattern.MatchString(name) {
		return "", fmt.Errorf("invalid %s variable %q", cmdName, name)
	}
	return name, nil
}

func renderStandaloneAssignmentRepl(lhs, rhs string, syntax polynomial.OutputSyntax) (string, error) {
	rendered, err := renderStandaloneExprRepl(rhs, syntax)
	if err != nil {
		return "", err
	}
	return lhs + " = " + rendered, nil
}

func handledAssignmentRepl(lhs, rhs string, syntax polynomial.OutputSyntax) (string, bool, error) {
	out, err := renderStandaloneAssignmentRepl(lhs, rhs, syntax)
	return out, true, err
}

func renderStandaloneExprRepl(expr string, syntax polynomial.OutputSyntax) (string, error) {
	syntax = polynomial.NormalizeOutputSyntax(syntax)
	if syntax == polynomial.OutputSyntaxPNG {
		return "", fmt.Errorf("png output is not supported for this command")
	}
	rendered := polynomial.RenderIntegrationOutput(expr, syntax)
	if syntax == polynomial.OutputSyntaxLaTeX {
		return "$" + rendered + "$", nil
	}
	return rendered, nil
}

var replSetDecimalPlacesPattern = regexp.MustCompile(
	`(?i)^\s*set\s+(decimal\s+places|decimals|dp|precision)\s*=\s*([0-9]+)\s*$`,
)

func parseSetDecimalPlacesRepl(input string) (int, bool, error) {
	m := replSetDecimalPlacesPattern.FindStringSubmatch(input)
	if m == nil {
		return 0, false, nil
	}
	value := strings.TrimSpace(m[2])
	if value == "" {
		return 0, true, fmt.Errorf("missing decimal places value")
	}
	var dp int
	for i := 0; i < len(value); i++ {
		dp = dp*10 + int(value[i]-'0')
		if dp > 1000 {
			return 0, true, fmt.Errorf("decimal places must be between 1 and 1000")
		}
	}
	if dp < 1 {
		return 0, true, fmt.Errorf("decimal places must be >= 1")
	}
	return dp, true, nil
}

func printHelp() {
	fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                           Help Overview                                   ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Core CAS                                                                  ║
║  expr               Integrate with respect to x                            ║
║  int(expr,var[,a,b][,trace]) Integrate; optional definite bounds          ║
║  simplify(expr)     Simplify expression                                    ║
║  diff(expr,var)     Differentiate                                          ║
║  series(e,v,a,n)    Taylor/Laurent series                                  ║
║  abel_sum(a,b,k,m,n[,M]) Discrete summation by parts                       ║
║  euler_maclaurin(f,k,a,n,N[,mode[,M]]) Finite-sum asymptotics              ║
║  laurent_series / laurent_annuli / laurent_series_on Laurent annulus tools ║
║  residue / pole_order / singularity_type / principal_part Singularities    ║
║  series_coeff / inverse_series / local_inverse Inverse/local series tools  ║
║  laurent_coeff / analytic_part Series/Laurent coefficients                 ║
║  singular_part / zero_order / vanishing_order Local analytic invariants    ║
║  count_zeros_disk / count_zeros / count_zeros_annulus Global zero counts   ║
║  argument_principle / winding_number / rouche_count Contour diagnostics    ║
║  dominant_term_zeros Auto-certified Rouché counts from dominant monomials  ║
║  residue_integral / residue_sum / residue_sum_alt Residue contour helpers  ║
║  mobius / mobius_inverse / mobius_compose Fractional-linear maps           ║
║  cross_ratio / mobius_from_points Projective normalization tools           ║
║  circle_image / line_image / mobius_fixed_points Circle-line geometry      ║
║  complex_potential / velocity_from_potential Flow-potential calculators    ║
║  velocity_potential / stream_function Harmonic flow decomposition          ║
║  uniform/source/sink/vortex/doublet_flow Model exterior-flow constructors  ║
║  superpose_flows / flow_map / cylinder_flow Joukowski-ready flow tools     ║
║  joukowski / joukowski_inverse Basic aerofoil conformal maps               ║
║  quadratic_normal_form / quadratic_conjugacy Quadratic conjugacy           ║
║  escape_radius / orbit / iterate Forward-iteration diagnostics             ║
║  fixed_points / periodic_points / cycle_multiplier Cycle structure tools   ║
║  cycle_type / mandelbrot_* / julia_* Parameter-space diagnostics           ║
║  gamma_poles / gamma_residue / gamma_reflection Gamma continuation laws    ║
║  gamma_recurrence / zeta_* Zeta continuation and special-value helpers     ║
║  legendre_p / associated_legendre / laguerre_l Classical polynomial fronts ║
║  besselj_series / bessely_series Truncated Bessel-series constructors      ║
║  frobenius_solve(ode,y,x,x0,N) / ode_series(...) Local ODE series solver    ║
║  greens_function(...) Supported Sturm-Liouville Green kernels               ║
║  sturm_liouville_solve / orthogonal_expand Classical spectral expansions    ║
║  fourier_legendre / fourier_bessel Specialized orthogonal fronts            ║
║  stirling(e,N) / asymptotic(e,v,inf,N) Gamma asymptotics                   ║
║  laplace / ilaplace / inverse_laplace Transform calculus                   ║
║  laplace_solve_ode / transfer_function Laplace applications                ║
║  laplace_periodic / laplace_transform_* Operational identities             ║
║  fourier(f[,t[,w]]) / inverse_fourier(F[,w[,t]]) Frequency-domain calculus ║
║  hilbert(f[,t[,x]])  Hilbert transform of a rational function              ║
║  fourier_series / fourier_conv / pde_solve_fourier Fourier constructions   ║
║  abel_integral / inverse_abel / volterra_convolution Fractional operators  ║
║  volterra_solve / abel_solve / wiener_hopf Integral-equation solvers       ║
║  cauchy_principal_value / cauchy_jump / poincare_bertrand Cauchy trace tools║
║  cauchy_singular_solve / cauchy_linear_solve / double_layer_* Boundary data║
║  series_radius(f,v,a) / series_radius_coeffs([c]) Convergence diagnostics  ║
║  limit(e,v,a[,d])   Symbolic limit                                         ║
║  verify(f,g,var)    Check D(g)=f                                           ║
║                                                                           ║
║  Polynomial Algebra                                                        ║
║  gcd / xgcd / lcm / sqf / factor / resultant / disc                        ║
║  solve([f],[v])     Zero-dimensional polynomial systems                    ║
║  decompose(f,r[,v]) Functional decomposition                               ║
║  cyclotomic(n[,v])  Cyclotomic polynomial                                  ║
║                                                                           ║
║  Numerical Analysis                                                        ║
║  help numeric      Overview of numerical topics                            ║
║  help polynomial   Factor, solve, Groebner, feasibility certificates      ║
║  help roots        find_root/nsolve, nroots/all_roots, Horner, more       ║
║  help interp       Interpolation, splines, Bezier                         ║
║  help quadrature   Differentiation and quadrature rules                    ║
║  help linear       Direct / iterative linear solvers                       ║
║  help ivp          Initial-value ODE methods                               ║
║  help approx       Least squares, Chebyshev, Pade, trig fits               ║
║  help eigen        Power methods, QR, Householder, SVD                     ║
║  help nonlinear    Nonlinear systems                                       ║
║  help bvp          Boundary-value solvers and Rayleigh-Ritz                ║
║  help pde          Heat, wave, Poisson, FEM                                ║
║                                                                           ║
║  Complex Analysis                                                          ║
║  help complex      Domains, holomorphic tools, paths, contour integrals   ║
║                                                                           ║
║  Number Theory & Sequences                                                 ║
║  mod / mod_inverse / solve_congruence / crt / linear_diophantine           ║
║  euler_phi / units_mod / order_mod / is_cyclic_unit_group / primitive_roots║
║  fraction_to_decimal / decimal_period / repetend_length                    ║
║  decimal_to_fraction / constructible_ngon / is_constructible_polygon       ║
║  constructible_polygon_data / tau / divisors / divisor_structure           ║
║  polygonal / pyramidal / is_triangular / is_polygonal                      ║
║  primes_upto / primes_in_range / sieve / legendre_symbol / jacobi_symbol   ║
║  quadratic_residue / quadratic_residues / euler_criterion / fibonacci      ║
║  fibonacci_divides / fibonacci_multiple_classes / solve_poly_congruence    ║
║  count_poly_congruence                                                     ║
║  bernoulli(n) / bernoulli(a,b) / bernoulli_poly(n[,v]) / isprime(n) / factorint(n) ║
║  gosper_sum(t,n)    Rational antidifference                                ║
║                                                                           ║
║  Settings                                                                  ║
║  set decimal places = N  Numeric display precision                         ║
║  mode / output / settings                                                   ║
╠═══════════════════════════════════════════════════════════════════════════╣
║                         Quick Examples                                     ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  int(sin(x), x)                 → -cos(x)                                 ║
║  simplify((x^2-1)/(x-1))        → x + 1                                   ║
║  solve([x+y-3,x-y-1],[x,y])     → [{x = 2, y = 1}]                        ║
║  help polynomial                → factor/solve/Groebner/feasibility help ║
║  help roots                     → friendly root aliases and solver pages  ║
║  help quadrature                → numerical integration and diff rules     ║
║  help complex                   → complex differentiation, sets, and paths ║
║                                                                           ║
║  Settings                                                                  ║
║  set decimal places = 50                                                  ║
║  sin(.5)           → 0.47942553860420300027328793521557138808180336794060║
╠═══════════════════════════════════════════════════════════════════════════╣
║                           Commands                                        ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Ctrl+C            Cancel current input / Exit                            ║
║  help, ?           Show this help                                         ║
║  help <topic>      Show a topic page (numeric, roots, interp, ...)        ║
║  mode              Show algebraic-log display mode                        ║
║  mode <m>          Set display mode (explicit|canonical|both)             ║
║  output            Show output syntax (text|latex|png)                    ║
║  output <m>        Set output syntax (text|latex|png)                     ║
║  quit, exit, q     Exit the REPL                                          ║
║  set ...           Update global settings                                 ║
║  settings          Show current REPL settings                             ║
║  diff(...,trace)    Show differentiation trace                            ║
║  simplify(...,trace) Show simplification pipeline trace                   ║
║  ↑ / ↓             Navigate command history                               ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
}

func printHelpTopic(topic string) {
	switch strings.ToLower(strings.TrimSpace(topic)) {
	case "numeric", "numerical":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                        Numerical Analysis Help                            ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Topic Pages                                                              ║
║  help polynomial   factor, solve, Groebner, feasibility, Nullstellensatz ║
║  help roots        find_root/nsolve, nroots, real_roots, and method pages ║
║  help interp       Interpolation, splines, parametric curves, Bezier      ║
║  help quadrature   Numerical differentiation and quadrature               ║
║  help linear       Direct and iterative linear solvers                    ║
║  help ivp          Initial-value ODE solvers                              ║
║  help approx       Least squares, Chebyshev, Pade, trig fits              ║
║  help eigen        Power methods, Householder, QR, SVD                    ║
║  help nonlinear    Nonlinear systems                                      ║
║  help bvp          Boundary-value methods and Rayleigh-Ritz               ║
║  help pde          Heat, wave, Poisson, finite elements                   ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Suggested Starting Points                                                ║
║  bisection(f,a,b[,tol[,N[,v]]])                                           ║
║  lagrange_interp(x,y[,v])                                                 ║
║  simpson_rule(f,a,b[,v])                                                  ║
║  gaussian_elimination(A,b)                                                ║
║  rk4_ivp(f,a,b,α,N[,t[,y]])                                               ║
║  power_method(A,x[,tol[,N]])                                              ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "roots", "root":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                          Root-Finding Help                                ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Friendly Entry Points                                                    ║
║  find_root(f,p0[,tol[,N[,v]]])  Friendly alias for a single root         ║
║  nsolve(f,p0[,tol[,N[,v]]])     Friendly alias for a single root         ║
║  nroots(c[,tol[,N]])             Friendly alias for all polynomial roots  ║
║  all_roots(c[,tol[,N]])          Friendly alias for all polynomial roots  ║
║  poly_roots(c[,tol[,N]])         Friendly alias for all polynomial roots  ║
║  real_roots(c[,B])               Friendly alias for real-root isolation   ║
║                                                                           ║
║  Scalar Root Finders                                                      ║
║  bisection(f,a,b[,tol[,N[,v]]])    Bisection                              ║
║  false_position(f,p0,p1[,tol[,N[,v]]]) False position                     ║
║  newton(f,p0[,tol[,N[,v]]])        Newton                                 ║
║  newton_multiple(f,p0,m[,tol[,N[,v]]]) Corrected Newton for multiplicity  ║
║  schroder_multiple(f,p0[,tol[,N[,v]]]) Schroder multiple-root method      ║
║  estimate_multiplicity(f,p0[,tol[,N[,v]]]) Newton multiplicity estimate   ║
║  newton_aitken_multiple(f,p0[,tol[,N[,v]]]) Aitken-accelerated Newton     ║
║  sturm_sequence(c)                 Squarefree Sturm sequence              ║
║  sturm_count(c,a,b)                Distinct real-root count               ║
║  sturm_isolate(c[,B])              Distinct real-root isolation           ║
║  descartes_variations(c)           Descartes sign-variation count         ║
║  budan_count(c,a,b)                Budan/Fourier variation bound          ║
║  cauchy_upper_bound(c)             Cauchy positive-root upper bound       ║
║  vincent_isolate(c)                Vincent continued-fraction isolation   ║
║  cfeas([polys],[vars])             Exact complex feasibility status       ║
║  rfeas([polys],[vars])             Exact real feasibility status          ║
║  nullstellensatz([polys],[vars])   Exact infeasibility certificate search ║
║  shaw_traub(c,z[,m])               Shaw-Traub derivative evaluation       ║
║  pan_multipoint(c,points[,eps])    Pan FFT-based multipoint evaluation    ║
║  adams_stop(c,x[,beta[,t]])         Adams rounding-error stop test         ║
║  oliver_stop(c,x[,beta[,t]])        Oliver rounding-error stop test        ║
║  igarashi_stop(c,x)                 Igarashi evaluation-loss criterion     ║
║  garwick_stop(xs)                   Garwick delta-growth heuristic         ║
║  presic_safe_start(c,z0)            Presic Newton safe-start certificate   ║
║  smale_alpha(c,z0)                  Smale α / theorem-B safe-start data    ║
║  alpha_theory(c,z0)                 Friendly α-theory certification alias   ║
║  certify_root(c,z0)                 Friendly certified-root alias           ║
║  homotopy_root(c0,c1,z0[,steps...]) Certified continuation root tracker    ║
║  mu_norm(c,z0)                      Blum normalized condition number        ║
║  system_condition([polys],[vars],point[,tol]) System μ_norm / ρ           ║
║  root_diagnostics(c)                Discriminant/resultant root diagnostics║
║  wilf_count(c,xmin,xmax,ymin,ymax)  Wilf rectangle root count              ║
║  wilf_isolate(c,xmin,xmax,ymin,ymax[,D]) Wilf rectangle isolation         ║
║  secant(f,p0,p1[,tol[,N[,v]]])     Secant                                 ║
║                                                                           ║
║  Fixed-Point Methods                                                      ║
║  fixed_point(g,p0[,tol[,N[,v]]])                                          ║
║  fixed_point_diagnostic(g,a,b,p0[,v])                                     ║
║  aitken_delta2(g,p0[,tol[,N[,v]]])                                        ║
║  steffensen(g,p0[,tol[,N[,v]]])                                           ║
║                                                                           ║
║  Polynomial Tools                                                         ║
║  horner(c,x0)                      Polynomial + derivative evaluation      ║
║  routh_hurwitz(c)                 Routh array + RHP root count            ║
║  hurwitz_stable(c)                Hurwitz determinant stability test      ║
║  nyquist_stable(c)                Nyquist argument-change stability test  ║
║  feedback_stability(P1,Q1,P2,Q2)  Feedback Nyquist stability summary      ║
║  schur_stability(c)               Unit-disc stability test                ║
║  bernoulli_root(c[,tol[,N]])      Dominant-root Bernoulli iteration       ║
║  qd_roots(c[,N])                  Quotient-difference root estimates      ║
║  lehmer_schur(c[,tol])            Lehmer-Schur unit-disc transform        ║
║  graeffe_square(c[,k])            Graeffe root-squaring transform         ║
║  graeffe_moduli(c[,k])            Root-modulus estimates from Graeffe     ║
║  root_radii(c[,center[,k]])       Newton-polygon root-radii estimates     ║
║  recursive_radius_split(c[,k[,samples[,gap]]]) Recursive annulus splitting║
║  muller(c,p0,p1,p2[,tol[,N]])      Muller polynomial root finder          ║
║  laguerre(c,p0[,tol[,N]])          Laguerre polynomial root finder        ║
║  bairstow(c,u0,v0[,tol[,N]])       Quadratic-factor real root solver      ║
║  jenkins_traub(c[,tol[,N]])        Three-stage deflation all-roots solver ║
║  durand_kerner(c[,tol[,N]])        Simultaneous all-roots solver          ║
║  ehrlich_aberth(c[,tol[,N]])       Cubic simultaneous all-roots solver    ║
║  nourein(c[,tol[,N]])              Cubic Nourein simultaneous solver      ║
║  nourein_improved(c[,tol[,N]])     Fourth-order Nourein solver            ║
║  durand_kerner_improved(c[,tol[,N]]) Improved DK simultaneous solver      ║
║  ehrlich_aberth_improved(c[,tol[,N]]) Improved fourth-order EA solver     ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  bisection(x^3+4*x^2-10,1,2,1e-3,20)                                      ║
║  find_root(cos(x)-x,pi/4,1e-8,20)                                         ║
║  nsolve(cos(x)-x,pi/4,1e-8,20)                                            ║
║  newton(cos(x)-x,pi/4,1e-8,20)                                            ║
║  steffensen((10/(4+x))^(1/2),1.5,1e-8,20)                                 ║
║  newton_multiple((x-1)^3,2,3,1e-10,10)                                    ║
║  sturm_sequence([1,0,-2])                                                 ║
║  sturm_count([1,0,-2],-2,2)                                               ║
║  real_roots([1,0,-2])                                                     ║
║  all_roots([1,0,0,-1],1e-10,50)                                           ║
║  nroots([1,0,0,-1],1e-10,50)                                              ║
║  descartes_variations([1,-5,0,3])                                         ║
║  budan_count([1,-5,0,3],0,1)                                              ║
║  cauchy_upper_bound([1,-5,0,3])                                           ║
║  vincent_isolate([1,0,-2])                                                ║
║  cfeas([x^2+1],[x])                                                       ║
║  rfeas([x^2+1],[x])                                                       ║
║  nullstellensatz([x,x-1],[x])                                             ║
║  shaw_traub([2,0,-3,3,-4],-2,4)                                           ║
║  pan_multipoint([1,2,3,4],[0,1/4,1/2,3/4],1e-8)                           ║
║  routh_hurwitz([1,6,11,6])                                                ║
║  hurwitz_stable([1,6,11,6])                                               ║
║  nyquist_stable([1,2,1,1])                                                ║
║  feedback_stability([1],[1,1],[1],[1,2])                                  ║
║  schur_stability([1,-0.5,0.2])                                            ║
║  bernoulli_root([1,-3,2],1e-10,40)                                        ║
║  qd_roots([1,-3,2],20)                                                    ║
║  lehmer_schur([1,0,2])                                                    ║
║  graeffe_square([1,-3,2],3)                                               ║
║  graeffe_moduli([1,-3,2],6)                                               ║
║  root_radii([1,0,-5,0,4],0,6)                                             ║
║  recursive_radius_split([1,0,-5,0,4],6,128,2)                             ║
║  adams_stop([1,-3,3,-1],1.000001,10,7)                                     ║
║  presic_safe_start([1,0,-2],1.4)                                           ║
║  smale_alpha([1,0,-2],1.4)                                                 ║
║  alpha_theory([1,0,-2],1.4)                                                ║
║  certify_root([1,0,-2],1.4)                                                ║
║  homotopy_root([1,0,-1],[1,0,-2],1,16,1e-10,12)                           ║
║  mu_norm([1,0,-1],1)                                                       ║
║  system_condition([x1-1,x2-1],[x1,x2],[1,1])                              ║
║  root_diagnostics([1,-2,1])                                                ║
║  wilf_count([1,0,1],-2,1,-3/2,3/2)                                         ║
║  wilf_isolate([1,0,1],-2,1,-3/2,3/2,1)                                     ║
║  muller([1,-3,1,1,1],0.5,-0.5,0,1e-5,20)                                  ║
║  laguerre([1,0,1],1,1e-10,50)                                             ║
║  bairstow([1,0,0,-1],1,1,1e-10,50)                                        ║
║  sturm_isolate([1,0,-2])                                                  ║
║  jenkins_traub([1,0,0,-1],1e-10,50)                                       ║
║  durand_kerner([1,0,0,-1],1e-10,100)                                      ║
║  ehrlich_aberth([1,0,0,-1],1e-10,100)                                     ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "polynomial", "algebra":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                       Polynomial Algebra Help                             ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Exact Algebra                                                            ║
║  gcd / xgcd / lcm / sqf / factor / resultant / disc / apart              ║
║  cyclotomic / groebner / solve / decompose                               ║
║                                                                           ║
║  Feasibility and Certificates                                             ║
║  cfeas([polys],[vars])            Exact complex feasibility               ║
║  rfeas([polys],[vars])            Exact real feasibility where complete   ║
║  feasibility([polys],[vars][,D])  Unified domain-aware feasibility        ║
║  nullstellensatz([polys],[vars][,max_degree]) Certificate Σ g_i f_i = 1  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  factor(x^4-1,x)                                                           ║
║  solve([x+y-3,x-y-1],[x,y])                                                ║
║  cfeas([x^2+1],[x])                                                        ║
║  rfeas([x^2+1],[x])                                                        ║
║  nullstellensatz([x,x-1],[x])                                              ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "logic", "boolean":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                      Boolean Logic Help                                  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Formula syntax                                                           ║
║  Variables use names like p, q1, has_edge. Constants are true/false.     ║
║  Operators: ! or not, & or and, | or or, xor, ->, <->                    ║
║                                                                           ║
║  Commands                                                                 ║
║  truth_table / boolean_truth_table                                        ║
║  bool_simplify / boolean_simplify                                        ║
║  to_cnf / boolean_cnf / to_dnf / boolean_dnf                             ║
║  sat / boolean_sat                                                        ║
║  tautology / is_tautology / contradiction / is_contradiction             ║
║  implies / logic_implies / equivalent / logic_equiv                      ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  truth_table(p -> q)                                                       ║
║  bool_simplify(p & true)                                                   ║
║  to_cnf(p -> q)                                                            ║
║  sat((p | q) & !p)                                                         ║
║  tautology(p | !p)                                                         ║
║  implies(p & q, p)                                                         ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "graph", "graphs":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                         Graph Theory Help                                ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Input syntax                                                             ║
║  Vertices: [a,b,c]. Edges: [(a,b),(b,c)] or weighted [(a,b,3)].          ║
║  Optional direction flag: directed / undirected.                         ║
║                                                                           ║
║  Commands                                                                 ║
║  graph_data / graph_adjacency_matrix / graph_incidence_matrix            ║
║  graph_components / graph_bfs / graph_dfs / graph_shortest_path          ║
║  graph_mst / graph_chromatic_number / graph_max_matching                 ║
║  graph_max_flow                                                           ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  graph_components([(a,b),(c,d)])                                          ║
║  graph_bfs([(a,b),(a,c),(b,d)], a)                                        ║
║  graph_shortest_path([(a,b),(b,c)], a, c)                                 ║
║  graph_mst([a,b,c], [(a,b,1),(b,c,2),(a,c,4)])                           ║
║  graph_chromatic_number([(a,b),(b,c),(a,c)])                              ║
║  graph_max_flow([s,a,b,t], [(s,a,3),(s,b,2),(a,t,2),(b,t,4)], s, t)      ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "coding", "codes":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                         Coding Theory Help                               ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Prime-field Linear Codes                                                ║
║  hamming_weight / hamming_distance / linear_code_encode                  ║
║  linear_code_data / syndrome / syndrome_decode                           ║
║                                                                           ║
║  Standard Families                                                        ║
║  hamming_code_data / reed_solomon_data / bch_code_data                   ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  linear_code_data([[1,0,1],[0,1,1]], 2)                                  ║
║  syndrome_decode([[0,0,0,1,1,1,1],[0,1,1,0,0,1,1],[1,0,1,0,1,0,1]],     ║
║                  [1,0,0,0,0,0,0], 2, 1)                                  ║
║  hamming_code_data(3, 2)                                                  ║
║  reed_solomon_data(5, 3, 7)                                               ║
║  bch_code_data(7, 3, 2)                                                   ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "geometry", "dg", "differential_geometry":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                    Differential Geometry Help                            ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Coordinate Tensors and Forms                                            ║
║  coordinate_chart_data / vector_field_data / one_form_data              ║
║  exterior_derivative / wedge_product / interior_product / lie_bracket   ║
║                                                                           ║
║  Metrics and Curvature                                                    ║
║  metric_tensor_data / christoffel_symbols / riemann_curvature           ║
║  ricci_tensor / scalar_curvature / curvature_diagnostics                ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  exterior_derivative(x^2+y^2, 0, [x,y])                                  ║
║  wedge_product([0,1], 1, [1,0], 1, [x,y])                                ║
║  interior_product([x,y], [1], 2, [x,y])                                  ║
║  christoffel_symbols([[1,0],[0,r^2]], [r,theta])                         ║
║  scalar_curvature([[1,0],[0,sin(theta)^2]], [theta,phi])                ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "interp", "interpolation":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                        Interpolation Help                                 ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Polynomial Interpolation                                                 ║
║  divided_differences(x,y[,v])                                             ║
║  lagrange_interp(x,y[,v])                                                 ║
║  lagrange_interp_eval(x,y,p)                                              ║
║  neville_interp(x,y,p)                                                    ║
║  newton_interp(x,y[,v])                                                   ║
║  newton_interp_eval(x,y,p[,d[,v]])                                        ║
║  newton_forward(x,y,p[,d])                                                ║
║  newton_backward(x,y,p[,d])                                               ║
║  hermite_interp(x,y,yp[,v])                                               ║
║  hermite_interp_eval(x,y,yp,p[,v])                                        ║
║                                                                           ║
║  Splines and Curves                                                       ║
║  natural_cubic_spline(x,y[,v]) / natural_cubic_spline_eval(...)           ║
║  clamped_cubic_spline(x,y,fp0,fpn[,v]) / clamped_cubic_spline_eval(...)   ║
║  parametric_lagrange(t,x,y[,v]) / parametric_lagrange_eval(...)           ║
║  parametric_hermite_curve(p0,p1,g0,g1[,v]) / ..._eval(...)                ║
║  bezier_curve(nodes,lft,rgt[,v]) / bezier_curve_eval(...)                 ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "quadrature", "quad":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                         Quadrature Help                                   ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Numerical Differentiation                                                ║
║  endpoint_diff3 / endpoint_diff5 / midpoint_diff3 / midpoint_diff5        ║
║  second_derivative_midpoint / richardson_diff                             ║
║                                                                           ║
║  Basic Quadrature                                                         ║
║  trapezoid_rule / simpson_rule                                            ║
║  newton_cotes_closed / newton_cotes_open                                  ║
║  composite_trapezoid / composite_midpoint / composite_simpson             ║
║  romberg / adaptive_quadrature                                            ║
║  gaussian_quadrature / gaussian_double_integral                           ║
║  improper_endpoint / improper_infinite                                    ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Examples                                                                 ║
║  simpson_rule(sin(x),0,pi)                                                ║
║  romberg(sin(x),0,pi,6)                                                   ║
║  gaussian_quadrature(exp(x)*cos(x),-1,1,3)                                ║
║  improper_infinite(x^(-3/2)*sin(1/x),1,1/2,16)                            ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "linear":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                       Linear Solver Help                                  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Direct Methods                                                           ║
║  gaussian_elimination / gaussian_elimination_pp / ..._spp                ║
║  lu_factorization / ldlt_factorization / cholesky_factorization           ║
║  crout_tridiagonal                                                        ║
║  cond_linear / distance_singular                                          ║
║                                                                           ║
║  Iterative Methods                                                        ║
║  iterative_refinement                                                     ║
║  jacobi_iteration / gauss_seidel / sor                                    ║
║  conjugate_gradient / preconditioned_conjugate_gradient                   ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "ivp", "ode":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                           IVP / ODE Help                                  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  euler_ivp                                                                 ║
║  taylor_ivp                                                                ║
║  midpoint_ivp / modified_euler_ivp                                         ║
║  rk4_ivp / rkf45_ivp                                                       ║
║  adams_pc_ivp / adams_pc_variable_ivp                                      ║
║  implicit_trapezoid_ivp / extrapolation_ivp                                ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "approx", "approximation":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                        Approximation Help                                 ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  discrete_least_squares / orthogonal_least_squares                        ║
║  chebyshev_t / chebyshev_monic / chebyshev_economize                      ║
║  pade_approx / chebyshev_rational_approx                                  ║
║  trig_least_squares / trig_least_squares_discrete                         ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "eigen", "svd":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                         Eigen / SVD Help                                  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  power_method / symmetric_power_method                                    ║
║  power_method_aitken / symmetric_power_method_aitken                      ║
║  inverse_power_method                                                     ║
║  householder_tridiagonal                                                  ║
║  qr_eigenvalues                                                           ║
║  svd                                                                      ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "nonlinear":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                      Nonlinear Systems Help                               ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  fixed_point_system(G,V,x0[,tol[,N]])                                     ║
║  newton_system(F,V,x0[,tol[,N]])                                          ║
║  broyden(F,V,x0[,tol[,N]])                                                ║
║  steepest_descent_system(F,V,x0[,tol[,N]])                                ║
║  continuation_system(F,V,x0,N)                                            ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "bvp":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                           BVP Help                                        ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  linear_bvp_fd / nonlinear_bvp_fd                                         ║
║  linear_shooting / nonlinear_shooting                                     ║
║  rayleigh_ritz_linear / rayleigh_ritz_cubic_spline                        ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "pde":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                           PDE Help                                        ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  heat_forward / heat_backward / crank_nicolson                            ║
║  wave_equation_fd                                                         ║
║  poisson_fd                                                               ║
║  finite_element_pde                                                       ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "complex":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                        Complex Analysis Help                              ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Core                                                                      ║
║  complex_diff(f,z) / complex_diff_info(f,z)                                ║
║  cr_test(f,z[,a]) / is_analytic(f,z[,a]) / is_holomorphic(f,z[,a])        ║
║  is_differentiable(f,z,a) / is_conformal(f,z,a)                           ║
║  domain(f,z) / continuous(f,z[,a]) / bounded_on(f,S,z)                    ║
║  re(f) / im(f) / arg(z) / abs(z) / sgn(z) / modulus(z) / polar(z)         ║
║  root(z,n) / roots(z,n) / roots_unity(n)                                  ║
║                                                                           ║
║  Special Functions                                                         ║
║  kummer_recurrences / tricomi_recurrences                                  ║
║  kummer_addition / tricomi_addition                                        ║
║  kummer_multiplication / tricomi_multiplication                            ║
║  whittaker_m_recurrences / whittaker_w_recurrences                         ║
║  whittaker_m_addition / whittaker_w_addition                               ║
║  whittaker_m_multiplication / whittaker_w_multiplication                   ║
║                                                                           ║
║  Sets                                                                      ║
║  is_open / is_closed / is_connected / is_region / is_bounded / is_compact ║
║  set_props(S)                                                              ║
║  plane / open_disc / closed_disc / open_rectangle / closed_rectangle       ║
║  open_annulus / slit_plane                                                 ║
║                                                                           ║
║  Paths                                                                     ║
║  line_path / segment_path / circle_path / arc_path                         ║
║  ellipse_path / parabola_path / hyperbola_path / image_path               ║
║  path_int / contour_int / path_length / contour_length                    ║
║  ml_bound / contour_bound / path_tangent / image_tangent / path_angle     ║
║                                                                           ║
║  Möbius Geometry                                                           ║
║  mobius / mobius_inverse / mobius_compose / cross_ratio                   ║
║  mobius_from_points / circle_image / line_image / mobius_fixed_points     ║
║                                                                           ║
║  Flow and Joukowski                                                        ║
║  complex_potential / velocity_from_potential / velocity_potential         ║
║  stream_function / uniform_flow / source_flow / sink_flow / vortex_flow   ║
║  doublet_flow / superpose_flows / flow_map / cylinder_flow                ║
║  joukowski / joukowski_inverse                                            ║
║                                                                           ║
║  Quadratic Dynamics                                                        ║
║  quadratic_normal_form / quadratic_conjugacy / escape_radius              ║
║  orbit / iterate / fixed_points / periodic_points                         ║
║  cycle_multiplier / cycle_type / mandelbrot_escape_time                  ║
║  mandelbrot_member / julia_orbit / julia_backward_iterates               ║
║                                                                           ║
║  Gamma and Zeta                                                            ║
║  gamma_poles / gamma_residue / gamma_reflection / gamma_recurrence       ║
║  zeta_functional_equation / zeta_trivial_zeros / zeta_even_value         ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "probability", "prob", "stochastic":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                         Probability Help                                 ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Core Rules                                                              ║
║  probability_complement / probability_union / probability_rules_data    ║
║  conditional_probability / joint_probability / bayes_probability        ║
║  bayes_data / independent_events / total_probability                    ║
║                                                                          ║
║  Joint & Conditional                                                     ║
║  joint_discrete_data / joint_marginal_x / joint_marginal_y              ║
║  conditional_y_given_x / conditional_x_given_y                          ║
║  conditional_expectation_y_given_x / conditional_expectation_x_given_y  ║
║  joint_independent / joint_expectation_data                             ║
║  total_expectation / total_expectation_data                             ║
║  bivariate_continuous_formulas                                           ║
║                                                                          ║
║  Markov Chains                                                           ║
║  markov_chain_data / markov_path_probability / markov_n_step_matrix     ║
║  markov_n_step_probability / markov_absolute_distribution               ║
║  markov_stationary_distribution / markov_classify                       ║
║  markov_limiting_distribution                                            ║
║                                                                          ║
║  Random Walks & Branching                                                ║
║  gambler_ruin_probability / gambler_win_probability / gambler_duration   ║
║  simple_random_walk_data / reflecting_walk_limiting_distribution        ║
║  branching_offspring_data / branching_extinction                         ║
║                                                                          ║
║  Distributions (Discrete)                                                ║
║  bernoulli_data / binomial_data / poisson_data / geometric_g1_data     ║
║  pgf_from_pmf / pgf_mean_variance / pgf_identify                      ║
║                                                                          ║
║  Distributions (Continuous)                                              ║
║  continuous_uniform_data / exponential_data / gamma_integer_data        ║
║  normal_data / standard_normal_data / chi_square_data / clt_data       ║
║                                                                          ║
║  Brownian Motion                                                         ║
║  brownian_data / drifted_brownian_data / geometric_brownian_data       ║
║  brownian_path / drifted_brownian_path / geometric_brownian_path       ║
║  brownian_hitting_data / brownian_bridge_data                           ║
║  diffusion_process_data / stopping_time_data / strong_markov_data       ║
║                                                                          ║
║  Poisson Processes                                                       ║
║  poisson_process_count_data / poisson_process_interval_data             ║
║  nhpp_count_data / nhpp_first_event_data                                ║
║                                                                          ║
║  Spatial & Survival                                                      ║
║  spatial_poisson_count_data / survival_from_pdf / life_table_expectation║
║  compound_poisson_data / point_process_dispersion                       ║
║                                                                          ║
║  Queues                                                                  ║
║  queue_notation / mm1_queue / mmn_queue / mminf_queue                   ║
║  markov_queue_equilibrium / mg1_pollaczek                               ║
║                                                                          ║
║  Genetics & Epidemics                                                    ║
║  hardy_weinberg_two_allele / mendelian_single_cross                     ║
║  linkage_gametes / linkage_backcross_compare                            ║
║  simple_epidemic_rate / general_epidemic_parameter                      ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "number", "number_theory":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                        Number Theory Help                                ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Modular Arithmetic                                                      ║
║  mod / mod_inverse / solve_congruence / crt / linear_diophantine        ║
║  euler_phi / units_mod / order_mod / is_cyclic_unit_group               ║
║  primitive_roots / solve_poly_congruence / count_poly_congruence        ║
║                                                                          ║
║  Primes & Divisors                                                       ║
║  isprime / factorint / tau / divisor_count / sigma / divisor_sum        ║
║  divisors / divisor_structure / is_perfect / perfect_number             ║
║  mersenne / fermat_number / perfect_number_data                         ║
║  primes_upto / primes_in_range / sieve / prime_pi                       ║
║  mobius_mu / liouville_lambda / arith_function                          ║
║  dirichlet_convolution / is_multiplicative_arith                        ║
║                                                                          ║
║  Continued Fractions, Pell & Dirichlet Characters                        ║
║  continued_fraction / continued_fraction_sqrt / pell                    ║
║  dirichlet_character / dirichlet_principal_character                    ║
║  dirichlet_character_data / dirichlet_l_data                            ║
║                                                                          ║
║  Figurate Numbers                                                        ║
║  polygonal / pyramidal / is_triangular / is_polygonal                   ║
║                                                                          ║
║  Quadratic Residues                                                      ║
║  legendre_symbol / jacobi_symbol / quadratic_residue                    ║
║  is_quadratic_residue / quadratic_residues / euler_criterion            ║
║                                                                          ║
║  Pythagorean Triples & Sums of Squares                                   ║
║  pythagorean_triple / primitive_pythagorean_triples                     ║
║  is_sum_two_squares / sum_two_squares / sum_two_squares_data            ║
║                                                                          ║
║  Gaussian & Quadratic Imaginary Integers                                 ║
║  gaussian_norm / gaussian_div / gaussian_gcd / gaussian_xgcd            ║
║  quadratic_imaginary_norm / quadratic_imaginary_ring_data               ║
║                                                                          ║
║  Sequences                                                               ║
║  fibonacci / fibonacci_divides / fibonacci_multiple_classes             ║
║                                                                          ║
║  Decimal Expansion                                                       ║
║  fraction_to_decimal / decimal_period / repetend_length                 ║
║  decimal_to_fraction                                                     ║
║                                                                          ║
║  Bernoulli Numbers                                                       ║
║  bernoulli / bernoulli_poly                                              ║
║                                                                          ║
║  Summation                                                               ║
║  gosper_sum / abel_sum / euler_maclaurin                                 ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	case "calculus":
		fmt.Print(`
╔═══════════════════════════════════════════════════════════════════════════╗
║                           Calculus Help                                  ║
╠═══════════════════════════════════════════════════════════════════════════╣
║  Integration                                                             ║
║  int(expr,var[,a,b][,trace])   Symbolic integration                     ║
║  defint(expr,var,a,b)          Definite integrals                       ║
║  apart(expr,var)               Partial fraction decomposition           ║
║  verify(expr,var)              Verify antiderivative                    ║
║                                                                          ║
║  Differentiation & Limits                                                ║
║  diff(expr,var[,trace])        Symbolic differentiation                 ║
║  limit(expr,var,a[,dir])       Limits                                   ║
║                                                                          ║
║  Series                                                                  ║
║  series(e,v,a,n) / series_coeff / inverse_series / local_inverse        ║
║  series_radius / series_radius_coeffs                                   ║
║  stirling / asymptotic / watson_lemma / steepest_descent                ║
║  stationary_phase / besselj_stationary_phase                            ║
║                                                                          ║
║  Special Functions                                                       ║
║  legendre_p / associated_legendre / laguerre_l                          ║
║  besselj_series / bessely_series / airy / airy_ai / airy_bi            ║
║  fresnel_c / fresnel_s                                                   ║
║                                                                          ║
║  ODEs                                                                    ║
║  frobenius_solve / ode_series / greens_function                          ║
║  sturm_liouville_solve / orthogonal_expand                              ║
║  fourier_legendre / fourier_bessel                                      ║
║                                                                          ║
║  Transforms                                                              ║
║  laplace / ilaplace / laplace_solve_ode / transfer_function             ║
║  fourier / ifourier / fourier_series / fourier_conv                     ║
║  pde_solve_fourier / hilbert                                             ║
║                                                                          ║
║  Integral Equations                                                      ║
║  abel_integral / inverse_abel / volterra_solve / abel_solve             ║
║  wiener_hopf / fredholm_resolvent / fredholm_solve                      ║
║                                                                          ║
║  Summation                                                               ║
║  gosper_sum / abel_sum / euler_maclaurin                                 ║
║                                                                          ║
║  Metric Spaces & Topology                                                ║
║  sup_norm / distance2d / open_ball / closed_ball / lipschitz_check     ║
║  sequence_limit / is_null_sequence / is_cauchy_sequence                 ║
║  is_contraction / banach_fixed_point_data / fixed_point_theorem        ║
║  closure / interior / boundary / is_open_set / is_closed_set           ║
║  is_compact_set / is_connected_set / hausdorff_distance                ║
╚═══════════════════════════════════════════════════════════════════════════╝
`)
	default:
		if helpText, ok := reservedCommandHelpText(topic); ok {
			fmt.Print(helpText)
			return
		}
		fmt.Printf("Unknown help topic %q. Try: numeric, roots, polynomial, interp, quadrature, linear, ivp, approx, eigen, nonlinear, bvp, pde, complex, probability, number, calculus, geometry\n\n", topic)
	}
}

func init() {
	rootCmd.AddCommand(replCmd)
}

// formatVerifyRepl renders a verification record for the REPL `verify` command from its typed
// verdict (Ferratica-m3xp8):
//
//   - "true" only for a check that was passed (Certifies);
//   - "false" only for a decisive refutation (Refuted): declining is not a proof, so an inability to
//     decide never prints false;
//   - "inconclusive" when the verifier could not decide (including no record at all);
//   - "skipped" when verification was intentionally not attempted;
//   - "unverified" for a record that ships without checking the candidate (a route recomputation, a
//     pending-review acceptance).
func formatVerifyRepl(ver *polynomial.VerificationResult) string {
	if ver == nil {
		return "verify = inconclusive (nil verification result)"
	}
	withDetails := func(label string) string {
		if strings.TrimSpace(ver.Details) != "" {
			return "verify = " + label + " (" + ver.Details + ")"
		}
		return "verify = " + label
	}
	withError := func(label string) string {
		if ver.Error != nil {
			return "verify = " + label + " (" + ver.Error.Error() + ")"
		}
		return withDetails(label)
	}
	switch {
	case ver.IsSkipped():
		return withDetails("skipped")
	case ver.Unreviewed():
		return withDetails("unverified")
	case ver.Certifies():
		return withDetails("true")
	case ver.Refuted():
		return withError("false")
	}
	return withError("inconclusive")
}
