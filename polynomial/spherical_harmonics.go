package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// HarmonicDimensionString returns the dimension of degree-k spherical harmonics
// on S^(n-1), using c_{k,n} = binom(n+k-1,k) - binom(n+k-3,k-2).
func HarmonicDimensionString(degreeExpr, dimensionExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}

	homogeneous := homogeneousPolynomialDimension(k, n)
	harmonic := harmonicDimension(k, n)
	return strings.Join([]string{
		"object = spherical harmonic degree-space dimension",
		fmt.Sprintf("degree = %d", k),
		fmt.Sprintf("ambient_dimension = %d", n),
		"homogeneous_polynomial_dimension = " + homogeneous.String(),
		"harmonic_dimension = " + harmonic.String(),
		"formula = c_{k,n} = binomial(n+k-1,k) - binomial(n+k-3,k-2)",
		"interpretation = dimension of homogeneous harmonic polynomials of degree k restricted to S^(n-1)",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 9",
	}, "\n"), nil
}

// HarmonicPolynomialDataString checks whether an explicit polynomial is a
// homogeneous harmonic polynomial in the supplied coordinate variables.
func HarmonicPolynomialDataString(expr, varsRaw string) (string, error) {
	vars, err := parseMultivariateIdentifierList(varsRaw, "harmonic-polynomial variables")
	if err != nil {
		return "", err
	}
	if len(vars) < 2 {
		return "", fmt.Errorf("harmonic polynomial diagnostics require at least two variables")
	}

	normalized := strings.TrimSpace(expr)
	if simplified, serr := SimplifyString(expr, vars[0]); serr == nil && strings.TrimSpace(simplified) != "" {
		normalized = strings.TrimSpace(simplified)
	}
	parsed, err := parseStandaloneExpr(normalized)
	if err != nil {
		return "", err
	}
	varSet := make(map[string]bool, len(vars))
	for _, v := range vars {
		varSet[v] = true
	}
	degreeInfo := harmonicPolynomialDegreeInfo(parsed, varSet)

	laplacian, err := LaplacianString(normalized, varsRaw)
	if err != nil {
		return "", err
	}
	isHarmonic := multivariateExprIsZero(laplacian, vars[0])

	lines := []string{
		"object = harmonic polynomial diagnostic",
		"expr = " + normalized,
		"variables = " + formatStringVector(vars),
		"laplacian = " + laplacian,
		fmt.Sprintf("is_polynomial = %t", degreeInfo.polynomial),
		fmt.Sprintf("is_homogeneous = %t", degreeInfo.homogeneous),
		fmt.Sprintf("is_harmonic = %t", isHarmonic),
	}
	if degreeInfo.polynomial && degreeInfo.homogeneous && !degreeInfo.zero {
		lines = append(lines, fmt.Sprintf("degree = %d", degreeInfo.degree))
		lines = append(lines, "dimension_of_degree_space = "+harmonicDimension(degreeInfo.degree, len(vars)).String())
		if isHarmonic {
			lines = append(lines, fmt.Sprintf("sphere_restriction = spherical harmonic of degree %d on S^(%d)", degreeInfo.degree, len(vars)-1))
		}
	}
	if degreeInfo.zero {
		lines = append(lines, "zero_polynomial = true")
	}
	lines = append(lines,
		"criterion = Delta(p)=0 and p homogeneous of degree k",
		"source = Andrews-Askey-Roy, Special Functions, Sections 9.1-9.4",
	)
	return strings.Join(lines, "\n"), nil
}

// SphericalHarmonicString returns the standard normalized complex spherical
// harmonic Y_l^m(theta,phi) on S^2 with the Condon-Shortley convention.
func SphericalHarmonicString(degreeExpr, orderExpr string, optionalAngles ...string) (string, error) {
	l, m, theta, phi, err := parseSphericalHarmonicArgs(degreeExpr, orderExpr, optionalAngles...)
	if err != nil {
		return "", err
	}
	assoc, err := associatedLegendreAtCos(l, m, theta)
	if err != nil {
		return "", err
	}

	factors := []string{sphericalHarmonicNormalization(l, m), assoc, sphericalHarmonicPhase(m, phi)}
	return joinSymbolicProduct(factors), nil
}

// SphericalHarmonicDataString exposes the main spectral facts attached to
// Y_l^m on the unit sphere.
func SphericalHarmonicDataString(degreeExpr, orderExpr string, optionalAngles ...string) (string, error) {
	l, m, theta, phi, err := parseSphericalHarmonicArgs(degreeExpr, orderExpr, optionalAngles...)
	if err != nil {
		return "", err
	}
	y, err := SphericalHarmonicString(degreeExpr, orderExpr, optionalAngles...)
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"family = spherical harmonics on S^2",
		fmt.Sprintf("degree_l = %d", l),
		fmt.Sprintf("order_m = %d", m),
		fmt.Sprintf("angles = (%s, %s)", theta, phi),
		fmt.Sprintf("Y_%d^%d(%s,%s) = %s", l, m, theta, phi, y),
		fmt.Sprintf("degree_space_dimension = %d", 2*l+1),
		fmt.Sprintf("laplace_beltrami_eigenvalue = -%d", l*(l+1)),
		fmt.Sprintf("solid_harmonic_form = r^%d * Y_%d^%d(%s,%s)", l, l, m, theta, phi),
		"orthogonality = integral_{S^2} Y_l^m(Omega)*conj(Y_L^M(Omega)) dOmega = delta_{l,L}*delta_{m,M}",
		"addition_theorem = sum_{m=-l}^{l} Y_l^m(Omega)*conj(Y_l^m(Omega0)) = ((2*l+1)/(4*pi))*P_l(cos_gamma)",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 9",
	}, "\n"), nil
}

// SphericalOrthogonalityString returns the general S^(n-1) orthogonality
// relation for an orthonormal spherical-harmonic basis of degree k.
func SphericalOrthogonalityString(degreeExpr, dimensionExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	c := harmonicDimension(k, n)
	return strings.Join([]string{
		"theorem = spherical harmonic orthogonality on S^(n-1)",
		fmt.Sprintf("degree_k = %d", k),
		fmt.Sprintf("ambient_dimension = %d", n),
		"basis = S_{k,j}(xi), j=1,...,c_{k,n}",
		"dimension = c_{k,n} = " + c.String(),
		"inner_product = <f,g> = integral_{|xi|=1} f(xi)*conj(g(xi)) dOmega(xi)",
		"orthogonality_same_basis = <S_{k,j}, S_{k',j'}> = delta_{k,k'}*delta_{j,j'}",
		"orthogonality_different_degrees = spherical harmonics of different degrees are orthogonal",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.4.1",
	}, "\n"), nil
}

// SphericalOrthogonalActionString returns the O(n)-action matrix relation on a
// fixed degree-k spherical-harmonic space.
func SphericalOrthogonalActionString(degreeExpr, dimensionExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	c := harmonicDimension(k, n)
	return strings.Join([]string{
		"theorem = orthogonal-matrix action on spherical harmonics",
		fmt.Sprintf("degree_k = %d", k),
		fmt.Sprintf("ambient_dimension = %d", n),
		"dimension = c_{k,n} = " + c.String(),
		"orthogonal_matrix_condition = O*O^T = I",
		"laplacian_invariance = Delta_x is invariant under x -> O*x",
		"basis_action = S_{k,j}(O*xi) = sum_{ell=1}^{c_{k,n}} A^k_{j,ell}(O)*S_{k,ell}(xi)",
		"coefficient_matrix = A^k(O) is an orthogonal c_{k,n} by c_{k,n} matrix",
		"interpretation = O(n) preserves each degree-k harmonic subspace",
		"source = Andrews-Askey-Roy, Special Functions, Section 9.5",
	}, "\n"), nil
}

// SphericalAdditionTheoremString returns the S^2 addition theorem in the
// normalized complex convention.
func SphericalAdditionTheoremString(degreeExpr string) (string, error) {
	l, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"theorem = spherical harmonic addition theorem on S^2",
		fmt.Sprintf("degree_l = %d", l),
		fmt.Sprintf("sum_form = sum_{m=-%d}^{%d} Y_%d^m(theta,phi)*conj(Y_%d^m(theta0,phi0))", l, l, l, l),
		fmt.Sprintf("closed_form = (%d/(4*pi))*P_%d(cos_gamma)", 2*l+1, l),
		"cos_gamma = cos(theta)*cos(theta0) + sin(theta)*sin(theta0)*cos(phi-phi0)",
		"real_associated_legendre_form = P_l(cos alpha*cos beta + sin alpha*sin beta*cos(phi)) = P_l(cos alpha)*P_l(cos beta) + 2*sum_{m=1}^{l} ((l-m)!/(l+m)!)*P_l^m(cos alpha)*P_l^m(cos beta)*cos(m*phi)",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.6.6",
	}, "\n"), nil
}

// FunkHeckeFormulaString returns the symbolic Funk-Hecke eigenvalue formula
// for degree-k spherical harmonics on S^(n-1).
func FunkHeckeFormulaString(degreeExpr, dimensionExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	alpha := formatHalfInteger(n - 2)
	weight := formatHalfInteger(n - 3)
	return strings.Join([]string{
		"theorem = Funk-Hecke formula on S^(n-1)",
		fmt.Sprintf("degree_k = %d", k),
		fmt.Sprintf("ambient_dimension = %d", n),
		fmt.Sprintf("gegenbauer_parameter = %s", alpha),
		fmt.Sprintf("operator = T_f(S_k)(alpha_vector) = integral_{S^(%d)} f(alpha_vector dot eta)*S_k(eta) dOmega(eta)", n-1),
		fmt.Sprintf("eigen_relation = T_f(S_%d) = lambda_%d*S_%d", k, k, k),
		fmt.Sprintf("lambda_equation = lambda_%d*C_%d^(%s)(1) = omega_%d*int(f(t)*C_%d^(%s)(t)*(1-t^2)^(%s), t, -1, 1)", k, k, alpha, n-1, k, alpha, weight),
		"surface_area = omega_q = 2*pi^((q+1)/2)/Gamma((q+1)/2) for S^q",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.7.5",
	}, "\n"), nil
}

// SphericalPoissonKernelString returns the Poisson kernel for the unit ball
// in R^n and its zonal-harmonic generating-series interpretation.
func SphericalPoissonKernelString(dimensionExpr string) (string, error) {
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	if n == 2 {
		return strings.Join([]string{
			"object = Poisson kernel for the unit disk",
			"ambient_dimension = 2",
			"kernel = P_r(theta,phi) = (1-r^2)/(1-2*r*cos(theta-phi)+r^2)",
			"generating_series = 1 + 2*sum_{k>=1} r^k*cos(k*(theta-phi))",
			"dirichlet_solution = u(r,theta) = (1/(2*pi))*int(f(phi)*P_r(theta,phi), phi, 0, 2*pi)",
			"domain = 0 <= r < 1",
			"source = Andrews-Askey-Roy, Special Functions, Section 9.9",
		}, "\n"), nil
	}
	alpha := formatHalfInteger(n - 2)
	return strings.Join([]string{
		"object = Poisson kernel for the unit ball",
		fmt.Sprintf("ambient_dimension = %d", n),
		"kernel = P_r(alpha,eta) = (1-r^2)/(omega_n*(1-2*r*(alpha dot eta)+r^2)^(n/2))",
		fmt.Sprintf("zonal_harmonic_k = ((2*k+%d)/(%d*omega_n))*C_k^(%s)(alpha dot eta)", n-2, n-2, alpha),
		fmt.Sprintf("generating_series = sum_{k>=0} ((2*k+%d)/(%d*omega_n))*C_k^(%s)(alpha dot eta)*r^k", n-2, n-2, alpha),
		"disk_special_case = (1-r^2)/(1-2*r*cos(theta-phi)+r^2) = 1 + 2*sum_{k>=1} r^k*cos(k*(theta-phi))",
		"domain = 0 <= r < 1, |alpha|=|eta|=1",
		"source = Andrews-Askey-Roy, Special Functions, Section 9.9",
	}, "\n"), nil
}

// SphericalDirichletFormulaString returns the unit-ball Dirichlet integral
// represented by the spherical Poisson kernel.
func SphericalDirichletFormulaString(dimensionExpr string) (string, error) {
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	return strings.Join([]string{
		"problem = Dirichlet problem for the unit ball",
		fmt.Sprintf("ambient_dimension = %d", n),
		"boundary_data = continuous f on S^(n-1)",
		"solution = u(r*alpha) = (1/omega_n)*integral_{|eta|=1} f(eta)*(1-r^2)/(1-2*r*(alpha dot eta)+r^2)^(n/2) dOmega(eta)",
		"conditions = 0 <= r < 1, |alpha|=1",
		"properties = harmonic inside the ball and converges to f(alpha) on the boundary at continuity points",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.9.1",
	}, "\n"), nil
}

// SphericalFourierTransformFormulaString returns the Bochner spherical-harmonic
// Fourier transform reduction for f(x)=f0(|x|)S_k(xi).
func SphericalFourierTransformFormulaString(degreeExpr, dimensionExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(dimensionExpr, "ambient dimension")
	if err != nil {
		return "", err
	}
	if n < 2 {
		return "", fmt.Errorf("ambient dimension must be at least 2")
	}
	besselOrder := fmt.Sprintf("%d - 1 + %d/2", k, n)
	return strings.Join([]string{
		"theorem = Fourier transform of radial factor times spherical harmonic",
		fmt.Sprintf("degree_k = %d", k),
		fmt.Sprintf("ambient_dimension = %d", n),
		"input = f(x) = f0(|x|)*S_k(xi), x=|x|*xi",
		"transform_convention = T[f](y) = integral_{R^n} exp(-2*pi*i*(y dot x))*f(x) dx",
		"output_shape = T[f](y) = F0(|y|)*S_k(eta), y=|y|*eta",
		fmt.Sprintf("radial_transform = F0(t) = 2*pi*i^%d*t^(1-%d/2)*int(f0(s)*J_(%s)(2*pi*s*t)*s^(%d/2), s, 0, inf)", k, n, besselOrder, n),
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.10.3",
	}, "\n"), nil
}

// SphericalGaussianFourierEigenString returns the Gaussian times harmonic
// Fourier eigenfunction identity.
func SphericalGaussianFourierEigenString(degreeExpr string) (string, error) {
	k, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"theorem = Gaussian spherical-harmonic Fourier eigenfunction",
		fmt.Sprintf("degree_k = %d", k),
		"input = exp(-pi*|x|^2)*S_k(x), with S_k homogeneous harmonic of degree k",
		"transform_convention = T[f](y) = integral_{R^n} exp(-2*pi*i*(y dot x))*f(x) dx",
		fmt.Sprintf("identity = T[exp(-pi*|x|^2)*S_%d(x)] = i^%d*exp(-pi*|y|^2)*S_%d(y)", k, k, k),
		"source = Andrews-Askey-Roy, Special Functions, Theorem 9.10.6",
	}, "\n"), nil
}

// SU2RepresentationDataString returns the compact-group representation data
// from the homogeneous-polynomial model of SU(2).
func SU2RepresentationDataString(ellExpr string) (string, error) {
	ell, twiceEll, err := parseNonNegativeHalfInteger(ellExpr)
	if err != nil {
		return "", err
	}
	dim := new(big.Int).Add(twiceEll, big.NewInt(1))
	halfInteger := new(big.Int).Mod(twiceEll, big.NewInt(2)).Sign() != 0
	return strings.Join([]string{
		"group = SU(2)",
		"model = irreducible representation on homogeneous polynomials of degree 2*ell",
		"ell = " + ell.RatString(),
		"highest_weight = 2*ell = " + twiceEll.String(),
		"dimension = " + dim.String(),
		fmt.Sprintf("half_integer = %t", halfInteger),
		"basis = psi_n(x) = x^(ell-n)/sqrt((ell-n)!*(ell+n)!), for n = -ell, -ell+1, ..., ell",
		"action = T_ell([[a,b],[c,d]])Q(x) = (b*x+d)^(2*ell)*Q((a*x+c)/(b*x+d))",
		"matrix_entry = t_mn^ell(g(phi,theta,psi)) = exp(-i*(m*phi+n*psi))*P_mn^ell(cos(theta))",
		"jacobi_template = P_mn^ell(z) is proportional to (1-z)^((m-n)/2)*(1+z)^((m+n)/2)*JacobiP(ell-m, m-n, m+n, z)",
		"so3_bridge = integer ell descends to SO(3); half-integer ell is a spin representation of the double cover SU(2)",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 9 compact group representation formulas",
	}, "\n"), nil
}

func parseNonNegativeIntArg(expr, what string) (int, error) {
	nBig, err := parseNonNegativeIntBigExpr(expr, what)
	if err != nil {
		return 0, err
	}
	if !nBig.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	n64 := nBig.Int64()
	if int64(int(n64)) != n64 {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(n64), nil
}

func parseSphericalHarmonicArgs(degreeExpr, orderExpr string, optionalAngles ...string) (int, int, string, string, error) {
	l, err := parseNonNegativeIntArg(degreeExpr, "spherical harmonic degree")
	if err != nil {
		return 0, 0, "", "", err
	}
	mBig, err := parseIntBigExpr(orderExpr, "spherical harmonic order")
	if err != nil {
		return 0, 0, "", "", err
	}
	if !mBig.IsInt64() {
		return 0, 0, "", "", fmt.Errorf("spherical harmonic order is too large")
	}
	m64 := mBig.Int64()
	if int64(int(m64)) != m64 {
		return 0, 0, "", "", fmt.Errorf("spherical harmonic order is too large")
	}
	m := int(m64)
	if absSphericalInt(m) > l {
		return 0, 0, "", "", fmt.Errorf("spherical harmonic order must satisfy |m| <= l")
	}
	if len(optionalAngles) > 2 {
		return 0, 0, "", "", fmt.Errorf("usage: spherical_harmonic(l, m[, theta[, phi]])")
	}
	theta := normalizeStandaloneVariable("", "theta")
	phi := normalizeStandaloneVariable("", "phi")
	if len(optionalAngles) >= 1 {
		theta = normalizeStandaloneVariable(optionalAngles[0], "theta")
	}
	if len(optionalAngles) == 2 {
		phi = normalizeStandaloneVariable(optionalAngles[1], "phi")
	}
	return l, m, theta, phi, nil
}

func homogeneousPolynomialDimension(k, n int) *big.Int {
	return new(big.Int).Binomial(int64(n+k-1), int64(k))
}

func harmonicDimension(k, n int) *big.Int {
	out := homogeneousPolynomialDimension(k, n)
	if k >= 2 {
		out.Sub(out, homogeneousPolynomialDimension(k-2, n))
	}
	return out
}

func associatedLegendreAtCos(l, m int, theta string) (string, error) {
	assoc, err := AssociatedLegendreString(strconv.Itoa(l), strconv.Itoa(m), "x")
	if err != nil {
		return "", err
	}
	parsed, err := parseStandaloneExpr(assoc)
	if err != nil {
		return "", err
	}
	replacement, err := parseStandaloneExpr("cos(" + theta + ")")
	if err != nil {
		return "", err
	}
	return ast.Format(substituteSymbolAST(parsed, "x", replacement)), nil
}

func sphericalHarmonicNormalization(l, m int) string {
	num := big.NewInt(int64(2*l + 1))
	num.Mul(num, factorialBigInt(l-m))
	den := big.NewInt(4)
	den.Mul(den, factorialBigInt(l+m))
	rat := new(big.Rat).SetFrac(num, den)
	n := rat.Num().String()
	d := rat.Denom().String()
	switch {
	case n == "1" && d == "1":
		return "sqrt(1/pi)"
	case n == "1":
		return "sqrt(1/(" + d + "*pi))"
	case d == "1":
		return "sqrt(" + n + "/pi)"
	default:
		return "sqrt(" + n + "/(" + d + "*pi))"
	}
}

func sphericalHarmonicPhase(m int, phi string) string {
	switch {
	case m == 0:
		return "1"
	case m == 1:
		return "exp(i*" + phi + ")"
	case m == -1:
		return "exp(-i*" + phi + ")"
	case m > 1:
		return "exp(i*" + strconv.Itoa(m) + "*" + phi + ")"
	default:
		return "exp(-i*" + strconv.Itoa(-m) + "*" + phi + ")"
	}
}

func joinSymbolicProduct(factors []string) string {
	kept := make([]string, 0, len(factors))
	for _, factor := range factors {
		factor = strings.TrimSpace(factor)
		if factor == "" || factor == "1" {
			continue
		}
		kept = append(kept, parenthesizeSymbolicFactor(factor))
	}
	if len(kept) == 0 {
		return "1"
	}
	return strings.Join(kept, "*")
}

func parenthesizeSymbolicFactor(factor string) string {
	if strings.HasPrefix(factor, "(") && strings.HasSuffix(factor, ")") {
		return factor
	}
	if strings.ContainsAny(factor, "+- ") || strings.Contains(factor, "*") || strings.Contains(factor, "/") {
		return "(" + factor + ")"
	}
	return factor
}

func parseNonNegativeHalfInteger(expr string) (*big.Rat, *big.Int, error) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, nil, err
	}
	rat, ok := evalNumericRat(parsed)
	if !ok || rat == nil {
		return nil, nil, fmt.Errorf("ell must be an exact non-negative integer or half-integer")
	}
	if rat.Sign() < 0 {
		return nil, nil, fmt.Errorf("ell must be non-negative")
	}
	twice := new(big.Rat).Mul(rat, big.NewRat(2, 1))
	if !twice.IsInt() {
		return nil, nil, fmt.Errorf("ell must be an integer or half-integer")
	}
	return new(big.Rat).Set(rat), new(big.Int).Set(twice.Num()), nil
}

func formatHalfInteger(n int) string {
	if n%2 == 0 {
		return strconv.Itoa(n / 2)
	}
	return strconv.Itoa(n) + "/2"
}

func absSphericalInt(n int) int {
	if n < 0 {
		return -n
	}
	return n
}

type harmonicPolynomialDegree struct {
	polynomial  bool
	homogeneous bool
	zero        bool
	degree      int
}

func harmonicPolynomialDegreeInfo(e ast.Expr, vars map[string]bool) harmonicPolynomialDegree {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		zero := n == nil || n.Value == nil || n.Value.Sign() == 0
		return harmonicPolynomialDegree{polynomial: true, homogeneous: true, zero: zero, degree: 0}
	case *ast.Symbol:
		if n != nil && vars[n.Name] {
			return harmonicPolynomialDegree{polynomial: true, homogeneous: true, degree: 1}
		}
		return harmonicPolynomialDegree{polynomial: true, homogeneous: true, degree: 0}
	case *ast.UnaryExpr:
		if n == nil {
			return harmonicPolynomialDegree{}
		}
		return harmonicPolynomialDegreeInfo(n.Expr, vars)
	case *ast.BinaryExpr:
		if n == nil {
			return harmonicPolynomialDegree{}
		}
		left := harmonicPolynomialDegreeInfo(n.Left, vars)
		right := harmonicPolynomialDegreeInfo(n.Right, vars)
		if !left.polynomial || !right.polynomial {
			return harmonicPolynomialDegree{}
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			if left.zero {
				return right
			}
			if right.zero {
				return left
			}
			return harmonicPolynomialDegree{
				polynomial:  true,
				homogeneous: left.homogeneous && right.homogeneous && left.degree == right.degree,
				degree:      left.degree,
			}
		case ast.BinaryMul:
			return harmonicPolynomialDegree{
				polynomial:  true,
				homogeneous: left.homogeneous && right.homogeneous,
				zero:        left.zero || right.zero,
				degree:      left.degree + right.degree,
			}
		case ast.BinaryDiv:
			return harmonicPolynomialDegree{
				polynomial:  right.homogeneous && right.degree == 0 && !right.zero,
				homogeneous: left.homogeneous,
				zero:        left.zero,
				degree:      left.degree,
			}
		case ast.BinaryPow:
			exp, ok := evalNumericRat(n.Right)
			if !ok || exp == nil || !exp.IsInt() || exp.Sign() < 0 {
				return harmonicPolynomialDegree{}
			}
			pow := exp.Num()
			if !pow.IsInt64() {
				return harmonicPolynomialDegree{}
			}
			powInt := int(pow.Int64())
			if powInt == 0 {
				return harmonicPolynomialDegree{polynomial: true, homogeneous: true, degree: 0}
			}
			return harmonicPolynomialDegree{
				polynomial:  left.polynomial,
				homogeneous: left.homogeneous,
				zero:        left.zero,
				degree:      left.degree * powInt,
			}
		default:
			return harmonicPolynomialDegree{}
		}
	default:
		return harmonicPolynomialDegree{}
	}
}
