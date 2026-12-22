package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// DirichletBetaIntegralString returns Dirichlet's multidimensional beta
// integral on the simplex rho_i >= 0, sum rho_i = 1.
func DirichletBetaIntegralString(params ...string) (string, error) {
	if len(params) < 2 {
		return "", fmt.Errorf("dirichlet_beta_integral requires at least two parameters")
	}
	clean := cleanSelbergArgs(params...)
	if err := validatePositiveRationalParams("Dirichlet beta", clean...); err != nil {
		return "", err
	}
	num := make([]string, 0, len(clean))
	for _, p := range clean {
		num = append(num, "Gamma("+p+")")
	}
	return strings.Join([]string{
		"integral = Dirichlet multidimensional beta integral",
		fmt.Sprintf("simplex_dimension = %d", len(clean)-1),
		"domain = rho_i >= 0 and sum_{i=0}^{n} rho_i = 1",
		"integrand = prod_{i=0}^{n} rho_i^(alpha_i-1)",
		"value = " + strings.Join(num, "*") + "/Gamma(" + strings.Join(clean, " + ") + ")",
		"assumptions = Re(alpha_i) > 0 for every i",
		"source = Andrews-Askey-Roy, Special Functions, Equation 8.4.1",
	}, "\n"), nil
}

// SelbergIntegralString returns Selberg's beta integral S_n(alpha,beta,gamma).
func SelbergIntegralString(nExpr, alpha, beta, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "Selberg dimension")
	if err != nil {
		return "", err
	}
	alpha, beta, gamma = cleanSelbergArg(alpha), cleanSelbergArg(beta), cleanSelbergArg(gamma)
	if err := validateSelbergDomain(n, alpha, beta, gamma); err != nil {
		return "", err
	}
	return strings.Join([]string{
		"integral = Selberg integral S_n(alpha,beta,gamma)",
		fmt.Sprintf("n = %d", n),
		"integrand = prod_i x_i^(alpha-1)*(1-x_i)^(beta-1) * prod_{i<j} |x_i-x_j|^(2*gamma)",
		"domain = 0 <= x_i <= 1 for i=1..n",
		"value = " + selbergProduct(n, alpha, beta, gamma),
		selbergAssumptions(n),
		"finite_field_analog = not evaluated by this continuous-integral command; finite-field and constant-term analogs require separate hypotheses",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 8.1.1",
	}, "\n"), nil
}

// AomotoIntegralString returns Aomoto's extension with prod_{i=1}^k x_i.
func AomotoIntegralString(nExpr, kExpr, alpha, beta, gamma string) (string, error) {
	n, k, alpha, beta, gamma, err := parseAomotoCore(nExpr, kExpr, alpha, beta, gamma)
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		"integral = Aomoto extension of Selberg integral",
		fmt.Sprintf("n = %d", n),
		fmt.Sprintf("k = %d", k),
		"extra_factor = prod_{i=1}^{k} x_i",
		"integrand = extra_factor * Selberg_weight(alpha,beta,gamma)",
		"value = " + aomotoMultiplier(n, k, alpha, beta, gamma) + "*" + selbergProduct(n, alpha, beta, gamma),
		"recurrence = I_k = ((alpha+(n-k)*gamma)/(alpha+beta+(2*n-k-1)*gamma))*I_{k-1}",
		selbergAssumptions(n),
		"source = Andrews-Askey-Roy, Special Functions, Theorems 8.1.2 and 8.2.4",
	}, "\n"), nil
}

// AomotoExtensionString returns the B(j,k,ell) mixed x_i/(1-x_i)
// extension from Theorem 8.3.1.
func AomotoExtensionString(nExpr, jExpr, kExpr, ellExpr, alpha, beta, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return "", err
	}
	j, err := parseNonNegativeIntArg(jExpr, "x-factor count j")
	if err != nil {
		return "", err
	}
	k, err := parseNonNegativeIntArg(kExpr, "one-minus-x factor count k")
	if err != nil {
		return "", err
	}
	ell, err := parseNonNegativeIntArg(ellExpr, "overlap count ell")
	if err != nil {
		return "", err
	}
	if ell > j || ell > k {
		return "", fmt.Errorf("overlap ell must satisfy ell <= j and ell <= k")
	}
	if j+k-ell > n {
		return "", fmt.Errorf("Aomoto extension requires j+k-ell <= n")
	}
	alpha, beta, gamma = cleanSelbergArg(alpha), cleanSelbergArg(beta), cleanSelbergArg(gamma)
	if err := validateSelbergDomain(n, alpha, beta, gamma); err != nil {
		return "", err
	}
	return strings.Join([]string{
		"integral = mixed Aomoto extension B(j,k,ell)",
		fmt.Sprintf("n = %d", n),
		fmt.Sprintf("j = %d", j),
		fmt.Sprintf("k = %d", k),
		fmt.Sprintf("ell = %d", ell),
		"extra_factor = prod_{i=1}^{j} x_i * prod_{i=j+1-ell}^{j+k-ell} (1-x_i)",
		"value = " + aomotoExtensionMultiplier(n, j, k, ell, alpha, beta, gamma) + "*" + selbergProduct(n, alpha, beta, gamma),
		"constraints = ell <= j, ell <= k, and j+k-ell <= n",
		selbergAssumptions(n),
		"source = Andrews-Askey-Roy, Special Functions, Theorem 8.3.1",
	}, "\n"), nil
}

// LaguerreSelbergIntegralString returns the Laguerre/Selberg half-line limit
// with prod_{i=1}^k x_i from Corollary 8.2.2.
func LaguerreSelbergIntegralString(nExpr, kExpr, alpha, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return "", err
	}
	k, err := parseNonNegativeIntArg(kExpr, "extra-factor count k")
	if err != nil {
		return "", err
	}
	if k > n {
		return "", fmt.Errorf("extra-factor count k must satisfy k <= n")
	}
	alpha, gamma = cleanSelbergArg(alpha), cleanSelbergArg(gamma)
	if err := validatePositiveRationalParams("Laguerre-Selberg", alpha); err != nil {
		return "", err
	}
	value := productFactors(laguerreAomotoFactors(n, k, alpha, gamma), "1")
	if base := laguerreSelbergProduct(n, alpha, gamma); value == "1" {
		value = base
	} else {
		value += "*" + base
	}
	return strings.Join([]string{
		"integral = Laguerre-Selberg half-line Aomoto limit",
		fmt.Sprintf("n = %d", n),
		fmt.Sprintf("k = %d", k),
		"domain = 0 <= x_i < inf",
		"integrand = prod_{i=1}^{k} x_i * prod_i x_i^(alpha-1)*exp(-x_i) * prod_{i<j}|x_i-x_j|^(2*gamma)",
		"value = " + value,
		"assumptions = Re(alpha)>0 and gamma in the corresponding Selberg convergence range",
		"source = Andrews-Askey-Roy, Special Functions, Corollary 8.2.2",
	}, "\n"), nil
}

// MehtaDysonIntegralString returns the Gaussian discriminant integral obtained
// as a Selberg limit.
func MehtaDysonIntegralString(nExpr, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return "", err
	}
	gamma = cleanSelbergArg(gamma)
	if err := validateGammaLowerBound(n, gamma); err != nil {
		return "", err
	}
	return strings.Join([]string{
		"integral = Mehta-Dyson Gaussian discriminant integral",
		fmt.Sprintf("n = %d", n),
		"domain = -inf < x_i < inf",
		"integrand = exp(-(1/2)*sum_i x_i^2) * prod_{i<j}|x_i-x_j|^(2*gamma)",
		"value = (2*pi)^(" + fmt.Sprintf("%d/2", n) + ")*" + gammaProductRatio(n, gamma),
		fmt.Sprintf("assumptions = Re(gamma) > -1/%d", n),
		"source = Andrews-Askey-Roy, Special Functions, Corollary 8.2.3",
	}, "\n"), nil
}

// SelbergSimplexIntegralString returns Selberg's simplex beta integral from
// Theorem 8.3.3.
func SelbergSimplexIntegralString(nExpr, kExpr, alpha, beta, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return "", err
	}
	k, err := parseNonNegativeIntArg(kExpr, "extra-factor count k")
	if err != nil {
		return "", err
	}
	if k > n {
		return "", fmt.Errorf("extra-factor count k must satisfy k <= n")
	}
	alpha, beta, gamma = cleanSelbergArg(alpha), cleanSelbergArg(beta), cleanSelbergArg(gamma)
	if err := validatePositiveRationalParams("simplex Selberg", alpha, beta); err != nil {
		return "", err
	}
	den := addSelbergTerms(beta, fmt.Sprintf("%d", k), scaledSelbergTerm(n, alpha), scaledSelbergTerm(n*(n-1), gamma))
	return strings.Join([]string{
		"integral = Selberg simplex beta integral",
		fmt.Sprintf("n = %d", n),
		fmt.Sprintf("k = %d", k),
		"domain = x_i >= 0 and sum_i x_i <= 1",
		"integrand = prod_{i=1}^{k} x_i * prod_i x_i^(alpha-1)*(1-sum_i x_i)^(beta-1) * prod_{i<j}|x_i-x_j|^(2*gamma)",
		"value = Gamma(" + beta + ")/Gamma(" + den + ")*" + selbergSimplexProduct(n, alpha, gamma),
		"assumptions = Re(alpha)>0, Re(beta)>0, and Selberg-type discriminant convergence",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 8.3.3",
	}, "\n"), nil
}

// StieltjesJacobiEquilibriumString returns Stieltjes' Jacobi-zero equilibrium
// theorem and the Selberg-derived maximum value.
func StieltjesJacobiEquilibriumString(nExpr, p, q string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "particle count n")
	if err != nil {
		return "", err
	}
	p, q = cleanSelbergArg(p), cleanSelbergArg(q)
	if err := validatePositiveRationalParams("Stieltjes equilibrium", p, q); err != nil {
		return "", err
	}
	return strings.Join([]string{
		"problem = Stieltjes logarithmic electrostatic equilibrium on (0,1)",
		fmt.Sprintf("n = %d", n),
		"energy = -p*sum_i log(x_i) - q*sum_i log(1-x_i) - sum_{i<j} log|x_i-x_j|",
		"equilibrium_equations = p/x_i - q/(1-x_i) + sum_{j!=i} 1/(x_i-x_j) = 0",
		"equilibrium_points = zeros of JacobiP(n, 2*p-1, 2*q-1, 1-2*x)",
		"max_H_squared = " + stieltjesMaxProduct(n, p, q),
		"jacobi_discriminant = jacobi_discriminant(n, alpha, beta) with alpha=2*p-1 and beta=2*q-1",
		"assumptions = p > 0 and q > 0",
		"source = Andrews-Askey-Roy, Special Functions, Theorems 8.5.1 and 8.5.2",
	}, "\n"), nil
}

// SelbergRecurrenceDataString returns the source recurrence and functional
// equations that Aomoto uses to evaluate Selberg's integral.
func SelbergRecurrenceDataString(nExpr, alpha, beta, gamma string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return "", err
	}
	alpha, beta, gamma = cleanSelbergArg(alpha), cleanSelbergArg(beta), cleanSelbergArg(gamma)
	if err := validateSelbergDomain(n, alpha, beta, gamma); err != nil {
		return "", err
	}
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		factors = append(factors, "("+linearSelbergTerm(alpha, n-j, gamma)+")/("+linearSelbergTerm(alpha+" + "+beta, 2*n-j-1, gamma)+")")
	}
	betaFactors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		betaFactors = append(betaFactors, "("+linearSelbergTerm(beta, n-j, gamma)+")/("+linearSelbergTerm(alpha+" + "+beta, 2*n-j-1, gamma)+")")
	}
	return strings.Join([]string{
		"recurrence_family = Aomoto-Selberg functional equations",
		fmt.Sprintf("n = %d", n),
		"I_k_recurrence = I_k = ((alpha+(n-k)*gamma)/(alpha+beta+(2*n-k-1)*gamma))*I_{k-1}",
		"S_n(alpha+1,beta,gamma) = " + productFactors(factors, "1") + "*S_n(alpha,beta,gamma)",
		"S_n(alpha,beta+1,gamma) = " + productFactors(betaFactors, "1") + "*S_n(alpha,beta,gamma)",
		"laguerre_limit = S_n(alpha,beta,gamma) -> G_n(alpha,gamma) under beta-to-infinity scaling",
		"finite_field_analog = deliberately not evaluated here; Anderson's finite-field analog has separate character-sum hypotheses",
		selbergAssumptions(n),
		"source = Andrews-Askey-Roy, Special Functions, Equations 8.2.4-8.2.7",
	}, "\n"), nil
}

// SelbergAndersonProofDataString reports Anderson's Dirichlet-integral route
// to the continuous Selberg formula without claiming finite-field evaluation.
func SelbergAndersonProofDataString() string {
	return strings.Join([]string{
		"proof_template = Anderson continuous proof of Selberg's integral",
		"basis = Dirichlet multidimensional beta integral",
		"dirichlet_integral = dirichlet_beta_integral(alpha0, alpha1, ...)",
		"method = compute an auxiliary multidimensional integral in two ways and compare the resulting gamma products",
		"continuous_scope = Selberg S_n(alpha,beta,gamma) under Theorem 8.1.1 convergence assumptions",
		"finite_field_analog = not implemented by this command; it requires separate finite-field character sums and is intentionally separated from the continuous gamma-product formulas",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 8 introduction and Section 8.4",
	}, "\n")
}

// Discriminants of the classical orthogonal polynomials (Ferratica-2693f, ibo18).
//
// Andrews-Askey-Roy Theorems 8.5.3-8.5.5 state "the discriminant of P_n, L_n, H_n". For Jacobi and
// Laguerre the printed products are the discriminants of the MONIC polynomials: for L_2 the product
// is 8 = disc(x^2-4x+2), while L_2 = (x^2-4x+2)/2 has discriminant 2. The Hermite factor
// 2^(-2n(n-1)) printed there agrees with no normalization (n = 2 gives 1/4; H_2 = 4x^2-2 has 32 and
// x^2-1/2 has 2), so it is NOT followed (CLAUDE.md section 7): the monic value is
// 2^(-n(n-1)/2)*prod j^j. The code gives the monic value and, by disc(c*p) = c^(2n-2)*disc(p),
// that of the polynomial itself, with the leading coefficients
//
//	P_n^(alpha,beta): Gamma(alpha+beta+2n+1)/(2^n*n!*Gamma(alpha+beta+n+1)),
//	L_n^alpha: (-1)^n/n!,  H_n: 2^n  (the source's polynomials: Definition 2.5.1, (6.2.1), (6.1.3)).

// monicAndStandardDiscriminant are the two value fields: scale is the leading coefficient to the
// power 2n-2.
func monicAndStandardDiscriminant(monic, scale string) []string {
	return []string{
		"value = " + productFactors([]string{scale, monic}, "1"),
		"monic_value = " + monic,
		"normalization_note = value is for the polynomial named above; monic_value is for the polynomial divided by its leading coefficient",
	}
}

func discriminantScale(leading string, n int) string {
	if n == 1 {
		return "1"
	}
	return fmt.Sprintf("(%s)^(%d)", leading, 2*n-2)
}

// jacobiLeadingCoefficient is prod_{j=1..n} (alpha+beta+n+j)/(2j).
func jacobiLeadingCoefficient(n int, alpha, beta string) string {
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		factors = append(factors, fmt.Sprintf("(%s)/%d", addSelbergTerms(alpha, beta, fmt.Sprint(n+j)), 2*j))
	}
	return strings.Join(factors, "*")
}

// JacobiDiscriminantString returns the discriminant of P_n^(alpha,beta)(x) and of its monic multiple.
func JacobiDiscriminantString(nExpr, alpha, beta string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "degree n")
	if err != nil {
		return "", err
	}
	alpha, beta = cleanSelbergArg(alpha), cleanSelbergArg(beta)
	factors := make([]string, 0, n+1)
	factors = append(factors, fmt.Sprintf("2^(%d)", n*(n-1)))
	for j := 1; j <= n; j++ {
		jText := fmt.Sprintf("%d", j)
		alphaTerm := addSelbergTerms(alpha, jText)
		betaTerm := addSelbergTerms(beta, jText)
		denTerm := addSelbergTerms(alpha, beta, fmt.Sprintf("%d", n+j))
		factors = append(factors, "(("+jText+")^("+jText+")*("+alphaTerm+")^("+fmt.Sprintf("%d", j-1)+")*("+betaTerm+")^("+fmt.Sprintf("%d", j-1)+"))/(("+denTerm+")^("+fmt.Sprintf("%d", n+j-2)+"))")
	}
	lines := []string{
		"discriminant = Jacobi polynomial discriminant",
		fmt.Sprintf("n = %d", n),
		"polynomial = P_n^(alpha,beta)(x) in the Andrews-Askey-Roy/Szego normalization",
	}
	lines = append(lines, monicAndStandardDiscriminant(productFactors(factors, "1"), discriminantScale(jacobiLeadingCoefficient(n, alpha, beta), n))...)
	return strings.Join(append(lines, "source = Andrews-Askey-Roy, Special Functions, Theorem 8.5.3 (monic form)"), "\n"), nil
}

// LaguerreDiscriminantString returns the Laguerre discriminant corollary from
// the Stieltjes/Selberg limiting argument.
func LaguerreDiscriminantString(nExpr, alpha string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "degree n")
	if err != nil {
		return "", err
	}
	alpha = cleanSelbergArg(alpha)
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		jText := fmt.Sprintf("%d", j)
		alphaTerm := addSelbergTerms(alpha, jText)
		factors = append(factors, "("+jText+")^("+jText+")*("+alphaTerm+")^("+fmt.Sprintf("%d", j-1)+")")
	}
	lines := []string{
		"discriminant = Laguerre polynomial discriminant",
		fmt.Sprintf("n = %d", n),
		"polynomial = L_n^alpha(x), with leading coefficient (-1)^n/n!",
	}
	lines = append(lines, monicAndStandardDiscriminant(productFactors(factors, "1"), discriminantScale("1/"+new(big.Int).MulRange(1, int64(n)).String(), n))...)
	return strings.Join(append(lines, "source = Andrews-Askey-Roy, Special Functions, Theorem 8.5.4 (monic form)"), "\n"), nil
}

// HermiteDiscriminantString returns the Hermite discriminant corollary from
// the Gaussian Selberg limit.
func HermiteDiscriminantString(nExpr string) (string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "degree n")
	if err != nil {
		return "", err
	}
	factors := make([]string, 0, n+1)
	factors = append(factors, fmt.Sprintf("1/(2^(%d))", n*(n-1)/2))
	for j := 1; j <= n; j++ {
		jText := fmt.Sprintf("%d", j)
		factors = append(factors, "("+jText+")^("+jText+")")
	}
	lines := []string{
		"discriminant = Hermite polynomial discriminant",
		fmt.Sprintf("n = %d", n),
		"polynomial = H_n(x), with leading coefficient 2^n",
	}
	lines = append(lines, monicAndStandardDiscriminant(productFactors(factors, "1"), discriminantScale(fmt.Sprintf("2^%d", n), n))...)
	return strings.Join(append(lines, "source = Andrews-Askey-Roy, Special Functions, Theorem 8.5.5, with its power of 2 corrected"), "\n"), nil
}

func parsePositiveSelbergInt(expr, what string) (int, error) {
	n, err := parseNonNegativeIntArg(expr, what)
	if err != nil {
		return 0, err
	}
	if n <= 0 {
		return 0, fmt.Errorf("%s must be positive", what)
	}
	return n, nil
}

func parseAomotoCore(nExpr, kExpr, alpha, beta, gamma string) (int, int, string, string, string, error) {
	n, err := parsePositiveSelbergInt(nExpr, "dimension n")
	if err != nil {
		return 0, 0, "", "", "", err
	}
	k, err := parseNonNegativeIntArg(kExpr, "extra-factor count k")
	if err != nil {
		return 0, 0, "", "", "", err
	}
	if k > n {
		return 0, 0, "", "", "", fmt.Errorf("extra-factor count k must satisfy k <= n")
	}
	alpha, beta, gamma = cleanSelbergArg(alpha), cleanSelbergArg(beta), cleanSelbergArg(gamma)
	if err := validateSelbergDomain(n, alpha, beta, gamma); err != nil {
		return 0, 0, "", "", "", err
	}
	return n, k, alpha, beta, gamma, nil
}

func cleanSelbergArgs(args ...string) []string {
	out := make([]string, len(args))
	for i, arg := range args {
		out[i] = cleanSelbergArg(arg)
	}
	return out
}

func cleanSelbergArg(arg string) string {
	arg = strings.TrimSpace(arg)
	if arg == "" {
		return "0"
	}
	return arg
}

func selbergProduct(n int, alpha, beta, gamma string) string {
	if n == 1 {
		return "Gamma(" + alpha + ")*Gamma(" + beta + ")/Gamma(" + addSelbergTerms(alpha, beta) + ")"
	}
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		num := "Gamma(" + linearSelbergTerm(alpha, j-1, gamma) + ")*Gamma(" + linearSelbergTerm(beta, j-1, gamma) + ")*Gamma(" + linearSelbergTerm("1", j, gamma) + ")"
		den := "Gamma(" + linearSelbergTerm(alpha+" + "+beta, n+j-2, gamma) + ")*Gamma(" + linearSelbergTerm("1", 1, gamma) + ")"
		factors = append(factors, "("+num+")/("+den+")")
	}
	return productFactors(factors, "1")
}

func aomotoMultiplier(n, k int, alpha, beta, gamma string) string {
	factors := make([]string, 0, k)
	for j := 1; j <= k; j++ {
		factors = append(factors, "("+linearSelbergTerm(alpha, n-j, gamma)+")/("+linearSelbergTerm(alpha+" + "+beta, 2*n-j-1, gamma)+")")
	}
	return productFactors(factors, "1")
}

func aomotoExtensionMultiplier(n, j, k, ell int, alpha, beta, gamma string) string {
	factors := make([]string, 0, ell+j+k+j+k)
	for i := 1; i <= ell; i++ {
		factors = append(factors, "("+linearSelbergTerm(alpha+" + "+beta, n-i-1, gamma)+")/("+linearSelbergTerm(alpha+" + "+beta+" + 1", 2*n-i-1, gamma)+")")
	}
	for i := 1; i <= j; i++ {
		factors = append(factors, "("+linearSelbergTerm(alpha, n-i, gamma)+")")
	}
	for i := 1; i <= k; i++ {
		factors = append(factors, "("+linearSelbergTerm(beta, n-i, gamma)+")")
	}
	for i := 1; i <= j+k; i++ {
		factors = append(factors, "1/("+linearSelbergTerm(alpha+" + "+beta, 2*n-i-1, gamma)+")")
	}
	return productFactors(factors, "1")
}

func laguerreAomotoFactors(n, k int, alpha, gamma string) []string {
	factors := make([]string, 0, k)
	for j := 1; j <= k; j++ {
		factors = append(factors, "("+linearSelbergTerm(alpha, n-j, gamma)+")")
	}
	return factors
}

func laguerreSelbergProduct(n int, alpha, gamma string) string {
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		factors = append(factors, "(Gamma("+linearSelbergTerm(alpha, j-1, gamma)+")*Gamma("+linearSelbergTerm("1", j, gamma)+"))/Gamma("+linearSelbergTerm("1", 1, gamma)+")")
	}
	return productFactors(factors, "1")
}

func gammaProductRatio(n int, gamma string) string {
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		factors = append(factors, "Gamma("+linearSelbergTerm("1", j, gamma)+")/Gamma("+linearSelbergTerm("1", 1, gamma)+")")
	}
	return productFactors(factors, "1")
}

func selbergSimplexProduct(n int, alpha, gamma string) string {
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		factors = append(factors, "(Gamma("+linearSelbergTerm(alpha, n-j, gamma)+")*Gamma("+linearSelbergTerm("1", j, gamma)+"))/Gamma("+linearSelbergTerm("1", 1, gamma)+")")
	}
	return productFactors(factors, "1")
}

func stieltjesMaxProduct(n int, p, q string) string {
	factors := make([]string, 0, n)
	for j := 1; j <= n; j++ {
		jText := fmt.Sprintf("%d", j)
		pTerm := addSelbergTerms(scaledSelbergTerm(2, p), fmt.Sprintf("%d", j-1))
		qTerm := addSelbergTerms(scaledSelbergTerm(2, q), fmt.Sprintf("%d", j-1))
		denTerm := addSelbergTerms(scaledSelbergTerm(2, p), scaledSelbergTerm(2, q), fmt.Sprintf("%d", n+j-2))
		factors = append(factors, "(("+pTerm+")^("+pTerm+")*("+qTerm+")^("+qTerm+")*("+jText+")^("+jText+"))/(("+denTerm+")^("+denTerm+"))")
	}
	return productFactors(factors, "1")
}

func linearSelbergTerm(base string, coeff int, gamma string) string {
	base = cleanSelbergArg(base)
	gamma = cleanSelbergArg(gamma)
	if coeff == 0 {
		return base
	}
	gammaTerm := gamma
	if coeff != 1 {
		gammaTerm = fmt.Sprintf("%d*%s", coeff, parenthesizeSelbergFactor(gamma))
	}
	if base == "" || base == "0" {
		return gammaTerm
	}
	return base + " + " + gammaTerm
}

func scaledSelbergTerm(coeff int, expr string) string {
	expr = cleanSelbergArg(expr)
	if coeff == 0 || expr == "0" {
		return "0"
	}
	if coeff == 1 {
		return expr
	}
	return fmt.Sprintf("%d*%s", coeff, parenthesizeSelbergFactor(expr))
}

func addSelbergTerms(terms ...string) string {
	kept := make([]string, 0, len(terms))
	for _, term := range terms {
		term = cleanSelbergArg(term)
		if term == "" || term == "0" {
			continue
		}
		kept = append(kept, term)
	}
	if len(kept) == 0 {
		return "0"
	}
	return strings.Join(kept, " + ")
}

func parenthesizeSelbergFactor(expr string) string {
	expr = cleanSelbergArg(expr)
	if strings.ContainsAny(expr, "+- ") {
		return "(" + expr + ")"
	}
	return expr
}

func productFactors(factors []string, one string) string {
	kept := make([]string, 0, len(factors))
	for _, factor := range factors {
		factor = strings.TrimSpace(factor)
		if factor != "" && factor != "1" {
			kept = append(kept, factor)
		}
	}
	if len(kept) == 0 {
		return one
	}
	return strings.Join(kept, "*")
}

func validateSelbergDomain(n int, alpha, beta, gamma string) error {
	if err := validatePositiveRationalParams("Selberg", alpha, beta); err != nil {
		return err
	}
	if n <= 1 {
		return nil
	}
	a, okA := numericRatFromString(alpha)
	b, okB := numericRatFromString(beta)
	g, okG := numericRatFromString(gamma)
	if !okA || !okB || !okG {
		return nil
	}
	min := big.NewRat(1, int64(n))
	aBound := new(big.Rat).Quo(a, big.NewRat(int64(n-1), 1))
	bBound := new(big.Rat).Quo(b, big.NewRat(int64(n-1), 1))
	if aBound.Cmp(min) < 0 {
		min = aBound
	}
	if bBound.Cmp(min) < 0 {
		min = bBound
	}
	lower := new(big.Rat).Neg(min)
	if g.Cmp(lower) <= 0 {
		return fmt.Errorf("Selberg convergence requires gamma > %s for these real parameters", lower.RatString())
	}
	return nil
}

func validatePositiveRationalParams(context string, params ...string) error {
	allNumeric := true
	rats := make([]*big.Rat, 0, len(params))
	for _, param := range params {
		r, ok := numericRatFromString(param)
		if !ok {
			allNumeric = false
			break
		}
		rats = append(rats, r)
	}
	if !allNumeric {
		return nil
	}
	for i, r := range rats {
		if r.Sign() <= 0 {
			return fmt.Errorf("%s parameter %d must have positive real part", context, i+1)
		}
	}
	return nil
}

func validateGammaLowerBound(n int, gamma string) error {
	g, ok := numericRatFromString(gamma)
	if !ok {
		return nil
	}
	lower := big.NewRat(-1, int64(n))
	if g.Cmp(lower) <= 0 {
		return fmt.Errorf("convergence requires gamma > %s", lower.RatString())
	}
	return nil
}

func numericRatFromString(expr string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, false
	}
	r, ok := evalNumericRat(parsed)
	if !ok || r == nil {
		return nil, false
	}
	return new(big.Rat).Set(r), true
}

func selbergAssumptions(n int) string {
	if n <= 1 {
		return "assumptions = Re(alpha)>0, Re(beta)>0"
	}
	return fmt.Sprintf("assumptions = Re(alpha)>0, Re(beta)>0, Re(gamma)>-min(1/%d, Re(alpha)/%d, Re(beta)/%d)", n, n-1, n-1)
}
