package polynomial

import (
	"fmt"
	"strings"
)

// Hypergeometric2F1DataString returns Gauss hypergeometric definition,
// analytic metadata, derivative rule, Euler integral, and differential equation.
func Hypergeometric2F1DataString(aRaw, bRaw, cRaw, zRaw string) (string, error) {
	a, b, c, z := trimHyperToken(aRaw), trimHyperToken(bRaw), trimHyperToken(cRaw), trimHyperToken(zRaw)
	if a == "" || b == "" || c == "" || z == "" {
		return "", fmt.Errorf("hypergeometric_2f1 requires nonempty a, b, c, and z")
	}
	return strings.Join([]string{
		"function = Gauss hypergeometric 2F1",
		fmt.Sprintf("notation = Hypergeometric2F1(%s,%s,%s,%s) = 2F1(%s,%s;%s;%s)", a, b, c, z, a, b, c, z),
		fmt.Sprintf("series = sum_{n>=0} (%s)_n*(%s)_n/((%s)_n*n!)*%s^n", a, b, c, z),
		"series_domain = |z| < 1 unless terminated by a nonpositive-integer upper parameter; principal analytic continuation uses a cut from 1 to +infinity",
		fmt.Sprintf("derivative = d/d%s Hypergeometric2F1(%s,%s,%s,%s) = (%s*%s/%s)*Hypergeometric2F1(%s+1,%s+1,%s+1,%s)", z, a, b, c, z, a, b, c, a, b, c, z),
		fmt.Sprintf("euler_integral = Gamma(%s)/(Gamma(%s)*Gamma(%s-%s))*int_0^1 t^(%s-1)*(1-t)^(%s-%s-1)*(1-%s*t)^(-%s) dt", c, b, c, b, b, c, b, z, a),
		fmt.Sprintf("euler_conditions = Re(%s) > Re(%s) > 0 and |ph(1-%s)| < pi", c, b, z),
		fmt.Sprintf("ode = %s*(1-%s)*w'' + (%s-(%s+%s+1)*%s)*w' - %s*%s*w = 0", z, z, c, a, b, z, a, b),
		"singularities = regular singular points at z=0, z=1, and z=infinity with exponent pairs {0,1-c}, {0,c-a-b}, {a,b}",
		"source = NIST DLMF, Sections 15.2, 15.5.1, 15.6.1, and 15.10.1",
	}, "\n"), nil
}

// HypergeometricPFQDataString returns generalized pFq series metadata.
func HypergeometricPFQDataString(upperRaw, lowerRaw, zRaw string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	z := trimHyperToken(zRaw)
	if z == "" {
		return "", fmt.Errorf("hypergeometric_pfq requires nonempty z")
	}
	p, q := len(upper), len(lower)
	lines := []string{
		fmt.Sprintf("function = generalized hypergeometric _%dF_%d", p, q),
		fmt.Sprintf("notation = HypergeometricPFQ([%s],[%s],%s)", strings.Join(upper, ","), strings.Join(lower, ","), z),
		fmt.Sprintf("series = sum_{n>=0} %s/%s * %s^n/n!", pochhammerProduct(upper, "n"), pochhammerProduct(lower, "n"), z),
		"parameter_condition = no lower parameter is a nonpositive integer unless an explicit limiting interpretation is supplied",
		"termination = if any upper parameter is a nonpositive integer -N, the series terminates and is a polynomial of degree at most N",
		"derivative = d/dz _pF_q(a;b;z) = (prod(a_i)/prod(b_j))*_pF_q(a_i+1; b_j+1; z)",
	}
	lines = append(lines, hypergeometricConvergenceLine(p, q))
	lines = append(lines,
		fmt.Sprintf("ode = [theta*(theta+b_1-1)*...*(theta+b_%d-1) - %s*(theta+a_1)*...*(theta+a_%d)]w = 0, theta=z*d/dz", q, z, p),
		"source = NIST DLMF, Sections 16.2, 16.3.1, and 16.8",
	)
	return strings.Join(lines, "\n"), nil
}

// Hypergeometric2F1TransformString returns named 2F1 transformation formulas.
func Hypergeometric2F1TransformString(kindRaw, aRaw, bRaw, cRaw, zRaw string) (string, error) {
	kind := normalizeHyperKey(kindRaw)
	a, b, c, z := trimHyperToken(aRaw), trimHyperToken(bRaw), trimHyperToken(cRaw), trimHyperToken(zRaw)
	if a == "" || b == "" || c == "" || z == "" {
		return "", fmt.Errorf("hypergeometric_transform requires nonempty kind, a, b, c, and z")
	}
	switch kind {
	case "pfaff_a", "pfaff":
		return strings.Join([]string{
			"transform = Pfaff transformation",
			fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, z),
			fmt.Sprintf("right = (1-%s)^(-%s)*Hypergeometric2F1(%s,%s-%s,%s,%s/(%s-1))", z, a, a, c, b, c, z, z),
			fmt.Sprintf("conditions = principal branch with |ph(1-%s)| < pi", z),
			"source = NIST DLMF 15.8.1",
		}, "\n"), nil
	case "pfaff_b":
		return strings.Join([]string{
			"transform = symmetric Pfaff transformation",
			fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, z),
			fmt.Sprintf("right = (1-%s)^(-%s)*Hypergeometric2F1(%s-%s,%s,%s,%s/(%s-1))", z, b, c, a, b, c, z, z),
			fmt.Sprintf("conditions = principal branch with |ph(1-%s)| < pi", z),
			"source = NIST DLMF 15.8.1",
		}, "\n"), nil
	case "euler":
		return strings.Join([]string{
			"transform = Euler transformation",
			fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, z),
			fmt.Sprintf("right = (1-%s)^(%s-%s-%s)*Hypergeometric2F1(%s-%s,%s-%s,%s,%s)", z, c, a, b, c, a, c, b, c, z),
			fmt.Sprintf("conditions = principal branch with |ph(1-%s)| < pi", z),
			"source = NIST DLMF 15.8.1",
		}, "\n"), nil
	case "connection_infinity", "infinity":
		termA := fmt.Sprintf("(-%s)^(-%s)/(Gamma(%s)*Gamma(%s-%s))*Fbar(%s,%s-%s+1;%s-%s+1;1/%s)", z, a, b, c, a, a, a, c, a, b, z)
		termB := fmt.Sprintf("(-%s)^(-%s)/(Gamma(%s)*Gamma(%s-%s))*Fbar(%s,%s-%s+1;%s-%s+1;1/%s)", z, b, a, c, b, b, b, c, b, a, z)
		return strings.Join([]string{
			"transform = connection formula at infinity for the scaled entire F",
			fmt.Sprintf("formula = sin(pi*(%s-%s))/pi * Fbar(%s,%s;%s;%s) = %s - %s", b, a, a, b, c, z, termA, termB),
			fmt.Sprintf("conditions = principal branch with |ph(-%s)| < pi and noninteger %s-%s unless interpreted by limits", z, b, a),
			"source = NIST DLMF 15.8.2",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported hypergeometric transform %q", kindRaw)
	}
}

// Hypergeometric2F1ReductionString returns source-backed relation metadata.
func Hypergeometric2F1ReductionString(nameRaw string) (string, error) {
	name := normalizeHyperKey(nameRaw)
	switch name {
	case "elementary", "elementary_cases":
		return strings.Join([]string{
			"reductions = elementary principal-branch 2F1 cases",
			"F(1,1;2;z) = -log(1-z)/z",
			"F(1/2,1;3/2;-z^2) = arctan(z)/z",
			"F(1/2,1/2;3/2;z^2) = arcsin(z)/z",
			"F(a,b;b;z) = (1-z)^(-a)",
			"source = NIST DLMF 15.4.1, 15.4.3, 15.4.4, and 15.4.6",
		}, "\n"), nil
	case "orthogonal", "orthogonal_polynomials":
		return strings.Join([]string{
			"reductions = orthogonal-polynomial 2F1 representations",
			"JacobiP(n,alpha,beta,x) = (alpha+1)_n/n! * 2F1(-n,n+alpha+beta+1;alpha+1;(1-x)/2)",
			"GegenbauerC(n,lambda,x) = (2*lambda)_n/n! * 2F1(-n,n+2*lambda;lambda+1/2;(1-x)/2)",
			"LegendreP(n,x) = 2F1(-n,n+1;1;(1-x)/2)",
			"source = NIST DLMF 15.9.1, 15.9.2, and 15.9.7",
		}, "\n"), nil
	case "unity", "gauss_summation":
		return strings.Join([]string{
			"reduction = Gauss summation at z=1",
			"F(a,b;c;1) = Gamma(c)*Gamma(c-a-b)/(Gamma(c-a)*Gamma(c-b))",
			"conditions = Re(c-a-b) > 0 with c not a nonpositive integer",
			"Chu-Vandermonde = F(-n,b;c;1) = (c-b)_n/(c)_n",
			"source = NIST DLMF 15.4.20 and 15.4.24",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported hypergeometric reduction topic %q", nameRaw)
	}
}

// MeijerGDataString returns Meijer G definition, convergence, identities, and ODE.
func MeijerGDataString(mExpr, nExpr, upperRaw, lowerRaw, zRaw string) (string, error) {
	m, err := parseNonNegativeIntArg(mExpr, "Meijer G m")
	if err != nil {
		return "", err
	}
	n, err := parseNonNegativeIntArg(nExpr, "Meijer G n")
	if err != nil {
		return "", err
	}
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	p, q := len(upper), len(lower)
	if n > p || m > q {
		return "", fmt.Errorf("Meijer G requires 0 <= n <= p and 0 <= m <= q")
	}
	z := trimHyperToken(zRaw)
	if z == "" {
		return "", fmt.Errorf("meijer_g_data requires nonempty z")
	}
	return strings.Join([]string{
		fmt.Sprintf("function = Meijer G G_%d,%d^%d,%d", p, q, m, n),
		fmt.Sprintf("notation = MeijerG(%d,%d,[%s],[%s],%s)", m, n, strings.Join(upper, ","), strings.Join(lower, ","), z),
		"definition = Mellin-Barnes integral (1/(2*pi*i))*int_L gamma_kernel(s)*z^s ds",
		fmt.Sprintf("gamma_kernel = prod_{ell=1}^%d Gamma(b_ell-s)*prod_{ell=1}^%d Gamma(1-a_ell+s)/(prod_{ell=%d}^%d Gamma(1-b_(ell+1)+s)*prod_{ell=%d}^%d Gamma(a_(ell+1)-s))", m, n, m, q-1, n, p-1),
		"contour_condition = L separates poles of Gamma(b_ell-s) from poles of Gamma(1-a_ell+s)",
		fmt.Sprintf("ode = [(-1)^(%d-%d-%d)*%s*prod_j(theta-a_j+1) - prod_j(theta-b_j)]w = 0, theta=z*d/dz", p, m, n, z),
		"shift_identity = z^mu*G(z; a; b) = G(z; a+mu; b+mu)",
		"reciprocity_identity = G_pq^mn(z; a; b) = G_qp^nm(1/z; 1-b; 1-a) with the NIST branch/parameter conventions",
		"source = NIST DLMF, Sections 16.17, 16.19.1-16.19.2, and 16.21.1",
	}, "\n"), nil
}

// MeijerGHypergeometricLinkString reports the pFq to Meijer G embedding.
func MeijerGHypergeometricLinkString(upperRaw, lowerRaw, zRaw string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	z := trimHyperToken(zRaw)
	if z == "" {
		return "", fmt.Errorf("meijer_g_hypergeometric_link requires nonempty z")
	}
	return strings.Join([]string{
		"link = generalized hypergeometric function as a Meijer G-function",
		fmt.Sprintf("left = HypergeometricPFQ([%s],[%s],%s)", strings.Join(upper, ","), strings.Join(lower, ","), z),
		fmt.Sprintf("right = (prod Gamma(b_j)/prod Gamma(a_i))*MeijerG(1,%d,[%s],[0,%s],-%s) with upper parameters 1-a_i and lower parameters 0,1-b_j", len(upper), oneMinusList(upper), oneMinusList(lower), z),
		"conditions = principal branches and non-pole parameter assumptions inherited from the Mellin-Barnes representation",
		"source = NIST DLMF 16.18.1",
	}, "\n"), nil
}

func hypergeometricConvergenceLine(p, q int) string {
	switch {
	case p <= q:
		return "convergence = p <= q: entire in z for finite z"
	case p == q+1:
		return "convergence = p = q+1: radius |z| < 1 unless terminated; principal continuation has cut [1,+infinity)"
	default:
		return "convergence = p > q+1: divergent for nonzero z unless terminated or defined by a contour-integral prescription"
	}
}

func pochhammerProduct(params []string, n string) string {
	if len(params) == 0 {
		return "1"
	}
	factors := make([]string, 0, len(params))
	for _, param := range params {
		param = trimHyperToken(param)
		if param != "" {
			factors = append(factors, fmt.Sprintf("(%s)_%s", param, n))
		}
	}
	if len(factors) == 0 {
		return "1"
	}
	return strings.Join(factors, "*")
}

func oneMinusList(params []string) string {
	if len(params) == 0 {
		return ""
	}
	out := make([]string, 0, len(params))
	for _, param := range params {
		param = trimHyperToken(param)
		if param != "" {
			out = append(out, "1-"+param)
		}
	}
	return strings.Join(out, ",")
}

func trimHyperToken(s string) string {
	return strings.Trim(strings.TrimSpace(s), `"'`)
}

func normalizeHyperKey(s string) string {
	s = strings.ToLower(trimHyperToken(s))
	s = strings.ReplaceAll(s, "-", "_")
	return s
}
