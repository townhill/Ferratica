package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// QPochhammerString returns the finite or infinite q-Pochhammer product
// (a;q)_n = prod_{r=0}^{n-1}(1-a*q^r). It is intentionally symbolic.
func QPochhammerString(a, q, nExpr string) (string, error) {
	a = trimQSeriesToken(a)
	q = trimQSeriesToken(q)
	nExpr = strings.ToLower(trimQSeriesToken(nExpr))
	if a == "" || q == "" || nExpr == "" {
		return "", fmt.Errorf("q_pochhammer requires nonempty a, q, and n")
	}
	if isQSeriesInfinity(nExpr) {
		return strings.Join([]string{
			fmt.Sprintf("symbol = (%s;%s)_infty", a, q),
			fmt.Sprintf("product = prod_{r>=0} (1-%s*%s^r)", a, q),
			"convergence = analytic product convention requires |q| < 1",
			"source = Andrews-Askey-Roy, Special Functions, Chapter 10",
		}, "\n"), nil
	}
	n, err := parseNonNegativeIntArg(nExpr, "q-Pochhammer length")
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		fmt.Sprintf("symbol = (%s;%s)_%d", a, q, n),
		"product = " + qSeriesPochhammerProduct(a, q, n),
		"source = Andrews-Askey-Roy, Special Functions, Equation 10.0.6",
	}, "\n"), nil
}

// QBinomialString returns the Gaussian binomial coefficient together with its
// exact polynomial expansion for moderate integer inputs.
func QBinomialString(nExpr, kExpr string) (string, error) {
	n, err := parseNonNegativeIntArg(nExpr, "q-binomial n")
	if err != nil {
		return "", err
	}
	k, err := parseNonNegativeIntArg(kExpr, "q-binomial k")
	if err != nil {
		return "", err
	}
	if k > n {
		return strings.Join([]string{
			fmt.Sprintf("q_binomial(%d,%d) = 0", n, k),
			"reason = k > n",
		}, "\n"), nil
	}
	coeffs := qBinomialCoeffs(n, k)
	return strings.Join([]string{
		fmt.Sprintf("symbol = [ %d choose %d ]_q", n, k),
		fmt.Sprintf("formula = (q;q)_%d/((q;q)_%d*(q;q)_%d)", n, k, n-k),
		"polynomial = " + qSeriesPolynomialString(coeffs, "q"),
		"recurrence = [n+1 choose k]_q = q^k*[n choose k]_q + [n choose k-1]_q",
		"source = Andrews-Askey-Roy, Special Functions, Equations 10.0.2-10.0.5",
	}, "\n"), nil
}

// QBinomialTheoremString emits the finite q-binomial theorem.
func QBinomialTheoremString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntArg(nExpr, "q-binomial theorem n")
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		fmt.Sprintf("identity = finite q-binomial theorem for n = %d", n),
		fmt.Sprintf("product = prod_{r=0}^{%d} (x+q^r*y)", n-1),
		fmt.Sprintf("sum = sum_{k=0}^{%d} [ %d choose k ]_q*q^(k*(k-1)/2)*x^(%d-k)*y^k", n, n, n),
		"noncommutative_form = if y*x=q*x*y, then (x+y)^n=sum_k [n choose k]_q*x^(n-k)*y^k",
		"source = Andrews-Askey-Roy, Special Functions, Equations 10.0.2 and 10.0.10",
	}, "\n"), nil
}

// QBinomialTheoremVerifyString verifies the finite commutative q-binomial
// theorem by multiplying prod_r (x+q^r y) and comparing exact q-coefficients.
func QBinomialTheoremVerifyString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntArg(nExpr, "q-binomial theorem n")
	if err != nil {
		return "", err
	}
	product := qBinomialTheoremProductCoeffs(n)
	mismatch := -1
	rows := make([]string, 0, n+1)
	for k := 0; k <= n; k++ {
		expected := shiftBigIntPoly(qBinomialCoeffs(n, k), k*(k-1)/2)
		if !equalBigIntPolys(product[k], expected) && mismatch < 0 {
			mismatch = k
		}
		rows = append(rows, fmt.Sprintf("k=%d product=%s expected=%s", k, qSeriesPolynomialString(product[k], "q"), qSeriesPolynomialString(expected, "q")))
	}
	lines := []string{
		fmt.Sprintf("identity = finite q-binomial theorem for n = %d", n),
		fmt.Sprintf("verified = %t", mismatch < 0),
		"method = exact coefficient comparison in Z[q] after multiplying prod_{r=0}^{n-1}(x+q^r*y)",
		"coefficient_rows:",
		indentLines(strings.Join(rows, "\n")),
	}
	if mismatch >= 0 {
		lines = append(lines, fmt.Sprintf("first_mismatch = coefficient of x^%d*y^%d", n-mismatch, mismatch))
	}
	lines = append(lines, "source = Andrews-Askey-Roy, Special Functions, Equations 10.0.2 and 10.0.10")
	return strings.Join(lines, "\n"), nil
}

// JacksonQIntegralString returns source-backed Jackson q-integral formulas.
func JacksonQIntegralString(kind string, args ...string) (string, error) {
	kind = normalizeQSeriesKey(kind)
	switch kind {
	case "finite", "0_to_a", "zero_to_a":
		f, a, q := "f", "a", "q"
		if len(args) != 0 && len(args) != 3 {
			return "", fmt.Errorf("usage: jackson_q_integral(finite[, f, a, q])")
		}
		if len(args) == 3 {
			f, a, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1]), trimQSeriesToken(args[2])
		}
		return strings.Join([]string{
			"identity = Jackson q-integral on [0,a]",
			fmt.Sprintf("integral = int_0^%s %s(x) d_%s x", a, f, q),
			fmt.Sprintf("sum = (1-%s)*%s*sum_{n>=0} %s(%s*%s^n)*%s^n", q, a, f, a, q, q),
			"conditions = standard analytic form assumes |q| < 1 and convergence of the displayed series",
			"source = Andrews-Askey-Roy, Special Functions, Section 10.5",
		}, "\n"), nil
	case "halfline", "0_to_inf", "zero_to_infinity":
		f, q := "f", "q"
		if len(args) != 0 && len(args) != 2 {
			return "", fmt.Errorf("usage: jackson_q_integral(halfline[, f, q])")
		}
		if len(args) == 2 {
			f, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1])
		}
		return strings.Join([]string{
			"identity = Jackson q-integral on [0,infinity)",
			fmt.Sprintf("integral = int_0^infty %s(x) d_%s x", f, q),
			fmt.Sprintf("sum = (1-%s)*sum_{n=-infty}^{infty} %s(%s^n)*%s^n", q, f, q, q),
			"conditions = standard analytic form assumes 0 < q < 1 and bilateral convergence",
			"source = Andrews-Askey-Roy, Special Functions, Section 10.5",
		}, "\n"), nil
	case "monomial", "power":
		alpha, a, q := "alpha", "a", "q"
		if len(args) != 0 && len(args) != 3 {
			return "", fmt.Errorf("usage: jackson_q_integral(monomial[, alpha, a, q])")
		}
		if len(args) == 3 {
			alpha, a, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1]), trimQSeriesToken(args[2])
		}
		return strings.Join([]string{
			"identity = Jackson q-integral of a monomial",
			fmt.Sprintf("integral = int_0^%s x^(%s) d_%s x", a, alpha, q),
			fmt.Sprintf("value = %s^(%s+1)*(1-%s)/(1-%s^(%s+1))", a, alpha, q, q, alpha),
			"conditions = |q| < 1 and no pole from q^(alpha+1)=1; analytic convergence needs Re(alpha) > -1 in the real q setting",
			"source = Andrews-Askey-Roy, Special Functions, Section 10.5",
		}, "\n"), nil
	case "beta_kernel", "q_beta":
		alpha, beta, q := "alpha", "beta", "q"
		if len(args) != 0 && len(args) != 3 {
			return "", fmt.Errorf("usage: jackson_q_integral(q_beta[, alpha, beta, q])")
		}
		if len(args) == 3 {
			alpha, beta, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1]), trimQSeriesToken(args[2])
		}
		return QBetaString(alpha, beta, q)
	default:
		return "", fmt.Errorf("unsupported Jackson q-integral kind %q", kind)
	}
}

// QGammaString returns the q-gamma function definition and recurrence.
func QGammaString(x, q string) (string, error) {
	x = trimQSeriesToken(x)
	q = trimQSeriesToken(q)
	if x == "" || q == "" {
		return "", fmt.Errorf("q_gamma requires nonempty x and q")
	}
	return strings.Join([]string{
		"function = q-gamma",
		fmt.Sprintf("Gamma_%s(%s) = ((%s;%s)_infty/(%s^%s;%s)_infty)*(1-%s)^(1-%s)", q, x, q, q, q, x, q, q, x),
		fmt.Sprintf("recurrence = Gamma_%s(%s+1) = (1-%s^%s)/(1-%s)*Gamma_%s(%s)", q, x, q, x, q, q, x),
		fmt.Sprintf("normalization = Gamma_%s(1) = 1", q),
		"limit = Gamma_q(x) -> Gamma(x) as q -> 1^- under the standard real-q limit",
		"conditions = analytic product convention requires |q| < 1; poles occur where (q^x;q)_infty vanishes",
		"source = Andrews-Askey-Roy, Special Functions, Equation 10.5.1",
	}, "\n"), nil
}

// QBetaString returns the q-beta integral and q-gamma quotient.
func QBetaString(alpha, beta, q string) (string, error) {
	alpha = trimQSeriesToken(alpha)
	beta = trimQSeriesToken(beta)
	q = trimQSeriesToken(q)
	if alpha == "" || beta == "" || q == "" {
		return "", fmt.Errorf("q_beta requires nonempty alpha, beta, and q")
	}
	return strings.Join([]string{
		"function = q-beta",
		fmt.Sprintf("B_%s(%s,%s) = int_0^1 x^(%s-1)*(%s*x;%s)_infty/(%s^%s*x;%s)_infty d_%s x", q, alpha, beta, alpha, q, q, q, beta, q, q),
		fmt.Sprintf("value = Gamma_%s(%s)*Gamma_%s(%s)/Gamma_%s(%s+%s)", q, alpha, q, beta, q, alpha, beta),
		"conditions = 0 < q < 1 with the usual real-part convergence assumptions on alpha and beta; symbolic parameters are reported conditionally",
		"source = Andrews-Askey-Roy, Special Functions, Equation 10.5.2",
	}, "\n"), nil
}

// Ramanujan1Psi1String returns Ramanujan's bilateral 1psi1 summation.
func Ramanujan1Psi1String(a, b, q, x string) (string, error) {
	a = trimQSeriesToken(a)
	b = trimQSeriesToken(b)
	q = trimQSeriesToken(q)
	x = trimQSeriesToken(x)
	if a == "" || b == "" || q == "" || x == "" {
		return "", fmt.Errorf("ramanujan_1psi1 requires nonempty a, b, q, and x")
	}
	return strings.Join([]string{
		"identity = Ramanujan bilateral 1psi1 summation",
		fmt.Sprintf("series = sum_{n=-infty}^{infty} (%s;%s)_n/(%s;%s)_n * %s^n", a, q, b, q, x),
		fmt.Sprintf("product = (%s*%s;%s)_infty*(%s/(%s*%s);%s)_infty*(%s;%s)_infty*(%s/%s;%s)_infty/((%s;%s)_infty*(%s/(%s*%s);%s)_infty*(%s;%s)_infty*(%s/%s;%s)_infty)", a, x, q, q, a, x, q, q, q, b, a, q, x, q, b, a, x, q, b, q, q, a, q),
		fmt.Sprintf("conditions = |%s| < 1 and |%s/%s| < |%s| < 1; denominator q-shifted factorials must not vanish", q, b, a, x),
		"source = Andrews-Askey-Roy, Special Functions, Section 10.4",
	}, "\n"), nil
}

// BasicHypergeometricString returns the source-backed generic _r phi_s data.
func BasicHypergeometricString(upperRaw, lowerRaw, q, z string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	q = trimQSeriesToken(q)
	z = trimQSeriesToken(z)
	if q == "" || z == "" {
		return "", fmt.Errorf("basic_hypergeometric requires nonempty q and z")
	}
	r, s := len(upper), len(lower)
	label := fmt.Sprintf("%dphi%d", r, s)
	upperProd := qShiftedFactorProduct(upper, q, "n")
	lowerFactors := append([]string{"q"}, lower...)
	lowerProd := qShiftedFactorProduct(lowerFactors, q, "n")
	lines := []string{
		fmt.Sprintf("function = _%d phi_%d", r, s),
		fmt.Sprintf("notation = %s(%s; %s; %s, %s)", label, strings.Join(upper, ","), strings.Join(lower, ","), q, z),
		fmt.Sprintf("series = sum_{n>=0} %s/%s * ((-1)^n*%s^(n*(n-1)/2))^(1+%d-%d) * %s^n", upperProd, lowerProd, q, s, r, z),
		"termination = if some upper parameter equals q^(-N), the series terminates at n=N",
	}
	if r <= s {
		lines = append(lines, "convergence = for |q| < 1 this is entire in z in the nonterminating case")
	} else if r == s+1 {
		lines = append(lines, "convergence = for |q| < 1 the nonterminating series has radius |z| < 1")
	} else {
		lines = append(lines, "convergence = nonterminating series is generally divergent unless additional balancing/termination applies")
	}
	if r == 2 && s == 1 {
		a, b, c := upper[0], upper[1], lower[0]
		lines = append(lines,
			"heine_transform = 2phi1(a,b;c;q,z) = (b*z;q)_infty/(z;q)_infty * 2phi1(c/b,b;c;q,a*z)",
			fmt.Sprintf("heine_instance = 2phi1(%s,%s;%s;%s,%s) = (%s*%s;%s)_infty/(%s;%s)_infty * 2phi1(%s/%s,%s;%s;%s,%s*%s)", a, b, c, q, z, b, z, q, z, q, c, b, b, c, q, a, z),
		)
	}
	lines = append(lines, "source = Andrews-Askey-Roy, Special Functions, Section 10.10")
	return strings.Join(lines, "\n"), nil
}

// QDerivativeString returns exact symbolic q-derivative identities.
func QDerivativeString(kind string, args ...string) (string, error) {
	kind = normalizeQSeriesKey(kind)
	if kind == "" {
		kind = "definition"
	}
	f, z, q := "f", "z", "q"
	if len(args) != 0 && len(args) != 3 {
		return "", fmt.Errorf("usage: q_derivative(kind[, f, z, q])")
	}
	if len(args) == 3 {
		f, z, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1]), trimQSeriesToken(args[2])
	}
	switch kind {
	case "definition", "first", "dq":
		return strings.Join([]string{
			"identity = first q-derivative",
			fmt.Sprintf("D_%s %s(%s) = (%s(%s)-%s(%s*%s))/((1-%s)*%s), %s != 0", q, f, z, f, z, f, q, z, q, z, z),
			fmt.Sprintf("origin_value = D_%s %s(0) = ordinary_derivative(%s)(0)", q, f, f),
			fmt.Sprintf("monomial = D_%s %s^n = (1-%s^n)/(1-%s)*%s^(n-1)", q, z, q, q, z),
			"limit = D_q f(z) -> d/dz f(z) as q -> 1",
			"source = NIST DLMF 17.2.41",
		}, "\n"), nil
	case "nth", "higher":
		return strings.Join([]string{
			"identity = nth q-derivative",
			fmt.Sprintf("D_%s^n %s(%s) = %s^(-n)*(1-%s)^(-n)*sum_{j=0}^n %s^(-n*j+j*(j+1)/2)*(-1)^j*[n choose j]_%s*%s(%s*%s^j)", q, f, z, z, q, q, q, f, z, q),
			fmt.Sprintf("origin_value = D_%s^n %s(0) = ordinary_derivative^n(%s)(0)*(%s;%s)_n/(n!*(1-%s)^n)", q, f, f, q, q, q),
			"source = NIST DLMF 17.2.42",
		}, "\n"), nil
	case "product":
		return strings.Join([]string{
			"identity = q-product rule",
			fmt.Sprintf("D_%s(%s(%s)*g(%s)) = g(%s)*D_%s %s(%s) + %s(%s*%s)*D_%s g(%s)", q, f, z, z, z, q, f, z, f, q, z, q, z),
			"source = NIST DLMF 17.2.43",
		}, "\n"), nil
	case "leibniz":
		return strings.Join([]string{
			"identity = q-Leibniz rule",
			fmt.Sprintf("D_%s^n(%s(%s)*g(%s)) = sum_{j=0}^n [n choose j]_%s*(D_%s^(n-j) %s)(%s*%s^j)*(D_%s^j g)(%s)", q, f, z, z, q, q, f, z, q, q, z),
			"source = NIST DLMF 17.2.44",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported q-derivative kind %q", kind)
	}
}

// QElementaryFunctionString returns q-elementary definitions and q-derivative
// identities from the NIST q-special-function chapter.
func QElementaryFunctionString(name string, args ...string) (string, error) {
	rawName := trimQSeriesToken(name)
	key := normalizeQSeriesKey(rawName)
	switch rawName {
	case "E_q":
		key = "big_e_q"
	case "Sin_q":
		key = "sin_q_big"
	case "Cos_q":
		key = "cos_q_big"
	}
	x, q := "x", "q"
	if len(args) != 0 && len(args) != 2 {
		return "", fmt.Errorf("usage: q_elementary(name[, x, q])")
	}
	if len(args) == 2 {
		x, q = trimQSeriesToken(args[0]), trimQSeriesToken(args[1])
	}
	switch key {
	case "e_q", "eq", "small_q_exp", "q_exp":
		return strings.Join([]string{
			"function = e_q",
			fmt.Sprintf("series = e_%s(%s) = sum_{n>=0} (1-%s)^n*%s^n/(%s;%s)_n", q, x, q, x, q, q),
			fmt.Sprintf("product = e_%s(%s) = 1/(((1-%s)*%s;%s)_infty)", q, x, q, x, q),
			fmt.Sprintf("q_derivative = D_%s e_%s(%s) = e_%s(%s)", q, q, x, q, x),
			"source = NIST DLMF 17.3.1 and 17.2.41",
		}, "\n"), nil
	case "euler_q_exp", "big_e_q", "eq_big", "E_q":
		return strings.Join([]string{
			"function = E_q",
			fmt.Sprintf("series = E_%s(%s) = sum_{n>=0} (1-%s)^n*%s^(n*(n-1)/2)*%s^n/(%s;%s)_n", q, x, q, q, x, q, q),
			fmt.Sprintf("product = E_%s(%s) = (-(1-%s)*%s;%s)_infty", q, x, q, x, q),
			fmt.Sprintf("q_derivative = D_%s E_%s(%s) = E_%s(%s*%s)", q, q, x, q, q, x),
			"source = NIST DLMF 17.3.2 and 17.2.41",
		}, "\n"), nil
	case "sin_q", "sinq":
		return strings.Join([]string{
			"function = sin_q",
			fmt.Sprintf("definition = sin_%s(%s) = (e_%s(i*%s)-e_%s(-i*%s))/(2*i)", q, x, q, x, q, x),
			fmt.Sprintf("series = sum_{n>=0} (1-%s)^(2*n+1)*(-1)^n*%s^(2*n+1)/(%s;%s)_(2*n+1)", q, x, q, q),
			fmt.Sprintf("q_derivative = D_%s sin_%s(%s) = cos_%s(%s)", q, q, x, q, x),
			"source = NIST DLMF 17.3.3",
		}, "\n"), nil
	case "cos_q", "cosq":
		return strings.Join([]string{
			"function = cos_q",
			fmt.Sprintf("definition = cos_%s(%s) = (e_%s(i*%s)+e_%s(-i*%s))/2", q, x, q, x, q, x),
			fmt.Sprintf("series = sum_{n>=0} (1-%s)^(2*n)*(-1)^n*%s^(2*n)/(%s;%s)_(2*n)", q, x, q, q),
			fmt.Sprintf("q_derivative = D_%s cos_%s(%s) = -sin_%s(%s)", q, q, x, q, x),
			"source = NIST DLMF 17.3.5",
		}, "\n"), nil
	case "sin_q_big", "sinq_big", "Sin_q":
		return strings.Join([]string{
			"function = Sin_q",
			fmt.Sprintf("definition = Sin_%s(%s) = (E_%s(i*%s)-E_%s(-i*%s))/(2*i)", q, x, q, x, q, x),
			fmt.Sprintf("series = sum_{n>=0} (1-%s)^(2*n+1)*%s^(n*(2*n+1))*(-1)^n*%s^(2*n+1)/(%s;%s)_(2*n+1)", q, q, x, q, q),
			"source = NIST DLMF 17.3.4",
		}, "\n"), nil
	case "cos_q_big", "cosq_big", "Cos_q":
		return strings.Join([]string{
			"function = Cos_q",
			fmt.Sprintf("definition = Cos_%s(%s) = (E_%s(i*%s)+E_%s(-i*%s))/2", q, x, q, x, q, x),
			fmt.Sprintf("series = sum_{n>=0} (1-%s)^(2*n)*%s^(n*(2*n-1))*(-1)^n*%s^(2*n)/(%s;%s)_(2*n)", q, q, x, q, q),
			"source = NIST DLMF 17.3.6",
		}, "\n"), nil
	case "list", "all", "":
		return "q_elementary_functions = e_q, E_q, sin_q, Sin_q, cos_q, Cos_q\nsource = NIST DLMF 17.3", nil
	default:
		return "", fmt.Errorf("unsupported q-elementary function %q", name)
	}
}

// BilateralBasicHypergeometricString returns the generic r psi s definition.
func BilateralBasicHypergeometricString(upperRaw, lowerRaw, q, z string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	q = trimQSeriesToken(q)
	z = trimQSeriesToken(z)
	if q == "" || z == "" {
		return "", fmt.Errorf("bilateral_basic_hypergeometric requires nonempty q and z")
	}
	r, s := len(upper), len(lower)
	upperProd := qShiftedFactorProduct(upper, q, "n")
	lowerProd := qShiftedFactorProduct(lower, q, "n")
	return strings.Join([]string{
		fmt.Sprintf("function = _%d psi_%d", r, s),
		fmt.Sprintf("notation = %dpsi%d(%s; %s; %s, %s)", r, s, strings.Join(upper, ","), strings.Join(lower, ","), q, z),
		fmt.Sprintf("bilateral_series = sum_{n=-infty}^{infty} %s/%s * (-1)^((%d-%d)*n)*%s^((%d-%d)*n*(n-1)/2)*%s^n", upperProd, lowerProd, s, r, q, s, r, z),
		fmt.Sprintf("positive_part = sum_{n>=0} %s/%s * (-1)^((%d-%d)*n)*%s^((%d-%d)*n*(n-1)/2)*%s^n", upperProd, lowerProd, s, r, q, s, r, z),
		"negative_part = rewrite by (a;q)_{-n}=1/(a*q^(-n);q)_n to get the NIST positive-index tail",
		"convergence = for |q| < 1, require s >= r plus the NIST annulus conditions; for s=r also require |z| < 1",
		"source = NIST DLMF 17.4.3",
	}, "\n"), nil
}

// QHypergeometricClassificationString reports exact classification tests for
// the generic basic hypergeometric series.
func QHypergeometricClassificationString(upperRaw, lowerRaw, q, z string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	q = trimQSeriesToken(q)
	z = trimQSeriesToken(z)
	if q == "" || z == "" {
		return "", fmt.Errorf("q_hypergeometric_classification requires nonempty q and z")
	}
	topProduct := strings.Join(upper, "*")
	if topProduct == "" {
		topProduct = "1"
	}
	bottomProduct := strings.Join(lower, "*")
	if bottomProduct == "" {
		bottomProduct = "1"
	}
	lines := []string{
		fmt.Sprintf("series = _%d phi_%d(%s; %s; %s, %s)", len(upper), len(lower), strings.Join(upper, ","), strings.Join(lower, ","), q, z),
		fmt.Sprintf("balanced_test = terminating and r=s with %s=%s and %s*%s = %s", z, q, q, topProduct, bottomProduct),
		fmt.Sprintf("k_balanced_test = r=s and %s^k*%s = %s", q, topProduct, bottomProduct),
		"well_poised_test = r=s and a0*q = a1*b1 = a2*b2 = ... = as*bs",
		"very_well_poised_test = well-poised plus b1=sqrt(a0) and b2=-sqrt(a0)",
		"nearly_poised_test = r=s and a0*q = a1*b1 = ... = a_(s-1)*b_(s-1)",
		"source = NIST DLMF 17.4.9-17.4.13",
	}
	if len(upper) == len(lower) {
		lines = append(lines, "rank_hint = r=s, so balanced/well-poised tests are structurally possible")
	} else {
		lines = append(lines, "rank_hint = r!=s, so NIST balanced and well-poised classifications do not apply without rewriting")
	}
	return strings.Join(lines, "\n"), nil
}

// QOrthogonalFamilyDataString returns q-Hahn and Askey-Wilson class data.
func QOrthogonalFamilyDataString(family string) (string, error) {
	key := normalizeQSeriesKey(family)
	switch key {
	case "", "list", "all":
		return "q_orthogonal_families = q_hahn, big_q_jacobi, little_q_jacobi, q_laguerre, stieltjes_wigert, discrete_q_hermite_i, discrete_q_hermite_ii, askey_wilson, continuous_q_ultraspherical, continuous_q_hermite, q_racah\nsource = NIST DLMF 18.27-18.28", nil
	case "q_hahn", "qhahn":
		return strings.Join([]string{
			"family = q-Hahn polynomials",
			"definition = Q_n(x;alpha,beta,N;q) = 3phi2(q^(-n), alpha*beta*q^(n+1), x; alpha*q, q^(-N); q, q)",
			"degree_range = n=0,1,...,N",
			"orthogonality = finite sum over y=0..N at x=q^(-y) with q-shifted-factorial weight",
			"difference_equation = A(x)*p_n(q*x)+B(x)*p_n(x)+C(x)*p_n(q^(-1)*x)=lambda_n*p_n(x)",
			"source = NIST DLMF 18.27.1-18.27.4",
		}, "\n"), nil
	case "big_q_jacobi", "bigqjacobi":
		return strings.Join([]string{
			"family = big q-Jacobi polynomials",
			"definition = P_n(x;a,b,c;q) = 3phi2(q^(-n), a*b*q^(n+1), x; a*q, c*q; q, q)",
			"orthogonality_lattice = {a*q^(ell+1)} union {c*q^(ell+1)}, ell>=0",
			"weight = (a^(-1)*x,c^(-1)*x;q)_infty/(x,b*c^(-1)*x;q)_infty",
			"source = NIST DLMF 18.27.5-18.27.12",
		}, "\n"), nil
	case "little_q_jacobi", "littleqjacobi":
		return strings.Join([]string{
			"family = little q-Jacobi polynomials",
			"definition = p_n(x;a,b;q) = 2phi1(q^(-n), a*b*q^(n+1); a*q; q, q*x)",
			"orthogonality = sum_{y>=0} p_n(q^y)*p_m(q^y)*(b*q;q)_y*(a*q)^y/(q;q)_y = h_n*delta_{n,m}",
			"source = NIST DLMF 18.27.13-18.27.14",
		}, "\n"), nil
	case "q_laguerre", "qlaguerre":
		return strings.Join([]string{
			"family = q-Laguerre polynomials",
			"definition = L_n^(alpha)(x;q) = (q^(alpha+1);q)_n/(q;q)_n * 1phi1(q^(-n); q^(alpha+1); q, -x*q^(n+alpha+1))",
			"orthogonality = continuous and bilateral discrete measures exist; the moment problem is not uniquely determined",
			"source = NIST DLMF 18.27.15-18.27.17",
		}, "\n"), nil
	case "stieltjes_wigert", "stieltjeswigert":
		return strings.Join([]string{
			"family = Stieltjes-Wigert polynomials",
			"definition = S_n(x;q)=sum_{ell=0}^n q^(ell^2)*(-x)^ell/((q;q)_ell*(q;q)_(n-ell))",
			"hypergeometric = S_n(x;q)=1/(q;q)_n * 1phi1(q^(-n);0;q,-q^(n+1)*x)",
			"orthogonality = log-normal and alternative continuous measures; measure is not uniquely determined",
			"source = NIST DLMF 18.27.18-18.27.20",
		}, "\n"), nil
	case "discrete_q_hermite_i", "discreteqhermitei":
		return strings.Join([]string{
			"family = discrete q-Hermite I polynomials",
			"definition = h_n(x;q)=(q;q)_n*sum_{ell=0}^{floor(n/2)} (-1)^ell*q^(ell*(ell-1))*x^(n-2*ell)/((q^2;q^2)_ell*(q;q)_(n-2*ell))",
			"hypergeometric = x^n*2phi0(q^(-n),q^(-n+1);-;q^2,x^(-2)*q^(2*n-1))",
			"source = NIST DLMF 18.27.21-18.27.22",
		}, "\n"), nil
	case "discrete_q_hermite_ii", "discreteqhermiteii":
		return strings.Join([]string{
			"family = discrete q-Hermite II polynomials",
			"definition = htilde_n(x;q)=(q;q)_n*sum_{ell=0}^{floor(n/2)} (-1)^ell*q^(-2*n*ell+ell*(2*ell+1))*x^(n-2*ell)/((q^2;q^2)_ell*(q;q)_(n-2*ell))",
			"hypergeometric = x^n*2phi1(q^(-n),q^(-n+1);0;q^2,-x^(-2)*q^2)",
			"source = NIST DLMF 18.27.23-18.27.24",
		}, "\n"), nil
	case "askey_wilson", "askeywilson":
		return strings.Join([]string{
			"family = Askey-Wilson polynomials",
			"definition = p_n(cos(theta);a,b,c,d|q) = a^(-n)*(a*b,a*c,a*d;q)_n*4phi3(q^(-n),a*b*c*d*q^(n-1),a*exp(i*theta),a*exp(-i*theta);a*b,a*c,a*d;q,q)",
			"orthogonality = integral_{-1}^1 p_n(x)*p_m(x)*w(x) dx plus possible discrete masses = h_n*delta_{n,m}",
			"weight = |(exp(2*i*theta);q)_infty/(a*exp(i*theta),b*exp(i*theta),c*exp(i*theta),d*exp(i*theta);q)_infty|^2/(2*pi*sin(theta))",
			"source = NIST DLMF 18.28.1-18.28.6",
		}, "\n"), nil
	case "continuous_q_ultraspherical", "qultraspherical", "rogers":
		return strings.Join([]string{
			"family = continuous q-ultraspherical / Rogers polynomials",
			"definition = C_n(cos(theta);beta|q) = sum_{k=0}^n (beta;q)_k*(beta;q)_(n-k)/((q;q)_k*(q;q)_(n-k))*exp(i*(n-2*k)*theta)",
			"special_case = beta=0 gives continuous q-Hermite polynomials",
			"source = NIST DLMF 18.28.13-18.28.15",
		}, "\n"), nil
	case "continuous_q_hermite", "continuousqhermite":
		return strings.Join([]string{
			"family = continuous q-Hermite polynomials",
			"definition = H_n(cos(theta)|q) = sum_{k=0}^n (q;q)_n/((q;q)_k*(q;q)_(n-k))*exp(i*(n-2*k)*theta)",
			"orthogonality = continuous q-ultraspherical beta=0 specialization",
			"source = NIST DLMF 18.28.16-18.28.17",
		}, "\n"), nil
	case "q_racah", "qracah":
		return strings.Join([]string{
			"family = q-Racah polynomials",
			"definition = R_n(q^(-y)+gamma*delta*q^(y+1);alpha,beta,gamma,delta|q) = 4phi3(q^(-n), alpha*beta*q^(n+1), q^(-y), gamma*delta*q^(y+1); alpha*q, beta*delta*q, gamma*q; q, q)",
			"orthogonality = finite sum over y=0..N on q^(-y)+gamma*delta*q^(y+1) with q-Racah weights",
			"source = NIST DLMF 18.28.19-18.28.20",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported q-orthogonal family %q", family)
	}
}

// QUltrasphericalDataString returns continuous q-ultraspherical identities.
func QUltrasphericalDataString(nExpr, beta, q string) (string, error) {
	n, err := parseNonNegativeIntArg(nExpr, "q-ultraspherical degree n")
	if err != nil {
		return "", err
	}
	beta = trimQSeriesToken(beta)
	q = trimQSeriesToken(q)
	if beta == "" || q == "" {
		return "", fmt.Errorf("q_ultraspherical_data requires nonempty beta and q")
	}
	return strings.Join([]string{
		"family = continuous q-ultraspherical polynomials",
		fmt.Sprintf("degree = %d", n),
		fmt.Sprintf("definition = C_%d(cos(theta);%s|%s) = sum_{k=0}^{%d} ((%s;%s)_k*(%s;%s)_(%d-k))/((%s;%s)_k*(%s;%s)_(%d-k))*exp(i*(%d-2*k)*theta)", n, beta, q, n, beta, q, beta, q, n, q, q, q, q, n, n),
		fmt.Sprintf("generating_function = sum_{n>=0} C_n(cos(theta);%s|%s)*r^n = (%s*r*e^(i*theta);%s)_infty*(%s*r*e^(-i*theta);%s)_infty/((r*e^(i*theta);%s)_infty*(r*e^(-i*theta);%s)_infty)", beta, q, beta, q, beta, q, q, q),
		fmt.Sprintf("recurrence = 2*(1-%s*%s^n)*x*C_n = (1-%s^(n+1))*C_(n+1) + (1-%s^2*%s^(n-1))*C_(n-1)", beta, q, q, beta, q),
		"orthogonality = integral_0^pi C_m(x;beta|q)*C_n(x;beta|q)*w(theta;beta|q)dtheta is zero for m != n",
		"special_case = beta=0 gives the continuous q-Hermite polynomials H_n(cos(theta)|q)",
		"conditions = standard orthogonality assumes |q| < 1 and |beta| < 1",
		"source = Andrews-Askey-Roy, Special Functions, Section 10.11",
	}, "\n"), nil
}

// QMellinLinkString returns theorem-level Mellin-transform links for the
// q-series material, without attempting unsupported contour inversion.
func QMellinLinkString(topic string) (string, error) {
	topic = normalizeQSeriesKey(topic)
	switch topic {
	case "ramanujan", "ramanujan_master", "master_theorem":
		return strings.Join([]string{
			"link = Ramanujan Mellin transform formula",
			"Phi(x) = phi(0) - x*phi(1) + x^2*phi(2) - ...",
			"transform = int_0^infty x^(s-1)*Phi(x) dx = pi/sin(pi*s)*phi(-s)",
			"conditions = phi holomorphic in a right half-plane strip with Hardy exponential-growth bounds; 0 < Re(s) < delta",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 10.12.1",
		}, "\n"), nil
	case "q_beta", "q_beta_integral":
		return strings.Join([]string{
			"link = q-beta Mellin transform corollary",
			"integrand = x^(s-1)*(-a*x;q)_infty/(x;q)_infty",
			"transform = pi/sin(pi*s) * (q^(1-s);q)_infty*(a;q)_infty/((q;q)_infty*(a*q^(-s);q)_infty)",
			"conditions = 0 < q < 1, s > 0, and 0 < a < q^s in the stated real form",
			"source = Andrews-Askey-Roy, Special Functions, Corollary 10.12.2",
		}, "\n"), nil
	case "theta_zeta", "theta", "zeta":
		return strings.Join([]string{
			"link = theta transformation to zeta functional equation",
			"theta_transform = sum_{n=-infty}^{infty} exp(-n^2*x) = sqrt(pi/x)*sum_{n=-infty}^{infty} exp(-n^2*pi^2/x)",
			"mellin_result = pi^(-s/2)*Gamma(s/2)*zeta(s) is invariant under s -> 1-s after analytic continuation",
			"conditions = Re(x) > 0 for theta transform; initial Mellin integral for Re(s) > 1 before continuation",
			"source = Andrews-Askey-Roy, Special Functions, Theorems 10.12.6-10.12.7",
		}, "\n"), nil
	case "dedekind_eta", "eta":
		return strings.Join([]string{
			"link = Dedekind eta modular transformation via Mellin inversion",
			"eta(tau) = q^(1/24)*prod_{n>=1}(1-q^n), q=exp(2*pi*i*tau)",
			"transformation = eta(-1/tau) = sqrt(tau/i)*eta(tau)",
			"conditions = Im(tau) > 0 with the standard principal branch in the displayed square root/log proof",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 10.12.8",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported q-Mellin link topic %q", topic)
	}
}

// QSeriesIdentityString emits source-backed q-series identities used by the
// Bailey-chain layer.
func QSeriesIdentityString(name string) (string, error) {
	name = normalizeQSeriesKey(name)
	switch name {
	case "jacobi_triple_product", "triple_product":
		return strings.Join([]string{
			"identity = Jacobi triple product",
			"formula = (x;q)_infty*(q/x;q)_infty*(q;q)_infty = sum_{k=-infty}^{infty} (-1)^k*q^(k*(k-1)/2)*x^k",
			"conditions = |q| < 1 and x != 0 for analytic convergence; formal Laurent-series reading is coefficientwise",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 10.4.1",
		}, "\n"), nil
	case "cauchy_q_binomial", "cauchy":
		return strings.Join([]string{
			"identity = Cauchy's q-binomial corollary",
			"formula = sum_{n>=0} q^(n^2)*x^n/((q;q)_n*(x*q;q)_n) = 1/(x*q;q)_infty",
			"role = Durfee-square expansion used in Rogers's second proof",
			"source = Andrews-Askey-Roy, Special Functions, Corollary 10.9.4 and Remark 12.1.1",
		}, "\n"), nil
	case "q_pfaff_saalschutz", "pfaff_saalschutz":
		return strings.Join([]string{
			"identity = q-Pfaff-Saalschutz summation",
			"formula = 3phi2(q^(-n), a, b; c, a*b*q^(1-n)/c; q, q) = (c/a;q)_n*(c/b;q)_n/((c;q)_n*(c/(a*b);q)_n)",
			"role = terminating summation used in the proof of Bailey's lemma",
			"source = Andrews-Askey-Roy, Special Functions, Equation 10.11.3 and Theorem 12.2.3",
		}, "\n"), nil
	case "rogers_ramanujan_1", "rr1", "first":
		return rogersRamanujanIdentityText(1), nil
	case "rogers_ramanujan_2", "rr2", "second":
		return rogersRamanujanIdentityText(2), nil
	default:
		return "", fmt.Errorf("unsupported q-series identity %q", name)
	}
}

// BaileyTransformString emits Bailey's transform in its abstract U,V form.
func BaileyTransformString() string {
	return strings.Join([]string{
		"identity = Bailey transform",
		"hypothesis_1 = beta_n = sum_{r=0}^{n} alpha_r*U_{n-r}*V_{n+r}",
		"hypothesis_2 = gamma_n = sum_{r=n}^{infty} delta_r*U_{r-n}*V_{r+n}",
		"conclusion = sum_{n>=0} alpha_n*gamma_n = sum_{n>=0} beta_n*delta_n",
		"proof_certificate = interchange the absolutely/convergently valid double sum over 0 <= n <= r",
		"source = Andrews-Askey-Roy, Special Functions, Lemma 12.2.2",
	}, "\n")
}

// BaileyLemmaString emits the full Bailey lemma transformation for a Bailey
// pair relative to a.
func BaileyLemmaString(args ...string) (string, error) {
	a, rho1, rho2 := "a", "rho1", "rho2"
	if len(args) != 0 && len(args) != 3 {
		return "", fmt.Errorf("usage: bailey_lemma([a, rho1, rho2])")
	}
	if len(args) == 3 {
		a = trimQSeriesToken(args[0])
		rho1 = trimQSeriesToken(args[1])
		rho2 = trimQSeriesToken(args[2])
	}
	return strings.Join([]string{
		"identity = Bailey lemma",
		fmt.Sprintf("relative_to = %s", a),
		fmt.Sprintf("input_pair = beta_n = sum_{r=0}^{n} alpha_r/((q;q)_(n-r)*(%s*q;q)_(n+r))", a),
		fmt.Sprintf("alpha'_r = ((%s;q)_r*(%s;q)_r*(%s*q/(%s*%s))^r*alpha_r)/((%s*q/%s;q)_r*(%s*q/%s;q)_r)", rho1, rho2, a, rho1, rho2, a, rho1, a, rho2),
		fmt.Sprintf("beta'_n = sum_{j=0}^{n} ((%s;q)_j*(%s;q)_j*(%s*q/(%s*%s);q)_(n-j)*(%s*q/(%s*%s))^j*beta_j)/((q;q)_(n-j)*(%s*q/%s;q)_n*(%s*q/%s;q)_n)", rho1, rho2, a, rho1, rho2, a, rho1, rho2, a, rho1, a, rho2),
		"conclusion = (alpha'_n,beta'_n) is again a Bailey pair relative to a",
		"conditions = convergence sufficient to justify the transform; most applications assume |q| < 1",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 12.2.3",
	}, "\n"), nil
}

// BaileyPairString returns source-backed named Bailey pairs.
func BaileyPairString(name string) (string, error) {
	name = normalizeQSeriesKey(name)
	switch name {
	case "unit", "delta":
		return strings.Join([]string{
			"bailey_pair = unit",
			"relative_to = a",
			"beta_n = delta_{n,0}",
			"alpha_n = (1-a*q^(2*n))*(a;q)_n*(-1)^n*q^(n*(n-1)/2)/((1-a)*(q;q)_n)",
			"certificate = substitution into the Bailey-pair defining sum, equivalently Agarwal's finite identity",
			"source = Andrews-Askey-Roy, Special Functions, Equations 12.2.5-12.2.7",
		}, "\n"), nil
	case "rogers_rr1", "rr1", "first":
		return strings.Join([]string{
			"bailey_pair = Rogers-Ramanujan first weak pair",
			"relative_to = a=1",
			"alpha_0 = 1",
			"alpha_n = (-1)^n*q^(n*(3*n-1)/2)*(1+q^n), n>0",
			"beta_n = 1/(q;q)_n",
			"certificate = Lemma 12.1.1 collapses the defining finite sum",
			"source = Andrews-Askey-Roy, Special Functions, Lemma 12.2.1 application",
		}, "\n"), nil
	case "ramanujan_s":
		return strings.Join([]string{
			"bailey_pair = Ramanujan S(q) pair",
			"relative_to = a=1",
			"beta_n = (-q)^n/(q^2;q^2)_n",
			"alpha_n = q^(n^2+n)*sum_{j=-n}^{n} (-1)^j*q^(-j^2)",
			"application = S(q)=sum_{n>=0} q^((n+1)*n/2)/(-q;q)_n",
			"source = Andrews-Askey-Roy, Special Functions, Section 12.4",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported Bailey pair %q", name)
	}
}

// BaileyChainString returns the formal Bailey-chain iteration data.
func BaileyChainString(seed, stepsExpr string) (string, error) {
	steps, err := parseNonNegativeIntArg(stepsExpr, "Bailey-chain steps")
	if err != nil {
		return "", err
	}
	seed = normalizeQSeriesKey(seed)
	pair, err := BaileyPairString(seed)
	if err != nil {
		return "", err
	}
	lines := []string{
		"bailey_chain_seed:",
		indentLines(pair),
		fmt.Sprintf("steps = %d", steps),
		"iteration = repeatedly apply Bailey lemma with fresh parameters (rho1_j,rho2_j)",
	}
	for j := 1; j <= steps; j++ {
		lines = append(lines,
			fmt.Sprintf("step_%d_alpha = ((rho1_%d;q)_n*(rho2_%d;q)_n*(a*q/(rho1_%d*rho2_%d))^n*alpha_%d(n))/((a*q/rho1_%d;q)_n*(a*q/rho2_%d;q)_n)", j, j, j, j, j, j-1, j, j),
			fmt.Sprintf("step_%d_beta = sum_{r=0}^{n} alpha_%d(r)/((q;q)_(n-r)*(a*q;q)_(n+r))", j, j),
		)
	}
	lines = append(lines,
		"chain_output = each step is a Bailey pair relative to the same a",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 12.2.3 and Section 12.4",
	)
	return strings.Join(lines, "\n"), nil
}

// RogersRamanujanString returns one of the two Rogers-Ramanujan identities.
func RogersRamanujanString(whichExpr string) (string, error) {
	which, err := parseRogersRamanujanIndex(whichExpr)
	if err != nil {
		return "", err
	}
	return rogersRamanujanIdentityText(which), nil
}

// RogersRamanujanVerifyString verifies the Rogers-Ramanujan identity through
// an exact truncation order by comparing integer q-coefficients.
func RogersRamanujanVerifyString(whichExpr string, orderExpr string) (string, error) {
	which, err := parseRogersRamanujanIndex(whichExpr)
	if err != nil {
		return "", err
	}
	order, err := parseNonNegativeIntArg(orderExpr, "Rogers-Ramanujan verification order")
	if err != nil {
		return "", err
	}
	series := rogersRamanujanSeriesCoeffs(which, order)
	product := rogersRamanujanProductCoeffs(which, order)
	mismatch := -1
	for i := 0; i <= order; i++ {
		if series[i].Cmp(&product[i]) != 0 {
			mismatch = i
			break
		}
	}
	lines := []string{
		fmt.Sprintf("identity = Rogers-Ramanujan %d", which),
		fmt.Sprintf("order = %d", order),
		fmt.Sprintf("verified_through_order = %t", mismatch < 0),
		"method = exact integer coefficient comparison of the truncated series side and product side",
		"series_coefficients = " + bigIntCoeffList(series),
		"product_coefficients = " + bigIntCoeffList(product),
	}
	if mismatch >= 0 {
		lines = append(lines, fmt.Sprintf("first_mismatch = q^%d: series=%s product=%s", mismatch, series[mismatch].String(), product[mismatch].String()))
	}
	lines = append(lines, "source = Andrews-Askey-Roy, Special Functions, Equations 12.1.1-12.1.2")
	return strings.Join(lines, "\n"), nil
}

// Watson8Phi7String emits Watson's terminating 8phi7 transformation.
func Watson8Phi7String() string {
	return strings.Join([]string{
		"identity = Watson terminating very-well-poised 8phi7 transformation",
		"left = 8phi7(a, q*sqrt(a), -q*sqrt(a), lambda1, lambda2, rho1, rho2, q^(-n); sqrt(a), -sqrt(a), a*q/lambda1, a*q/lambda2, a*q/rho1, a*q/rho2, a*q^(n+1); q, a^2*q^(n+2)/(lambda1*lambda2*rho1*rho2))",
		"right = (a*q;q)_n*(a*q/(rho1*rho2);q)_n/((a*q/rho1;q)_n*(a*q/rho2;q)_n) * 4phi3(a*q/(lambda1*lambda2), rho1, rho2, q^(-n); a*q/lambda1, a*q/lambda2, rho1*rho2*q^(-n)/a; q, q)",
		"role = second Bailey-chain step from the unit Bailey pair",
		"source = Andrews-Askey-Roy, Special Functions, Equation 12.3.4",
	}, "\n")
}

// JacksonQDougallString emits Jackson's q-Dougall summation.
func JacksonQDougallString() string {
	return strings.Join([]string{
		"identity = Jackson q-Dougall summation",
		"condition = a^2*q = lambda1*lambda2*rho1*rho2*q^(-n)",
		"left = 8phi7(a, q*sqrt(a), -q*sqrt(a), lambda1, lambda2, rho1, rho2, q^(-n); sqrt(a), -sqrt(a), a*q/lambda1, a*q/lambda2, a*q/rho1, a*q/rho2, a*q^(n+1); q, q)",
		"right = (a*q;q)_n*(a*q/(rho1*rho2);q)_n*(a*q/(lambda1*rho1);q)_n*(a*q/(lambda1*lambda2);q)_n/((a*q/lambda1;q)_n*(a*q/lambda2;q)_n*(a*q/rho1;q)_n*(a*q/(lambda1*lambda2*rho1);q)_n)",
		"derivation = specialize Watson 8phi7 so the 4phi3 becomes balanced and apply q-Pfaff-Saalschutz",
		"source = Andrews-Askey-Roy, Special Functions, Equation 12.3.5",
	}, "\n")
}

// AndrewsGordonString emits the Bailey-chain Rogers-Ramanujan generalization.
func AndrewsGordonString(kExpr string) (string, error) {
	k, err := parsePositiveSelbergInt(kExpr, "Andrews-Gordon chain length k")
	if err != nil {
		return "", err
	}
	mod := 2*k + 3
	excluded := fmt.Sprintf("0, +/-%d modulo %d", k+1, mod)
	return strings.Join([]string{
		"identity = Bailey-chain Rogers-Ramanujan/Andrews-Gordon product",
		fmt.Sprintf("k = %d", k),
		fmt.Sprintf("series = sum_{n1>=...>=n%d>=0} q^(n1^2+...+n%d^2)/((q;q)_(n1-n2)*...*(q;q)_(n%d))", k, k, k),
		fmt.Sprintf("product = prod_{m>=1, m not congruent to %s} 1/(1-q^m)", excluded),
		"special_case = k=1 is the first Rogers-Ramanujan identity",
		"source = Andrews-Askey-Roy, Special Functions, Section 12.4",
	}, "\n"), nil
}

func rogersRamanujanIdentityText(which int) string {
	if which == 1 {
		return strings.Join([]string{
			"identity = first Rogers-Ramanujan identity",
			"series = sum_{n>=0} q^(n^2)/(q;q)_n",
			"product = 1/((q;q^5)_infty*(q^4;q^5)_infty)",
			"theta_quotient = sum_{k=-infty}^{infty} (-1)^k*q^(k*(5*k-1)/2)/(q;q)_infty",
			"partition_form = partitions with adjacent parts differing by at least 2 equal partitions into parts congruent to 1 or 4 mod 5",
			"source = Andrews-Askey-Roy, Special Functions, Equation 12.1.1",
		}, "\n")
	}
	return strings.Join([]string{
		"identity = second Rogers-Ramanujan identity",
		"series = sum_{n>=0} q^(n*(n+1))/(q;q)_n",
		"product = 1/((q^2;q^5)_infty*(q^3;q^5)_infty)",
		"theta_quotient = sum_{k=-infty}^{infty} (-1)^k*q^(k*(5*k-3)/2)/(q;q)_infty",
		"partition_form = partitions with adjacent parts differing by at least 2 and smallest part at least 2 equal partitions into parts congruent to 2 or 3 mod 5",
		"source = Andrews-Askey-Roy, Special Functions, Equation 12.1.2",
	}, "\n")
}

func parseRogersRamanujanIndex(s string) (int, error) {
	key := normalizeQSeriesKey(s)
	switch key {
	case "1", "first", "rr1", "rogers_ramanujan_1":
		return 1, nil
	case "2", "second", "rr2", "rogers_ramanujan_2":
		return 2, nil
	default:
		return 0, fmt.Errorf("Rogers-Ramanujan identity must be 1/first or 2/second")
	}
}

func rogersRamanujanSeriesCoeffs(which, max int) []big.Int {
	out := make([]big.Int, max+1)
	for r := 0; ; r++ {
		shift := r * r
		if which == 2 {
			shift = r * (r + 1)
		}
		if shift > max {
			break
		}
		part := reciprocalFinitePartitionCoeffs(max-shift, r)
		for i := range part {
			out[i+shift].Add(&out[i+shift], &part[i])
		}
	}
	return out
}

func rogersRamanujanProductCoeffs(which, max int) []big.Int {
	return reciprocalProductCoeffs(max, func(part int) bool {
		residue := part % 5
		if which == 1 {
			return residue == 1 || residue == 4
		}
		return residue == 2 || residue == 3
	})
}

func reciprocalFinitePartitionCoeffs(max, largestPart int) []big.Int {
	return reciprocalProductCoeffs(max, func(part int) bool {
		return part <= largestPart
	})
}

func reciprocalProductCoeffs(max int, allowed func(int) bool) []big.Int {
	coeffs := make([]big.Int, max+1)
	coeffs[0].SetInt64(1)
	for part := 1; part <= max; part++ {
		if !allowed(part) {
			continue
		}
		for n := part; n <= max; n++ {
			coeffs[n].Add(&coeffs[n], &coeffs[n-part])
		}
	}
	return coeffs
}

func qBinomialCoeffs(n, k int) []big.Int {
	if k < 0 || k > n {
		return []big.Int{}
	}
	polys := make([][]big.Int, k+1)
	polys[0] = make([]big.Int, 1)
	polys[0][0].SetInt64(1)
	for row := 1; row <= n; row++ {
		limit := k
		if row < limit {
			limit = row
		}
		for col := limit; col >= 1; col-- {
			shift := row - col
			shifted := shiftBigIntPoly(polys[col-1], shift)
			polys[col] = addBigIntPolys(polys[col], shifted)
		}
	}
	return polys[k]
}

func qBinomialTheoremProductCoeffs(n int) [][]big.Int {
	coeffs := make([][]big.Int, n+1)
	coeffs[0] = []big.Int{*big.NewInt(1)}
	for r := 0; r < n; r++ {
		next := make([][]big.Int, n+1)
		for k := 0; k <= r; k++ {
			next[k] = addBigIntPolys(next[k], coeffs[k])
			next[k+1] = addBigIntPolys(next[k+1], shiftBigIntPoly(coeffs[k], r))
		}
		coeffs = next
	}
	for k := range coeffs {
		if len(coeffs[k]) == 0 {
			coeffs[k] = []big.Int{*big.NewInt(0)}
		}
	}
	return coeffs
}

func shiftBigIntPoly(p []big.Int, shift int) []big.Int {
	if len(p) == 0 {
		return nil
	}
	out := make([]big.Int, len(p)+shift)
	for i := range p {
		out[i+shift].Set(&p[i])
	}
	return out
}

func addBigIntPolys(a, b []big.Int) []big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]big.Int, n)
	for i := 0; i < n; i++ {
		if i < len(a) {
			out[i].Add(&out[i], &a[i])
		}
		if i < len(b) {
			out[i].Add(&out[i], &b[i])
		}
	}
	return trimBigIntPoly(out)
}

func equalBigIntPolys(a, b []big.Int) bool {
	a = trimBigIntPolyOrZero(a)
	b = trimBigIntPolyOrZero(b)
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Cmp(&b[i]) != 0 {
			return false
		}
	}
	return true
}

func trimBigIntPolyOrZero(p []big.Int) []big.Int {
	if len(p) == 0 {
		return []big.Int{*big.NewInt(0)}
	}
	return trimBigIntPoly(p)
}

func trimBigIntPoly(p []big.Int) []big.Int {
	last := len(p) - 1
	for last > 0 && p[last].Sign() == 0 {
		last--
	}
	return p[:last+1]
}

func qSeriesPolynomialString(coeffs []big.Int, variable string) string {
	terms := make([]string, 0, len(coeffs))
	for exp := range coeffs {
		if coeffs[exp].Sign() == 0 {
			continue
		}
		coeff := coeffs[exp].String()
		switch exp {
		case 0:
			terms = append(terms, coeff)
		case 1:
			if coeff == "1" {
				terms = append(terms, variable)
			} else {
				terms = append(terms, coeff+"*"+variable)
			}
		default:
			if coeff == "1" {
				terms = append(terms, fmt.Sprintf("%s^%d", variable, exp))
			} else {
				terms = append(terms, fmt.Sprintf("%s*%s^%d", coeff, variable, exp))
			}
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

func parseQSeriesList(raw string) ([]string, error) {
	raw = trimQSeriesToken(raw)
	if strings.HasPrefix(raw, "[") && strings.HasSuffix(raw, "]") {
		raw = strings.TrimSpace(raw[1 : len(raw)-1])
	}
	if raw == "" || raw == "[]" {
		return nil, nil
	}
	parts := strings.Split(raw, ",")
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		part = trimQSeriesToken(part)
		if part == "" {
			return nil, fmt.Errorf("empty parameter in q-series list %q", raw)
		}
		out = append(out, part)
	}
	return out, nil
}

func qShiftedFactorProduct(params []string, q, n string) string {
	factors := make([]string, 0, len(params))
	for _, param := range params {
		param = trimQSeriesToken(param)
		if param == "" {
			continue
		}
		factors = append(factors, fmt.Sprintf("(%s;%s)_%s", param, q, n))
	}
	if len(factors) == 0 {
		return "1"
	}
	return strings.Join(factors, "*")
}

func bigIntCoeffList(coeffs []big.Int) string {
	parts := make([]string, len(coeffs))
	for i := range coeffs {
		parts[i] = coeffs[i].String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func qSeriesPochhammerProduct(a, q string, n int) string {
	if n == 0 {
		return "1"
	}
	factors := make([]string, 0, n)
	for r := 0; r < n; r++ {
		factors = append(factors, "(1-"+qSeriesMulPower(a, q, r)+")")
	}
	return strings.Join(factors, "*")
}

func qSeriesMulPower(a, q string, power int) string {
	if power == 0 {
		return a
	}
	if power == 1 {
		return a + "*" + q
	}
	return fmt.Sprintf("%s*%s^%d", a, q, power)
}

func trimQSeriesToken(s string) string {
	return strings.Trim(strings.TrimSpace(s), `"'`)
}

func normalizeQSeriesKey(s string) string {
	s = strings.ToLower(trimQSeriesToken(s))
	s = strings.ReplaceAll(s, "-", "_")
	return s
}

func isQSeriesInfinity(s string) bool {
	switch strings.ToLower(trimQSeriesToken(s)) {
	case "inf", "+inf", "infty", "infinity", "oo", "+oo", "∞":
		return true
	default:
		return false
	}
}

func indentLines(s string) string {
	lines := strings.Split(s, "\n")
	for i := range lines {
		lines[i] = "  " + lines[i]
	}
	return strings.Join(lines, "\n")
}
