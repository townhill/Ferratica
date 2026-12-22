package polynomial

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

func OrthogonalApplicationString(topic string) (string, error) {
	key := normalizeOrthogonalPolynomialKey(topic)
	if key == "" || key == "all" || key == "list" {
		return strings.Join([]string{
			"applications = jacobi_connection, gegenbauer_connection, laguerre_connection, hermite_linearization, gegenbauer_linearization, wilson_recurrence, ultraspherical_positive_sum, vietoris, turan, apery_zeta3, matching_polynomial",
			"source = Andrews-Askey-Roy Special Functions, Chapters 6-7 and Wilson-polynomial Section 3.8",
		}, "\n"), nil
	}
	switch key {
	case "jacobi_connection", "connection", "connection_coefficients":
		return formatBlumFields(
			"topic = Jacobi connection coefficients",
			"basis_change = P_n^(gamma,delta)(x) = sum_{k=0}^{n} c_{n,k} P_k^(alpha,beta)(x)",
			"coefficient_command = jacobi_connection_coeff(n,k,alpha,beta,gamma,delta)",
			"special_summations = alpha=gamma gives Chu-Vandermonde; delta=beta gives Pfaff-Saalschutz; alpha=beta and gamma=delta gives Watson",
			"positivity = Gegenbauer connection coefficients are nonnegative when gamma > alpha > -1",
			"source = Andrews-Askey-Roy §7.1, Lemma 7.1.1 and Theorems 7.1.2-7.1.4",
		), nil
	case "gegenbauer_connection", "ultraspherical_connection":
		return GegenbauerConnectionString("n", "lambda", "mu")
	case "laguerre_connection":
		return LaguerreConnectionString("n", "beta", "alpha")
	case "hermite_linearization":
		return HermiteLinearizationString("m", "n")
	case "gegenbauer_linearization", "jacobi_linearization", "linearization":
		return GegenbauerLinearizationString("m", "n", "lambda")
	case "wilson", "wilson_recurrence":
		return WilsonRecurrenceDataString()
	case "ultraspherical_positive_sum", "positive_sum", "positivity", "bieberbach":
		return UltrasphericalPositiveSumString("n", "nu", "x")
	case "vietoris", "vietoris_inequality":
		return VietorisInequalityDataString()
	case "turan", "turan_theorem":
		return TuranTheoremDataString()
	case "apery", "apery_zeta3", "zeta3":
		return AperyZeta3DataString()
	case "matching", "matching_polynomial":
		return formatBlumFields(
			"topic = matching polynomials",
			"definition = alpha(G,x) = sum_{k=0}^{floor(|V|/2)} (-1)^k p(G,k) x^(|V|-2*k)",
			"matching_count = p(G,k) counts k-matchings, with p(G,0)=1",
			"command = matching_polynomial(edge_list[, x])",
			"complete_graph_relation = alpha(K_m,x) = 2^(-m/2)*H_m(x/sqrt(2))",
			"source = Andrews-Askey-Roy §6.9, Definition (6.9.1) and Theorem 6.9.1",
		), nil
	default:
		return "", fmt.Errorf("unsupported orthogonal application topic %q", topic)
	}
}

func JacobiConnectionCoeffString(nRaw, kRaw, alpha, beta, gamma, delta string) (string, error) {
	n, nOK := parseNonnegativeIntLiteral(nRaw)
	k, kOK := parseNonnegativeIntLiteral(kRaw)
	if nOK && kOK && k > n {
		return "", fmt.Errorf("connection coefficient requires 0 <= k <= n")
	}
	nSym := strings.TrimSpace(nRaw)
	kSym := strings.TrimSpace(kRaw)
	if nSym == "" {
		nSym = "n"
	}
	if kSym == "" {
		kSym = "k"
	}
	a := strings.TrimSpace(alpha)
	b := strings.TrimSpace(beta)
	g := strings.TrimSpace(gamma)
	d := strings.TrimSpace(delta)
	if a == "" || b == "" || g == "" || d == "" {
		return "", fmt.Errorf("alpha, beta, gamma, and delta must be supplied")
	}
	hyper := "3F2(-" + nSym + "+" + kSym + ", " + nSym + "+" + kSym + "+" + g + "+" + d + "+1, " + kSym + "+" + a + "+1; " + kSym + "+" + g + "+1, 2*" + kSym + "+" + a + "+" + b + "+2; 1)"
	coeff := "((" + nSym + "+" + g + "+" + d + "+1)_" + kSym + "*(" + kSym + "+" + g + "+1)_(" + nSym + "-" + kSym + ")*(2*" + kSym + "+" + a + "+" + b + "+1)*Gamma(" + kSym + "+" + a + "+" + b + "+1))/((" + nSym + "-" + kSym + ")!*Gamma(2*" + kSym + "+" + a + "+" + b + "+2))*" + hyper
	lines := []string{
		"identity = P_" + nSym + "^(" + g + "," + d + ")(x) = sum_{k=0}^" + nSym + " c_{" + nSym + ",k} P_k^(" + a + "," + b + ")(x)",
		"coefficient_c_" + nSym + "_" + kSym + " = " + coeff,
		"termination = numerator -" + nSym + "+" + kSym + " terminates when 0 <= " + kSym + " <= " + nSym,
		"summable_cases = alpha=gamma: Chu-Vandermonde; delta=beta: Pfaff-Saalschutz; alpha=beta and gamma=delta: Watson identity",
		"source = Andrews-Askey-Roy §7.1, Lemma 7.1.1",
	}
	return strings.Join(lines, "\n"), nil
}

func GegenbauerConnectionString(nRaw, lambda, mu string) (string, error) {
	nSym := strings.TrimSpace(nRaw)
	if nSym == "" {
		nSym = "n"
	}
	lam := strings.TrimSpace(lambda)
	mu = strings.TrimSpace(mu)
	if lam == "" || mu == "" {
		return "", fmt.Errorf("lambda and mu must be supplied")
	}
	lines := []string{
		"identity = C_" + nSym + "^" + lam + "(x) = sum_{j=0}^{floor(" + nSym + "/2)} A_j C_{" + nSym + "-2*j}^" + mu + "(x)",
		"A_j = ((" + lam + ")_(" + nSym + "-j)*(" + lam + "-" + mu + ")_j*(" + nSym + "+" + mu + "-2*j))/((" + mu + "+1)_(" + nSym + "-j)*j!*" + mu + ")",
		"positivity = A_j >= 0 under the source conditions gamma > alpha > -1 after Jacobi-to-Gegenbauer specialization",
	}
	if n, ok := parseNonnegativeIntLiteral(nRaw); ok {
		terms := make([]string, 0, n/2+1)
		for j := 0; j <= n/2; j++ {
			deg := n - 2*j
			coeff := fmt.Sprintf("((%s)_%d*(%s-%s)_%d*(%d+%s-%d))/((%s+1)_%d*%d!*%s)", lam, n-j, lam, mu, j, n, mu, 2*j, mu, n-j, j, mu)
			terms = append(terms, coeff+"*C_"+fmt.Sprint(deg)+"^"+mu+"(x)")
		}
		lines = append(lines, "expanded_n_"+fmt.Sprint(n)+" = "+strings.Join(terms, " + "))
	}
	lines = append(lines, "source = Andrews-Askey-Roy §7.1, Theorem 7.1.4'")
	return strings.Join(lines, "\n"), nil
}

func LaguerreConnectionString(nRaw, beta, alpha string) (string, error) {
	nSym := strings.TrimSpace(nRaw)
	if nSym == "" {
		nSym = "n"
	}
	a := strings.TrimSpace(alpha)
	b := strings.TrimSpace(beta)
	if a == "" || b == "" {
		return "", fmt.Errorf("alpha and beta must be supplied")
	}
	lines := []string{
		"identity = L_" + nSym + "^" + b + "(x) = sum_{k=0}^" + nSym + " (((" + b + "-" + a + ")_(" + nSym + "-k))/(" + nSym + "-k)!) L_k^" + a + "(x)",
		"method = compare generalized Laguerre generating functions",
	}
	if n, ok := parseNonnegativeIntLiteral(nRaw); ok {
		terms := make([]string, 0, n+1)
		for k := 0; k <= n; k++ {
			terms = append(terms, fmt.Sprintf("((%s-%s)_%d/%d!)*L_%d^%s(x)", b, a, n-k, n-k, k, a))
		}
		lines = append(lines, "expanded_n_"+fmt.Sprint(n)+" = "+strings.Join(terms, " + "))
	}
	lines = append(lines, "source = Andrews-Askey-Roy §7.1, equation (7.1.3)")
	return strings.Join(lines, "\n"), nil
}

func HermiteLinearizationString(mRaw, nRaw string) (string, error) {
	m, mOK := parseNonnegativeIntLiteral(mRaw)
	n, nOK := parseNonnegativeIntLiteral(nRaw)
	if !mOK || !nOK {
		return strings.Join([]string{
			"identity = H_m(x) H_n(x) = sum_{k=0}^{min(m,n)} binomial(m,k)*binomial(n,k)*2^k*k!*H_{m+n-2k}(x)",
			"positivity = all linearization coefficients are positive",
			"source = Andrews-Askey-Roy §6.8, Theorem 6.8.1",
		}, "\n"), nil
	}
	terms := make([]string, 0, minInt(m, n)+1)
	for k := 0; k <= minInt(m, n); k++ {
		coeff := new(big.Int).Mul(binomialBig(m, k), binomialBig(n, k))
		coeff.Mul(coeff, new(big.Int).Lsh(big.NewInt(1), uint(k)))
		coeff.Mul(coeff, factorialBig(k))
		deg := m + n - 2*k
		if coeff.Cmp(big.NewInt(1)) == 0 {
			terms = append(terms, fmt.Sprintf("H_%d(x)", deg))
		} else {
			terms = append(terms, fmt.Sprintf("%s*H_%d(x)", coeff.String(), deg))
		}
	}
	return strings.Join([]string{
		fmt.Sprintf("identity = H_%d(x)*H_%d(x) = %s", m, n, strings.Join(terms, " + ")),
		"coefficient_formula = binomial(m,k)*binomial(n,k)*2^k*k!",
		"positivity = all displayed coefficients are positive",
		"source = Andrews-Askey-Roy §6.8, Theorem 6.8.1",
	}, "\n"), nil
}

// isSimpleGegenbauerParameter reports a name or a non-negative integer, which needs no parentheses
// in 2*lambda, m+n+lambda or C_n^lambda.
func isSimpleGegenbauerParameter(lam string) bool {
	parsed, err := parseStandaloneExpr(lam)
	if err != nil {
		return false
	}
	switch n := parsed.(type) {
	case *ast.Symbol:
		return true
	case *ast.NumberLiteral:
		return n.Value != nil && n.Value.IsInt() && n.Value.Sign() >= 0
	}
	return false
}

func GegenbauerLinearizationString(mRaw, nRaw, lambda string) (string, error) {
	mSym := strings.TrimSpace(mRaw)
	nSym := strings.TrimSpace(nRaw)
	lam := strings.TrimSpace(lambda)
	if mSym == "" {
		mSym = "m"
	}
	if nSym == "" {
		nSym = "n"
	}
	if lam == "" {
		lam = "lambda"
	}
	if !isSimpleGegenbauerParameter(lam) {
		lam = "(" + lam + ")"
	}
	lines := []string{
		"identity = C_m^" + lam + "(x) C_n^" + lam + "(x) = sum_{k=0}^{min(m,n)} a(k,m,n) C_{m+n-2k}^" + lam + "(x)",
		"a(k,m,n) = ((m+n+" + lam + "-2k)*(" + lam + ")_k*(" + lam + ")_{m-k}*(" + lam + ")_{n-k}*(2*" + lam + ")_{m+n-k})/((m+n+" + lam + "-k)*k!*(m-k)!*(n-k)!*(" + lam + ")_{m+n-k}) * (m+n-2k)!/(2*" + lam + ")_{m+n-2k}",
		"positivity = a(k,m,n) > 0 for lambda > 0",
		"triple_integral_equivalence = linearization coefficients are equivalent to integrals of three orthogonal polynomials",
	}
	if m, okM := parseNonnegativeIntLiteral(mRaw); okM {
		if n, okN := parseNonnegativeIntLiteral(nRaw); okN {
			terms := make([]string, 0, minInt(m, n)+1)
			for k := 0; k <= minInt(m, n); k++ {
				deg := m + n - 2*k
				coeff := fmt.Sprintf("a(%d,%d,%d)", k, m, n)
				terms = append(terms, coeff+"*C_"+fmt.Sprint(deg)+"^"+lam+"(x)")
			}
			lines = append(lines, "expanded_shape = "+strings.Join(terms, " + "))
		}
	}
	lines = append(lines, "source = Andrews-Askey-Roy §6.8, Theorem 6.8.2 and Corollary 6.8.4")
	return strings.Join(lines, "\n"), nil
}

func WilsonRecurrenceDataString(params ...string) (string, error) {
	a, b, c, d := "a", "b", "c", "d"
	if len(params) > 4 {
		return "", fmt.Errorf("usage: wilson_recurrence_data([a,b,c,d])")
	}
	if len(params) >= 1 && strings.TrimSpace(params[0]) != "" {
		a = strings.TrimSpace(params[0])
	}
	if len(params) >= 2 && strings.TrimSpace(params[1]) != "" {
		b = strings.TrimSpace(params[1])
	}
	if len(params) >= 3 && strings.TrimSpace(params[2]) != "" {
		c = strings.TrimSpace(params[2])
	}
	if len(params) >= 4 && strings.TrimSpace(params[3]) != "" {
		d = strings.TrimSpace(params[3])
	}
	sum := a + "+" + b + "+" + c + "+" + d
	return strings.Join([]string{
		"family = Wilson polynomials",
		"definition = p_n(x^2) = (" + a + "+" + b + ")_n(" + a + "+" + c + ")_n(" + a + "+" + d + ")_n * 4F3(-n,n+" + sum + "-1," + a + "-i*x," + a + "+i*x; " + a + "+" + b + "," + a + "+" + c + "," + a + "+" + d + "; 1)",
		"recurrence = A_n*(tilde_p_{n+1}(x)-tilde_p_n(x)) + C_n*(tilde_p_{n-1}(x)-tilde_p_n(x)) + (" + a + "^2+x)*tilde_p_n(x) = 0",
		"A_n = ((n+" + sum + "-1)*(n+" + a + "+" + b + ")*(n+" + a + "+" + c + ")*(n+" + a + "+" + d + "))/((2*n+" + sum + "-1)*(2*n+" + sum + "))",
		"C_n = (n*(n+" + c + "+" + d + "-1)*(n+" + b + "+" + d + "-1)*(n+" + b + "+" + c + "-1))/((2*n+" + sum + "-2)*(2*n+" + sum + "-1))",
		"orthogonality_condition = A_n*C_{n+1} > 0 for positive real parameters, giving a positive orthogonality measure",
		"source = Andrews-Askey-Roy §3.8, equations (3.8.1)-(3.8.3)",
	}, "\n"), nil
}

func UltrasphericalPositiveSumString(nRaw, nu, x string) (string, error) {
	nSym := strings.TrimSpace(nRaw)
	if nSym == "" {
		nSym = "n"
	}
	nu = strings.TrimSpace(nu)
	x = strings.TrimSpace(x)
	if nu == "" {
		nu = "nu"
	}
	if x == "" {
		x = "x"
	}
	return strings.Join([]string{
		"theorem = Kogbetliantz positive Cesaro means for ultraspherical polynomials",
		"sum = sum_{k=0}^" + nSym + " ((2*" + nu + "+2)_(" + nSym + "-k)/(" + nSym + "-k)!)*(k+" + nu + ")/" + nu + "*C_k^" + nu + "(" + x + ")",
		"positivity = sum >= 0 for -1 <= " + x + " <= 1 and " + nu + " > 0",
		"generating_function = (1-r^2)/((1-r)^(2*" + nu + "+2)*(1-2*" + x + "*r+r^2)^(" + nu + "+1))",
		"absolute_monotonicity = 1/((1-r)^(2*" + nu + ")*(1-2*" + x + "*r+r^2)^" + nu + ") has nonnegative power-series coefficients",
		"corollary = sum_{k=0}^" + nSym + " ((2*" + nu + ")_(" + nSym + "-k)/(" + nSym + "-k)!)*C_k^" + nu + "(" + x + ") >= 0",
		"source = Andrews-Askey-Roy §7.6, Theorem 7.6.1, Lemma 7.6.3, Corollary 7.6.4",
	}, "\n"), nil
}

func VietorisInequalityDataString() (string, error) {
	return strings.Join([]string{
		"theorem = Vietoris trigonometric inequalities",
		"coefficients = c_{2k}=c_{2k+1}=binomial(2k,k)/2^(2k)",
		"sine_sum = sigma_n(x)=sum_{k=1}^{n} c_k*sin(k*x) > 0 for 0 < x < pi",
		"cosine_sum = r_n(x)=sum_{k=0}^{n} c_k*cos(k*x) > 0 for 0 < x < pi",
		"fourier_limit = sum_{k>=1} c_k*sin(k*x) = sum_{k>=0} c_k*cos(k*x) = sqrt((1/2)*cot(x/2)) for 0 < x < pi",
		"monotone_extension = if a_0>=a_1>=...>=a_n>0 and 2k*a_{2k}<=(2k-1)*a_{2k-1}, then the analogous sine/cosine sums are positive",
		"source = Andrews-Askey-Roy §7.3, Proposition 7.3.1 and Theorems 7.3.4-7.3.5",
	}, "\n"), nil
}

func TuranTheoremDataString() (string, error) {
	return strings.Join([]string{
		"theorem = Turan positivity transfer",
		"hypothesis = sum_{j>=0} |a_j| converges and sum_{j>=0} a_j*sin((j+1/2)*phi) >= 0 for 0 <= phi <= pi",
		"conclusion = sum_{j>=0} a_j*sin((j+1)*theta)/(j+1) > 0 for 0 < theta < pi unless all a_j vanish",
		"kernel = positive Poisson kernel for half-integer sine basis",
		"jacobi_extension = Watson's Jacobi Poisson kernel gives the analogous positivity transfer for normalized symmetric Jacobi/Gegenbauer sums",
		"source = Andrews-Askey-Roy §7.5, Theorem 7.5.1 and formula (7.5.6)",
	}, "\n"), nil
}

func AperyZeta3DataString() (string, error) {
	return strings.Join([]string{
		"topic = Beukers-Apery zeta(3) irrationality path via shifted Legendre polynomials",
		"polynomial = p_n(x)=1/n!*D_x^n[x^n*(1-x)^n]",
		"integral = int_0^1 int_0^1 -log(x*y)/(1-x*y)*p_n(x)*p_n(y) dx dy = (A_n+B_n*zeta(3))/d_n^3",
		"integer_sequences = A_n and B_n are integers, d_n = lcm(1,2,...,n)",
		"bound = 0 < |A_n+B_n*zeta(3)| < 3*(9/10)^n",
		"consequence = zeta(3) is irrational because nonzero rationals with fixed denominator cannot tend to 0 this fast",
		"source = Andrews-Askey-Roy §7.7, Lemmas 7.7.1-7.7.5 and Theorem 7.7.2",
	}, "\n"), nil
}

func MatchingPolynomialString(edgesExpr string, variableOpt ...string) (string, error) {
	variable := "x"
	if len(variableOpt) > 1 {
		return "", fmt.Errorf("usage: matching_polynomial(edge_list[, x])")
	}
	if len(variableOpt) == 1 && strings.TrimSpace(variableOpt[0]) != "" {
		variable = strings.Trim(strings.TrimSpace(variableOpt[0]), "\"'")
	}
	edges, err := parseGraphEdges(edgesExpr, false)
	if err != nil {
		return "", err
	}
	filtered := make([]graphEdge, 0, len(edges))
	for _, e := range edges {
		if e.U == e.V {
			return "", fmt.Errorf("matching polynomial is defined here for simple loop-free graphs")
		}
		filtered = append(filtered, graphEdge{U: e.U, V: e.V})
	}
	vertices := graphVerticesFromEdges(filtered)
	counts := matchingCounts(vertices, filtered)
	poly := formatMatchingPolynomial(counts, len(vertices), variable)
	lines := []string{
		"vertices = " + formatStringList(vertices),
		fmt.Sprintf("edge_count = %d", len(filtered)),
		"matching_counts = " + formatIntCounts(counts),
		"alpha(G," + variable + ") = " + poly,
		"definition = alpha(G,x) = sum_k (-1)^k p(G,k) x^(|V|-2k)",
	}
	if isCompleteSimpleGraph(vertices, filtered) {
		lines = append(lines, "complete_graph_relation = alpha(K_"+fmt.Sprint(len(vertices))+","+variable+") = 2^(-"+fmt.Sprint(len(vertices))+"/2)*H_"+fmt.Sprint(len(vertices))+"("+variable+"/sqrt(2))")
	}
	lines = append(lines, "source = Andrews-Askey-Roy §6.9, equation (6.9.1) and Theorem 6.9.1")
	return strings.Join(lines, "\n"), nil
}

func matchingCounts(vertices []string, edges []graphEdge) []int {
	maxK := len(vertices) / 2
	counts := make([]int, maxK+1)
	edgePairs := make([][2]int, 0, len(edges))
	index := graphVertexIndex(vertices)
	seen := map[[2]int]bool{}
	for _, e := range edges {
		i, j := index[e.U], index[e.V]
		if i > j {
			i, j = j, i
		}
		pair := [2]int{i, j}
		if seen[pair] {
			continue
		}
		seen[pair] = true
		edgePairs = append(edgePairs, pair)
	}
	var walk func(pos int, used []bool, size int)
	walk = func(pos int, used []bool, size int) {
		if pos == len(edgePairs) {
			counts[size]++
			return
		}
		walk(pos+1, used, size)
		pair := edgePairs[pos]
		if !used[pair[0]] && !used[pair[1]] {
			used[pair[0]], used[pair[1]] = true, true
			walk(pos+1, used, size+1)
			used[pair[0]], used[pair[1]] = false, false
		}
	}
	walk(0, make([]bool, len(vertices)), 0)
	return counts
}

func formatMatchingPolynomial(counts []int, vertexCount int, variable string) string {
	terms := []string{}
	for k, count := range counts {
		if count == 0 {
			continue
		}
		pow := vertexCount - 2*k
		sign := 1
		if k%2 == 1 {
			sign = -1
		}
		term := formatPowerTerm(count, pow, variable)
		if len(terms) == 0 {
			if sign < 0 {
				terms = append(terms, "-"+term)
			} else {
				terms = append(terms, term)
			}
			continue
		}
		if sign < 0 {
			terms = append(terms, "- "+term)
		} else {
			terms = append(terms, "+ "+term)
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " ")
}

func formatPowerTerm(coeff, pow int, variable string) string {
	base := ""
	switch pow {
	case 0:
		base = ""
	case 1:
		base = variable
	default:
		base = variable + "^" + fmt.Sprint(pow)
	}
	if base == "" {
		return fmt.Sprint(coeff)
	}
	if coeff == 1 {
		return base
	}
	return fmt.Sprintf("%d*%s", coeff, base)
}

func formatIntCounts(counts []int) string {
	parts := make([]string, 0, len(counts))
	for k, c := range counts {
		parts = append(parts, fmt.Sprintf("p(G,%d)=%d", k, c))
	}
	return strings.Join(parts, ", ")
}

func isCompleteSimpleGraph(vertices []string, edges []graphEdge) bool {
	if len(vertices) < 2 {
		return len(edges) == 0
	}
	seen := map[[2]int]bool{}
	index := graphVertexIndex(vertices)
	for _, e := range edges {
		i, j := index[e.U], index[e.V]
		if i == j {
			return false
		}
		if i > j {
			i, j = j, i
		}
		seen[[2]int{i, j}] = true
	}
	return len(seen) == len(vertices)*(len(vertices)-1)/2
}

func parseNonnegativeIntLiteral(raw string) (int, bool) {
	s := strings.Trim(strings.TrimSpace(raw), "\"'")
	if s == "" {
		return 0, false
	}
	n := new(big.Int)
	if _, ok := n.SetString(s, 10); !ok || n.Sign() < 0 || !n.IsInt64() {
		return 0, false
	}
	return int(n.Int64()), true
}
