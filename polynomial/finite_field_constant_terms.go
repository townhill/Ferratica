package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

const maxFiniteFieldFormalPrime = 101

type primeFieldCharacterModel struct {
	p             int
	order         int
	primitiveRoot int
	logByValue    []int
}

// FiniteFieldCharacterDataString returns the prime-field additive and
// multiplicative character model used by the Gauss/Jacobi sum commands.
func FiniteFieldCharacterDataString(pExpr string) (string, error) {
	model, err := newPrimeFieldCharacterModel(pExpr)
	if err != nil {
		return "", err
	}
	return strings.Join([]string{
		fmt.Sprintf("field = F_%d", model.p),
		fmt.Sprintf("primitive_root = %d", model.primitiveRoot),
		fmt.Sprintf("additive_characters = psi_j(x)=zeta_%d^(j*x), j mod %d", model.p, model.p),
		fmt.Sprintf("multiplicative_characters = chi_i(%d^m)=omega_%d^(i*m), i mod %d; chi_i(0)=0", model.primitiveRoot, model.order, model.order),
		fmt.Sprintf("character_count = additive %d, multiplicative %d", model.p, model.order),
		"additive_orthogonality = verified exactly by the exponent permutation x -> j*x mod p for j != 0",
		"multiplicative_orthogonality = verified exactly by the primitive-root exponent permutation m -> i*m mod p-1 for i != 0",
		"source = Andrews-Askey-Roy, Special Functions, Equations 1.10.3, 1.10.6, and 1.10.7",
	}, "\n"), nil
}

// GaussSumDataString returns the finite-field Gauss sum definition and exact
// prime-field reductions for the requested character indices.
func GaussSumDataString(pExpr, chiExpr, psiExpr string) (string, error) {
	model, err := newPrimeFieldCharacterModel(pExpr)
	if err != nil {
		return "", err
	}
	chi, err := parseModularIndex(chiExpr, model.order, "multiplicative character index")
	if err != nil {
		return "", err
	}
	psi, err := parseModularIndex(psiExpr, model.p, "additive character index")
	if err != nil {
		return "", err
	}
	lines := []string{
		"sum = prime-field Gauss sum",
		fmt.Sprintf("field = F_%d", model.p),
		fmt.Sprintf("characters = chi_%d, psi_%d", chi, psi),
		fmt.Sprintf("definition = g_%d(chi_%d) = sum_{x=0}^{%d} chi_%d(x)*psi_%d(x)", psi, chi, model.p-1, chi, psi),
		fmt.Sprintf("character_model = chi_%d(%d^m)=omega_%d^(%d*m), chi_%d(0)=0; psi_%d(x)=zeta_%d^(%d*x)", chi, model.primitiveRoot, model.order, chi, chi, psi, model.p, psi),
	}
	if model.p <= maxFiniteFieldFormalPrime {
		lines = append(lines, "formal_expansion = "+strings.Join(model.gaussTerms(chi, psi), " + "))
	} else {
		lines = append(lines, fmt.Sprintf("formal_expansion = omitted for p>%d; definition above remains exact", maxFiniteFieldFormalPrime))
	}
	lines = append(lines, gaussSumReductionLines(model, chi, psi)...)
	lines = append(lines, "source = Andrews-Askey-Roy, Special Functions, Equations 1.10.4-1.10.6 and Section 8.10")
	return strings.Join(lines, "\n"), nil
}

// JacobiSumDataString returns the finite-field Jacobi sum definition and exact
// prime-field special-case reductions.
func JacobiSumDataString(pExpr, chiExpr, etaExpr string) (string, error) {
	model, err := newPrimeFieldCharacterModel(pExpr)
	if err != nil {
		return "", err
	}
	chi, err := parseModularIndex(chiExpr, model.order, "first multiplicative character index")
	if err != nil {
		return "", err
	}
	eta, err := parseModularIndex(etaExpr, model.order, "second multiplicative character index")
	if err != nil {
		return "", err
	}
	product := modInt(chi+eta, model.order)
	lines := []string{
		"sum = prime-field Jacobi sum",
		fmt.Sprintf("field = F_%d", model.p),
		fmt.Sprintf("characters = chi_%d, chi_%d", chi, eta),
		fmt.Sprintf("definition = J(chi_%d, chi_%d) = sum_{x+y=1 in F_%d} chi_%d(x)*chi_%d(y)", chi, eta, model.p, chi, eta),
		fmt.Sprintf("product_character = chi_%d", product),
	}
	if model.p <= maxFiniteFieldFormalPrime {
		lines = append(lines, "formal_expansion = "+strings.Join(model.jacobiTerms(chi, eta), " + "))
	} else {
		lines = append(lines, fmt.Sprintf("formal_expansion = omitted for p>%d; definition above remains exact", maxFiniteFieldFormalPrime))
	}
	lines = append(lines, jacobiSumReductionLines(model, chi, eta, product)...)
	lines = append(lines, "source_note = Andrews-Askey-Roy, Special Functions, Theorem 1.10.7; with the stated chi(0)=0 convention, the standard identity is J(e,chi)=-1 for nontrivial chi")
	lines = append(lines, "source = Andrews-Askey-Roy, Special Functions, Equations 1.10.8-1.10.12")
	return strings.Join(lines, "\n"), nil
}

// ConstantTermIdentityString emits exact source-backed constant-term formulas
// from Dyson/Good/Morris.
func ConstantTermIdentityString(kindRaw string, args ...string) (string, error) {
	kind := normalizeSymbolicName(kindRaw)
	switch kind {
	case "dyson":
		if len(args) != 2 {
			return "", fmt.Errorf("usage: constant_term_identity(dyson, n, k)")
		}
		n, err := parsePositiveSelbergInt(args[0], "Dyson variable count n")
		if err != nil {
			return "", err
		}
		k, err := parseNonNegativeIntArg(args[1], "Dyson exponent k")
		if err != nil {
			return "", err
		}
		value := new(big.Rat).SetInt(factorialBig(n * k))
		den := factorialBig(k)
		for i := 0; i < n; i++ {
			value.Quo(value, new(big.Rat).SetInt(den))
		}
		return strings.Join([]string{
			"identity = Dyson constant-term identity",
			fmt.Sprintf("n = %d", n),
			fmt.Sprintf("k = %d", k),
			"constant_term = CT prod_{1<=l,j<=n,l!=j}(1-z_l/z_j)^k",
			"formula = Gamma(1+k*n)/Gamma(1+k)^n = (k*n)!/(k!)^n",
			"exact_value = " + formatBigRat(value),
			"assumptions = n positive integer, k nonnegative integer",
			"source = Andrews-Askey-Roy, Special Functions, Equation 8.8.1",
		}, "\n"), nil
	case "good", "dyson_general":
		a, err := parseConstantTermIndexList(args, "Good/Dyson exponents")
		if err != nil {
			return "", err
		}
		sum := 0
		value := new(big.Rat).SetInt64(1)
		for _, v := range a {
			sum += v
			value.Quo(value, new(big.Rat).SetInt(factorialBig(v)))
		}
		value.Mul(value, new(big.Rat).SetInt(factorialBig(sum)))
		return strings.Join([]string{
			"identity = Good's proof of Dyson's conjecture",
			"exponents = [" + joinInts(a) + "]",
			"constant_term = CT prod_{j,l,j!=l}(1-z_j/z_l)^(a_j)",
			"formula = (sum_j a_j)!/prod_j a_j!",
			"exact_value = " + formatBigRat(value),
			"assumptions = all a_j are nonnegative integers",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 8.8.1",
		}, "\n"), nil
	case "morris":
		if len(args) != 4 {
			return "", fmt.Errorf("usage: constant_term_identity(morris, n, p, q, r)")
		}
		n, err := parsePositiveSelbergInt(args[0], "Morris variable count n")
		if err != nil {
			return "", err
		}
		p, err := parseNonNegativeIntArg(args[1], "Morris p")
		if err != nil {
			return "", err
		}
		q, err := parseNonNegativeIntArg(args[2], "Morris q")
		if err != nil {
			return "", err
		}
		r, err := parseNonNegativeIntArg(args[3], "Morris r")
		if err != nil {
			return "", err
		}
		value := new(big.Rat).SetInt64(1)
		for j := 1; j <= n; j++ {
			num := new(big.Int).Mul(factorialBig(p+q+(j-1)*r), factorialBig(j*r))
			den := new(big.Int).Mul(factorialBig(p+(j-1)*r), factorialBig(q+(j-1)*r))
			den.Mul(den, factorialBig(r))
			value.Mul(value, new(big.Rat).SetFrac(num, den))
		}
		return strings.Join([]string{
			"identity = Morris constant-term identity",
			fmt.Sprintf("n = %d", n),
			fmt.Sprintf("parameters = p=%d, q=%d, r=%d", p, q, r),
			"constant_term = CT prod_i(1-z_i)^p*(1-1/z_i)^q * prod_{j!=k}(1-z_j/z_k)^r",
			"formula = prod_{j=1}^n ((p+q+(j-1)r)!*(j*r)!)/((p+(j-1)r)!*(q+(j-1)r)!*r!)",
			"exact_value = " + formatBigRat(value),
			"assumptions = n positive integer; p,q,r nonnegative integers",
			"source = Andrews-Askey-Roy, Special Functions, Equation 8.8.2",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported constant-term identity %q", kindRaw)
	}
}

// HasseDavenportDataString reports the Hasse-Davenport lift relation for
// finite fields and its trace/norm character assumptions.
func HasseDavenportDataString(qExpr, sExpr string, chiExpr ...string) (string, error) {
	q, err := parsePositiveIntBigExpr(qExpr, "finite-field size q")
	if err != nil {
		return "", err
	}
	if q.Cmp(big.NewInt(2)) < 0 {
		return "", fmt.Errorf("finite-field size q must be at least 2")
	}
	if ok, err := isPrimePower(q); err != nil {
		return "", err
	} else if !ok {
		return "", fmt.Errorf("finite-field size q must be a prime power")
	}
	s, err := parsePositiveSelbergInt(sExpr, "extension degree s")
	if err != nil {
		return "", err
	}
	chi := "chi"
	if len(chiExpr) > 1 {
		return "", fmt.Errorf("usage: hasse_davenport_data(q, s[, chi])")
	}
	if len(chiExpr) == 1 {
		chi = strings.TrimSpace(chiExpr[0])
		if chi == "" {
			chi = "chi"
		}
	}
	return strings.Join([]string{
		"identity = Hasse-Davenport relation",
		"base_field = F_" + q.String(),
		fmt.Sprintf("extension = F_(%s^%d)", q.String(), s),
		"additive_character = psi(alpha)=zeta_p^Tr_{F/F_p}(alpha)",
		"lifted_characters = " + chi + "'=" + chi + " o Norm_{F_s/F}; psi'=psi o Trace_{F_s/F}",
		"relation = -g(" + chi + "') = (-g(" + chi + "))^" + fmt.Sprintf("%d", s),
		"equivalent = g(" + chi + "') = (-1)^(" + fmt.Sprintf("%d", s-1) + ")*g(" + chi + ")^" + fmt.Sprintf("%d", s),
		"assumptions = " + chi + " is a nontrivial multiplicative character on F_q; psi is the canonical nontrivial additive character",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 8.10.4",
	}, "\n"), nil
}

// FiniteFieldSelbergDataString returns Anderson's finite-field Selberg analog
// in terms of the source's gstar(alpha)=q/g(-alpha).
func FiniteFieldSelbergDataString(qExpr, nExpr, alphaExpr, betaExpr, gammaExpr string) (string, error) {
	q, err := parsePositiveIntBigExpr(qExpr, "finite-field size q")
	if err != nil {
		return "", err
	}
	if q.Bit(0) == 0 {
		return "", fmt.Errorf("finite-field Selberg theorem assumes q is odd")
	}
	if ok, err := isPrimePower(q); err != nil {
		return "", err
	} else if !ok {
		return "", fmt.Errorf("finite-field size q must be an odd prime power")
	}
	if !q.IsInt64() {
		return "", fmt.Errorf("finite-field size q is too large for integer hypothesis verification")
	}
	qInt := int(q.Int64())
	n, err := parsePositiveSelbergInt(nExpr, "Selberg degree n")
	if err != nil {
		return "", err
	}
	alpha, err := parseIntegerForFiniteField(alphaExpr, "alpha")
	if err != nil {
		return "", err
	}
	beta, err := parseIntegerForFiniteField(betaExpr, "beta")
	if err != nil {
		return "", err
	}
	gamma, err := parseIntegerForFiniteField(gammaExpr, "gamma")
	if err != nil {
		return "", err
	}
	if err := verifyFiniteFieldSelbergHypotheses(qInt, n, alpha, beta, gamma); err != nil {
		return "", err
	}
	factors := make([]string, 0, n)
	for j := 0; j < n; j++ {
		num := fmt.Sprintf("gstar(%d)*gstar(%d)*gstar(%d)", alpha+j*gamma, beta+j*gamma, (j+1)*gamma)
		den := fmt.Sprintf("gstar(%d)*gstar(%d)", alpha+beta+(n-1+j)*gamma, gamma)
		factors = append(factors, "("+num+")/("+den+")")
	}
	return strings.Join([]string{
		"sum = finite-field Selberg analog",
		"field = F_" + q.String(),
		fmt.Sprintf("n = %d", n),
		fmt.Sprintf("parameters = alpha=%d, beta=%d, gamma=%d", alpha, beta, gamma),
		"definition = S_n(alpha,beta,gamma)=sum_{monic deg n f} chi((-1)^(n*alpha)*f(0)^alpha*f(1)^beta*Delta_f^gamma)*delta(Delta_f)",
		"delta = quadratic character chi^((q-1)/2)",
		"gstar(a) = q/g(-a), with g(a)=sum_{x in F_q} chi(x)^a*psi(x) and period q-1",
		"value = " + productFactors(factors, "1"),
		"hypotheses_verified = none of alpha+j*gamma, beta+j*gamma, or (j+1)*gamma is divisible by q-1 for the required ranges",
		"assumptions = q odd prime power; chi multiplicative character of F_q; psi nontrivial additive character; discriminants and resultants as in the source theorem",
		"source = Andrews-Askey-Roy, Special Functions, Theorem 8.11.2",
	}, "\n"), nil
}

func newPrimeFieldCharacterModel(pExpr string) (*primeFieldCharacterModel, error) {
	pBig, err := parsePositiveIntBigExpr(pExpr, "prime-field characteristic p")
	if err != nil {
		return nil, err
	}
	if !pBig.IsInt64() {
		return nil, fmt.Errorf("prime-field characteristic is too large")
	}
	p64 := uint64(pBig.Int64())
	if p64 < 3 || p64%2 == 0 || !isPrimeUint64(p64) {
		return nil, fmt.Errorf("prime-field characteristic p must be an odd prime")
	}
	g, err := primitiveRootModPrime(p64)
	if err != nil {
		return nil, err
	}
	p := int(p64)
	logs := make([]int, p)
	for i := range logs {
		logs[i] = -1
	}
	value := 1
	for exponent := 0; exponent < p-1; exponent++ {
		logs[value] = exponent
		value = (value * int(g)) % p
	}
	return &primeFieldCharacterModel{
		p:             p,
		order:         p - 1,
		primitiveRoot: int(g),
		logByValue:    logs,
	}, nil
}

func parseModularIndex(expr string, modulus int, what string) (int, error) {
	n, err := parseIntBigExpr(expr, what)
	if err != nil {
		return 0, err
	}
	if !n.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return modInt(int(n.Int64()), modulus), nil
}

func (m *primeFieldCharacterModel) gaussTerms(chi, psi int) []string {
	terms := make([]string, 0, m.p-1)
	for x := 1; x < m.p; x++ {
		chiExp := modInt(chi*m.logByValue[x], m.order)
		psiExp := modInt(psi*x, m.p)
		terms = append(terms, formatRootUnityTerm([]rootUnityFactor{
			{name: fmt.Sprintf("omega_%d", m.order), exponent: chiExp},
			{name: fmt.Sprintf("zeta_%d", m.p), exponent: psiExp},
		}))
	}
	if len(terms) == 0 {
		return []string{"0"}
	}
	return terms
}

func (m *primeFieldCharacterModel) jacobiTerms(chi, eta int) []string {
	terms := make([]string, 0, m.p-2)
	for x := 0; x < m.p; x++ {
		y := modInt(1-x, m.p)
		if x == 0 || y == 0 {
			continue
		}
		exp := modInt(chi*m.logByValue[x]+eta*m.logByValue[y], m.order)
		terms = append(terms, formatRootUnityTerm([]rootUnityFactor{{name: fmt.Sprintf("omega_%d", m.order), exponent: exp}}))
	}
	if len(terms) == 0 {
		return []string{"0"}
	}
	return terms
}

func gaussSumReductionLines(model *primeFieldCharacterModel, chi, psi int) []string {
	switch {
	case psi == 0 && chi == 0:
		return []string{
			fmt.Sprintf("exact_value = %d", model.order),
			"verification = identity multiplicative character over F_p^* has p-1 nonzero terms",
		}
	case psi == 0:
		return []string{
			"exact_value = 0",
			"verification = nontrivial multiplicative character orthogonality, Theorem 1.10.4",
		}
	case chi == 0:
		return []string{
			"exact_value = -1",
			"verification = nontrivial additive character sums to 0 over F_p, then the x=0 term is omitted",
		}
	default:
		jLog := model.logByValue[psi]
		scaleExp := modInt(-chi*jLog, model.order)
		return []string{
			"reduction = g_j(chi_i) = conjugate(chi_i(j))*g_1(chi_i)",
			fmt.Sprintf("scale = conjugate(chi_%d(%d)) = %s", chi, psi, formatRootUnityTerm([]rootUnityFactor{{name: fmt.Sprintf("omega_%d", model.order), exponent: scaleExp}})),
			fmt.Sprintf("exact_value = %s*g_1(chi_%d)", formatRootUnityTerm([]rootUnityFactor{{name: fmt.Sprintf("omega_%d", model.order), exponent: scaleExp}}), chi),
			fmt.Sprintf("magnitude_certificate = |g_1(chi_%d)| = sqrt(%d) for nontrivial chi_%d", chi, model.p, chi),
		}
	}
}

func jacobiSumReductionLines(model *primeFieldCharacterModel, chi, eta, product int) []string {
	switch {
	case chi == 0 && eta == 0:
		return []string{
			fmt.Sprintf("exact_value = %d", model.p-2),
			"verification = x and 1-x must both be nonzero, leaving p-2 identity terms",
		}
	case chi == 0 || eta == 0:
		return []string{
			"exact_value = -1",
			"verification = sum of the nontrivial character over F_p^* is 0 and one nonzero value is excluded",
		}
	case product == 0:
		exp := modInt(chi*model.logByValue[model.p-1], model.order)
		return []string{
			fmt.Sprintf("exact_value = -chi_%d(-1) = -%s", chi, formatRootUnityTerm([]rootUnityFactor{{name: fmt.Sprintf("omega_%d", model.order), exponent: exp}})),
			"verification = Jacobi inverse-character identity J(chi,chi^-1)=-chi(-1)",
		}
	default:
		return []string{
			fmt.Sprintf("beta_analog = J(chi_%d, chi_%d) = g(chi_%d)*g(chi_%d)/g(chi_%d)", chi, eta, chi, eta, product),
			fmt.Sprintf("magnitude_certificate = |J(chi_%d,chi_%d)| = sqrt(%d) when chi, eta, and chi*eta are nontrivial", chi, eta, model.p),
			"verification = theorem applies because product_character is nontrivial",
		}
	}
}

type rootUnityFactor struct {
	name     string
	exponent int
}

func formatRootUnityTerm(factors []rootUnityFactor) string {
	parts := make([]string, 0, len(factors))
	for _, factor := range factors {
		if factor.exponent == 0 {
			continue
		}
		if factor.exponent == 1 {
			parts = append(parts, factor.name)
		} else {
			parts = append(parts, fmt.Sprintf("%s^%d", factor.name, factor.exponent))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

func parseConstantTermIndexList(args []string, what string) ([]int, error) {
	if len(args) == 0 {
		return nil, fmt.Errorf("%s requires at least one exponent", what)
	}
	raw := args
	if len(args) == 1 && strings.HasPrefix(strings.TrimSpace(args[0]), "[") {
		parts, err := parseBracketCSVList(args[0])
		if err != nil {
			return nil, err
		}
		raw = parts
	}
	out := make([]int, 0, len(raw))
	for i, item := range raw {
		value, err := parseNonNegativeIntArg(item, fmt.Sprintf("%s[%d]", what, i))
		if err != nil {
			return nil, err
		}
		out = append(out, value)
	}
	return out, nil
}

func verifyFiniteFieldSelbergHypotheses(q, n, alpha, beta, gamma int) error {
	period := q - 1
	for j := 0; j < n; j++ {
		tests := []struct {
			name  string
			value int
		}{
			{name: fmt.Sprintf("alpha+%d*gamma", j), value: alpha + j*gamma},
			{name: fmt.Sprintf("beta+%d*gamma", j), value: beta + j*gamma},
			{name: fmt.Sprintf("%d*gamma", j+1), value: (j + 1) * gamma},
		}
		for _, test := range tests {
			if modInt(test.value, period) == 0 {
				return fmt.Errorf("finite-field Selberg hypothesis failed: %s is divisible by q-1=%d", test.name, period)
			}
		}
	}
	return nil
}

func parseIntegerForFiniteField(expr, what string) (int, error) {
	value, err := parseIntBigExpr(expr, what)
	if err != nil {
		return 0, err
	}
	if !value.IsInt64() {
		return 0, fmt.Errorf("%s is too large", what)
	}
	return int(value.Int64()), nil
}

func isPrimePower(n *big.Int) (bool, error) {
	if n == nil || n.Cmp(big.NewInt(2)) < 0 {
		return false, nil
	}
	factors, err := positiveIntFactorizationBig(n)
	if err != nil {
		return false, err
	}
	return len(factors) == 1, nil
}

func joinInts(values []int) string {
	parts := make([]string, len(values))
	for i, value := range values {
		parts[i] = fmt.Sprintf("%d", value)
	}
	return strings.Join(parts, ", ")
}

func formatBigRat(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

func modInt(value, modulus int) int {
	if modulus <= 0 {
		return value
	}
	out := value % modulus
	if out < 0 {
		out += modulus
	}
	return out
}
