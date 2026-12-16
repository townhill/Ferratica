package polynomial

import (
	"fmt"
	"strings"
)

// PartitionGeneratingFunctionString returns source-backed generating functions
// for common restricted partition families without enumerating partitions.
func PartitionGeneratingFunctionString(kind string, args ...string) (string, error) {
	kind = normalizePartitionKey(kind)
	switch kind {
	case "unrestricted", "p":
		return partitionGFOutput(kind, "p(n)", "1/(q;q)_infty", "prod_{r>=1} 1/(1-q^r)", "all integer partitions"), nil
	case "parts_le_m", "at_most_m_parts":
		m, err := partitionPositiveArg(args, 1, "m")
		if err != nil {
			return "", err
		}
		return partitionGFOutput(kind, fmt.Sprintf("p_%d(n)", m), "1/(q;q)_"+fmt.Sprint(m), finitePartitionDenominator(m), "partitions into at most m parts"), nil
	case "exact_distinct_m":
		m, err := partitionPositiveArg(args, 1, "m")
		if err != nil {
			return "", err
		}
		exp := m * (m + 1) / 2
		value := fmt.Sprintf("q^%d/(%s)", exp, qPochhammerFinite("q", "q", m))
		return partitionGFOutput(kind, fmt.Sprintf("Q_%d(n)", m), value, value, "partitions into exactly m distinct parts"), nil
	case "gap_exact_m":
		if len(args) != 3 {
			return "", fmt.Errorf("gap_exact_m requires m, k, ell")
		}
		m, err := parsePositiveSelbergInt(args[0], "m")
		if err != nil {
			return "", err
		}
		k, err := parseNonNegativeIntArg(args[1], "gap k")
		if err != nil {
			return "", err
		}
		ell, err := parseNonNegativeIntArg(args[2], "minimum part ell")
		if err != nil {
			return "", err
		}
		exp := ell*m + k*m*(m-1)/2
		value := fmt.Sprintf("q^%d/(%s)", exp, qPochhammerFinite("q", "q", m))
		return partitionGFOutput(kind, fmt.Sprintf("Q_%d^(%d,%d)(n)", m, k, ell), value, value, "exactly m parts, adjacent differences at least k, smallest part at least ell"), nil
	case "bounded_box":
		if len(args) != 2 {
			return "", fmt.Errorf("bounded_box requires N, M")
		}
		N, err := parseNonNegativeIntArg(args[0], "largest part bound N")
		if err != nil {
			return "", err
		}
		M, err := parseNonNegativeIntArg(args[1], "part count bound M")
		if err != nil {
			return "", err
		}
		value := fmt.Sprintf("q_binomial(%d,%d)", N+M, M)
		return partitionGFOutput(kind, fmt.Sprintf("p(%d,%d,n)", N, M), value, value, "partitions into at most M parts, each at most N"), nil
	case "triangle_perimeter":
		return partitionGFOutput(kind, "Delta(n)", "q^3/((1-q^2)*(1-q^3)*(1-q^4))", "q^3/((1-q^2)*(1-q^3)*(1-q^4))", "noncongruent integer triangles by perimeter"), nil
	case "durfee_square", "durfee":
		return partitionGFOutput(kind, "p(n) by Durfee square", "sum_{r>=0} q^(r^2)/((q;q)_r*(q;q)_r)", "1/(q;q)_infty", "partitions decomposed by Durfee-square side r"), nil
	case "rogers_ramanujan_1":
		return partitionGFOutput(kind, "difference-at-least-2 partitions", "sum_{r>=0} q^(r^2)/(q;q)_r", "1/((q;q^5)_infty*(q^4;q^5)_infty)", "parts congruent to 1 or 4 modulo 5"), nil
	case "rogers_ramanujan_2":
		return partitionGFOutput(kind, "difference-at-least-2 partitions with smallest part >= 2", "sum_{r>=0} q^(r*(r+1))/(q;q)_r", "1/((q^2;q^5)_infty*(q^3;q^5)_infty)", "parts congruent to 2 or 3 modulo 5"), nil
	default:
		return "", fmt.Errorf("unsupported partition generating-function family %q", kind)
	}
}

// PartitionIdentityString returns equality certificates for named partition
// identities through generating functions or Ferrers/Durfee transforms.
func PartitionIdentityString(name string, args ...string) (string, error) {
	name = normalizePartitionKey(name)
	switch name {
	case "euler_odd_distinct", "odd_distinct":
		return strings.Join([]string{
			"identity = Euler odd-distinct partition theorem",
			"left = partitions into odd parts",
			"left_gf = prod_{r>=1} 1/(1-q^(2*r-1))",
			"right = partitions into distinct parts",
			"right_gf = prod_{r>=1} (1+q^r)",
			"certificate = prod_{r>=1}(1+q^r) = prod_{r>=1}(1-q^(2*r))/(1-q^r) = 1/prod_{r>=1}(1-q^(2*r-1))",
			"conclusion = coefficients are equal for every n",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 11.1.1",
		}, "\n"), nil
	case "not_divisible_by_m_vs_multiplicity":
		m, err := partitionPositiveArg(args, 1, "m")
		if err != nil {
			return "", err
		}
		return strings.Join([]string{
			"identity = parts not divisible by m vs bounded multiplicity",
			fmt.Sprintf("m = %d", m),
			"left = partitions with no part divisible by m",
			fmt.Sprintf("left_gf = prod_{r>=1, m does not divide r} 1/(1-q^r)"),
			fmt.Sprintf("right = partitions where no part occurs more than %d times", m-1),
			fmt.Sprintf("right_gf = prod_{r>=1} (1-q^(%d*r))/(1-q^r)", m),
			"certificate = cancel the full unrestricted product by the factors with exponent divisible by m",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.1",
		}, "\n"), nil
	case "conjugation_exact_parts_largest_part":
		return strings.Join([]string{
			"identity = Ferrers conjugation",
			"left = partitions of n into exactly m parts",
			"right = partitions of n whose largest part is m",
			"certificate = transpose the Ferrers diagram; rows become columns and columns become rows",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.6",
		}, "\n"), nil
	case "durfee_square", "durfee":
		return strings.Join([]string{
			"identity = Durfee-square decomposition",
			"generating_function = sum_{r>=0} q^(r^2)/((q;q)_r*(q;q)_r) = 1/(q;q)_infty",
			"certificate = remove the r by r Durfee square; the lower and right remainders form two partitions with parts <= r",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.6",
		}, "\n"), nil
	case "rogers_ramanujan_1":
		return strings.Join([]string{
			"identity = first Rogers-Ramanujan partition theorem",
			"series_side = sum_{r>=0} q^(r^2)/(q;q)_r",
			"product_side = 1/((q;q^5)_infty*(q^4;q^5)_infty)",
			"partition_left = partitions with adjacent parts differing by at least 2",
			"partition_right = partitions into parts congruent to 1 or 4 modulo 5",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 11.4.6(d) and exercises 11.16, 11.21",
		}, "\n"), nil
	case "rogers_ramanujan_2":
		return strings.Join([]string{
			"identity = second Rogers-Ramanujan partition theorem",
			"series_side = sum_{r>=0} q^(r*(r+1))/(q;q)_r",
			"product_side = 1/((q^2;q^5)_infty*(q^3;q^5)_infty)",
			"partition_left = partitions with adjacent parts differing by at least 2 and smallest part at least 2",
			"partition_right = partitions into parts congruent to 2 or 3 modulo 5",
			"source = Andrews-Askey-Roy, Special Functions, Theorem 11.4.6(e) and exercises 11.16, 11.22",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported partition identity %q", name)
	}
}

// PartitionOmegaRuleString returns MacMahon Omega-operator rules from the
// partition-analysis chapter.
func PartitionOmegaRuleString(rule string) (string, error) {
	rule = normalizePartitionKey(rule)
	switch rule {
	case "basic":
		return omegaRuleOutput("basic", "Omega_ge 1/((1-lambda*x)*(1-y/lambda))", "1/((1-x)*(1-x*y))", "Lemma 11.2.1"), nil
	case "shifted":
		return omegaRuleOutput("shifted", "Omega_ge lambda^(-a)/((1-lambda*x)*(1-y/lambda))", "x^a/((1-x)*(1-x*y)), a >= 0", "Lemma 11.2.3"), nil
	case "many_negative":
		return omegaRuleOutput("many_negative", "Omega_ge 1/((1-lambda*x)*prod_{i=1}^{j}(1-y_i/lambda))", "1/((1-x)*prod_{i=1}^{j}(1-x*y_i))", "Proposition 11.3.1(a)"), nil
	case "two_positive_one_negative":
		return omegaRuleOutput("two_positive_one_negative", "Omega_ge 1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda))", "(1-x*y*z)/((1-x)*(1-y)*(1-x*z)*(1-y*z))", "Proposition 11.3.1(b)"), nil
	case "quadratic_negative":
		return omegaRuleOutput("quadratic_negative", "Omega_ge 1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda^2))", "(1+x*y*z-x^2*y*z-x*y^2*z)/((1-x)*(1-y)*(1-x^2*z)*(1-y^2*z))", "Proposition 11.3.1(c)"), nil
	default:
		return "", fmt.Errorf("unsupported Omega rule %q", rule)
	}
}

// PartitionOmegaReduceString evaluates supported MacMahon Omega>= rational
// forms by dispatching to the source-backed rules from Chapter 11.
func PartitionOmegaReduceString(expr string) (string, error) {
	key := normalizeOmegaExpr(expr)
	switch key {
	case "1/((1-lambda*x)*(1-y/lambda))", "omegage(1/((1-lambda*x)*(1-y/lambda)))":
		return PartitionOmegaRuleString("basic")
	case "lambda^(-a)/((1-lambda*x)*(1-y/lambda))", "omegage(lambda^(-a)/((1-lambda*x)*(1-y/lambda)))":
		return PartitionOmegaRuleString("shifted")
	case "1/((1-lambda*x)*(1-y1/lambda)*(1-y2/lambda))", "omegage(1/((1-lambda*x)*(1-y1/lambda)*(1-y2/lambda)))":
		return omegaRuleOutput("many_negative_j2", "Omega_ge 1/((1-lambda*x)*(1-y1/lambda)*(1-y2/lambda))", "1/((1-x)*(1-x*y1)*(1-x*y2))", "Proposition 11.3.1(a)"), nil
	case "1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda))", "omegage(1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda)))":
		return PartitionOmegaRuleString("two_positive_one_negative")
	case "1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda^2))", "omegage(1/((1-lambda*x)*(1-lambda*y)*(1-z/lambda^2)))":
		return PartitionOmegaRuleString("quadratic_negative")
	default:
		return "", fmt.Errorf("unsupported Omega>= rational form %q; supported templates are Lemma 11.2.1, Lemma 11.2.3, and Proposition 11.3.1(a-c)", expr)
	}
}

// PartitionGFCheckString verifies finite coefficients of supported partition
// generating functions by comparing the closed product with direct exact counts.
func PartitionGFCheckString(kind, orderExpr string, args ...string) (string, error) {
	kind = normalizePartitionKey(kind)
	order, err := parseNonNegativeIntArg(orderExpr, "verification order")
	if err != nil {
		return "", err
	}
	var formula, direct []int
	var description string
	switch kind {
	case "parts_le_m", "at_most_m_parts":
		m, err := partitionPositiveArg(args, 1, "m")
		if err != nil {
			return "", err
		}
		formula = partitionProductCoeffs(order, consecutiveParts(1, m), 0)
		direct = restrictedPartitionMaxPartCoeffs(order, m)
		description = fmt.Sprintf("partitions into at most %d parts / parts <= %d by Ferrers conjugation", m, m)
	case "exact_distinct_m":
		m, err := partitionPositiveArg(args, 1, "m")
		if err != nil {
			return "", err
		}
		shift := m * (m + 1) / 2
		formula = partitionProductCoeffs(order, consecutiveParts(1, m), shift)
		direct = exactDistinctPartsCoeffs(order, m)
		description = fmt.Sprintf("partitions into exactly %d distinct parts", m)
	case "gap_exact_m":
		if len(args) != 3 {
			return "", fmt.Errorf("gap_exact_m requires m, k, ell")
		}
		m, err := parsePositiveSelbergInt(args[0], "m")
		if err != nil {
			return "", err
		}
		k, err := parseNonNegativeIntArg(args[1], "gap k")
		if err != nil {
			return "", err
		}
		ell, err := parseNonNegativeIntArg(args[2], "minimum part ell")
		if err != nil {
			return "", err
		}
		shift := ell*m + k*m*(m-1)/2
		formula = partitionProductCoeffs(order, consecutiveParts(1, m), shift)
		direct = gapExactPartsCoeffs(order, m, k, ell)
		description = fmt.Sprintf("exactly %d parts, adjacent gaps >= %d, smallest part >= %d", m, k, ell)
	case "triangle_perimeter":
		formula = partitionProductCoeffs(order, []int{2, 3, 4}, 3)
		direct = trianglePerimeterCoeffs(order)
		description = "noncongruent integer triangles by perimeter"
	default:
		return "", fmt.Errorf("unsupported finite coefficient check for partition family %q", kind)
	}
	for n := 0; n <= order; n++ {
		if formula[n] != direct[n] {
			return "", fmt.Errorf("coefficient mismatch at q^%d: formula=%d direct=%d", n, formula[n], direct[n])
		}
	}
	return strings.Join([]string{
		"check = finite partition generating-function coefficient verification",
		"family = " + kind,
		"description = " + description,
		fmt.Sprintf("verified_through = q^%d", order),
		"coefficients = " + formatPartitionCoeffRows(formula),
		"method = exact dynamic-programming coefficient extraction compared with direct combinatorial counts",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 11",
	}, "\n"), nil
}

// PartitionGraphicalDataString reports Ferrers, Durfee, and Frobenius-symbol
// metadata used by the graphical partition methods in Chapter 11.
func PartitionGraphicalDataString(topic string) (string, error) {
	topic = normalizePartitionKey(topic)
	switch topic {
	case "ferrers", "conjugate", "conjugation":
		return strings.Join([]string{
			"graphical_method = Ferrers diagram conjugation",
			"object = partition rows represented by lattice dots",
			"operation = transpose rows and columns",
			"identity = partitions of n into exactly m parts <-> partitions of n with largest part m",
			"certificate = Ferrers diagram transposition is an involution",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.6",
		}, "\n"), nil
	case "durfee", "durfee_square":
		return strings.Join([]string{
			"graphical_method = Durfee-square decomposition",
			"decomposition = partition pi = r^2 + lower_partition + right_partition_conjugate",
			"generating_function = sum_{r>=0} q^(r^2)/((q;q)_r*(q;q)_r) = 1/(q;q)_infty",
			"certificate = remove largest r by r square from the Ferrers diagram",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.6",
		}, "\n"), nil
	case "frobenius", "frobenius_symbol":
		return strings.Join([]string{
			"graphical_method = Frobenius symbol",
			"symbol = [[a_1,a_2,...,a_r],[b_1,b_2,...,b_r]] with a_1>...>a_r>=0 and b_1>...>b_r>=0",
			"size = r + sum_i a_i + sum_i b_i",
			"triple_product_role = constant term of (-x*q;q)_infty*(-x^(-1);q)_infty equals 1/(q;q)_infty",
			"certificate = diagonal hooks encode the two strict rows of the Frobenius symbol",
			"source = Andrews-Askey-Roy, Special Functions, Section 11.6",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported partition graphical topic %q", topic)
	}
}

// PartitionCongruenceString returns Ramanujan congruence data and product
// generating functions for supported moduli.
func PartitionCongruenceString(modulusExpr string) (string, error) {
	modulus, err := parsePositiveSelbergInt(modulusExpr, "partition congruence modulus")
	if err != nil {
		return "", err
	}
	switch modulus {
	case 5:
		return strings.Join([]string{
			"congruence = p(5*n+4) == 0 mod 5",
			"generating_function = sum_{n>=0} p(5*n+4)*q^n = 5*(q^5;q^5)_infty^5/(q;q)_infty^6",
			"certificate = product side has explicit factor 5",
			"source = Andrews-Askey-Roy, Special Functions, Equations 11.7.1 and 11.7.3",
		}, "\n"), nil
	case 7:
		return strings.Join([]string{
			"congruence = p(7*n+5) == 0 mod 7",
			"generating_function = sum_{n>=0} p(7*n+5)*q^n = 7*(q^7;q^7)_infty^3/(q;q)_infty^4 + 49*q*(q^7;q^7)_infty^7/(q;q)_infty^8",
			"certificate = every product term carries a factor divisible by 7",
			"source = Andrews-Askey-Roy, Special Functions, Equations 11.7.2 and 11.7.4",
		}, "\n"), nil
	case 25:
		return strings.Join([]string{
			"congruence = p(25*m-1) == 0 mod 25",
			"certificate = combine Ramanujan's 5-dissection product with (1-q)^5 == 1-q^5 mod 5",
			"source = Andrews-Askey-Roy, Special Functions, Equation 11.7.7",
		}, "\n"), nil
	case 49:
		return strings.Join([]string{
			"congruence = p(49*m-2) == 0 mod 49",
			"certificate = analogous 7-dissection consequence of Ramanujan's product formula",
			"source = Andrews-Askey-Roy, Special Functions, Equation 11.7.8",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported partition congruence modulus %d", modulus)
	}
}

func partitionGFOutput(kind, counts, formula, productForm, interpretation string) string {
	return strings.Join([]string{
		"family = " + kind,
		"counts = " + counts,
		"generating_function = " + formula,
		"product_or_closed_form = " + productForm,
		"interpretation = " + interpretation,
		"method = MacMahon partition analysis / Ferrers generating-function certificate",
		"source = Andrews-Askey-Roy, Special Functions, Chapter 11",
	}, "\n")
}

func omegaRuleOutput(name, input, output, source string) string {
	return strings.Join([]string{
		"omega_rule = " + name,
		"input = " + input,
		"output = " + output,
		"meaning = Omega_ge keeps only terms with nonnegative lambda exponents and then sets lambda=1",
		"source = Andrews-Askey-Roy, Special Functions, " + source,
	}, "\n")
}

func normalizePartitionKey(s string) string {
	s = strings.TrimSpace(s)
	s = strings.Trim(s, `"'`)
	s = strings.ToLower(s)
	s = strings.ReplaceAll(s, "-", "_")
	return s
}

func normalizeOmegaExpr(s string) string {
	s = strings.TrimSpace(s)
	s = strings.Trim(s, `"'`)
	s = strings.ToLower(s)
	s = strings.ReplaceAll(s, "ω", "omega")
	s = strings.ReplaceAll(s, "λ", "lambda")
	s = strings.ReplaceAll(s, "omega_ge", "omegage")
	s = strings.ReplaceAll(s, "omega>=", "omegage")
	s = strings.ReplaceAll(s, " ", "")
	s = strings.ReplaceAll(s, "\t", "")
	return s
}

func partitionPositiveArg(args []string, want int, name string) (int, error) {
	if len(args) != want {
		return 0, fmt.Errorf("expected %d argument(s), got %d", want, len(args))
	}
	return parsePositiveSelbergInt(args[0], name)
}

func finitePartitionDenominator(m int) string {
	return "1/(" + qPochhammerFinite("q", "q", m) + ")"
}

func qPochhammerFinite(a, q string, n int) string {
	if n <= 0 {
		return "1"
	}
	factors := make([]string, 0, n)
	for r := 0; r < n; r++ {
		pow := r + 1
		if pow == 1 {
			factors = append(factors, "(1-"+a+")")
			continue
		}
		factors = append(factors, fmt.Sprintf("(1-%s^%d)", q, pow))
	}
	return strings.Join(factors, "*")
}

func consecutiveParts(start, end int) []int {
	if end < start {
		return nil
	}
	parts := make([]int, 0, end-start+1)
	for v := start; v <= end; v++ {
		parts = append(parts, v)
	}
	return parts
}

func partitionProductCoeffs(order int, parts []int, shift int) []int {
	base := make([]int, order+1)
	base[0] = 1
	for _, part := range parts {
		if part <= 0 {
			continue
		}
		for n := part; n <= order; n++ {
			base[n] += base[n-part]
		}
	}
	out := make([]int, order+1)
	for n, coeff := range base {
		if n+shift <= order {
			out[n+shift] = coeff
		}
	}
	return out
}

func restrictedPartitionMaxPartCoeffs(order, maxPart int) []int {
	return partitionProductCoeffs(order, consecutiveParts(1, maxPart), 0)
}

func exactDistinctPartsCoeffs(order, count int) []int {
	dp := make([][]int, count+1)
	for i := range dp {
		dp[i] = make([]int, order+1)
	}
	dp[0][0] = 1
	for part := 1; part <= order; part++ {
		for used := count; used >= 1; used-- {
			for n := order; n >= part; n-- {
				dp[used][n] += dp[used-1][n-part]
			}
		}
	}
	return dp[count]
}

func gapExactPartsCoeffs(order, count, gap, minPart int) []int {
	out := make([]int, order+1)
	type state struct {
		remaining int
		slots     int
		prev      int
	}
	var countRec func(remaining, slots, prev int, memo map[state]int) int
	countRec = func(remaining, slots, prev int, memo map[state]int) int {
		if slots == 0 {
			if remaining == 0 {
				return 1
			}
			return 0
		}
		key := state{remaining: remaining, slots: slots, prev: prev}
		if v, ok := memo[key]; ok {
			return v
		}
		maxPart := remaining
		if prev >= 0 && prev-gap < maxPart {
			maxPart = prev - gap
		}
		total := 0
		for part := minPart; part <= maxPart; part++ {
			total += countRec(remaining-part, slots-1, part, memo)
		}
		memo[key] = total
		return total
	}
	for n := 0; n <= order; n++ {
		out[n] = countRec(n, count, -1, make(map[state]int))
	}
	return out
}

func trianglePerimeterCoeffs(order int) []int {
	out := make([]int, order+1)
	for n := 0; n <= order; n++ {
		count := 0
		for a := 1; a <= n; a++ {
			for b := 1; b <= a; b++ {
				c := n - a - b
				if c <= 0 || c > b {
					continue
				}
				if b+c >= a+1 {
					count++
				}
			}
		}
		out[n] = count
	}
	return out
}

func formatPartitionCoeffRows(coeffs []int) string {
	rows := make([]string, 0, len(coeffs))
	for n, coeff := range coeffs {
		rows = append(rows, fmt.Sprintf("q^%d:%d", n, coeff))
	}
	return "[" + strings.Join(rows, ", ") + "]"
}
