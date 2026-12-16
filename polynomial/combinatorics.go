package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

func FactorialString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "factorial n")
	if err != nil {
		return "", err
	}
	return factorialBigInt(n).String(), nil
}

func ChooseString(nExpr, kExpr string) (string, error) {
	n, k, err := parseCombinatoricsPair(nExpr, kExpr, "choose")
	if err != nil {
		return "", err
	}
	return binomialCombinatorics(n, k).String(), nil
}

func BinomialString(nExpr, kExpr string) (string, error) {
	return ChooseString(nExpr, kExpr)
}

func PermutationCountString(nExpr, kExpr string) (string, error) {
	n, k, err := parseCombinatoricsPair(nExpr, kExpr, "permutation_count")
	if err != nil {
		return "", err
	}
	if k > n {
		return "0", nil
	}
	out := big.NewInt(1)
	for i := 0; i < k; i++ {
		out.Mul(out, big.NewInt(int64(n-i)))
	}
	return out.String(), nil
}

func CombinationCountString(nExpr, kExpr string) (string, error) {
	return ChooseString(nExpr, kExpr)
}

func PartitionNumberString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "partition_number n")
	if err != nil {
		return "", err
	}
	return partitionNumberCombinatorics(n).String(), nil
}

func IntegerPartitionsString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "integer_partitions n")
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"count = "+partitionNumberCombinatorics(n).String(),
		"generating_function = product_{m>=1} 1/(1 - x^m)",
		"recurrence = p(0)=1; p(n)=sum_{k!=0} (-1)^(k-1)*p(n-k*(3*k-1)/2)",
	), nil
}

func BellNumberString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "bell_number n")
	if err != nil {
		return "", err
	}
	return bellNumberCombinatorics(n).String(), nil
}

func CatalanNumberString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "catalan_number n")
	if err != nil {
		return "", err
	}
	out := binomialCombinatorics(2*n, n)
	out.Quo(out, big.NewInt(int64(n+1)))
	return out.String(), nil
}

func Stirling1String(nExpr, kExpr string) (string, error) {
	n, k, err := parseCombinatoricsPair(nExpr, kExpr, "stirling1")
	if err != nil {
		return "", err
	}
	return stirlingFirstCombinatorics(n, k, true).String(), nil
}

func Stirling1UnsignedString(nExpr, kExpr string) (string, error) {
	n, k, err := parseCombinatoricsPair(nExpr, kExpr, "stirling1_unsigned")
	if err != nil {
		return "", err
	}
	return stirlingFirstCombinatorics(n, k, false).String(), nil
}

func Stirling2String(nExpr, kExpr string) (string, error) {
	n, k, err := parseCombinatoricsPair(nExpr, kExpr, "stirling2")
	if err != nil {
		return "", err
	}
	return stirlingSecondCombinatorics(n, k).String(), nil
}

func DerangementsString(nExpr string) (string, error) {
	n, err := parseNonNegativeIntExpr(nExpr, "derangements n")
	if err != nil {
		return "", err
	}
	return derangementsCombinatorics(n).String(), nil
}

func CombinatoricsDataString(topicExpr string) (string, error) {
	topic := strings.ToLower(strings.Trim(strings.TrimSpace(topicExpr), "\"'`"))
	switch topic {
	case "factorial", "factorials":
		return formatBlumFields(
			"object = factorial",
			"definition = n! = product_{j=1}^n j",
			"recurrence = a(0)=1; a(n)=n*a(n-1)",
			"ordinary_generating_function = sum_{n>=0} n!*x^n (formal)",
		), nil
	case "choose", "binomial", "binomial_coefficient":
		return formatBlumFields(
			"object = binomial coefficient",
			"definition = C(n,k)=n!/(k!*(n-k)!)",
			"recurrence = C(n,k)=C(n-1,k-1)+C(n-1,k)",
			"generating_function = sum_k C(n,k)*x^k = (1+x)^n",
		), nil
	case "partition", "partitions", "integer_partitions", "partition_number":
		return formatBlumFields(
			"object = integer partitions",
			"definition = p(n) counts unordered sums of positive integers equal to n",
			"generating_function = sum_{n>=0} p(n)*x^n = product_{m>=1} 1/(1-x^m)",
			"recurrence = Euler pentagonal recurrence",
		), nil
	case "bell", "bell_number", "bell_numbers":
		return formatBlumFields(
			"object = Bell numbers",
			"definition = B_n counts set partitions of an n-element set",
			"recurrence = B_{n+1}=sum_{k=0}^n C(n,k)*B_k",
			"exponential_generating_function = exp(exp(x)-1)",
		), nil
	case "catalan", "catalan_number", "catalan_numbers":
		return formatBlumFields(
			"object = Catalan numbers",
			"definition = C_n=(1/(n+1))*binomial(2n,n)",
			"recurrence = C_0=1; C_{n+1}=sum_{i=0}^n C_i*C_{n-i}",
			"generating_function = (1 - sqrt(1-4*x))/(2*x)",
		), nil
	case "stirling1", "stirling_first":
		return formatBlumFields(
			"object = signed Stirling numbers of the first kind",
			"definition = s(n,k) are coefficients of falling factorial x_(n)",
			"recurrence = s(n,k)=s(n-1,k-1)-(n-1)*s(n-1,k)",
		), nil
	case "stirling2", "stirling_second":
		return formatBlumFields(
			"object = Stirling numbers of the second kind",
			"definition = S(n,k) counts partitions of n labelled objects into k nonempty blocks",
			"recurrence = S(n,k)=S(n-1,k-1)+k*S(n-1,k)",
			"exponential_generating_function = (exp(x)-1)^k/k!",
		), nil
	case "derangement", "derangements":
		return formatBlumFields(
			"object = derangements",
			"definition = !n counts permutations of n objects with no fixed points",
			"recurrence = !0=1; !1=0; !n=(n-1)*(!(n-1)+!(n-2))",
			"formula = !n = n!*sum_{j=0}^n (-1)^j/j!",
		), nil
	default:
		return "", fmt.Errorf("unknown combinatorics topic %q", topicExpr)
	}
}

func parseCombinatoricsPair(nExpr, kExpr, what string) (int, int, error) {
	n, err := parseNonNegativeIntExpr(nExpr, what+" n")
	if err != nil {
		return 0, 0, err
	}
	k, err := parseNonNegativeIntExpr(kExpr, what+" k")
	if err != nil {
		return 0, 0, err
	}
	return n, k, nil
}

func binomialCombinatorics(n, k int) *big.Int {
	if k < 0 || n < 0 || k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(int64(n), int64(k))
}

func partitionNumberCombinatorics(n int) *big.Int {
	p := make([]*big.Int, n+1)
	for i := range p {
		p[i] = big.NewInt(0)
	}
	p[0].SetInt64(1)
	for part := 1; part <= n; part++ {
		for total := part; total <= n; total++ {
			p[total].Add(p[total], p[total-part])
		}
	}
	return new(big.Int).Set(p[n])
}

func bellNumberCombinatorics(n int) *big.Int {
	bell := make([]*big.Int, n+1)
	for i := range bell {
		bell[i] = big.NewInt(0)
	}
	bell[0].SetInt64(1)
	for m := 0; m < n; m++ {
		next := big.NewInt(0)
		for k := 0; k <= m; k++ {
			term := new(big.Int).Mul(binomialCombinatorics(m, k), bell[k])
			next.Add(next, term)
		}
		bell[m+1] = next
	}
	return new(big.Int).Set(bell[n])
}

func stirlingFirstCombinatorics(n, k int, signed bool) *big.Int {
	if k > n {
		return big.NewInt(0)
	}
	prev := make([]*big.Int, k+2)
	for i := range prev {
		prev[i] = big.NewInt(0)
	}
	prev[0].SetInt64(1)
	for m := 1; m <= n; m++ {
		next := make([]*big.Int, k+2)
		for i := range next {
			next[i] = big.NewInt(0)
		}
		maxJ := m
		if maxJ > k {
			maxJ = k
		}
		for j := 1; j <= maxJ; j++ {
			next[j].Set(prev[j-1])
			term := new(big.Int).Mul(big.NewInt(int64(m-1)), prev[j])
			if signed {
				next[j].Sub(next[j], term)
			} else {
				next[j].Add(next[j], term)
			}
		}
		prev = next
	}
	return new(big.Int).Set(prev[k])
}

func stirlingSecondCombinatorics(n, k int) *big.Int {
	if k > n {
		return big.NewInt(0)
	}
	prev := make([]*big.Int, k+2)
	for i := range prev {
		prev[i] = big.NewInt(0)
	}
	prev[0].SetInt64(1)
	for m := 1; m <= n; m++ {
		next := make([]*big.Int, k+2)
		for i := range next {
			next[i] = big.NewInt(0)
		}
		maxJ := m
		if maxJ > k {
			maxJ = k
		}
		for j := 1; j <= maxJ; j++ {
			next[j].Set(prev[j-1])
			term := new(big.Int).Mul(big.NewInt(int64(j)), prev[j])
			next[j].Add(next[j], term)
		}
		prev = next
	}
	return new(big.Int).Set(prev[k])
}

func derangementsCombinatorics(n int) *big.Int {
	if n == 0 {
		return big.NewInt(1)
	}
	if n == 1 {
		return big.NewInt(0)
	}
	prev2 := big.NewInt(1)
	prev1 := big.NewInt(0)
	for m := 2; m <= n; m++ {
		sum := new(big.Int).Add(prev1, prev2)
		cur := new(big.Int).Mul(big.NewInt(int64(m-1)), sum)
		prev2, prev1 = prev1, cur
	}
	return new(big.Int).Set(prev1)
}
