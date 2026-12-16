package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	codingDefaultMaxCodewords = 65536
	codingMaxSyndromeSearch   = 200000
	codingMaxConstructColumns = 512
)

func HammingWeightString(vectorRaw string, optArgs ...string) (string, error) {
	p, err := parseCodingOptionalPrime(optArgs, 0)
	if err != nil {
		return "", err
	}
	v, err := parseCodingVector(vectorRaw, p)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%d", codingHammingWeight(v)), nil
}

func HammingDistanceString(leftRaw, rightRaw string, optArgs ...string) (string, error) {
	p, err := parseCodingOptionalPrime(optArgs, 0)
	if err != nil {
		return "", err
	}
	left, err := parseCodingVector(leftRaw, p)
	if err != nil {
		return "", fmt.Errorf("invalid left vector: %w", err)
	}
	right, err := parseCodingVector(rightRaw, p)
	if err != nil {
		return "", fmt.Errorf("invalid right vector: %w", err)
	}
	if len(left) != len(right) {
		return "", fmt.Errorf("vectors must have the same length")
	}
	dist := 0
	for i := range left {
		if left[i] != right[i] {
			dist++
		}
	}
	return fmt.Sprintf("%d", dist), nil
}

func LinearCodeEncodeString(generatorRaw, messageRaw, pRaw string) (string, error) {
	p, err := parseCodingPrime(pRaw)
	if err != nil {
		return "", err
	}
	G, err := parseCodingMatrix(generatorRaw, p)
	if err != nil {
		return "", fmt.Errorf("invalid generator matrix: %w", err)
	}
	if len(G) == 0 {
		return "", fmt.Errorf("generator matrix must be non-empty")
	}
	message, err := parseCodingVector(messageRaw, p)
	if err != nil {
		return "", fmt.Errorf("invalid message vector: %w", err)
	}
	if len(message) != len(G) {
		return "", fmt.Errorf("message length %d does not match generator row count %d", len(message), len(G))
	}
	return formatIntVector(codingVectorMatrixMul(message, G, p)), nil
}

func LinearCodeDataString(generatorRaw, pRaw string, optArgs ...string) (string, error) {
	p, err := parseCodingPrime(pRaw)
	if err != nil {
		return "", err
	}
	G, err := parseCodingMatrix(generatorRaw, p)
	if err != nil {
		return "", fmt.Errorf("invalid generator matrix: %w", err)
	}
	if len(G) == 0 || len(G[0]) == 0 {
		return "", fmt.Errorf("generator matrix must be non-empty")
	}
	maxWords := codingDefaultMaxCodewords
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: linear_code_data(generator, p[, max_codewords])")
	}
	if len(optArgs) == 1 && strings.TrimSpace(optArgs[0]) != "" {
		maxWords, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid max_codewords: %w", err)
		}
	}
	rref, pivots := codingRREF(G, p)
	basis := codingNonzeroRows(rref)
	H := codingNullspaceRowsFromRREF(rref, pivots, len(G[0]), p)
	size, bounded := codingPowerLimit(p, len(basis), maxWords)
	fields := []string{
		"field = GF(" + fmt.Sprint(p) + ")",
		fmt.Sprintf("length_n = %d", len(G[0])),
		fmt.Sprintf("generator_rows = %d", len(G)),
		fmt.Sprintf("dimension_k = %d", len(basis)),
		"generator_matrix = " + formatIntMatrix(G),
		"row_reduced_generator = " + formatIntMatrix(basis),
		"parity_check_matrix = " + formatIntMatrix(H),
	}
	if bounded {
		fields = append(fields, fmt.Sprintf("code_size = %d", size))
		minDistance := codingMinDistanceFromBasis(basis, p, size)
		fields = append(fields, fmt.Sprintf("minimum_distance = %d", minDistance))
		fields = append(fields, fmt.Sprintf("error_correction_radius = %d", (minDistance-1)/2))
	} else {
		fields = append(fields,
			fmt.Sprintf("code_size = %d^%d", p, len(basis)),
			fmt.Sprintf("minimum_distance = omitted_more_than_%d_codewords", maxWords),
			"error_correction_radius = unknown_without_minimum_distance",
		)
	}
	fields = append(fields,
		fmt.Sprintf("rate = %d/%d", len(basis), len(G[0])),
		"certificate = linear span of generator rows over GF("+fmt.Sprint(p)+")",
	)
	return formatBlumFields(fields...), nil
}

func SyndromeString(parityCheckRaw, receivedRaw, pRaw string) (string, error) {
	p, H, received, err := parseCodingSyndromeInputs(parityCheckRaw, receivedRaw, pRaw)
	if err != nil {
		return "", err
	}
	return formatIntVector(codingSyndrome(H, received, p)), nil
}

func SyndromeDecodeString(parityCheckRaw, receivedRaw, pRaw string, optArgs ...string) (string, error) {
	p, H, received, err := parseCodingSyndromeInputs(parityCheckRaw, receivedRaw, pRaw)
	if err != nil {
		return "", err
	}
	maxWeight := 2
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: syndrome_decode(H, received, p[, max_weight])")
	}
	if len(optArgs) == 1 && strings.TrimSpace(optArgs[0]) != "" {
		maxWeight, err = parseStandalonePositiveInt(optArgs[0])
		if err != nil {
			return "", fmt.Errorf("invalid max_weight: %w", err)
		}
	}
	syndrome := codingSyndrome(H, received, p)
	errorVector, weight, checked, found, err := codingFindErrorForSyndrome(H, syndrome, p, maxWeight, codingMaxSyndromeSearch)
	if err != nil {
		return "", err
	}
	fields := []string{
		"field = GF(" + fmt.Sprint(p) + ")",
		"received = " + formatIntVector(received),
		"syndrome = " + formatIntVector(syndrome),
		fmt.Sprintf("searched_error_weight <= %d", maxWeight),
		fmt.Sprintf("candidate_errors_checked = %d", checked),
	}
	if found {
		corrected := make([]int, len(received))
		for i := range received {
			corrected[i] = codingMod(received[i]-errorVector[i], p)
		}
		fields = append(fields,
			"decoded = true",
			fmt.Sprintf("error_weight = %d", weight),
			"error_vector = "+formatIntVector(errorVector),
			"corrected = "+formatIntVector(corrected),
		)
	} else {
		fields = append(fields,
			"decoded = false",
			"reason = no error vector within the configured weight bound has this syndrome",
		)
	}
	return formatBlumFields(fields...), nil
}

func HammingCodeDataString(rRaw string, optArgs ...string) (string, error) {
	r, err := parseStandalonePositiveInt(rRaw)
	if err != nil {
		return "", fmt.Errorf("invalid parity-check row count r: %w", err)
	}
	p, err := parseCodingOptionalPrime(optArgs, 2)
	if err != nil {
		return "", err
	}
	H, err := codingHammingParityCheck(r, p)
	if err != nil {
		return "", err
	}
	n := len(H[0])
	k := n - r
	return formatBlumFields(
		"field = GF("+fmt.Sprint(p)+")",
		"type = q-ary Hamming code",
		fmt.Sprintf("parity_check_rows_r = %d", r),
		fmt.Sprintf("length_n = %d", n),
		fmt.Sprintf("dimension_k = %d", k),
		"minimum_distance = 3",
		"error_correction_radius = 1",
		"perfect_single_error_correcting = true",
		"parity_check_matrix = "+formatIntMatrix(H),
		"construction = one normalized representative from each nonzero one-dimensional column of GF(q)^r",
	), nil
}

func ReedSolomonDataString(nRaw, kRaw, pRaw string, optArgs ...string) (string, error) {
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid Reed-Solomon length n: %w", err)
	}
	k, err := parseStandalonePositiveInt(kRaw)
	if err != nil {
		return "", fmt.Errorf("invalid Reed-Solomon dimension k: %w", err)
	}
	p, err := parseCodingPrime(pRaw)
	if err != nil {
		return "", err
	}
	if k > n {
		return "", fmt.Errorf("Reed-Solomon dimension k must be <= n")
	}
	if n > p {
		return "", fmt.Errorf("this prime-field Reed-Solomon constructor requires n <= p")
	}
	points := make([]int, n)
	if len(optArgs) > 1 {
		return "", fmt.Errorf("usage: reed_solomon_data(n, k, p[, evaluation_points])")
	}
	if len(optArgs) == 1 && strings.TrimSpace(optArgs[0]) != "" {
		points, err = parseCodingVector(optArgs[0], p)
		if err != nil {
			return "", fmt.Errorf("invalid evaluation points: %w", err)
		}
		if len(points) != n {
			return "", fmt.Errorf("evaluation point count %d does not match n=%d", len(points), n)
		}
	} else {
		for i := range points {
			points[i] = i
		}
	}
	if !codingAllDistinct(points) {
		return "", fmt.Errorf("Reed-Solomon evaluation points must be distinct in GF(%d)", p)
	}
	G := make([][]int, k)
	for row := 0; row < k; row++ {
		G[row] = make([]int, n)
		for col, alpha := range points {
			G[row][col] = codingPowMod(alpha, row, p)
		}
	}
	d := n - k + 1
	return formatBlumFields(
		"field = GF("+fmt.Sprint(p)+")",
		"type = Reed-Solomon evaluation code",
		fmt.Sprintf("length_n = %d", n),
		fmt.Sprintf("dimension_k = %d", k),
		fmt.Sprintf("minimum_distance = %d", d),
		fmt.Sprintf("error_correction_radius = %d", (d-1)/2),
		"mds = true",
		"evaluation_points = "+formatIntVector(points),
		"generator_matrix = "+formatIntMatrix(G),
		"certificate = polynomial evaluations of degree < k at distinct field points",
	), nil
}

func BCHCodeDataString(nRaw, deltaRaw, qRaw string) (string, error) {
	n, err := parseStandalonePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("invalid BCH length n: %w", err)
	}
	delta, err := parseStandalonePositiveInt(deltaRaw)
	if err != nil {
		return "", fmt.Errorf("invalid BCH designed distance delta: %w", err)
	}
	q, err := parseStandalonePositiveInt(qRaw)
	if err != nil {
		return "", fmt.Errorf("invalid BCH field size q: %w", err)
	}
	if !isCodingPrimePower(q) {
		return "", fmt.Errorf("BCH field size q must be a prime power")
	}
	if delta > n {
		return "", fmt.Errorf("designed distance delta must be <= n")
	}
	fields := []string{
		"field = GF(" + fmt.Sprint(q) + ")",
		"type = narrow-sense BCH code summary",
		fmt.Sprintf("length_n = %d", n),
		fmt.Sprintf("designed_distance_delta = %d", delta),
		fmt.Sprintf("guaranteed_minimum_distance >= %d", delta),
		fmt.Sprintf("guaranteed_error_correction_radius = %d", (delta-1)/2),
	}
	if q == 2 && isPowerOfTwo(n+1) {
		fields = append(fields,
			fmt.Sprintf("primitive_binary_length = true"),
			fmt.Sprintf("extension_degree_m = %d", integerLog2(n+1)),
		)
	} else {
		fields = append(fields, "primitive_binary_length = false")
	}
	fields = append(fields,
		"construction_status = summary_only",
		"reason = generator-polynomial construction over GF(q^m) is not implemented by this bounded prime-field command",
	)
	return formatBlumFields(fields...), nil
}

func parseCodingSyndromeInputs(parityCheckRaw, receivedRaw, pRaw string) (int, [][]int, []int, error) {
	p, err := parseCodingPrime(pRaw)
	if err != nil {
		return 0, nil, nil, err
	}
	H, err := parseCodingMatrix(parityCheckRaw, p)
	if err != nil {
		return 0, nil, nil, fmt.Errorf("invalid parity-check matrix: %w", err)
	}
	if len(H) == 0 || len(H[0]) == 0 {
		return 0, nil, nil, fmt.Errorf("parity-check matrix must be non-empty")
	}
	received, err := parseCodingVector(receivedRaw, p)
	if err != nil {
		return 0, nil, nil, fmt.Errorf("invalid received vector: %w", err)
	}
	if len(received) != len(H[0]) {
		return 0, nil, nil, fmt.Errorf("received length %d does not match parity-check column count %d", len(received), len(H[0]))
	}
	return p, H, received, nil
}

func parseCodingOptionalPrime(optArgs []string, defaultP int) (int, error) {
	if len(optArgs) > 1 {
		return 0, fmt.Errorf("too many optional finite-field arguments")
	}
	if len(optArgs) == 0 || strings.TrimSpace(optArgs[0]) == "" {
		if defaultP == 0 {
			return 0, nil
		}
		return defaultP, nil
	}
	return parseCodingPrime(optArgs[0])
}

func parseCodingPrime(raw string) (int, error) {
	pBig, err := parsePositiveIntBigExpr(raw, "finite-field characteristic")
	if err != nil {
		return 0, err
	}
	if err := requirePrimeBig(pBig, "finite-field characteristic"); err != nil {
		return 0, err
	}
	if !pBig.IsInt64() || pBig.Int64() > 1_000_000 {
		return 0, fmt.Errorf("finite-field characteristic is too large for bounded coding-theory enumeration")
	}
	return int(pBig.Int64()), nil
}

func parseCodingMatrix(raw string, p int) ([][]int, error) {
	ratRows, err := parseLinearProgrammingRatMatrixLiteral(raw)
	if err != nil {
		return nil, err
	}
	rows := make([][]int, len(ratRows))
	for i := range ratRows {
		rows[i] = make([]int, len(ratRows[i]))
		for j, entry := range ratRows[i] {
			value, err := codingRatToMod(entry, p)
			if err != nil {
				return nil, fmt.Errorf("entry (%d,%d): %w", i+1, j+1, err)
			}
			rows[i][j] = value
		}
	}
	return rows, nil
}

func parseCodingVector(raw string, p int) ([]int, error) {
	rats, err := parseLinearProgrammingRatVectorLiteral(raw)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(rats))
	for i, entry := range rats {
		value, err := codingRatToMod(entry, p)
		if err != nil {
			return nil, fmt.Errorf("entry %d: %w", i+1, err)
		}
		out[i] = value
	}
	return out, nil
}

func codingRatToMod(r *big.Rat, p int) (int, error) {
	if p == 0 {
		if !r.IsInt() {
			return 0, fmt.Errorf("entry must be integral without an explicit finite field")
		}
		return int(r.Num().Int64()), nil
	}
	modulus := big.NewInt(int64(p))
	num := normalizeModBig(r.Num(), modulus)
	den := normalizeModBig(r.Denom(), modulus)
	inv, ok := modInverseBig(den, modulus)
	if !ok {
		return 0, fmt.Errorf("denominator %s is not invertible modulo %d", r.Denom().String(), p)
	}
	value := normalizeModBig(new(big.Int).Mul(num, inv), modulus)
	return int(value.Int64()), nil
}

func codingHammingWeight(v []int) int {
	weight := 0
	for _, x := range v {
		if x != 0 {
			weight++
		}
	}
	return weight
}

func codingVectorMatrixMul(v []int, M [][]int, p int) []int {
	cols := len(M[0])
	out := make([]int, cols)
	for j := 0; j < cols; j++ {
		sum := 0
		for i := range v {
			sum += v[i] * M[i][j]
		}
		out[j] = codingMod(sum, p)
	}
	return out
}

func codingSyndrome(H [][]int, received []int, p int) []int {
	out := make([]int, len(H))
	for i, row := range H {
		sum := 0
		for j, h := range row {
			sum += h * received[j]
		}
		out[i] = codingMod(sum, p)
	}
	return out
}

func codingRREF(A [][]int, p int) ([][]int, []int) {
	rows := len(A)
	cols := len(A[0])
	M := make([][]int, rows)
	for i := range A {
		M[i] = append([]int(nil), A[i]...)
	}
	pivots := make([]int, 0)
	row := 0
	for col := 0; col < cols && row < rows; col++ {
		pivot := -1
		for r := row; r < rows; r++ {
			if M[r][col] != 0 {
				pivot = r
				break
			}
		}
		if pivot < 0 {
			continue
		}
		M[row], M[pivot] = M[pivot], M[row]
		inv := codingInverse(M[row][col], p)
		for c := col; c < cols; c++ {
			M[row][c] = codingMod(M[row][c]*inv, p)
		}
		for r := 0; r < rows; r++ {
			if r == row || M[r][col] == 0 {
				continue
			}
			factor := M[r][col]
			for c := col; c < cols; c++ {
				M[r][c] = codingMod(M[r][c]-factor*M[row][c], p)
			}
		}
		pivots = append(pivots, col)
		row++
	}
	return M, pivots
}

func codingNonzeroRows(M [][]int) [][]int {
	rows := make([][]int, 0, len(M))
	for _, row := range M {
		if codingHammingWeight(row) == 0 {
			continue
		}
		rows = append(rows, append([]int(nil), row...))
	}
	return rows
}

func codingNullspaceRowsFromRREF(rref [][]int, pivots []int, cols, p int) [][]int {
	pivotRow := make(map[int]int, len(pivots))
	for row, col := range pivots {
		pivotRow[col] = row
	}
	basis := make([][]int, 0)
	for free := 0; free < cols; free++ {
		if _, ok := pivotRow[free]; ok {
			continue
		}
		vec := make([]int, cols)
		vec[free] = 1
		for col, row := range pivotRow {
			vec[col] = codingMod(-rref[row][free], p)
		}
		basis = append(basis, vec)
	}
	return basis
}

func codingMinDistanceFromBasis(basis [][]int, p, total int) int {
	if len(basis) == 0 {
		return 0
	}
	minWeight := len(basis[0]) + 1
	for idx := 1; idx < total; idx++ {
		tmp := idx
		word := make([]int, len(basis[0]))
		for row := range basis {
			coeff := tmp % p
			tmp /= p
			if coeff == 0 {
				continue
			}
			for j := range word {
				word[j] = codingMod(word[j]+coeff*basis[row][j], p)
			}
		}
		if weight := codingHammingWeight(word); weight > 0 && weight < minWeight {
			minWeight = weight
		}
	}
	if minWeight == len(basis[0])+1 {
		return 0
	}
	return minWeight
}

func codingFindErrorForSyndrome(H [][]int, target []int, p, maxWeight, maxCandidates int) ([]int, int, int, bool, error) {
	n := len(H[0])
	zero := true
	for _, x := range target {
		if x != 0 {
			zero = false
			break
		}
	}
	if zero {
		return make([]int, n), 0, 1, true, nil
	}
	checked := 0
	for weight := 1; weight <= maxWeight; weight++ {
		positions := make([]int, weight)
		var search func(depth, start int) ([]int, bool, error)
		search = func(depth, start int) ([]int, bool, error) {
			if depth == weight {
				values := make([]int, weight)
				var assign func(int) ([]int, bool, error)
				assign = func(i int) ([]int, bool, error) {
					if i == weight {
						checked++
						if checked > maxCandidates {
							return nil, false, fmt.Errorf("syndrome decoding search exceeded %d candidate errors", maxCandidates)
						}
						errVec := make([]int, n)
						for j, pos := range positions {
							errVec[pos] = values[j]
						}
						if codingVectorsEqual(codingSyndrome(H, errVec, p), target) {
							return errVec, true, nil
						}
						return nil, false, nil
					}
					for value := 1; value < p; value++ {
						values[i] = value
						if errVec, ok, err := assign(i + 1); ok || err != nil {
							return errVec, ok, err
						}
					}
					return nil, false, nil
				}
				return assign(0)
			}
			for pos := start; pos <= n-(weight-depth); pos++ {
				positions[depth] = pos
				if errVec, ok, err := search(depth+1, pos+1); ok || err != nil {
					return errVec, ok, err
				}
			}
			return nil, false, nil
		}
		if errVec, ok, err := search(0, 0); ok || err != nil {
			return errVec, weight, checked, ok, err
		}
	}
	return nil, 0, checked, false, nil
}

func codingHammingParityCheck(r, p int) ([][]int, error) {
	total, ok := codingPowerLimit(p, r, codingMaxConstructColumns*(p-1)+1)
	if !ok {
		return nil, fmt.Errorf("Hamming parity-check matrix would exceed the bounded construction limit")
	}
	columns := make([][]int, 0)
	for idx := 1; idx < total; idx++ {
		vec := codingDigits(idx, p, r)
		first := 0
		for first < len(vec) && vec[first] == 0 {
			first++
		}
		if first < len(vec) && vec[first] == 1 {
			columns = append(columns, vec)
		}
	}
	if len(columns) > codingMaxConstructColumns {
		return nil, fmt.Errorf("Hamming parity-check matrix has %d columns, exceeding limit %d", len(columns), codingMaxConstructColumns)
	}
	H := make([][]int, r)
	for i := range H {
		H[i] = make([]int, len(columns))
		for j, col := range columns {
			H[i][j] = col[i]
		}
	}
	return H, nil
}

func codingDigits(value, base, length int) []int {
	out := make([]int, length)
	for i := length - 1; i >= 0; i-- {
		out[i] = value % base
		value /= base
	}
	return out
}

func codingPowerLimit(base, exp, limit int) (int, bool) {
	out := 1
	for i := 0; i < exp; i++ {
		if out > limit/base {
			return 0, false
		}
		out *= base
	}
	return out, true
}

func codingPowMod(base, exp, p int) int {
	result := 1
	b := codingMod(base, p)
	for exp > 0 {
		if exp%2 == 1 {
			result = codingMod(result*b, p)
		}
		b = codingMod(b*b, p)
		exp /= 2
	}
	return result
}

func codingInverse(value, p int) int {
	inv, ok := modInverseBig(big.NewInt(int64(value)), big.NewInt(int64(p)))
	if !ok {
		return 0
	}
	return int(inv.Int64())
}

func codingMod(value, p int) int {
	value %= p
	if value < 0 {
		value += p
	}
	return value
}

func codingVectorsEqual(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func codingAllDistinct(values []int) bool {
	seen := make(map[int]bool, len(values))
	for _, value := range values {
		if seen[value] {
			return false
		}
		seen[value] = true
	}
	return true
}

func isPowerOfTwo(n int) bool {
	return n > 0 && n&(n-1) == 0
}

func integerLog2(n int) int {
	out := 0
	for n > 1 {
		n /= 2
		out++
	}
	return out
}

func isCodingPrimePower(q int) bool {
	if q < 2 {
		return false
	}
	for p := 2; p*p <= q; p++ {
		if q%p != 0 {
			continue
		}
		if !isSmallPrime(p) {
			return false
		}
		for q%p == 0 {
			q /= p
		}
		return q == 1
	}
	return true
}

func isSmallPrime(n int) bool {
	if n < 2 {
		return false
	}
	for d := 2; d*d <= n; d++ {
		if n%d == 0 {
			return false
		}
	}
	return true
}
