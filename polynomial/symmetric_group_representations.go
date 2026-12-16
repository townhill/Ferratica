package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// Finite-group and symmetric-group representation theory.
//
// Source: Fulton-Harris, "Representation Theory: A First Course", Lectures 1-6 (see
// CAS New Math Sources/Lie theory/). Everything is exact over Q and computed rather than
// tabulated: characters come from the Murnaghan-Nakayama recurrence, dimensions from the hook
// length formula, and Schur functor dimensions from the hook content formula.

// ---------- partitions and Young diagrams ----------

// sgPartition is a partition written in weakly decreasing order.
type sgPartition []int

func sgParsePartition(raw string) (sgPartition, error) {
	s := strings.TrimSpace(raw)
	s = strings.TrimPrefix(s, "[")
	s = strings.TrimSuffix(s, "]")
	if strings.TrimSpace(s) == "" {
		return nil, fmt.Errorf("empty partition")
	}
	var out sgPartition
	for _, part := range strings.Split(s, ",") {
		part = strings.TrimSpace(part)
		if part == "" {
			continue
		}
		v, err := lieParsePositiveInt(part)
		if err != nil {
			return nil, fmt.Errorf("partition part %q: %w", part, err)
		}
		out = append(out, v)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("empty partition")
	}
	for i := 1; i < len(out); i++ {
		if out[i] > out[i-1] {
			return nil, fmt.Errorf("partition parts must be weakly decreasing, got %v", out)
		}
	}
	return out, nil
}

func (p sgPartition) size() int {
	n := 0
	for _, v := range p {
		n += v
	}
	return n
}

func (p sgPartition) String() string {
	parts := make([]string, 0, len(p))
	for _, v := range p {
		parts = append(parts, fmt.Sprintf("%d", v))
	}
	return "[" + strings.Join(parts, ",") + "]"
}

// conjugate is the transpose of the Young diagram.
func (p sgPartition) conjugate() sgPartition {
	if len(p) == 0 {
		return nil
	}
	out := make(sgPartition, p[0])
	for j := 0; j < p[0]; j++ {
		count := 0
		for _, row := range p {
			if row > j {
				count++
			}
		}
		out[j] = count
	}
	return out
}

// hookLengths returns the hook length of every cell, indexed [row][col].
//
// The hook of the cell (i,j) is the cell itself, the cells to its right in row i, and the cells
// below it in column j: h(i,j) = (lambda_i - j) + (lambda'_j - i) - 1.
func (p sgPartition) hookLengths() [][]int {
	conj := p.conjugate()
	out := make([][]int, len(p))
	for i, row := range p {
		out[i] = make([]int, row)
		for j := 0; j < row; j++ {
			out[i][j] = (row - j) + (conj[j] - i) - 1
		}
	}
	return out
}

// sgFactorial is n! as an exact integer.
func sgFactorial(n int) *big.Int {
	out := big.NewInt(1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

// hookLengthDimension is the dimension of the irreducible S_n representation indexed by the
// partition, n! divided by the product of the hook lengths (Fulton-Harris Lecture 4). It also
// counts the standard Young tableaux of that shape.
func (p sgPartition) hookLengthDimension() *big.Int {
	n := p.size()
	num := sgFactorial(n)
	den := big.NewInt(1)
	for _, row := range p.hookLengths() {
		for _, h := range row {
			den.Mul(den, big.NewInt(int64(h)))
		}
	}
	if den.Sign() == 0 {
		return big.NewInt(0)
	}
	q, r := new(big.Int).QuoRem(num, den, new(big.Int))
	if r.Sign() != 0 {
		return big.NewInt(0) // cannot happen for a genuine partition; caller treats 0 as failure
	}
	return q
}

// sgPartitionsOf enumerates every partition of n in reverse lexicographic order.
func sgPartitionsOf(n int) []sgPartition {
	var out []sgPartition
	var build func(remaining, maxPart int, current sgPartition)
	build = func(remaining, maxPart int, current sgPartition) {
		if remaining == 0 {
			cp := make(sgPartition, len(current))
			copy(cp, current)
			out = append(out, cp)
			return
		}
		for part := sgMin(remaining, maxPart); part >= 1; part-- {
			build(remaining-part, part, append(current, part))
		}
	}
	build(n, n, nil)
	return out
}

func sgMin(a, b int) int {
	if a < b {
		return a
	}
	return b
}

// sgCentraliserOrder is z_mu = prod_i i^{m_i} * m_i!, the order of the centraliser of a
// permutation of cycle type mu. The conjugacy class then has size n!/z_mu.
func sgCentraliserOrder(mu sgPartition) *big.Int {
	counts := map[int]int{}
	for _, part := range mu {
		counts[part]++
	}
	out := big.NewInt(1)
	for part, m := range counts {
		p := new(big.Int).Exp(big.NewInt(int64(part)), big.NewInt(int64(m)), nil)
		out.Mul(out, p)
		out.Mul(out, sgFactorial(m))
	}
	return out
}

// ---------- Murnaghan-Nakayama ----------

// sgCharacter computes chi_lambda(mu) by the Murnaghan-Nakayama recurrence
// (Fulton-Harris Lecture 4): remove a border strip of length mu_1 from lambda in every possible
// way, weight each removal by (-1)^(height), and recurse on the rest of mu.
//
// The recursion is memoised on (lambda, index into mu) because the same sub-shape is reached by
// many different removal orders.
func sgCharacter(lambda, mu sgPartition) *big.Int {
	memo := map[string]*big.Int{}
	var rec func(shape sgPartition, k int) *big.Int
	rec = func(shape sgPartition, k int) *big.Int {
		if k == len(mu) {
			if shape.size() == 0 {
				return big.NewInt(1)
			}
			return big.NewInt(0)
		}
		key := fmt.Sprintf("%v|%d", shape, k)
		if v, ok := memo[key]; ok {
			return new(big.Int).Set(v)
		}
		total := big.NewInt(0)
		for _, strip := range sgBorderStripRemovals(shape, mu[k]) {
			sub := rec(strip.shape, k+1)
			if strip.height%2 != 0 {
				sub.Neg(sub)
			}
			total.Add(total, sub)
		}
		memo[key] = new(big.Int).Set(total)
		return total
	}
	return rec(lambda, 0)
}

type sgStripRemoval struct {
	shape  sgPartition
	height int // number of rows the strip touches, minus one
}

// sgBorderStripRemovals lists every way to remove a border strip (connected skew shape with no
// 2x2 block) of the given length from the shape, leaving a valid partition.
//
// A border strip of length L removed from lambda corresponds to a pair of first-column hook
// lengths differing by L. Working directly on the beta-numbers lambda_i + (len - 1 - i) makes the
// enumeration exact and easy to verify: subtracting L from one beta-number, when the result is
// not already present, is precisely a border strip removal, and the height is the number of
// beta-numbers it jumps over.
func sgBorderStripRemovals(shape sgPartition, length int) []sgStripRemoval {
	if length <= 0 || shape.size() < length {
		return nil
	}
	n := len(shape)
	beta := make([]int, n)
	for i := 0; i < n; i++ {
		beta[i] = shape[i] + (n - 1 - i)
	}
	present := map[int]bool{}
	for _, b := range beta {
		present[b] = true
	}

	var out []sgStripRemoval
	for i := 0; i < n; i++ {
		target := beta[i] - length
		if target < 0 || present[target] {
			continue
		}
		// Height: how many beta-numbers lie strictly between target and beta[i].
		height := 0
		for _, b := range beta {
			if b > target && b < beta[i] {
				height++
			}
		}
		next := make([]int, n)
		copy(next, beta)
		next[i] = target
		sort.Sort(sort.Reverse(sort.IntSlice(next)))
		// Convert beta-numbers back to a partition and drop trailing zeros.
		newShape := make(sgPartition, 0, n)
		for idx, b := range next {
			part := b - (n - 1 - idx)
			if part < 0 {
				return nil // should not happen; guard against a malformed shape
			}
			if part > 0 {
				newShape = append(newShape, part)
			}
		}
		out = append(out, sgStripRemoval{shape: newShape, height: height})
	}
	return out
}

// ---------- command layer ----------

// YoungDiagramString reports the shape data of a partition: size, conjugate, hook lengths, and
// the dimension of the corresponding irreducible S_n representation.
func YoungDiagramString(raw string) (string, error) {
	p, err := sgParsePartition(raw)
	if err != nil {
		return "", fmt.Errorf("young_diagram: %w", err)
	}
	hooks := p.hookLengths()
	rows := make([]string, 0, len(hooks))
	for _, r := range hooks {
		cells := make([]string, 0, len(r))
		for _, h := range r {
			cells = append(cells, fmt.Sprintf("%d", h))
		}
		rows = append(rows, "["+strings.Join(cells, ",")+"]")
	}
	return fmt.Sprintf("partition = %s; n = %d; conjugate = %s; hook_lengths = %s; dim S^%s = %s",
		p, p.size(), p.conjugate(), strings.Join(rows, " "), p, p.hookLengthDimension()), nil
}

// HookLengthDimensionString gives the dimension of the irreducible S_n representation indexed by
// the partition, which also counts the standard Young tableaux of that shape.
func HookLengthDimensionString(raw string) (string, error) {
	p, err := sgParsePartition(raw)
	if err != nil {
		return "", fmt.Errorf("hook_length_dimension: %w", err)
	}
	dim := p.hookLengthDimension()
	if dim.Sign() == 0 {
		return "", fmt.Errorf("hook_length_dimension: the hook product does not divide %d!", p.size())
	}
	return fmt.Sprintf("dim S^%s = %s (= the number of standard Young tableaux of shape %s)",
		p, dim.String(), p), nil
}

// SymmetricGroupCharacterString evaluates chi_lambda(mu) by Murnaghan-Nakayama.
func SymmetricGroupCharacterString(lambdaRaw, muRaw string) (string, error) {
	lambda, err := sgParsePartition(lambdaRaw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_character: lambda: %w", err)
	}
	mu, err := sgParsePartition(muRaw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_character: mu: %w", err)
	}
	if lambda.size() != mu.size() {
		return "", fmt.Errorf(
			"symmetric_group_character: lambda partitions %d but mu partitions %d; both must be "+
				"partitions of the same n", lambda.size(), mu.size())
	}
	return fmt.Sprintf("chi^%s(%s) = %s", lambda, mu, sgCharacter(lambda, mu).String()), nil
}

// SymmetricGroupCharacterTableString prints the whole character table of S_n, computed row by row
// from the Murnaghan-Nakayama recurrence.
func SymmetricGroupCharacterTableString(nRaw string) (string, error) {
	n, err := lieParsePositiveInt(nRaw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_character_table: %w", err)
	}
	if n > 10 {
		return "", fmt.Errorf(
			"symmetric_group_character_table: n = %d is beyond the supported bound of 10", n)
	}
	parts := sgPartitionsOf(n)
	var lines []string
	header := make([]string, 0, len(parts)+1)
	header = append(header, "lambda \\ mu")
	for _, mu := range parts {
		header = append(header, mu.String())
	}
	lines = append(lines, strings.Join(header, " "))
	for _, lambda := range parts {
		row := make([]string, 0, len(parts)+1)
		row = append(row, lambda.String())
		for _, mu := range parts {
			row = append(row, sgCharacter(lambda, mu).String())
		}
		lines = append(lines, strings.Join(row, " "))
	}
	classes := make([]string, 0, len(parts))
	for _, mu := range parts {
		size := new(big.Int).Quo(sgFactorial(n), sgCentraliserOrder(mu))
		classes = append(classes, fmt.Sprintf("%s:%s", mu, size))
	}
	lines = append(lines, "class_sizes: "+strings.Join(classes, " "))
	return strings.Join(lines, " | "), nil
}

// SymmetricGroupCharacterInnerProductString computes <chi_lambda, chi_mu> over S_n as
// (1/n!) * sum over classes of |C| * chi_lambda(C) * chi_mu(C), which must be the Kronecker delta
// (Fulton-Harris Lecture 2). It is computed, and the routine reports an error if orthonormality
// fails rather than silently returning a wrong number.
func SymmetricGroupCharacterInnerProductString(lambdaRaw, muRaw string) (string, error) {
	lambda, err := sgParsePartition(lambdaRaw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_character_inner_product: lambda: %w", err)
	}
	mu, err := sgParsePartition(muRaw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_character_inner_product: mu: %w", err)
	}
	if lambda.size() != mu.size() {
		return "", fmt.Errorf(
			"symmetric_group_character_inner_product: partitions of different n (%d and %d)",
			lambda.size(), mu.size())
	}
	n := lambda.size()
	inner, err := sgCharacterInnerProduct(n, lambda, mu)
	if err != nil {
		return "", err
	}
	same := lambda.String() == mu.String()
	want := big.NewInt(0)
	if same {
		want = big.NewInt(1)
	}
	if inner.Cmp(want) != 0 {
		return "", fmt.Errorf(
			"symmetric_group_character_inner_product: computed <chi^%s, chi^%s> = %s but the "+
				"irreducible characters are orthonormal, so it must be %s",
			lambda, mu, inner, want)
	}
	return fmt.Sprintf("<chi^%s, chi^%s> = %s (averaged over the conjugacy classes of S_%d)",
		lambda, mu, inner.String(), n), nil
}

func sgCharacterInnerProduct(n int, lambda, mu sgPartition) (*big.Int, error) {
	total := big.NewInt(0)
	for _, cls := range sgPartitionsOf(n) {
		size := new(big.Int).Quo(sgFactorial(n), sgCentraliserOrder(cls))
		term := new(big.Int).Mul(sgCharacter(lambda, cls), sgCharacter(mu, cls))
		term.Mul(term, size)
		total.Add(total, term)
	}
	q, r := new(big.Int).QuoRem(total, sgFactorial(n), new(big.Int))
	if r.Sign() != 0 {
		return nil, fmt.Errorf(
			"character inner product is not an integer: the class sum %s is not divisible by %d!",
			total, n)
	}
	return q, nil
}

// SymmetricGroupBranchingString gives the restriction to S_{n-1} and the induction to S_{n+1}.
//
// Fulton-Harris Lecture 4 (the branching rule): restricting the irreducible indexed by lambda to
// S_{n-1} decomposes multiplicity-free into the shapes obtained by removing one REMOVABLE corner,
// and inducing to S_{n+1} into those obtained by adding one ADDABLE corner.
func SymmetricGroupBranchingString(raw string) (string, error) {
	p, err := sgParsePartition(raw)
	if err != nil {
		return "", fmt.Errorf("symmetric_group_branching: %w", err)
	}
	down := sgRemovableCorners(p)
	up := sgAddableCorners(p)

	fmtList := func(list []sgPartition) string {
		if len(list) == 0 {
			return "(none)"
		}
		parts := make([]string, 0, len(list))
		for _, q := range list {
			parts = append(parts, fmt.Sprintf("%s(dim %s)", q, q.hookLengthDimension()))
		}
		return strings.Join(parts, " + ")
	}
	return fmt.Sprintf("restriction of S^%s to S_%d = %s; induction to S_%d = %s",
		p, p.size()-1, fmtList(down), p.size()+1, fmtList(up)), nil
}

func sgRemovableCorners(p sgPartition) []sgPartition {
	var out []sgPartition
	for i := range p {
		if i+1 < len(p) && p[i] == p[i+1] {
			continue // removing here would break weak decrease
		}
		next := make(sgPartition, len(p))
		copy(next, p)
		next[i]--
		if next[i] == 0 {
			next = next[:i]
		}
		if len(next) > 0 || p.size() == 1 {
			out = append(out, next)
		}
	}
	return out
}

func sgAddableCorners(p sgPartition) []sgPartition {
	var out []sgPartition
	for i := range p {
		if i > 0 && p[i] == p[i-1] {
			continue // adding here would break weak decrease
		}
		next := make(sgPartition, len(p))
		copy(next, p)
		next[i]++
		out = append(out, next)
	}
	// A new row of length 1 is always addable.
	next := make(sgPartition, len(p), len(p)+1)
	copy(next, p)
	out = append(out, append(next, 1))
	return out
}

// SchurFunctorDimensionString gives dim S_lambda(C^k) by the hook content formula
// (Fulton-Harris Lecture 6):
//
//	dim = prod over cells (k + j - i) / h(i,j)
//
// with (i,j) zero-indexed row and column, so j - i is the content of the cell.
func SchurFunctorDimensionString(partitionRaw, kRaw string) (string, error) {
	p, err := sgParsePartition(partitionRaw)
	if err != nil {
		return "", fmt.Errorf("schur_functor_dimension: %w", err)
	}
	k, err := lieParsePositiveInt(kRaw)
	if err != nil {
		return "", fmt.Errorf("schur_functor_dimension: %w", err)
	}
	if len(p) > k {
		return fmt.Sprintf(
			"S_%s(C^%d) = 0: the partition has %d rows, more than dim = %d, so the Schur functor "+
				"vanishes", p, k, len(p), k), nil
	}
	hooks := p.hookLengths()
	num := big.NewInt(1)
	den := big.NewInt(1)
	for i, row := range p {
		for j := 0; j < row; j++ {
			num.Mul(num, big.NewInt(int64(k+j-i)))
			den.Mul(den, big.NewInt(int64(hooks[i][j])))
		}
	}
	q, r := new(big.Int).QuoRem(num, den, new(big.Int))
	if r.Sign() != 0 {
		return "", fmt.Errorf(
			"schur_functor_dimension: the hook content formula did not divide exactly (%s / %s)",
			num, den)
	}
	return fmt.Sprintf("dim S_%s(C^%d) = %s (hook content formula)", p, k, q.String()), nil
}
