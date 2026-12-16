package polynomial

// Numeric constants that depend on one another (Ferratica-k0sqv).
//
// THE DEFECT. Every route and the exact core read log(2) and log(4), or sqrt(2) and sqrt(8), as independent
// constants. Two spellings of one pole are then two poles, and the partial fraction divides by their difference:
//
//	1/((x-log(2))*(2*x-log(4)))  ->  log(x-log(2))/(2*(log(2)-log(4)/2)) + ...     a division by 0, "verified"
//
// because each of those proofs is an identity over the rational functions in free symbols.
//
// THE REWRITE. The constants log(q), q a positive rational, and sqrt(q), q a nonzero rational, of the INTEGRAND are
// written in terms of a maximal independent subset of themselves, so an integrand whose constants are independent is
// untouched. The subset is chosen smallest number first.
//
//   - Logarithms: log(q_i) are linearly dependent over Q exactly when the q_i are multiplicatively dependent, which
//     the exponents over a coprime base of the q_i decide (unique factorization, no factoring into primes needed).
//     log(q) = sum r_i*log(q_i) then holds for the principal logarithms: every term is real, where the unwinding
//     number K vanishes (Corless-Jeffrey, The Unwinding Number, 1996, Theorems 3 and 4, p.30; Sec 3, p.30).
//   - Square roots: sqrt(q) lies in Q(sqrt(q_1), ..., sqrt(q_k)) exactly when q = c^2*prod q_j for a subset of the q_j
//     (Lang, Algebra, Ch. VI Sec 8, Theorems 8.1 and 8.2, pp.294-295, with m = 2 and mu_2 = {1,-1} in Q). For positive
//     numbers c > 0, and for two negative ones sqrt(q) = c*sqrt(p) with c > 0 (Theorem 5(b), p.31). The relation
//     sqrt(-2)*sqrt(-3) = -sqrt(6) has no such spelling that survives the routes, which merge sqrt(A)*sqrt(B) into
//     sqrt(A*B): where a negative number takes part in any other relation (or i does, i = sqrt(-1)), every sqrt(-p),
//     p > 0, is written i*sqrt(p), and the relations are between positive numbers again.
//
// Both criteria are exact, and q^(k/2) is (q^(1/2))^k on the principal branch for an integer k (Theorem 5(c), p.31,
// whose correction exp(2*pi*i*k*K) is 1).
//
// The rewrite is done once, by IntegrateExpr before the pipeline starts. About 16 routes run for the outermost
// request only and recognize it by counting integrateExprPipeline frames, so a nested call would switch them off.
//
// WHAT IS NOT READ: nested radicals (sqrt(3+2*sqrt(2)) = 1+sqrt(2)), other roots (4^(1/3) = 2^(2/3)), exp(2) beside
// exp(1)^2, atan(1) beside pi. For those, and for a dependence a route creates itself, answerDividesByHiddenZero
// (constant_hidden_zero.go) withholds an answer that divides by 0. That is a statement about the answer, never about the integral.

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// maxRelatedConstants bounds the constants of one kind that are related to each other. It is a cost guard (CLAUDE.md
// Sec 7): an integrand with more keeps its spelling, and answerDividesByHiddenZero still reads its answer.
const maxRelatedConstants = 64

// relateIntegrandConstants returns the text of the integrand with its dependent numeric constants related, and whether
// there were any. e and i are the constants unless they name the variable or a parameter.
func relateIntegrandConstants(expr, variable string, params []string) (string, bool) {
	lower := strings.ToLower(expr)
	if !strings.Contains(lower, "log(") && !strings.Contains(lower, "ln(") && !strings.Contains(lower, "sqrt(") && !strings.Contains(expr, "^") {
		return "", false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	imaginaryUnit := !strings.EqualFold(variable, "i")
	for _, p := range params {
		imaginaryUnit = imaginaryUnit && !strings.EqualFold(p, "i")
	}
	related, changed := relateDependentNumericConstants(parsed, imaginaryUnit)
	if !changed {
		return "", false
	}
	return strings.TrimSpace(formatExpr(related)), true
}

// relateDependentNumericConstants returns e with its dependent constants rewritten (a new tree), and whether there were
// any. imaginaryUnit says that the symbol i is sqrt(-1).
func relateDependentNumericConstants(e ast.Expr, imaginaryUnit bool) (ast.Expr, bool) {
	logs := map[string]*big.Rat{}
	roots := numericRoots{numbers: map[string]*big.Rat{}, spellings: map[string]map[rootSpelling]bool{}}
	walkNumericConstants(e, func(q *big.Rat) { logs[q.RatString()] = q }, roots.add)
	if len(logs) > maxRelatedConstants || len(roots.numbers) > maxRelatedConstants {
		return e, false
	}
	roots.imaginaryUnit = imaginaryUnit
	roots.mentionsI = imaginaryUnit && containsImaginaryUnit(e)
	logImages, rootImages := relatedLogarithms(logs), roots.related()
	if len(logImages) == 0 && len(rootImages) == 0 {
		return e, false
	}
	return substituteNumericConstants(e, logImages, rootImages), true
}

// numericConstantLog reads log(q), q a positive rational.
func numericConstantLog(e ast.Expr) (*big.Rat, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok || call == nil || call.Callee == nil || len(call.Args) != 1 {
		return nil, false
	}
	if name := strings.ToLower(call.Callee.Name); name != "log" && name != "ln" {
		return nil, false
	}
	q, ok := modestRationalConstant(call.Args[0])
	return q, ok && q.Sign() > 0
}

// numericConstantRoot reads sqrt(q) and q^(k/2), k odd, as q and k; q is a nonzero rational.
func numericConstantRoot(e ast.Expr) (q *big.Rat, k int64, ok bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && len(n.Args) == 1 && strings.EqualFold(n.Callee.Name, "sqrt") {
			q, ok = modestRationalConstant(n.Args[0])
			return q, 1, ok && q.Sign() != 0
		}
	case *ast.BinaryExpr:
		if n == nil || n.Op != ast.BinaryPow {
			return nil, 0, false
		}
		power, okP := extractSimpleRationalLiteral(n.Right)
		if !okP || power == nil || power.Denom().Cmp(big.NewInt(2)) != 0 || !power.Num().IsInt64() {
			return nil, 0, false
		}
		q, ok = modestRationalConstant(n.Left)
		return q, power.Num().Int64(), ok && q.Sign() != 0
	}
	return nil, 0, false
}

// modestRationalConstant is evalNumericRationalConstant within the size bound of the other exact constant code.
func modestRationalConstant(e ast.Expr) (*big.Rat, bool) {
	if !constantExactCostIsModest(e) {
		return nil, false
	}
	return evalNumericRationalConstant(e)
}

func walkNumericConstants(e ast.Expr, onLog func(*big.Rat), onRoot func(*big.Rat, rootSpelling)) {
	if q, ok := numericConstantLog(e); ok {
		onLog(q)
		return
	}
	if q, k, ok := numericConstantRoot(e); ok {
		_, call := e.(*ast.CallExpr)
		onRoot(q, rootSpelling{k, call})
		return
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		walkNumericConstants(n.Expr, onLog, onRoot)
	case *ast.BinaryExpr:
		walkNumericConstants(n.Left, onLog, onRoot)
		walkNumericConstants(n.Right, onLog, onRoot)
	case *ast.CallExpr:
		for _, a := range n.Args {
			walkNumericConstants(a, onLog, onRoot)
		}
	}
}

func substituteNumericConstants(e ast.Expr, logs, roots map[string]ast.Expr) ast.Expr {
	if q, ok := numericConstantLog(e); ok {
		if image := logs[q.RatString()]; image != nil {
			return cloneExprAST(image)
		}
		return e
	}
	if q, k, ok := numericConstantRoot(e); ok {
		image := roots[q.RatString()]
		if image == nil {
			return e
		}
		if k == 1 {
			return cloneExprAST(image)
		}
		return ast.NewPower(cloneExprAST(image), ast.NewNumberLiteral(new(big.Rat).SetInt64(k)))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: substituteNumericConstants(n.Expr, logs, roots)}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: substituteNumericConstants(n.Left, logs, roots), Right: substituteNumericConstants(n.Right, logs, roots)}
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = substituteNumericConstants(a, logs, roots)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	}
	return e
}

// sortedConstants lists the numbers by size, so that the independent subset prefers the small ones.
func sortedConstants(set map[string]*big.Rat) []*big.Rat {
	out := make([]*big.Rat, 0, len(set))
	for _, q := range set {
		out = append(out, q)
	}
	height := func(q *big.Rat) *big.Int { return new(big.Int).Mul(new(big.Int).Abs(q.Num()), q.Denom()) }
	sort.Slice(out, func(i, j int) bool {
		if c := height(out[i]).Cmp(height(out[j])); c != 0 {
			return c < 0
		}
		return out[i].Cmp(out[j]) > 0
	})
	return out
}

// relatedLogarithms maps q to the expression of log(q) in the independent logarithms, for the dependent q only.
func relatedLogarithms(set map[string]*big.Rat) map[string]ast.Expr {
	numbers := sortedConstants(set)
	base := coprimePowerFreeBase(numbers)
	images := map[string]ast.Expr{}
	var chosen []*big.Rat
	var columns [][]*big.Rat
	for _, q := range numbers {
		target := make([]*big.Rat, len(base))
		for i, e := range exponentsOverBase(q, base) {
			target[i] = new(big.Rat).SetInt64(e)
		}
		combination, ok := rationalCombination(columns, target)
		if !ok {
			chosen, columns = append(chosen, q), append(columns, target)
			continue
		}
		var sum ast.Expr
		for i, r := range combination {
			if r.Sign() == 0 {
				continue
			}
			sum = addConstantTerm(sum, r, ast.NewCall("log", ast.NewNumberLiteral(chosen[i])))
		}
		if sum == nil {
			sum = ast.NewNumberLiteral(new(big.Rat)) // log(1)
		}
		images[q.RatString()] = sum
	}
	return images
}

func addConstantTerm(sum ast.Expr, r *big.Rat, atom ast.Expr) ast.Expr {
	size := new(big.Rat).Abs(r)
	term := atom
	if size.Cmp(big.NewRat(1, 1)) != 0 {
		term = ast.NewMul(ast.NewNumberLiteral(size), atom)
	}
	switch {
	case sum == nil && r.Sign() < 0:
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: term}
	case sum == nil:
		return term
	case r.Sign() < 0:
		return ast.NewSub(sum, term)
	}
	return ast.NewAdd(sum, term)
}

// rootSpelling tells sqrt(q) from q^(1/2) and q^(k/2), which every route reads as different constants.
type rootSpelling struct {
	power int64 // k
	call  bool  // sqrt(q)
}

// numericRoots is the set of q whose sqrt(q) or q^(k/2) occur, with the spellings of each.
type numericRoots struct {
	numbers       map[string]*big.Rat
	spellings     map[string]map[rootSpelling]bool
	imaginaryUnit bool // the symbol i may be used for sqrt(-1)
	mentionsI     bool // and it occurs
}

func (r numericRoots) add(q *big.Rat, spelling rootSpelling) {
	key := q.RatString()
	r.numbers[key] = q
	if r.spellings[key] == nil {
		r.spellings[key] = map[rootSpelling]bool{}
	}
	r.spellings[key][spelling] = true
}

// related maps q to the expression of sqrt(q) in the independent square roots, for the dependent q only.
func (r numericRoots) related() map[string]ast.Expr {
	positive, negative := map[string]*big.Rat{}, map[string]*big.Rat{}
	for key, q := range r.numbers {
		if q.Sign() > 0 {
			positive[key] = q
		} else {
			negative[key] = q
		}
	}
	var images map[string]ast.Expr
	if r.throughI(positive, negative) {
		for _, q := range negative {
			p := new(big.Rat).Neg(q)
			positive[p.RatString()] = p
		}
		images = relatedPositiveRoots(positive)
		for key, q := range negative {
			p := new(big.Rat).Neg(q)
			root := images[p.RatString()]
			if root == nil {
				root = ast.NewCall("sqrt", ast.NewNumberLiteral(p))
			}
			images[key] = timesImaginaryUnit(root)
		}
	} else {
		images = relatedPositiveRoots(positive)
		for key, image := range relatedNegativeRoots(negative) {
			images[key] = image
		}
	}
	// 2^(3/2) beside sqrt(2) is one constant in two spellings as well, and so is 2^(3/2) beside the 2*sqrt(2) of sqrt(8).
	related := len(images) > 0
	for key, spellings := range r.spellings {
		if images[key] == nil && (len(spellings) > 1 || related && !spellings[rootSpelling{1, true}]) {
			images[key] = ast.NewCall("sqrt", ast.NewNumberLiteral(r.numbers[key]))
		}
	}
	return images
}

// throughI reports that a negative number takes part in a relation other than sqrt(q) = c*sqrt(p) between two of them,
// where i counts as sqrt(-1).
func (r numericRoots) throughI(positive, negative map[string]*big.Rat) bool {
	if !r.imaginaryUnit || len(negative) == 0 {
		return false
	}
	all, below := map[string]*big.Rat{}, map[string]*big.Rat{}
	for key, q := range positive {
		all[key] = q
	}
	for key, q := range negative {
		if _, square := rationalSquareRoot(new(big.Rat).Neg(q)); square && r.mentionsI {
			return true
		}
		all[key], below[key] = q, q
	}
	if r.mentionsI {
		minusOne := big.NewRat(-1, 1)
		all["-1"], below["-1"] = minusOne, minusOne
	}
	base := coprimePowerFreeBase(sortedConstants(all))
	classes := func(set map[string]*big.Rat) int {
		var columns [][]bool
		for _, q := range sortedConstants(set) {
			class := squareClass(q, base)
			if _, dependent := binaryCombination(columns, class); !dependent {
				columns = append(columns, class)
			}
		}
		return len(columns)
	}
	// Negative numbers of different classes are independent of each other and of the positive ones exactly when the
	// ranks add up.
	return classes(all) < classes(positive)+len(below)-len(relatedNegativeRoots(below))
}

// squareClass is the class of q modulo squares: its sign, and its exponents modulo 2 over pairwise coprime numbers none
// of which is a perfect power, so a product of some of them is a square only when it is empty.
func squareClass(q *big.Rat, base []*big.Int) []bool {
	class := make([]bool, len(base)+1)
	class[len(base)] = q.Sign() < 0
	for i, e := range exponentsOverBase(q, base) {
		class[i] = e%2 != 0
	}
	return class
}

// relatedPositiveRoots relates the square roots of positive numbers: sqrt(q) = c*prod sqrt(q_j) with c > 0.
func relatedPositiveRoots(set map[string]*big.Rat) map[string]ast.Expr {
	numbers := sortedConstants(set)
	base := coprimePowerFreeBase(numbers)
	images := map[string]ast.Expr{}
	var chosen []*big.Rat
	var columns [][]bool
	for _, q := range numbers {
		target := squareClass(q, base)
		subset, ok := binaryCombination(columns, target)
		if !ok {
			chosen, columns = append(chosen, q), append(columns, target)
			continue
		}
		square := new(big.Rat).Set(q)
		var product ast.Expr
		for i, used := range subset {
			if used {
				square.Quo(square, chosen[i])
				product = mulConstantFactor(product, ast.NewCall("sqrt", ast.NewNumberLiteral(chosen[i])))
			}
		}
		c, ok := rationalSquareRoot(square)
		if !ok {
			return map[string]ast.Expr{} // cannot happen: equal classes make square a positive square
		}
		if product == nil {
			images[q.RatString()] = ast.NewNumberLiteral(c)
			continue
		}
		images[q.RatString()] = addConstantTerm(nil, c, product)
	}
	return images
}

// relatedNegativeRoots relates sqrt(q) and sqrt(p), q and p negative, when q/p is the square of c > 0.
func relatedNegativeRoots(set map[string]*big.Rat) map[string]ast.Expr {
	images := map[string]ast.Expr{}
	var chosen []*big.Rat
	for _, q := range sortedConstants(set) {
		dependent := false
		for _, p := range chosen {
			if c, ok := rationalSquareRoot(new(big.Rat).Quo(q, p)); ok {
				images[q.RatString()] = addConstantTerm(nil, c, ast.NewCall("sqrt", ast.NewNumberLiteral(p)))
				dependent = true
				break
			}
		}
		if !dependent {
			chosen = append(chosen, q)
		}
	}
	return images
}

// timesImaginaryUnit is i*root, without a factor 1.
func timesImaginaryUnit(root ast.Expr) ast.Expr {
	unit := ast.NewComplex(new(big.Float), big.NewFloat(1))
	if c, ok := evalNumericRationalConstant(root); ok && c.Cmp(big.NewRat(1, 1)) == 0 {
		return unit
	}
	return ast.NewMul(unit, cloneExprAST(root))
}

func mulConstantFactor(product, factor ast.Expr) ast.Expr {
	if product == nil {
		return factor
	}
	return ast.NewMul(product, factor)
}

// coprimePowerFreeBase returns pairwise coprime integers above 1, none a perfect power, over which every |q| is a
// product of integer powers.
func coprimePowerFreeBase(numbers []*big.Rat) []*big.Int {
	one := big.NewInt(1)
	var base []*big.Int
	// insert refines base and n until everything is pairwise coprime: with g = gcd(b, n) > 1, b and n are products of
	// g, b/g and n/g, and the product of the pending numbers and the base falls by g each time.
	pending := make([]*big.Int, 0, 2*len(numbers))
	for _, q := range numbers {
		pending = append(pending, new(big.Int).Abs(q.Num()), new(big.Int).Set(q.Denom()))
	}
	for len(pending) > 0 {
		n := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if n.Cmp(one) <= 0 {
			continue
		}
		coprime := true
		for i, b := range base {
			g := new(big.Int).GCD(nil, nil, b, n)
			if g.Cmp(one) == 0 {
				continue
			}
			base = append(base[:i:i], base[i+1:]...)
			pending = append(pending, g, new(big.Int).Quo(b, g), new(big.Int).Quo(n, g))
			coprime = false
			break
		}
		if coprime {
			base = append(base, n)
		}
	}
	for i, b := range base {
		for k := b.BitLen(); k > 1; k-- {
			if r, ok := constantIntegerRoot(b, k); ok {
				base[i] = r
				break
			}
		}
	}
	sort.Slice(base, func(i, j int) bool { return base[i].Cmp(base[j]) < 0 })
	return base
}

func exponentsOverBase(q *big.Rat, base []*big.Int) []int64 {
	count := func(n, b *big.Int) (k int64) {
		n = new(big.Int).Abs(n)
		for {
			quo, rem := new(big.Int).QuoRem(n, b, new(big.Int))
			if rem.Sign() != 0 {
				return k
			}
			n = quo
			k++
		}
	}
	out := make([]int64, len(base))
	for i, b := range base {
		out[i] = count(q.Num(), b) - count(q.Denom(), b)
	}
	return out
}

// rationalCombination solves sum r_i*columns[i] = target for linearly independent columns.
func rationalCombination(columns [][]*big.Rat, target []*big.Rat) ([]*big.Rat, bool) {
	rows := make([][]*big.Rat, len(target))
	for i := range rows {
		rows[i] = make([]*big.Rat, len(columns)+1)
		for j, c := range columns {
			rows[i][j] = new(big.Rat).Set(c[i])
		}
		rows[i][len(columns)] = new(big.Rat).Set(target[i])
	}
	for j := range columns {
		pivot := j
		for pivot < len(rows) && rows[pivot][j].Sign() == 0 {
			pivot++
		}
		if pivot == len(rows) {
			return nil, false
		}
		rows[j], rows[pivot] = rows[pivot], rows[j]
		inverse := new(big.Rat).Inv(rows[j][j])
		for k := range rows[j] {
			rows[j][k] = new(big.Rat).Mul(rows[j][k], inverse)
		}
		for i := range rows {
			if i == j || rows[i][j].Sign() == 0 {
				continue
			}
			factor := rows[i][j]
			next := make([]*big.Rat, len(rows[i]))
			for k := range next {
				next[k] = new(big.Rat).Sub(rows[i][k], new(big.Rat).Mul(factor, rows[j][k]))
			}
			rows[i] = next
		}
	}
	for i := len(columns); i < len(rows); i++ {
		if rows[i][len(columns)].Sign() != 0 {
			return nil, false
		}
	}
	out := make([]*big.Rat, len(columns))
	for j := range out {
		out[j] = rows[j][len(columns)]
	}
	return out, true
}

// binaryCombination writes target as a sum modulo 2 of some of the independent columns.
func binaryCombination(columns [][]bool, target []bool) ([]bool, bool) {
	rows := make([][]bool, len(target))
	for i := range rows {
		rows[i] = make([]bool, len(columns)+1)
		for j, c := range columns {
			rows[i][j] = c[i]
		}
		rows[i][len(columns)] = target[i]
	}
	for j := range columns {
		pivot := j
		for pivot < len(rows) && !rows[pivot][j] {
			pivot++
		}
		if pivot == len(rows) {
			return nil, false
		}
		rows[j], rows[pivot] = rows[pivot], rows[j]
		for i := range rows {
			if i == j || !rows[i][j] {
				continue
			}
			next := make([]bool, len(rows[i]))
			for k := range next {
				next[k] = rows[i][k] != rows[j][k]
			}
			rows[i] = next
		}
	}
	for i := len(columns); i < len(rows); i++ {
		if rows[i][len(columns)] {
			return nil, false
		}
	}
	out := make([]bool, len(columns))
	for j := range out {
		out[j] = rows[j][len(columns)]
	}
	return out, true
}
