package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// CFiniteSequence stores the finite CAS data for
//
//	a_(n+r) + c_(r-1)a_(n+r-1) + ... + c_0 a_n = 0.
type CFiniteSequence struct {
	Coefficients []*big.Rat // c_0,...,c_(r-1)
	Initials     []*big.Rat // a_0,...,a_(r-1)
}

func CFiniteDataString(coeffsRaw, initialsRaw string) (string, error) {
	seq, err := parseCFiniteSequence(coeffsRaw, initialsRaw)
	if err != nil {
		return "", err
	}
	gfNum, gfDen := seq.GeneratingFunctionPolynomials()
	closed := seq.RationalRootClosedFormString("n")
	lines := []string{
		"source = The Concrete Tetrahedron lines 2597-2603, 2687-2699, 2911-2955",
		fmt.Sprintf("order = %d", seq.Order()),
		"recurrence = " + seq.RecurrenceString("a"),
		"initial_values = " + formatRatList(seq.Initials),
		"characteristic_polynomial = " + seq.CharacteristicPolynomialString("x"),
		"ordinary_generating_function = (" + gfNum + ") / (" + gfDen + ")",
		"closed_form = " + closed,
		"closure_properties = sum order <= r+s; product order <= r*s; partial_sum order <= r+1; subsequence a_(m*n) order <= r",
	}
	return strings.Join(lines, "\n"), nil
}

func CFiniteTermString(coeffsRaw, initialsRaw, indexRaw string) (string, error) {
	seq, err := parseCFiniteSequence(coeffsRaw, initialsRaw)
	if err != nil {
		return "", err
	}
	nBig, err := parseNonNegativeIntBigExpr(indexRaw, "cfinite_term index")
	if err != nil {
		return "", err
	}
	if !nBig.IsInt64() || nBig.Int64() > 10000 {
		return "", fmt.Errorf("cfinite_term index too large (max 10000)")
	}
	n := int(nBig.Int64())
	terms := seq.Terms(n + 1)
	return terms[n].RatString(), nil
}

func CFiniteGeneratingFunctionString(coeffsRaw, initialsRaw, variableRaw string) (string, error) {
	seq, err := parseCFiniteSequence(coeffsRaw, initialsRaw)
	if err != nil {
		return "", err
	}
	variable := normalizeStandaloneVariable(variableRaw, "x")
	num, den := seq.GeneratingFunctionPolynomialsIn(variable)
	return strings.Join([]string{
		"source = The Concrete Tetrahedron lines 2911-2955",
		"ordinary_generating_function = (" + num + ") / (" + den + ")",
		"denominator_rule = 1 + c_(r-1)*" + variable + " + ... + c_0*" + variable + "^r",
	}, "\n"), nil
}

func CFiniteFromGeneratingFunctionString(numRaw, denRaw, variableRaw string) (string, error) {
	variable := normalizeStandaloneVariable(variableRaw, "x")
	numPoly, err := parseStandalonePoly(numRaw, variable)
	if err != nil {
		return "", fmt.Errorf("cfinite_from_gf numerator: %w", err)
	}
	denPoly, err := parseStandalonePoly(denRaw, variable)
	if err != nil {
		return "", fmt.Errorf("cfinite_from_gf denominator: %w", err)
	}
	numCoeffs, err := polyOverFieldRatCoeffs(numPoly)
	if err != nil {
		return "", fmt.Errorf("cfinite_from_gf numerator must have rational coefficients: %w", err)
	}
	denCoeffs, err := polyOverFieldRatCoeffs(denPoly)
	if err != nil {
		return "", fmt.Errorf("cfinite_from_gf denominator must have rational coefficients: %w", err)
	}
	if len(denCoeffs) == 0 || denCoeffs[0].Sign() == 0 {
		return "", fmt.Errorf("cfinite_from_gf denominator constant term must be nonzero")
	}
	denConst := new(big.Rat).Set(denCoeffs[0])
	for i := range numCoeffs {
		numCoeffs[i] = new(big.Rat).Quo(numCoeffs[i], denConst)
	}
	for i := range denCoeffs {
		denCoeffs[i] = new(big.Rat).Quo(denCoeffs[i], denConst)
	}
	r := len(denCoeffs) - 1
	if r <= 0 {
		return "", fmt.Errorf("cfinite_from_gf denominator must have positive degree")
	}
	coeffs := make([]*big.Rat, r)
	for j := 0; j < r; j++ {
		coeffs[j] = new(big.Rat).Set(denCoeffs[r-j])
	}
	initials := make([]*big.Rat, r)
	for m := 0; m < r; m++ {
		val := ratAt(numCoeffs, m)
		for j := 1; j <= m; j++ {
			val = new(big.Rat).Sub(val, new(big.Rat).Mul(denCoeffs[j], initials[m-j]))
		}
		initials[m] = val
	}
	seq := &CFiniteSequence{Coefficients: coeffs, Initials: initials}
	return strings.Join([]string{
		"source = The Concrete Tetrahedron Theorem 4.3 lines 2911-2955",
		"coefficients = " + formatRatList(seq.Coefficients),
		"initial_values = " + formatRatList(seq.Initials),
		"recurrence = " + seq.RecurrenceString("a"),
	}, "\n"), nil
}

func CFiniteClosureString(kindRaw string, args ...string) (string, error) {
	kind := strings.ToLower(strings.TrimSpace(kindRaw))
	if kind == "" {
		return "", fmt.Errorf("cfinite_closure kind must not be empty")
	}
	switch kind {
	case "sum", "add", "addition":
		if len(args) != 4 {
			return "", fmt.Errorf("usage: cfinite_closure(sum, c1, a1, c2, a2)")
		}
		u, err := parseCFiniteSequence(args[0], args[1])
		if err != nil {
			return "", err
		}
		v, err := parseCFiniteSequence(args[2], args[3])
		if err != nil {
			return "", err
		}
		bound := u.Order() + v.Order()
		return cfiniteClosureFromTerms("sum", bound, func(count int) []*big.Rat {
			ut, vt := u.Terms(count), v.Terms(count)
			out := make([]*big.Rat, count)
			for i := range out {
				out[i] = new(big.Rat).Add(ut[i], vt[i])
			}
			return out
		})
	case "product", "mul", "hadamard":
		if len(args) != 4 {
			return "", fmt.Errorf("usage: cfinite_closure(product, c1, a1, c2, a2)")
		}
		u, err := parseCFiniteSequence(args[0], args[1])
		if err != nil {
			return "", err
		}
		v, err := parseCFiniteSequence(args[2], args[3])
		if err != nil {
			return "", err
		}
		bound := u.Order() * v.Order()
		return cfiniteClosureFromTerms("product", bound, func(count int) []*big.Rat {
			ut, vt := u.Terms(count), v.Terms(count)
			out := make([]*big.Rat, count)
			for i := range out {
				out[i] = new(big.Rat).Mul(ut[i], vt[i])
			}
			return out
		})
	case "partial_sum", "sum_prefix", "prefix_sum":
		if len(args) != 2 {
			return "", fmt.Errorf("usage: cfinite_closure(partial_sum, c, a)")
		}
		u, err := parseCFiniteSequence(args[0], args[1])
		if err != nil {
			return "", err
		}
		bound := u.Order() + 1
		return cfiniteClosureFromTerms("partial_sum", bound, func(count int) []*big.Rat {
			ut := u.Terms(count)
			out := make([]*big.Rat, count)
			sum := new(big.Rat)
			for i := range out {
				sum = new(big.Rat).Add(sum, ut[i])
				out[i] = new(big.Rat).Set(sum)
			}
			return out
		})
	case "subsequence", "stride":
		if len(args) != 3 {
			return "", fmt.Errorf("usage: cfinite_closure(subsequence, c, a, m)")
		}
		u, err := parseCFiniteSequence(args[0], args[1])
		if err != nil {
			return "", err
		}
		mBig, err := parsePositiveIntBigExpr(args[2], "subsequence stride")
		if err != nil {
			return "", err
		}
		if !mBig.IsInt64() || mBig.Int64() > 1000 {
			return "", fmt.Errorf("subsequence stride too large (max 1000)")
		}
		m := int(mBig.Int64())
		bound := u.Order()
		return cfiniteClosureFromTerms("subsequence", bound, func(count int) []*big.Rat {
			ut := u.Terms((count-1)*m + 1)
			out := make([]*big.Rat, count)
			for i := range out {
				out[i] = new(big.Rat).Set(ut[i*m])
			}
			return out
		})
	default:
		return "", fmt.Errorf("unknown cfinite_closure kind %q", kindRaw)
	}
}

func parseCFiniteSequence(coeffsRaw, initialsRaw string) (*CFiniteSequence, error) {
	coeffs, err := parseRatList(coeffsRaw, "cfinite coefficients")
	if err != nil {
		return nil, err
	}
	initials, err := parseRatList(initialsRaw, "cfinite initial values")
	if err != nil {
		return nil, err
	}
	if len(coeffs) == 0 {
		return nil, fmt.Errorf("cfinite recurrence needs at least one coefficient")
	}
	if len(initials) != len(coeffs) {
		return nil, fmt.Errorf("cfinite initial value count %d must match recurrence order %d", len(initials), len(coeffs))
	}
	if coeffs[0].Sign() == 0 {
		return nil, fmt.Errorf("cfinite c_0 must be nonzero")
	}
	return &CFiniteSequence{Coefficients: coeffs, Initials: initials}, nil
}

func parseRatList(raw, what string) ([]*big.Rat, error) {
	parts, err := parseBracketCSVList(strings.TrimSpace(raw))
	if err != nil {
		return nil, fmt.Errorf("%s must be a bracketed list: %w", what, err)
	}
	out := make([]*big.Rat, len(parts))
	for i, part := range parts {
		rf, _, err := parseStandaloneRational(part, "x")
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", what, i, err)
		}
		rat, ok := algorithmHyperConstantRat(rf)
		if !ok {
			return nil, fmt.Errorf("%s[%d] must be a rational constant", what, i)
		}
		out[i] = rat
	}
	return out, nil
}

func (s *CFiniteSequence) Order() int {
	if s == nil {
		return 0
	}
	return len(s.Coefficients)
}

func (s *CFiniteSequence) Terms(count int) []*big.Rat {
	if count <= 0 {
		return nil
	}
	out := make([]*big.Rat, count)
	for i := 0; i < count; i++ {
		if i < len(s.Initials) {
			out[i] = new(big.Rat).Set(s.Initials[i])
			continue
		}
		sum := new(big.Rat)
		r := s.Order()
		for j := 0; j < r; j++ {
			sum.Add(sum, new(big.Rat).Mul(s.Coefficients[j], out[i-r+j]))
		}
		out[i] = sum.Neg(sum)
	}
	return out
}

func (s *CFiniteSequence) RecurrenceString(name string) string {
	r := s.Order()
	terms := []string{fmt.Sprintf("%s_(n+%d)", name, r)}
	for j := r - 1; j >= 0; j-- {
		c := s.Coefficients[j]
		if c.Sign() == 0 {
			continue
		}
		shift := "n"
		if j > 0 {
			shift = fmt.Sprintf("n+%d", j)
		}
		terms = append(terms, "("+c.RatString()+")*"+name+"_("+shift+")")
	}
	return strings.Join(terms, " + ") + " = 0, n >= 0"
}

func (s *CFiniteSequence) CharacteristicPolynomialString(variable string) string {
	r := s.Order()
	coeffs := make([]*big.Rat, r+1)
	for i := range coeffs {
		coeffs[i] = new(big.Rat)
	}
	coeffs[r] = big.NewRat(1, 1)
	for j := 0; j < r; j++ {
		coeffs[j] = new(big.Rat).Set(s.Coefficients[j])
	}
	return formatRatPolynomial(coeffs, variable)
}

func (s *CFiniteSequence) GeneratingFunctionPolynomials() (string, string) {
	return s.GeneratingFunctionPolynomialsIn("x")
}

func (s *CFiniteSequence) GeneratingFunctionPolynomialsIn(variable string) (string, string) {
	r := s.Order()
	q := make([]*big.Rat, r+1)
	q[0] = big.NewRat(1, 1)
	for j := 1; j <= r; j++ {
		q[j] = new(big.Rat).Set(s.Coefficients[r-j])
	}
	p := make([]*big.Rat, r)
	for m := 0; m < r; m++ {
		sum := new(big.Rat)
		for j := 0; j <= m; j++ {
			sum.Add(sum, new(big.Rat).Mul(q[j], s.Initials[m-j]))
		}
		p[m] = sum
	}
	return formatRatPolynomial(p, variable), formatRatPolynomial(q, variable)
}

func (s *CFiniteSequence) RationalRootClosedFormString(indexVar string) string {
	roots, ok := s.rationalCharacteristicRoots()
	if !ok {
		return "not available over Q; characteristic polynomial has non-rational irreducible factors"
	}
	var basis []cfiniteBasisTerm
	for _, root := range roots {
		for power := 0; power < root.Mult; power++ {
			basis = append(basis, cfiniteBasisTerm{Root: root.Root, Power: power})
		}
	}
	constants, ok := solveCFiniteClosedFormConstants(basis, s.Initials)
	if !ok {
		return "rational-root basis found but initial-value linear system was singular"
	}
	var terms []string
	for i, b := range basis {
		if constants[i].Sign() == 0 {
			continue
		}
		terms = append(terms, "("+constants[i].RatString()+")*"+b.String(indexVar))
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " + ")
}

type cfiniteRoot struct {
	Root *big.Rat
	Mult int
}

type cfiniteBasisTerm struct {
	Root  *big.Rat
	Power int
}

func (b cfiniteBasisTerm) String(indexVar string) string {
	base := "(" + b.Root.RatString() + ")^" + indexVar
	if b.Power == 0 {
		return base
	}
	return indexVar + "^" + fmt.Sprintf("%d", b.Power) + "*" + base
}

func (s *CFiniteSequence) rationalCharacteristicRoots() ([]cfiniteRoot, bool) {
	p, err := parseStandalonePoly(s.CharacteristicPolynomialString("x"), "x")
	if err != nil {
		return nil, false
	}
	factors, err := FactorUnivariateQ(p)
	if err != nil {
		return nil, false
	}
	rootMult := map[string]cfiniteRoot{}
	order := []string{}
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f == nil || f.IsZero() {
			continue
		}
		if f.Degree() == 0 {
			continue
		}
		if f.Degree() != 1 {
			return nil, false
		}
		lc := getCoefficientForNonlinear(f, 1)
		cc := getCoefficientForNonlinear(f, 0)
		lcRat, ok1 := algorithmHyperConstantRat(lc)
		ccRat, ok2 := algorithmHyperConstantRat(cc)
		if !ok1 || !ok2 || lcRat.Sign() == 0 {
			return nil, false
		}
		root := new(big.Rat).Neg(ccRat)
		root.Quo(root, lcRat)
		key := root.RatString()
		item, exists := rootMult[key]
		if !exists {
			item = cfiniteRoot{Root: root, Mult: 0}
			order = append(order, key)
		}
		item.Mult++
		rootMult[key] = item
	}
	out := make([]cfiniteRoot, 0, len(order))
	for _, key := range order {
		out = append(out, rootMult[key])
	}
	return out, len(out) > 0
}

func solveCFiniteClosedFormConstants(basis []cfiniteBasisTerm, initials []*big.Rat) ([]*big.Rat, bool) {
	n := len(basis)
	if n == 0 || len(initials) < n {
		return nil, false
	}
	a := make([][]*big.Rat, n)
	for row := 0; row < n; row++ {
		a[row] = make([]*big.Rat, n+1)
		for col, b := range basis {
			a[row][col] = cfiniteBasisValue(b, row)
		}
		a[row][n] = new(big.Rat).Set(initials[row])
	}
	sol, ok := solveCFiniteRatLinearSystem(a)
	return sol, ok
}

func cfiniteBasisValue(b cfiniteBasisTerm, n int) *big.Rat {
	val := cfiniteRatPow(b.Root, n)
	if b.Power > 0 {
		val.Mul(val, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(int64(n)), big.NewInt(int64(b.Power)), nil)))
	}
	return val
}

func cfiniteClosureFromTerms(kind string, bound int, termFn func(int) []*big.Rat) (string, error) {
	if bound < 1 {
		bound = 1
	}
	count := max(2*bound+10, 20)
	terms := termFn(count)
	coeffs, ok := inferCFiniteRecurrence(terms, bound)
	if !ok {
		return "", fmt.Errorf("cfinite_closure: failed to recover recurrence up to order bound %d", bound)
	}
	initials := make([]*big.Rat, len(coeffs))
	for i := range initials {
		initials[i] = new(big.Rat).Set(terms[i])
	}
	seq := &CFiniteSequence{Coefficients: coeffs, Initials: initials}
	num, den := seq.GeneratingFunctionPolynomials()
	return strings.Join([]string{
		"source = The Concrete Tetrahedron Theorem 4.2 lines 2799-2805",
		"closure = " + kind,
		fmt.Sprintf("order_bound = %d", bound),
		fmt.Sprintf("recovered_order = %d", seq.Order()),
		"coefficients = " + formatRatList(seq.Coefficients),
		"initial_values = " + formatRatList(seq.Initials),
		"recurrence = " + seq.RecurrenceString("a"),
		"ordinary_generating_function = (" + num + ") / (" + den + ")",
	}, "\n"), nil
}

func inferCFiniteRecurrence(terms []*big.Rat, maxOrder int) ([]*big.Rat, bool) {
	for order := 1; order <= maxOrder; order++ {
		eqs := len(terms) - order
		if eqs < order {
			continue
		}
		mat := make([][]*big.Rat, eqs)
		for row := 0; row < eqs; row++ {
			mat[row] = make([]*big.Rat, order+1)
			for col := 0; col < order; col++ {
				mat[row][col] = new(big.Rat).Set(terms[row+col])
			}
			mat[row][order] = new(big.Rat).Neg(terms[row+order])
		}
		sol, ok := solveCFiniteRatLinearSystem(mat)
		if !ok {
			continue
		}
		if verifyCFiniteCoeffs(terms, sol) {
			return sol, true
		}
	}
	return nil, false
}

func verifyCFiniteCoeffs(terms []*big.Rat, coeffs []*big.Rat) bool {
	r := len(coeffs)
	for n := 0; n+r < len(terms); n++ {
		sum := new(big.Rat).Set(terms[n+r])
		for j := 0; j < r; j++ {
			sum.Add(sum, new(big.Rat).Mul(coeffs[j], terms[n+j]))
		}
		if sum.Sign() != 0 {
			return false
		}
	}
	return true
}

func solveCFiniteRatLinearSystem(mat [][]*big.Rat) ([]*big.Rat, bool) {
	if len(mat) == 0 {
		return nil, false
	}
	rows, cols := len(mat), len(mat[0])-1
	a := make([][]*big.Rat, rows)
	for i := range mat {
		if len(mat[i]) != cols+1 {
			return nil, false
		}
		a[i] = make([]*big.Rat, cols+1)
		for j := range mat[i] {
			a[i][j] = new(big.Rat).Set(mat[i][j])
		}
	}
	pivotRow := 0
	pivotForCol := make([]int, cols)
	for i := range pivotForCol {
		pivotForCol[i] = -1
	}
	for col := 0; col < cols && pivotRow < rows; col++ {
		pivot := -1
		for r := pivotRow; r < rows; r++ {
			if a[r][col].Sign() != 0 {
				pivot = r
				break
			}
		}
		if pivot == -1 {
			continue
		}
		a[pivotRow], a[pivot] = a[pivot], a[pivotRow]
		inv := new(big.Rat).Inv(a[pivotRow][col])
		for c := col; c <= cols; c++ {
			a[pivotRow][c].Mul(a[pivotRow][c], inv)
		}
		for r := 0; r < rows; r++ {
			if r == pivotRow || a[r][col].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(a[r][col])
			for c := col; c <= cols; c++ {
				a[r][c].Sub(a[r][c], new(big.Rat).Mul(factor, a[pivotRow][c]))
			}
		}
		pivotForCol[col] = pivotRow
		pivotRow++
	}
	for r := 0; r < rows; r++ {
		allZero := true
		for c := 0; c < cols; c++ {
			if a[r][c].Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero && a[r][cols].Sign() != 0 {
			return nil, false
		}
	}
	sol := make([]*big.Rat, cols)
	for c := 0; c < cols; c++ {
		if pivotForCol[c] >= 0 {
			sol[c] = new(big.Rat).Set(a[pivotForCol[c]][cols])
		} else {
			sol[c] = new(big.Rat)
		}
	}
	return sol, true
}

func polyOverFieldRatCoeffs(p *PolyOverField) ([]*big.Rat, error) {
	p = normalizePolyOverFieldInput(p)
	deg := 0
	if p != nil && !p.IsZero() {
		deg = p.Degree()
	}
	out := make([]*big.Rat, deg+1)
	for i := range out {
		out[i] = new(big.Rat)
	}
	for e := 0; e <= deg; e++ {
		c := getCoefficientForNonlinear(p, e)
		rat, ok := algorithmHyperConstantRat(c)
		if !ok {
			return nil, fmt.Errorf("coefficient of degree %d is not rational", e)
		}
		out[e] = rat
	}
	return out, nil
}

func ratAt(list []*big.Rat, i int) *big.Rat {
	if i < 0 || i >= len(list) || list[i] == nil {
		return new(big.Rat)
	}
	return new(big.Rat).Set(list[i])
}

func cfiniteRatPow(r *big.Rat, n int) *big.Rat {
	out := big.NewRat(1, 1)
	if n == 0 {
		return out
	}
	base := new(big.Rat).Set(r)
	for i := 0; i < n; i++ {
		out.Mul(out, base)
	}
	return out
}

func formatRatList(items []*big.Rat) string {
	parts := make([]string, len(items))
	for i, item := range items {
		if item == nil {
			parts[i] = "0"
		} else {
			parts[i] = item.RatString()
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatRatPolynomial(coeffs []*big.Rat, variable string) string {
	var terms []string
	for exp := len(coeffs) - 1; exp >= 0; exp-- {
		c := coeffs[exp]
		if c == nil || c.Sign() == 0 {
			continue
		}
		abs := new(big.Rat).Abs(c)
		body := ""
		if exp == 0 {
			body = abs.RatString()
		} else {
			if abs.Cmp(big.NewRat(1, 1)) != 0 {
				body = abs.RatString() + "*"
			}
			body += variable
			if exp > 1 {
				body += fmt.Sprintf("^%d", exp)
			}
		}
		if len(terms) == 0 {
			if c.Sign() < 0 {
				terms = append(terms, "-"+body)
			} else {
				terms = append(terms, body)
			}
		} else if c.Sign() < 0 {
			terms = append(terms, "- "+body)
		} else {
			terms = append(terms, "+ "+body)
		}
	}
	if len(terms) == 0 {
		return "0"
	}
	return strings.Join(terms, " ")
}
