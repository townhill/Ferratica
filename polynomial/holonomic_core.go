package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// HolonomicDifferentialOperator represents
//
//	sum_{j=0}^r q_j(x) D_x^j A(x) = 0
//
// with polynomial coefficients q_j(x).
type HolonomicDifferentialOperator struct {
	Variable     string
	Coefficients []*PolyOverField
}

// PRecursiveOperator represents
//
//	sum_{k=0}^s p_k(n) a_{n+k} = 0
//
// with polynomial coefficients p_k(n).
type PRecursiveOperator struct {
	IndexVariable string
	Coefficients  []*PolyOverField
	Source        string
}

// DFiniteToRecurrenceString converts a D-finite differential equation for an
// ordinary generating function to the P-recursive coefficient recurrence from
// The Concrete Tetrahedron, Theorem 7.1.
func DFiniteToRecurrenceString(coeffsRaw, variableRaw, indexRaw string) (string, error) {
	variable := normalizeStandaloneVariable(variableRaw, "x")
	index := normalizeStandaloneVariable(indexRaw, "n")
	op, err := parseHolonomicDifferentialOperator(coeffsRaw, variable)
	if err != nil {
		return "", err
	}
	rec, err := op.ToPRecursive(index)
	if err != nil {
		return "", err
	}

	d := op.Degree()
	r := op.Order()
	var b strings.Builder
	b.WriteString("source = The Concrete Tetrahedron, Theorem 7.1 lines 5520-5564\n")
	b.WriteString("differential_operator = ")
	b.WriteString(op.String())
	b.WriteString("\n")
	b.WriteString(fmt.Sprintf("input_order = %d\n", r))
	b.WriteString(fmt.Sprintf("input_degree = %d\n", d))
	b.WriteString(fmt.Sprintf("recurrence_order_bound = %d\n", r+d))
	b.WriteString(fmt.Sprintf("recurrence_degree_bound = %d\n", r))
	b.WriteString("coefficient_formula = p_k(" + index + ") = sum_{j=max(0,k-d)}^{min(r,k)} q_{j,d+j-k}*(" + index + "+k-j+1)^(overline j)\n")
	for k, p := range rec.Coefficients {
		b.WriteString(fmt.Sprintf("p_%d(%s) = %s\n", k, index, p.String()))
	}
	offset, order := rec.EffectiveOffsetAndOrder()
	b.WriteString(fmt.Sprintf("effective_offset = %d\n", offset))
	b.WriteString(fmt.Sprintf("effective_order = %d\n", order))
	b.WriteString("recurrence = ")
	b.WriteString(rec.RecurrenceString("a"))
	return b.String(), nil
}

// HolonomicDataString returns source-backed definition and example data.
func HolonomicDataString(topicRaw ...string) (string, error) {
	topic := "definitions"
	if len(topicRaw) > 0 && strings.TrimSpace(topicRaw[0]) != "" {
		topic = strings.ToLower(strings.TrimSpace(topicRaw[0]))
	}
	switch topic {
	case "definition", "definitions", "overview", "holonomic":
		return strings.Join([]string{
			"source = The Concrete Tetrahedron lines 5504-5518",
			"holonomic_sequence = a sequence (a_n) is holonomic / P-recursive if polynomials p_0(n),...,p_r(n) satisfy sum_{k=0}^r p_k(n)*a_(n+k)=0, with p_0 and p_r nonzero away from finitely many singular indices",
			"holonomic_power_series = A(x) is D-finite if polynomials q_0(x),...,q_r(x) satisfy sum_{j=0}^r q_j(x)*D_x^j A(x)=0",
			"bridge = Theorem 7.1 constructively converts D-finite differential equations to P-recursive coefficient recurrences and conversely bounds the reverse direction",
			"command = dfinite_to_recurrence([q0(x), q1(x), ... , qr(x)], x, n)",
		}, "\n"), nil
	case "harmonic", "harmonic_numbers", "hn", "h_n":
		return strings.Join([]string{
			"source = The Concrete Tetrahedron lines 5496-5502",
			"sequence = H_n = sum_{k=1}^n 1/k, H_0 = 0",
			"kind = holonomic sequence, not polynomial, not C-finite, not hypergeometric, and not algebraic-coefficient sequence in the earlier chapter hierarchy",
			"order = 2",
			"degree = 1",
			"recurrence = (n + 1)*H_n - (2*n + 3)*H_(n+1) + (n + 2)*H_(n+2) = 0, n >= 0",
		}, "\n"), nil
	case "factorial", "n!", "factorial_gf":
		return strings.Join([]string{
			"source = The Concrete Tetrahedron lines 5566-5576",
			"sequence = a_n = n!",
			"p_recursive_recurrence = a_(n+1) - (n + 1)*a_n = 0, n >= 0",
			"ordinary_generating_function = A(x) = sum_{n>=0} n!*x^n",
			"dfinite_equation = x^2*A''(x) + (3*x - 1)*A'(x) + A(x) = 0",
			"conversion_example = dfinite_to_recurrence([1, 3*x - 1, x^2], x, n)",
		}, "\n"), nil
	case "theorem_7_1", "bridge", "conversion":
		return strings.Join([]string{
			"source = The Concrete Tetrahedron lines 5520-5564",
			"statement_1 = D-finite order r and degree d implies coefficient sequence P-recursive of order at most r+d and degree at most r",
			"statement_2 = P-recursive order r and degree d implies ordinary generating function D-finite of order at most d and degree at most r+d",
			"constructive_formula = q_j(x)=sum_i q_{j,i}x^i gives p_k(n)=sum_{j=max(0,k-d)}^{min(r,k)} q_{j,d+j-k}(n+k-j+1)^(overline j)",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unknown holonomic_data topic %q", topic)
	}
}

// PRecursiveDataString is an explicit alias surface for sequence-side users.
func PRecursiveDataString(topicRaw ...string) (string, error) {
	if len(topicRaw) == 0 || strings.TrimSpace(topicRaw[0]) == "" {
		return HolonomicDataString("definitions")
	}
	return HolonomicDataString(topicRaw[0])
}

// HolonomicClosureString reports The Concrete Tetrahedron closure properties.
func HolonomicClosureString(topicRaw ...string) (string, error) {
	topic := "all"
	if len(topicRaw) > 0 && strings.TrimSpace(topicRaw[0]) != "" {
		topic = strings.ToLower(strings.TrimSpace(topicRaw[0]))
	}
	all := map[string]string{
		"linear":      "linear_combination = alpha*A(x) + beta*B(x) is holonomic for fixed alpha,beta in the coefficient field",
		"product":     "cauchy_product = A(x)*B(x) is holonomic; hadamard_product = (a_n*b_n) is holonomic",
		"derivative":  "derivative_shift = A'(x) is holonomic and the forward shift (a_(n+1)) is holonomic",
		"integral":    "integral_sum = integral A(x) dx is holonomic and indefinite sums (sum_{k=0}^n a_k) are holonomic",
		"composition": "algebraic_composition = A(B(x)) is holonomic when B(x) is algebraic and B(0)=0",
		"subsequence": "rational_subsequence = (a_floor(u*n+v)) is holonomic for u,v in Q with u,v >= 0",
	}
	if topic == "all" || topic == "closures" || topic == "closure" {
		keys := []string{"linear", "product", "derivative", "integral", "composition", "subsequence"}
		lines := []string{"source = The Concrete Tetrahedron, Theorem 7.2 lines 5578-5588"}
		for _, key := range keys {
			lines = append(lines, all[key])
		}
		return strings.Join(lines, "\n"), nil
	}
	if item, ok := all[topic]; ok {
		return "source = The Concrete Tetrahedron, Theorem 7.2 lines 5578-5588\n" + item, nil
	}
	return "", fmt.Errorf("unknown holonomic_closure topic %q", topic)
}

func parseHolonomicDifferentialOperator(coeffsRaw, variable string) (*HolonomicDifferentialOperator, error) {
	parts, err := parseBracketCSVList(strings.TrimSpace(coeffsRaw))
	if err != nil {
		return nil, fmt.Errorf("dfinite coefficients must be a bracketed list [q0, q1, ...]: %w", err)
	}
	if len(parts) == 0 {
		return nil, fmt.Errorf("dfinite coefficient list must not be empty")
	}
	coeffs := make([]*PolyOverField, len(parts))
	for i, part := range parts {
		p, err := parseStandalonePoly(part, variable)
		if err != nil {
			return nil, fmt.Errorf("q_%d is not a polynomial in %s: %w", i, variable, err)
		}
		coeffs[i] = normalizePolyOverFieldInput(p)
	}
	op := &HolonomicDifferentialOperator{Variable: variable, Coefficients: coeffs}
	if op.leadingZero() {
		return nil, fmt.Errorf("highest derivative coefficient q_%d must be nonzero", len(coeffs)-1)
	}
	return op, nil
}

func (op *HolonomicDifferentialOperator) leadingZero() bool {
	if op == nil || len(op.Coefficients) == 0 {
		return true
	}
	return op.Coefficients[len(op.Coefficients)-1] == nil || op.Coefficients[len(op.Coefficients)-1].IsZero()
}

func (op *HolonomicDifferentialOperator) Order() int {
	if op == nil {
		return 0
	}
	return len(op.Coefficients) - 1
}

func (op *HolonomicDifferentialOperator) Degree() int {
	if op == nil {
		return 0
	}
	deg := 0
	for _, p := range op.Coefficients {
		if p != nil && !p.IsZero() && p.Degree() > deg {
			deg = p.Degree()
		}
	}
	return deg
}

func (op *HolonomicDifferentialOperator) ToPRecursive(indexVar string) (*PRecursiveOperator, error) {
	if op == nil || len(op.Coefficients) == 0 {
		return nil, fmt.Errorf("holonomic differential operator is empty")
	}
	indexVar = normalizeStandaloneVariable(indexVar, "n")
	r := op.Order()
	d := op.Degree()
	recCoeffs := make([]*PolyOverField, r+d+1)
	for k := 0; k <= r+d; k++ {
		sum := NewPolyOverFieldZero()
		jMin := max(0, k-d)
		jMax := min(r, k)
		for j := jMin; j <= jMax; j++ {
			i := d + j - k
			qji := getCoefficientForNonlinear(op.Coefficients[j], i)
			if qji == nil || qji.IsZero() {
				continue
			}
			rising := holonomicRisingPolynomial(indexVar, k-j+1, j)
			term := rising.Mul(NewPolyOverFieldConst(qji.Simplify()))
			sum = sum.Add(term)
		}
		recCoeffs[k] = normalizePolyOverFieldInput(sum)
	}
	return &PRecursiveOperator{
		IndexVariable: indexVar,
		Coefficients:  recCoeffs,
		Source:        "The Concrete Tetrahedron, Theorem 7.1",
	}, nil
}

func (op *HolonomicDifferentialOperator) String() string {
	if op == nil || len(op.Coefficients) == 0 {
		return "0 = 0"
	}
	var terms []string
	for j, q := range op.Coefficients {
		if q == nil || q.IsZero() {
			continue
		}
		switch j {
		case 0:
			terms = append(terms, holonomicFormatPolyProduct(q, "A("+op.Variable+")"))
		case 1:
			terms = append(terms, holonomicFormatPolyProduct(q, "D_"+op.Variable+" A("+op.Variable+")"))
		default:
			terms = append(terms, holonomicFormatPolyProduct(q, fmt.Sprintf("D_%s^%d A(%s)", op.Variable, j, op.Variable)))
		}
	}
	if len(terms) == 0 {
		return "0 = 0"
	}
	return holonomicJoinSignedTerms(terms) + " = 0"
}

func (rec *PRecursiveOperator) EffectiveOffsetAndOrder() (int, int) {
	if rec == nil || len(rec.Coefficients) == 0 {
		return 0, 0
	}
	first := -1
	last := -1
	for i, p := range rec.Coefficients {
		if p != nil && !p.IsZero() {
			if first < 0 {
				first = i
			}
			last = i
		}
	}
	if first < 0 {
		return 0, 0
	}
	return first, last - first
}

func (rec *PRecursiveOperator) RecurrenceString(seqName string) string {
	if rec == nil || len(rec.Coefficients) == 0 {
		return "0 = 0"
	}
	if strings.TrimSpace(seqName) == "" {
		seqName = "a"
	}
	var terms []string
	for k, p := range rec.Coefficients {
		if p == nil || p.IsZero() {
			continue
		}
		terms = append(terms, holonomicFormatPolyProduct(p, holonomicSequenceShift(seqName, rec.IndexVariable, k)))
	}
	if len(terms) == 0 {
		return "0 = 0"
	}
	return holonomicJoinSignedTerms(terms) + " = 0, " + rec.IndexVariable + " >= 0"
}

func holonomicRisingPolynomial(variable string, shift, order int) *PolyOverField {
	p := NewPolyOverFieldConst(rationalOne)
	for h := 0; h < order; h++ {
		p = p.Mul(holonomicLinearPolynomial(variable, shift+h))
	}
	return normalizePolyOverFieldInput(p)
}

func holonomicLinearPolynomial(variable string, constant int) *PolyOverField {
	p := NewPolyOverFieldVar(variable)
	if constant != 0 {
		p = p.Add(NewPolyOverFieldConst(NewRationalConst(big.NewRat(int64(constant), 1))))
	}
	return normalizePolyOverFieldInput(p)
}

func holonomicSequenceShift(seqName, indexVar string, shift int) string {
	if shift == 0 {
		return seqName + "_" + indexVar
	}
	if shift < 0 {
		return fmt.Sprintf("%s_(%s%d)", seqName, indexVar, shift)
	}
	return fmt.Sprintf("%s_(%s+%d)", seqName, indexVar, shift)
}

func holonomicFormatProduct(coeff, factor string) string {
	coeff = strings.TrimSpace(coeff)
	switch coeff {
	case "", "1":
		return factor
	case "-1":
		return "-" + factor
	}
	return "(" + coeff + ")*" + factor
}

func holonomicFormatPolyProduct(coeff *PolyOverField, factor string) string {
	if coeff == nil || coeff.IsZero() {
		return ""
	}
	if coeff.IsOne() {
		return factor
	}
	neg := coeff.Neg()
	if neg.IsOne() {
		return "-" + factor
	}
	if strings.HasPrefix(strings.TrimSpace(coeff.String()), "-") {
		return "-(" + neg.String() + ")*" + factor
	}
	return holonomicFormatProduct(coeff.String(), factor)
}

func holonomicJoinSignedTerms(terms []string) string {
	var b strings.Builder
	for i, term := range terms {
		term = strings.TrimSpace(term)
		if term == "" {
			continue
		}
		neg := strings.HasPrefix(term, "-")
		if i == 0 {
			b.WriteString(term)
		} else if neg {
			b.WriteString(" - ")
			b.WriteString(strings.TrimPrefix(term, "-"))
		} else {
			b.WriteString(" + ")
			b.WriteString(term)
		}
	}
	if b.Len() == 0 {
		return "0"
	}
	return b.String()
}
