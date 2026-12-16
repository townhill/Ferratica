package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

const rootSystemSource = "Hall Ch.8 Definitions 8.1, 8.2, 8.10, 8.31; Hall Theorems 8.48-8.50; Fulton-Harris Lecture 21 and Appendix D"

type lieRootSystemSpec struct {
	Label      string
	Rank       int
	Cartan     [][]int
	Components []lieRootSystemComponent
}

type lieRootSystemComponent struct {
	Label          string
	Family         string
	Rank           int
	Cartan         [][]int
	SimpleRootDesc []string
	LieAlgebra     string
	Classification string
	DualLabel      string
	Irreducible    bool
}

type lieDynkinBond struct {
	I     int
	J     int
	Lines int
	Arrow string
}

type lieRootSystemAxiomReport struct {
	Spans              bool
	Reduced            bool
	ReflectionClosed   bool
	Crystallographic   bool
	RootCount          int
	PositiveRootCount  int
	SimpleRootCount    int
	ReflectionChecked  int
	CrystallographicOK int
}

func RootSystemDataString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	roots, err := lieEnumerateRootCoords(rs.Cartan)
	if err != nil {
		return "", err
	}
	positive := liePositiveRootCoords(roots)
	report := lieVerifyRootSystemAxioms(rs.Cartan, roots)
	return formatBlumFields(
		"root_system = "+rs.Label,
		fmt.Sprintf("rank = %d", rs.Rank),
		"components = "+formatLieComponentLabels(rs.Components),
		fmt.Sprintf("reducible = %t", len(rs.Components) > 1 || !lieDynkinConnected(rs.Cartan)),
		"classification = "+lieRootSystemClassificationSummary(rs),
		"cartan_matrix = "+formatIntMatrix(rs.Cartan),
		"cartan_convention = entry(i,j)=<alpha_i,alpha_j^vee>",
		"dynkin_bonds = "+formatLieDynkinBonds(lieDynkinBonds(rs.Cartan)),
		"simple_roots = "+formatLieSimpleRootDescriptions(rs),
		"positive_roots_simple_coordinates = "+formatLieRootCoordList(positive),
		fmt.Sprintf("root_count = %d", len(roots)),
		fmt.Sprintf("positive_root_count = %d", len(positive)),
		"weyl_group_order = "+lieRootSystemWeylOrder(rs).String(),
		"dual_root_system = "+lieRootSystemDualLabel(rs),
		fmt.Sprintf("axioms_verified = %t", report.Spans && report.Reduced && report.ReflectionClosed && report.Crystallographic),
		"source = "+rootSystemSource,
	), nil
}

func RootSystemValidateString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	roots, err := lieEnumerateRootCoords(rs.Cartan)
	if err != nil {
		return "", err
	}
	report := lieVerifyRootSystemAxioms(rs.Cartan, roots)
	return formatBlumFields(
		"root_system = "+rs.Label,
		fmt.Sprintf("rank = %d", rs.Rank),
		fmt.Sprintf("spans_E = %t", report.Spans),
		fmt.Sprintf("reduced_only_pm_multiples = %t", report.Reduced),
		fmt.Sprintf("closed_under_all_root_reflections = %t", report.ReflectionClosed),
		fmt.Sprintf("crystallographic_integrality = %t", report.Crystallographic),
		fmt.Sprintf("root_count = %d", report.RootCount),
		fmt.Sprintf("positive_root_count = %d", report.PositiveRootCount),
		fmt.Sprintf("simple_root_count = %d", report.SimpleRootCount),
		fmt.Sprintf("reflection_pairs_checked = %d", report.ReflectionChecked),
		fmt.Sprintf("integer_pairings_checked = %d", report.CrystallographicOK),
		fmt.Sprintf("axioms_verified = %t", report.Spans && report.Reduced && report.ReflectionClosed && report.Crystallographic),
		"source = Hall Definition 8.1 and Definition 8.31",
	), nil
}

func RootSystemCartanMatrixString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"root_system = "+rs.Label,
		"cartan_matrix = "+formatIntMatrix(rs.Cartan),
		"convention = entry(i,j)=<alpha_i,alpha_j^vee>",
		"dynkin_bonds = "+formatLieDynkinBonds(lieDynkinBonds(rs.Cartan)),
		"source = Hall Definition 8.10 and Definition 8.31",
	), nil
}

func RootSystemDynkinDiagramString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"root_system = "+rs.Label,
		"dynkin_bonds = "+formatLieDynkinBonds(lieDynkinBonds(rs.Cartan)),
		"connected_components = "+formatLieDynkinComponents(lieDynkinComponents(rs.Cartan)),
		fmt.Sprintf("connected = %t", lieDynkinConnected(rs.Cartan)),
		fmt.Sprintf("irreducible = %t", lieDynkinConnected(rs.Cartan)),
		"diagram_rule = single/double/triple bonds encode angles 2pi/3, 3pi/4, 5pi/6; arrows point from longer roots to shorter roots",
		"source = Hall Definition 8.31 and Proposition 8.32",
	), nil
}

func DualRootSystemString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	dual := lieRootSystemDualLabel(rs)
	return formatBlumFields(
		"root_system = "+rs.Label,
		"dual_root_system = "+dual,
		"dual_cartan_matrix = "+formatIntMatrix(lieTransposeIntMatrix(rs.Cartan)),
		"same_weyl_group = true",
		"rule = alpha^vee = 2*alpha/<alpha,alpha>",
		"source = Hall Definition 8.10 and Proposition 8.11; Fulton-Harris Lemma D.34",
	), nil
}

func RootSystemClassificationString(familyRaw, rankRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	return formatBlumFields(
		"root_system = "+rs.Label,
		"classification = "+lieRootSystemClassificationSummary(rs),
		fmt.Sprintf("irreducible = %t", len(rs.Components) == 1 && lieDynkinConnected(rs.Cartan)),
		fmt.Sprintf("reducible = %t", len(rs.Components) > 1 || !lieDynkinConnected(rs.Cartan)),
		"components = "+formatLieComponentLabels(rs.Components),
		"theorem = irreducible root systems are A_n, B_n, C_n, D_n, G2, F4, E6, E7, E8 up to low-rank coincidences",
		"source = Hall Theorems 8.48-8.50 and Fulton-Harris Theorem 21.11",
	), nil
}

func RootReflectionString(familyRaw, rankRaw, vectorRaw, simpleIndexRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	vector, err := parseLieIntVector(vectorRaw, "root vector")
	if err != nil {
		return "", err
	}
	if len(vector) != rs.Rank {
		return "", fmt.Errorf("root vector for %s must have length %d, got %d", rs.Label, rs.Rank, len(vector))
	}
	idx, err := strconv.Atoi(strings.TrimSpace(simpleIndexRaw))
	if err != nil || idx < 1 || idx > rs.Rank {
		return "", fmt.Errorf("simple root index must be an integer from 1 to %d", rs.Rank)
	}
	pairing := lieRootPairingWithSimpleCoroot(vector, rs.Cartan, idx-1)
	reflected := lieReflectRootCoords(vector, rs.Cartan, idx-1)
	return formatBlumFields(
		"root_system = "+rs.Label,
		"input_simple_coordinates = "+formatLieIntVector(vector),
		fmt.Sprintf("simple_reflection = s%d", idx),
		fmt.Sprintf("pairing_with_alpha%d_coroot = %d", idx, pairing),
		"reflected_simple_coordinates = "+formatLieIntVector(reflected),
		"formula = s_i(beta)=beta-<beta,alpha_i^vee>*alpha_i",
		"source = Hall Definition 8.1 and Definition 8.2",
	), nil
}

func WeylActionString(familyRaw, rankRaw, wordRaw, vectorRaw string) (string, error) {
	rs, err := parseLieRootSystemSpec(familyRaw, rankRaw)
	if err != nil {
		return "", err
	}
	word, err := parseLieIntVector(wordRaw, "Weyl word")
	if err != nil {
		return "", err
	}
	vector, err := parseLieIntVector(vectorRaw, "root vector")
	if err != nil {
		return "", err
	}
	if len(vector) != rs.Rank {
		return "", fmt.Errorf("root vector for %s must have length %d, got %d", rs.Label, rs.Rank, len(vector))
	}
	current := append([]int(nil), vector...)
	steps := make([]string, 0, len(word))
	for _, idx := range word {
		if idx < 1 || idx > rs.Rank {
			return "", fmt.Errorf("Weyl word index %d out of range 1..%d", idx, rs.Rank)
		}
		current = lieReflectRootCoords(current, rs.Cartan, idx-1)
		steps = append(steps, fmt.Sprintf("s%d:%s", idx, formatLieIntVector(current)))
	}
	return formatBlumFields(
		"root_system = "+rs.Label,
		"input_simple_coordinates = "+formatLieIntVector(vector),
		"word = "+formatLieIntVector(word),
		"application_order = left_to_right",
		"steps = ["+strings.Join(steps, ", ")+"]",
		"output_simple_coordinates = "+formatLieIntVector(current),
		"source = Hall Definition 8.2 and Proposition 8.24",
	), nil
}

func parseLieRootSystemSpec(familyRaw, rankRaw string) (*lieRootSystemSpec, error) {
	family := strings.Trim(strings.TrimSpace(familyRaw), "\"'")
	rankText := strings.Trim(strings.TrimSpace(rankRaw), "\"'")
	if family == "" {
		return nil, fmt.Errorf("root system family is required")
	}
	if rankText != "" {
		rank, err := strconv.Atoi(rankText)
		if err != nil {
			return nil, fmt.Errorf("rank must be an integer")
		}
		comp, err := lieRootSystemComponentFor(strings.ToUpper(family), rank)
		if err != nil {
			return nil, err
		}
		return lieRootSystemSpecFromComponents([]lieRootSystemComponent{comp}), nil
	}
	parts := lieSplitRootSystemComponents(family)
	if len(parts) == 0 {
		return nil, fmt.Errorf("root system label %q has no components (expected a label such as A2, B3, G2, sl3, or a product such as A2xB2)", familyRaw)
	}
	components := make([]lieRootSystemComponent, 0, len(parts))
	for _, part := range parts {
		comp, err := lieParseRootSystemComponent(part)
		if err != nil {
			return nil, err
		}
		components = append(components, comp)
	}
	return lieRootSystemSpecFromComponents(components), nil
}

func lieSplitRootSystemComponents(raw string) []string {
	raw = strings.ReplaceAll(raw, " ", "")
	raw = strings.ReplaceAll(raw, "×", "+")
	raw = strings.ReplaceAll(raw, "*", "+")
	raw = strings.ReplaceAll(raw, "X", "x")
	if strings.Contains(raw, "+") {
		return strings.FieldsFunc(raw, func(r rune) bool { return r == '+' })
	}
	if strings.Contains(raw, "x") && !strings.HasPrefix(strings.ToLower(raw), "sl") {
		return strings.FieldsFunc(raw, func(r rune) bool { return r == 'x' })
	}
	return []string{raw}
}

func lieParseRootSystemComponent(raw string) (lieRootSystemComponent, error) {
	part := strings.Trim(strings.TrimSpace(raw), "\"'")
	if part == "" {
		return lieRootSystemComponent{}, fmt.Errorf("empty root system component")
	}
	low := strings.ToLower(part)
	if strings.HasPrefix(low, "sl") {
		n, err := strconv.Atoi(low[2:])
		if err != nil || n < 2 {
			return lieRootSystemComponent{}, fmt.Errorf("sl_N root-system alias requires N>=2")
		}
		return lieRootSystemComponentFor("A", n-1)
	}
	family := strings.ToUpper(part[:1])
	if len(part) == 1 {
		return lieRootSystemComponent{}, fmt.Errorf("rank is required in root system label %q", raw)
	}
	rank, err := strconv.Atoi(part[1:])
	if err != nil {
		return lieRootSystemComponent{}, fmt.Errorf("invalid root system label %q", raw)
	}
	return lieRootSystemComponentFor(family, rank)
}

func lieRootSystemComponentFor(family string, rank int) (lieRootSystemComponent, error) {
	switch family {
	case "A":
		if rank < 1 {
			return lieRootSystemComponent{}, fmt.Errorf("A_n requires rank >= 1")
		}
		return lieRootSystemComponent{
			Label:          fmt.Sprintf("A%d", rank),
			Family:         "A",
			Rank:           rank,
			Cartan:         lieCartanA(rank),
			SimpleRootDesc: lieClassicalSimpleRootDescriptions("A", rank),
			LieAlgebra:     fmt.Sprintf("sl(%d,C)", rank+1),
			Classification: fmt.Sprintf("irreducible classical A%d", rank),
			DualLabel:      fmt.Sprintf("A%d", rank),
			Irreducible:    true,
		}, nil
	case "B":
		if rank < 1 {
			return lieRootSystemComponent{}, fmt.Errorf("B_n requires rank >= 1")
		}
		if rank == 1 {
			return lieRankOneCoincidence("B1"), nil
		}
		return lieRootSystemComponent{
			Label:          fmt.Sprintf("B%d", rank),
			Family:         "B",
			Rank:           rank,
			Cartan:         lieCartanB(rank),
			SimpleRootDesc: lieClassicalSimpleRootDescriptions("B", rank),
			LieAlgebra:     fmt.Sprintf("so(%d,C)", 2*rank+1),
			Classification: lieClassicalClassification("B", rank),
			DualLabel:      fmt.Sprintf("C%d", rank),
			Irreducible:    true,
		}, nil
	case "C":
		if rank < 1 {
			return lieRootSystemComponent{}, fmt.Errorf("C_n requires rank >= 1")
		}
		if rank == 1 {
			return lieRankOneCoincidence("C1"), nil
		}
		return lieRootSystemComponent{
			Label:          fmt.Sprintf("C%d", rank),
			Family:         "C",
			Rank:           rank,
			Cartan:         lieCartanC(rank),
			SimpleRootDesc: lieClassicalSimpleRootDescriptions("C", rank),
			LieAlgebra:     fmt.Sprintf("sp(%d,C)", 2*rank),
			Classification: lieClassicalClassification("C", rank),
			DualLabel:      fmt.Sprintf("B%d", rank),
			Irreducible:    true,
		}, nil
	case "D":
		if rank < 2 {
			return lieRootSystemComponent{}, fmt.Errorf("D_n requires rank >= 2 as a root system")
		}
		if rank == 2 {
			return lieRootSystemComponent{
				Label:          "D2",
				Family:         "D",
				Rank:           2,
				Cartan:         [][]int{{2, 0}, {0, 2}},
				SimpleRootDesc: lieClassicalSimpleRootDescriptions("D", rank),
				LieAlgebra:     "so(4,C)",
				Classification: lieClassicalClassification("D", rank),
				DualLabel:      "D2",
				Irreducible:    false,
			}, nil
		}
		return lieRootSystemComponent{
			Label:          fmt.Sprintf("D%d", rank),
			Family:         "D",
			Rank:           rank,
			Cartan:         lieCartanD(rank),
			SimpleRootDesc: lieClassicalSimpleRootDescriptions("D", rank),
			LieAlgebra:     fmt.Sprintf("so(%d,C)", 2*rank),
			Classification: lieClassicalClassification("D", rank),
			DualLabel:      fmt.Sprintf("D%d", rank),
			Irreducible:    true,
		}, nil
	case "E":
		if rank != 6 && rank != 7 && rank != 8 {
			return lieRootSystemComponent{}, fmt.Errorf("E_n is supported only for n=6,7,8")
		}
		return lieExceptionalComponent(family, rank), nil
	case "F":
		if rank != 4 {
			return lieRootSystemComponent{}, fmt.Errorf("F_n is supported only for F4")
		}
		return lieExceptionalComponent(family, rank), nil
	case "G":
		if rank != 2 {
			return lieRootSystemComponent{}, fmt.Errorf("G_n is supported only for G2")
		}
		return lieExceptionalComponent(family, rank), nil
	default:
		return lieRootSystemComponent{}, fmt.Errorf("unsupported root system family %q", family)
	}
}

func lieRankOneCoincidence(label string) lieRootSystemComponent {
	return lieRootSystemComponent{
		Label:          label,
		Family:         label[:1],
		Rank:           1,
		Cartan:         [][]int{{2}},
		SimpleRootDesc: []string{"alpha1=e1"},
		LieAlgebra:     label[:1] + "1 low-rank form",
		Classification: label + " is the rank-one A1 root system",
		DualLabel:      "A1",
		Irreducible:    true,
	}
}

func lieExceptionalComponent(family string, rank int) lieRootSystemComponent {
	label := fmt.Sprintf("%s%d", family, rank)
	return lieRootSystemComponent{
		Label:          label,
		Family:         family,
		Rank:           rank,
		Cartan:         lieExceptionalCartan(family, rank),
		SimpleRootDesc: lieExceptionalSimpleRootDescriptions(rank),
		LieAlgebra:     strings.ToLower(label),
		Classification: "irreducible exceptional " + label,
		DualLabel:      label,
		Irreducible:    true,
	}
}

func lieClassicalClassification(family string, rank int) string {
	switch family {
	case "B":
		if rank == 2 {
			return "irreducible classical B2, isomorphic to C2"
		}
	case "C":
		if rank == 2 {
			return "irreducible classical C2, isomorphic to B2"
		}
	case "D":
		if rank == 2 {
			return "reducible low-rank D2 = A1 + A1"
		}
		if rank == 3 {
			return "irreducible low-rank D3, isomorphic to A3"
		}
	}
	return fmt.Sprintf("irreducible classical %s%d", family, rank)
}

func lieExceptionalCartan(family string, rank int) [][]int {
	switch family {
	case "E":
		edges := [][2]int{{1, 2}, {2, 3}, {3, 4}, {4, 5}, {3, rank}}
		if rank >= 7 {
			edges = append(edges, [2]int{5, 6})
		}
		if rank == 8 {
			edges = append(edges, [2]int{6, 7})
		}
		return lieSimplyLacedCartan(rank, edges)
	case "F":
		return [][]int{
			{2, -1, 0, 0},
			{-1, 2, -2, 0},
			{0, -1, 2, -1},
			{0, 0, -1, 2},
		}
	case "G":
		return [][]int{
			{2, -1},
			{-3, 2},
		}
	default:
		return nil
	}
}

func lieSimplyLacedCartan(rank int, edges [][2]int) [][]int {
	A := lieZeroIntMatrix(rank)
	for i := 0; i < rank; i++ {
		A[i][i] = 2
	}
	for _, edge := range edges {
		i := edge[0] - 1
		j := edge[1] - 1
		A[i][j] = -1
		A[j][i] = -1
	}
	return A
}

func lieRootSystemSpecFromComponents(components []lieRootSystemComponent) *lieRootSystemSpec {
	total := 0
	labels := make([]string, len(components))
	for i, comp := range components {
		total += comp.Rank
		labels[i] = comp.Label
	}
	cartan := lieZeroIntMatrix(total)
	offset := 0
	for _, comp := range components {
		for i := 0; i < comp.Rank; i++ {
			for j := 0; j < comp.Rank; j++ {
				cartan[offset+i][offset+j] = comp.Cartan[i][j]
			}
		}
		offset += comp.Rank
	}
	return &lieRootSystemSpec{
		Label:      strings.Join(labels, "+"),
		Rank:       total,
		Cartan:     cartan,
		Components: components,
	}
}

func lieClassicalSimpleRootDescriptions(family string, rank int) []string {
	out := make([]string, rank)
	switch family {
	case "A":
		for i := 0; i < rank; i++ {
			out[i] = fmt.Sprintf("alpha%d=e%d-e%d", i+1, i+1, i+2)
		}
	case "B":
		for i := 0; i < rank-1; i++ {
			out[i] = fmt.Sprintf("alpha%d=e%d-e%d", i+1, i+1, i+2)
		}
		out[rank-1] = fmt.Sprintf("alpha%d=e%d", rank, rank)
	case "C":
		for i := 0; i < rank-1; i++ {
			out[i] = fmt.Sprintf("alpha%d=e%d-e%d", i+1, i+1, i+2)
		}
		out[rank-1] = fmt.Sprintf("alpha%d=2e%d", rank, rank)
	case "D":
		if rank == 2 {
			return []string{"alpha1=e1-e2", "alpha2=e1+e2"}
		}
		for i := 0; i < rank-1; i++ {
			out[i] = fmt.Sprintf("alpha%d=e%d-e%d", i+1, i+1, i+2)
		}
		out[rank-1] = fmt.Sprintf("alpha%d=e%d+e%d", rank, rank-1, rank)
	}
	return out
}

func lieExceptionalSimpleRootDescriptions(rank int) []string {
	out := make([]string, rank)
	for i := range out {
		out[i] = fmt.Sprintf("alpha%d", i+1)
	}
	return out
}

func lieEnumerateRootCoords(cartan [][]int) ([][]int, error) {
	n := len(cartan)
	seen := make(map[string][]int)
	queue := make([][]int, 0, n)
	for i := 0; i < n; i++ {
		root := make([]int, n)
		root[i] = 1
		key := formatLieIntVector(root)
		seen[key] = root
		queue = append(queue, root)
	}
	for len(queue) > 0 {
		current := queue[0]
		queue = queue[1:]
		for i := 0; i < n; i++ {
			next := lieReflectRootCoords(current, cartan, i)
			key := formatLieIntVector(next)
			if _, ok := seen[key]; ok {
				continue
			}
			if len(seen) > 2000 {
				return nil, fmt.Errorf("root enumeration exceeded finite-type safety limit")
			}
			seen[key] = next
			queue = append(queue, next)
		}
	}
	roots := make([][]int, 0, len(seen))
	for _, root := range seen {
		roots = append(roots, root)
	}
	sort.Slice(roots, func(i, j int) bool {
		hi := lieSignedHeight(roots[i])
		hj := lieSignedHeight(roots[j])
		if hi != hj {
			return hi < hj
		}
		return formatLieIntVector(roots[i]) < formatLieIntVector(roots[j])
	})
	return roots, nil
}

func liePositiveRootCoords(roots [][]int) [][]int {
	out := make([][]int, 0, len(roots)/2)
	for _, root := range roots {
		if lieAllNonnegative(root) && !lieAllZero(root) {
			out = append(out, root)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		hi := lieIntHeight(out[i])
		hj := lieIntHeight(out[j])
		if hi != hj {
			return hi < hj
		}
		return formatLieIntVector(out[i]) < formatLieIntVector(out[j])
	})
	return out
}

func lieReflectRootCoords(vector []int, cartan [][]int, simpleIdx int) []int {
	out := append([]int(nil), vector...)
	pairing := lieRootPairingWithSimpleCoroot(vector, cartan, simpleIdx)
	out[simpleIdx] -= pairing
	return out
}

func lieRootPairingWithSimpleCoroot(vector []int, cartan [][]int, simpleIdx int) int {
	total := 0
	for k, coeff := range vector {
		total += coeff * cartan[k][simpleIdx]
	}
	return total
}

func lieVerifyRootSystemAxioms(cartan [][]int, roots [][]int) lieRootSystemAxiomReport {
	rootSet := make(map[string]bool, len(roots))
	for _, root := range roots {
		rootSet[formatLieIntVector(root)] = true
	}
	report := lieRootSystemAxiomReport{
		Spans:             lieRootsContainSimpleBasis(rootSet, len(cartan)),
		Reduced:           lieRootSystemReduced(roots),
		RootCount:         len(roots),
		PositiveRootCount: len(liePositiveRootCoords(roots)),
		SimpleRootCount:   len(cartan),
	}
	gram := lieRootGramMatrix(cartan)
	report.ReflectionClosed = true
	report.Crystallographic = true
	for _, alpha := range roots {
		alphaNorm := lieRootInnerProduct(alpha, alpha, gram)
		for _, beta := range roots {
			report.ReflectionChecked++
			report.CrystallographicOK++
			num := new(big.Rat).Mul(big.NewRat(2, 1), lieRootInnerProduct(beta, alpha, gram))
			coeff := new(big.Rat).Quo(num, alphaNorm)
			if !coeff.IsInt() {
				report.Crystallographic = false
				report.ReflectionClosed = false
				continue
			}
			reflected := make([]int, len(beta))
			c := int(coeff.Num().Int64())
			for i := range beta {
				reflected[i] = beta[i] - c*alpha[i]
			}
			if !rootSet[formatLieIntVector(reflected)] {
				report.ReflectionClosed = false
			}
		}
	}
	return report
}

func lieRootGramMatrix(cartan [][]int) [][]*big.Rat {
	n := len(cartan)
	lengths := make([]*big.Rat, n)
	// Ferratica-07mt0: lengths are fixed only up to one positive scale
	// per connected component of the Dynkin diagram (Hall Prop 8.3 / 8.32(1)),
	// so seed and propagate from every component, not just simple root 0.
	for seed := 0; seed < n; seed++ {
		if lengths[seed] != nil {
			continue
		}
		lengths[seed] = big.NewRat(1, 1)
		queue := []int{seed}
		for len(queue) > 0 {
			i := queue[0]
			queue = queue[1:]
			for j := 0; j < n; j++ {
				if i == j || cartan[i][j] == 0 || cartan[j][i] == 0 {
					continue
				}
				if lengths[j] == nil {
					ratio := big.NewRat(int64(cartan[i][j]), int64(cartan[j][i]))
					lengths[j] = new(big.Rat).Quo(lengths[i], ratio)
					queue = append(queue, j)
				}
			}
		}
	}
	gram := make([][]*big.Rat, n)
	for i := 0; i < n; i++ {
		gram[i] = make([]*big.Rat, n)
		for j := 0; j < n; j++ {
			gram[i][j] = new(big.Rat).Mul(big.NewRat(int64(cartan[i][j]), 2), lengths[j])
		}
	}
	return gram
}

func lieRootInnerProduct(a, b []int, gram [][]*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for i := range a {
		for j := range b {
			if a[i] == 0 || b[j] == 0 {
				continue
			}
			term := new(big.Rat).Mul(big.NewRat(int64(a[i]*b[j]), 1), gram[i][j])
			sum.Add(sum, term)
		}
	}
	return sum
}

func lieRootsContainSimpleBasis(rootSet map[string]bool, rank int) bool {
	for i := 0; i < rank; i++ {
		root := make([]int, rank)
		root[i] = 1
		if !rootSet[formatLieIntVector(root)] {
			return false
		}
	}
	return true
}

func lieRootSystemReduced(roots [][]int) bool {
	rays := make(map[string]map[string]bool)
	for _, root := range roots {
		if lieIntVectorGCD(root) != 1 {
			return false
		}
		ray, primitive := lieRootPrimitiveRay(root)
		if rays[ray] == nil {
			rays[ray] = make(map[string]bool)
		}
		rays[ray][formatLieIntVector(primitive)] = true
	}
	for _, values := range rays {
		if len(values) != 2 {
			return false
		}
	}
	return true
}

func lieIntVectorGCD(v []int) int {
	g := 0
	for _, x := range v {
		g = lieIntGCD(g, x)
	}
	return g
}

func lieRootPrimitiveRay(root []int) (string, []int) {
	g := 0
	for _, x := range root {
		if x < 0 {
			x = -x
		}
		g = lieIntGCD(g, x)
	}
	if g == 0 {
		return "[]", nil
	}
	primitive := make([]int, len(root))
	for i, x := range root {
		primitive[i] = x / g
	}
	sign := 1
	for _, x := range primitive {
		if x < 0 {
			sign = -1
			break
		}
		if x > 0 {
			break
		}
	}
	ray := make([]int, len(primitive))
	for i, x := range primitive {
		ray[i] = sign * x
	}
	return formatLieIntVector(ray), append([]int(nil), primitive...)
}

func lieIntGCD(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lieDynkinBonds(cartan [][]int) []lieDynkinBond {
	bonds := make([]lieDynkinBond, 0)
	for i := 0; i < len(cartan); i++ {
		for j := i + 1; j < len(cartan); j++ {
			lines := cartan[i][j] * cartan[j][i]
			if lines <= 0 {
				continue
			}
			bond := lieDynkinBond{I: i + 1, J: j + 1, Lines: lines}
			if lines > 1 {
				ai := absInt(cartan[i][j])
				aj := absInt(cartan[j][i])
				if ai > aj {
					bond.Arrow = fmt.Sprintf("%d->%d", i+1, j+1)
				} else {
					bond.Arrow = fmt.Sprintf("%d->%d", j+1, i+1)
				}
			}
			bonds = append(bonds, bond)
		}
	}
	return bonds
}

func lieDynkinComponents(cartan [][]int) [][]int {
	n := len(cartan)
	seen := make([]bool, n)
	components := make([][]int, 0)
	for start := 0; start < n; start++ {
		if seen[start] {
			continue
		}
		queue := []int{start}
		seen[start] = true
		component := make([]int, 0)
		for len(queue) > 0 {
			i := queue[0]
			queue = queue[1:]
			component = append(component, i+1)
			for j := 0; j < n; j++ {
				if seen[j] || i == j || cartan[i][j] == 0 || cartan[j][i] == 0 {
					continue
				}
				seen[j] = true
				queue = append(queue, j)
			}
		}
		components = append(components, component)
	}
	return components
}

func lieDynkinConnected(cartan [][]int) bool {
	return len(lieDynkinComponents(cartan)) == 1
}

func lieRootSystemWeylOrder(rs *lieRootSystemSpec) *big.Int {
	total := big.NewInt(1)
	for _, comp := range rs.Components {
		total.Mul(total, lieRootSystemComponentWeylOrder(comp))
	}
	return total
}

func lieRootSystemComponentWeylOrder(comp lieRootSystemComponent) *big.Int {
	switch comp.Family {
	case "A":
		return lieFactorial(comp.Rank + 1)
	case "B", "C":
		return new(big.Int).Mul(new(big.Int).Lsh(big.NewInt(1), uint(comp.Rank)), lieFactorial(comp.Rank))
	case "D":
		if comp.Rank == 2 {
			return big.NewInt(4)
		}
		return new(big.Int).Mul(new(big.Int).Lsh(big.NewInt(1), uint(comp.Rank-1)), lieFactorial(comp.Rank))
	case "E":
		switch comp.Rank {
		case 6:
			return big.NewInt(51840)
		case 7:
			return big.NewInt(2903040)
		case 8:
			return big.NewInt(696729600)
		}
	case "F":
		return big.NewInt(1152)
	case "G":
		return big.NewInt(12)
	}
	return big.NewInt(0)
}

func lieFactorial(n int) *big.Int {
	out := big.NewInt(1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewInt(int64(i)))
	}
	return out
}

func lieRootSystemDualLabel(rs *lieRootSystemSpec) string {
	labels := make([]string, len(rs.Components))
	for i, comp := range rs.Components {
		labels[i] = comp.DualLabel
	}
	return strings.Join(labels, "+")
}

func lieRootSystemClassificationSummary(rs *lieRootSystemSpec) string {
	parts := make([]string, len(rs.Components))
	for i, comp := range rs.Components {
		parts[i] = comp.Classification
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return "reducible direct sum of " + strings.Join(parts, "; ")
}

func parseLieIntVector(raw, what string) ([]int, error) {
	rats, err := parseRatList(raw, what)
	if err != nil {
		return nil, err
	}
	out := make([]int, len(rats))
	for i, rat := range rats {
		if !rat.IsInt() || !rat.Num().IsInt64() {
			return nil, fmt.Errorf("%s[%d] must be an integer", what, i)
		}
		out[i] = int(rat.Num().Int64())
	}
	return out, nil
}

func formatLieComponentLabels(components []lieRootSystemComponent) string {
	parts := make([]string, len(components))
	for i, comp := range components {
		parts[i] = comp.Label
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieSimpleRootDescriptions(rs *lieRootSystemSpec) string {
	parts := make([]string, 0, rs.Rank)
	offset := 0
	for _, comp := range rs.Components {
		for i, desc := range comp.SimpleRootDesc {
			if len(rs.Components) == 1 {
				parts = append(parts, desc)
			} else {
				parts = append(parts, fmt.Sprintf("alpha%d=%s:%s", offset+i+1, comp.Label, strings.TrimPrefix(desc, fmt.Sprintf("alpha%d=", i+1))))
			}
		}
		offset += comp.Rank
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieDynkinBonds(bonds []lieDynkinBond) string {
	if len(bonds) == 0 {
		return "[]"
	}
	parts := make([]string, len(bonds))
	for i, bond := range bonds {
		switch bond.Lines {
		case 1:
			parts[i] = fmt.Sprintf("%d-%d:single", bond.I, bond.J)
		case 2:
			parts[i] = fmt.Sprintf("%d-%d:double arrow %s", bond.I, bond.J, bond.Arrow)
		case 3:
			parts[i] = fmt.Sprintf("%d-%d:triple arrow %s", bond.I, bond.J, bond.Arrow)
		default:
			parts[i] = fmt.Sprintf("%d-%d:%d lines", bond.I, bond.J, bond.Lines)
		}
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieDynkinComponents(components [][]int) string {
	parts := make([]string, len(components))
	for i, component := range components {
		parts[i] = formatLieIntVector(component)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieRootCoordList(roots [][]int) string {
	parts := make([]string, len(roots))
	for i, root := range roots {
		parts[i] = formatLieRootCoord(root)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatLieRootCoord(root []int) string {
	parts := make([]string, 0, len(root))
	for i, coeff := range root {
		if coeff == 0 {
			continue
		}
		name := fmt.Sprintf("alpha%d", i+1)
		switch coeff {
		case 1:
			parts = append(parts, name)
		case -1:
			parts = append(parts, "-"+name)
		default:
			parts = append(parts, fmt.Sprintf("%d*%s", coeff, name))
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	out := parts[0]
	for _, part := range parts[1:] {
		if strings.HasPrefix(part, "-") {
			out += part
		} else {
			out += "+" + part
		}
	}
	return out
}

func lieSignedHeight(v []int) int {
	total := 0
	for _, x := range v {
		if x < 0 {
			total -= x
		} else {
			total += x
		}
	}
	return total
}

func lieTransposeIntMatrix(matrix [][]int) [][]int {
	n := len(matrix)
	out := lieZeroIntMatrix(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			out[i][j] = matrix[j][i]
		}
	}
	return out
}
