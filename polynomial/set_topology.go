package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

type realIntervalComponent struct {
	lower       *big.Rat
	upper       *big.Rat
	lowerClosed bool
	upperClosed bool
}

type realSetDescriptor struct {
	special    string
	components []realIntervalComponent
}

func ClosureString(setExpr string, optMetric ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "closure")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return formatRealSetDescriptor(realSetClosure(setSpec)), nil
}

func InteriorString(setExpr string, optMetric ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "interior")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return formatRealSetDescriptor(realSetInterior(setSpec)), nil
}

func BoundaryString(setExpr string, optMetric ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "boundary")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return formatRealSetDescriptor(realSetBoundary(setSpec)), nil
}

func IsOpenSetString(setExpr string, optMetric ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "is_open_set")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return boolString(realSetIsOpen(setSpec)), nil
}

func IsClosedSetString(setExpr string, optMetric ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "is_closed_set")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return boolString(realSetIsClosed(setSpec)), nil
}

func IsDenseString(setExpr string, ambientOpt ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "is_dense")
	if err != nil {
		return "", err
	}
	ambient, err := parseAmbientRealSet(ambientOpt, "is_dense")
	if err != nil {
		return "", err
	}
	return boolString(realSetIsDenseInAmbient(setSpec, ambient)), nil
}

func IsNowhereDenseString(setExpr string, ambientOpt ...string) (string, error) {
	setSpec, err := parseSupportedRealSet(setExpr, "is_nowhere_dense")
	if err != nil {
		return "", err
	}
	ambient, err := parseAmbientRealSet(ambientOpt, "is_nowhere_dense")
	if err != nil {
		return "", err
	}
	return boolString(realSetIsNowhereDenseInAmbient(setSpec, ambient)), nil
}

func IsCountableString(familyExpr string) (string, error) {
	class, err := classifyCountability(strings.TrimSpace(familyExpr))
	if err != nil {
		return "", err
	}
	return boolString(class == "finite" || class == "countably_infinite"), nil
}

func CardinalityClassString(familyExpr string) (string, error) {
	return classifyCountability(strings.TrimSpace(familyExpr))
}

func CountabilityDataString(familyExpr string) (string, error) {
	class, err := classifyCountability(strings.TrimSpace(familyExpr))
	if err != nil {
		return "", err
	}
	fields := []string{
		"set = " + strings.TrimSpace(familyExpr),
		"countable = " + boolString(class == "finite" || class == "countably_infinite"),
		"class = " + class,
	}
	switch class {
	case "finite":
		fields = append(fields, "reason = finite sets are countable")
	case "countably_infinite":
		fields = append(fields, "reason = the supported family is in bijection with N or a finite product/union of countable sets")
	case "continuum":
		fields = append(fields, "reason = the supported family contains or is equivalent to a nontrivial real interval or Euclidean space")
	default:
		fields = append(fields, "reason = the supported classifier could not certify this family")
	}
	return formatStandaloneObject(fields), nil
}

func requireSupportedTopologyMetric(optMetric ...string) error {
	if len(optMetric) == 0 {
		return nil
	}
	if len(optMetric) > 1 {
		return fmt.Errorf("expected at most one optional metric argument")
	}
	metric := strings.ToLower(strings.TrimSpace(optMetric[0]))
	switch metric {
	case "", "euclidean", "euclidean1", "standard", "usual":
		return nil
	default:
		return fmt.Errorf("unsupported topology metric %q", optMetric[0])
	}
}

func parseAmbientRealSet(opt []string, context string) (*realSetDescriptor, error) {
	switch len(opt) {
	case 0:
		return &realSetDescriptor{special: "R"}, nil
	case 1:
		return parseSupportedRealSet(opt[0], context+" ambient")
	default:
		return nil, fmt.Errorf("usage: %s(set[, ambient])", context)
	}
}

func parseSupportedRealSet(raw, context string) (*realSetDescriptor, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return nil, fmt.Errorf("%s set must not be empty", context)
	}
	if parts, ok := splitTopLevelSetUnion(s); ok {
		out := &realSetDescriptor{}
		for _, part := range parts {
			child, err := parseSupportedRealSet(part, context)
			if err != nil {
				return nil, err
			}
			if child.special != "" {
				switch child.special {
				case "empty":
					continue
				case "R":
					return &realSetDescriptor{special: "R"}, nil
				default:
					if len(child.components) == 0 {
						return nil, fmt.Errorf("%s unions currently support intervals, finite subsets, Q, Z, N, and R", context)
					}
				}
			}
			out.components = append(out.components, child.components...)
		}
		return normalizeRealSetDescriptor(out), nil
	}
	upper := strings.ToUpper(s)
	switch upper {
	case "R":
		return &realSetDescriptor{special: "R"}, nil
	case "Q":
		return &realSetDescriptor{special: "Q"}, nil
	case "Z":
		return &realSetDescriptor{special: "Z"}, nil
	case "N":
		return &realSetDescriptor{special: "N"}, nil
	case "EMPTY", "EMPTY_SET", "∅":
		return &realSetDescriptor{special: "empty"}, nil
	}
	if strings.HasPrefix(s, "{") && strings.HasSuffix(s, "}") {
		items, err := parseBracketCSVList(s)
		if err != nil {
			return nil, fmt.Errorf("%s finite set: %w", context, err)
		}
		desc := &realSetDescriptor{}
		for i, item := range items {
			value, err := parseExactRationalStandalone(item, fmt.Sprintf("%s finite set[%d]", context, i))
			if err != nil {
				return nil, err
			}
			desc.components = append(desc.components, realIntervalComponent{
				lower:       value,
				upper:       value,
				lowerClosed: true,
				upperClosed: true,
			})
		}
		return normalizeRealSetDescriptor(desc), nil
	}
	if interval, ok, err := parseRealIntervalComponent(s); err != nil {
		return nil, err
	} else if ok {
		return normalizeRealSetDescriptor(&realSetDescriptor{components: []realIntervalComponent{interval}}), nil
	}
	return nil, fmt.Errorf("%s currently supports intervals/rays, finite rational subsets, and the named sets R, Q, Z, N", context)
}

func splitTopLevelSetUnion(raw string) ([]string, bool) {
	var parts []string
	depthParen, depthBrace, depthBracket := 0, 0, 0
	start := 0
	found := false
	for i := 0; i < len(raw); i++ {
		switch raw[i] {
		case '(':
			depthParen++
		case ')':
			depthParen--
		case '{':
			depthBrace++
		case '}':
			depthBrace--
		case '[':
			depthBracket++
		case ']':
			depthBracket--
		case 'U':
			if depthParen == 0 && depthBrace == 0 && depthBracket == 0 {
				leftSpace := i == 0 || raw[i-1] == ' '
				rightSpace := i+1 == len(raw) || raw[i+1] == ' '
				if leftSpace && rightSpace {
					part := strings.TrimSpace(raw[start:i])
					parts = append(parts, part)
					start = i + 1
					found = true
				}
			}
		}
	}
	if !found {
		return nil, false
	}
	parts = append(parts, strings.TrimSpace(raw[start:]))
	return parts, true
}

func parseRealIntervalComponent(raw string) (realIntervalComponent, bool, error) {
	s := strings.TrimSpace(raw)
	if len(s) < 5 {
		return realIntervalComponent{}, false, nil
	}
	left := s[0]
	right := s[len(s)-1]
	if !((left == '(' || left == '[') && (right == ')' || right == ']')) {
		return realIntervalComponent{}, false, nil
	}
	inner := strings.TrimSpace(s[1 : len(s)-1])
	parts, err := splitTopLevelCSVStandalone(inner)
	if err != nil {
		return realIntervalComponent{}, false, fmt.Errorf("invalid interval %q: %w", raw, err)
	}
	if len(parts) != 2 {
		return realIntervalComponent{}, false, fmt.Errorf("interval %q must have two endpoints", raw)
	}
	lower, lowerInf, err := parseIntervalEndpoint(parts[0], "left endpoint")
	if err != nil {
		return realIntervalComponent{}, false, err
	}
	upper, upperInf, err := parseIntervalEndpoint(parts[1], "right endpoint")
	if err != nil {
		return realIntervalComponent{}, false, err
	}
	if lowerInf && left == '[' {
		return realIntervalComponent{}, false, fmt.Errorf("interval %q cannot include -inf", raw)
	}
	if upperInf && right == ']' {
		return realIntervalComponent{}, false, fmt.Errorf("interval %q cannot include inf", raw)
	}
	if !lowerInf && !upperInf && lower.Cmp(upper) > 0 {
		return realIntervalComponent{}, false, fmt.Errorf("interval %q must satisfy lower <= upper", raw)
	}
	if !lowerInf && !upperInf && lower.Cmp(upper) == 0 && (left == '(' || right == ')') {
		return realIntervalComponent{}, true, nil
	}
	return realIntervalComponent{
		lower:       lower,
		upper:       upper,
		lowerClosed: left == '[',
		upperClosed: right == ']',
	}, true, nil
}

func parseIntervalEndpoint(raw, what string) (*big.Rat, bool, error) {
	s := strings.ToLower(strings.TrimSpace(raw))
	switch s {
	case "-inf", "-infinity":
		return nil, true, nil
	case "inf", "+inf", "infinity", "+infinity":
		return nil, true, nil
	default:
		r, err := parseExactRationalStandalone(raw, what)
		if err != nil {
			return nil, false, err
		}
		return r, false, nil
	}
}

func parseExactRationalStandalone(raw, what string) (*big.Rat, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	value, ok := evalNumericRat(parsed)
	if !ok {
		return nil, fmt.Errorf("%s must be an exact rational constant", what)
	}
	return value, nil
}

func normalizeRealSetDescriptor(set *realSetDescriptor) *realSetDescriptor {
	if set == nil {
		return &realSetDescriptor{special: "empty"}
	}
	if set.special != "" {
		return set
	}
	if len(set.components) == 0 {
		return &realSetDescriptor{special: "empty"}
	}
	components := append([]realIntervalComponent(nil), set.components...)
	for i := range components {
		for j := i + 1; j < len(components); j++ {
			if compareIntervalLower(components[j], components[i]) < 0 {
				components[i], components[j] = components[j], components[i]
			}
		}
	}
	out := make([]realIntervalComponent, 0, len(components))
	for _, comp := range components {
		if intervalIsEmpty(comp) {
			continue
		}
		if len(out) == 0 {
			out = append(out, comp)
			continue
		}
		last := out[len(out)-1]
		if merged, ok := mergeRealIntervals(last, comp); ok {
			out[len(out)-1] = merged
			continue
		}
		out = append(out, comp)
	}
	if len(out) == 0 {
		return &realSetDescriptor{special: "empty"}
	}
	if len(out) == 1 && intervalIsWholeLine(out[0]) {
		return &realSetDescriptor{special: "R"}
	}
	return &realSetDescriptor{components: out}
}

func compareIntervalLower(a, b realIntervalComponent) int {
	if a.lower == nil && b.lower == nil {
		if a.lowerClosed == b.lowerClosed {
			return 0
		}
		if a.lowerClosed {
			return -1
		}
		return 1
	}
	if a.lower == nil {
		return -1
	}
	if b.lower == nil {
		return 1
	}
	if cmp := a.lower.Cmp(b.lower); cmp != 0 {
		return cmp
	}
	if a.lowerClosed == b.lowerClosed {
		return 0
	}
	if a.lowerClosed {
		return -1
	}
	return 1
}

func intervalIsEmpty(comp realIntervalComponent) bool {
	if comp.lower == nil || comp.upper == nil {
		return false
	}
	switch comp.lower.Cmp(comp.upper) {
	case 1:
		return true
	case 0:
		return !(comp.lowerClosed && comp.upperClosed)
	default:
		return false
	}
}

func intervalIsWholeLine(comp realIntervalComponent) bool {
	return comp.lower == nil && comp.upper == nil
}

func mergeRealIntervals(a, b realIntervalComponent) (realIntervalComponent, bool) {
	if a.upper == nil {
		return a, true
	}
	if b.lower == nil {
		return a, true
	}
	cmp := a.upper.Cmp(b.lower)
	if cmp < 0 {
		return realIntervalComponent{}, false
	}
	if cmp == 0 && !(a.upperClosed || b.lowerClosed) {
		return realIntervalComponent{}, false
	}
	merged := a
	switch {
	case a.upper == nil:
	case b.upper == nil:
		merged.upper = nil
		merged.upperClosed = false
	case b.upper.Cmp(a.upper) > 0:
		merged.upper = new(big.Rat).Set(b.upper)
		merged.upperClosed = b.upperClosed
	case b.upper.Cmp(a.upper) == 0:
		merged.upperClosed = a.upperClosed || b.upperClosed
	}
	return merged, true
}

func realSetClosure(set *realSetDescriptor) *realSetDescriptor {
	if set == nil || set.special == "empty" {
		return &realSetDescriptor{special: "empty"}
	}
	switch set.special {
	case "R", "Z", "N":
		return set
	case "Q":
		return &realSetDescriptor{special: "R"}
	default:
		out := &realSetDescriptor{}
		for _, comp := range set.components {
			next := comp
			if next.lower != nil {
				next.lowerClosed = true
			}
			if next.upper != nil {
				next.upperClosed = true
			}
			out.components = append(out.components, next)
		}
		return normalizeRealSetDescriptor(out)
	}
}

func realSetInterior(set *realSetDescriptor) *realSetDescriptor {
	if set == nil || set.special == "empty" {
		return &realSetDescriptor{special: "empty"}
	}
	switch set.special {
	case "R":
		return &realSetDescriptor{special: "R"}
	case "Q", "Z", "N":
		return &realSetDescriptor{special: "empty"}
	default:
		out := &realSetDescriptor{}
		for _, comp := range set.components {
			next := comp
			if next.lower != nil {
				next.lowerClosed = false
			}
			if next.upper != nil {
				next.upperClosed = false
			}
			if !intervalIsEmpty(next) {
				out.components = append(out.components, next)
			}
		}
		return normalizeRealSetDescriptor(out)
	}
}

func realSetBoundary(set *realSetDescriptor) *realSetDescriptor {
	if set == nil || set.special == "empty" {
		return &realSetDescriptor{special: "empty"}
	}
	switch set.special {
	case "R":
		return &realSetDescriptor{special: "empty"}
	case "Q":
		return &realSetDescriptor{special: "R"}
	case "Z", "N":
		return set
	default:
		out := &realSetDescriptor{}
		for _, comp := range normalizeRealSetDescriptor(realSetClosure(set)).components {
			if comp.lower != nil {
				out.components = append(out.components, realIntervalComponent{
					lower:       new(big.Rat).Set(comp.lower),
					upper:       new(big.Rat).Set(comp.lower),
					lowerClosed: true,
					upperClosed: true,
				})
			}
			if comp.upper != nil && (comp.lower == nil || comp.lower.Cmp(comp.upper) != 0) {
				out.components = append(out.components, realIntervalComponent{
					lower:       new(big.Rat).Set(comp.upper),
					upper:       new(big.Rat).Set(comp.upper),
					lowerClosed: true,
					upperClosed: true,
				})
			}
		}
		return normalizeRealSetDescriptor(out)
	}
}

func realSetIsOpen(set *realSetDescriptor) bool {
	switch set.special {
	case "R":
		return true
	case "empty":
		return true
	case "Q", "Z", "N":
		return false
	default:
		for _, comp := range normalizeRealSetDescriptor(set).components {
			if comp.lower != nil && comp.lowerClosed {
				return false
			}
			if comp.upper != nil && comp.upperClosed {
				return false
			}
			if comp.lower != nil && comp.upper != nil && comp.lower.Cmp(comp.upper) == 0 {
				return false
			}
		}
		return true
	}
}

func realSetIsClosed(set *realSetDescriptor) bool {
	switch set.special {
	case "R", "empty", "Z", "N":
		return true
	case "Q":
		return false
	default:
		for _, comp := range normalizeRealSetDescriptor(set).components {
			if comp.lower != nil && !comp.lowerClosed {
				return false
			}
			if comp.upper != nil && !comp.upperClosed {
				return false
			}
		}
		return true
	}
}

func realSetIsDenseInAmbient(set, ambient *realSetDescriptor) bool {
	if ambient == nil {
		ambient = &realSetDescriptor{special: "R"}
	}
	switch ambient.special {
	case "R":
		switch set.special {
		case "Q":
			return true
		case "R":
			return true
		default:
			closure := realSetClosure(set)
			return closure.special == "R"
		}
	case "Q":
		return set.special == "Q"
	case "Z", "N":
		return normalizeRealSetText(realSetClosure(set)) == normalizeRealSetText(ambient)
	default:
		closure := realSetClosure(set)
		return normalizeRealSetText(intersectStructuralRealSets(closure, ambient)) == normalizeRealSetText(ambient)
	}
}

func realSetIsNowhereDenseInAmbient(set, ambient *realSetDescriptor) bool {
	if ambient == nil {
		ambient = &realSetDescriptor{special: "R"}
	}
	closure := realSetClosure(set)
	inside := intersectStructuralRealSets(closure, ambient)
	return normalizeRealSetText(realSetInterior(inside)) == "empty_set"
}

func intersectStructuralRealSets(a, b *realSetDescriptor) *realSetDescriptor {
	if a == nil || b == nil || a.special == "empty" || b.special == "empty" {
		return &realSetDescriptor{special: "empty"}
	}
	if a.special == "R" {
		return normalizeRealSetDescriptor(b)
	}
	if b.special == "R" {
		return normalizeRealSetDescriptor(a)
	}
	if a.special != "" || b.special != "" {
		if normalizeRealSetText(a) == normalizeRealSetText(b) {
			return a
		}
		return &realSetDescriptor{special: "empty"}
	}
	out := &realSetDescriptor{}
	for _, left := range a.components {
		for _, right := range b.components {
			if inter, ok := intersectRealIntervals(left, right); ok {
				out.components = append(out.components, inter)
			}
		}
	}
	return normalizeRealSetDescriptor(out)
}

func intersectRealIntervals(a, b realIntervalComponent) (realIntervalComponent, bool) {
	lower, lowerClosed := maxIntervalLower(a, b)
	upper, upperClosed := minIntervalUpper(a, b)
	comp := realIntervalComponent{
		lower:       lower,
		upper:       upper,
		lowerClosed: lowerClosed,
		upperClosed: upperClosed,
	}
	if intervalIsEmpty(comp) {
		return realIntervalComponent{}, false
	}
	return comp, true
}

func maxIntervalLower(a, b realIntervalComponent) (*big.Rat, bool) {
	if a.lower == nil {
		return cloneRealSetRat(b.lower), b.lowerClosed
	}
	if b.lower == nil {
		return cloneRealSetRat(a.lower), a.lowerClosed
	}
	switch a.lower.Cmp(b.lower) {
	case 1:
		return cloneRealSetRat(a.lower), a.lowerClosed
	case -1:
		return cloneRealSetRat(b.lower), b.lowerClosed
	default:
		return cloneRealSetRat(a.lower), a.lowerClosed && b.lowerClosed
	}
}

func minIntervalUpper(a, b realIntervalComponent) (*big.Rat, bool) {
	if a.upper == nil {
		return cloneRealSetRat(b.upper), b.upperClosed
	}
	if b.upper == nil {
		return cloneRealSetRat(a.upper), a.upperClosed
	}
	switch a.upper.Cmp(b.upper) {
	case 1:
		return cloneRealSetRat(b.upper), b.upperClosed
	case -1:
		return cloneRealSetRat(a.upper), a.upperClosed
	default:
		return cloneRealSetRat(a.upper), a.upperClosed && b.upperClosed
	}
}

func cloneRealSetRat(r *big.Rat) *big.Rat {
	if r == nil {
		return nil
	}
	return new(big.Rat).Set(r)
}

func formatRealSetDescriptor(set *realSetDescriptor) string {
	return normalizeRealSetText(set)
}

func normalizeRealSetText(set *realSetDescriptor) string {
	if set == nil || set.special == "empty" {
		return "empty_set"
	}
	switch set.special {
	case "R", "Q", "Z", "N":
		return set.special
	}
	parts := make([]string, 0, len(set.components))
	for _, comp := range normalizeRealSetDescriptor(set).components {
		parts = append(parts, formatRealInterval(comp))
	}
	if len(parts) == 0 {
		return "empty_set"
	}
	return strings.Join(parts, " U ")
}

func formatRealInterval(comp realIntervalComponent) string {
	if comp.lower != nil && comp.upper != nil && comp.lower.Cmp(comp.upper) == 0 && comp.lowerClosed && comp.upperClosed {
		return "{" + comp.lower.RatString() + "}"
	}
	left := "("
	if comp.lowerClosed {
		left = "["
	}
	right := ")"
	if comp.upperClosed {
		right = "]"
	}
	lower := "-inf"
	if comp.lower != nil {
		lower = comp.lower.RatString()
	}
	upper := "inf"
	if comp.upper != nil {
		upper = comp.upper.RatString()
	}
	return left + lower + ", " + upper + right
}

var powerSetPattern = regexp.MustCompile(`^\s*([A-Za-z]+)\s*\^\s*([0-9]+)\s*$`)

func classifyCountability(raw string) (string, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return "", fmt.Errorf("set family must not be empty")
	}
	if set, err := parseSupportedRealSet(s, "countability"); err == nil {
		switch set.special {
		case "empty":
			return "finite", nil
		case "Q", "Z", "N":
			return "countably_infinite", nil
		case "R":
			return "continuum", nil
		default:
			if len(set.components) > 0 {
				if isFinitePointUnion(set) {
					return "finite", nil
				}
				return "continuum", nil
			}
		}
	}
	switch strings.ToUpper(s) {
	case "C":
		return "continuum", nil
	}
	if m := powerSetPattern.FindStringSubmatch(s); m != nil {
		base := strings.ToUpper(strings.TrimSpace(m[1]))
		switch base {
		case "N", "Z", "Q":
			return "countably_infinite", nil
		case "R", "C":
			return "continuum", nil
		}
	}
	return "", fmt.Errorf("countability tools currently support finite sets, intervals, and the named families N, Z, Q, R, C, and finite powers thereof")
}

func isFinitePointUnion(set *realSetDescriptor) bool {
	if set == nil || set.special != "" {
		return false
	}
	for _, comp := range set.components {
		if comp.lower == nil || comp.upper == nil {
			return false
		}
		if comp.lower.Cmp(comp.upper) != 0 || !comp.lowerClosed || !comp.upperClosed {
			return false
		}
	}
	return true
}
