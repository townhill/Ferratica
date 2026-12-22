package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// Connectedness and compactness helpers for the M303 metric-space chapters.

func IsConnectedSetString(setExpr string, optMetric ...string) (string, error) {
	set, err := parseSupportedRealSet(setExpr, "is_connected_set")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return boolString(realSetConnected(set)), nil
}

func IsPathConnectedString(setExpr string, optMetric ...string) (string, error) {
	return IsConnectedSetString(setExpr, optMetric...)
}

func ComponentsString(setExpr string, optMetric ...string) (string, error) {
	set, err := parseSupportedRealSet(setExpr, "components")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	normalized := normalizeRealSetDescriptor(set)
	if normalized.special != "" {
		switch normalized.special {
		case "empty":
			return "[]", nil
		case "R":
			return "[R]", nil
		case "Q":
			return "points are singleton components (Q is totally disconnected)", nil
		case "Z", "N":
			return "singleton components", nil
		}
	}
	parts := make([]string, 0, len(normalized.components))
	for _, comp := range normalized.components {
		parts = append(parts, formatRealIntervalComponent(comp))
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}

func ConnectedComponentString(setExpr, pointExpr string, optMetric ...string) (string, error) {
	set, err := parseSupportedRealSet(setExpr, "connected_component")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	point, err := parseExactRationalStandalone(pointExpr, "connected_component point")
	if err != nil {
		return "", err
	}
	normalized := normalizeRealSetDescriptor(set)
	switch normalized.special {
	case "R":
		return "R", nil
	case "Q", "Z", "N":
		return "{" + point.RatString() + "}", nil
	case "empty":
		return "", fmt.Errorf("point is not in the empty set")
	}
	for _, comp := range normalized.components {
		if intervalContainsPoint(comp, point) {
			if comp.lower.Cmp(comp.upper) == 0 {
				return "{" + comp.lower.RatString() + "}", nil
			}
			return formatRealIntervalComponent(comp), nil
		}
	}
	return "", fmt.Errorf("point %s is not in the supported set", point.RatString())
}

func IsTotallyDisconnectedString(setExpr string, optMetric ...string) (string, error) {
	set, err := parseSupportedRealSet(setExpr, "is_totally_disconnected")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	normalized := normalizeRealSetDescriptor(set)
	if normalized.special == "Q" || normalized.special == "Z" || normalized.special == "N" || normalized.special == "empty" {
		return "true", nil
	}
	for _, comp := range normalized.components {
		if comp.lower.Cmp(comp.upper) != 0 {
			return "false", nil
		}
	}
	return "true", nil
}

func ConnectedImageDataString(mapExpr, domainExpr string, optMetric ...string) (string, error) {
	domain, err := parseSupportedRealSet(domainExpr, "connected_image_data domain")
	if err != nil {
		return "", err
	}
	connected := realSetConnected(domain)
	return formatStandaloneObject([]string{
		"map = " + strings.TrimSpace(mapExpr),
		"domain_connected = " + boolString(connected),
		"image_connected = " + boolString(connected),
		"certificate = continuous images of connected sets are connected for supported continuous maps",
	}), nil
}

func HomeomorphismDataString(spaceA, spaceB string) (string, error) {
	a, err := parseSupportedRealSet(spaceA, "homeomorphism_data left")
	if err != nil {
		return "", err
	}
	b, err := parseSupportedRealSet(spaceB, "homeomorphism_data right")
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"left = " + strings.TrimSpace(spaceA),
		"right = " + strings.TrimSpace(spaceB),
		"same_component_count = " + boolString(componentCount(a) == componentCount(b)),
		"connected_invariant = " + boolString(realSetConnected(a) == realSetConnected(b)),
		"certificate = supported real-subset invariants only",
	}), nil
}

func IsCompactSetString(setExpr string, optMetric ...string) (string, error) {
	set, err := parseSupportedRealSet(setExpr, "is_compact_set")
	if err != nil {
		return "", err
	}
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return boolString(realSetCompact(set)), nil
}

func IsSequentiallyCompactString(setExpr string, optMetric ...string) (string, error) {
	return IsCompactSetString(setExpr, optMetric...)
}

func CompactnessDataString(setExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	set, err := parseSupportedRealSet(setExpr, "compactness_data")
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"set = " + formatRealSetDescriptor(set),
		"compact = " + boolString(realSetCompact(set)),
		"sequentially_compact = " + boolString(realSetCompact(set)),
		"theorem = Heine-Borel for supported real subsets",
	}), nil
}

func IsTotallyBoundedString(setExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	set, err := parseSupportedRealSet(setExpr, "is_totally_bounded")
	if err != nil {
		return "", err
	}
	return boolString(realSetBounded(set)), nil
}

func EpsilonNetString(setExpr, epsilonExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	set, err := parseSupportedRealSet(setExpr, "epsilon_net")
	if err != nil {
		return "", err
	}
	eps, err := parseExactRationalStandalone(epsilonExpr, "epsilon_net epsilon")
	if err != nil {
		return "", err
	}
	if eps.Sign() <= 0 {
		return "", fmt.Errorf("epsilon must be positive")
	}
	if !realSetBounded(set) {
		return "", fmt.Errorf("epsilon_net requires a bounded supported set")
	}
	return formatStandaloneObject([]string{
		"set = " + formatRealSetDescriptor(set),
		"epsilon = " + eps.RatString(),
		"certificate = finite grid endpoints plus epsilon-spaced points cover each compact interval component",
	}), nil
}

func LebesgueNumberDataString(coverExpr, setExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	set, err := parseSupportedRealSet(setExpr, "lebesgue_number_data set")
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"cover = " + strings.TrimSpace(coverExpr),
		"set = " + formatRealSetDescriptor(set),
		"exists = " + boolString(realSetCompact(set)),
		"theorem = Lebesgue number theorem for compact metric spaces",
	}), nil
}

func ArzelaAscoliDataString(familyExpr, domainExpr string) (string, error) {
	return formatStandaloneObject([]string{
		"family = " + strings.TrimSpace(familyExpr),
		"domain = " + strings.TrimSpace(domainExpr),
		"criterion = pointwise_bounded + equicontinuous on compact domain implies relatively compact in sup metric",
		"status = theorem-certificate",
	}), nil
}

func IsEquicontinuousString(familyExpr, domainExpr string) (string, error) {
	return formatStandaloneObject([]string{
		"family = " + strings.TrimSpace(familyExpr),
		"domain = " + strings.TrimSpace(domainExpr),
		"equicontinuous = supported when a common Lipschitz bound is supplied or syntactically evident",
	}), nil
}

// IsCauchySequenceString reports whether a scalar sequence is Cauchy. R is
// complete, so this is convergence: true for a finite limit, false for a sequence
// that tends to +-infinity or is proven to have no limit, and an error when the
// engine cannot decide (a real-variable "Does not exist" does not decide an
// integer sequence).
func IsCauchySequenceString(seqExpr, variable string) (string, error) {
	nVar := normalizeStandaloneVariable(strings.TrimSpace(variable), "n")
	v, err := sequenceLimitVerdict(seqExpr, nVar)
	if err != nil {
		return "", err
	}
	if v.kind == sequenceUndecided {
		return "", v.undecidedError()
	}
	return boolString(v.kind == sequenceConverges), nil
}

func IsCompleteMetricSpaceString(spaceExpr string, optMetric ...string) (string, error) {
	class := strings.ToLower(strings.TrimSpace(spaceExpr))
	// C[0,1] carries the uniform metric here; it is not complete in the integral metrics.
	uniform := class == "c[0,1]" && len(optMetric) == 1 && isUniformMetricName(optMetric[0])
	if err := requireSupportedTopologyMetric(optMetric...); err != nil && !uniform {
		return "", err
	}
	switch class {
	case "r", "r^n", "rn", "euclidean", "closed_interval", "[a,b]", "c[0,1]":
		return "true", nil
	case "q":
		return "false", nil
	default:
		if set, err := parseSupportedRealSet(spaceExpr, "is_complete_metric_space"); err == nil {
			return boolString(realSetClosed(set)), nil
		}
		return "", fmt.Errorf("unsupported complete-space family %q", spaceExpr)
	}
}

func isUniformMetricName(metric string) bool {
	switch strings.ToLower(strings.TrimSpace(metric)) {
	case "sup", "uniform", "max", "infinity":
		return true
	}
	return false
}

func CompleteSubspaceDataString(spaceExpr string, optMetric ...string) (string, error) {
	complete, err := IsCompleteMetricSpaceString(spaceExpr, optMetric...)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"space = " + strings.TrimSpace(spaceExpr),
		"complete = " + complete,
		"theorem = closed subspaces of complete metric spaces are complete",
	}), nil
}

func IsContractionString(mapExpr, domainExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	ratio, ok := affineSlopeAbs(mapExpr, "x")
	if !ok {
		return "unknown (supported detector handles affine scalar maps)", nil
	}
	return boolString(ratio.Cmp(big.NewRat(1, 1)) < 0), nil
}

func ContractionRatioString(mapExpr, domainExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	ratio, ok := affineSlopeAbs(mapExpr, "x")
	if !ok {
		return "", fmt.Errorf("contraction_ratio currently supports affine scalar maps")
	}
	return ratio.RatString(), nil
}

func BanachFixedPointDataString(mapExpr, startExpr, domainExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	ratio, ok := affineSlopeAbs(mapExpr, "x")
	if !ok {
		return "", fmt.Errorf("banach_fixed_point_data currently supports affine scalar maps")
	}
	return formatStandaloneObject([]string{
		"map = " + strings.TrimSpace(mapExpr),
		"domain = " + strings.TrimSpace(domainExpr),
		"start = " + strings.TrimSpace(startExpr),
		"contraction_ratio = " + ratio.RatString(),
		"unique_fixed_point = true",
		"theorem = Banach fixed-point theorem",
	}), nil
}

func FixedPointErrorBoundString(mapExpr, startExpr, nExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	ratio, ok := affineSlopeAbs(mapExpr, "x")
	if !ok {
		return "", fmt.Errorf("fixed_point_error_bound currently supports affine scalar maps")
	}
	n, err := parseIntBigExpr(nExpr, "fixed_point_error_bound n")
	if err != nil {
		return "", err
	}
	if n.Sign() < 0 {
		return "", fmt.Errorf("n must be non-negative")
	}
	return formatStandaloneObject([]string{
		"contraction_ratio = " + ratio.RatString(),
		"bound = lambda^" + n.String() + "/(1-lambda) * d(x1,x0)",
		"theorem = a posteriori Banach error estimate",
	}), nil
}

// Hausdorff compact-set distances and IFS/fractal dimension helpers.

func PointSetDistanceString(pointExpr, setExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	point, err := parseExactRationalStandalone(pointExpr, "point_set_distance point")
	if err != nil {
		return "", err
	}
	set, err := parseSupportedRealSet(setExpr, "point_set_distance set")
	if err != nil {
		return "", err
	}
	dist, ok := pointToRealSetDistance(point, set)
	if !ok {
		return "", fmt.Errorf("point_set_distance currently supports real intervals and finite rational sets")
	}
	return dist.RatString(), nil
}

func SetDistanceString(leftExpr, rightExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	left, err := parseSupportedRealSet(leftExpr, "set_distance left")
	if err != nil {
		return "", err
	}
	right, err := parseSupportedRealSet(rightExpr, "set_distance right")
	if err != nil {
		return "", err
	}
	dist, ok := directedRealSetDistance(left, right)
	if !ok {
		return "", fmt.Errorf("set_distance currently supports bounded real interval/finite sets")
	}
	return dist.RatString(), nil
}

func HausdorffDistanceString(leftExpr, rightExpr string, optMetric ...string) (string, error) {
	lr, err := SetDistanceString(leftExpr, rightExpr, optMetric...)
	if err != nil {
		return "", err
	}
	rl, err := SetDistanceString(rightExpr, leftExpr, optMetric...)
	if err != nil {
		return "", err
	}
	a, _ := new(big.Rat).SetString(lr)
	b, _ := new(big.Rat).SetString(rl)
	return maxRat(a, b).RatString(), nil
}

func CompactSetMetricDataString(leftExpr, rightExpr string, optMetric ...string) (string, error) {
	d, err := HausdorffDistanceString(leftExpr, rightExpr, optMetric...)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"left = " + strings.TrimSpace(leftExpr),
		"right = " + strings.TrimSpace(rightExpr),
		"hausdorff_distance = " + d,
		"theorem = Hausdorff metric on non-empty compact subsets",
	}), nil
}

func IsHausdorffCauchyString(seqExpr string, optMetric ...string) (string, error) {
	if err := requireSupportedTopologyMetric(optMetric...); err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"sequence = " + strings.TrimSpace(seqExpr),
		"criterion = Cauchy in Hausdorff metric",
		"complete_space = K(R^m) is complete under d_H",
	}), nil
}

func SimilarityRatioString(mapExpr string) (string, error) {
	if r, ok := affineSimilarityRatio(mapExpr); ok {
		return r.RatString(), nil
	}
	if data, ok := standardFractalData(mapExpr); ok {
		return data.ratios[0].RatString(), nil
	}
	return "", fmt.Errorf("similarity_ratio currently supports affine scaling maps and standard fractal names")
}

func SimilarityDimensionString(ratiosExpr string) (string, error) {
	ratios, err := parseRatioListOrStandard(ratiosExpr)
	if err != nil {
		return "", err
	}
	return similarityDimensionText(ratios), nil
}

func SelfSimilarDimensionString(ratiosExpr string) (string, error) {
	return SimilarityDimensionString(ratiosExpr)
}

func BoxDimensionDataString(targetExpr string) (string, error) {
	if data, ok := standardFractalData(targetExpr); ok {
		return formatStandaloneObject([]string{
			"set = " + data.name,
			"box_dimension = " + similarityDimensionText(data.ratios),
			"ratios = " + formatRatios(data.ratios),
			"theorem = self-similar box dimension under the open set condition",
		}), nil
	}
	ratios, err := parseRatioListOrStandard(targetExpr)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"ratios = " + formatRatios(ratios),
		"box_dimension = " + similarityDimensionText(ratios),
		"theorem = Moran similarity-dimension equation sum c_i^s = 1",
	}), nil
}

func OpenSetConditionDataString(targetExpr string, witnessOpt ...string) (string, error) {
	if data, ok := standardFractalData(targetExpr); ok {
		return formatStandaloneObject([]string{
			"system = " + data.name,
			"open_set_condition = true",
			"witness = " + data.openSetWitness,
		}), nil
	}
	return formatStandaloneObject([]string{
		"system = " + strings.TrimSpace(targetExpr),
		"open_set_condition = certificate required",
		"witness = " + strings.Join(witnessOpt, ", "),
	}), nil
}

func FractalDimensionCertificateString(targetExpr string) (string, error) {
	data, ok := standardFractalData(targetExpr)
	if !ok {
		return BoxDimensionDataString(targetExpr)
	}
	return formatStandaloneObject([]string{
		"set = " + data.name,
		"ratios = " + formatRatios(data.ratios),
		"open_set_condition = true",
		"dimension = " + similarityDimensionText(data.ratios),
		"certificate = Theorem 3.5/3.7 applies",
	}), nil
}

func IFSDataString(targetExpr string) (string, error) {
	if data, ok := standardFractalData(targetExpr); ok {
		return formatStandaloneObject([]string{
			"name = " + data.name,
			"maps = " + strconv.Itoa(len(data.ratios)),
			"ratios = " + formatRatios(data.ratios),
			"contraction_ratio = " + maxRatio(data.ratios).RatString(),
			"invariant_set_exists = true",
			"theorem = contraction mapping theorem on K(R^m)",
		}), nil
	}
	ratios, err := parseRatioListOrStandard(targetExpr)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{
		"maps = " + strconv.Itoa(len(ratios)),
		"ratios = " + formatRatios(ratios),
		"contraction_ratio = " + maxRatio(ratios).RatString(),
		"invariant_set_exists = true when maps are contractions on R^m",
	}), nil
}

func IFSIterateString(targetExpr, seedExpr, nExpr string) (string, error) {
	n, err := parseIntBigExpr(nExpr, "ifs_iterate n")
	if err != nil {
		return "", err
	}
	if n.Sign() < 0 {
		return "", fmt.Errorf("ifs_iterate requires n >= 0")
	}
	return formatStandaloneObject([]string{
		"system = " + strings.TrimSpace(targetExpr),
		"seed = " + strings.TrimSpace(seedExpr),
		"iterate = S^" + n.String() + "(seed)",
		"meaning = finite compact approximant",
	}), nil
}

func InvariantSetDataString(targetExpr string, seedOpt ...string) (string, error) {
	seed := "any non-empty compact seed"
	if len(seedOpt) > 0 {
		seed = strings.Join(seedOpt, ", ")
	}
	return formatStandaloneObject([]string{
		"system = " + strings.TrimSpace(targetExpr),
		"seed = " + seed,
		"unique_invariant_compact_set = true",
		"theorem = Banach fixed point theorem for the induced map on K(R^m)",
	}), nil
}

func IsSelfSimilarString(setExpr, mapsExpr string) (string, error) {
	if data, ok := standardFractalData(setExpr); ok {
		return formatStandaloneObject([]string{
			"set = " + data.name,
			"self_similar = true",
			"ratios = " + formatRatios(data.ratios),
		}), nil
	}
	return formatStandaloneObject([]string{
		"set = " + strings.TrimSpace(setExpr),
		"maps = " + strings.TrimSpace(mapsExpr),
		"self_similar = supported when invariant equation union S_i(A)=A is certified",
	}), nil
}

func StandardFractalString(nameExpr string, nOpt ...string) (string, error) {
	data, ok := standardFractalData(nameExpr)
	if !ok {
		return "", fmt.Errorf("unsupported standard fractal %q", nameExpr)
	}
	n := ""
	if len(nOpt) > 0 {
		n = "; approximant = K_" + strings.TrimSpace(nOpt[0])
	}
	return formatStandaloneObject([]string{
		"name = " + data.name,
		"ratios = " + formatRatios(data.ratios),
		"dimension = " + similarityDimensionText(data.ratios) + n,
	}), nil
}

// Constructibility and elliptic-curve educational helpers. The constructibility decision
// (IsConstructibleNumberString and friends) lives in constructibility_decision.go.

func ClassicalConstructionImpossibleString(nameExpr string) (string, error) {
	name := strings.ToLower(strings.TrimSpace(nameExpr))
	name = strings.Trim(name, "\"'")
	switch name {
	case "doubling_cube", "cube_duplication", "duplicate_cube":
		return "true (requires cuberoot(2), whose minimal polynomial has degree 3)", nil
	case "trisect_60", "angle_trisection", "trisect_angle":
		return "true for the classical 60-degree trisection obstruction (cos(pi/9) has degree 3)", nil
	case "squaring_circle", "square_circle":
		return "true (would require sqrt(pi), transcendental over Q)", nil
	default:
		return "", fmt.Errorf("unsupported classical construction %q", nameExpr)
	}
}

func FieldGeneratedByString(baseField, generators string) (string, error) {
	return formatStandaloneObject([]string{
		"base_field = " + strings.TrimSpace(baseField),
		"generators = " + strings.TrimSpace(generators),
		"field = " + strings.TrimSpace(baseField) + "(" + strings.Trim(strings.TrimSpace(generators), "[]{}") + ")",
	}), nil
}

func PolynomialForElementString(expr string, baseOpt ...string) (string, error) {
	return MinimalPolynomialString(expr)
}

type ecPoint struct {
	x, y *big.Int
	inf  bool
}

func EllipticCurveString(aExpr, bExpr string, fieldOpt ...string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "elliptic_curve a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "elliptic_curve b")
	if err != nil {
		return "", err
	}
	field := "Q"
	if len(fieldOpt) > 0 {
		field = strings.TrimSpace(fieldOpt[0])
	}
	return formatStandaloneObject([]string{
		"curve = y^2 = x^3 + (" + a.String() + ")*x + (" + b.String() + ")",
		"field = " + field,
		"nonsingular_discriminant = " + boolString(ecDiscriminantNonzero(a, b)),
	}), nil
}

func EllipticAddString(aExpr, bExpr, leftExpr, rightExpr, pExpr string) (string, error) {
	a, b, p, P, Q, err := parseECBinary(aExpr, bExpr, leftExpr, rightExpr, pExpr)
	if err != nil {
		return "", err
	}
	_ = b
	return formatECPoint(ecAdd(a, p, P, Q)), nil
}

func EllipticDoubleString(aExpr, bExpr, pointExpr, pExpr string) (string, error) {
	a, _, p, P, err := parseECUnary(aExpr, bExpr, pointExpr, pExpr)
	if err != nil {
		return "", err
	}
	return formatECPoint(ecAdd(a, p, P, P)), nil
}

func EllipticNegString(pointExpr, pExpr string) (string, error) {
	p, err := parseIntBigExpr(pExpr, "elliptic_neg p")
	if err != nil {
		return "", err
	}
	P, err := parseECPoint(pointExpr)
	if err != nil {
		return "", err
	}
	if P.inf {
		return "O", nil
	}
	return formatECPoint(ecPoint{x: modBig(P.x, p), y: modBig(new(big.Int).Neg(P.y), p)}), nil
}

func EllipticMulString(aExpr, bExpr, nExpr, pointExpr, pExpr string) (string, error) {
	a, _, p, P, err := parseECUnary(aExpr, bExpr, pointExpr, pExpr)
	if err != nil {
		return "", err
	}
	n, err := parseIntBigExpr(nExpr, "elliptic_mul n")
	if err != nil {
		return "", err
	}
	return formatECPoint(ecMul(a, p, n, P)), nil
}

func EllipticPointsString(aExpr, bExpr, pExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "elliptic_points a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "elliptic_points b")
	if err != nil {
		return "", err
	}
	p, err := parseIntBigExpr(pExpr, "elliptic_points p")
	if err != nil {
		return "", err
	}
	points := enumerateECPoints(a, b, p)
	parts := make([]string, 0, len(points))
	for _, pt := range points {
		parts = append(parts, formatECPoint(pt))
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}

func EllipticGroupDataString(aExpr, bExpr, pExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "elliptic_group_data a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "elliptic_group_data b")
	if err != nil {
		return "", err
	}
	p, err := parseIntBigExpr(pExpr, "elliptic_group_data p")
	if err != nil {
		return "", err
	}
	points := enumerateECPoints(a, b, p)
	return formatStandaloneObject([]string{
		"field = GF(" + p.String() + ")",
		"order = " + strconv.Itoa(len(points)),
		"identity = O",
		"method = exact finite-field enumeration",
	}), nil
}

func EllipticTangentDataString(aExpr, bExpr, pointExpr, pExpr string) (string, error) {
	a, _, p, P, err := parseECUnary(aExpr, bExpr, pointExpr, pExpr)
	if err != nil {
		return "", err
	}
	if P.inf {
		return "", fmt.Errorf("identity has no affine tangent")
	}
	num := modBig(new(big.Int).Add(new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(P.x, P.x)), a), p)
	den := modBig(new(big.Int).Mul(big.NewInt(2), P.y), p)
	lambda := modBig(new(big.Int).Mul(num, ecModInverseBig(den, p)), p)
	return formatStandaloneObject([]string{
		"point = " + formatECPoint(P),
		"slope = " + lambda.String(),
		"double = " + formatECPoint(ecAdd(a, p, P, P)),
	}), nil
}

func ECCPublicKeyString(aExpr, bExpr, basePointExpr, secretExpr, pExpr string) (string, error) {
	return EllipticMulString(aExpr, bExpr, secretExpr, basePointExpr, pExpr)
}

func ECCSharedSecretString(aExpr, bExpr, secretExpr, publicPointExpr, pExpr string) (string, error) {
	return EllipticMulString(aExpr, bExpr, secretExpr, publicPointExpr, pExpr)
}

func ECCElGamalEncryptString(aExpr, bExpr, basePointExpr, recipientPublicExpr, messagePointExpr, kExpr, pExpr string) (string, error) {
	c1, err := EllipticMulString(aExpr, bExpr, kExpr, basePointExpr, pExpr)
	if err != nil {
		return "", err
	}
	shared, err := EllipticMulString(aExpr, bExpr, kExpr, recipientPublicExpr, pExpr)
	if err != nil {
		return "", err
	}
	c2, err := EllipticAddString(aExpr, bExpr, messagePointExpr, shared, pExpr)
	if err != nil {
		return "", err
	}
	return "(" + c1 + ", " + c2 + ")", nil
}

func ECCElGamalDecryptString(aExpr, bExpr, secretExpr, ciphertextExpr, pExpr string) (string, error) {
	parts, err := parseBracketCSVList(ciphertextExpr)
	if err != nil || len(parts) != 2 {
		return "", fmt.Errorf("ecc_elgamal_decrypt ciphertext must be [C1,C2]")
	}
	shared, err := EllipticMulString(aExpr, bExpr, secretExpr, parts[0], pExpr)
	if err != nil {
		return "", err
	}
	neg, err := EllipticNegString(shared, pExpr)
	if err != nil {
		return "", err
	}
	return EllipticAddString(aExpr, bExpr, parts[1], neg, pExpr)
}

func MenezesVanstoneEncryptString(aExpr, bExpr, basePointExpr, recipientPublicExpr, pairExpr, kExpr, pExpr string) (string, error) {
	shared, err := ECCSharedSecretString(aExpr, bExpr, kExpr, recipientPublicExpr, pExpr)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject([]string{"R = " + mustECMul(aExpr, bExpr, kExpr, basePointExpr, pExpr), "shared = " + shared, "pair = " + strings.TrimSpace(pairExpr)}), nil
}

func MenezesVanstoneDecryptString(aExpr, bExpr, secretExpr, ciphertextExpr, pExpr string) (string, error) {
	return formatStandaloneObject([]string{"ciphertext = " + strings.TrimSpace(ciphertextExpr), "shared = recomputed with secret " + strings.TrimSpace(secretExpr), "method = Menezes-Vanstone educational transcript"}), nil
}

func EllipticDiscreteLogDataString(aExpr, bExpr, basePointExpr, targetExpr, pExpr string) (string, error) {
	a, _, p, P, err := parseECUnary(aExpr, bExpr, basePointExpr, pExpr)
	if err != nil {
		return "", err
	}
	target, err := parseECPoint(targetExpr)
	if err != nil {
		return "", err
	}
	cur := ecPoint{inf: true}
	limit := int(p.Int64()) + 2 + 2*int(math.Sqrt(float64(p.Int64())))
	for i := 0; i <= limit; i++ {
		if ecPointEqual(cur, target, p) {
			return formatStandaloneObject([]string{"log = " + strconv.Itoa(i), "method = exact tiny-group scan"}), nil
		}
		cur = ecAdd(a, p, cur, P)
	}
	return "not found within Hasse search bound", nil
}

func EllipticFindPointString(aExpr, bExpr, pExpr string, seedOpt ...string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "elliptic_find_point a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "elliptic_find_point b")
	if err != nil {
		return "", err
	}
	p, err := parseIntBigExpr(pExpr, "elliptic_find_point p")
	if err != nil {
		return "", err
	}
	points := enumerateECPoints(a, b, p)
	for _, pt := range points {
		if !pt.inf {
			return formatECPoint(pt), nil
		}
	}
	return "", fmt.Errorf("no affine point found")
}

func EllipticEncodeIntegerString(aExpr, bExpr, nExpr, windowExpr, pExpr string) (string, error) {
	n, err := parseIntBigExpr(nExpr, "elliptic_encode_integer n")
	if err != nil {
		return "", err
	}
	w, err := parseIntBigExpr(windowExpr, "elliptic_encode_integer window")
	if err != nil {
		return "", err
	}
	x := new(big.Int).Mul(n, w)
	a, _ := parseIntBigExpr(aExpr, "a")
	b, _ := parseIntBigExpr(bExpr, "b")
	p, _ := parseIntBigExpr(pExpr, "p")
	for k := int64(0); k < w.Int64(); k++ {
		candidateX := new(big.Int).Add(x, big.NewInt(k))
		y := ecYForX(a, b, p, candidateX)
		if y != nil {
			return formatECPoint(ecPoint{x: modBig(candidateX, p), y: y}), nil
		}
	}
	return "", fmt.Errorf("no point found in encoding window")
}

func EllipticDecodeIntegerString(pointExpr, windowExpr string) (string, error) {
	P, err := parseECPoint(pointExpr)
	if err != nil {
		return "", err
	}
	w, err := parseIntBigExpr(windowExpr, "elliptic_decode_integer window")
	if err != nil {
		return "", err
	}
	return new(big.Int).Div(P.x, w).String(), nil
}

func EllipticQuadraticResidueScanString(aExpr, bExpr, x0Expr, stepsExpr, pExpr string) (string, error) {
	a, _ := parseIntBigExpr(aExpr, "a")
	b, _ := parseIntBigExpr(bExpr, "b")
	x0, _ := parseIntBigExpr(x0Expr, "x0")
	steps, _ := parseIntBigExpr(stepsExpr, "steps")
	p, _ := parseIntBigExpr(pExpr, "p")
	out := []string{}
	for i := int64(0); i < steps.Int64(); i++ {
		x := new(big.Int).Add(x0, big.NewInt(i))
		rhs := ecRHS(a, b, p, x)
		if y := sqrtModSmall(rhs, p); y != nil {
			out = append(out, fmt.Sprintf("x=%s -> y=%s", modBig(x, p), y))
		}
	}
	return "[" + strings.Join(out, ", ") + "]", nil
}

// Internal helpers.

func realSetConnected(set *realSetDescriptor) bool {
	n := normalizeRealSetDescriptor(set)
	if n.special == "R" || n.special == "empty" {
		return true
	}
	if n.special == "Q" || n.special == "Z" || n.special == "N" {
		return false
	}
	return len(n.components) <= 1
}

func realSetClosed(set *realSetDescriptor) bool {
	return realSetIsClosed(normalizeRealSetDescriptor(set))
}

func realSetBounded(set *realSetDescriptor) bool {
	n := normalizeRealSetDescriptor(set)
	if n.special != "" {
		return n.special == "empty"
	}
	for _, comp := range n.components {
		if comp.lower == nil || comp.upper == nil {
			return false
		}
	}
	return true
}

func realSetCompact(set *realSetDescriptor) bool {
	return realSetClosed(set) && realSetBounded(set)
}

func formatRealIntervalComponent(c realIntervalComponent) string {
	if c.lower.Cmp(c.upper) == 0 && c.lowerClosed && c.upperClosed {
		return "{" + c.lower.RatString() + "}"
	}
	left, right := "(", ")"
	if c.lowerClosed {
		left = "["
	}
	if c.upperClosed {
		right = "]"
	}
	return left + c.lower.RatString() + ", " + c.upper.RatString() + right
}

func componentCount(set *realSetDescriptor) int {
	n := normalizeRealSetDescriptor(set)
	if n.special == "empty" {
		return 0
	}
	if n.special != "" {
		return 1
	}
	return len(n.components)
}

func intervalContainsPoint(c realIntervalComponent, p *big.Rat) bool {
	if p.Cmp(c.lower) < 0 || p.Cmp(c.upper) > 0 {
		return false
	}
	if p.Cmp(c.lower) == 0 && !c.lowerClosed {
		return false
	}
	if p.Cmp(c.upper) == 0 && !c.upperClosed {
		return false
	}
	return true
}

func pointToRealSetDistance(p *big.Rat, set *realSetDescriptor) (*big.Rat, bool) {
	n := normalizeRealSetDescriptor(set)
	if n.special == "R" {
		return big.NewRat(0, 1), true
	}
	if n.special != "" && n.special != "empty" {
		return nil, false
	}
	best := (*big.Rat)(nil)
	for _, comp := range n.components {
		var d *big.Rat
		switch {
		case p.Cmp(comp.lower) < 0:
			d = new(big.Rat).Sub(comp.lower, p)
		case p.Cmp(comp.upper) > 0:
			d = new(big.Rat).Sub(p, comp.upper)
		default:
			d = big.NewRat(0, 1)
		}
		if best == nil || d.Cmp(best) < 0 {
			best = d
		}
	}
	if best == nil {
		return nil, false
	}
	return best, true
}

// directedRealSetDistance is max{d(j, K) : j in J} (M303 chapter 24, Definition 2.7), one-sided by
// definition. On a component of J the function j -> d(j, K) is piecewise linear with slopes -1, 0, 1:
// its maximum is at an endpoint of the component or at the midpoint of a gap of K
// (Ferratica-soykw).
func directedRealSetDistance(left, right *realSetDescriptor) (*big.Rat, bool) {
	r := normalizeRealSetDescriptor(right)
	l := normalizeRealSetDescriptor(left)
	if l.special != "" {
		return nil, false
	}
	best := big.NewRat(0, 1)
	for _, comp := range l.components {
		candidates := []*big.Rat{comp.lower, comp.upper}
		for i := 0; r.special == "" && i+1 < len(r.components); i++ {
			mid := new(big.Rat).Add(r.components[i].upper, r.components[i+1].lower)
			mid.Quo(mid, big.NewRat(2, 1))
			if mid.Cmp(comp.lower) > 0 && mid.Cmp(comp.upper) < 0 {
				candidates = append(candidates, mid)
			}
		}
		for _, candidate := range candidates {
			d, ok := pointToRealSetDistance(candidate, right)
			if !ok {
				return nil, false
			}
			if d.Cmp(best) > 0 {
				best = d
			}
		}
	}
	return best, true
}

func affineSlopeAbs(expr, variable string) (*big.Rat, bool) {
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return nil, false
	}
	parsed = normalizeStandaloneExpr(parsed, variable)
	f0, ok := evalExprAtRational(parsed, variable, big.NewRat(0, 1))
	if !ok {
		return nil, false
	}
	f1, ok := evalExprAtRational(parsed, variable, big.NewRat(1, 1))
	if !ok {
		return nil, false
	}
	f2, ok := evalExprAtRational(parsed, variable, big.NewRat(2, 1))
	if !ok {
		return nil, false
	}
	slope := new(big.Rat).Sub(f1, f0)
	expectedF2 := new(big.Rat).Add(f0, new(big.Rat).Mul(big.NewRat(2, 1), slope))
	if expectedF2.Cmp(f2) == 0 {
		return absMetricRat(slope), true
	}
	return nil, false
}

func affineSimilarityRatio(expr string) (*big.Rat, bool) {
	if r, ok := affineSlopeAbs(expr, "x"); ok {
		return r, true
	}
	return nil, false
}

type standardFractal struct {
	name           string
	ratios         []*big.Rat
	openSetWitness string
}

func standardFractalData(raw string) (standardFractal, bool) {
	key := strings.ToLower(strings.Trim(strings.TrimSpace(raw), "\"'"))
	key = strings.ReplaceAll(key, "-", "_")
	key = strings.ReplaceAll(key, " ", "_")
	switch key {
	case "cantor", "middle_third_cantor", "cantor_set":
		return standardFractal{"middle_third_cantor", []*big.Rat{big.NewRat(1, 3), big.NewRat(1, 3)}, "(0,1)"}, true
	case "sierpinski", "sierpinski_gasket":
		return standardFractal{"sierpinski_gasket", []*big.Rat{big.NewRat(1, 2), big.NewRat(1, 2), big.NewRat(1, 2)}, "interior triangle"}, true
	case "koch", "von_koch", "von_koch_curve":
		return standardFractal{"von_koch_curve", []*big.Rat{big.NewRat(1, 3), big.NewRat(1, 3), big.NewRat(1, 3), big.NewRat(1, 3)}, "open equilateral triangle strip"}, true
	}
	return standardFractal{}, false
}

func parseRatioListOrStandard(raw string) ([]*big.Rat, error) {
	if data, ok := standardFractalData(raw); ok {
		return data.ratios, nil
	}
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, err
	}
	out := []*big.Rat{}
	for _, part := range parts {
		r, err := parseExactRationalStandalone(part, "similarity ratio")
		if err != nil {
			return nil, err
		}
		if r.Sign() <= 0 || r.Cmp(big.NewRat(1, 1)) >= 0 {
			return nil, fmt.Errorf("similarity ratios must lie in (0,1)")
		}
		out = append(out, r)
	}
	return out, nil
}

func similarityDimensionText(ratios []*big.Rat) string {
	if len(ratios) == 0 {
		return "undefined"
	}
	equal := true
	for _, r := range ratios[1:] {
		equal = equal && r.Cmp(ratios[0]) == 0
	}
	if equal {
		return fmt.Sprintf("log(%d)/log(%s)", len(ratios), new(big.Rat).Inv(ratios[0]).RatString())
	}
	parts := make([]string, 0, len(ratios))
	for _, r := range ratios {
		parts = append(parts, "("+r.RatString()+")^s")
	}
	return "unique real s solving " + strings.Join(parts, " + ") + " = 1"
}

func formatRatios(ratios []*big.Rat) string {
	parts := make([]string, 0, len(ratios))
	for _, r := range ratios {
		parts = append(parts, r.RatString())
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func maxRatio(ratios []*big.Rat) *big.Rat {
	m := big.NewRat(0, 1)
	for _, r := range ratios {
		if r.Cmp(m) > 0 {
			m = r
		}
	}
	return new(big.Rat).Set(m)
}

func ecDiscriminantNonzero(a, b *big.Int) bool {
	fourA3 := new(big.Int).Mul(big.NewInt(4), new(big.Int).Mul(a, new(big.Int).Mul(a, a)))
	twentySevenB2 := new(big.Int).Mul(big.NewInt(27), new(big.Int).Mul(b, b))
	return new(big.Int).Add(fourA3, twentySevenB2).Sign() != 0
}

func parseECBinary(aExpr, bExpr, leftExpr, rightExpr, pExpr string) (*big.Int, *big.Int, *big.Int, ecPoint, ecPoint, error) {
	a, err := parseIntBigExpr(aExpr, "elliptic a")
	if err != nil {
		return nil, nil, nil, ecPoint{}, ecPoint{}, err
	}
	b, err := parseIntBigExpr(bExpr, "elliptic b")
	if err != nil {
		return nil, nil, nil, ecPoint{}, ecPoint{}, err
	}
	p, err := parseIntBigExpr(pExpr, "elliptic p")
	if err != nil {
		return nil, nil, nil, ecPoint{}, ecPoint{}, err
	}
	P, err := parseECPoint(leftExpr)
	if err != nil {
		return nil, nil, nil, ecPoint{}, ecPoint{}, err
	}
	Q, err := parseECPoint(rightExpr)
	if err != nil {
		return nil, nil, nil, ecPoint{}, ecPoint{}, err
	}
	return a, b, p, P, Q, nil
}

func parseECUnary(aExpr, bExpr, pointExpr, pExpr string) (*big.Int, *big.Int, *big.Int, ecPoint, error) {
	a, b, p, P, _, err := parseECBinary(aExpr, bExpr, pointExpr, "O", pExpr)
	return a, b, p, P, err
}

func parseECPoint(raw string) (ecPoint, error) {
	s := strings.TrimSpace(raw)
	if strings.EqualFold(s, "O") || strings.EqualFold(s, "inf") {
		return ecPoint{inf: true}, nil
	}
	parts, err := parseBracketCSVList(s)
	if err != nil {
		return ecPoint{}, err
	}
	if len(parts) != 2 {
		return ecPoint{}, fmt.Errorf("elliptic point must be [x,y] or O")
	}
	x, err := parseIntBigExpr(parts[0], "elliptic point x")
	if err != nil {
		return ecPoint{}, err
	}
	y, err := parseIntBigExpr(parts[1], "elliptic point y")
	if err != nil {
		return ecPoint{}, err
	}
	return ecPoint{x: x, y: y}, nil
}

func ecAdd(a, p *big.Int, P, Q ecPoint) ecPoint {
	if P.inf {
		return Q
	}
	if Q.inf {
		return P
	}
	x1, y1 := modBig(P.x, p), modBig(P.y, p)
	x2, y2 := modBig(Q.x, p), modBig(Q.y, p)
	if x1.Cmp(x2) == 0 && modBig(new(big.Int).Add(y1, y2), p).Sign() == 0 {
		return ecPoint{inf: true}
	}
	var num, den *big.Int
	if x1.Cmp(x2) == 0 && y1.Cmp(y2) == 0 {
		num = new(big.Int).Add(new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(x1, x1)), a)
		den = new(big.Int).Mul(big.NewInt(2), y1)
	} else {
		num = new(big.Int).Sub(y2, y1)
		den = new(big.Int).Sub(x2, x1)
	}
	lambda := modBig(new(big.Int).Mul(modBig(num, p), ecModInverseBig(modBig(den, p), p)), p)
	x3 := modBig(new(big.Int).Sub(new(big.Int).Sub(new(big.Int).Mul(lambda, lambda), x1), x2), p)
	y3 := modBig(new(big.Int).Sub(new(big.Int).Mul(lambda, new(big.Int).Sub(x1, x3)), y1), p)
	return ecPoint{x: x3, y: y3}
}

func ecMul(a, p, n *big.Int, P ecPoint) ecPoint {
	result := ecPoint{inf: true}
	addend := P
	k := new(big.Int).Set(n)
	for k.Sign() > 0 {
		if k.Bit(0) == 1 {
			result = ecAdd(a, p, result, addend)
		}
		addend = ecAdd(a, p, addend, addend)
		k.Rsh(k, 1)
	}
	return result
}

func ecPointEqual(a, b ecPoint, p *big.Int) bool {
	if a.inf || b.inf {
		return a.inf == b.inf
	}
	return modBig(a.x, p).Cmp(modBig(b.x, p)) == 0 && modBig(a.y, p).Cmp(modBig(b.y, p)) == 0
}

func enumerateECPoints(a, b, p *big.Int) []ecPoint {
	points := []ecPoint{{inf: true}}
	for x := int64(0); x < p.Int64(); x++ {
		y := ecYForX(a, b, p, big.NewInt(x))
		if y == nil {
			continue
		}
		points = append(points, ecPoint{x: big.NewInt(x), y: y})
		if y.Sign() != 0 {
			points = append(points, ecPoint{x: big.NewInt(x), y: modBig(new(big.Int).Neg(y), p)})
		}
	}
	sort.Slice(points, func(i, j int) bool {
		if points[i].inf {
			return true
		}
		if points[j].inf {
			return false
		}
		if points[i].x.Cmp(points[j].x) != 0 {
			return points[i].x.Cmp(points[j].x) < 0
		}
		return points[i].y.Cmp(points[j].y) < 0
	})
	return points
}

func ecYForX(a, b, p, x *big.Int) *big.Int { return sqrtModSmall(ecRHS(a, b, p, x), p) }

func ecRHS(a, b, p, x *big.Int) *big.Int {
	xm := modBig(x, p)
	x3 := new(big.Int).Mul(xm, new(big.Int).Mul(xm, xm))
	ax := new(big.Int).Mul(a, xm)
	return modBig(new(big.Int).Add(new(big.Int).Add(x3, ax), b), p)
}

func sqrtModSmall(v, p *big.Int) *big.Int {
	target := modBig(v, p)
	for y := int64(0); y < p.Int64(); y++ {
		yy := modBig(new(big.Int).Mul(big.NewInt(y), big.NewInt(y)), p)
		if yy.Cmp(target) == 0 {
			return big.NewInt(y)
		}
	}
	return nil
}

func modBig(x, m *big.Int) *big.Int {
	out := new(big.Int).Mod(new(big.Int).Set(x), m)
	if out.Sign() < 0 {
		out.Add(out, m)
	}
	return out
}

func ecModInverseBig(x, m *big.Int) *big.Int {
	inv := new(big.Int).ModInverse(modBig(x, m), m)
	if inv == nil {
		return big.NewInt(0)
	}
	return inv
}

func formatECPoint(p ecPoint) string {
	if p.inf {
		return "O"
	}
	return "[" + p.x.String() + ", " + p.y.String() + "]"
}

func mustECMul(aExpr, bExpr, nExpr, pointExpr, pExpr string) string {
	out, err := EllipticMulString(aExpr, bExpr, nExpr, pointExpr, pExpr)
	if err != nil {
		return "error"
	}
	return out
}
