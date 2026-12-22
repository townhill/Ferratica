package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"ferratica/ast"
)

type supportedRingSpec struct {
	kind     string
	variable string
	modulus  *big.Int
}

type supportedFieldSpec struct {
	kind            string
	raw             string
	variable        string
	modulus         *big.Int
	degree          int
	definingPolyQ   *PolyOverField
	definingPolyMod *PolyModP
}

func IdealGeneratedByString(ringExpr, generatorsExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, generatorsExpr)
	if err != nil {
		return "", err
	}
	return formatPrincipalIdealGenerator(gen), nil
}

func IdealSumString(ringExpr, leftGeneratorsExpr, rightGeneratorsExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	left, err := principalIdealGeneratorForRing(ring, leftGeneratorsExpr)
	if err != nil {
		return "", err
	}
	right, err := principalIdealGeneratorForRing(ring, rightGeneratorsExpr)
	if err != nil {
		return "", err
	}
	sum, err := principalIdealSum(ring, left, right)
	if err != nil {
		return "", err
	}
	return formatPrincipalIdealGenerator(sum), nil
}

func IdealProductString(ringExpr, leftGeneratorsExpr, rightGeneratorsExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	left, err := principalIdealGeneratorForRing(ring, leftGeneratorsExpr)
	if err != nil {
		return "", err
	}
	right, err := principalIdealGeneratorForRing(ring, rightGeneratorsExpr)
	if err != nil {
		return "", err
	}
	product, err := principalIdealProduct(ring, left, right)
	if err != nil {
		return "", err
	}
	return formatPrincipalIdealGenerator(product), nil
}

func IsPrincipalIdealString(ringExpr, generatorsExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, generatorsExpr)
	if err != nil {
		return "", err
	}
	return "true (generator = " + formatPrincipalIdealGeneratorBody(gen) + ")", nil
}

func PrincipalIdealGeneratorString(ringExpr, generatorsExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, generatorsExpr)
	if err != nil {
		return "", err
	}
	return formatPrincipalIdealGeneratorBody(gen), nil
}

func IdealMembershipString(ringExpr, generatorsExpr, elementExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, generatorsExpr)
	if err != nil {
		return "", err
	}
	ok, witness, err := principalIdealMembership(ring, gen, elementExpr)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (" + witness + ")", nil
	}
	return "false (" + witness + ")", nil
}

func QuotientRingDataString(ringExpr, idealExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, idealExpr)
	if err != nil {
		return "", err
	}
	fields, err := quotientRingDataFields(ring, gen)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject(fields), nil
}

func CosetReduceString(ringExpr, idealExpr, elementExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, idealExpr)
	if err != nil {
		return "", err
	}
	return quotientRingReduce(ring, gen, elementExpr)
}

func EvaluationHomDataString(polyExpr, pointExpr string, optRing ...string) (string, error) {
	ringText := "Q[x]"
	if len(optRing) > 1 {
		return "", fmt.Errorf("usage: evaluation_hom_data(poly, point[, ring])")
	}
	if len(optRing) == 1 {
		ringText = optRing[0]
	}
	ring, err := parseSupportedRingSpec(ringText)
	if err != nil {
		return "", err
	}
	switch ring.kind {
	case "qpoly":
		poly, err := parseStandalonePoly(polyExpr, ring.variable)
		if err != nil {
			return "", err
		}
		point, err := parseExactRationalStandalone(pointExpr, "evaluation point")
		if err != nil {
			return "", err
		}
		value, ok := evaluatePolyOverFieldAtRational(poly, point)
		if !ok {
			return "", fmt.Errorf("evaluation_hom_data requires exact rational evaluation")
		}
		pointText := point.RatString()
		kernel := fmt.Sprintf("<%s - (%s)>", ring.variable, pointText)
		return formatStandaloneObject([]string{
			"ring = Q[" + ring.variable + "]",
			"point = " + pointText,
			"value = " + value.RatString(),
			"kernel = " + kernel,
			"image = Q",
			"theorem = Q[" + ring.variable + "]/" + kernel + " ≅ Q",
		}), nil
	case "fppoly":
		poly, err := parseStandalonePolyModP(polyExpr, ring.variable, ring.modulus)
		if err != nil {
			return "", err
		}
		point, err := parseIntBigExpr(pointExpr, "evaluation point")
		if err != nil {
			return "", err
		}
		value := evaluatePolyModPAt(poly, normalizeModBig(point, ring.modulus))
		pointText := normalizeModBig(point, ring.modulus).String()
		kernel := fmt.Sprintf("<%s - %s>", ring.variable, pointText)
		return formatStandaloneObject([]string{
			"ring = F_" + ring.modulus.String() + "[" + ring.variable + "]",
			"point = " + pointText,
			"value = " + value.String(),
			"kernel = " + kernel,
			"image = F_" + ring.modulus.String(),
			"theorem = F_" + ring.modulus.String() + "[" + ring.variable + "]/" + kernel + " ≅ F_" + ring.modulus.String(),
		}), nil
	default:
		return "", fmt.Errorf("evaluation_hom_data currently supports Q[x] and F_p[x]")
	}
}

func IsPrimeIdealString(ringExpr, idealExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, idealExpr)
	if err != nil {
		return "", err
	}
	ok, reason, err := isPrimeIdeal(ring, gen)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (" + reason + ")", nil
	}
	return "false (" + reason + ")", nil
}

func IsMaximalIdealString(ringExpr, idealExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, idealExpr)
	if err != nil {
		return "", err
	}
	ok, reason, err := isMaximalIdeal(ring, gen)
	if err != nil {
		return "", err
	}
	if ok {
		return "true (" + reason + ")", nil
	}
	return "false (" + reason + ")", nil
}

func PrimeIdealDataString(ringExpr, idealExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	gen, err := principalIdealGeneratorForRing(ring, idealExpr)
	if err != nil {
		return "", err
	}
	prime, primeReason, err := isPrimeIdeal(ring, gen)
	if err != nil {
		return "", err
	}
	maximal, maximalReason, err := isMaximalIdeal(ring, gen)
	if err != nil {
		return "", err
	}
	fields := []string{
		"ring = " + ringDisplayText(ring),
		"ideal = " + formatPrincipalIdealGenerator(gen),
		"prime = " + boolString(prime),
		"prime_reason = " + primeReason,
		"maximal = " + boolString(maximal),
		"maximal_reason = " + maximalReason,
	}
	return formatStandaloneObject(fields), nil
}

func FieldCharacteristicString(fieldExpr string) (string, error) {
	field, err := parseSupportedFieldSpec(fieldExpr)
	if err != nil {
		return "", err
	}
	switch field.kind {
	case "Q", "R", "C", "qquot":
		return "0", nil
	default:
		return field.modulus.String(), nil
	}
}

func PrimeFieldString(fieldExpr string) (string, error) {
	field, err := parseSupportedFieldSpec(fieldExpr)
	if err != nil {
		return "", err
	}
	switch field.kind {
	case "Q", "R", "C", "qquot":
		return "Q", nil
	default:
		return "GF(" + field.modulus.String() + ")", nil
	}
}

func ExtensionDegreeString(fieldExpr, baseExpr string) (string, error) {
	field, err := parseSupportedFieldSpec(fieldExpr)
	if err != nil {
		return "", err
	}
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	degree, ok := finiteExtensionDegree(field, base)
	if !ok {
		return "", fmt.Errorf("extension_degree currently supports equal fields, C/R, GF(p^n)/GF(p^m) when m divides n, and quotient extensions over their named base fields")
	}
	return degree.String(), nil
}

func ExtensionBasisString(fieldExpr, baseExpr string) (string, error) {
	field, err := parseSupportedFieldSpec(fieldExpr)
	if err != nil {
		return "", err
	}
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	basis, ok := fieldExtensionBasis(field, base)
	if !ok {
		return "", fmt.Errorf("extension_basis currently supports C/R and simple quotient extensions over their defining base fields")
	}
	return "[" + strings.Join(basis, ", ") + "]", nil
}

func MinimalPolynomialString(expr string, optBase ...string) (string, error) {
	baseExpr := "Q"
	if len(optBase) > 1 {
		return "", fmt.Errorf("usage: minimal_polynomial(expr[, base_field])")
	}
	if len(optBase) == 1 {
		baseExpr = optBase[0]
	}
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	// Over Q the exact engine of constructibility_algebraic.go computes the genuine minimal
	// polynomial (annihilating polynomial, certified irreducible factor, factor selected by a rigorous
	// interval enclosure) for any real radical expression, e.g. 4^(1/4) -> x^2 - 2 and
	// sqrt(2)+cuberoot(3) -> its degree-6 polynomial (Ferratica-px7xq).
	if base.kind == "Q" {
		if node, perr := parseStandaloneExpr(strings.TrimSpace(expr)); perr == nil {
			if alg, berr := cvBuild(node); berr == nil {
				return cvPolyString(alg.poly), nil
			}
		}
	}
	poly, ok, err := supportedMinimalPolynomial(expr, base)
	if err != nil {
		return "", err
	}
	if !ok {
		return "", fmt.Errorf("minimal_polynomial currently supports rational constants, i, simple radicals, and quotient-field generators")
	}
	// supportedMinimalPolynomial returns x^q - c for a q-th root without testing irreducibility. A
	// reducible polynomial is an ANNIHILATING polynomial, not the minimal one, and which factor
	// vanishes at the (complex, principal-branch) value is not decided here: decline, never print it.
	if base.kind == "Q" {
		irreducible, ierr := isIrreducibleOverQ(poly)
		if ierr != nil {
			return "", ierr
		}
		if !irreducible && poly.Degree() > 1 {
			return "", fmt.Errorf("minimal_polynomial: %s annihilates %s but is reducible over Q, and the factor vanishing at this value is not decided (the value is outside the real algebraic fragment)", poly.String(), strings.TrimSpace(expr))
		}
	}
	return poly.String(), nil
}

func IsAlgebraicOverString(expr, baseExpr string) (string, error) {
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	if _, ok, err := supportedMinimalPolynomial(expr, base); err != nil {
		return "", err
	} else if ok {
		return "true", nil
	}
	if supportedTranscendentalConstant(expr) || supportedFormalIndeterminate(expr) {
		return "false", nil
	}
	return "", fmt.Errorf("is_algebraic_over currently supports rational constants, i, simple radicals, quotient generators, and named transcendental constants")
}

func IsTranscendentalOverString(expr, baseExpr string) (string, error) {
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	if _, ok, err := supportedMinimalPolynomial(expr, base); err != nil {
		return "", err
	} else if ok {
		return "false", nil
	}
	if supportedTranscendentalConstant(expr) || supportedFormalIndeterminate(expr) {
		return "true", nil
	}
	return "", fmt.Errorf("is_transcendental_over currently supports formal indeterminates and named transcendental constants")
}

func QuotientFieldDataString(baseFieldExpr, polyExpr string) (string, error) {
	base, err := parseSupportedFieldSpec(baseFieldExpr)
	if err != nil {
		return "", err
	}
	field, err := buildQuotientField(base, polyExpr)
	if err != nil {
		return "", err
	}
	basis, _ := fieldExtensionBasis(field, base)
	fields := []string{
		"field = " + field.raw,
		"characteristic = " + fieldCharacteristicText(field),
		"prime_field = " + primeFieldText(field),
		"degree = " + fmt.Sprintf("%d", field.degree),
		"basis = [" + strings.Join(basis, ", ") + "]",
	}
	return formatStandaloneObject(fields), nil
}

func SplittingFieldDataString(polyExpr string, optBase ...string) (string, error) {
	baseExpr := "Q"
	if len(optBase) > 1 {
		return "", fmt.Errorf("usage: splitting_field_data(poly[, base_field])")
	}
	if len(optBase) == 1 {
		baseExpr = optBase[0]
	}
	base, err := parseSupportedFieldSpec(baseExpr)
	if err != nil {
		return "", err
	}
	fields, err := splittingFieldDataFields(polyExpr, base)
	if err != nil {
		return "", err
	}
	return formatStandaloneObject(fields), nil
}

func FiniteFieldDataString(pExpr, nExpr string) (string, error) {
	p, err := parsePositiveIntBigExpr(pExpr, "finite_field_data characteristic")
	if err != nil {
		return "", err
	}
	if err := requirePrimeBig(p, "finite_field_data characteristic"); err != nil {
		return "", err
	}
	n, err := parsePositiveIntBigExpr(nExpr, "finite_field_data degree")
	if err != nil {
		return "", err
	}
	if !n.IsInt64() {
		return "", fmt.Errorf("finite_field_data degree is too large")
	}
	degree := int(n.Int64())
	poly, err := GenerateIrreducibleModP(p, degree)
	if err != nil {
		return "", err
	}
	q := new(big.Int).Exp(new(big.Int).Set(p), n, nil)
	fields := []string{
		"field = GF(" + q.String() + ")",
		"model = GF(" + p.String() + ")[" + "a]/<" + formatPolyModP(poly, "a") + ">",
		"characteristic = " + p.String(),
		"degree = " + fmt.Sprintf("%d", degree),
		"basis = [" + finiteFieldBasisText("alpha", degree) + "]",
		"classification = unique up to isomorphism",
	}
	return formatStandaloneObject(fields), nil
}

func FiniteFieldIsomorphismDataString(leftFieldExpr, rightFieldExpr string) (string, error) {
	left, err := parseSupportedFieldSpec(leftFieldExpr)
	if err != nil {
		return "", err
	}
	right, err := parseSupportedFieldSpec(rightFieldExpr)
	if err != nil {
		return "", err
	}
	if !isFiniteFieldSpec(left) || !isFiniteFieldSpec(right) {
		return "", fmt.Errorf("finite_field_isomorphism_data requires two finite-field specifications")
	}
	leftSize := fieldSize(left)
	rightSize := fieldSize(right)
	isomorphic := leftSize.Cmp(rightSize) == 0
	fields := []string{
		"left = " + left.raw,
		"right = " + right.raw,
		"isomorphic = " + boolString(isomorphic),
	}
	if isomorphic {
		fields = append(fields, "reason = finite fields of the same order are isomorphic")
	} else {
		fields = append(fields, "reason = finite fields are classified up to isomorphism by their order p^n")
	}
	return formatStandaloneObject(fields), nil
}

func PrimitiveElementString(fieldExpr string) (string, error) {
	field, err := parseSupportedFieldSpec(fieldExpr)
	if err != nil {
		return "", err
	}
	switch field.kind {
	case "C":
		return "i", nil
	case "GFp":
		roots, ok, err := primitiveRootsBig(field.modulus)
		if err != nil {
			return "", err
		}
		if !ok || len(roots) == 0 {
			return "", fmt.Errorf("no primitive element found")
		}
		return roots[0].String(), nil
	case "qquot", "fpquot":
		return "alpha", nil
	default:
		return "", fmt.Errorf("primitive_element currently supports C over R, prime finite fields, and quotient-field generators alpha")
	}
}

func FieldOfFractionsDataString(ringExpr string) (string, error) {
	ring, err := parseSupportedRingSpec(ringExpr)
	if err != nil {
		return "", err
	}
	switch ring.kind {
	case "Z":
		return formatStandaloneObject([]string{
			"ring = Z",
			"field_of_fractions = Q",
			"theorem = every integral domain has a field of fractions",
		}), nil
	case "qpoly":
		return formatStandaloneObject([]string{
			"ring = Q[" + ring.variable + "]",
			"field_of_fractions = Q(" + ring.variable + ")",
			"theorem = rational function field over Q",
		}), nil
	case "fppoly":
		return formatStandaloneObject([]string{
			"ring = F_" + ring.modulus.String() + "[" + ring.variable + "]",
			"field_of_fractions = F_" + ring.modulus.String() + "(" + ring.variable + ")",
			"theorem = rational function field over F_" + ring.modulus.String(),
		}), nil
	default:
		return "", fmt.Errorf("unsupported ring")
	}
}

func FractionLowestTermsString(numExpr, denExpr string, optRing ...string) (string, error) {
	ringText := "Z"
	if len(optRing) > 1 {
		return "", fmt.Errorf("usage: fraction_lowest_terms(a, b[, ring])")
	}
	if len(optRing) == 1 {
		ringText = optRing[0]
	}
	ring, err := parseSupportedRingSpec(ringText)
	if err != nil {
		return "", err
	}
	switch ring.kind {
	case "Z":
		num, err := parseIntBigExpr(numExpr, "fraction numerator")
		if err != nil {
			return "", err
		}
		den, err := parseIntBigExpr(denExpr, "fraction denominator")
		if err != nil {
			return "", err
		}
		if den.Sign() == 0 {
			return "", fmt.Errorf("fraction denominator must be non-zero")
		}
		g := new(big.Int).GCD(nil, nil, num, den)
		num.Quo(num, g)
		den.Quo(den, g)
		if den.Sign() < 0 {
			num.Neg(num)
			den.Neg(den)
		}
		return num.String() + "/" + den.String(), nil
	case "qpoly":
		num, err := parseStandalonePoly(numExpr, ring.variable)
		if err != nil {
			return "", err
		}
		den, err := parseStandalonePoly(denExpr, ring.variable)
		if err != nil {
			return "", err
		}
		if den.IsZero() {
			return "", fmt.Errorf("fraction denominator must be non-zero")
		}
		g, err := PolyGCD(num, den)
		if err != nil {
			return "", err
		}
		qn, rn, err := PolyDivide(num, g)
		if err != nil || !rn.IsZero() {
			return "", fmt.Errorf("failed to divide numerator by gcd")
		}
		qd, rd, err := PolyDivide(den, g)
		if err != nil || !rd.IsZero() {
			return "", fmt.Errorf("failed to divide denominator by gcd")
		}
		return "(" + qn.String() + ")/(" + qd.String() + ")", nil
	default:
		return "", fmt.Errorf("fraction_lowest_terms currently supports Z and Q[x]")
	}
}

func PolyContentString(polyExpr string, optRing ...string) (string, error) {
	ring, err := parsePolynomialContentRing(optRing)
	if err != nil {
		return "", err
	}
	poly, err := parseStandalonePoly(polyExpr, ring.variable)
	if err != nil {
		return "", err
	}
	content, err := integerPolynomialContent(poly)
	if err != nil {
		return "", err
	}
	return content.String(), nil
}

func PrimitivePartString(polyExpr string, optRing ...string) (string, error) {
	ring, err := parsePolynomialContentRing(optRing)
	if err != nil {
		return "", err
	}
	poly, err := parseStandalonePoly(polyExpr, ring.variable)
	if err != nil {
		return "", err
	}
	content, err := integerPolynomialContent(poly)
	if err != nil {
		return "", err
	}
	if content.Sign() == 0 || content.Cmp(big.NewInt(1)) == 0 {
		return poly.String(), nil
	}
	quotient, remainder, err := PolyDivideByLinearConstant(poly, content)
	if err == nil && remainder.IsZero() {
		return quotient.String(), nil
	}
	primitive, err := poly.DivByCoeff(newRationalFuncFromInt(content))
	if err != nil {
		return "", err
	}
	return primitive.String(), nil
}

func parseSupportedRingSpec(raw string) (*supportedRingSpec, error) {
	s := strings.ReplaceAll(strings.TrimSpace(raw), " ", "")
	switch {
	case s == "Z":
		return &supportedRingSpec{kind: "Z"}, nil
	case strings.HasPrefix(s, "Q[") && strings.HasSuffix(s, "]"):
		variable := s[2 : len(s)-1]
		if !isStandaloneIdentifier(variable) {
			return nil, fmt.Errorf("invalid polynomial variable in ring %q", raw)
		}
		return &supportedRingSpec{kind: "qpoly", variable: variable}, nil
	}
	if m := regexp.MustCompile(`^(?:GF\(([0-9]+)\)|F_([0-9]+))\[([A-Za-z_][A-Za-z0-9_]*)\]$`).FindStringSubmatch(s); m != nil {
		pText := m[1]
		if pText == "" {
			pText = m[2]
		}
		p := new(big.Int)
		p.SetString(pText, 10)
		if err := requirePrimeBig(p, "finite-field polynomial ring characteristic"); err != nil {
			return nil, err
		}
		return &supportedRingSpec{kind: "fppoly", variable: m[3], modulus: p}, nil
	}
	return nil, fmt.Errorf("unsupported ring specification %q", raw)
}

func parseSupportedFieldSpec(raw string) (*supportedFieldSpec, error) {
	s := strings.ReplaceAll(strings.TrimSpace(raw), " ", "")
	switch s {
	case "Q":
		return &supportedFieldSpec{kind: "Q", raw: "Q", degree: 1}, nil
	case "R":
		return &supportedFieldSpec{kind: "R", raw: "R", degree: 1}, nil
	case "C":
		return &supportedFieldSpec{kind: "C", raw: "C", degree: 2}, nil
	}
	if m := regexp.MustCompile(`^(?:GF\(([0-9]+)\)|F_([0-9]+))$`).FindStringSubmatch(s); m != nil {
		pText := m[1]
		if pText == "" {
			pText = m[2]
		}
		p := new(big.Int)
		p.SetString(pText, 10)
		if err := requirePrimeBig(p, "finite field characteristic"); err != nil {
			return nil, err
		}
		return &supportedFieldSpec{kind: "GFp", raw: "GF(" + p.String() + ")", modulus: p, degree: 1}, nil
	}
	if m := regexp.MustCompile(`^GF\(([0-9]+)\^([0-9]+)\)$`).FindStringSubmatch(s); m != nil {
		p := new(big.Int)
		p.SetString(m[1], 10)
		if err := requirePrimeBig(p, "finite field characteristic"); err != nil {
			return nil, err
		}
		n, ok := new(big.Int).SetString(m[2], 10)
		if !ok || !n.IsInt64() || n.Sign() <= 0 {
			return nil, fmt.Errorf("invalid finite field degree in %q", raw)
		}
		return &supportedFieldSpec{kind: "GFpn", raw: "GF(" + p.String() + "^" + n.String() + ")", modulus: p, degree: int(n.Int64())}, nil
	}
	if strings.HasPrefix(s, "Q[") && strings.Contains(s, "]/<") && strings.HasSuffix(s, ">") {
		return parseQuotientFieldSpec(s, "Q")
	}
	if strings.HasPrefix(s, "GF(") || strings.HasPrefix(s, "F_") {
		if strings.Contains(s, "]/<") && strings.HasSuffix(s, ">") {
			return parseQuotientFieldSpec(s, "GF")
		}
	}
	return nil, fmt.Errorf("unsupported field specification %q", raw)
}

func parseQuotientFieldSpec(raw, family string) (*supportedFieldSpec, error) {
	idx := strings.Index(raw, "]/<")
	if idx < 0 || !strings.HasSuffix(raw, ">") {
		return nil, fmt.Errorf("invalid quotient field specification %q", raw)
	}
	left := raw[:idx+1]
	polyText := raw[idx+3 : len(raw)-1]
	bracket := strings.LastIndex(left, "[")
	if bracket < 0 {
		return nil, fmt.Errorf("invalid quotient field specification %q", raw)
	}
	baseText := left[:bracket]
	variable := left[bracket+1 : len(left)-1]
	if !isStandaloneIdentifier(variable) {
		return nil, fmt.Errorf("invalid quotient-field variable in %q", raw)
	}
	base, err := parseSupportedFieldSpec(baseText)
	if err != nil {
		return nil, err
	}
	return buildQuotientFieldWithVariable(base, variable, polyText)
}

func buildQuotientField(base *supportedFieldSpec, polyExpr string) (*supportedFieldSpec, error) {
	return buildQuotientFieldWithVariable(base, "x", polyExpr)
}

func buildQuotientFieldWithVariable(base *supportedFieldSpec, variable, polyExpr string) (*supportedFieldSpec, error) {
	switch base.kind {
	case "Q":
		poly, err := parseStandalonePoly(polyExpr, variable)
		if err != nil {
			return nil, err
		}
		if poly.Degree() <= 0 {
			return nil, fmt.Errorf("quotient-field polynomial must have positive degree")
		}
		irreducible, err := isIrreducibleOverQ(poly)
		if err != nil {
			return nil, err
		}
		if !irreducible {
			return nil, fmt.Errorf("quotient_field_data requires an irreducible polynomial over Q")
		}
		return &supportedFieldSpec{
			kind:          "qquot",
			raw:           "Q[" + variable + "]/<" + poly.String() + ">",
			variable:      variable,
			degree:        poly.Degree(),
			definingPolyQ: poly,
		}, nil
	case "GFp":
		poly, err := parseStandalonePolyModP(polyExpr, variable, base.modulus)
		if err != nil {
			return nil, err
		}
		if poly.Degree() <= 0 {
			return nil, fmt.Errorf("quotient-field polynomial must have positive degree")
		}
		irreducible, err := IsIrreducibleModP(poly)
		if err != nil {
			return nil, err
		}
		if !irreducible {
			return nil, fmt.Errorf("quotient_field_data requires an irreducible polynomial over GF(%s)", base.modulus.String())
		}
		return &supportedFieldSpec{
			kind:            "fpquot",
			raw:             "GF(" + base.modulus.String() + ")[" + variable + "]/<" + formatPolyModP(poly, variable) + ">",
			variable:        variable,
			modulus:         base.modulus,
			degree:          poly.Degree(),
			definingPolyMod: poly,
		}, nil
	default:
		return nil, fmt.Errorf("quotient fields are currently supported only over Q and GF(p)")
	}
}

func principalIdealGeneratorForRing(ring *supportedRingSpec, generatorsExpr string) (any, error) {
	switch ring.kind {
	case "Z":
		values, err := parseExactIntListOrSingleton(generatorsExpr, "ideal generators")
		if err != nil {
			return nil, err
		}
		g := big.NewInt(0)
		for _, value := range values {
			g.GCD(nil, nil, g, value)
		}
		return new(big.Int).Abs(g), nil
	case "qpoly":
		polys, err := parsePolynomialGeneratorList(generatorsExpr, ring.variable)
		if err != nil {
			return nil, err
		}
		if len(polys) == 0 {
			return NewPolyOverFieldZero(), nil
		}
		g := polys[0]
		for i := 1; i < len(polys); i++ {
			next, err := PolyGCD(g, polys[i])
			if err != nil {
				return nil, err
			}
			g = next
		}
		return normalizePolyOverFieldInput(g), nil
	case "fppoly":
		polys, err := parsePolyModPGeneratorList(generatorsExpr, ring.variable, ring.modulus)
		if err != nil {
			return nil, err
		}
		if len(polys) == 0 {
			return NewPolyModP(nil, ring.modulus), nil
		}
		g := polys[0]
		for i := 1; i < len(polys); i++ {
			next, err := g.GCD(polys[i])
			if err != nil {
				return nil, err
			}
			g = next
		}
		return g.Monic(), nil
	default:
		return nil, fmt.Errorf("unsupported ring")
	}
}

func principalIdealSum(ring *supportedRingSpec, left, right any) (any, error) {
	switch ring.kind {
	case "Z":
		g := big.NewInt(0)
		g.GCD(nil, nil, left.(*big.Int), right.(*big.Int))
		return new(big.Int).Abs(g), nil
	case "qpoly":
		return PolyGCD(left.(*PolyOverField), right.(*PolyOverField))
	case "fppoly":
		return left.(*PolyModP).GCD(right.(*PolyModP))
	default:
		return nil, fmt.Errorf("unsupported ring")
	}
}

func principalIdealProduct(ring *supportedRingSpec, left, right any) (any, error) {
	switch ring.kind {
	case "Z":
		return new(big.Int).Mul(left.(*big.Int), right.(*big.Int)), nil
	case "qpoly":
		return left.(*PolyOverField).Mul(right.(*PolyOverField)), nil
	case "fppoly":
		return left.(*PolyModP).Mul(right.(*PolyModP))
	default:
		return nil, fmt.Errorf("unsupported ring")
	}
}

func principalIdealMembership(ring *supportedRingSpec, generator any, elementExpr string) (bool, string, error) {
	switch ring.kind {
	case "Z":
		g := generator.(*big.Int)
		element, err := parseIntBigExpr(elementExpr, "ideal membership element")
		if err != nil {
			return false, "", err
		}
		if g.Sign() == 0 {
			return element.Sign() == 0, "the zero ideal contains only 0", nil
		}
		rem := new(big.Int).Mod(element, g)
		if rem.Sign() == 0 {
			q := new(big.Int).Quo(element, g)
			return true, fmt.Sprintf("%s = (%s)*(%s)", element.String(), q.String(), g.String()), nil
		}
		return false, fmt.Sprintf("%s is not divisible by %s", element.String(), g.String()), nil
	case "qpoly":
		g := generator.(*PolyOverField)
		element, err := parseStandalonePoly(elementExpr, ring.variable)
		if err != nil {
			return false, "", err
		}
		if g.IsZero() {
			return element.IsZero(), "the zero ideal contains only 0", nil
		}
		q, r, err := PolyDivide(element, g)
		if err != nil {
			return false, "", err
		}
		if r.IsZero() {
			return true, fmt.Sprintf("%s = (%s)*(%s)", element.String(), q.String(), g.String()), nil
		}
		return false, fmt.Sprintf("remainder = %s", r.String()), nil
	case "fppoly":
		g := generator.(*PolyModP)
		element, err := parseStandalonePolyModP(elementExpr, ring.variable, ring.modulus)
		if err != nil {
			return false, "", err
		}
		if g.IsZero() {
			return element.IsZero(), "the zero ideal contains only 0", nil
		}
		q, r, err := element.Div(g)
		if err != nil {
			return false, "", err
		}
		if r.IsZero() {
			return true, fmt.Sprintf("%s = (%s)*(%s)", formatPolyModP(element, ring.variable), formatPolyModP(q, ring.variable), formatPolyModP(g, ring.variable)), nil
		}
		return false, fmt.Sprintf("remainder = %s", formatPolyModP(r, ring.variable)), nil
	default:
		return false, "", fmt.Errorf("unsupported ring")
	}
}

// principalIdealKind separates the two principal ideals that are not generated by a nonzero
// non-unit: the zero ideal, prime but not maximal in the domains Z, K[x], and the whole ring, neither
// prime nor maximal (Ferratica-wfysp).
func principalIdealKind(generator any) (zero, unit bool) {
	switch g := generator.(type) {
	case *big.Int:
		return g.Sign() == 0, new(big.Int).Abs(g).Cmp(big.NewInt(1)) == 0
	case *PolyOverField:
		return g.IsZero(), !g.IsZero() && g.Degree() == 0
	case *PolyModP:
		return g.IsZero(), !g.IsZero() && g.Degree() == 0
	}
	return false, false
}

func supportedRingName(ring *supportedRingSpec) string {
	switch ring.kind {
	case "qpoly":
		return "Q[" + ring.variable + "]"
	case "fppoly":
		return "F_" + ring.modulus.String() + "[" + ring.variable + "]"
	}
	return ring.kind
}

func quotientRingDataFields(ring *supportedRingSpec, generator any) ([]string, error) {
	if zero, _ := principalIdealKind(generator); zero {
		name := supportedRingName(ring)
		return []string{
			"ring = " + name + "/<0>",
			"isomorphic_to = " + name,
			"cardinality = infinite",
			"field = false",
			"integral_domain = true",
			"prime_ideal = true",
			"maximal_ideal = false",
		}, nil
	}
	switch ring.kind {
	case "Z":
		n := new(big.Int).Abs(generator.(*big.Int))
		prime, _, _ := IsPrimeMCAWithMethod(n)
		return []string{
			"ring = Z/<" + n.String() + ">",
			"cardinality = " + n.String(),
			"field = " + boolString(prime),
			"integral_domain = " + boolString(prime),
			"prime_ideal = " + boolString(prime),
			"maximal_ideal = " + boolString(prime),
		}, nil
	case "qpoly":
		poly := generator.(*PolyOverField)
		irreducible, err := isIrreducibleOverQ(poly)
		if err != nil {
			return nil, err
		}
		fields := []string{
			"ring = Q[" + ring.variable + "]/<" + poly.String() + ">",
			"degree = " + fmt.Sprintf("%d", poly.Degree()),
			"field = " + boolString(irreducible),
			"integral_domain = " + boolString(irreducible),
			"prime_ideal = " + boolString(irreducible),
			"maximal_ideal = " + boolString(irreducible),
		}
		if irreducible {
			fields = append(fields, "basis = ["+strings.Join(powerBasisTexts("alpha", poly.Degree()), ", ")+"]")
		}
		return fields, nil
	case "fppoly":
		poly := generator.(*PolyModP)
		irreducible, err := IsIrreducibleModP(poly)
		if err != nil {
			return nil, err
		}
		fields := []string{
			"ring = F_" + ring.modulus.String() + "[" + ring.variable + "]/<" + formatPolyModP(poly, ring.variable) + ">",
			"degree = " + fmt.Sprintf("%d", poly.Degree()),
			"field = " + boolString(irreducible),
			"integral_domain = " + boolString(irreducible),
			"prime_ideal = " + boolString(irreducible),
			"maximal_ideal = " + boolString(irreducible),
		}
		if irreducible {
			fields = append(fields, "basis = ["+strings.Join(powerBasisTexts("alpha", poly.Degree()), ", ")+"]")
		}
		return fields, nil
	default:
		return nil, fmt.Errorf("unsupported ring")
	}
}

func quotientRingReduce(ring *supportedRingSpec, generator any, elementExpr string) (string, error) {
	switch ring.kind {
	case "Z":
		n := new(big.Int).Abs(generator.(*big.Int))
		if n.Sign() == 0 {
			return "", fmt.Errorf("coset reduction modulo <0> is undefined")
		}
		value, err := parseIntBigExpr(elementExpr, "coset element")
		if err != nil {
			return "", err
		}
		return normalizeModBig(value, n).String(), nil
	case "qpoly":
		mod := generator.(*PolyOverField)
		value, err := parseStandalonePoly(elementExpr, ring.variable)
		if err != nil {
			return "", err
		}
		_, rem, err := PolyDivide(value, mod)
		if err != nil {
			return "", err
		}
		return rem.String(), nil
	case "fppoly":
		mod := generator.(*PolyModP)
		value, err := parseStandalonePolyModP(elementExpr, ring.variable, ring.modulus)
		if err != nil {
			return "", err
		}
		_, rem, err := value.Div(mod)
		if err != nil {
			return "", err
		}
		return formatPolyModP(rem, ring.variable), nil
	default:
		return "", fmt.Errorf("unsupported ring")
	}
}

func isPrimeIdeal(ring *supportedRingSpec, generator any) (bool, string, error) {
	if _, unit := principalIdealKind(generator); unit {
		return false, "the generator is a unit, so the ideal is the whole ring", nil
	}
	switch ring.kind {
	case "Z":
		n := new(big.Int).Abs(generator.(*big.Int))
		if n.Cmp(big.NewInt(0)) == 0 {
			return true, "<0> is prime in Z because Z is an integral domain", nil
		}
		prime, _, _ := IsPrimeMCAWithMethod(n)
		if prime {
			return true, "<p> is prime in Z exactly when p is prime", nil
		}
		return false, fmt.Sprintf("%s is composite", n.String()), nil
	case "qpoly":
		poly := generator.(*PolyOverField)
		if poly.IsZero() {
			return true, "<0> is prime in Q[x] because Q[x] is a domain", nil
		}
		irr, err := isIrreducibleOverQ(poly)
		if err != nil {
			return false, "", err
		}
		if irr {
			return true, "in K[x], principal ideals generated by irreducibles are prime", nil
		}
		return false, "generator is reducible over Q", nil
	case "fppoly":
		poly := generator.(*PolyModP)
		if poly.IsZero() {
			return true, "<0> is prime in F_p[x] because F_p[x] is a domain", nil
		}
		irr, err := IsIrreducibleModP(poly)
		if err != nil {
			return false, "", err
		}
		if irr {
			return true, "in F_p[x], principal ideals generated by irreducibles are prime", nil
		}
		return false, "generator is reducible over F_p", nil
	default:
		return false, "", fmt.Errorf("unsupported ring")
	}
}

func isMaximalIdeal(ring *supportedRingSpec, generator any) (bool, string, error) {
	ok, _, err := isPrimeIdeal(ring, generator)
	if err != nil {
		return false, "", err
	}
	if zero, unit := principalIdealKind(generator); zero {
		return false, "<0> is not maximal because the ring is not a field", nil
	} else if unit {
		return false, "the generator is a unit, so the ideal is the whole ring", nil
	}
	switch ring.kind {
	case "Z", "qpoly", "fppoly":
		if ok {
			return true, "supported rings are PIDs, so nonzero prime ideals are maximal", nil
		}
		return false, "generator does not define a prime ideal", nil
	default:
		return false, "", fmt.Errorf("unsupported ring")
	}
}

func finiteExtensionDegree(field, base *supportedFieldSpec) (*big.Int, bool) {
	if field.raw == base.raw {
		return big.NewInt(1), true
	}
	if field.kind == "C" && base.kind == "R" {
		return big.NewInt(2), true
	}
	if field.kind == "qquot" && base.kind == "Q" {
		return big.NewInt(int64(field.degree)), true
	}
	if field.kind == "fpquot" && base.kind == "GFp" && field.modulus.Cmp(base.modulus) == 0 {
		return big.NewInt(int64(field.degree)), true
	}
	if isFiniteFieldSpec(field) && isFiniteFieldSpec(base) && field.modulus.Cmp(base.modulus) == 0 {
		if field.degree%base.degree == 0 {
			return big.NewInt(int64(field.degree / base.degree)), true
		}
	}
	return nil, false
}

func fieldExtensionBasis(field, base *supportedFieldSpec) ([]string, bool) {
	if field.raw == base.raw {
		return []string{"1"}, true
	}
	if field.kind == "C" && base.kind == "R" {
		return []string{"1", "i"}, true
	}
	if field.kind == "qquot" && base.kind == "Q" {
		return powerBasisTexts("alpha", field.degree), true
	}
	if field.kind == "fpquot" && base.kind == "GFp" && field.modulus.Cmp(base.modulus) == 0 {
		return powerBasisTexts("alpha", field.degree), true
	}
	return nil, false
}

func supportedMinimalPolynomial(expr string, base *supportedFieldSpec) (*PolyOverField, bool, error) {
	s := strings.TrimSpace(expr)
	switch {
	case supportedFormalIndeterminate(s):
		return nil, false, nil
	case supportedTranscendentalConstant(s):
		return nil, false, nil
	case s == "i":
		if base.kind == "C" {
			poly, err := parseStandalonePoly("x - i", "x")
			return poly, true, err
		}
		poly, err := parseStandalonePoly("x^2 + 1", "x")
		return poly, true, err
	}
	if base.kind == "qquot" || base.kind == "fpquot" {
		if s == "alpha" || s == base.variable {
			if base.kind == "qquot" {
				return base.definingPolyQ, true, nil
			}
			poly, err := parseStandalonePoly(formatPolyModP(base.definingPolyMod, "x"), "x")
			return poly, true, err
		}
	}
	parsed, err := parseStandaloneExpr(s)
	if err != nil {
		return nil, false, err
	}
	parsed = normalizeStandaloneExpr(parsed, "x")
	if value, ok := evalNumericRat(parsed); ok {
		poly, err := parseStandalonePoly("x - ("+value.RatString()+")", "x")
		return poly, true, err
	}
	if call, ok := parsed.(*ast.CallExpr); ok && strings.EqualFold(call.Callee.Name, "sqrt") && len(call.Args) == 1 {
		rad, ok := evalNumericRat(call.Args[0])
		if !ok {
			return nil, false, nil
		}
		if root := exactPositiveRootRat(rad, 2); root != nil {
			poly, err := parseStandalonePoly("x - ("+root.RatString()+")", "x")
			return poly, true, err
		}
		poly, err := parseStandalonePoly("x^2 - ("+rad.RatString()+")", "x")
		return poly, true, err
	}
	if pow, ok := parsed.(*ast.BinaryExpr); ok && pow.Op == ast.BinaryPow {
		baseRat, okBase := evalNumericRat(pow.Left)
		expRat, okExp := evalNumericRat(pow.Right)
		if okBase && okExp && expRat != nil && expRat.Denom().Cmp(big.NewInt(1)) > 0 {
			num := new(big.Int).Set(expRat.Num())
			den := new(big.Int).Set(expRat.Denom())
			if num.Sign() > 0 {
				if root := exactPositiveRootRat(baseRat, int(den.Int64())); root != nil && num.Cmp(big.NewInt(1)) == 0 {
					poly, err := parseStandalonePoly("x - ("+root.RatString()+")", "x")
					return poly, true, err
				}
				candidate := new(big.Rat).Set(baseRat)
				if num.Cmp(big.NewInt(1)) != 0 {
					candidate = new(big.Rat).SetInt(new(big.Int).Exp(candidate.Num(), num, nil))
					denPow := new(big.Int).Exp(baseRat.Denom(), num, nil)
					candidate = new(big.Rat).SetFrac(candidate.Num(), denPow)
				}
				poly, err := parseStandalonePoly("x^"+den.String()+" - ("+candidate.RatString()+")", "x")
				return poly, true, err
			}
		}
	}
	return nil, false, nil
}

func supportedTranscendentalConstant(expr string) bool {
	s := strings.ToLower(strings.TrimSpace(expr))
	return s == "pi" || s == "e"
}

func supportedFormalIndeterminate(expr string) bool {
	s := strings.TrimSpace(expr)
	return isStandaloneIdentifier(s) && s != "i"
}

func splittingFieldDataFields(polyExpr string, base *supportedFieldSpec) ([]string, error) {
	switch base.kind {
	case "Q":
		poly, err := parseStandalonePoly(polyExpr, "x")
		if err != nil {
			return nil, err
		}
		factors, err := FactorUnivariateQ(poly)
		if err != nil {
			return nil, err
		}
		// The factor list carries the sign and content of the input as a SEPARATE constant factor at
		// index 0 (Ferratica-4r0j), so "irreducible quadratic" is "exactly one NON-CONSTANT
		// factor, of degree 2" (as isIrreducibleOverQ counts), not len(factors) == 1:
		// FactorUnivariateQ(-x^2+7) = [-1, x^2-7] and FactorUnivariateQ(2x^2-14) = [2, x^2-7].
		maxDeg, nonConstFactors, lastNonConst := 0, 0, (*PolyOverField)(nil)
		for _, factor := range factors {
			if factor.Degree() > maxDeg {
				maxDeg = factor.Degree()
			}
			if factor.Degree() > 0 {
				nonConstFactors++
				lastNonConst = factor
			}
		}
		if maxDeg <= 1 {
			return []string{
				"base_field = Q",
				"splitting_field = Q",
				"reason = polynomial already splits over Q",
			}, nil
		}
		if nonConstFactors == 1 && lastNonConst.Degree() == 2 {
			return []string{
				"base_field = Q",
				"splitting_field = Q[x]/<" + poly.String() + ">",
				"degree = 2",
				"reason = irreducible quadratics split after adjoining one root",
			}, nil
		}
		return nil, fmt.Errorf("splitting_field_data currently supports already-split polynomials and irreducible quadratics over Q")
	case "GFp":
		poly, err := parseStandalonePolyModP(polyExpr, "x", base.modulus)
		if err != nil {
			return nil, err
		}
		roots, err := FindRootsModP(poly)
		if err == nil && len(roots) == poly.Degree() {
			return []string{
				"base_field = GF(" + base.modulus.String() + ")",
				"splitting_field = GF(" + base.modulus.String() + ")",
				"reason = polynomial already splits over the base field",
			}, nil
		}
		if poly.Degree() == 2 {
			irr, irrErr := IsIrreducibleModP(poly)
			if irrErr != nil {
				return nil, irrErr
			}
			if irr {
				q := new(big.Int).Mul(base.modulus, base.modulus)
				return []string{
					"base_field = GF(" + base.modulus.String() + ")",
					"splitting_field = GF(" + q.String() + ")",
					"degree = 2",
					"reason = irreducible quadratics over finite fields split in a quadratic extension",
				}, nil
			}
		}
		return nil, fmt.Errorf("splitting_field_data currently supports already-split polynomials and irreducible quadratics over GF(p)")
	default:
		return nil, fmt.Errorf("unsupported base field")
	}
}

func parseExactIntListOrSingleton(raw, what string) ([]*big.Int, error) {
	s := strings.TrimSpace(raw)
	if strings.HasPrefix(s, "[") || strings.HasPrefix(s, "{") {
		return parseExactIntList(raw, what)
	}
	value, err := parseIntBigExpr(raw, what)
	if err != nil {
		return nil, err
	}
	return []*big.Int{value}, nil
}

func parsePolynomialGeneratorList(raw, variable string) ([]*PolyOverField, error) {
	s := strings.TrimSpace(raw)
	parts := []string{s}
	if strings.HasPrefix(s, "[") || strings.HasPrefix(s, "{") {
		var err error
		parts, err = parseBracketCSVList(s)
		if err != nil {
			return nil, err
		}
	}
	out := make([]*PolyOverField, 0, len(parts))
	for _, part := range parts {
		p, err := parseStandalonePoly(part, variable)
		if err != nil {
			return nil, err
		}
		out = append(out, p)
	}
	return out, nil
}

func parsePolyModPGeneratorList(raw, variable string, p *big.Int) ([]*PolyModP, error) {
	s := strings.TrimSpace(raw)
	parts := []string{s}
	if strings.HasPrefix(s, "[") || strings.HasPrefix(s, "{") {
		var err error
		parts, err = parseBracketCSVList(s)
		if err != nil {
			return nil, err
		}
	}
	out := make([]*PolyModP, 0, len(parts))
	for _, part := range parts {
		poly, err := parseStandalonePolyModP(part, variable, p)
		if err != nil {
			return nil, err
		}
		out = append(out, poly)
	}
	return out, nil
}

func parseStandalonePolyModP(expr, variable string, p *big.Int) (*PolyModP, error) {
	poly, err := parseStandalonePoly(expr, variable)
	if err != nil {
		return nil, err
	}
	degree := poly.Degree()
	coeffs := make([]*big.Int, degree+1)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}
	if poly.Const != nil && !poly.Const.IsZero() {
		if !poly.Const.Den.IsConstant() || poly.Const.Den.Const.Cmp(big.NewRat(1, 1)) != 0 || !poly.Const.Num.IsConstant() {
			return nil, fmt.Errorf("finite-field polynomials require integer coefficients")
		}
		coeffs[0] = normalizeModBig(new(big.Int).Set(poly.Const.Num.Const.Num()), p)
	}
	for term := poly.Head; term != nil; term = term.Next {
		if !term.Coeff.Den.IsConstant() || term.Coeff.Den.Const.Cmp(big.NewRat(1, 1)) != 0 || !term.Coeff.Num.IsConstant() {
			return nil, fmt.Errorf("finite-field polynomials require integer coefficients")
		}
		coeffs[term.Exp] = normalizeModBig(new(big.Int).Set(term.Coeff.Num.Const.Num()), p)
	}
	return NewPolyModP(coeffs, p), nil
}

func evaluatePolyModPAt(poly *PolyModP, x *big.Int) *big.Int {
	acc := big.NewInt(0)
	pow := big.NewInt(1)
	for _, coeff := range poly.Coeffs {
		term := new(big.Int).Mul(coeff, pow)
		acc.Add(acc, term)
		acc.Mod(acc, poly.P)
		pow.Mul(pow, x)
		pow.Mod(pow, poly.P)
	}
	return acc
}

func evaluatePolyOverFieldAtRational(poly *PolyOverField, x *big.Rat) (*big.Rat, bool) {
	if poly == nil || poly.IsZero() {
		return big.NewRat(0, 1), true
	}
	coeffs := make(map[int]*big.Rat, poly.Degree()+1)
	if poly.Const != nil && !poly.Const.IsZero() {
		c, ok := rationalFuncAsRat(poly.Const)
		if !ok {
			return nil, false
		}
		coeffs[0] = c
	}
	for term := poly.Head; term != nil; term = term.Next {
		c, ok := rationalFuncAsRat(term.Coeff)
		if !ok {
			return nil, false
		}
		coeffs[term.Exp] = c
	}
	result := big.NewRat(0, 1)
	for exp := poly.Degree(); exp >= 0; exp-- {
		result.Mul(result, x)
		if coeff, ok := coeffs[exp]; ok {
			result.Add(result, coeff)
		}
	}
	return new(big.Rat).Set(result), true
}

func formatPolyModP(poly *PolyModP, variable string) string {
	if poly == nil || poly.IsZero() {
		return "0"
	}
	parts := make([]string, 0, len(poly.Coeffs))
	for deg := len(poly.Coeffs) - 1; deg >= 0; deg-- {
		coeff := poly.Coeffs[deg]
		if coeff == nil || coeff.Sign() == 0 {
			continue
		}
		switch deg {
		case 0:
			parts = append(parts, coeff.String())
		case 1:
			if coeff.Cmp(big.NewInt(1)) == 0 {
				parts = append(parts, variable)
			} else {
				parts = append(parts, coeff.String()+"*"+variable)
			}
		default:
			if coeff.Cmp(big.NewInt(1)) == 0 {
				parts = append(parts, fmt.Sprintf("%s^%d", variable, deg))
			} else {
				parts = append(parts, fmt.Sprintf("%s*%s^%d", coeff.String(), variable, deg))
			}
		}
	}
	return strings.Join(parts, " + ")
}

func formatPrincipalIdealGenerator(generator any) string {
	return "<" + formatPrincipalIdealGeneratorBody(generator) + ">"
}

func formatPrincipalIdealGeneratorBody(generator any) string {
	switch g := generator.(type) {
	case *big.Int:
		return g.String()
	case *PolyOverField:
		return g.String()
	case *PolyModP:
		return formatPolyModP(g, "x")
	default:
		return fmt.Sprintf("%v", g)
	}
}

func ringDisplayText(ring *supportedRingSpec) string {
	switch ring.kind {
	case "Z":
		return "Z"
	case "qpoly":
		return "Q[" + ring.variable + "]"
	case "fppoly":
		return "F_" + ring.modulus.String() + "[" + ring.variable + "]"
	default:
		return ring.kind
	}
}

func fieldCharacteristicText(field *supportedFieldSpec) string {
	if field.kind == "Q" || field.kind == "R" || field.kind == "C" || field.kind == "qquot" {
		return "0"
	}
	return field.modulus.String()
}

func primeFieldText(field *supportedFieldSpec) string {
	if field.kind == "Q" || field.kind == "R" || field.kind == "C" || field.kind == "qquot" {
		return "Q"
	}
	return "GF(" + field.modulus.String() + ")"
}

func powerBasisTexts(symbol string, degree int) []string {
	return finiteFieldBasisTextSlice(symbol, degree)
}

func finiteFieldBasisText(symbol string, degree int) string {
	return strings.Join(finiteFieldBasisTextSlice(symbol, degree), ", ")
}

func finiteFieldBasisTextSlice(symbol string, degree int) []string {
	if degree <= 0 {
		return []string{"1"}
	}
	basis := make([]string, 0, degree)
	for i := 0; i < degree; i++ {
		switch i {
		case 0:
			basis = append(basis, "1")
		case 1:
			basis = append(basis, symbol)
		default:
			basis = append(basis, fmt.Sprintf("%s^%d", symbol, i))
		}
	}
	return basis
}

func isFiniteFieldSpec(field *supportedFieldSpec) bool {
	switch field.kind {
	case "GFp", "GFpn", "fpquot":
		return true
	default:
		return false
	}
}

func fieldSize(field *supportedFieldSpec) *big.Int {
	if !isFiniteFieldSpec(field) {
		return nil
	}
	return new(big.Int).Exp(new(big.Int).Set(field.modulus), big.NewInt(int64(field.degree)), nil)
}

func isIrreducibleOverQ(poly *PolyOverField) (bool, error) {
	if poly.Degree() <= 0 {
		return false, nil
	}
	factors, err := FactorUnivariateQ(poly)
	if err != nil {
		return false, err
	}
	nonUnit := 0
	for _, factor := range factors {
		if factor.Degree() > 0 {
			nonUnit++
		}
	}
	return nonUnit == 1 && factors[len(factors)-1].Degree() == poly.Degree(), nil
}

func exactPositiveRootRat(r *big.Rat, n int) *big.Rat {
	if r == nil || n <= 0 || r.Sign() < 0 {
		return nil
	}
	numRoot := exactIntRoot(r.Num(), n)
	denRoot := exactIntRoot(r.Denom(), n)
	if numRoot == nil || denRoot == nil {
		return nil
	}
	return new(big.Rat).SetFrac(numRoot, denRoot)
}

func exactIntRoot(n *big.Int, k int) *big.Int {
	if n == nil || k <= 0 {
		return nil
	}
	if n.Sign() == 0 {
		return big.NewInt(0)
	}
	if !n.IsInt64() {
		return nil
	}
	target := n.Int64()
	limit := int64(1)
	for i := 0; i < k; i++ {
		limit *= target + 1
		if limit > 1_000_000_000 {
			break
		}
	}
	for guess := int64(1); guess*guess <= target || k == 1; guess++ {
		pow := int64(1)
		for i := 0; i < k; i++ {
			pow *= guess
			if pow > target {
				break
			}
		}
		if pow == target {
			return big.NewInt(guess)
		}
		if pow > target {
			break
		}
	}
	return nil
}

func parsePolynomialContentRing(opt []string) (*supportedRingSpec, error) {
	switch len(opt) {
	case 0:
		return &supportedRingSpec{kind: "qpoly", variable: "x"}, nil
	case 1:
		ring, err := parseSupportedRingSpec(opt[0])
		if err != nil {
			return nil, err
		}
		if ring.kind != "qpoly" {
			return nil, fmt.Errorf("poly_content and primitive_part currently support Q[x]-style rings")
		}
		return ring, nil
	default:
		return nil, fmt.Errorf("usage: poly_content(poly[, ring]) / primitive_part(poly[, ring])")
	}
}

func integerPolynomialContent(poly *PolyOverField) (*big.Int, error) {
	poly = normalizePolyOverFieldInput(poly)
	content := big.NewInt(0)
	accumulate := func(coeff *RationalFunc) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if !coeff.Den.IsConstant() || coeff.Den.Const.Cmp(big.NewRat(1, 1)) != 0 || !coeff.Num.IsConstant() {
			return fmt.Errorf("poly_content currently requires integer coefficients")
		}
		value := new(big.Int).Abs(new(big.Int).Set(coeff.Num.Const.Num()))
		if content.Sign() == 0 {
			content.Set(value)
		} else {
			content.GCD(nil, nil, content, value)
		}
		return nil
	}
	if err := accumulate(poly.Const); err != nil {
		return nil, err
	}
	for term := poly.Head; term != nil; term = term.Next {
		if err := accumulate(term.Coeff); err != nil {
			return nil, err
		}
	}
	if content.Sign() == 0 {
		return big.NewInt(0), nil
	}
	return content, nil
}

func newRationalFuncFromInt(n *big.Int) *RationalFunc {
	return &RationalFunc{
		Num: NewPolyConst(new(big.Rat).SetInt(n)),
		Den: polyOne,
	}
}

func PolyDivideByLinearConstant(poly *PolyOverField, c *big.Int) (*PolyOverField, *PolyOverField, error) {
	if c == nil || c.Sign() == 0 {
		return nil, nil, fmt.Errorf("division by zero constant")
	}
	quotient, err := poly.DivByCoeff(newRationalFuncFromInt(c))
	if err != nil {
		return nil, nil, err
	}
	return quotient, NewPolyOverFieldZero(), nil
}
