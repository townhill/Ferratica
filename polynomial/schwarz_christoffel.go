package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

type schwarzChristoffelData struct {
	Prevertices      []string
	AngleRatios      []*big.Rat
	Variable         string
	Scale            string
	Translate        string
	BasePoint        string
	VertexAtInfinity bool
	AngleSumOK       bool
	OrderedFinite    string
}

func SchwarzChristoffelDerivativeString(preverticesExpr, anglesExpr, variable string, opts ...string) (string, error) {
	data, err := parseSchwarzChristoffelData(preverticesExpr, anglesExpr, variable, opts...)
	if err != nil {
		return "", err
	}
	return schwarzChristoffelDerivativeFormula(data, data.Variable), nil
}

func SchwarzChristoffelString(preverticesExpr, anglesExpr, variable string, opts ...string) (string, error) {
	data, err := parseSchwarzChristoffelData(preverticesExpr, anglesExpr, variable, opts...)
	if err != nil {
		return "", err
	}
	derivative := schwarzChristoffelDerivativeFormula(data, data.Variable)
	integrand := schwarzChristoffelProductFormula(data, "omega")
	formalIntegral := data.Scale + "*integral_{" + data.BasePoint + "}^{" + data.Variable + "} " + integrand + " d_omega + " + data.Translate
	fields := []string{
		"status = formal_constructor",
		"source = Dettman Section 6.5 Schwarz-Christoffel transformation",
		"prevertices = [" + strings.Join(data.Prevertices, ", ") + "]",
		"angle_ratios_alpha_over_pi = [" + formatSCRatList(data.AngleRatios) + "]",
		"vertex_at_infinity = " + fmt.Sprintf("%t", data.VertexAtInfinity),
		"ordered_prevertices = " + data.OrderedFinite,
		"angle_sum_check = " + formatSCBool(data.AngleSumOK),
		"derivative = " + derivative,
		"mapping = " + formalIntegral,
	}
	if exact := schwarzChristoffelExactMapping(data); exact != "" {
		fields = append(fields, exact)
	}
	return formatBlumFields(fields...), nil
}

func parseSchwarzChristoffelData(preverticesExpr, anglesExpr, variable string, opts ...string) (schwarzChristoffelData, error) {
	varName := strings.TrimSpace(variable)
	if varName == "" {
		return schwarzChristoffelData{}, fmt.Errorf("Schwarz-Christoffel variable must not be empty")
	}
	prevertices, err := parseBracketCSVList(preverticesExpr)
	if err != nil {
		return schwarzChristoffelData{}, fmt.Errorf("Schwarz-Christoffel prevertices: %w", err)
	}
	if len(prevertices) == 0 {
		return schwarzChristoffelData{}, fmt.Errorf("Schwarz-Christoffel requires at least one finite prevertex")
	}
	for i := range prevertices {
		prevertices[i] = strings.TrimSpace(prevertices[i])
		if isSCInfinity(prevertices[i]) {
			return schwarzChristoffelData{}, fmt.Errorf("put a vertex at infinity as an extra final angle, not as a prevertex")
		}
	}
	angleParts, err := parseBracketCSVList(anglesExpr)
	if err != nil {
		return schwarzChristoffelData{}, fmt.Errorf("Schwarz-Christoffel angles: %w", err)
	}
	if len(angleParts) != len(prevertices) && len(angleParts) != len(prevertices)+1 {
		return schwarzChristoffelData{}, fmt.Errorf("angle list length must equal prevertex count, or prevertex count plus one for a vertex at infinity")
	}
	ratios := make([]*big.Rat, len(angleParts))
	for i, part := range angleParts {
		ratio, err := parseSchwarzChristoffelAngleRatio(part)
		if err != nil {
			return schwarzChristoffelData{}, err
		}
		if ratio.Sign() < 0 {
			return schwarzChristoffelData{}, fmt.Errorf("interior angle ratios alpha/pi must be nonnegative")
		}
		ratios[i] = ratio
	}
	scale := "A"
	translate := "B"
	base := "w0"
	if len(opts) > 0 && strings.TrimSpace(opts[0]) != "" {
		scale = strings.TrimSpace(opts[0])
	}
	if len(opts) > 1 && strings.TrimSpace(opts[1]) != "" {
		translate = strings.TrimSpace(opts[1])
	}
	if len(opts) > 2 && strings.TrimSpace(opts[2]) != "" {
		base = strings.TrimSpace(opts[2])
	}
	if len(opts) > 3 {
		return schwarzChristoffelData{}, fmt.Errorf("usage: schwarz_christoffel(prevertices, angles, var[, A[, B[, w0]]])")
	}
	return schwarzChristoffelData{
		Prevertices:      prevertices,
		AngleRatios:      ratios,
		Variable:         varName,
		Scale:            scale,
		Translate:        translate,
		BasePoint:        base,
		VertexAtInfinity: len(ratios) == len(prevertices)+1,
		AngleSumOK:       schwarzChristoffelAngleSumOK(ratios),
		OrderedFinite:    schwarzChristoffelOrderedFinite(prevertices),
	}, nil
}

func parseSchwarzChristoffelAngleRatio(raw string) (*big.Rat, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, fmt.Errorf("empty Schwarz-Christoffel angle")
	}
	normalized := trimmed
	if strings.Contains(normalized, "pi") {
		normalized = strings.ReplaceAll(normalized, "pi", "1")
	}
	r, err := parseExactRationalStandalone(normalized, "Schwarz-Christoffel angle ratio alpha/pi")
	if err != nil {
		return nil, fmt.Errorf("Schwarz-Christoffel angle %q must be an exact rational multiple of pi or an alpha/pi ratio: %w", raw, err)
	}
	return r, nil
}

func schwarzChristoffelAngleSumOK(ratios []*big.Rat) bool {
	sum := big.NewRat(0, 1)
	for _, ratio := range ratios {
		sum.Add(sum, ratio)
	}
	want := big.NewRat(int64(len(ratios)-2), 1)
	return sum.Cmp(want) == 0
}

func schwarzChristoffelOrderedFinite(prevertices []string) string {
	values := make([]*big.Rat, len(prevertices))
	for i, raw := range prevertices {
		r, err := parseExactRationalStandalone(raw, "Schwarz-Christoffel prevertex")
		if err != nil {
			return "not_certified_symbolic_prevertices"
		}
		values[i] = r
	}
	for i := 1; i < len(values); i++ {
		if values[i-1].Cmp(values[i]) >= 0 {
			return "false"
		}
	}
	return "true"
}

func schwarzChristoffelDerivativeFormula(data schwarzChristoffelData, variable string) string {
	product := schwarzChristoffelProductFormula(data, variable)
	if isSCUnit(data.Scale) {
		return product
	}
	if product == "1" {
		return data.Scale
	}
	return data.Scale + "*" + product
}

func schwarzChristoffelProductFormula(data schwarzChristoffelData, variable string) string {
	terms := []string{}
	for i, u := range data.Prevertices {
		exp := new(big.Rat).Sub(data.AngleRatios[i], big.NewRat(1, 1))
		if exp.Sign() == 0 {
			continue
		}
		factor := schwarzChristoffelLinearFactor(variable, u)
		if exp.Cmp(big.NewRat(1, 1)) != 0 {
			factor += "^(" + ratExpr(exp) + ")"
		}
		terms = append(terms, factor)
	}
	if len(terms) == 0 {
		return "1"
	}
	return strings.Join(terms, "*")
}

func schwarzChristoffelLinearFactor(variable, prevertex string) string {
	u := strings.TrimSpace(prevertex)
	if u == "0" {
		return variable
	}
	if strings.HasPrefix(u, "-") && len(u) > 1 {
		return "(" + variable + " + " + strings.TrimSpace(u[1:]) + ")"
	}
	return "(" + variable + " - " + parenthesizeSCAtom(u) + ")"
}

func schwarzChristoffelExactMapping(data schwarzChristoffelData) string {
	if len(data.Prevertices) == 1 {
		exp := new(big.Rat).Sub(data.AngleRatios[0], big.NewRat(1, 1))
		if exp.Cmp(big.NewRat(-1, 1)) == 0 {
			factor := data.Variable
			if strings.TrimSpace(data.Prevertices[0]) != "0" {
				factor = schwarzChristoffelLinearFactor(data.Variable, data.Prevertices[0])
			}
			return "exact_case = logarithmic strip; exact_mapping = " + data.Scale + "*log(" + factor + ") + " + data.Translate + "; inverse = " + factor + " = exp((z - " + data.Translate + ")/" + data.Scale + ")"
		}
	}
	if len(data.Prevertices) == 2 &&
		strings.TrimSpace(data.Prevertices[0]) == "-1" &&
		strings.TrimSpace(data.Prevertices[1]) == "1" {
		exp0 := new(big.Rat).Sub(data.AngleRatios[0], big.NewRat(1, 1))
		exp1 := new(big.Rat).Sub(data.AngleRatios[1], big.NewRat(1, 1))
		if exp0.Cmp(big.NewRat(-1, 2)) == 0 && exp1.Cmp(big.NewRat(-1, 2)) == 0 {
			return "exact_case = Dettman Example 6.5.4 half-strip; exact_mapping = " + data.Scale + "*arcsin(" + data.Variable + ") + " + data.Translate + "; inverse = " + data.Variable + " = sin((z - " + data.Translate + ")/" + data.Scale + ")"
		}
	}
	return ""
}

func parenthesizeSCAtom(s string) string {
	if strings.ContainsAny(s, "+-*/^ ") && !(strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")")) {
		return "(" + s + ")"
	}
	return s
}

func formatSCRatList(ratios []*big.Rat) string {
	parts := make([]string, len(ratios))
	for i, ratio := range ratios {
		parts[i] = ratExpr(ratio)
	}
	return strings.Join(parts, ", ")
}

func formatSCBool(ok bool) string {
	if ok {
		return "ok"
	}
	return "mismatch"
}

func isSCInfinity(s string) bool {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "inf", "+inf", "infinity", "+infinity", "oo", "+oo":
		return true
	}
	return false
}

func isSCUnit(s string) bool {
	trimmed := strings.TrimSpace(s)
	return trimmed == "" || trimmed == "1"
}
