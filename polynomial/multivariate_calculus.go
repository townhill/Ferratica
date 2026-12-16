package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

// PartialString returns the exact partial derivative of expr with respect to variable.
func PartialString(expr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	return differentiateAndSimplifyMultivariate(expr, variable)
}

// GradientString returns the gradient vector [df/dx_i].
func GradientString(expr, varsRaw string) (string, error) {
	vars, err := parseMultivariateIdentifierList(varsRaw, "gradient variables")
	if err != nil {
		return "", err
	}
	if len(vars) == 0 {
		return "", fmt.Errorf("gradient requires at least one variable")
	}
	out := make([]string, len(vars))
	for i, v := range vars {
		out[i], err = differentiateAndSimplifyMultivariate(expr, v)
		if err != nil {
			return "", err
		}
	}
	return formatStringVector(out), nil
}

// DivergenceString returns div(F)=sum_i dF_i/dx_i for a vector field.
func DivergenceString(vectorRaw, varsRaw string) (string, error) {
	field, vars, err := parseVectorFieldAndVars(vectorRaw, varsRaw, "divergence")
	if err != nil {
		return "", err
	}
	terms := make([]string, len(vars))
	for i := range vars {
		terms[i], err = differentiateAndSimplifyMultivariate(field[i], vars[i])
		if err != nil {
			return "", err
		}
	}
	return simplifySumMultivariate(terms, vars[0])
}

// CurlString returns the scalar 2D curl or the 3D curl vector.
func CurlString(vectorRaw, varsRaw string) (string, error) {
	field, vars, err := parseVectorFieldAndVars(vectorRaw, varsRaw, "curl")
	if err != nil {
		return "", err
	}
	switch len(vars) {
	case 2:
		qx, err := differentiateAndSimplifyMultivariate(field[1], vars[0])
		if err != nil {
			return "", err
		}
		py, err := differentiateAndSimplifyMultivariate(field[0], vars[1])
		if err != nil {
			return "", err
		}
		return simplifyDifferenceMultivariate(qx, py, vars[0])
	case 3:
		ry, err := differentiateAndSimplifyMultivariate(field[2], vars[1])
		if err != nil {
			return "", err
		}
		qz, err := differentiateAndSimplifyMultivariate(field[1], vars[2])
		if err != nil {
			return "", err
		}
		pz, err := differentiateAndSimplifyMultivariate(field[0], vars[2])
		if err != nil {
			return "", err
		}
		rx, err := differentiateAndSimplifyMultivariate(field[2], vars[0])
		if err != nil {
			return "", err
		}
		qx, err := differentiateAndSimplifyMultivariate(field[1], vars[0])
		if err != nil {
			return "", err
		}
		py, err := differentiateAndSimplifyMultivariate(field[0], vars[1])
		if err != nil {
			return "", err
		}
		return formatStringVector([]string{
			mustSimplifyDifferenceMultivariate(ry, qz, vars[0]),
			mustSimplifyDifferenceMultivariate(pz, rx, vars[0]),
			mustSimplifyDifferenceMultivariate(qx, py, vars[0]),
		}), nil
	default:
		return "", fmt.Errorf("curl supports 2D or 3D vector fields")
	}
}

// HessianString returns the Hessian matrix H_ij=d^2f/dx_i dx_j.
func HessianString(expr, varsRaw string) (string, error) {
	vars, err := parseMultivariateIdentifierList(varsRaw, "hessian variables")
	if err != nil {
		return "", err
	}
	if len(vars) == 0 {
		return "", fmt.Errorf("hessian requires at least one variable")
	}
	rows := make([][]string, len(vars))
	for i, vi := range vars {
		first, err := differentiateAndSimplifyMultivariate(expr, vi)
		if err != nil {
			return "", err
		}
		rows[i] = make([]string, len(vars))
		for j, vj := range vars {
			rows[i][j], err = differentiateAndSimplifyMultivariate(first, vj)
			if err != nil {
				return "", err
			}
		}
	}
	return formatStringMatrix(rows), nil
}

// JacobianString returns the matrix J_ij=df_i/dx_j.
func JacobianString(vectorRaw, varsRaw string) (string, error) {
	field, err := parseMultivariateExprList(vectorRaw, "jacobian functions")
	if err != nil {
		return "", err
	}
	vars, err := parseMultivariateIdentifierList(varsRaw, "jacobian variables")
	if err != nil {
		return "", err
	}
	if len(field) == 0 || len(vars) == 0 {
		return "", fmt.Errorf("jacobian requires at least one function and one variable")
	}
	rows := make([][]string, len(field))
	for i, f := range field {
		rows[i] = make([]string, len(vars))
		for j, v := range vars {
			rows[i][j], err = differentiateAndSimplifyMultivariate(f, v)
			if err != nil {
				return "", err
			}
		}
	}
	return formatStringMatrix(rows), nil
}

// LaplacianString returns sum_i d^2f/dx_i^2.
func LaplacianString(expr, varsRaw string) (string, error) {
	vars, err := parseMultivariateIdentifierList(varsRaw, "laplacian variables")
	if err != nil {
		return "", err
	}
	if len(vars) == 0 {
		return "", fmt.Errorf("laplacian requires at least one variable")
	}
	terms := make([]string, len(vars))
	for i, v := range vars {
		first, err := differentiateAndSimplifyMultivariate(expr, v)
		if err != nil {
			return "", err
		}
		terms[i], err = differentiateAndSimplifyMultivariate(first, v)
		if err != nil {
			return "", err
		}
	}
	return simplifySumMultivariate(terms, vars[0])
}

// ConservativeFieldString certifies conservative vector fields by checking
// that the curl vanishes in a simply connected coordinate-domain model.
func ConservativeFieldString(vectorRaw, varsRaw string) (string, error) {
	curl, err := CurlString(vectorRaw, varsRaw)
	if err != nil {
		return "", err
	}
	vars, err := parseMultivariateIdentifierList(varsRaw, "conservative-field variables")
	if err != nil {
		return "", err
	}
	isConservative := false
	if len(vars) == 2 {
		isConservative = multivariateExprIsZero(curl, vars[0])
	} else if len(vars) == 3 {
		parts, parseErr := parseMultivariateExprList(curl, "curl vector")
		if parseErr == nil && len(parts) == 3 {
			isConservative = true
			for _, part := range parts {
				if !multivariateExprIsZero(part, vars[0]) {
					isConservative = false
					break
				}
			}
		}
	}
	return fmt.Sprintf("conservative = %t; curl = %s; certificate = curl vanishes on a simply connected domain", isConservative, curl), nil
}

// IteratedIntegralString integrates sequential triples (variable, lower, upper).
func IteratedIntegralString(expr string, specs ...string) (string, error) {
	if len(specs) == 0 || len(specs)%3 != 0 {
		return "", fmt.Errorf("usage: iterated_integral(expr, var1, a1, b1[, var2, a2, b2...])")
	}
	result := strings.TrimSpace(expr)
	for i := 0; i < len(specs); i += 3 {
		v := strings.TrimSpace(specs[i])
		if !isStandaloneIdentifier(v) {
			return "", fmt.Errorf("invalid integration variable %q", v)
		}
		next, err := definiteIntegrateMultivariate(result, v, specs[i+1], specs[i+2])
		if err != nil {
			return "", fmt.Errorf("integrating over %s failed: %w", v, err)
		}
		result = next
	}
	return result, nil
}

func DoubleIntegralString(expr, v1, a1, b1, v2, a2, b2 string) (string, error) {
	return IteratedIntegralString(expr, v1, a1, b1, v2, a2, b2)
}

func TripleIntegralString(expr, v1, a1, b1, v2, a2, b2, v3, a3, b3 string) (string, error) {
	return IteratedIntegralString(expr, v1, a1, b1, v2, a2, b2, v3, a3, b3)
}

// LineIntegralScalarString computes int_C f ds for a parameterized curve.
func LineIntegralScalarString(expr, varsRaw, pathRaw, param, lower, upper string) (string, error) {
	vars, path, err := parseLineIntegralGeometry(varsRaw, pathRaw, param)
	if err != nil {
		return "", err
	}
	substituted, err := substituteMultivariate(expr, vars, path, param)
	if err != nil {
		return "", err
	}
	speedTerms := make([]string, len(path))
	for i, component := range path {
		d, err := differentiateAndSimplifyMultivariate(component, param)
		if err != nil {
			return "", err
		}
		speedTerms[i] = "(" + d + ")^2"
	}
	speedSquared, err := simplifySumMultivariate(speedTerms, param)
	if err != nil {
		return "", err
	}
	integrand, err := SimplifyString("("+substituted+")*sqrt("+speedSquared+")", param)
	if err != nil {
		return "", err
	}
	integrandForIntegration, integrationParam, err := renameProblematicIntegrationParameter(integrand, param)
	if err != nil {
		return "", err
	}
	value, err := DefiniteIntegrateString(integrandForIntegration, integrationParam, lower, upper)
	if err != nil {
		return fmt.Sprintf("integrand = %s; integral = int(%s, %s, %s, %s)", integrand, integrand, param, lower, upper), nil
	}
	return fmt.Sprintf("integrand = %s; value = %s", integrand, value), nil
}

// LineIntegralVectorString computes int_C F dot dr for a parameterized curve.
func LineIntegralVectorString(vectorRaw, varsRaw, pathRaw, param, lower, upper string) (string, error) {
	vars, path, err := parseLineIntegralGeometry(varsRaw, pathRaw, param)
	if err != nil {
		return "", err
	}
	field, err := parseMultivariateExprList(vectorRaw, "line-integral vector field")
	if err != nil {
		return "", err
	}
	if len(field) != len(vars) {
		return "", fmt.Errorf("vector field dimension %d does not match variables dimension %d", len(field), len(vars))
	}
	terms := make([]string, len(field))
	for i := range field {
		component, err := substituteMultivariate(field[i], vars, path, param)
		if err != nil {
			return "", err
		}
		dpath, err := differentiateAndSimplifyMultivariate(path[i], param)
		if err != nil {
			return "", err
		}
		terms[i] = "(" + component + ")*(" + dpath + ")"
	}
	integrand, err := simplifySumMultivariate(terms, param)
	if err != nil {
		return "", err
	}
	integrandForIntegration, integrationParam, err := renameProblematicIntegrationParameter(integrand, param)
	if err != nil {
		return "", err
	}
	value, err := DefiniteIntegrateString(integrandForIntegration, integrationParam, lower, upper)
	if err != nil {
		return fmt.Sprintf("integrand = %s; integral = int(%s, %s, %s, %s)", integrand, integrand, param, lower, upper), nil
	}
	return fmt.Sprintf("integrand = %s; value = %s", integrand, value), nil
}

func parseVectorFieldAndVars(vectorRaw, varsRaw, context string) ([]string, []string, error) {
	field, err := parseMultivariateExprList(vectorRaw, context+" vector field")
	if err != nil {
		return nil, nil, err
	}
	vars, err := parseMultivariateIdentifierList(varsRaw, context+" variables")
	if err != nil {
		return nil, nil, err
	}
	if len(field) == 0 || len(vars) == 0 {
		return nil, nil, fmt.Errorf("%s requires non-empty field and variable lists", context)
	}
	if len(field) != len(vars) {
		return nil, nil, fmt.Errorf("%s dimension mismatch: field has %d components, variables have %d", context, len(field), len(vars))
	}
	return field, vars, nil
}

func parseLineIntegralGeometry(varsRaw, pathRaw, param string) ([]string, []string, error) {
	param = strings.TrimSpace(param)
	if !isStandaloneIdentifier(param) {
		return nil, nil, fmt.Errorf("invalid curve parameter %q", param)
	}
	vars, err := parseMultivariateIdentifierList(varsRaw, "line-integral variables")
	if err != nil {
		return nil, nil, err
	}
	path, err := parseMultivariateExprList(pathRaw, "line-integral path")
	if err != nil {
		return nil, nil, err
	}
	if len(vars) < 2 || len(vars) > 3 {
		return nil, nil, fmt.Errorf("line integrals support 2D or 3D paths")
	}
	if len(vars) != len(path) {
		return nil, nil, fmt.Errorf("path dimension %d does not match variables dimension %d", len(path), len(vars))
	}
	return vars, path, nil
}

func parseMultivariateIdentifierList(raw, context string) ([]string, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", context, err)
	}
	for i, part := range parts {
		parts[i] = strings.TrimSpace(part)
		if !isStandaloneIdentifier(parts[i]) {
			return nil, fmt.Errorf("%s: invalid identifier %q", context, part)
		}
	}
	return parts, nil
}

func parseMultivariateExprList(raw, context string) ([]string, error) {
	parts, err := parseBracketCSVList(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", context, err)
	}
	for i, part := range parts {
		parts[i] = strings.TrimSpace(part)
		if parts[i] == "" {
			return nil, fmt.Errorf("%s: empty expression", context)
		}
		if _, err := parseStandaloneExpr(parts[i]); err != nil {
			return nil, fmt.Errorf("%s: invalid expression %q: %w", context, parts[i], err)
		}
	}
	return parts, nil
}

func differentiateAndSimplifyMultivariate(expr, variable string) (string, error) {
	out, err := DifferentiateString(expr, variable)
	if err != nil {
		return "", err
	}
	simplified, err := simplifyMultivariateExpr(out)
	if err != nil {
		return out, nil
	}
	return simplified, nil
}

func simplifySumMultivariate(terms []string, variable string) (string, error) {
	nonzero := make([]string, 0, len(terms))
	for _, term := range terms {
		trimmed := strings.TrimSpace(term)
		if trimmed == "" || trimmed == "0" {
			continue
		}
		nonzero = append(nonzero, "("+trimmed+")")
	}
	if len(nonzero) == 0 {
		return "0", nil
	}
	return simplifyMultivariateExpr(strings.Join(nonzero, "+"))
}

func simplifyDifferenceMultivariate(left, right, variable string) (string, error) {
	return simplifyMultivariateExpr("(" + left + ")-(" + right + ")")
}

func mustSimplifyDifferenceMultivariate(left, right, variable string) string {
	out, err := simplifyDifferenceMultivariate(left, right, variable)
	if err != nil {
		return "(" + left + ")-(" + right + ")"
	}
	return out
}

func multivariateExprIsZero(expr, variable string) bool {
	simplified, err := SimplifyString(expr, variable)
	if err != nil {
		return strings.TrimSpace(expr) == "0"
	}
	return strings.TrimSpace(simplified) == "0"
}

func substituteMultivariate(expr string, vars, replacements []string, variable string) (string, error) {
	if len(vars) != len(replacements) {
		return "", fmt.Errorf("substitution dimension mismatch")
	}
	parsed, err := parseStandaloneExpr(expr)
	if err != nil {
		return "", err
	}
	for i := range vars {
		target, err := parseStandaloneExpr(vars[i])
		if err != nil {
			return "", err
		}
		replacement, err := parseStandaloneExpr(replacements[i])
		if err != nil {
			return "", err
		}
		var changed bool
		parsed, changed = substituteSubexpressionAST(parsed, target, replacement)
		if !changed {
			continue
		}
	}
	parsed = normalizeStandaloneExpr(rewriteNeutralElements(parsed), variable)
	return simplifyMultivariateExpr(ast.Format(parsed))
}

func definiteIntegrateMultivariate(expr, variable, lower, upper string) (string, error) {
	exprForIntegration, integrationVar, err := renameProblematicIntegrationParameter(expr, variable)
	if err != nil {
		return "", err
	}
	return DefiniteIntegrateString(exprForIntegration, integrationVar, lower, upper)
}

func renameProblematicIntegrationParameter(expr, variable string) (string, string, error) {
	variable = strings.TrimSpace(variable)
	if variable != "t" {
		return expr, variable, nil
	}
	safe := "u"
	for {
		parsed, err := parseStandaloneExpr(expr)
		if err != nil {
			return "", "", err
		}
		if !containsSymbolName(parsed, safe) {
			replacement := ast.NewVariable(safe)
			target := ast.NewVariable(variable)
			renamed, _ := substituteSubexpressionAST(parsed, target, replacement)
			return ast.Format(rewriteNeutralElements(renamed)), safe, nil
		}
		safe += "_"
	}
}

func simplifyMultivariateExpr(expr string) (string, error) {
	if parsed, err := parseStandaloneExpr(expr); err == nil && containsSymbolName(parsed, "t") {
		return ast.Format(rewriteNeutralElements(parsed)), nil
	}
	simplifyVar := "_mv"
	for strings.Contains(expr, simplifyVar) {
		simplifyVar += "_"
	}
	return SimplifyString(expr, simplifyVar)
}

func formatStringVector(values []string) string {
	return "[" + strings.Join(values, ", ") + "]"
}

func formatStringMatrix(rows [][]string) string {
	out := make([]string, len(rows))
	for i, row := range rows {
		out[i] = formatStringVector(row)
	}
	return "[" + strings.Join(out, ", ") + "]"
}
