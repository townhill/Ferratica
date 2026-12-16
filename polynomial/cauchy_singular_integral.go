package polynomial

import (
	"ferratica/ast"
	"fmt"
	"math/big"
	"strings"
)

// CauchyPrincipalValueString reports the Dettman/Theorem 3.5.4 boundary
// identities for the Cauchy principal-value operator on a smooth contour.
//
// Usage:
//
//	cauchy_principal_value(f, z0[, zeta])
//
// The boundary data f is supplied as an expression in z0. The returned formulas
// use the formal operator pv_cauchy(density, zeta, z0) for the principal-value
// contour integral of density(zeta)/(zeta-z0).
func CauchyPrincipalValueString(boundaryExpr, boundaryVar string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(boundaryExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar, err := parseCauchyAuxVar(extras, 0, 1, "zeta", spec.boundaryAST, spec.boundaryVar)
	if err != nil {
		return "", err
	}
	densityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)
	pvText := cauchyPVText(densityText, integrVar, spec.boundaryVar)
	boundaryText := spec.boundaryText

	lines := []string{
		"boundary_data = " + boundaryText,
		"density(" + integrVar + ") = " + densityText,
		"principal_value = " + pvText,
		"half_trace_identity = (1/(2*pi*i))*" + pvText + " = F(" + spec.boundaryVar + "^-) - (1/2)*(" + boundaryText + ") = F(" + spec.boundaryVar + "^+) + (1/2)*(" + boundaryText + ")",
		"full_trace_identity = (1/(pi*i))*" + pvText + " = G(" + spec.boundaryVar + "^-) - (" + boundaryText + ") = G(" + spec.boundaryVar + "^+) + (" + boundaryText + ")",
	}
	return strings.Join(lines, "\n"), nil
}

// CauchyJumpString builds the standard jump-problem solution from Example 6.8.1.
//
// Usage:
//
//	cauchy_jump(f, z0[, zeta[, z]])
//
// The boundary data f is supplied as an expression in z0. The output returns
// the Cauchy transform F(z), its inside/outside traces, and the jump
// F(z0^-)-F(z0^+)=f(z0).
func CauchyJumpString(boundaryExpr, boundaryVar string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(boundaryExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar, analyticVar, err := parseCauchyJumpVars(spec.boundaryAST, spec.boundaryVar, extras...)
	if err != nil {
		return "", err
	}
	densityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)
	pvText := cauchyHalfPVText(densityText, integrVar, spec.boundaryVar)
	boundaryText := spec.boundaryText

	lines := []string{
		"boundary_data = " + boundaryText,
		"cauchy_transform(" + analyticVar + ") = (1/(2*pi*i))*" + cauchyContourText(densityText, integrVar, analyticVar),
		"boundary_principal_value = " + pvText,
		"inside_trace = (1/2)*(" + boundaryText + ") + " + pvText,
		"outside_trace = (-1/2)*(" + boundaryText + ") + " + pvText,
		"jump = " + boundaryText,
	}
	return strings.Join(lines, "\n"), nil
}

// CauchySingularSolveString solves the symmetric singular integral equation
// (1/(pi i))PV int_C+ f(zeta)/(zeta-z0) dzeta = g(z0).
//
// Usage:
//
//	cauchy_singular_solve(g, z0[, zeta])
func CauchySingularSolveString(gExpr, boundaryVar string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(gExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar, err := parseCauchyAuxVar(extras, 0, 1, "zeta", spec.boundaryAST, spec.boundaryVar)
	if err != nil {
		return "", err
	}
	gDensityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)
	solutionText := cauchyFullPVText(gDensityText, integrVar, spec.boundaryVar)

	lines := []string{
		"equation = (1/(pi*i))*" + cauchyPVText("f("+integrVar+")", integrVar, spec.boundaryVar) + " = " + spec.boundaryText,
		"solution = " + solutionText,
		"symmetry = applying the same principal-value operator to g recovers f",
	}
	return strings.Join(lines, "\n"), nil
}

// PoincareBertrandString reports the Example 6.8.2 / Poincare-Bertrand
// composition identity h(z0)=f(z0)/4.
//
// Usage:
//
//	poincare_bertrand(f, z0[, zeta[, tau]])
func PoincareBertrandString(boundaryExpr, boundaryVar string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(boundaryExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar, tauVar, err := parsePoincareBertrandVars(spec.boundaryAST, spec.boundaryVar, extras...)
	if err != nil {
		return "", err
	}
	fDensityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)

	lines := []string{
		"g(" + tauVar + ") = (1/(2*pi*i))*" + cauchyPVText(fDensityText, integrVar, tauVar),
		"h(" + spec.boundaryVar + ") = (1/(2*pi*i))*" + cauchyPVText("g("+tauVar+")", tauVar, spec.boundaryVar),
		"composition = (1/4)*(" + spec.boundaryText + ")",
		"nested_identity = (1/((2*pi*i)^2))*pb_cauchy(" + fDensityText + ", " + integrVar + ", " + tauVar + ", " + spec.boundaryVar + ") = (1/4)*(" + spec.boundaryText + ")",
	}
	return strings.Join(lines, "\n"), nil
}

// CauchyLinearSolveString solves Dettman's linear Cauchy singular integral
// equation g(z)=a f(z) + (b/(pi i)) PV int_C+ f(z0)/(z0-z) dz0.
//
// Usage:
//
//	cauchy_linear_solve(g, a, b, z[, z0])
func CauchyLinearSolveString(gExpr, aExpr, bExpr, variable string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(gExpr, variable)
	if err != nil {
		return "", err
	}
	integrVar, err := parseCauchyAuxVar(extras, 0, 1, "z0", spec.boundaryAST, spec.boundaryVar)
	if err != nil {
		return "", err
	}
	if integrVar == spec.boundaryVar {
		integrVar = cauchyChooseAuxVar(spec.boundaryAST, "tau", spec.boundaryVar)
	}

	aAST, err := parseCauchyConstantExpr(aExpr, "a", spec.boundaryVar, integrVar)
	if err != nil {
		return "", err
	}
	bAST, err := parseCauchyConstantExpr(bExpr, "b", spec.boundaryVar, integrVar)
	if err != nil {
		return "", err
	}

	deltaAST := ast.NewSub(
		ast.NewPower(cloneExprAST(bAST), ast.NewNumberLiteral(bigTwoRat())),
		ast.NewPower(cloneExprAST(aAST), ast.NewNumberLiteral(bigTwoRat())),
	)
	deltaText := cauchyFormatExpr(deltaAST, spec.boundaryVar)
	aText := cauchyFormatExpr(aAST, spec.boundaryVar)
	bText := cauchyFormatExpr(bAST, spec.boundaryVar)
	gText := spec.boundaryText
	gDensityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)

	lines := []string{
		"equation = " + gText + " = (" + aText + ")*f(" + spec.boundaryVar + ") + (" + bText + "/(pi*i))*" + cauchyPVText("f("+integrVar+")", integrVar, spec.boundaryVar),
		"nonsingularity_condition = " + deltaText + " != 0",
		"solution = (" + aText + "/(" + deltaText + "))*(" + gText + ") - (" + bText + "/(pi*i*(" + deltaText + ")))*" + cauchyPVText(gDensityText, integrVar, spec.boundaryVar),
	}
	return strings.Join(lines, "\n"), nil
}

// DoubleLayerJumpString reports the jump theorem for the double-layer
// potential from Dettman Theorem 6.7.1.
//
// Usage:
//
//	double_layer_jump(omega, z0)
func DoubleLayerJumpString(boundaryExpr, boundaryVar string) (string, error) {
	spec, err := parseCauchyBoundarySpec(boundaryExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar := cauchyChooseAuxVar(spec.boundaryAST, "zeta", spec.boundaryVar)
	densityText := cauchySubstituteText(spec.boundaryAST, spec.boundaryVar, integrVar, integrVar)
	pvText := doubleLayerPVText(densityText, integrVar, spec.boundaryVar)

	lines := []string{
		"density = " + spec.boundaryText,
		"boundary_principal_value = " + pvText,
		"trace_identity = " + pvText + " = Phi(" + spec.boundaryVar + "^-) - pi*(" + spec.boundaryText + ") = Phi(" + spec.boundaryVar + "^+) + pi*(" + spec.boundaryText + ")",
		"inside_limit = " + pvText + " + pi*(" + spec.boundaryText + ")",
		"outside_limit = " + pvText + " - pi*(" + spec.boundaryText + ")",
		"jump = 2*pi*(" + spec.boundaryText + ")",
	}
	return strings.Join(lines, "\n"), nil
}

// DoubleLayerDirichletString reports the Fredholm second-kind reduction of the
// Dirichlet problem from Dettman Example 6.8.3 / lines 7998-8042.
//
// Usage:
//
//	double_layer_dirichlet(g, z0[, zeta])
func DoubleLayerDirichletString(gExpr, boundaryVar string, extras ...string) (string, error) {
	spec, err := parseCauchyBoundarySpec(gExpr, boundaryVar)
	if err != nil {
		return "", err
	}
	integrVar, err := parseCauchyAuxVar(extras, 0, 1, "zeta", spec.boundaryAST, spec.boundaryVar)
	if err != nil {
		return "", err
	}
	lines := []string{
		"boundary_data = " + spec.boundaryText,
		"kernel = K(" + integrVar + ", " + spec.boundaryVar + ") = d_n(log(abs(" + integrVar + " - " + spec.boundaryVar + "))) = -cos(theta)/abs(" + integrVar + " - " + spec.boundaryVar + ")",
		"fredholm_equation = f(" + spec.boundaryVar + ") = 2*(" + spec.boundaryText + ") + (1/pi)*" + doubleLayerContourText("f("+integrVar+")", integrVar, spec.boundaryVar),
		"uniqueness_principle = if the homogeneous Fredholm equation has only f = 0, then the nonhomogeneous Dirichlet problem has a unique solution",
	}
	return strings.Join(lines, "\n"), nil
}

type cauchyBoundarySpec struct {
	boundaryAST  ast.Expr
	boundaryVar  string
	boundaryText string
}

func parseCauchyBoundarySpec(boundaryExpr, boundaryVar string) (*cauchyBoundarySpec, error) {
	boundaryVar = normalizeStandaloneVariable(boundaryVar, "z0")
	boundaryAST, err := parseStandaloneExpr(boundaryExpr)
	if err != nil {
		return nil, err
	}
	boundaryAST = normalizeStandaloneExpr(boundaryAST, boundaryVar)
	return &cauchyBoundarySpec{
		boundaryAST:  boundaryAST,
		boundaryVar:  boundaryVar,
		boundaryText: cauchyFormatExpr(boundaryAST, boundaryVar),
	}, nil
}

func parseCauchyAuxVar(extras []string, minExtras, maxExtras int, fallback string, expr ast.Expr, forbidden ...string) (string, error) {
	if len(extras) < minExtras || len(extras) > maxExtras {
		return "", fmt.Errorf("invalid optional variable list")
	}
	if len(extras) == 0 {
		return cauchyChooseAuxVar(expr, fallback, forbidden...), nil
	}
	name := normalizeStandaloneVariable(extras[0], fallback)
	for _, blocked := range forbidden {
		if name == blocked {
			return "", fmt.Errorf("auxiliary variable %q must be distinct from %q", name, blocked)
		}
	}
	return name, nil
}

func parseCauchyJumpVars(expr ast.Expr, boundaryVar string, extras ...string) (string, string, error) {
	if len(extras) > 2 {
		return "", "", fmt.Errorf("cauchy_jump usage: cauchy_jump(f, z0[, zeta[, z]])")
	}
	integrVar := cauchyChooseAuxVar(expr, "zeta", boundaryVar)
	if len(extras) >= 1 {
		integrVar = normalizeStandaloneVariable(extras[0], "zeta")
		if integrVar == boundaryVar {
			return "", "", fmt.Errorf("integration variable must be distinct from %s", boundaryVar)
		}
	}
	analyticVar := cauchyChooseAuxVar(expr, "z", boundaryVar, integrVar)
	if len(extras) == 2 {
		analyticVar = normalizeStandaloneVariable(extras[1], "z")
		if analyticVar == boundaryVar || analyticVar == integrVar {
			return "", "", fmt.Errorf("analytic variable must be distinct from %s and %s", boundaryVar, integrVar)
		}
	}
	return integrVar, analyticVar, nil
}

func parsePoincareBertrandVars(expr ast.Expr, boundaryVar string, extras ...string) (string, string, error) {
	if len(extras) > 2 {
		return "", "", fmt.Errorf("poincare_bertrand usage: poincare_bertrand(f, z0[, zeta[, tau]])")
	}
	integrVar := cauchyChooseAuxVar(expr, "zeta", boundaryVar)
	if len(extras) >= 1 {
		integrVar = normalizeStandaloneVariable(extras[0], "zeta")
		if integrVar == boundaryVar {
			return "", "", fmt.Errorf("first integration variable must be distinct from %s", boundaryVar)
		}
	}
	tauVar := cauchyChooseAuxVar(expr, "tau", boundaryVar, integrVar)
	if len(extras) == 2 {
		tauVar = normalizeStandaloneVariable(extras[1], "tau")
		if tauVar == boundaryVar || tauVar == integrVar {
			return "", "", fmt.Errorf("second integration variable must be distinct from %s and %s", boundaryVar, integrVar)
		}
	}
	return integrVar, tauVar, nil
}

func parseCauchyConstantExpr(raw, label string, forbidden ...string) (ast.Expr, error) {
	if len(forbidden) == 0 {
		forbidden = []string{"z"}
	}
	baseVar := forbidden[0]
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return nil, err
	}
	parsed = normalizeStandaloneExpr(parsed, baseVar)
	for _, variable := range forbidden {
		if containsVariable(parsed, variable) {
			return nil, fmt.Errorf("%s must be constant with respect to %s", label, variable)
		}
	}
	return parsed, nil
}

func cauchyChooseAuxVar(expr ast.Expr, base string, forbidden ...string) string {
	used := map[string]struct{}{}
	for _, name := range forbidden {
		used[name] = struct{}{}
	}
	candidate := normalizeStandaloneVariable(base, "u")
	if _, blocked := used[candidate]; !blocked && !containsVariable(expr, candidate) {
		return candidate
	}
	for i := 1; ; i++ {
		candidate = fmt.Sprintf("%s%d", normalizeStandaloneVariable(base, "u"), i)
		if _, blocked := used[candidate]; blocked || containsVariable(expr, candidate) {
			continue
		}
		return candidate
	}
}

func cauchySubstituteText(expr ast.Expr, from, to, simplifyVar string) string {
	substituted := substituteSymbolAST(cloneExprAST(expr), from, ast.NewVariable(to))
	return cauchyFormatExpr(substituted, simplifyVar)
}

func cauchyFormatExpr(expr ast.Expr, variable string) string {
	return simplifyStandaloneFormattedExpr(expr, variable)
}

func cauchyPVText(densityText, integrationVar, pointText string) string {
	return "pv_cauchy(" + densityText + ", " + integrationVar + ", " + pointText + ")"
}

func cauchyContourText(densityText, integrationVar, pointText string) string {
	return "cauchy_contour(" + densityText + ", " + integrationVar + ", " + pointText + ")"
}

func cauchyHalfPVText(densityText, integrationVar, pointText string) string {
	return "(1/(2*pi*i))*" + cauchyPVText(densityText, integrationVar, pointText)
}

func cauchyFullPVText(densityText, integrationVar, pointText string) string {
	return "(1/(pi*i))*" + cauchyPVText(densityText, integrationVar, pointText)
}

func doubleLayerPVText(densityText, integrationVar, pointText string) string {
	return "double_layer_pv(" + densityText + ", " + integrationVar + ", " + pointText + ")"
}

func doubleLayerContourText(densityText, integrationVar, pointText string) string {
	return "double_layer_contour(" + densityText + ", " + integrationVar + ", " + pointText + ")"
}

func bigTwoRat() *big.Rat {
	return big.NewRat(2, 1)
}
