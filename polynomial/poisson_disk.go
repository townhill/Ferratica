package polynomial

import (
	"fmt"
	"strings"
)

// PoissonKernelDiskString returns the exact Poisson kernel for the disk |z| < R
// in Dettman's polar normalization.
func PoissonKernelDiskString(radiusExpr, radialExpr, thetaExpr, phiVar string) (string, error) {
	radius, radial, theta, phi, err := normalizePoissonDiskInputs(radiusExpr, radialExpr, thetaExpr, phiVar)
	if err != nil {
		return "", err
	}
	return poissonDiskKernelFormula(radius, radial, theta, phi), nil
}

// PoissonIntegralString returns Dettman's Poisson integral formula for the
// Dirichlet problem on a disk of radius R.
func PoissonIntegralString(boundaryExpr, radiusExpr, radialExpr, thetaExpr, phiVar string) (string, error) {
	boundary := strings.TrimSpace(boundaryExpr)
	if boundary == "" {
		return "", fmt.Errorf("Poisson integral boundary data must not be empty")
	}
	radius, radial, theta, phi, err := normalizePoissonDiskInputs(radiusExpr, radialExpr, thetaExpr, phiVar)
	if err != nil {
		return "", err
	}
	kernel := poissonDiskKernelFormula(radius, radial, theta, phi)
	integrand := "((" + poissonDiskNumerator(radius, radial) + ")*(" + boundary + "))/" + poissonDiskDenominator(radius, radial, theta, phi)
	solution := "u(" + radial + ", " + theta + ") = (1/(2*pi))*integral_0^(2*pi) " + integrand + " d_" + phi
	fields := []string{
		"status = symbolic_poisson_solution",
		"source = Dettman Theorem 6.2.2 and Corollary 6.2.1",
		"domain = disk |z| < " + radius,
		"assumptions = " + radius + " > 0; 0 <= " + radial + " < " + radius + "; boundary data piecewise continuous and periodic",
		"kernel = " + kernel,
		"solution = " + solution,
		"boundary_limit = lim_{" + radial + " -> " + radius + "-} u(" + radial + ", " + theta + ") = " + boundarySubstitutePhi(boundary, phi, theta) + " at continuity points",
		"normalization = (1/(2*pi))*integral_0^(2*pi) " + kernel + " d_" + phi + " = 1",
	}
	if !containsSymbolToken(boundary, phi) {
		fields = append(fields, "constant_boundary_solution = "+boundary)
	}
	return formatBlumFields(fields...), nil
}

// DirichletDiskSolveString wraps the Poisson formula with uniqueness metadata.
func DirichletDiskSolveString(boundaryExpr, radiusExpr, radialExpr, thetaExpr, phiVar string) (string, error) {
	res, err := PoissonIntegralString(boundaryExpr, radiusExpr, radialExpr, thetaExpr, phiVar)
	if err != nil {
		return "", err
	}
	trimmed := strings.TrimSuffix(strings.TrimPrefix(res, "{"), "}")
	return formatBlumFields(
		"problem = disk_dirichlet",
		"uniqueness = Dettman Theorem 6.2.1",
		trimmed,
	), nil
}

// ConformalDirichletDiskString records Dettman's reduction of a simply
// connected Dirichlet problem to the unit disk by a conformal map.
func ConformalDirichletDiskString(mapExpr, boundaryExpr, rhoExpr, tauExpr, phiVar string) (string, error) {
	mapText := strings.TrimSpace(mapExpr)
	boundary := strings.TrimSpace(boundaryExpr)
	rho := strings.TrimSpace(rhoExpr)
	tau := strings.TrimSpace(tauExpr)
	phi := strings.TrimSpace(phiVar)
	if mapText == "" {
		return "", fmt.Errorf("conformal Dirichlet map must not be empty")
	}
	if boundary == "" {
		return "", fmt.Errorf("conformal Dirichlet boundary data must not be empty")
	}
	if rho == "" || tau == "" || phi == "" {
		return "", fmt.Errorf("usage: dirichlet_conformal_disk(f(z), g(phi), rho, tau, phi)")
	}
	kernel := poissonUnitDiskKernelFormula(rho, tau, phi)
	solution := "U(" + rho + ", " + tau + ") = (1/(2*pi))*integral_0^(2*pi) ((" + boundary + ")*(" + kernel + ")) d_" + phi
	return formatBlumFields(
		"status = conformal_dirichlet_reduction",
		"source = Dettman Theorem 6.2.3",
		"conformal_map = zeta = "+mapText,
		"conditions = map is analytic and one-to-one from D union boundary onto |zeta| <= 1",
		"unit_disk_kernel = "+kernel,
		"unit_disk_solution = "+solution,
		"original_solution = u(z) = U(abs("+mapText+"), arg("+mapText+"))",
	), nil
}

// GreensFunctionDiskString returns the Dirichlet Green function for a disk.
func GreensFunctionDiskString(radiusExpr, zExpr, z0Expr string) (string, error) {
	radius := strings.TrimSpace(radiusExpr)
	z := strings.TrimSpace(zExpr)
	z0 := strings.TrimSpace(z0Expr)
	if radius == "" || z == "" || z0 == "" {
		return "", fmt.Errorf("usage: greens_function_disk(R, z, z0)")
	}
	mapFormula := diskAutomorphismToOrigin(radius, z, z0)
	green := "-(1/(2*pi))*log(abs(" + mapFormula + "))"
	fields := []string{
		"status = symbolic_green_function",
		"source = Dettman Theorem 6.3.5",
		"domain = disk |z| < " + radius,
		"map_to_unit_disk = f(" + z + ") = " + mapFormula,
		"green = G(" + z + ", " + z0 + ") = " + green,
		"singularity = G = -(1/(2*pi))*log(abs(" + z + " - " + z0 + ")) + harmonic_part near " + z0,
		"boundary_condition = G = 0 on |" + z + "| = " + radius,
		"symmetry = G(" + z + ", " + z0 + ") = G(" + z0 + ", " + z + ")",
	}
	if strings.TrimSpace(radius) == "1" {
		fields = append(fields, "unit_disk_green = G("+z+", "+z0+") = -(1/(2*pi))*log(abs(("+z+" - "+z0+")/(1 - conjugate("+z0+")*"+z+")))")
	}
	return formatBlumFields(fields...), nil
}

// DirichletSemidiskExampleString returns the explicit Dettman Example 6.2.1
// conformal reduction and Poisson integral.
func DirichletSemidiskExampleString() (string, error) {
	mapFormula := "(2*i*z + z^2 + 1)/(2*i*z - z^2 - 1)"
	inverse := "i*(zeta - 1 + sqrt(2*(1 + zeta^2)))/(1 + zeta)"
	kernel := "(1 - rho^2)/(1 + rho^2 - 2*rho*cos(phi - tau))"
	solution := "U(rho, tau) = (1/(2*pi))*integral_{-pi/2}^{pi/2} " + kernel + " d_phi"
	sample := "u(0, 1/2) = (1/(2*pi))*integral_{-pi/2}^{pi/2} (1 - (1/7)^2)/(1 + (1/7)^2 - (2/7)*cos(phi)) d_phi"
	return formatBlumFields(
		"status = textbook_example",
		"source = Dettman Example 6.2.1",
		"region = {|z| < 1, Im(z) > 0}",
		"boundary_data = u=0 on -1 < x < 1, y=0; u=1 on x^2 + y^2 = 1, y >= 0",
		"map_to_unit_disk = zeta = "+mapFormula,
		"inverse_map = z = "+inverse,
		"unit_disk_boundary = U=1 for |arg(zeta)| <= pi/2; U=0 for pi/2 < arg(zeta) < 3*pi/2",
		"solution = "+solution,
		"sample_point = z = i/2 maps to zeta = 1/7, rho = 1/7, tau = 0",
		"sample_value = "+sample,
	), nil
}

func normalizePoissonDiskInputs(radiusExpr, radialExpr, thetaExpr, phiVar string) (string, string, string, string, error) {
	radius := strings.TrimSpace(radiusExpr)
	radial := strings.TrimSpace(radialExpr)
	theta := strings.TrimSpace(thetaExpr)
	phi := strings.TrimSpace(phiVar)
	if radius == "" || radial == "" || theta == "" || phi == "" {
		return "", "", "", "", fmt.Errorf("usage: poisson_kernel_disk(R, r, theta, phi)")
	}
	return radius, radial, theta, phi, nil
}

func poissonDiskKernelFormula(radius, radial, theta, phi string) string {
	return "(" + poissonDiskNumerator(radius, radial) + ")/" + poissonDiskDenominator(radius, radial, theta, phi)
}

func poissonUnitDiskKernelFormula(radial, theta, phi string) string {
	return "(1 - " + poissonPow2(radial) + ")/(1 + " + poissonPow2(radial) + " - 2*" + poissonAtom(radial) + "*cos(" + poissonAngleDifference(theta, phi) + "))"
}

func poissonDiskNumerator(radius, radial string) string {
	return poissonPow2(radius) + " - " + poissonPow2(radial)
}

func poissonDiskDenominator(radius, radial, theta, phi string) string {
	return "(" + poissonPow2(radius) + " + " + poissonPow2(radial) + " - 2*" + poissonAtom(radius) + "*" + poissonAtom(radial) + "*cos(" + poissonAngleDifference(theta, phi) + "))"
}

func poissonAngleDifference(theta, phi string) string {
	return poissonAtom(theta) + " - " + poissonAtom(phi)
}

func poissonPow2(expr string) string {
	return poissonAtom(expr) + "^2"
}

func poissonAtom(expr string) string {
	trimmed := strings.TrimSpace(expr)
	if trimmed == "" {
		return "?"
	}
	if strings.HasPrefix(trimmed, "(") && strings.HasSuffix(trimmed, ")") {
		return trimmed
	}
	if strings.ContainsAny(trimmed, "+-*/^ ") {
		return "(" + trimmed + ")"
	}
	return trimmed
}

func boundarySubstitutePhi(boundary, phi, theta string) string {
	if phi == theta || !containsSymbolToken(boundary, phi) {
		return boundary
	}
	return replaceSymbolToken(boundary, phi, theta)
}

func containsSymbolToken(expr, symbol string) bool {
	return replaceSymbolToken(expr, symbol, "\x00") != expr
}

func replaceSymbolToken(expr, symbol, replacement string) string {
	if symbol == "" {
		return expr
	}
	var b strings.Builder
	for i := 0; i < len(expr); {
		if strings.HasPrefix(expr[i:], symbol) &&
			(i == 0 || !isPoissonIdentByte(expr[i-1])) &&
			(i+len(symbol) == len(expr) || !isPoissonIdentByte(expr[i+len(symbol)])) {
			b.WriteString(replacement)
			i += len(symbol)
			continue
		}
		b.WriteByte(expr[i])
		i++
	}
	return b.String()
}

func isPoissonIdentByte(ch byte) bool {
	return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch == '_'
}

func diskAutomorphismToOrigin(radius, z, z0 string) string {
	R := poissonAtom(radius)
	zz := poissonAtom(z)
	z0Atom := poissonAtom(z0)
	if strings.TrimSpace(z0) == "0" {
		return zz + "/" + R
	}
	if strings.TrimSpace(radius) == "1" {
		return "(" + zz + " - " + z0Atom + ")/(1 - conjugate(" + z0Atom + ")*" + zz + ")"
	}
	return R + "*(" + zz + " - " + z0Atom + ")/(" + poissonPow2(radius) + " - conjugate(" + z0Atom + ")*" + zz + ")"
}
