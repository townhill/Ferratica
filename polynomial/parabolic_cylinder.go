package polynomial

import (
	"fmt"
	"strings"
)

// ParabolicCylinderDataString returns NIST Chapter 12 metadata for the
// parabolic-cylinder/Webers equation families. It is a symbolic identity
// service: branch-sensitive reductions are reported, not automatically applied.
func ParabolicCylinderDataString(args ...string) (string, error) {
	if len(args) > 3 {
		return "", fmt.Errorf("usage: parabolic_cylinder_data([U|V|D|W|list][, a_or_nu, z])")
	}
	if len(args) == 0 || normalizeParabolicCylinderKey(args[0]) == "" || normalizeParabolicCylinderKey(args[0]) == "list" || normalizeParabolicCylinderKey(args[0]) == "all" {
		return strings.Join([]string{
			"family = parabolic-cylinder functions",
			"entries = ParabolicCylinderU(a,z); ParabolicCylinderV(a,z); ParabolicCylinderD(nu,z); ParabolicCylinderW(a,z)",
			"ode_u_v = w'' - (z^2/4 + a)*w = 0",
			"ode_d = w'' + (nu + 1/2 - z^2/4)*w = 0, with D_nu(z)=ParabolicCylinderU(-1/2-nu,z)",
			"ode_w = w'' + (z^2/4 - a)*w = 0",
			"topics = ode, series, derivative, recurrence, wronskian, connection, relation, asymptotic, source",
			"source = NIST DLMF Chapter 12, Sections 12.2-12.14",
		}, "\n"), nil
	}

	name, err := canonicalParabolicCylinderName(args[0])
	if err != nil {
		return "", err
	}
	param := defaultParabolicCylinderParam(name)
	z := "z"
	if len(args) >= 2 && strings.TrimSpace(args[1]) != "" {
		param = strings.TrimSpace(args[1])
	}
	if len(args) == 3 && strings.TrimSpace(args[2]) != "" {
		z = strings.TrimSpace(args[2])
	}
	entry, ok := specialFunctionRegistryLookup(name)
	if !ok {
		return "", fmt.Errorf("parabolic-cylinder registry entry %q is unavailable", name)
	}
	rendered := formatSpecialFunctionRegistryEntry(entry, "all")
	rendered = strings.ReplaceAll(rendered, "a,z", param+","+z)
	rendered = strings.ReplaceAll(rendered, "nu,z", param+","+z)
	rendered = strings.ReplaceAll(rendered, "(a,z)", "("+param+","+z+")")
	rendered = strings.ReplaceAll(rendered, "(nu,z)", "("+param+","+z+")")
	rendered = strings.ReplaceAll(rendered, "_a_", "_"+param+"_")
	rendered = strings.ReplaceAll(rendered, "_nu_", "_"+param+"_")
	if z != "z" && isSimpleParabolicCylinderSymbol(z) {
		rendered = strings.ReplaceAll(rendered, "z", z)
	}
	return rendered, nil
}

func canonicalParabolicCylinderName(raw string) (string, error) {
	switch normalizeParabolicCylinderKey(raw) {
	case "u", "pcfu", "pcu", "paraboliccylinderu", "paraboliccylinderuaz":
		return "ParabolicCylinderU", nil
	case "v", "pcfv", "pcv", "paraboliccylinderv":
		return "ParabolicCylinderV", nil
	case "d", "pcfd", "pcd", "paraboliccylinderd", "dnu":
		return "ParabolicCylinderD", nil
	case "w", "pcfw", "pcw", "paraboliccylinderw", "weberw":
		return "ParabolicCylinderW", nil
	default:
		return "", fmt.Errorf("unknown parabolic-cylinder family %q", raw)
	}
}

func defaultParabolicCylinderParam(canonical string) string {
	if canonical == "ParabolicCylinderD" {
		return "nu"
	}
	return "a"
}

func normalizeParabolicCylinderKey(s string) string {
	s = strings.ToLower(strings.Trim(strings.TrimSpace(s), `"'`))
	s = strings.ReplaceAll(s, "_", "")
	s = strings.ReplaceAll(s, "-", "")
	s = strings.ReplaceAll(s, " ", "")
	return s
}

func isSimpleParabolicCylinderSymbol(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if r != '_' && (r < 'A' || r > 'Z') && (r < 'a' || r > 'z') {
				return false
			}
			continue
		}
		if r != '_' && (r < 'A' || r > 'Z') && (r < 'a' || r > 'z') && (r < '0' || r > '9') {
			return false
		}
	}
	return true
}
