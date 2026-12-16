package polynomial

import (
	"fmt"
	"strings"
)

func StruveFamilyDataString(args ...string) (string, error) {
	if len(args) > 1 {
		return "", fmt.Errorf("usage: struve_data([H|K|L|M|list])")
	}
	if len(args) == 0 || normalizeChapter11Key(args[0]) == "" || normalizeChapter11Key(args[0]) == "list" || normalizeChapter11Key(args[0]) == "all" {
		return strings.Join([]string{
			"family = Struve and modified Struve functions",
			"entries = StruveH(nu,z); StruveK(nu,z); ModifiedStruveL(nu,z); ModifiedStruveM(nu,z)",
			"struve_ode = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))",
			"modified_struve_ode = w'' + (1/z)*w' - (1 + nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))",
			"connections = StruveK(nu,z)=StruveH(nu,z)-BesselY(nu,z); ModifiedStruveM(nu,z)=ModifiedStruveL(nu,z)-BesselI(nu,z)",
			"source = NIST DLMF Chapter 11, Sections 11.2-11.7 and 11.13",
		}, "\n"), nil
	}
	name, err := canonicalStruveFamilyName(args[0])
	if err != nil {
		return "", err
	}
	entry, ok := specialFunctionRegistryLookup(name)
	if !ok {
		return "", fmt.Errorf("Struve registry entry %q is unavailable", name)
	}
	return formatSpecialFunctionRegistryEntry(entry, "all"), nil
}

func LommelFamilyDataString(args ...string) (string, error) {
	if len(args) > 1 {
		return "", fmt.Errorf("usage: lommel_data([s|S|list])")
	}
	if len(args) == 0 || normalizeChapter11Key(args[0]) == "" || normalizeChapter11Key(args[0]) == "list" || normalizeChapter11Key(args[0]) == "all" {
		return strings.Join([]string{
			"family = Lommel functions",
			"entries = LommelSmallS(mu,nu,z); LommelBigS(mu,nu,z)",
			"ode = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = z^(mu-1)",
			"general_solution = LommelSmallS(mu,nu,z) + A*BesselJ(nu,z) + B*BesselY(nu,z), away from odd-negative resonances",
			"reflection = LommelSmallS(mu,-nu,z)=LommelSmallS(mu,nu,z); LommelBigS(mu,-nu,z)=LommelBigS(mu,nu,z)",
			"source = NIST DLMF 11.9",
		}, "\n"), nil
	}
	name, err := canonicalLommelFamilyName(args[0])
	if err != nil {
		return "", err
	}
	entry, ok := specialFunctionRegistryLookup(name)
	if !ok {
		return "", fmt.Errorf("Lommel registry entry %q is unavailable", name)
	}
	return formatSpecialFunctionRegistryEntry(entry, "all"), nil
}

func AngerWeberFamilyDataString(args ...string) (string, error) {
	if len(args) > 1 {
		return "", fmt.Errorf("usage: anger_weber_data([J|E|A|list])")
	}
	if len(args) == 0 || normalizeChapter11Key(args[0]) == "" || normalizeChapter11Key(args[0]) == "list" || normalizeChapter11Key(args[0]) == "all" {
		return strings.Join([]string{
			"family = Anger-Weber functions",
			"entries = AngerJ(nu,z); WeberE(nu,z); AssociatedAngerWeberA(nu,z)",
			"anger_weber_ode = w'' + (1/z)*w' + (1 - nu^2/z^2)*w = f(nu,z)",
			"interrelations = AngerJ(nu,z)=BesselJ(nu,z)+sin(pi*nu)*AssociatedAngerWeberA(nu,z)",
			"integer_order = AngerJ(n,z)=BesselJ(n,z), n in Z",
			"source = NIST DLMF 11.10-11.11",
		}, "\n"), nil
	}
	name, err := canonicalAngerWeberFamilyName(args[0])
	if err != nil {
		return "", err
	}
	entry, ok := specialFunctionRegistryLookup(name)
	if !ok {
		return "", fmt.Errorf("Anger-Weber registry entry %q is unavailable", name)
	}
	return formatSpecialFunctionRegistryEntry(entry, "all"), nil
}

func canonicalStruveFamilyName(raw string) (string, error) {
	switch normalizeChapter11Key(raw) {
	case "h", "struveh":
		return "StruveH", nil
	case "k", "struvek":
		return "StruveK", nil
	case "l", "struvel", "modifiedstruvel":
		return "ModifiedStruveL", nil
	case "m", "struvem", "modifiedstruvem":
		return "ModifiedStruveM", nil
	default:
		return "", fmt.Errorf("unknown Struve-family entry %q", raw)
	}
}

func canonicalLommelFamilyName(raw string) (string, error) {
	switch normalizeChapter11Key(raw) {
	case "s", "small", "smalls", "lommels", "lommelsmalls":
		return "LommelSmallS", nil
	case "bigs", "capital", "capital_s", "lommelbigs":
		return "LommelBigS", nil
	default:
		return "", fmt.Errorf("unknown Lommel-family entry %q", raw)
	}
}

func canonicalAngerWeberFamilyName(raw string) (string, error) {
	switch normalizeChapter11Key(raw) {
	case "j", "angerj":
		return "AngerJ", nil
	case "e", "webere":
		return "WeberE", nil
	case "a", "associatedangerwebera", "angerwebera":
		return "AssociatedAngerWeberA", nil
	default:
		return "", fmt.Errorf("unknown Anger-Weber-family entry %q", raw)
	}
}

func normalizeChapter11Key(s string) string {
	s = strings.ToLower(strings.Trim(strings.TrimSpace(s), `"'`))
	s = strings.ReplaceAll(s, "_", "")
	s = strings.ReplaceAll(s, "-", "")
	s = strings.ReplaceAll(s, " ", "")
	return s
}
