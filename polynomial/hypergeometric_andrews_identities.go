package polynomial

import (
	"fmt"
	"math/big"
	"strings"
)

// HypergeometricAndrewsIdentityString returns source-backed classical
// hypergeometric summation and transformation identities from
// Andrews-Askey-Roy, Chapters 2-3.
func HypergeometricAndrewsIdentityString(nameRaw string, args ...string) (string, error) {
	name := normalizeHyperKey(nameRaw)
	if name == "" || name == "all" || name == "list" {
		return strings.Join([]string{
			"identities = gauss, chu_vandermonde, pfaff_saalschutz, euler_integral, pfaff_transform, euler_transform, quadratic_3_1_4, quadratic_3_1_7, kummer, dixon, dougall_bilateral, dougall_7f6, whipple_7f6, bailey_4f3",
			"matcher = hypergeometric_identity_match([upper...], [lower...], z)",
			"wz_certificates = hypergeometric_wz_certificate(chu_vandermonde|pfaff_saalschutz|bailey_4f3)",
			"source = Andrews-Askey-Roy Special Functions, Chapters 2-3",
		}, "\n"), nil
	}
	switch name {
	case "gauss", "gauss_summation":
		return hypergeometricGaussIdentity(args...)
	case "chu", "chu_vandermonde", "vandermonde":
		return hypergeometricChuVandermondeIdentity(args...)
	case "pfaff_saalschutz", "saalschutz", "pfaff_saalschuetz":
		return hypergeometricPfaffSaalschutzIdentity(args...)
	case "euler_integral":
		return hypergeometricEulerIntegralIdentity(args...)
	case "pfaff", "pfaff_transform", "pfaff_transformation":
		return hypergeometricPfaffTransformIdentity(args...)
	case "euler", "euler_transform", "euler_transformation":
		return hypergeometricEulerTransformIdentity(args...)
	case "quadratic", "quadratic_3_1_4":
		return hypergeometricQuadratic314Identity(args...)
	case "quadratic_3_1_7":
		return hypergeometricQuadratic317Identity(args...)
	case "kummer", "kummer_summation":
		return hypergeometricKummerIdentity(args...)
	case "dixon", "dixon_summation":
		return hypergeometricDixonIdentity(args...)
	case "dougall_bilateral", "bilateral_dougall":
		return hypergeometricDougallBilateralIdentity(args...)
	case "dougall", "dougall_7f6", "very_well_poised_dougall":
		return hypergeometricDougall7F6Identity(args...)
	case "whipple", "whipple_7f6":
		return hypergeometricWhipple7F6Identity(args...)
	case "bailey", "bailey_4f3":
		return hypergeometricBailey4F3Identity(args...)
	default:
		return "", fmt.Errorf("unsupported Andrews-Askey hypergeometric identity %q", nameRaw)
	}
}

// HypergeometricIdentityMatchString conservatively classifies a pFq parameter
// list and checks the finite-series structural assumptions used by the named
// summation formulas. It does not silently apply a theorem unless the required
// termination/balance metadata is visible.
func HypergeometricIdentityMatchString(upperRaw, lowerRaw, zRaw string) (string, error) {
	upper, err := parseQSeriesList(upperRaw)
	if err != nil {
		return "", err
	}
	lower, err := parseQSeriesList(lowerRaw)
	if err != nil {
		return "", err
	}
	z := trimHyperToken(zRaw)
	if z == "" {
		return "", fmt.Errorf("hypergeometric_identity_match requires nonempty z")
	}
	p, q := len(upper), len(lower)
	lines := []string{
		fmt.Sprintf("series = _%dF_%d([%s];[%s];%s)", p, q, strings.Join(upper, ","), strings.Join(lower, ","), z),
	}
	if degree, idx, ok := hypergeometricTerminatingDegree(upper); ok {
		lines = append(lines, fmt.Sprintf("termination = certified by upper[%d]=%s, degree <= %d", idx, upper[idx], degree))
	} else {
		lines = append(lines, "termination = not certified from a nonpositive-integer upper parameter")
	}
	if balance, ok := hypergeometricNumericBalance(upper, lower); ok {
		lines = append(lines, "balance_delta = sum(lower)-sum(upper) = "+balance.RatString())
		switch balance.Cmp(big.NewRat(1, 1)) {
		case 0:
			lines = append(lines, "balance_check = balanced")
		default:
			if balance.Cmp(big.NewRat(2, 1)) == 0 {
				lines = append(lines, "balance_check = 2-balanced")
			} else {
				lines = append(lines, "balance_check = not a classical 1- or 2-balanced summation")
			}
		}
	} else {
		lines = append(lines, "balance_check = symbolic parameters; numeric balance not certified")
	}
	if one, ok := hypergeometricZIsOne(z); ok && one {
		lines = append(lines, hypergeometricIdentityCandidateLine(p, q, upper, lower))
	} else if ok {
		lines = append(lines, "candidate_identity = none; named summations in this library are z=1 or z=-1 special values unless a transformation topic is requested")
	} else {
		lines = append(lines, "candidate_identity = symbolic z; no unconditional summation applied")
	}
	lines = append(lines,
		"well_poised_check = generic list matching does not prove well-poised columns; use hypergeometric_identity(dougall_7f6, ...) or hypergeometric_identity(whipple_7f6, ...) for structured very-well-poised forms",
		"source = Andrews-Askey-Roy §§2.2, 3.4-3.5, 3.11-3.12",
	)
	return strings.Join(lines, "\n"), nil
}

// HypergeometricWZCertificateString emits the textbook W-Z certificates used
// in Andrews-Askey-Roy §3.11.
func HypergeometricWZCertificateString(nameRaw string, args ...string) (string, error) {
	name := normalizeHyperKey(nameRaw)
	a, b, c, n, k := "a", "b", "c", "n", "k"
	if len(args) > 5 {
		return "", fmt.Errorf("usage: hypergeometric_wz_certificate(name[, a, b, c, n, k])")
	}
	if len(args) >= 1 && strings.TrimSpace(args[0]) != "" {
		a = trimHyperToken(args[0])
	}
	if len(args) >= 2 && strings.TrimSpace(args[1]) != "" {
		b = trimHyperToken(args[1])
	}
	if len(args) >= 3 && strings.TrimSpace(args[2]) != "" {
		c = trimHyperToken(args[2])
	}
	if len(args) >= 4 && strings.TrimSpace(args[3]) != "" {
		n = trimHyperToken(args[3])
	}
	if len(args) >= 5 && strings.TrimSpace(args[4]) != "" {
		k = trimHyperToken(args[4])
	}
	switch name {
	case "chu", "chu_vandermonde", "vandermonde":
		return strings.Join([]string{
			"certificate = Chu-Vandermonde first-order W-Z telescoper",
			fmt.Sprintf("F(%s,%s) = (-%s)_%s*(%s)_%s/(%s!*(%s)_%s)", n, k, n, k, a, k, k, b, k),
			fmt.Sprintf("recurrence = (%s+%s-1)*S(%s) = (%s-%s+%s-1)*S(%s-1)", b, n, n, b, a, n, n),
			fmt.Sprintf("G(%s,%s) = (%s+%s)*F(%s-1,%s)", n, k, a, k, n, k),
			"boundary = finite support k=0..n gives telescoping boundary terms 0",
			"source = Andrews-Askey-Roy §3.11, equations (3.11.1)-(3.11.3)",
		}, "\n"), nil
	case "pfaff_saalschutz", "saalschutz", "pfaff_saalschuetz":
		return strings.Join([]string{
			"certificate = Pfaff-Saalschutz first-order W-Z telescoper",
			fmt.Sprintf("F(%s,%s) = (-%s)_%s*(%s)_%s*(%s)_%s/(%s!*(%s)_%s*(1-%s+%s+%s-%s)_%s)", n, k, n, k, a, k, b, k, k, c, k, n, a, b, c, k),
			fmt.Sprintf("recurrence = (%s+%s-1)*(%s-%s-%s+%s-1)*S(%s) = (%s-%s+%s-1)*(%s-%s+%s-1)*S(%s-1)", c, n, c, a, b, n, n, c, a, n, c, b, n, n),
			fmt.Sprintf("G(%s,%s) = -(%s+%s)*(%s+%s)*F(%s-1,%s)", n, k, a, k, b, k, n, k),
			"boundary = finite support k=0..n gives telescoping boundary terms 0",
			"source = Andrews-Askey-Roy §3.11, equations (3.11.4)-(3.11.6)",
		}, "\n"), nil
	case "bailey", "bailey_4f3":
		return strings.Join([]string{
			"certificate = Bailey balanced 4F3 second-order W-Z recurrence",
			fmt.Sprintf("F(%s,%s) = (%s)_(2*%s)*(%s+%s)_%s*(-%s)_%s/(%s!*(%s)_(2*%s)*(%s+1)_%s)", n, k, a, k, b, n, k, n, k, k, b, k, a, k),
			fmt.Sprintf("recurrence = (%s+1)*(-%s-%s+%s)*S(%s) + (-%s^2+%s*%s-%s+2*%s*%s+3*%s+2+4*%s+2*%s^2)*S(%s+1) - (%s+%s+1)*(%s+%s+2)*S(%s+2) = 0", n, n, b, a, n, a, b, a, a, n, b, b, n, n, n, b, n, a, n, n),
			fmt.Sprintf("G(%s,%s) = -((%s+1+2*%s)*(%s+2*%s)*(%s+%s+%s)*(%s+1))/((%s+%s)*(%s-%s+1))*F(%s,%s)", n, k, a, k, a, k, b, n, k, n, b, n, n, k, n, k),
			"boundary = finite support k=0..n; initial values S(0)=1 and S(1)=(b-a)/b",
			"source = Andrews-Askey-Roy §3.11, equations (3.11.7)-(3.11.8)",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported W-Z certificate %q", nameRaw)
	}
}

func hypergeometricGaussIdentity(args ...string) (string, error) {
	a, b, c := hyperArgs3(args, "a", "b", "c")
	return strings.Join([]string{
		"identity = Gauss summation",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,1)", a, b, c),
		fmt.Sprintf("right = Gamma(%s)*Gamma(%s-%s-%s)/(Gamma(%s-%s)*Gamma(%s-%s))", c, c, a, b, c, a, c, b),
		fmt.Sprintf("conditions = Re(%s-%s-%s) > 0 and %s is not a nonpositive integer", c, a, b, c),
		"proof = Euler beta integral plus Abel continuity/analytic continuation",
		"source = Andrews-Askey-Roy §2.2, Theorem 2.2.2",
	}, "\n"), nil
}

func hypergeometricChuVandermondeIdentity(args ...string) (string, error) {
	n, a, c := hyperArgs3(args, "n", "a", "c")
	lines := []string{
		"identity = Chu-Vandermonde summation",
		fmt.Sprintf("left = Hypergeometric2F1(-%s,%s,%s,1)", n, a, c),
		fmt.Sprintf("right = (%s-%s)_%s/(%s)_%s", c, a, n, c, n),
		"conditions = n is a nonnegative integer and denominator Pochhammer factors are nonzero",
		"proof = terminating Gauss summation; W-Z certificate available by hypergeometric_wz_certificate(chu_vandermonde)",
		"source = Andrews-Askey-Roy §2.2, Corollary 2.2.3 and §3.11",
	}
	if verification := verifyChuVandermondeArgs(n, a, c); verification != "" {
		lines = append(lines, verification)
	}
	return strings.Join(lines, "\n"), nil
}

func hypergeometricPfaffSaalschutzIdentity(args ...string) (string, error) {
	n, a, b, c := hyperArgs4(args, "n", "a", "b", "c")
	lines := []string{
		"identity = Pfaff-Saalschutz summation",
		fmt.Sprintf("left = HypergeometricPFQ([-%s,%s,%s],[%s,1+%s+%s-%s-%s],1)", n, a, b, c, a, b, c, n),
		fmt.Sprintf("right = (%s-%s)_%s*(%s-%s)_%s/((%s)_%s*(%s-%s-%s)_%s)", c, a, n, c, b, n, c, n, c, a, b, n),
		"conditions = n is a nonnegative integer, the 3F2 is balanced, and denominator Pochhammer factors are nonzero",
		"proof = Euler transformation coefficient comparison; W-Z certificate available by hypergeometric_wz_certificate(pfaff_saalschutz)",
		"source = Andrews-Askey-Roy §2.2, Theorem 2.2.6 and §3.11",
	}
	if verification := verifyPfaffSaalschutzArgs(n, a, b, c); verification != "" {
		lines = append(lines, verification)
	}
	return strings.Join(lines, "\n"), nil
}

func hypergeometricEulerIntegralIdentity(args ...string) (string, error) {
	a, b, c, x := hyperArgs4(args, "a", "b", "c", "x")
	return strings.Join([]string{
		"identity = Euler integral representation for 2F1",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, x),
		fmt.Sprintf("right = Gamma(%s)/(Gamma(%s)*Gamma(%s-%s))*int_0^1 t^(%s-1)*(1-t)^(%s-%s-1)*(1-%s*t)^(-%s) dt", c, b, c, b, b, c, b, x, a),
		fmt.Sprintf("conditions = Re(%s) > Re(%s) > 0, |arg(1-%s)| < pi, principal branches", c, b, x),
		"source = Andrews-Askey-Roy §2.2, Theorem 2.2.1",
	}, "\n"), nil
}

func hypergeometricPfaffTransformIdentity(args ...string) (string, error) {
	a, b, c, x := hyperArgs4(args, "a", "b", "c", "x")
	return strings.Join([]string{
		"identity = Pfaff transformation",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, x),
		fmt.Sprintf("right = (1-%s)^(-%s)*Hypergeometric2F1(%s,%s-%s,%s,%s/(%s-1))", x, a, a, c, b, c, x, x),
		fmt.Sprintf("conditions = principal branch for (1-%s)^(-%s) and continuation away from the cut", x, a),
		"source = Andrews-Askey-Roy §2.2, Theorem 2.2.5, equation (2.2.6)",
	}, "\n"), nil
}

func hypergeometricEulerTransformIdentity(args ...string) (string, error) {
	a, b, c, x := hyperArgs4(args, "a", "b", "c", "x")
	return strings.Join([]string{
		"identity = Euler transformation",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s,%s)", a, b, c, x),
		fmt.Sprintf("right = (1-%s)^(%s-%s-%s)*Hypergeometric2F1(%s-%s,%s-%s,%s,%s)", x, c, a, b, c, a, c, b, c, x),
		fmt.Sprintf("conditions = principal branch for (1-%s)^(%s-%s-%s)", x, c, a, b),
		"source = Andrews-Askey-Roy §2.2, Theorem 2.2.5, equation (2.2.7)",
	}, "\n"), nil
}

func hypergeometricQuadratic314Identity(args ...string) (string, error) {
	a, b, x := hyperArgs3(args, "a", "b", "x")
	return strings.Join([]string{
		"identity = quadratic transformation (3.1.4)",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s-%s+1,%s)", a, b, a, b, x),
		fmt.Sprintf("right = (1-%s)^(-%s)*Hypergeometric2F1(%s/2,(1+%s)/2-%s,%s-%s+1,-4*%s/(1-%s)^2)", x, a, a, a, b, a, b, x, x),
		"conditions = common convergence component containing x=0; branch choices matter outside that component",
		"source = Andrews-Askey-Roy §3.1, Theorem 3.1.1",
	}, "\n"), nil
}

func hypergeometricQuadratic317Identity(args ...string) (string, error) {
	a, b, x := hyperArgs3(args, "a", "b", "x")
	return strings.Join([]string{
		"identity = quadratic transformation (3.1.7)",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,2*%s,%s)", a, b, a, x),
		fmt.Sprintf("right = (1-%s/2)^(-%s)*Hypergeometric2F1(%s/2,(%s+1)/2,%s+1/2,(%s/(2-%s))^2)", x, b, b, b, a, x, x),
		"conditions = common convergence component containing x=0; principal branch for the prefactor",
		"source = Andrews-Askey-Roy §3.1, Theorem 3.1.3",
	}, "\n"), nil
}

func hypergeometricKummerIdentity(args ...string) (string, error) {
	a, b := hyperArgs2(args, "a", "b")
	return strings.Join([]string{
		"identity = Kummer summation at -1",
		fmt.Sprintf("left = Hypergeometric2F1(%s,%s,%s-%s+1,-1)", a, b, a, b),
		fmt.Sprintf("right = Gamma(%s-%s+1)*Gamma(%s/2+1)/(Gamma(%s+1)*Gamma(%s/2-%s+1))", a, b, a, a, a, b),
		"proof = limit x -> -1 in quadratic transformation (3.1.4) and Gauss summation",
		"source = Andrews-Askey-Roy §3.1, Corollary 3.1.2",
	}, "\n"), nil
}

func hypergeometricDixonIdentity(args ...string) (string, error) {
	a, b, c := hyperArgs3(args, "a", "b", "c")
	return strings.Join([]string{
		"identity = Dixon well-poised 3F2 summation",
		fmt.Sprintf("left = HypergeometricPFQ([%s,-%s,-%s],[1+%s+%s,1+%s+%s],1)", a, b, c, a, b, a, c),
		fmt.Sprintf("right = Gamma(%s/2+1)*Gamma(%s+%s+1)*Gamma(%s+%s+1)*Gamma(%s/2+%s+%s+1)/(Gamma(%s+1)*Gamma(%s/2+%s+1)*Gamma(%s/2+%s+1)*Gamma(%s+%s+%s+1))", a, a, b, a, c, a, b, c, a, a, b, a, c, a, b, c),
		"conditions = well-poised denominator columns and convergence/termination conditions as in the source theorem",
		"source = Andrews-Askey-Roy §3.4, Theorem 3.4.1",
	}, "\n"), nil
}

func hypergeometricDougallBilateralIdentity(args ...string) (string, error) {
	a, b, c, d := hyperArgs4(args, "a", "b", "c", "d")
	return strings.Join([]string{
		"identity = Dougall bilateral gamma sum",
		fmt.Sprintf("left = sum_{n=-infty}^{infty} Gamma(%s+n)*Gamma(%s+n)/(Gamma(%s+n)*Gamma(%s+n))", a, b, c, d),
		fmt.Sprintf("right = pi^2/(sin(pi*%s)*sin(pi*%s))*Gamma(%s+%s-%s-%s-1)/(Gamma(%s-%s)*Gamma(%s-%s)*Gamma(%s-%s)*Gamma(%s-%s))", a, b, c, d, a, b, c, a, d, a, c, b, d, b),
		fmt.Sprintf("conditions = 1 + Re(%s+%s) < Re(%s+%s) and Carlson-theorem boundedness hypotheses", a, b, c, d),
		"source = Andrews-Askey-Roy §2.8, Theorem 2.8.2",
	}, "\n"), nil
}

func hypergeometricDougall7F6Identity(args ...string) (string, error) {
	a, b, c, d, e, n := hyperArgs6(args, "a", "b", "c", "d", "e", "n")
	if _, ok := parseNonnegativeIntLiteral(n); !ok && n != "n" {
		return "", fmt.Errorf("Dougall 7F6 requires terminating n to be a nonnegative integer or symbolic n")
	}
	return strings.Join([]string{
		"identity = Dougall terminating very-well-poised 2-balanced 7F6",
		fmt.Sprintf("left = HypergeometricPFQ([%s,%s/2+1,-%s,-%s,-%s,-%s,-%s],[%s/2,1+%s+%s,1+%s+%s,1+%s+%s,1+%s+%s,1+%s+%s],1)", a, a, b, c, d, e, n, a, a, b, a, c, a, d, d, e, a, n),
		fmt.Sprintf("right = (1+%s)_%s*(1+%s+%s+%s)_%s*(1+%s+%s+%s)_%s*(1+%s+%s+%s)_%s/((1+%s+%s)_%s*(1+%s+%s)_%s*(1+%s+%s)_%s*(1+%s+%s+%s+%s)_%s)", a, n, a, b, c, n, a, b, d, n, a, c, d, n, a, b, n, a, c, n, a, d, n, a, b, c, d, n),
		fmt.Sprintf("condition = 1 + 2*%s + %s + %s + %s + %s + %s = 0; termination by -%s; 2-balanced and very well-poised", a, b, c, d, e, n, n),
		"source = Andrews-Askey-Roy §2.2, equation (2.2.9), and §3.5, Theorem 3.5.1",
	}, "\n"), nil
}

func hypergeometricWhipple7F6Identity(args ...string) (string, error) {
	a, b, c, d, e, m := hyperArgs6(args, "a", "b", "c", "d", "e", "m")
	if _, ok := parseNonnegativeIntLiteral(m); !ok && m != "m" {
		return "", fmt.Errorf("Whipple 7F6 requires terminating m to be a nonnegative integer or symbolic m")
	}
	return strings.Join([]string{
		"identity = Whipple terminating very-well-poised 7F6 transformation",
		fmt.Sprintf("left = HypergeometricPFQ([%s,%s/2+1,%s,%s,%s,%s,-%s],[%s/2,%s-%s+1,%s-%s+1,%s-%s+1,%s-%s+1,%s+%s+1],1)", a, a, b, c, d, e, m, a, a, b, a, c, a, d, a, e, a, m),
		fmt.Sprintf("right = (%s+1)_%s*(%s-%s-%s+1)_%s/((%s-%s+1)_%s*(%s-%s+1)_%s) * HypergeometricPFQ([%s-%s-%s+1,%s,%s,-%s],[%s-%s+1,%s-%s+1,%s+%s-%s-%s],1)", a, m, a, d, e, m, a, d, m, a, e, m, a, b, c, d, e, m, a, b, a, c, d, e, a, m),
		"conditions = terminating m, very-well-poised left side, balanced 4F3 right side, denominator factors nonzero",
		"source = Andrews-Askey-Roy §3.4, Theorem 3.4.4",
	}, "\n"), nil
}

func hypergeometricBailey4F3Identity(args ...string) (string, error) {
	n, a, b := hyperArgs3(args, "n", "a", "b")
	if _, ok := parseNonnegativeIntLiteral(n); !ok && n != "n" {
		return "", fmt.Errorf("Bailey 4F3 requires n to be a nonnegative integer or symbolic n")
	}
	return strings.Join([]string{
		"identity = Bailey balanced 4F3 summation",
		fmt.Sprintf("left = HypergeometricPFQ([%s/2,(%s+1)/2,%s+%s,-%s],[%s/2,(%s+1)/2,%s+1],1)", a, a, b, n, n, b, b, a),
		fmt.Sprintf("right = (%s-%s)_%s/(%s)_%s", b, a, n, b, n),
		"conditions = n is a nonnegative integer; balanced 4F3; denominator Pochhammer factors nonzero",
		"proof = second-order W-Z recurrence with initial values S(0)=1 and S(1)=(b-a)/b",
		"source = Andrews-Askey-Roy §3.11, equation (3.11.7)",
	}, "\n"), nil
}

func hyperArgs2(args []string, a, b string) (string, string) {
	if len(args) >= 1 && strings.TrimSpace(args[0]) != "" {
		a = trimHyperToken(args[0])
	}
	if len(args) >= 2 && strings.TrimSpace(args[1]) != "" {
		b = trimHyperToken(args[1])
	}
	return a, b
}

func hyperArgs3(args []string, a, b, c string) (string, string, string) {
	a, b = hyperArgs2(args, a, b)
	if len(args) >= 3 && strings.TrimSpace(args[2]) != "" {
		c = trimHyperToken(args[2])
	}
	return a, b, c
}

func hyperArgs4(args []string, a, b, c, d string) (string, string, string, string) {
	a, b, c = hyperArgs3(args, a, b, c)
	if len(args) >= 4 && strings.TrimSpace(args[3]) != "" {
		d = trimHyperToken(args[3])
	}
	return a, b, c, d
}

func hyperArgs6(args []string, a, b, c, d, e, f string) (string, string, string, string, string, string) {
	a, b, c, d = hyperArgs4(args, a, b, c, d)
	if len(args) >= 5 && strings.TrimSpace(args[4]) != "" {
		e = trimHyperToken(args[4])
	}
	if len(args) >= 6 && strings.TrimSpace(args[5]) != "" {
		f = trimHyperToken(args[5])
	}
	return a, b, c, d, e, f
}

func hypergeometricIdentityCandidateLine(p, q int, upper, lower []string) string {
	degree, _, terminating := hypergeometricTerminatingDegree(upper)
	balance, hasBalance := hypergeometricNumericBalance(upper, lower)
	switch {
	case p == 2 && q == 1 && terminating:
		return fmt.Sprintf("candidate_identity = Chu-Vandermonde terminating 2F1 (degree <= %d)", degree)
	case p == 2 && q == 1 && !terminating:
		return "candidate_identity = Gauss summation if Re(c-a-b)>0; use hypergeometric_identity(gauss, ...)"
	case p == 3 && q == 2 && terminating && hasBalance && balance.Cmp(big.NewRat(1, 1)) == 0:
		return fmt.Sprintf("candidate_identity = Pfaff-Saalschutz balanced terminating 3F2 (degree <= %d)", degree)
	case p == 7 && q == 6 && terminating && hasBalance && balance.Cmp(big.NewRat(2, 1)) == 0:
		return fmt.Sprintf("candidate_identity = Dougall/Whipple-type 2-balanced terminating 7F6 candidate (degree <= %d)", degree)
	case p == 5 && q == 4 && hasBalance && balance.Cmp(big.NewRat(2, 1)) == 0:
		return "candidate_identity = Dougall limiting 5F4 candidate if very-well-poised conditions hold"
	default:
		return "candidate_identity = no supported classical summation certified by this matcher"
	}
}

func hypergeometricTerminatingDegree(params []string) (int, int, bool) {
	for i, raw := range params {
		r, ok := parseHyperRat(raw)
		if !ok || !r.IsInt() || r.Sign() > 0 {
			continue
		}
		n := new(big.Int).Neg(r.Num())
		if !n.IsInt64() {
			continue
		}
		return int(n.Int64()), i, true
	}
	return 0, -1, false
}

func hypergeometricNumericBalance(upper, lower []string) (*big.Rat, bool) {
	sumUpper, okU := hypergeometricRatListSum(upper)
	sumLower, okL := hypergeometricRatListSum(lower)
	if !okU || !okL {
		return nil, false
	}
	return new(big.Rat).Sub(sumLower, sumUpper), true
}

func hypergeometricRatListSum(params []string) (*big.Rat, bool) {
	sum := new(big.Rat)
	for _, raw := range params {
		r, ok := parseHyperRat(raw)
		if !ok {
			return nil, false
		}
		sum.Add(sum, r)
	}
	return sum, true
}

func hypergeometricZIsOne(z string) (bool, bool) {
	r, ok := parseHyperRat(z)
	if !ok {
		return false, false
	}
	return r.Cmp(big.NewRat(1, 1)) == 0, true
}

func parseHyperRat(raw string) (*big.Rat, bool) {
	r, err := parseStandaloneRatLiteral(trimHyperToken(raw))
	if err != nil || r == nil {
		return nil, false
	}
	return r, true
}

func verifyChuVandermondeArgs(nRaw, aRaw, cRaw string) string {
	n, ok := parseNonnegativeIntLiteral(nRaw)
	if !ok {
		return "exact_verification = symbolic n; W-Z/terminating Gauss theorem certificate supplied"
	}
	a, okA := parseHyperRat(aRaw)
	c, okC := parseHyperRat(cRaw)
	if !okA || !okC {
		return fmt.Sprintf("exact_verification = symbolic parameters; termination degree %d certified", n)
	}
	sum, ok := finiteChuVandermondeRat(n, a, c)
	if !ok {
		return "exact_verification = skipped because a denominator Pochhammer factor vanishes"
	}
	rhsDen, ok := pochhammerRat(c, n)
	if !ok || rhsDen.Sign() == 0 {
		return "exact_verification = skipped because (c)_n vanishes"
	}
	rhsNum, _ := pochhammerRat(new(big.Rat).Sub(c, a), n)
	rhs := new(big.Rat).Quo(rhsNum, rhsDen)
	if sum.Cmp(rhs) == 0 {
		return "exact_verification = passed; finite sum = " + sum.RatString()
	}
	return "exact_verification = failed; finite sum = " + sum.RatString() + ", rhs = " + rhs.RatString()
}

func verifyPfaffSaalschutzArgs(nRaw, aRaw, bRaw, cRaw string) string {
	n, ok := parseNonnegativeIntLiteral(nRaw)
	if !ok {
		return "exact_verification = symbolic n; W-Z/balanced theorem certificate supplied"
	}
	a, okA := parseHyperRat(aRaw)
	b, okB := parseHyperRat(bRaw)
	c, okC := parseHyperRat(cRaw)
	if !okA || !okB || !okC {
		return fmt.Sprintf("exact_verification = symbolic parameters; termination degree %d certified", n)
	}
	sum, ok := finitePfaffSaalschutzRat(n, a, b, c)
	if !ok {
		return "exact_verification = skipped because a denominator Pochhammer factor vanishes"
	}
	ca := new(big.Rat).Sub(c, a)
	cb := new(big.Rat).Sub(c, b)
	cab := new(big.Rat).Sub(new(big.Rat).Sub(c, a), b)
	num1, _ := pochhammerRat(ca, n)
	num2, _ := pochhammerRat(cb, n)
	den1, _ := pochhammerRat(c, n)
	den2, _ := pochhammerRat(cab, n)
	den := new(big.Rat).Mul(den1, den2)
	if den.Sign() == 0 {
		return "exact_verification = skipped because RHS denominator Pochhammer factor vanishes"
	}
	rhs := new(big.Rat).Quo(new(big.Rat).Mul(num1, num2), den)
	if sum.Cmp(rhs) == 0 {
		return "exact_verification = passed; finite sum = " + sum.RatString()
	}
	return "exact_verification = failed; finite sum = " + sum.RatString() + ", rhs = " + rhs.RatString()
}

func finiteChuVandermondeRat(n int, a, c *big.Rat) (*big.Rat, bool) {
	sum := new(big.Rat)
	minusN := big.NewRat(int64(-n), 1)
	for k := 0; k <= n; k++ {
		num1, _ := pochhammerRat(minusN, k)
		num2, _ := pochhammerRat(a, k)
		den1, _ := pochhammerRat(c, k)
		if den1.Sign() == 0 {
			return nil, false
		}
		term := new(big.Rat).Mul(num1, num2)
		term.Quo(term, den1)
		term.Quo(term, factorialRat(k))
		sum.Add(sum, term)
	}
	return sum, true
}

func finitePfaffSaalschutzRat(n int, a, b, c *big.Rat) (*big.Rat, bool) {
	sum := new(big.Rat)
	minusN := big.NewRat(int64(-n), 1)
	secondLower := new(big.Rat).Add(big.NewRat(1, 1), a)
	secondLower.Add(secondLower, b)
	secondLower.Sub(secondLower, c)
	secondLower.Sub(secondLower, big.NewRat(int64(n), 1))
	for k := 0; k <= n; k++ {
		num1, _ := pochhammerRat(minusN, k)
		num2, _ := pochhammerRat(a, k)
		num3, _ := pochhammerRat(b, k)
		den1, _ := pochhammerRat(c, k)
		den2, _ := pochhammerRat(secondLower, k)
		if den1.Sign() == 0 || den2.Sign() == 0 {
			return nil, false
		}
		term := new(big.Rat).Mul(num1, num2)
		term.Mul(term, num3)
		term.Quo(term, den1)
		term.Quo(term, den2)
		term.Quo(term, factorialRat(k))
		sum.Add(sum, term)
	}
	return sum, true
}

func pochhammerRat(a *big.Rat, n int) (*big.Rat, bool) {
	if a == nil || n < 0 {
		return nil, false
	}
	out := big.NewRat(1, 1)
	for j := 0; j < n; j++ {
		factor := new(big.Rat).Add(a, big.NewRat(int64(j), 1))
		out.Mul(out, factor)
	}
	return out, true
}
