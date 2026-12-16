package polynomial

import (
	"fmt"
	"strings"
)

// BesselFamilyDataString returns NIST-backed symbolic metadata for the
// cylinder Bessel, Hankel, and modified Bessel families.
func BesselFamilyDataString(kindRaw, orderRaw, zRaw string) (string, error) {
	kind := normalizeBesselKind(kindRaw)
	nu, z := trimHyperToken(orderRaw), trimHyperToken(zRaw)
	if kind == "" || nu == "" || z == "" {
		return "", fmt.Errorf("bessel_data requires nonempty kind, order, and argument")
	}
	fn, ok := besselFunctionName(kind)
	if !ok {
		return "", fmt.Errorf("unsupported Bessel family kind %q", kindRaw)
	}
	call := fmt.Sprintf("%s(%s, %s)", fn, nu, z)
	lines := []string{
		"family = Bessel cylinder functions",
		"function = " + call,
	}
	if besselKindModified(kind) {
		lines[0] = "family = modified Bessel cylinder functions"
		lines = append(lines,
			fmt.Sprintf("ode = %s^2*w'' + %s*w' - (%s^2 + %s^2)*w = 0", z, z, z, nu),
			fmt.Sprintf("standard_pair = BesselI(%s,%s), BesselK(%s,%s)", nu, z, nu, z),
			fmt.Sprintf("series = I_%s(%s) = ((%s)/2)^%s*sum_{k>=0} ((%s^2/4)^k)/(k!*Gamma(%s+k+1))", nu, z, z, nu, z, nu),
			fmt.Sprintf("derivative_I = d/d%s BesselI(%s,%s) = (1/2)*(BesselI(%s-1,%s) + BesselI(%s+1,%s))", z, nu, z, nu, z, nu, z),
			fmt.Sprintf("derivative_K = d/d%s BesselK(%s,%s) = -(1/2)*(BesselK(%s-1,%s) + BesselK(%s+1,%s))", z, nu, z, nu, z, nu, z),
			fmt.Sprintf("recurrence = I_(%s-1)(%s) - I_(%s+1)(%s) = (2*%s/%s)*I_%s(%s); K_(%s+1)(%s) = K_(%s-1)(%s) + (2*%s/%s)*K_%s(%s)", nu, z, nu, z, nu, z, nu, z, nu, z, nu, z, nu, z, nu, z),
			"principal_branch = principal powers/square roots with cut (-infinity,0] for non-entire cases",
			"asymptotic = I_nu(z) ~ exp(z)/sqrt(2*pi*z); K_nu(z) ~ sqrt(pi/(2*z))*exp(-z) in the NIST principal sectors",
			"source = NIST DLMF 10.25, 10.29, 10.40",
		)
		return strings.Join(lines, "\n"), nil
	}
	lines = append(lines,
		fmt.Sprintf("ode = %s^2*w'' + %s*w' + (%s^2 - %s^2)*w = 0", z, z, z, nu),
		fmt.Sprintf("standard_basis = BesselJ(%s,%s), BesselY(%s,%s), HankelH1(%s,%s), HankelH2(%s,%s)", nu, z, nu, z, nu, z, nu, z),
		fmt.Sprintf("series = J_%s(%s) = ((%s)/2)^%s*sum_{k>=0} (-1)^k*((%s^2/4)^k)/(k!*Gamma(%s+k+1))", nu, z, z, nu, z, nu),
		fmt.Sprintf("derivative = d/d%s %s = (1/2)*(%s(%s-1,%s) - %s(%s+1,%s))", z, call, fn, nu, z, fn, nu, z),
		fmt.Sprintf("recurrence = C_(%s-1)(%s) + C_(%s+1)(%s) = (2*%s/%s)*C_%s(%s)", nu, z, nu, z, nu, z, nu, z),
		fmt.Sprintf("connection_hankel = HankelH1(%s,%s) = BesselJ(%s,%s) + i*BesselY(%s,%s); HankelH2(%s,%s) = BesselJ(%s,%s) - i*BesselY(%s,%s)", nu, z, nu, z, nu, z, nu, z, nu, z, nu, z),
		fmt.Sprintf("connection_y = BesselY(%s,%s) = (BesselJ(%s,%s)*cos(pi*%s) - BesselJ(-%s,%s))/sin(pi*%s), with limiting value at integer %s", nu, z, nu, z, nu, nu, z, nu, nu),
		"wronskians = W(BesselJ_nu,BesselY_nu)=2/(pi*z); W(HankelH1_nu,HankelH2_nu)=-4*i/(pi*z)",
		"principal_branch = principal branches use the cut (-infinity,0]; J_n is entire for integer n",
		"source = NIST DLMF 10.2, 10.4, 10.5, 10.6",
	)
	return strings.Join(lines, "\n"), nil
}

// BesselAsymptoticString returns leading large-argument asymptotic formulas and
// the coefficient recurrence used by the full Hankel expansions.
func BesselAsymptoticString(kindRaw, orderRaw, zRaw string) (string, error) {
	kind := normalizeBesselKind(kindRaw)
	nu, z := trimHyperToken(orderRaw), trimHyperToken(zRaw)
	if kind == "" || nu == "" || z == "" {
		return "", fmt.Errorf("bessel_asymptotic requires nonempty kind, order, and argument")
	}
	omega := fmt.Sprintf("%s - (%s*pi)/2 - pi/4", z, nu)
	lines := []string{
		"family = Bessel large-argument asymptotics",
		fmt.Sprintf("coefficient = a_k(%s) = product_{m=1..k}(4*%s^2-(2*m-1)^2)/(k!*8^k), a_0=1", nu, nu),
		"regime = fixed order, |z| -> infinity in the NIST principal sector",
	}
	switch kind {
	case "j":
		lines = append(lines, fmt.Sprintf("leading = BesselJ(%s,%s) ~ sqrt(2/(pi*%s))*cos(%s)", nu, z, z, omega))
	case "y":
		lines = append(lines, fmt.Sprintf("leading = BesselY(%s,%s) ~ sqrt(2/(pi*%s))*sin(%s)", nu, z, z, omega))
	case "h1":
		lines = append(lines, fmt.Sprintf("leading = HankelH1(%s,%s) ~ sqrt(2/(pi*%s))*exp(i*(%s))", nu, z, z, omega))
	case "h2":
		lines = append(lines, fmt.Sprintf("leading = HankelH2(%s,%s) ~ sqrt(2/(pi*%s))*exp(-i*(%s))", nu, z, z, omega))
	case "i":
		lines = append(lines, fmt.Sprintf("leading = BesselI(%s,%s) ~ exp(%s)/sqrt(2*pi*%s)", nu, z, z, z))
	case "k":
		lines = append(lines, fmt.Sprintf("leading = BesselK(%s,%s) ~ sqrt(pi/(2*%s))*exp(-%s)", nu, z, z, z))
	default:
		return "", fmt.Errorf("unsupported Bessel asymptotic kind %q", kindRaw)
	}
	lines = append(lines, "source = NIST DLMF 10.17 and 10.40")
	return strings.Join(lines, "\n"), nil
}

// BesselZeroDataString reports the symbolic zero notation and main source
// constraints for cylinder Bessel zeros without attempting numerical root work.
func BesselZeroDataString(kindRaw, orderRaw string) (string, error) {
	kind := normalizeBesselKind(kindRaw)
	nu := trimHyperToken(orderRaw)
	if kind == "" || nu == "" {
		return "", fmt.Errorf("bessel_zero_data requires kind and order")
	}
	switch kind {
	case "j":
		return strings.Join([]string{
			"family = BesselJ zeros",
			fmt.Sprintf("zeros = j_{%s,n}, n=1,2,... are the positive real zeros of BesselJ(%s,z)", nu, nu),
			"multiplicity = positive zeros are simple under the standard real-order hypotheses",
			"interlacing = zeros of J_nu and J_(nu+1) interlace in the classical range",
			"source = NIST DLMF 10.21",
		}, "\n"), nil
	case "y":
		return strings.Join([]string{
			"family = BesselY zeros",
			fmt.Sprintf("zeros = y_{%s,n}, n=1,2,... are the positive real zeros of BesselY(%s,z)", nu, nu),
			"multiplicity = positive zeros are simple under the standard real-order hypotheses",
			"interlacing = zeros of Y_nu and Y_(nu+1) interlace in the classical range",
			"source = NIST DLMF 10.21",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("Bessel zero metadata currently supports J and Y")
	}
}

// SphericalBesselDataString returns definitions and identities for spherical
// and modified spherical Bessel functions.
func SphericalBesselDataString(kindRaw, orderRaw, zRaw string) (string, error) {
	kind := normalizeBesselKind(kindRaw)
	n, z := trimHyperToken(orderRaw), trimHyperToken(zRaw)
	if kind == "" || n == "" || z == "" {
		return "", fmt.Errorf("spherical_bessel_data requires kind, order, and argument")
	}
	pref := fmt.Sprintf("sqrt(pi/(2*%s))", z)
	switch kind {
	case "j":
		return strings.Join([]string{
			"family = spherical Bessel j_n",
			fmt.Sprintf("definition = SphericalBesselJ(%s,%s) = %s*BesselJ(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("ode = %s^2*w'' + 2*%s*w' + (%s^2 - %s*(%s+1))*w = 0", z, z, z, n, n),
			fmt.Sprintf("connection = SphericalHankelH1(%s,%s) = SphericalBesselJ(%s,%s) + i*SphericalBesselY(%s,%s)", n, z, n, z, n, z),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "y":
		return strings.Join([]string{
			"family = spherical Bessel y_n",
			fmt.Sprintf("definition = SphericalBesselY(%s,%s) = %s*BesselY(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("ode = %s^2*w'' + 2*%s*w' + (%s^2 - %s*(%s+1))*w = 0", z, z, z, n, n),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "h1":
		return strings.Join([]string{
			"family = spherical Hankel h_n^(1)",
			fmt.Sprintf("definition = SphericalHankelH1(%s,%s) = %s*HankelH1(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("connection = SphericalHankelH1(%s,%s) = SphericalBesselJ(%s,%s) + i*SphericalBesselY(%s,%s)", n, z, n, z, n, z),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "h2":
		return strings.Join([]string{
			"family = spherical Hankel h_n^(2)",
			fmt.Sprintf("definition = SphericalHankelH2(%s,%s) = %s*HankelH2(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("connection = SphericalHankelH2(%s,%s) = SphericalBesselJ(%s,%s) - i*SphericalBesselY(%s,%s)", n, z, n, z, n, z),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "i", "i1":
		return strings.Join([]string{
			"family = modified spherical Bessel i_n^(1)",
			fmt.Sprintf("definition = SphericalBesselI1(%s,%s) = %s*BesselI(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("ode = %s^2*w'' + 2*%s*w' - (%s^2 + %s*(%s+1))*w = 0", z, z, z, n, n),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "i2":
		return strings.Join([]string{
			"family = modified spherical Bessel i_n^(2)",
			fmt.Sprintf("definition = SphericalBesselI2(%s,%s) = %s*BesselI(-%s-1/2,%s)", n, z, pref, n, z),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	case "k":
		return strings.Join([]string{
			"family = modified spherical Bessel k_n",
			fmt.Sprintf("definition = SphericalBesselK(%s,%s) = %s*BesselK(%s+1/2,%s)", n, z, pref, n, z),
			fmt.Sprintf("ode = %s^2*w'' + 2*%s*w' - (%s^2 + %s*(%s+1))*w = 0", z, z, z, n, n),
			"source = NIST DLMF 10.47",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported spherical Bessel kind %q", kindRaw)
	}
}

// KelvinFunctionDataString returns the defining complex Bessel links and ODEs
// for ber, bei, ker, and kei.
func KelvinFunctionDataString(kindRaw, orderRaw, xRaw string) (string, error) {
	kind := normalizeBesselKind(kindRaw)
	nu, x := trimHyperToken(orderRaw), trimHyperToken(xRaw)
	if kind == "" || nu == "" || x == "" {
		return "", fmt.Errorf("kelvin_data requires kind, order, and argument")
	}
	header := []string{
		"family = Kelvin functions",
		fmt.Sprintf("argument_assumption = %s >= 0 on the real axis; principal continuation inherits the Bessel branch conventions", x),
		fmt.Sprintf("complex_ber_bei = KelvinBer(%s,%s) + i*KelvinBei(%s,%s) = BesselJ(%s,%s*exp(3*pi*i/4))", nu, x, nu, x, nu, x),
		fmt.Sprintf("complex_ker_kei = KelvinKer(%s,%s) + i*KelvinKei(%s,%s) = exp(-%s*pi*i/2)*BesselK(%s,%s*exp(pi*i/4))", nu, x, nu, x, nu, nu, x),
		fmt.Sprintf("second_order_complex_ode = %s^2*w'' + %s*w' - (i*%s^2 + %s^2)*w = 0 for ber+i*bei and ker+i*kei", x, x, x, nu),
		"fourth_order_real_ode = x^4*w'''' + 2*x^3*w''' - (1+2*nu^2)*(x^2*w''-x*w') + (nu^4-4*nu^2+x^4)*w = 0",
	}
	switch kind {
	case "ber":
		header = append(header, fmt.Sprintf("function = KelvinBer(%s,%s)", nu, x))
	case "bei":
		header = append(header, fmt.Sprintf("function = KelvinBei(%s,%s)", nu, x))
	case "ker":
		header = append(header, fmt.Sprintf("function = KelvinKer(%s,%s)", nu, x))
	case "kei":
		header = append(header, fmt.Sprintf("function = KelvinKei(%s,%s)", nu, x))
	case "all":
		header = append(header, fmt.Sprintf("functions = KelvinBer/KelvinBei/KelvinKer/KelvinKei of order %s at %s", nu, x))
	default:
		return "", fmt.Errorf("unsupported Kelvin kind %q", kindRaw)
	}
	header = append(header, "source = NIST DLMF 10.61")
	return strings.Join(header, "\n"), nil
}

// HankelTransformDataString returns the NIST self-reciprocal Hankel transform
// convention from DLMF 10.22(v).
func HankelTransformDataString(orderRaw string) (string, error) {
	nu := trimHyperToken(orderRaw)
	if nu == "" {
		return "", fmt.Errorf("hankel_transform_data requires order")
	}
	return strings.Join([]string{
		"transform = Hankel/Bessel transform",
		fmt.Sprintf("forward = g(y) = int_0^inf f(x)*BesselJ(%s,x*y)*(x*y)^(1/2) dx", nu),
		fmt.Sprintf("inverse = f(y) = int_0^inf g(x)*BesselJ(%s,x*y)*(x*y)^(1/2) dx", nu),
		"conditions = sufficient L1 conditions depend on Re(nu), with an additional near-zero weighted condition when -1 < Re(nu) < -1/2",
		"source = NIST DLMF 10.22.76-10.22.77",
	}, "\n"), nil
}

func normalizeBesselKind(kind string) string {
	k := normalizeHyperKey(kind)
	k = strings.ReplaceAll(k, "_", "")
	switch k {
	case "besselj", "j", "jn":
		return "j"
	case "bessely", "y", "yn", "weber":
		return "y"
	case "hankelh1", "hankel1", "besselh1", "h1", "hankelfirst":
		return "h1"
	case "hankelh2", "hankel2", "besselh2", "h2", "hankelsecond":
		return "h2"
	case "besseli", "i", "modifiedi":
		return "i"
	case "besselk", "k", "modifiedk":
		return "k"
	case "i1", "sphericali1", "modifiedsphericali1":
		return "i1"
	case "i2", "sphericali2", "modifiedsphericali2":
		return "i2"
	case "ber", "kelvinber":
		return "ber"
	case "bei", "kelvinbei":
		return "bei"
	case "ker", "kelvinker":
		return "ker"
	case "kei", "kelvinkei":
		return "kei"
	case "all":
		return "all"
	default:
		return k
	}
}

func besselFunctionName(kind string) (string, bool) {
	switch kind {
	case "j":
		return "BesselJ", true
	case "y":
		return "BesselY", true
	case "h1":
		return "HankelH1", true
	case "h2":
		return "HankelH2", true
	case "i":
		return "BesselI", true
	case "k":
		return "BesselK", true
	default:
		return "", false
	}
}

func besselKindModified(kind string) bool {
	return kind == "i" || kind == "k"
}
