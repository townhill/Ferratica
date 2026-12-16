package polynomial

import (
	"fmt"
	"strings"
)

// EllipticIntegralDataString returns NIST-backed symbolic data for Legendre
// elliptic integrals. It is an identity/metadata layer, not a numeric evaluator.
func EllipticIntegralDataString(kind string) (string, error) {
	switch ellipticKey(kind) {
	case "all", "legendre":
		return strings.Join([]string{
			"family = Legendre elliptic integrals",
			"incomplete = EllipticF(phi,k), EllipticE(phi,k), EllipticPi(phi,alpha^2,k), EllipticD(phi,k)",
			"complete = EllipticK(k)=EllipticF(pi/2,k), EllipticE(k)=EllipticE(pi/2,k), EllipticPi(alpha^2,k)=EllipticPi(pi/2,alpha^2,k)",
			"complementary_modulus = kprime = sqrt(1-k^2)",
			"branch_policy = principal square roots; Pi uses Cauchy principal value when its path pole is interior",
			"source = NIST DLMF Chapter 19, Sections 19.1-19.4",
		}, "\n"), nil
	case "f", "ellipticf", "first", "incomplete_first":
		return strings.Join([]string{
			"name = EllipticF(phi,k)",
			"definition = int_0^phi dtheta/sqrt(1-k^2*sin(theta)^2)",
			"t_form = int_0^sin(phi) dt/(sqrt(1-t^2)*sqrt(1-k^2*t^2))",
			"complete_case = EllipticK(k)=EllipticF(pi/2,k)",
			"d_dphi = 1/sqrt(1-k^2*sin(phi)^2)",
			"d_dk = (EllipticE(phi,k)-(1-k^2)*EllipticF(phi,k))/(k*(1-k^2)) - k*sin(phi)*cos(phi)/((1-k^2)*sqrt(1-k^2*sin(phi)^2))",
			"source = NIST DLMF 19.2.4, 19.2.8, 19.4.5",
		}, "\n"), nil
	case "k", "elliptick", "complete_first":
		return strings.Join([]string{
			"name = EllipticK(k)",
			"definition = EllipticK(k)=EllipticF(pi/2,k)",
			"d_dk = (EllipticE(k)-(1-k^2)*EllipticK(k))/(k*(1-k^2))",
			"complementary = EllipticK'(k)=EllipticK(sqrt(1-k^2))",
			"source = NIST DLMF 19.2.8, 19.2.9, 19.4.1",
		}, "\n"), nil
	case "e", "elliptice", "second", "incomplete_second":
		return strings.Join([]string{
			"name = EllipticE(phi,k) / EllipticE(k)",
			"incomplete_definition = int_0^phi sqrt(1-k^2*sin(theta)^2) dtheta",
			"complete_case = EllipticE(k)=EllipticE(pi/2,k)",
			"d_dphi = sqrt(1-k^2*sin(phi)^2)",
			"d_dk_complete = (EllipticE(k)-EllipticK(k))/k",
			"d_dk_incomplete = (EllipticE(phi,k)-EllipticF(phi,k))/k",
			"source = NIST DLMF 19.2.5, 19.2.8, 19.4.2, 19.4.6",
		}, "\n"), nil
	case "d", "ellipticd":
		return strings.Join([]string{
			"name = EllipticD(phi,k)",
			"definition = int_0^phi sin(theta)^2/sqrt(1-k^2*sin(theta)^2) dtheta",
			"identity = EllipticD(phi,k)=(EllipticF(phi,k)-EllipticE(phi,k))/k^2",
			"complete_case = EllipticD(k)=(EllipticK(k)-EllipticE(k))/k^2",
			"source = NIST DLMF 19.2.6, 19.2.8",
		}, "\n"), nil
	case "pi", "ellipticpi", "third":
		return strings.Join([]string{
			"name = EllipticPi(phi,alpha^2,k)",
			"definition = int_0^phi dtheta/((1-alpha^2*sin(theta)^2)*sqrt(1-k^2*sin(theta)^2))",
			"complete_case = EllipticPi(alpha^2,k)=EllipticPi(pi/2,alpha^2,k)",
			"d_dphi = 1/((1-alpha^2*sin(phi)^2)*sqrt(1-k^2*sin(phi)^2))",
			"d_dk_complete = k*(EllipticE(k)-(1-k^2)*EllipticPi(alpha^2,k))/((1-k^2)*(k^2-alpha^2))",
			"source = NIST DLMF 19.2.7, 19.2.8, 19.4.4, 19.4.7",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported elliptic integral kind %q", kind)
	}
}

// CarlsonIntegralDataString returns definitions for Carlson symmetric
// elliptic integrals, the canonical normalization layer for elliptic integrals.
func CarlsonIntegralDataString(kind string) (string, error) {
	switch ellipticKey(kind) {
	case "all", "carlson":
		return strings.Join([]string{
			"family = Carlson symmetric elliptic integrals",
			"members = CarlsonRC(x,y), CarlsonRF(x,y,z), CarlsonRD(x,y,z), CarlsonRJ(x,y,z,p), CarlsonRG(x,y,z)",
			"role = symmetric normalization for elliptic integrals of the first, second, and third kinds",
			"source = NIST DLMF 19.1.3 and 19.2(iv)",
		}, "\n"), nil
	case "rc", "carlsonrc":
		return strings.Join([]string{
			"name = CarlsonRC(x,y)",
			"definition = (1/2)*int_0^infty dt/(sqrt(t+x)*(t+y))",
			"positive_x_y_x_lt_y = arctan(sqrt((y-x)/x))/sqrt(y-x)",
			"positive_y_lt_x = arctanh(sqrt((x-y)/x))/sqrt(x-y)",
			"principal_value = used for y<0",
			"source = NIST DLMF 19.2.17-19.2.22",
		}, "\n"), nil
	case "rf", "carlsonrf":
		return "name = CarlsonRF(x,y,z)\nrole = symmetric first-kind elliptic integral, symmetric in x,y,z\nsource = NIST DLMF 19.1.3", nil
	case "rd", "carlsonrd":
		return "name = CarlsonRD(x,y,z)\nrole = degenerate symmetric third-kind integral\nsource = NIST DLMF 19.1.3", nil
	case "rj", "carlsonrj":
		return "name = CarlsonRJ(x,y,z,p)\nrole = symmetric third-kind elliptic integral\nsource = NIST DLMF 19.1.3", nil
	case "rg", "carlsonrg":
		return "name = CarlsonRG(x,y,z)\nrole = symmetric second-kind elliptic integral\nsource = NIST DLMF 19.1.3", nil
	default:
		return "", fmt.Errorf("unsupported Carlson integral kind %q", kind)
	}
}

func ThetaFunctionDataString(which string) (string, error) {
	switch ellipticKey(which) {
	case "all", "theta":
		return strings.Join([]string{
			"family = Jacobi theta functions theta_j(z|tau)=theta_j(z,q), q=exp(i*pi*tau), Im(tau)>0",
			"theta_1 = 2*sum_{n>=0} (-1)^n*q^((n+1/2)^2)*sin((2n+1)z)",
			"theta_2 = 2*sum_{n>=0} q^((n+1/2)^2)*cos((2n+1)z)",
			"theta_3 = 1+2*sum_{n>=1} q^(n^2)*cos(2*n*z)",
			"theta_4 = 1+2*sum_{n>=1} (-1)^n*q^(n^2)*cos(2*n*z)",
			"periodicity = theta_j are entire in z and quasi-periodic on z -> z+(m+n*tau)*pi",
			"source = NIST DLMF 20.1 and 20.2.1-20.2.9",
		}, "\n"), nil
	case "1", "theta1", "theta_1":
		return "name = theta_1(z|tau)\nseries = 2*sum_{n>=0} (-1)^n*q^((n+1/2)^2)*sin((2n+1)z)\nparity = odd\nzeros = z=(m+n*tau)*pi\nsource = NIST DLMF 20.2.1, 20.2(iv)", nil
	case "2", "theta2", "theta_2":
		return "name = theta_2(z|tau)\nseries = 2*sum_{n>=0} q^((n+1/2)^2)*cos((2n+1)z)\nparity = even\nzeros = z=(m+1/2+n*tau)*pi\nsource = NIST DLMF 20.2.2, 20.2(iv)", nil
	case "3", "theta3", "theta_3":
		return "name = theta_3(z|tau)\nseries = 1+2*sum_{n>=1} q^(n^2)*cos(2*n*z)\nparity = even\nzeros = z=(m+1/2+(n+1/2)*tau)*pi\nsource = NIST DLMF 20.2.3, 20.2(iv)", nil
	case "4", "theta4", "theta_4":
		return "name = theta_4(z|tau)\nseries = 1+2*sum_{n>=1} (-1)^n*q^(n^2)*cos(2*n*z)\nparity = even\nzeros = z=(m+(n+1/2)*tau)*pi\nsource = NIST DLMF 20.2.4, 20.2(iv)", nil
	default:
		return "", fmt.Errorf("unsupported theta selector %q", which)
	}
}

func JacobiEllipticDataString(name string) (string, error) {
	switch ellipticKey(name) {
	case "all", "jacobi":
		return strings.Join([]string{
			"family = Jacobi elliptic functions",
			"principal = JacobiSN(z,k), JacobiCN(z,k), JacobiDN(z,k)",
			"subsidiary = cd, sd, nd, dc, nc, sc, ns, ds, cs via pq=pr/qr=1/qp",
			"nome = q=exp(-pi*EllipticK(sqrt(1-k^2))/EllipticK(k))",
			"theta_links = sn, cn, dn are theta quotients with zeta=pi*z/(2*EllipticK(k))",
			"source = NIST DLMF 22.1-22.2",
		}, "\n"), nil
	case "sn", "jacobisn":
		return strings.Join([]string{
			"name = JacobiSN(z,k)",
			"theta_definition = theta_3(0,q)/theta_2(0,q)*theta_1(zeta,q)/theta_4(zeta,q)",
			"derivative = d/dz JacobiSN(z,k) = JacobiCN(z,k)*JacobiDN(z,k)",
			"identity = JacobiSN(z,k)^2 + JacobiCN(z,k)^2 = 1",
			"limits = k->0 gives sin(z); k->1 gives tanh(z)",
			"source = NIST DLMF 22.2.4, 22.5, 22.6.1, 22.13.1",
		}, "\n"), nil
	case "cn", "jacobicn":
		return strings.Join([]string{
			"name = JacobiCN(z,k)",
			"theta_definition = theta_4(0,q)/theta_2(0,q)*theta_2(zeta,q)/theta_4(zeta,q)",
			"derivative = d/dz JacobiCN(z,k) = -JacobiSN(z,k)*JacobiDN(z,k)",
			"identity = JacobiSN(z,k)^2 + JacobiCN(z,k)^2 = 1",
			"limits = k->0 gives cos(z); k->1 gives sech(z)",
			"source = NIST DLMF 22.2.5, 22.5, 22.6.1, 22.13.1",
		}, "\n"), nil
	case "dn", "jacobidn":
		return strings.Join([]string{
			"name = JacobiDN(z,k)",
			"theta_definition = theta_4(0,q)/theta_3(0,q)*theta_3(zeta,q)/theta_4(zeta,q)",
			"derivative = d/dz JacobiDN(z,k) = -k^2*JacobiSN(z,k)*JacobiCN(z,k)",
			"identity = k^2*JacobiSN(z,k)^2 + JacobiDN(z,k)^2 = 1",
			"limits = k->0 gives 1; k->1 gives sech(z)",
			"source = NIST DLMF 22.2.6, 22.5, 22.6.1, 22.13.1",
		}, "\n"), nil
	default:
		return "", fmt.Errorf("unsupported Jacobi elliptic function %q", name)
	}
}

func JacobiEllipticIdentityString(name string) (string, error) {
	switch ellipticKey(name) {
	case "squares", "pythagorean", "elementary":
		return "identity_family = Jacobi square identities\nsn^2+cn^2 = 1\nk^2*sn^2+dn^2 = 1\nsource = NIST DLMF 22.6.1", nil
	case "derivatives", "diff":
		return "identity_family = Jacobi z-derivatives\nd/dz sn(z,k)=cn(z,k)*dn(z,k)\nd/dz cn(z,k)=-sn(z,k)*dn(z,k)\nd/dz dn(z,k)=-k^2*sn(z,k)*cn(z,k)\nsource = NIST DLMF 22.13.1", nil
	case "double", "double_argument":
		return strings.Join([]string{
			"identity_family = Jacobi double argument",
			"sn(2z,k)=2*sn(z,k)*cn(z,k)*dn(z,k)/(1-k^2*sn(z,k)^4)",
			"cn(2z,k)=(cn(z,k)^2-sn(z,k)^2*dn(z,k)^2)/(1-k^2*sn(z,k)^4)",
			"dn(2z,k)=(dn(z,k)^2-k^2*sn(z,k)^2*cn(z,k)^2)/(1-k^2*sn(z,k)^4)",
			"source = NIST DLMF 22.6.5",
		}, "\n"), nil
	case "theta", "theta_relation":
		return "identity_family = Jacobi-theta quotients\nzeta = pi*z/(2*EllipticK(k)); q=exp(-pi*K'(k)/K(k)); sn/cn/dn are theta quotients\nsource = NIST DLMF 22.2.1-22.2.6", nil
	default:
		return "", fmt.Errorf("unsupported Jacobi elliptic identity %q", name)
	}
}

func WeierstrassDataString(name string) (string, error) {
	switch ellipticKey(name) {
	case "all", "weierstrass":
		return strings.Join([]string{
			"family = Weierstrass elliptic functions",
			"functions = WeierstrassP(z;g2,g3), WeierstrassZeta(z;g2,g3), WeierstrassSigma(z;g2,g3)",
			"lattice = L={2*m*omega1+2*n*omega3 : m,n in Z}, Im(omega3/omega1)>0",
			"invariants = g2=60*sum_{w in L\\{0}} w^(-4), g3=140*sum_{w in L\\{0}} w^(-6)",
			"differential_equation = WeierstrassP'(z)^2 = 4*WeierstrassP(z)^3 - g2*WeierstrassP(z) - g3",
			"source = NIST DLMF 23.1-23.3",
		}, "\n"), nil
	case "p", "wp", "weierstrassp":
		return "name = WeierstrassP(z;g2,g3)\ndefinition = 1/z^2 + sum_{w in L\\{0}}(1/(z-w)^2-1/w^2)\nperiodicity = P(z+2*omega_j)=P(z)\nderivative_equation = P'(z)^2=4*P(z)^3-g2*P(z)-g3\nsource = NIST DLMF 23.2.4, 23.2.9, 23.3.10", nil
	case "zeta", "weierstrasszeta":
		return "name = WeierstrassZeta(z;g2,g3)\ndefinition = 1/z + sum_{w in L\\{0}}(1/(z-w)+1/w+z/w^2)\nrelation = WeierstrassP(z) = -d/dz WeierstrassZeta(z)\nquasi_periodicity = zeta(z+2*omega_j)=zeta(z)+2*eta_j\nsource = NIST DLMF 23.2.5, 23.2.7, 23.2.11", nil
	case "sigma", "weierstrasssigma":
		return "name = WeierstrassSigma(z;g2,g3)\ndefinition = z*prod_{w in L\\{0}}((1-z/w)*exp(z/w+z^2/(2*w^2)))\nrelation = WeierstrassZeta(z)=sigma'(z)/sigma(z)\nzeros = simple zeros at lattice points\nsource = NIST DLMF 23.2.6, 23.2.8, 23.2.15", nil
	default:
		return "", fmt.Errorf("unsupported Weierstrass selector %q", name)
	}
}

func WeierstrassInvariantsString(g2, g3 string) (string, error) {
	g2 = strings.TrimSpace(g2)
	g3 = strings.TrimSpace(g3)
	if g2 == "" || g3 == "" {
		return "", fmt.Errorf("g2 and g3 must be nonempty")
	}
	return strings.Join([]string{
		"weierstrass_invariants = g2=" + g2 + ", g3=" + g3,
		"cubic = 4*x^3 - (" + g2 + ")*x - (" + g3 + ")",
		"roots = e1,e2,e3 are the roots of 4*x^3-g2*x-g3",
		"discriminant = (" + g2 + ")^3 - 27*(" + g3 + ")^2",
		"nonsingular_condition = discriminant != 0",
		"differential_equation = WeierstrassP'(z)^2 = 4*WeierstrassP(z)^3 - (" + g2 + ")*WeierstrassP(z) - (" + g3 + ")",
		"source = NIST DLMF 23.3.1-23.3.12",
	}, "\n"), nil
}

func ModularFunctionDataString(name string) (string, error) {
	switch ellipticKey(name) {
	case "all", "modular":
		return strings.Join([]string{
			"family = elliptic modular functions",
			"nome = q=exp(i*pi*tau), Im(tau)>0",
			"lambda(tau) = theta_2(0,q)^4/theta_3(0,q)^4",
			"KleinJ(tau) = (theta_2(0,q)^8+theta_3(0,q)^8+theta_4(0,q)^8)^3/(54*theta_1'(0,q)^8)",
			"DedekindEta(tau) = (theta_1'(0,q)/2)^(1/3) = q^(1/12)*prod_{n>=1}(1-q^(2n))",
			"source = NIST DLMF 23.15.1-23.17.8",
		}, "\n"), nil
	case "lambda", "modularlambda":
		return "name = ModularLambda(tau)\ndefinition = theta_2(0,q)^4/theta_3(0,q)^4\nspecial_values = lambda(i)=1/2; lambda(exp(pi*i/3))=exp(pi*i/3)\nproduct = 16*q*prod_{n>=1}((1+q^(2n))/(1+q^(2n-1)))^8\nsource = NIST DLMF 23.15.6, 23.17.1, 23.17.7", nil
	case "j", "kleinj", "klein_j":
		return "name = KleinJ(tau)\ndefinition = (theta_2(0,q)^8+theta_3(0,q)^8+theta_4(0,q)^8)^3/(54*theta_1'(0,q)^8)\nspecial_values = J(i)=1; J(exp(pi*i/3))=0\nq_series = 1728*J(tau)=q^(-2)+744+196884*q^2+21493760*q^4+...\nsource = NIST DLMF 23.15.7, 23.17.2, 23.17.5", nil
	case "eta", "dedekindeta", "dedekind_eta":
		return "name = DedekindEta(tau)\ndefinition = (theta_1'(0,q)/2)^(1/3)\nproduct = q^(1/12)*prod_{n>=1}(1-q^(2n))\nbranch = cube-root branch chosen to match q^(1/12) product\nsource = NIST DLMF 23.15.9, 23.17.8", nil
	default:
		return "", fmt.Errorf("unsupported modular function %q", name)
	}
}

func EllipticCurveWeierstrassLinkString(a, b string) (string, error) {
	a = strings.TrimSpace(a)
	b = strings.TrimSpace(b)
	if a == "" || b == "" {
		return "", fmt.Errorf("curve coefficients must be nonempty")
	}
	return strings.Join([]string{
		"curve = y^2 = x^3 + (" + a + ")*x + (" + b + ")",
		"weierstrass_uniformization = x = WeierstrassP(z; g2, g3), y = (1/2)*WeierstrassPPrime(z; g2, g3)",
		"matching_invariants = g2 = -4*(" + a + "), g3 = -4*(" + b + ")",
		"weierstrass_equation = WeierstrassPPrime(z)^2 = 4*WeierstrassP(z)^3 - g2*WeierstrassP(z) - g3",
		"curve_discriminant = -16*(4*(" + a + ")^3 + 27*(" + b + ")^2)",
		"nonsingular_condition = 4*a^3 + 27*b^2 != 0",
		"source = NIST DLMF 23.3.10 plus short Weierstrass elliptic-curve normalization",
	}, "\n"), nil
}

func ellipticKey(s string) string {
	s = strings.ToLower(strings.Trim(strings.TrimSpace(s), `"'`))
	repl := strings.NewReplacer(" ", "_", "-", "_", ".", "", "(", "", ")", "")
	return repl.Replace(s)
}
