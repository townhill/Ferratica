package polynomial

import (
	"fmt"
	"sort"
	"strings"
)

type specialFunctionRegistryEntry struct {
	Canonical  string
	Family     string
	Aliases    []string
	Arity      string
	ODE        []string
	Series     []string
	Derivative []string
	Recurrence []string
	Wronskian  []string
	Connection []string
	Branch     []string
	Asymptotic []string
	Transform  []string
	Relation   []string
	Source     []string
}

var specialFunctionRegistryEntries = []specialFunctionRegistryEntry{
	{
		Canonical: "BesselJ", Family: "Bessel cylinder", Aliases: []string{"besselj", "bessel_j", "J"},
		Arity:      "BesselJ(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' + (z^2-nu^2)*w = 0"},
		Series:     []string{"J_nu(z)=((z)/2)^nu*sum_{k>=0}(-1)^k*((z^2/4)^k)/(k!*Gamma(nu+k+1))"},
		Derivative: []string{"d/dz J_nu(z) = (J_(nu-1)(z)-J_(nu+1)(z))/2"},
		Recurrence: []string{"J_(nu-1)(z)+J_(nu+1)(z)=(2*nu/z)*J_nu(z)"},
		Wronskian:  []string{"W(J_nu,Y_nu)=2/(pi*z)"},
		Branch:     []string{"principal branch uses (z/2)^nu; J_n is entire for integer n"},
		Asymptotic: []string{"J_nu(z) ~ sqrt(2/(pi*z))*cos(z-nu*pi/2-pi/4)"},
		Source:     []string{"NIST DLMF 10.2, 10.4, 10.5, 10.6, 10.17"},
	},
	{
		Canonical: "BesselY", Family: "Bessel cylinder", Aliases: []string{"bessely", "bessel_y", "Y", "Weber"},
		Arity:      "BesselY(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' + (z^2-nu^2)*w = 0"},
		Derivative: []string{"d/dz Y_nu(z) = (Y_(nu-1)(z)-Y_(nu+1)(z))/2"},
		Recurrence: []string{"Y_(nu-1)(z)+Y_(nu+1)(z)=(2*nu/z)*Y_nu(z)"},
		Wronskian:  []string{"W(J_nu,Y_nu)=2/(pi*z)"},
		Connection: []string{"Y_nu(z)=(J_nu(z)*cos(pi*nu)-J_(-nu)(z))/sin(pi*nu), with limiting values at integer nu"},
		Branch:     []string{"principal branch has cut (-infinity,0]"},
		Asymptotic: []string{"Y_nu(z) ~ sqrt(2/(pi*z))*sin(z-nu*pi/2-pi/4)"},
		Source:     []string{"NIST DLMF 10.2, 10.4, 10.5, 10.6, 10.17"},
	},
	{
		Canonical: "HankelH1", Family: "Bessel cylinder", Aliases: []string{"hankelh1", "hankel_h1", "hankel1", "besselh1", "bessel_h1", "H1"},
		Arity:      "HankelH1(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' + (z^2-nu^2)*w = 0"},
		Derivative: []string{"d/dz H1_nu(z) = (H1_(nu-1)(z)-H1_(nu+1)(z))/2"},
		Recurrence: []string{"H1_(nu-1)(z)+H1_(nu+1)(z)=(2*nu/z)*H1_nu(z)"},
		Wronskian:  []string{"W(HankelH1_nu,HankelH2_nu)=-4*i/(pi*z)"},
		Connection: []string{"HankelH1(nu,z)=BesselJ(nu,z)+i*BesselY(nu,z)"},
		Branch:     []string{"principal branch has cut (-infinity,0]"},
		Asymptotic: []string{"HankelH1(nu,z) ~ sqrt(2/(pi*z))*exp(i*(z-nu*pi/2-pi/4))"},
		Source:     []string{"NIST DLMF 10.2, 10.4, 10.5, 10.6, 10.17"},
	},
	{
		Canonical: "HankelH2", Family: "Bessel cylinder", Aliases: []string{"hankelh2", "hankel_h2", "hankel2", "besselh2", "bessel_h2", "H2"},
		Arity:      "HankelH2(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' + (z^2-nu^2)*w = 0"},
		Derivative: []string{"d/dz H2_nu(z) = (H2_(nu-1)(z)-H2_(nu+1)(z))/2"},
		Recurrence: []string{"H2_(nu-1)(z)+H2_(nu+1)(z)=(2*nu/z)*H2_nu(z)"},
		Wronskian:  []string{"W(HankelH1_nu,HankelH2_nu)=-4*i/(pi*z)"},
		Connection: []string{"HankelH2(nu,z)=BesselJ(nu,z)-i*BesselY(nu,z)"},
		Branch:     []string{"principal branch has cut (-infinity,0]"},
		Asymptotic: []string{"HankelH2(nu,z) ~ sqrt(2/(pi*z))*exp(-i*(z-nu*pi/2-pi/4))"},
		Source:     []string{"NIST DLMF 10.2, 10.4, 10.5, 10.6, 10.17"},
	},
	{
		Canonical: "BesselI", Family: "modified Bessel", Aliases: []string{"besseli", "bessel_i", "I"},
		Arity:      "BesselI(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' - (z^2+nu^2)*w = 0"},
		Series:     []string{"I_nu(z)=((z)/2)^nu*sum_{k>=0}((z^2/4)^k)/(k!*Gamma(nu+k+1))"},
		Derivative: []string{"d/dz I_nu(z) = (I_(nu-1)(z)+I_(nu+1)(z))/2"},
		Recurrence: []string{"I_(nu-1)(z)-I_(nu+1)(z)=(2*nu/z)*I_nu(z)"},
		Branch:     []string{"principal branch uses the Bessel cut convention"},
		Asymptotic: []string{"I_nu(z) ~ exp(z)/sqrt(2*pi*z)"},
		Source:     []string{"NIST DLMF 10.25, 10.29, 10.40"},
	},
	{
		Canonical: "BesselK", Family: "modified Bessel", Aliases: []string{"besselk", "bessel_k", "K"},
		Arity:      "BesselK(nu,z)",
		ODE:        []string{"z^2*w'' + z*w' - (z^2+nu^2)*w = 0"},
		Derivative: []string{"d/dz K_nu(z) = -(K_(nu-1)(z)+K_(nu+1)(z))/2"},
		Recurrence: []string{"K_(nu+1)(z)=K_(nu-1)(z)+(2*nu/z)*K_nu(z)"},
		Branch:     []string{"principal branch has cut (-infinity,0]"},
		Asymptotic: []string{"K_nu(z) ~ sqrt(pi/(2*z))*exp(-z)"},
		Source:     []string{"NIST DLMF 10.25, 10.29, 10.40"},
	},
	{
		Canonical: "StruveH", Family: "Struve and modified Struve", Aliases: []string{"struveh", "struve_h", "StruveH"},
		Arity:      "StruveH(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))"},
		Series:     []string{"StruveH(nu,z)=(z/2)^(nu+1)*sum_{n>=0} (-1)^n*(z/2)^(2n)/(Gamma(n+3/2)*Gamma(n+nu+3/2))"},
		Derivative: []string{"d/dz StruveH(nu,z)=(StruveH(nu-1,z)-StruveH(nu+1,z)+(z/2)^nu/(sqrt(pi)*Gamma(nu+3/2)))/2"},
		Recurrence: []string{"StruveH(nu-1,z)+StruveH(nu+1,z)=(2*nu/z)*StruveH(nu,z)+(z/2)^nu/(sqrt(pi)*Gamma(nu+3/2))"},
		Connection: []string{"StruveK(nu,z)=StruveH(nu,z)-BesselY(nu,z)"},
		Relation:   []string{"StruveH(-n-1/2,z)=(-1)^n*BesselJ(n+1/2,z)", "StruveH(1/2,z)=sqrt(2/(pi*z))*(1-cos(z))", "StruveH(-1/2,z)=sqrt(2/(pi*z))*sin(z)"},
		Branch:     []string{"principal values use the principal power (z/2)^(nu+1); z^(-nu-1)*StruveH(nu,z) is entire in z and nu"},
		Asymptotic: []string{"large-|z| fixed-nu behavior follows from StruveK(nu,z)=StruveH(nu,z)-BesselY(nu,z) and the NIST K_nu expansion"},
		Transform:  []string{"integral_0^1 (1-t^2)^(nu-1/2)*sin(z*t) dt representation holds for Re nu > -1/2"},
		Source:     []string{"NIST DLMF 11.2, 11.4, 11.5, 11.6, 11.7"},
	},
	{
		Canonical: "StruveK", Family: "Struve and modified Struve", Aliases: []string{"struvek", "struve_k", "StruveK"},
		Arity:      "StruveK(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))"},
		Series:     []string{"StruveK(nu,z)=StruveH(nu,z)-BesselY(nu,z)"},
		Derivative: []string{"d/dz StruveK(nu,z)=d/dz StruveH(nu,z)-(BesselY(nu-1,z)-BesselY(nu+1,z))/2"},
		Connection: []string{"StruveK(nu,z)=StruveH(nu,z)-BesselY(nu,z)"},
		Relation:   []string{"StruveK(n+1/2,z) has the finite polynomial form from NIST 11.4.1"},
		Branch:     []string{"principal values inherit the BesselY cut and the StruveH principal power"},
		Asymptotic: []string{"StruveK(nu,z) ~ (1/pi)*sum_{k>=0} Gamma(k+1/2)*(z/2)^(nu-2k-1)/Gamma(nu+1/2-k), |ph z| <= pi-delta"},
		Transform:  []string{"StruveK(nu,z)=2*(z/2)^nu/(sqrt(pi)*Gamma(nu+1/2))*int_0^infinity exp(-z*t)*(1+t^2)^(nu-1/2) dt, Re z>0"},
		Source:     []string{"NIST DLMF 11.2, 11.4, 11.5, 11.6"},
	},
	{
		Canonical: "ModifiedStruveL", Family: "Struve and modified Struve", Aliases: []string{"struvel", "modifiedstruvel", "modified_struve_l", "StruveL"},
		Arity:      "ModifiedStruveL(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' - (1+nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))"},
		Series:     []string{"ModifiedStruveL(nu,z)=(z/2)^(nu+1)*sum_{n>=0} (z/2)^(2n)/(Gamma(n+3/2)*Gamma(n+nu+3/2))"},
		Derivative: []string{"d/dz ModifiedStruveL(nu,z)=(ModifiedStruveL(nu-1,z)+ModifiedStruveL(nu+1,z)+(z/2)^nu/(sqrt(pi)*Gamma(nu+3/2)))/2"},
		Recurrence: []string{"ModifiedStruveL(nu-1,z)-ModifiedStruveL(nu+1,z)=(2*nu/z)*ModifiedStruveL(nu,z)+(z/2)^nu/(sqrt(pi)*Gamma(nu+3/2))"},
		Connection: []string{"ModifiedStruveL(nu,z)=-i*exp(-pi*i*nu/2)*StruveH(nu,i*z)", "ModifiedStruveM(nu,z)=ModifiedStruveL(nu,z)-BesselI(nu,z)"},
		Relation:   []string{"ModifiedStruveL(-n-1/2,z)=BesselI(n+1/2,z)", "ModifiedStruveL(1/2,z)=sqrt(2/(pi*z))*(cosh(z)-1)", "ModifiedStruveL(-1/2,z)=sqrt(2/(pi*z))*sinh(z)"},
		Branch:     []string{"principal values use the principal power (z/2)^(nu+1); z^(-nu-1)*ModifiedStruveL(nu,z) is entire in z and nu"},
		Asymptotic: []string{"large-|z| fixed-nu behavior follows from ModifiedStruveM(nu,z)=ModifiedStruveL(nu,z)-BesselI(nu,z) and the NIST M_nu expansion"},
		Transform:  []string{"integral_0^(pi/2) sinh(z*cos(theta))*sin(theta)^(2*nu) dtheta representation holds for Re nu > -1/2"},
		Source:     []string{"NIST DLMF 11.2, 11.4, 11.5, 11.6, 11.7"},
	},
	{
		Canonical: "ModifiedStruveM", Family: "Struve and modified Struve", Aliases: []string{"struvem", "modifiedstruvem", "modified_struve_m", "StruveM"},
		Arity:      "ModifiedStruveM(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' - (1+nu^2/z^2)*w = (z/2)^(nu-1)/(sqrt(pi)*Gamma(nu+1/2))"},
		Series:     []string{"ModifiedStruveM(nu,z)=ModifiedStruveL(nu,z)-BesselI(nu,z)"},
		Derivative: []string{"d/dz ModifiedStruveM(nu,z)=d/dz ModifiedStruveL(nu,z)-(BesselI(nu-1,z)+BesselI(nu+1,z))/2"},
		Connection: []string{"ModifiedStruveM(nu,z)=ModifiedStruveL(nu,z)-BesselI(nu,z)"},
		Branch:     []string{"principal values inherit the modified Bessel and ModifiedStruveL conventions"},
		Asymptotic: []string{"ModifiedStruveM(nu,z) ~ (1/pi)*sum_{k>=0} (-1)^(k+1)*Gamma(k+1/2)*(z/2)^(nu-2k-1)/Gamma(nu+1/2-k), |ph z| <= pi/2-delta"},
		Transform:  []string{"ModifiedStruveM(nu,z)=-2*(z/2)^nu/(sqrt(pi)*Gamma(nu+1/2))*int_0^1 exp(-z*t)*(1-t^2)^(nu-1/2) dt"},
		Source:     []string{"NIST DLMF 11.2, 11.5, 11.6"},
	},
	{
		Canonical: "LommelSmallS", Family: "Lommel", Aliases: []string{"lommels", "lommel_s", "lommelsmalls", "smalllommel"},
		Arity:      "LommelSmallS(mu,nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = z^(mu-1)"},
		Series:     []string{"LommelSmallS(mu,nu,z)=z^(mu+1)*sum_{k>=0} (-1)^k*z^(2k)/a_(k+1)(mu,nu), a_k=prod_{m=1}^k((mu+2m-1)^2-nu^2)"},
		Derivative: []string{"d/dz LommelSmallS(mu,nu,z)=LommelSmallSPrime(mu,nu,z)"},
		Connection: []string{"general solution = LommelSmallS(mu,nu,z)+A*BesselJ(nu,z)+B*BesselY(nu,z) when mu±nu avoids odd negative integers"},
		Relation:   []string{"LommelSmallS(mu,-nu,z)=LommelSmallS(mu,nu,z)", "AngerJ and WeberE reduce to combinations of LommelSmallS(0,nu,z) and LommelSmallS(-1,nu,z)"},
		Asymptotic: []string{"LommelBigS(mu,nu,z) ~ z^(mu-1)*sum_{k>=0} (-1)^k*a_k(-mu,nu)*z^(-2k)"},
		Source:     []string{"NIST DLMF 11.9"},
	},
	{
		Canonical: "LommelBigS", Family: "Lommel", Aliases: []string{"lommelbigs", "lommel_capital_s", "biglommel"},
		Arity:      "LommelBigS(mu,nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = z^(mu-1)"},
		Series:     []string{"LommelBigS(mu,nu,z)=LommelSmallS(mu,nu,z)+2^(mu-1)*Gamma((mu+nu+1)/2)*Gamma((mu-nu+1)/2)*(sin((mu-nu)*pi/2)*BesselJ(nu,z)-cos((mu-nu)*pi/2)*BesselY(nu,z))"},
		Derivative: []string{"d/dz LommelBigS(mu,nu,z)=LommelBigSPrime(mu,nu,z)"},
		Connection: []string{"LommelBigS is the all-parameter solution of the inhomogeneous Bessel equation, using limiting forms at odd-negative resonances"},
		Relation:   []string{"LommelBigS(mu,-nu,z)=LommelBigS(mu,nu,z)"},
		Asymptotic: []string{"LommelBigS(mu,nu,z) ~ z^(mu-1)*sum_{k>=0} (-1)^k*a_k(-mu,nu)*z^(-2k), |ph z| <= pi-delta"},
		Source:     []string{"NIST DLMF 11.9"},
	},
	{
		Canonical: "AngerJ", Family: "Anger-Weber", Aliases: []string{"angerj", "anger_j"},
		Arity:      "AngerJ(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = ((z-nu)/(pi*z^2))*sin(pi*nu)"},
		Series:     []string{"AngerJ(nu,z)=cos(pi*nu/2)*S1(nu,z)+sin(pi*nu/2)*S2(nu,z), with S1,S2 Maclaurin series from NIST 11.10.10-11.10.11"},
		Derivative: []string{"d/dz AngerJ(nu,z)=(AngerJ(nu-1,z)-AngerJ(nu+1,z))/2"},
		Recurrence: []string{"AngerJ(nu-1,z)+AngerJ(nu+1,z)=(2*nu/z)*AngerJ(nu,z)-2*sin(pi*nu)/(pi*z)"},
		Connection: []string{"AngerJ(nu,z)=BesselJ(nu,z)+sin(pi*nu)*AssociatedAngerWeberA(nu,z)"},
		Relation:   []string{"AngerJ(n,z)=BesselJ(n,z), n in Z", "AngerJ(nu,-z)=AngerJ(-nu,z)", "AngerJ(nu,z)=(sin(pi*nu)/pi)*(LommelSmallS(0,nu,z)-nu*LommelSmallS(-1,nu,z))"},
		Branch:     []string{"entire in z and nu by the defining finite-interval integral"},
		Asymptotic: []string{"large-|z| asymptotics use the F_k(nu), G_k(nu) coefficient products in NIST 11.11"},
		Transform:  []string{"AngerJ(nu,z)=(1/pi)*int_0^pi cos(nu*theta-z*sin(theta)) dtheta"},
		Source:     []string{"NIST DLMF 11.10, 11.11"},
	},
	{
		Canonical: "WeberE", Family: "Anger-Weber", Aliases: []string{"webere", "weber_e"},
		Arity:      "WeberE(nu,z)",
		ODE:        []string{"w'' + (1/z)*w' + (1-nu^2/z^2)*w = -(z+nu+(z-nu)*cos(pi*nu))/(pi*z^2)"},
		Series:     []string{"WeberE(nu,z)=sin(pi*nu/2)*S1(nu,z)-cos(pi*nu/2)*S2(nu,z), with S1,S2 Maclaurin series from NIST 11.10.10-11.10.11"},
		Derivative: []string{"d/dz WeberE(nu,z)=(WeberE(nu-1,z)-WeberE(nu+1,z))/2"},
		Recurrence: []string{"WeberE(nu-1,z)+WeberE(nu+1,z)=(2*nu/z)*WeberE(nu,z)-2*(1-cos(pi*nu))/(pi*z)"},
		Connection: []string{"WeberE(nu,z)=-BesselY(nu,z)-cos(pi*nu)*AssociatedAngerWeberA(nu,z)-AssociatedAngerWeberA(-nu,z)"},
		Relation:   []string{"WeberE(nu,-z)=-WeberE(-nu,z)", "WeberE(0,z)=-StruveH(0,z)", "WeberE(1,z)=2/pi-StruveH(1,z)"},
		Branch:     []string{"entire in z and nu by the defining finite-interval integral"},
		Asymptotic: []string{"large-|z| asymptotics use the F_k(nu), G_k(nu) coefficient products in NIST 11.11"},
		Transform:  []string{"WeberE(nu,z)=(1/pi)*int_0^pi sin(nu*theta-z*sin(theta)) dtheta"},
		Source:     []string{"NIST DLMF 11.10, 11.11"},
	},
	{
		Canonical: "AssociatedAngerWeberA", Family: "Anger-Weber", Aliases: []string{"associatedangerwebera", "angerwebera", "anger_weber_a"},
		Arity:      "AssociatedAngerWeberA(nu,z)",
		Derivative: []string{"d/dz AssociatedAngerWeberA(nu,z)=AssociatedAngerWeberAPrime(nu,z)"},
		Connection: []string{"AngerJ(nu,z)=BesselJ(nu,z)+sin(pi*nu)*AssociatedAngerWeberA(nu,z)", "WeberE(nu,z)=-BesselY(nu,z)-cos(pi*nu)*AssociatedAngerWeberA(nu,z)-AssociatedAngerWeberA(-nu,z)"},
		Transform:  []string{"AssociatedAngerWeberA(nu,z)=(1/pi)*int_0^infinity exp(-nu*t-z*sinh(t)) dt, Re z>0"},
		Branch:     []string{"integral definition requires Re z>0, or Re z=0 with Re nu>0, before analytic continuation"},
		Source:     []string{"NIST DLMF 11.10"},
	},
	{
		Canonical: "Hypergeometric1F1", Family: "confluent hypergeometric", Aliases: []string{"hyp1f1", "hypergeometric1f1", "kummerm", "M"},
		Arity:      "Hypergeometric1F1(a,b,z)",
		ODE:        []string{"z*w'' + (b-z)*w' - a*w = 0"},
		Series:     []string{"M(a,b,z)=sum_{s>=0}(a)_s*z^s/((b)_s*s!)"},
		Derivative: []string{"d/dz M(a,b,z)=(a/b)*M(a+1,b+1,z)"},
		Connection: []string{"M(a,b,z)=exp(z)*M(b-a,b,-z)"},
		Branch:     []string{"M is entire in z and a, meromorphic in b; regularized M is entire in a,b,z"},
		Source:     []string{"NIST DLMF 13.2, 13.3"},
	},
	{
		Canonical: "HypergeometricU", Family: "confluent hypergeometric", Aliases: []string{"hyperu", "kummeru", "hypergeometricu", "tricomiu", "U"},
		Arity:      "HypergeometricU(a,b,z)",
		ODE:        []string{"z*w'' + (b-z)*w' - a*w = 0"},
		Derivative: []string{"d/dz U(a,b,z)=-a*U(a+1,b+1,z)"},
		Connection: []string{"U(a,b,z)=z^(1-b)*U(a-b+1,2-b,z)"},
		Branch:     []string{"principal branch has cut (-infinity,0] and U(a,b,z)~z^(-a) at infinity"},
		Wronskian:  []string{"W(regularized M(a,b,z),U(a,b,z))=-z^(-b)*exp(z)/Gamma(a)"},
		Source:     []string{"NIST DLMF 13.2, 13.3"},
	},
	{
		Canonical: "ParabolicCylinderU", Family: "parabolic cylinder", Aliases: []string{"pcfu", "pcu", "paraboliccylinderu", "parabolic_cylinder_u", "weberu"},
		Arity:      "ParabolicCylinderU(a,z)",
		ODE:        []string{"w'' - (z^2/4 + a)*w = 0"},
		Series:     []string{"U(a,z)=U(a,0)*w1(a,z)+U'(a,0)*w2(a,z), with even/odd power-series coefficients from NIST 12.4"},
		Derivative: []string{"d/dz U(a,z)=-(z/2)*U(a,z)-(a+1/2)*U(a+1,z)", "d/dz U(a,z)=(z/2)*U(a,z)-U(a-1,z)"},
		Recurrence: []string{"z*U(a,z)-U(a-1,z)+(a+1/2)*U(a+1,z)=0"},
		Wronskian:  []string{"W(U(a,z),U(a,-z))=sqrt(2*pi)/Gamma(a+1/2)"},
		Connection: []string{"U(a,z)=2^(-1/4-a/2)*exp(-z^2/4)*HypergeometricU(a/2+1/4,1/2,z^2/2)", "U(a,z)=2^(-a/2)*z^(-1/2)*WhittakerW(-a/2,1/4,z^2/2) on the stated branch"},
		Relation:   []string{"ParabolicCylinderD(nu,z)=U(-1/2-nu,z)", "U(-n-1/2,z)=exp(-z^2/4)*HermiteHe(n,z)=2^(-n/2)*exp(-z^2/4)*HermiteH(n,z/sqrt(2))", "U(1/2,z)=sqrt(pi/2)*exp(z^2/4)*erfc(z/sqrt(2))", "U(0,z)=sqrt(z/(2*pi))*BesselK(1/4,z^2/4)"},
		Branch:     []string{"principal branches are inherited from the confluent-hypergeometric and Whittaker reductions; powers of z require sector conditions"},
		Asymptotic: []string{"U(a,z) ~ exp(-z^2/4)*z^(-a-1/2)*sum_{s>=0} (-1)^s*(a+1/2)_(2s)/(s!*(2*z^2)^s) in the NIST large-z sector"},
		Source:     []string{"NIST DLMF 12.2, 12.3, 12.7, 12.8, 12.9"},
	},
	{
		Canonical: "ParabolicCylinderV", Family: "parabolic cylinder", Aliases: []string{"pcfv", "pcv", "paraboliccylinderv", "parabolic_cylinder_v", "weberv"},
		Arity:      "ParabolicCylinderV(a,z)",
		ODE:        []string{"w'' - (z^2/4 + a)*w = 0"},
		Series:     []string{"V(a,z)=V(a,0)*w1(a,z)+V'(a,0)*w2(a,z), with even/odd power-series coefficients from NIST 12.4"},
		Derivative: []string{"d/dz V(a,z)=(z/2)*V(a,z)+(a-1/2)*V(a-1,z)", "d/dz V(a,z)=V(a+1,z)-(z/2)*V(a,z)"},
		Recurrence: []string{"z*V(a,z)-V(a-1,z)+(a+1/2)*V(a+1,z)=0"},
		Wronskian:  []string{"W(U(a,z),V(a,z))=sqrt(2/pi)*Gamma(a+1/2) under the NIST normalization"},
		Connection: []string{"V(a,z) is the companion solution normalized by NIST 12.2; connection formulas express V through U(a,±z) with Gamma and sine factors"},
		Relation:   []string{"V(n+1/2,z)=sqrt(2/pi)*exp(z^2/4)*(-i)^n*HermiteHe(n,i*z)", "V(-1/2,z)=(2/sqrt(pi))*exp(z^2/4)*DawsonF(z/sqrt(2))"},
		Branch:     []string{"entire in z for fixed admissible a under the NIST normalization; Gamma factors expose parameter singularities"},
		Asymptotic: []string{"V(a,z) has the paired dominant/recessive large-z expansions tabulated in NIST 12.9"},
		Source:     []string{"NIST DLMF 12.2, 12.3, 12.7, 12.8, 12.9"},
	},
	{
		Canonical: "ParabolicCylinderD", Family: "parabolic cylinder", Aliases: []string{"pcfd", "pcd", "paraboliccylinderd", "parabolic_cylinder_d", "dnu"},
		Arity:      "ParabolicCylinderD(nu,z)",
		ODE:        []string{"w'' + (nu + 1/2 - z^2/4)*w = 0"},
		Derivative: []string{"d/dz D_nu(z)=(z/2)*D_nu(z)-D_(nu+1)(z)"},
		Recurrence: []string{"D_(nu+1)(z)-z*D_nu(z)+nu*D_(nu-1)(z)=0"},
		Connection: []string{"D_nu(z)=ParabolicCylinderU(-1/2-nu,z)"},
		Relation:   []string{"D_n(z)=exp(-z^2/4)*HermiteHe(n,z)=2^(-n/2)*exp(-z^2/4)*HermiteH(n,z/sqrt(2)) for nonnegative integer n"},
		Branch:     []string{"inherits the U(a,z) branch convention through a=-1/2-nu"},
		Asymptotic: []string{"D_nu(z) ~ exp(-z^2/4)*z^nu times the corresponding U-series after a=-1/2-nu"},
		Source:     []string{"NIST DLMF 12.2.5, 12.7, 12.8, 12.9"},
	},
	{
		Canonical: "ParabolicCylinderW", Family: "parabolic cylinder", Aliases: []string{"pcfw", "pcw", "paraboliccylinderw", "parabolic_cylinder_w", "weberw"},
		Arity:      "ParabolicCylinderW(a,z)",
		ODE:        []string{"w'' + (z^2/4 - a)*w = 0"},
		Series:     []string{"W(a,z)=W(a,0)*w1(a,z)+W'(a,0)*w2(a,z), with c_(n+2)=(a*c_n-c_(n-2)/4)/((n+1)*(n+2))"},
		Derivative: []string{"d/dz W(a,z)=ParabolicCylinderWPrime(a,z)"},
		Wronskian:  []string{"W(W(a,z),W(a,-z))=1"},
		Connection: []string{"W(a,z) is expressed as a rotated linear combination of U(i*a, z*exp(-pi*i/4)) and U(-i*a, z*exp(pi*i/4)) in NIST 12.14"},
		Relation:   []string{"W(0,±z) reduces to sqrt(z)*linear combinations of BesselJ(-1/4,z^2/4) and BesselJ(1/4,z^2/4)"},
		Branch:     []string{"connection formulas use rotated arguments and principal powers; sector data is part of the identity"},
		Asymptotic: []string{"W(a,z) has modulus-phase large-real-z expansions W(a,z)=k^(-1/2)*s(a,z)*cos(theta) in NIST 12.14"},
		Source:     []string{"NIST DLMF 12.14"},
	},
	{
		Canonical: "Hypergeometric2F1", Family: "Gauss hypergeometric", Aliases: []string{"hyp2f1", "hypergeometric2f1", "2f1", "F"},
		Arity:      "Hypergeometric2F1(a,b,c,z)",
		ODE:        []string{"z*(1-z)*w'' + (c-(a+b+1)*z)*w' - a*b*w = 0"},
		Series:     []string{"2F1(a,b;c;z)=sum_{n>=0}(a)_n*(b)_n*z^n/((c)_n*n!)"},
		Derivative: []string{"d/dz 2F1(a,b;c;z)=(a*b/c)*2F1(a+1,b+1;c+1;z)"},
		Connection: []string{"Pfaff and Euler transformations; connection formula at infinity for scaled Fbar"},
		Branch:     []string{"principal analytic continuation has cut [1,+infinity)"},
		Source:     []string{"NIST DLMF 15.2, 15.5, 15.6, 15.8, 15.10"},
	},
	{
		Canonical: "HypergeometricPFQ", Family: "generalized hypergeometric", Aliases: []string{"hypergeometricpfq", "hyperpfq", "pfq"},
		Arity:      "HypergeometricPFQ([a_i],[b_j],z)",
		ODE:        []string{"[theta*prod_j(theta+b_j-1)-z*prod_i(theta+a_i)]w=0, theta=z*d/dz"},
		Series:     []string{"_pF_q(a;b;z)=sum_{n>=0} prod_i(a_i)_n/prod_j(b_j)_n * z^n/n!"},
		Derivative: []string{"d/dz _pF_q(a;b;z)=(prod a_i/prod b_j)*_pF_q(a_i+1;b_j+1;z)"},
		Branch:     []string{"convergence depends on p and q; p=q+1 has unit radius before continuation"},
		Source:     []string{"NIST DLMF 16.2, 16.3, 16.8"},
	},
	{
		Canonical: "MeijerG", Family: "Meijer G", Aliases: []string{"meijerg", "meijer_g"},
		Arity:      "MeijerG(m,n,[a_i],[b_j],z)",
		ODE:        []string{"[(-1)^(p-m-n)*z*prod_j(theta-a_j+1)-prod_j(theta-b_j)]w=0"},
		Connection: []string{"generalized hypergeometric functions embed as Meijer G Mellin-Barnes integrals"},
		Branch:     []string{"branch and contour depend on Mellin-Barnes pole separation"},
		Transform:  []string{"Mellin-Barnes contour integral representation"},
		Source:     []string{"NIST DLMF 16.17, 16.18, 16.19, 16.21"},
	},
	{
		Canonical: "Gamma", Family: "gamma and beta", Aliases: []string{"gamma", "EulerGammaFunction"},
		Arity:      "Gamma(z)",
		Series:     []string{"1/Gamma(z)=sum_{k>=1} c_k*z^k, c_1=1, c_2=EulerGamma, with zeta-coefficient recurrence", "log(Gamma(1+z))=-EulerGamma*z+sum_{k>=2}(-1)^k*zeta(k)*z^k/k, |z|<1"},
		Derivative: []string{"d/dz Gamma(z)=Gamma(z)*digamma(z)"},
		Recurrence: []string{"Gamma(z+1)=z*Gamma(z)", "Gamma(z)*Gamma(1-z)=pi/sin(pi*z)", "Gamma(n*z)=(2*pi)^((1-n)/2)*n^(n*z-1/2)*prod_{k=0}^{n-1} Gamma(z+k/n)"},
		Branch:     []string{"meromorphic with no zeros; simple poles at z=-n with residue (-1)^n/n!; 1/Gamma(z) is entire"},
		Asymptotic: []string{"log(Gamma(z)) ~ (z-1/2)*log(z)-z+1/2*log(2*pi)+sum_{k>=1} B_(2k)/(2k*(2k-1)*z^(2k-1)), |ph z|<=pi-delta"},
		Transform:  []string{"Gamma(z)=int_0^infinity exp(-t)*t^(z-1) dt, Re z>0", "1/Gamma(z)=(1/(2*pi*i))*HankelLoop int exp(t)*t^(-z) dt"},
		Source:     []string{"NIST DLMF 5.2, 5.5, 5.7, 5.9, 5.11, 5.15"},
	},
	{
		Canonical: "Digamma", Family: "gamma and beta", Aliases: []string{"digamma", "psi", "Psi"},
		Arity:      "Digamma(z)",
		Series:     []string{"Digamma(z)=-EulerGamma-1/z+sum_{k>=1} z/(k*(k+z))", "Digamma(1+z)=-EulerGamma+sum_{k>=2}(-1)^k*zeta(k)*z^(k-1), |z|<1"},
		Derivative: []string{"d/dz Digamma(z)=PolyGamma(1,z)"},
		Recurrence: []string{"Digamma(z+1)=Digamma(z)+1/z", "Digamma(z)-Digamma(1-z)=-pi/tan(pi*z)"},
		Branch:     []string{"meromorphic with simple poles of residue -1 at z=0,-1,-2,..."},
		Asymptotic: []string{"Digamma(z) ~ log(z)-1/(2*z)-sum_{k>=1} B_(2k)/(2k*z^(2k)), |ph z|<=pi-delta"},
		Transform:  []string{"Digamma(z)=int_0^infinity (exp(-t)/t - exp(-z*t)/(1-exp(-t))) dt, Re z>0"},
		Source:     []string{"NIST DLMF 5.2, 5.5, 5.7, 5.9, 5.11"},
	},
	{
		Canonical: "PolyGamma", Family: "gamma and beta", Aliases: []string{"polygamma", "trigamma", "psi_derivative"},
		Arity:      "PolyGamma(n,z)",
		Series:     []string{"PolyGamma(1,z)=sum_{k>=0} 1/(k+z)^2", "PolyGamma(n,1)=(-1)^(n+1)*n!*zeta(n+1), n>=1"},
		Derivative: []string{"d/dz PolyGamma(n,z)=PolyGamma(n+1,z)"},
		Recurrence: []string{"PolyGamma(n,z+1)=PolyGamma(n,z)+(-1)^n*n!*z^(-n-1)", "PolyGamma(n,m*z)=m^(-n-1)*sum_{k=0}^{m-1} PolyGamma(n,z+k/m)"},
		Asymptotic: []string{"PolyGamma(1,z) ~ 1/z+1/(2*z^2)+sum_{k>=1} B_(2k)/z^(2k+1), |ph z|<=pi-delta"},
		Source:     []string{"NIST DLMF 5.15"},
	},
	{
		Canonical: "Beta", Family: "gamma and beta", Aliases: []string{"beta", "EulerBeta"},
		Arity:      "Beta(a,b)",
		Series:     []string{"Beta(a,b)=Gamma(a)*Gamma(b)/Gamma(a+b)"},
		Derivative: []string{"d/da Beta(a,b)=Beta(a,b)*(Digamma(a)-Digamma(a+b))", "d/db Beta(a,b)=Beta(a,b)*(Digamma(b)-Digamma(a+b))"},
		Recurrence: []string{"Beta(a+1,b)=a/(a+b)*Beta(a,b)", "Beta(a,b+1)=b/(a+b)*Beta(a,b)"},
		Transform:  []string{"Beta(a,b)=int_0^1 t^(a-1)*(1-t)^(b-1) dt, Re a>0, Re b>0"},
		Source:     []string{"NIST DLMF 5.12"},
	},
	{
		Canonical: "BarnesG", Family: "gamma and beta", Aliases: []string{"barnesg", "BarnesGFunction", "doublegamma"},
		Arity:      "BarnesG(z)",
		Series:     []string{"G(z+1)=(2*pi)^(z/2)*exp(-z*(z+1)/2-EulerGamma*z^2/2)*prod_{k>=1}(1+z/k)^k*exp(-z+z^2/(2*k))"},
		Derivative: []string{"d/dz BarnesG(z)=BarnesG(z)*d/dz log(BarnesG(z)); use the principal-log integral identity for log(BarnesG(z+1))"},
		Recurrence: []string{"BarnesG(z+1)=Gamma(z)*BarnesG(z)", "BarnesG(1)=1"},
		Asymptotic: []string{"log(BarnesG(z+1)) has a Bernoulli-number expansion in |ph z|<=pi-delta"},
		Source:     []string{"NIST DLMF 5.17"},
	},
	{
		Canonical: "QGamma", Family: "q-gamma and q-beta", Aliases: []string{"qgamma", "gamma_q", "Gamma_q"},
		Arity:      "QGamma(z,q)",
		Series:     []string{"Gamma_q(z)=(q;q)_infinity*(1-q)^(1-z)/(q^z;q)_infinity, 0<q<1"},
		Recurrence: []string{"Gamma_q(z+1)=((1-q^z)/(1-q))*Gamma_q(z)", "Gamma_q(1)=Gamma_q(2)=1"},
		Branch:     []string{"product form assumes 0<q<1 or an analytically continued q-shifted factorial model"},
		Asymptotic: []string{"lim_{q->1-} Gamma_q(z)=Gamma(z)"},
		Source:     []string{"NIST DLMF 5.18"},
	},
	{
		Canonical: "QBeta", Family: "q-gamma and q-beta", Aliases: []string{"qbeta", "beta_q", "Beta_q"},
		Arity:     "QBeta(a,b,q)",
		Series:    []string{"Beta_q(a,b)=Gamma_q(a)*Gamma_q(b)/Gamma_q(a+b)"},
		Transform: []string{"Beta_q(a,b)=int_0^1 t^(a-1)*(t*q;q)_infinity/(t*q^b;q)_infinity d_q t, 0<q<1, Re a>0, Re b>0"},
		Source:    []string{"NIST DLMF 5.18"},
	},
	{
		Canonical: "GammaInc", Family: "incomplete gamma", Aliases: []string{"gammainc", "uppergamma", "incompletegamma", "GammaUpper"},
		Arity:      "GammaInc(a,z)",
		ODE:        []string{"w''+(1+(1-a)/z)*w'=0 for w=GammaInc(a,z)"},
		Series:     []string{"GammaInc(a,z)=Gamma(a)-sum_{k>=0}(-1)^k*z^(a+k)/(k!*(a+k)), a not in nonpositive integers"},
		Derivative: []string{"d/dz GammaInc(a,z)=-z^(a-1)*exp(-z)", "d/dz GammaLower(a,z)=z^(a-1)*exp(-z)"},
		Recurrence: []string{"GammaInc(a+1,z)=a*GammaInc(a,z)+z^a*exp(-z)", "GammaLower(a+1,z)=a*GammaLower(a,z)-z^a*exp(-z)"},
		Connection: []string{"GammaLower(a,z)+GammaInc(a,z)=Gamma(a)", "GammaInc(0,z)=E1(z)", "GammaInc(1/2,z^2)=sqrt(pi)*erfc(z)"},
		Branch:     []string{"principal values use paths avoiding the negative real axis and origin where required"},
		Asymptotic: []string{"GammaInc(a,z) ~ z^(a-1)*exp(-z)*sum_{k>=0} (1-a)_k/(-z)^k in the principal large-z sector"},
		Source:     []string{"NIST DLMF 8.2, 8.4, 8.7, 8.8, 8.11"},
	},
	{
		Canonical: "GammaRegularizedP", Family: "incomplete gamma", Aliases: []string{"gammap", "regularizedgammap", "Pgamma"},
		Arity:      "GammaRegularizedP(a,z)",
		Derivative: []string{"d/dz P(a,z)=z^(a-1)*exp(-z)/Gamma(a)"},
		Recurrence: []string{"P(a+1,z)=P(a,z)-z^a*exp(-z)/Gamma(a+1)", "P(a,z)+Q(a,z)=1"},
		Connection: []string{"P(a,z)=GammaLower(a,z)/Gamma(a)", "GammaStar(a,z)=z^(-a)*P(a,z)"},
		Source:     []string{"NIST DLMF 8.2, 8.8"},
	},
	{
		Canonical: "GammaRegularizedQ", Family: "incomplete gamma", Aliases: []string{"gammaq", "regularizedgammaq", "Qgamma"},
		Arity:      "GammaRegularizedQ(a,z)",
		Derivative: []string{"d/dz Q(a,z)=-z^(a-1)*exp(-z)/Gamma(a)"},
		Recurrence: []string{"Q(a+1,z)=Q(a,z)+z^a*exp(-z)/Gamma(a+1)", "P(a,z)+Q(a,z)=1"},
		Connection: []string{"Q(a,z)=GammaInc(a,z)/Gamma(a)"},
		Source:     []string{"NIST DLMF 8.2, 8.8"},
	},
	{
		Canonical: "IncompleteBeta", Family: "incomplete beta", Aliases: []string{"betainc", "beta_inc", "IncompleteBeta"},
		Arity:      "IncompleteBeta(a,b,x)",
		Series:     []string{"B_x(a,b)=x^a/a*2F1(a,1-b;a+1;x)"},
		Derivative: []string{"d/dx IncompleteBeta(a,b,x)=x^(a-1)*(1-x)^(b-1)", "d/dx RegularizedIncompleteBeta(a,b,x)=x^(a-1)*(1-x)^(b-1)/Beta(a,b)"},
		Recurrence: []string{"I_x(a,b)=1-I_(1-x)(b,a)", "I_x(a,b)=I_x(a+1,b)+x^a*(1-x)^b/(a*Beta(a,b))"},
		Transform:  []string{"IncompleteBeta(a,b,x)=int_0^x t^(a-1)*(1-t)^(b-1) dt"},
		Source:     []string{"NIST DLMF 8.17"},
	},
	{
		Canonical: "ExpIntegralE", Family: "exponential integrals", Aliases: []string{"exponentiale", "expintegrale", "En", "E1"},
		Arity:      "ExpIntegralE(p,z)",
		Series:     []string{"E_p(z)=z^(p-1)*GammaInc(1-p,z)", "E_n(z)=((-z)^(n-1)/(n-1)!)*(Digamma(n)-log(z))-sum_{k>=0,k!=n-1} (-z)^k/(k!*(1-n+k))"},
		Derivative: []string{"d/dz E_p(z)=-E_(p-1)(z)"},
		Recurrence: []string{"p*E_(p+1)(z)+z*E_p(z)=exp(-z)"},
		Connection: []string{"E1(z)=GammaInc(0,z)", "E_p(z)=z^(p-1)*exp(-z)*HypergeometricU(p,p,z)"},
		Branch:     []string{"principal values use the same negative-real-axis cut as GammaInc(a,z)"},
		Asymptotic: []string{"E_p(z) ~ exp(-z)/z*sum_{k>=0}(-1)^k*(p)_k/z^k"},
		Transform:  []string{"E_p(z)=int_1^infinity exp(-z*t)/t^p dt, |ph z|<pi/2"},
		Source:     []string{"NIST DLMF 8.19, 8.20"},
	},
	{
		Canonical: "Ei", Family: "exponential integrals", Aliases: []string{"ei", "ExpIntegralEi"},
		Arity:      "Ei(z)",
		Series:     []string{"Ei(x)=EulerGamma+log(x)+sum_{n>=1} x^n/(n!*n), x>0"},
		Derivative: []string{"d/dz Ei(z)=exp(z)/z"},
		Connection: []string{"Ei(-x)=-E1(x), x>0", "li(x)=Ei(log(x)), x>1"},
		Branch:     []string{"principal Ei is real-defined across the source chapter; E1/Ci/Chi principal branches carry negative-real-axis cuts"},
		Asymptotic: []string{"Ei(x) ~ exp(x)/x*sum_{n>=0} n!/x^n as x->+infinity"},
		Source:     []string{"NIST DLMF 6.2, 6.6, 6.12"},
	},
	{
		Canonical: "Ein", Family: "exponential integrals", Aliases: []string{"ein", "ComplementaryExponentialIntegral"},
		Arity:      "Ein(z)",
		Series:     []string{"Ein(z)=sum_{n>=1}(-1)^(n-1)*z^n/(n!*n)"},
		Derivative: []string{"d/dz Ein(z)=(1-exp(-z))/z"},
		Connection: []string{"E1(z)=Ein(z)-log(z)-EulerGamma"},
		Branch:     []string{"Ein(z) is entire"},
		Source:     []string{"NIST DLMF 6.2, 6.6"},
	},
	{
		Canonical: "SiCi", Family: "sine and cosine integrals", Aliases: []string{"Si", "Ci", "Cin", "Shi", "Chi", "sineintegral", "cosineintegral"},
		Arity:      "Si(z), Ci(z), Cin(z), Shi(z), Chi(z)",
		Series:     []string{"Si(z)=sum_{n>=0}(-1)^n*z^(2n+1)/((2n+1)!*(2n+1))", "Ci(z)=EulerGamma+log(z)+sum_{n>=1}(-1)^n*z^(2n)/((2n)!*(2n))"},
		Derivative: []string{"d/dz Si(z)=sin(z)/z", "d/dz Ci(z)=cos(z)/z", "d/dz Cin(z)=(1-cos(z))/z", "d/dz Shi(z)=sinh(z)/z", "d/dz Chi(z)=cosh(z)/z"},
		Connection: []string{"Ci(z)=-Cin(z)+log(z)+EulerGamma", "Si(z)=pi/2-f(z)*cos(z)-g(z)*sin(z)"},
		Branch:     []string{"Si and Cin are entire; Ci and Chi use principal logarithmic branches"},
		Asymptotic: []string{"Si and Ci large-z expansions are expressed through auxiliary f(z), g(z) inverse-power series"},
		Transform:  []string{"int_0^infinity exp(-a*t)*Ci(t) dt=-(1/(2*a))*log(1+a^2), Re a>0"},
		Source:     []string{"NIST DLMF 6.2, 6.6, 6.12, 6.14"},
	},
	{
		Canonical: "Erf", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"erf", "erfc", "erfi", "inverf", "inverfc"},
		Arity:      "erf(z), erfc(z), erfi(z), inverf(x), inverfc(x)",
		Series:     []string{"erf(z)=(2/sqrt(pi))*sum_{n>=0}(-1)^n*z^(2n+1)/(n!*(2n+1))", "inverf(x)=t+t^3/3+7*t^5/30+127*t^7/630+..., t=sqrt(pi)*x/2"},
		Derivative: []string{"d/dz erf(z)=2*exp(-z^2)/sqrt(pi)", "d/dz erfc(z)=-2*exp(-z^2)/sqrt(pi)", "d/dz erfi(z)=2*exp(z^2)/sqrt(pi)", "d/dx inverf(x)=sqrt(pi)*exp(inverf(x)^2)/2"},
		Recurrence: []string{"erfc(z)=1-erf(z)", "erfc(-z)=2-erfc(z)"},
		Connection: []string{"FaddeevaW(z)=exp(-z^2)*erfc(-i*z)", "DawsonF(z)=-(i*sqrt(pi)/2)*exp(-z^2)*erf(i*z)"},
		Branch:     []string{"erf, erfc, FaddeevaW, and DawsonF are entire; inverse functions use their principal inverse branches"},
		Asymptotic: []string{"erfc(z) has the standard exp(-z^2)/(sqrt(pi)*z) inverse-power expansion in |ph z|<3*pi/4"},
		Source:     []string{"NIST DLMF 7.2, 7.4, 7.5, 7.6, 7.12, 7.17"},
	},
	{
		Canonical: "Fresnel", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"FresnelC", "FresnelS", "FresnelF", "Cornu"},
		Arity:      "FresnelC(z), FresnelS(z), FresnelF(z)",
		Series:     []string{"FresnelC(z)=sum_{n>=0}(-1)^n*(pi/2)^(2n)*z^(4n+1)/((2n)!*(4n+1))", "FresnelS(z)=sum_{n>=0}(-1)^n*(pi/2)^(2n+1)*z^(4n+3)/((2n+1)!*(4n+3))"},
		Derivative: []string{"d/dz FresnelC(z)=cos(pi*z^2/2)", "d/dz FresnelS(z)=sin(pi*z^2/2)"},
		Connection: []string{"FresnelC(z)+i*FresnelS(z)=((1+i)/2)*erf((sqrt(pi)/2)*(1-i)*z)"},
		Branch:     []string{"FresnelC and FresnelS are entire"},
		Asymptotic: []string{"FresnelC(x), FresnelS(x)->1/2 as x->+infinity with auxiliary f,g expansions"},
		Source:     []string{"NIST DLMF 7.2, 7.5, 7.6, 7.12"},
	},
	{
		Canonical: "DawsonF", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"dawson", "dawsonf", "DawsonIntegral"},
		Arity:      "DawsonF(z)",
		Series:     []string{"DawsonF(z)=exp(-z^2)*int_0^z exp(t^2) dt"},
		Derivative: []string{"d/dz DawsonF(z)=1-2*z*DawsonF(z)"},
		Connection: []string{"DawsonF(z)=-(i*sqrt(pi)/2)*exp(-z^2)*erf(i*z)", "GammaStar(1/2,-z^2)=2*exp(z^2)*DawsonF(z)/(z*sqrt(pi))"},
		Branch:     []string{"DawsonF is entire"},
		Source:     []string{"NIST DLMF 7.2, 7.5, 8.4"},
	},
	{
		Canonical: "GoodwinStatonG", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"goodwinstaton", "goodwinstatong"},
		Arity:      "GoodwinStatonG(z)",
		Series:     []string{"GoodwinStatonG(z)=int_0^infinity exp(-t^2)/(t+z) dt, |ph z|<pi"},
		Connection: []string{"GoodwinStatonG(x)=sqrt(pi)*DawsonF(x)-(1/2)*exp(-x^2)*Ei(x^2), x>0"},
		Branch:     []string{"principal branch has the denominator path restriction |ph z|<pi"},
		Source:     []string{"NIST DLMF 7.2, 7.5"},
	},
	{
		Canonical: "RepeatedErfcIntegral", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"repeatederfc", "ierfc", "inerfc"},
		Arity:      "RepeatedErfcIntegral(n,z)",
		Series:     []string{"i^n erfc(z)=sum_{k>=0} (-1)^k*z^k/(2^(n-k)*k!*Gamma(1+(n-k)/2))"},
		Derivative: []string{"d/dz i^n erfc(z)=-i^(n-1) erfc(z)"},
		Recurrence: []string{"i^n erfc(z)=-(z/n)*i^(n-1)erfc(z)+(1/(2*n))*i^(n-2)erfc(z), n>=1"},
		Connection: []string{"i^n erfc(z)=exp(-z^2)/(2^n*sqrt(pi))*HypergeometricU(n/2+1/2,1/2,z^2)"},
		Source:     []string{"NIST DLMF 7.18"},
	},
	{
		Canonical: "VoigtU", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"voigtu", "VoigtU", "LineBroadeningH"},
		Arity:      "VoigtU(x,t)",
		Series:     []string{"VoigtU(x,t)=(1/sqrt(4*pi*t))*int_{-infinity}^{infinity} exp(-(x-y)^2/(4*t))/(1+y^2) dy, t>0"},
		Derivative: []string{"VoigtV(x,t)=x*VoigtU(x,t)+2*t*partial_x VoigtU(x,t)"},
		Connection: []string{"VoigtU(x,t)+i*VoigtV(x,t)=sqrt(pi/(4*t))*exp(z^2)*erfc(z), z=(1-i*x)/(2*sqrt(t))"},
		Branch:     []string{"real x and t>0 in the NIST definition; complex continuation follows the erfc representation"},
		Source:     []string{"NIST DLMF 7.19"},
	},
	{
		Canonical: "VoigtV", Family: "error, Fresnel, Dawson, Voigt", Aliases: []string{"voigtv", "VoigtV"},
		Arity:      "VoigtV(x,t)",
		Series:     []string{"VoigtV(x,t)=(1/sqrt(4*pi*t))*int_{-infinity}^{infinity} y*exp(-(x-y)^2/(4*t))/(1+y^2) dy, t>0"},
		Derivative: []string{"VoigtU(x,t)=1-x*VoigtV(x,t)-2*t*partial_x VoigtV(x,t)"},
		Connection: []string{"VoigtU(x,t)+i*VoigtV(x,t)=sqrt(pi/(4*t))*exp(z^2)*erfc(z), z=(1-i*x)/(2*sqrt(t))"},
		Branch:     []string{"real x and t>0 in the NIST definition; complex continuation follows the erfc representation"},
		Source:     []string{"NIST DLMF 7.19"},
	},
	{
		Canonical: "Zeta", Family: "zeta and L-functions", Aliases: []string{"zeta", "riemannzeta", "RiemannZeta"},
		Arity:      "Zeta(s)",
		Series:     []string{"Zeta(s)=sum_{n>=1} n^(-s), Re s>1", "Zeta(s)=1/(s-1)+sum_{n>=0}(-1)^n*StieltjesGamma(n)*(s-1)^n/n!, Re s>0"},
		Derivative: []string{"d/ds Zeta(s)=ZetaPrime(s)=-sum_{n>=2} log(n)*n^(-s), Re s>1"},
		Recurrence: []string{"Zeta(-2*n)=0 for n=1,2,...", "Zeta(2*m)=(-1)^(m+1)*B_(2m)*(2*pi)^(2m)/(2*(2m)!)"},
		Connection: []string{"Zeta(s)=2^s*pi^(s-1)*sin(pi*s/2)*Gamma(1-s)*Zeta(1-s)", "Zeta(s)=PolyLog(s,1)"},
		Branch:     []string{"meromorphic in s with one simple pole at s=1 of residue 1"},
		Asymptotic: []string{"Euler-Maclaurin representation supplies analytic continuation and computable remainders; Riemann-Siegel Z(t) formula applies on the critical line"},
		Transform:  []string{"pi^(-s/2)*Gamma(s/2)*Zeta(s) is invariant under s -> 1-s after analytic continuation"},
		Source:     []string{"NIST DLMF 25.2, 25.4, 25.6, 25.10"},
	},
	{
		Canonical: "HurwitzZeta", Family: "zeta and L-functions", Aliases: []string{"hurwitzzeta", "zeta_hurwitz", "HurwitzZeta"},
		Arity:      "HurwitzZeta(s,a)",
		Series:     []string{"HurwitzZeta(s,a)=sum_{n>=0}(n+a)^(-s), Re s>1, a notin 0,-1,-2,..."},
		Derivative: []string{"d/da HurwitzZeta(s,a)=-s*HurwitzZeta(s+1,a)", "d/ds HurwitzZeta(s,a)=HurwitzZetaSPrime(s,a)"},
		Recurrence: []string{"HurwitzZeta(s,a)=HurwitzZeta(s,a+1)+a^(-s)", "HurwitzZeta(s,a)=HurwitzZeta(s,a+m)+sum_{n=0}^{m-1}(n+a)^(-s)"},
		Connection: []string{"HurwitzZeta(s,1)=Zeta(s)", "Zeta(s,a)=LerchPhi(1,s,a)"},
		Branch:     []string{"meromorphic in s with one simple pole at s=1 of residue 1; analytic in a for Re a>0 and fixed s != 1"},
		Asymptotic: []string{"Euler-Maclaurin representation gives continuation for Re s>-2n with Bernoulli periodic remainder"},
		Source:     []string{"NIST DLMF 25.11"},
	},
	{
		Canonical: "PolyLog", Family: "zeta and L-functions", Aliases: []string{"polylog", "polylogarithm", "Li_s", "Jonquiere"},
		Arity:      "PolyLog(s,z)",
		Series:     []string{"PolyLog(s,z)=sum_{n>=1} z^n/n^s, |z|<1; also converges on |z|=1 when Re s>1"},
		Derivative: []string{"d/dz PolyLog(s,z)=PolyLog(s-1,z)/z", "d/ds PolyLog(s,z)=PolyLogOrderDerivative(s,z)"},
		Connection: []string{"PolyLog(s,1)=Zeta(s)", "PolyLog(s,z)=z*LerchPhi(z,s,1)", "FermiDirac_s(x)=-PolyLog(s+1,-exp(x)); BoseEinstein_s(x)=PolyLog(s+1,exp(x))"},
		Branch:     []string{"principal branch has cut [1,+infinity) in z for the dilogarithm/polylog continuation"},
		Asymptotic: []string{"Jonquiere expansion uses Gamma(1-s)*(log(1/z))^(s-1)+sum zeta(s-n)*(log z)^n/n! for |log z|<2*pi and s not positive integer"},
		Source:     []string{"NIST DLMF 25.12"},
	},
	{
		Canonical: "PeriodicZeta", Family: "zeta and L-functions", Aliases: []string{"periodiczeta", "periodic_zeta", "Fperiodic"},
		Arity:      "PeriodicZeta(x,s)",
		Series:     []string{"PeriodicZeta(x,s)=sum_{n>=1} exp(2*pi*i*n*x)/n^s"},
		Derivative: []string{"d/dx PeriodicZeta(x,s)=2*pi*i*PeriodicZeta(x,s-1)"},
		Connection: []string{"PeriodicZeta(x,s)=PolyLog(s,exp(2*pi*i*x))", "PeriodicZeta(integer,s)=Zeta(s)", "PeriodicZeta-Hurwitz reflection formulas connect s and 1-s"},
		Branch:     []string{"periodic in x with period 1; convergence requires Re s>1 at integer x and Re s>0 otherwise before continuation"},
		Source:     []string{"NIST DLMF 25.13"},
	},
	{
		Canonical: "LerchPhi", Family: "zeta and L-functions", Aliases: []string{"lerchphi", "lerch", "lerchtranscendent", "PhiLerch"},
		Arity:      "LerchPhi(z,s,a)",
		Series:     []string{"LerchPhi(z,s,a)=sum_{n>=0} z^n/(a+n)^s, |z|<1; Re s>1 on |z|=1"},
		Derivative: []string{"d/dz LerchPhi(z,s,a)=(LerchPhi(z,s-1,a)-a*LerchPhi(z,s,a))/z", "d/da LerchPhi(z,s,a)=-s*LerchPhi(z,s+1,a)"},
		Recurrence: []string{"LerchPhi(z,s,a)=z^m*LerchPhi(z,s,a+m)+sum_{n=0}^{m-1} z^n/(a+n)^s"},
		Connection: []string{"HurwitzZeta(s,a)=LerchPhi(1,s,a)", "PolyLog(s,z)=z*LerchPhi(z,s,1)"},
		Transform:  []string{"LerchPhi(z,s,a)=1/Gamma(s)*int_0^infinity x^(s-1)*exp(-a*x)/(1-z*exp(-x)) dx under NIST conditions"},
		Branch:     []string{"a notin 0,-1,-2,...; analytic continuation required outside the defining disk"},
		Source:     []string{"NIST DLMF 25.14"},
	},
	{
		Canonical: "DirichletL", Family: "zeta and L-functions", Aliases: []string{"dirichletl", "dirichlet_l", "DirichletL"},
		Arity:      "DirichletL(s,chi)",
		Series:     []string{"DirichletL(s,chi)=sum_{n>=1} chi(n)*n^(-s), Re s>1"},
		Derivative: []string{"d/ds DirichletL(s,chi)=DirichletLPrime(s,chi)"},
		Connection: []string{"for principal chi mod k: pole at s=1 with residue phi(k)/k", "DirichletL(s,chi)=k^(-s)*sum_{r=1}^{k-1} chi(r)*HurwitzZeta(s,r/k)", "principal-character Euler product removes primes dividing k from Zeta(s)"},
		Branch:     []string{"principal character has a simple pole at s=1; nonprincipal characters are entire"},
		Transform:  []string{"Euler product product_p (1-chi(p)*p^(-s))^(-1), Re s>1"},
		Source:     []string{"NIST DLMF 25.15"},
	},
}

// SpecialFunctionRegistryString returns either a registry summary or one
// canonical source-backed entry.
func SpecialFunctionRegistryString(topicRaw ...string) (string, error) {
	if len(topicRaw) > 1 {
		return "", fmt.Errorf("usage: special_function_registry([name|list])")
	}
	if len(topicRaw) == 0 || normalizeHyperKey(topicRaw[0]) == "" || normalizeHyperKey(topicRaw[0]) == "list" || normalizeHyperKey(topicRaw[0]) == "all" {
		names := make([]string, 0, len(specialFunctionRegistryEntries))
		for _, entry := range specialFunctionRegistryEntries {
			names = append(names, entry.Canonical+" ("+entry.Family+")")
		}
		sort.Strings(names)
		return "registry = NIST special-function identity registry\nentries = " + strings.Join(names, "; ") + "\nsource = NIST handbook notation and family chapters", nil
	}
	entry, ok := specialFunctionRegistryLookup(topicRaw[0])
	if !ok {
		return "", fmt.Errorf("unknown special-function registry entry %q", topicRaw[0])
	}
	return formatSpecialFunctionRegistryEntry(entry, "all"), nil
}

// SpecialFunctionIdentityString returns one identity class for a registry entry.
func SpecialFunctionIdentityString(nameRaw, topicRaw string) (string, error) {
	entry, ok := specialFunctionRegistryLookup(nameRaw)
	if !ok {
		return "", fmt.Errorf("unknown special-function registry entry %q", nameRaw)
	}
	topic := normalizeHyperKey(topicRaw)
	if topic == "" {
		topic = "all"
	}
	return formatSpecialFunctionRegistryEntry(entry, topic), nil
}

// SpecialFunctionAliasesString reports aliases normalized by the registry.
func SpecialFunctionAliasesString(nameRaw string) (string, error) {
	entry, ok := specialFunctionRegistryLookup(nameRaw)
	if !ok {
		return "", fmt.Errorf("unknown special-function registry entry %q", nameRaw)
	}
	return strings.Join([]string{
		"canonical = " + entry.Canonical,
		"family = " + entry.Family,
		"arity = " + entry.Arity,
		"aliases = " + strings.Join(entry.Aliases, ", "),
	}, "\n"), nil
}

func specialFunctionCanonicalRegistryName(name string) (string, bool) {
	key := normalizeSpecialFunctionRegistryKey(name)
	for _, entry := range specialFunctionRegistryEntries {
		if normalizeSpecialFunctionRegistryKey(entry.Canonical) == key {
			return entry.Canonical, true
		}
		for _, alias := range entry.Aliases {
			aliasKey := normalizeSpecialFunctionRegistryKey(alias)
			if len([]rune(aliasKey)) <= 1 {
				continue
			}
			if aliasKey == key {
				return entry.Canonical, true
			}
		}
	}
	return "", false
}

func specialFunctionRegistryLookup(name string) (specialFunctionRegistryEntry, bool) {
	key := normalizeSpecialFunctionRegistryKey(name)
	for _, entry := range specialFunctionRegistryEntries {
		if normalizeSpecialFunctionRegistryKey(entry.Canonical) == key {
			return entry, true
		}
		for _, alias := range entry.Aliases {
			if normalizeSpecialFunctionRegistryKey(alias) == key {
				return entry, true
			}
		}
	}
	return specialFunctionRegistryEntry{}, false
}

func formatSpecialFunctionRegistryEntry(entry specialFunctionRegistryEntry, topic string) string {
	lines := []string{
		"canonical = " + entry.Canonical,
		"family = " + entry.Family,
		"arity = " + entry.Arity,
		"aliases = " + strings.Join(entry.Aliases, ", "),
	}
	appendClass := func(label string, vals []string) {
		if len(vals) == 0 {
			return
		}
		for i, val := range vals {
			key := label
			if len(vals) > 1 {
				key = fmt.Sprintf("%s_%d", label, i+1)
			}
			lines = append(lines, key+" = "+val)
		}
	}
	switch topic {
	case "all":
		appendClass("ode", entry.ODE)
		appendClass("series", entry.Series)
		appendClass("derivative", entry.Derivative)
		appendClass("recurrence", entry.Recurrence)
		appendClass("wronskian", entry.Wronskian)
		appendClass("connection", entry.Connection)
		appendClass("branch", entry.Branch)
		appendClass("asymptotic", entry.Asymptotic)
		appendClass("transform", entry.Transform)
		appendClass("relation", entry.Relation)
	case "ode", "differential_equation":
		appendClass("ode", entry.ODE)
	case "series":
		appendClass("series", entry.Series)
	case "derivative", "diff":
		appendClass("derivative", entry.Derivative)
	case "recurrence":
		appendClass("recurrence", entry.Recurrence)
	case "wronskian":
		appendClass("wronskian", entry.Wronskian)
	case "connection", "transformations":
		appendClass("connection", entry.Connection)
	case "branch", "domain":
		appendClass("branch", entry.Branch)
	case "asymptotic":
		appendClass("asymptotic", entry.Asymptotic)
	case "transform":
		appendClass("transform", entry.Transform)
	case "relation":
		appendClass("relation", entry.Relation)
	case "source":
		appendClass("source", entry.Source)
	default:
		lines = append(lines, "available_topics = all, ode, series, derivative, recurrence, wronskian, connection, branch, asymptotic, transform, relation, source")
	}
	appendClass("source", entry.Source)
	return strings.Join(lines, "\n")
}

func normalizeSpecialFunctionRegistryKey(s string) string {
	s = normalizeHyperKey(s)
	s = strings.ReplaceAll(s, "_", "")
	s = strings.ReplaceAll(s, " ", "")
	return s
}
