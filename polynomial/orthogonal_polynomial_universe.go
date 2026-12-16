package polynomial

import (
	"ferratica/ast"
	"fmt"
	"sort"
	"strings"
)

type orthogonalPolynomialFamilyData struct {
	Key                  string
	Aliases              []string
	Name                 string
	Class                string
	Symbol               string
	Support              string
	Weight               string
	Norm                 string
	ParameterDomain      string
	Definition           string
	Orthogonality        string
	Recurrence           string
	DifferentialEquation string
	Derivative           string
	DifferenceEquation   string
	GeneratingFunction   string
	Hypergeometric       string
	Limits               string
	Zeros                string
	Source               string
}

var orthogonalPolynomialFamilies = []*orthogonalPolynomialFamilyData{
	{
		Key:                  "jacobi",
		Aliases:              []string{"jacobip", "jacobi_p", "p_n_alpha_beta"},
		Name:                 "Jacobi polynomials",
		Class:                "classical continuous",
		Symbol:               "JacobiP(n,alpha,beta,x) = P_n^(alpha,beta)(x)",
		Support:              "(-1,1)",
		Weight:               "(1-x)^alpha*(1+x)^beta",
		Norm:                 "h_n = 2^(alpha+beta+1)*Gamma(n+alpha+1)*Gamma(n+beta+1)/((2*n+alpha+beta+1)*Gamma(n+alpha+beta+1)*n!)",
		ParameterDomain:      "alpha > -1, beta > -1",
		Definition:           "orthogonal on (-1,1), normalized by P_n^(alpha,beta)(1)=binomial(n+alpha,n)",
		Orthogonality:        "int_{-1}^{1} P_m^(alpha,beta)(x)*P_n^(alpha,beta)(x)*(1-x)^alpha*(1+x)^beta dx = h_n*delta_{mn}",
		Recurrence:           "P_{n+1} = (A_n*x+B_n)*P_n - C_n*P_{n-1}; A_n,B_n,C_n are NIST 18.9.1-18.9.2",
		DifferentialEquation: "(1-x^2)*y'' + (beta-alpha-(alpha+beta+2)*x)*y' + n*(n+alpha+beta+1)*y = 0",
		Derivative:           "d/dx P_n^(alpha,beta)(x) = (1/2)*(n+alpha+beta+1)*P_{n-1}^(alpha+1,beta+1)(x)",
		Hypergeometric:       "P_n^(alpha,beta)(x) = ((alpha+1)_n/n!)*2F1(-n,n+alpha+beta+1;alpha+1;(1-x)/2)",
		Limits:               "Jacobi specializes to Gegenbauer, Chebyshev, and Legendre; Hahn -> Jacobi and Wilson -> Jacobi limits exist",
		Zeros:                "all n zeros are simple, lie in (-1,1), and interlace with P_{n+1}",
		Source:               "NIST DLMF Chapter 18: 18.2, 18.3, 18.8, 18.9.1-18.9.18, 18.21.5, 18.26.7",
	},
	{
		Key:                  "gegenbauer",
		Aliases:              []string{"ultraspherical", "gegenbauerc", "ultrasphericalc"},
		Name:                 "Gegenbauer / ultraspherical polynomials",
		Class:                "classical continuous",
		Symbol:               "GegenbauerC(n,lambda,x) = C_n^(lambda)(x)",
		Support:              "(-1,1)",
		Weight:               "(1-x^2)^(lambda-1/2)",
		Norm:                 "h_n = pi*2^(1-2*lambda)*Gamma(n+2*lambda)/((n+lambda)*n!*Gamma(lambda)^2)",
		ParameterDomain:      "lambda > -1/2, lambda != 0",
		Definition:           "Jacobi specialization C_n^(lambda)(x) proportional to P_n^(lambda-1/2,lambda-1/2)(x)",
		Orthogonality:        "int_{-1}^{1} C_m^(lambda)(x)*C_n^(lambda)(x)*(1-x^2)^(lambda-1/2) dx = h_n*delta_{mn}",
		Recurrence:           "(n+1)*C_{n+1}^(lambda)(x) = 2*(n+lambda)*x*C_n^(lambda)(x) - (n+2*lambda-1)*C_{n-1}^(lambda)(x)",
		DifferentialEquation: "(1-x^2)*y'' - (2*lambda+1)*x*y' + n*(n+2*lambda)*y = 0",
		Derivative:           "d/dx C_n^(lambda)(x) = 2*lambda*C_{n-1}^(lambda+1)(x)",
		GeneratingFunction:   "(1-2*x*t+t^2)^(-lambda) = sum_{n>=0} C_n^(lambda)(x)*t^n",
		Limits:               "lambda=1/2 gives Legendre; lambda=1 gives Chebyshev U",
		Zeros:                "simple real zeros in (-1,1)",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.7.1, 18.8, 18.9.7-18.9.20, 18.12.4",
	},
	{
		Key:                  "chebyshev_t",
		Aliases:              []string{"chebyshev", "chebyshevt", "t"},
		Name:                 "Chebyshev polynomials of the first kind",
		Class:                "classical continuous",
		Symbol:               "ChebyshevT(n,x) = T_n(x)",
		Support:              "(-1,1)",
		Weight:               "1/sqrt(1-x^2)",
		Norm:                 "h_0 = pi; h_n = pi/2 for n >= 1",
		ParameterDomain:      "none",
		Definition:           "T_n(cos(theta)) = cos(n*theta)",
		Orthogonality:        "int_{-1}^{1} T_m(x)*T_n(x)/sqrt(1-x^2) dx = h_n*delta_{mn}",
		Recurrence:           "T_{n+1}(x) = 2*x*T_n(x) - T_{n-1}(x)",
		DifferentialEquation: "(1-x^2)*y'' - x*y' + n^2*y = 0",
		Derivative:           "d/dx T_n(x) = n*U_{n-1}(x)",
		GeneratingFunction:   "(1-x*t)/(1-2*x*t+t^2) = sum_{n>=0} T_n(x)*t^n",
		Limits:               "Jacobi specialization alpha=beta=-1/2",
		Zeros:                "zeros = cos((k-1/2)*pi/n), k=1..n",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.5, 18.8, 18.9.9-18.9.12, 18.12",
	},
	{
		Key:                  "chebyshev_u",
		Aliases:              []string{"chebyshevu", "u"},
		Name:                 "Chebyshev polynomials of the second kind",
		Class:                "classical continuous",
		Symbol:               "ChebyshevU(n,x) = U_n(x)",
		Support:              "(-1,1)",
		Weight:               "sqrt(1-x^2)",
		Norm:                 "h_n = pi/2",
		ParameterDomain:      "none",
		Definition:           "U_n(cos(theta)) = sin((n+1)*theta)/sin(theta)",
		Orthogonality:        "int_{-1}^{1} U_m(x)*U_n(x)*sqrt(1-x^2) dx = (pi/2)*delta_{mn}",
		Recurrence:           "U_{n+1}(x) = 2*x*U_n(x) - U_{n-1}(x)",
		DifferentialEquation: "(1-x^2)*y'' - 3*x*y' + n*(n+2)*y = 0",
		Derivative:           "d/dx U_n(x) = ((n+1)*T_{n+1}(x)-x*U_n(x))/(x^2-1)",
		GeneratingFunction:   "1/(1-2*x*t+t^2) = sum_{n>=0} U_n(x)*t^n",
		Zeros:                "zeros = cos(k*pi/(n+1)), k=1..n",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.5, 18.8, 18.9.9-18.9.12, 18.12",
	},
	{
		Key:                  "legendre",
		Aliases:              []string{"legendrep", "legendre_p"},
		Name:                 "Legendre polynomials",
		Class:                "classical continuous",
		Symbol:               "LegendreP(n,x) = P_n(x)",
		Support:              "(-1,1)",
		Weight:               "1",
		Norm:                 "h_n = 2/(2*n+1)",
		ParameterDomain:      "none",
		Definition:           "Jacobi specialization alpha=beta=0",
		Orthogonality:        "int_{-1}^{1} P_m(x)*P_n(x) dx = 2/(2*n+1)*delta_{mn}",
		Recurrence:           "(n+1)*P_{n+1}(x) = (2*n+1)*x*P_n(x) - n*P_{n-1}(x)",
		DifferentialEquation: "(1-x^2)*y'' - 2*x*y' + n*(n+1)*y = 0",
		Derivative:           "d/dx P_n(x) = n*(P_{n-1}(x)-x*P_n(x))/(1-x^2)",
		GeneratingFunction:   "1/sqrt(1-2*x*t+t^2) = sum_{n>=0} P_n(x)*t^n",
		Zeros:                "simple real zeros in (-1,1); interlacing across adjacent degrees",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.8, 18.9, plus existing LegendrePString evaluator",
	},
	{
		Key:                  "laguerre",
		Aliases:              []string{"laguerrel", "laguerre_l", "generalized_laguerre"},
		Name:                 "Generalized Laguerre polynomials",
		Class:                "classical continuous",
		Symbol:               "LaguerreL(n,alpha,x) = L_n^(alpha)(x)",
		Support:              "(0,infinity)",
		Weight:               "x^alpha*exp(-x)",
		Norm:                 "h_n = Gamma(n+alpha+1)/n!",
		ParameterDomain:      "alpha > -1",
		Definition:           "classical Laguerre is alpha=0",
		Orthogonality:        "int_0^infinity L_m^(alpha)(x)*L_n^(alpha)(x)*x^alpha*exp(-x) dx = h_n*delta_{mn}",
		Recurrence:           "(n+1)*L_{n+1}^(alpha) = (2*n+alpha+1-x)*L_n^(alpha) - (n+alpha)*L_{n-1}^(alpha)",
		DifferentialEquation: "x*y'' + (alpha+1-x)*y' + n*y = 0",
		Derivative:           "d/dx L_n^(alpha)(x) = -L_{n-1}^(alpha+1)(x)",
		GeneratingFunction:   "exp(-x*t/(1-t))/(1-t)^(alpha+1) = sum_{n>=0} L_n^(alpha)(x)*t^n",
		Limits:               "Meixner -> Laguerre; Laguerre -> Hermite scaling limit",
		Zeros:                "simple positive zeros",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.7.21-18.7.26, 18.8, 18.9.13-18.9.14, 18.9.23-18.9.24",
	},
	{
		Key:                  "hermite",
		Aliases:              []string{"hermiteh", "physicists_hermite"},
		Name:                 "Hermite polynomials",
		Class:                "classical continuous",
		Symbol:               "HermiteH(n,x) = H_n(x)",
		Support:              "(-infinity,infinity)",
		Weight:               "exp(-x^2)",
		Norm:                 "h_n = sqrt(pi)*2^n*n!",
		ParameterDomain:      "none",
		Definition:           "physicists' Hermite normalization",
		Orthogonality:        "int_{-infinity}^{infinity} H_m(x)*H_n(x)*exp(-x^2) dx = sqrt(pi)*2^n*n!*delta_{mn}",
		Recurrence:           "H_{n+1}(x) = 2*x*H_n(x) - 2*n*H_{n-1}(x)",
		DifferentialEquation: "y'' - 2*x*y' + 2*n*y = 0",
		Derivative:           "d/dx H_n(x) = 2*n*H_{n-1}(x)",
		GeneratingFunction:   "exp(2*x*t-t^2) = sum_{n>=0} H_n(x)*t^n/n!",
		Limits:               "Laguerre and Charlier scaling limits tend to Hermite",
		Zeros:                "simple real zeros",
		Source:               "NIST DLMF Chapter 18: 18.3, 18.7.26, 18.8, 18.9, 18.12",
	},
	{
		Key:                "hahn",
		Aliases:            []string{"hahnq"},
		Name:               "Hahn polynomials",
		Class:              "Hahn discrete",
		Symbol:             "HahnQ(n,x,alpha,beta,N) = Q_n(x;alpha,beta,N)",
		Support:            "{0,1,...,N}",
		Weight:             "w_x = (alpha+1)_x*(beta+1)_(N-x)/(x!*(N-x)!)",
		Norm:               "h_n = exact finite Hahn norm from NIST Table 18.19.1; recurrence/difference normalization in 18.22.2-18.22.3",
		ParameterDomain:    "alpha > -1, beta > -1, N nonnegative integer",
		Definition:         "finite discrete orthogonal polynomials on {0,...,N}",
		Orthogonality:      "sum_{x=0}^{N} Q_m(x;alpha,beta,N)*Q_n(x;alpha,beta,N)*w_x = h_n*delta_{mn}",
		Recurrence:         "-x*p_n = A_n*p_{n+1}-(A_n+C_n)*p_n+C_n*p_{n-1}; A_n,C_n are NIST 18.22.2-18.22.3",
		DifferenceEquation: "A(x)*p_n(x+1)-(A(x)+C(x))*p_n(x)+C(x)*p_n(x-1)-n*(n+alpha+beta+1)*p_n(x)=0",
		Derivative:         "Delta_x Q_n = -n*(n+alpha+beta+1)/((alpha+1)*N)*Q_{n-1}(x;alpha+1,beta+1,N-1)",
		GeneratingFunction: "1F1(-x;alpha+1;-z)*1F1(x-N;beta+1;z) = sum_{n=0}^{N} (-N)_n/((beta+1)_n*n!)*Q_n*z^n",
		Hypergeometric:     "Q_n(x;alpha,beta,N) = 3F2(-n,n+alpha+beta+1,-x;alpha+1,-N;1)",
		Limits:             "Hahn -> Krawtchouk, Meixner, and Jacobi",
		Zeros:              "finite-set orthogonal zeros are real and simple in the convex hull of the support",
		Source:             "NIST DLMF 18.19-18.23",
	},
	{
		Key:                "krawtchouk",
		Aliases:            []string{"krawtchouk_k", "krawtchoukp"},
		Name:               "Krawtchouk polynomials",
		Class:              "Hahn discrete",
		Symbol:             "KrawtchoukK(n,x,p,N) = K_n(x;p,N)",
		Support:            "{0,1,...,N}",
		Weight:             "w_x = binomial(N,x)*p^x*(1-p)^(N-x)",
		Norm:               "h_n = ((1-p)/p)^n/binomial(N,n)",
		ParameterDomain:    "0 < p < 1, N nonnegative integer",
		Definition:         "finite binomial-weight discrete orthogonal polynomials",
		Orthogonality:      "sum_{x=0}^{N} K_m(x;p,N)*K_n(x;p,N)*w_x = h_n*delta_{mn}",
		Recurrence:         "satisfies the Hahn-class recurrence 18.22.2 with A_n,C_n from NIST Table 18.22.1",
		DifferenceEquation: "Hahn-class second-order finite-difference equation 18.22.12",
		Derivative:         "Delta_x K_n(x;p,N) = -n/(p*N)*K_{n-1}(x;p,N-1)",
		GeneratingFunction: "(1-((1-p)/p)*z)^x*(1+z)^(N-x) = sum_{n=0}^{N} binomial(N,n)*K_n(x;p,N)*z^n",
		Hypergeometric:     "K_n(x;p,N) = 2F1(-n,-x;-N;1/p)",
		Limits:             "Hahn -> Krawtchouk; Krawtchouk -> Charlier",
		Source:             "NIST DLMF 18.19-18.23",
	},
	{
		Key:                "meixner",
		Aliases:            []string{"meixnerm"},
		Name:               "Meixner polynomials",
		Class:              "Hahn discrete",
		Symbol:             "MeixnerM(n,x,beta,c) = M_n(x;beta,c)",
		Support:            "{0,1,2,...}",
		Weight:             "w_x = (beta)_x*c^x/x!",
		Norm:               "h_n = c^(-n)*n!/(beta)_n*(1-c)^(-beta)",
		ParameterDomain:    "beta > 0, 0 < c < 1",
		Definition:         "countable discrete orthogonal polynomials",
		Orthogonality:      "sum_{x>=0} M_m(x;beta,c)*M_n(x;beta,c)*(beta)_x*c^x/x! = h_n*delta_{mn}",
		Recurrence:         "satisfies the Hahn-class recurrence 18.22.2 with Table 18.22.1 coefficients",
		DifferenceEquation: "Hahn-class second-order finite-difference equation 18.22.12",
		Derivative:         "Delta_x M_n(x;beta,c) = -n*(1-c)/(beta*c)*M_{n-1}(x;beta+1,c)",
		GeneratingFunction: "(1-z/c)^x*(1-z)^(-x-beta) = sum_{n>=0} (beta)_n/n!*M_n(x;beta,c)*z^n",
		Hypergeometric:     "M_n(x;beta,c) = 2F1(-n,-x;beta;1-c^(-1))",
		Limits:             "Hahn -> Meixner; Meixner -> Charlier; Meixner -> Laguerre",
		Source:             "NIST DLMF 18.19-18.23",
	},
	{
		Key:                "charlier",
		Aliases:            []string{"charlierc"},
		Name:               "Charlier polynomials",
		Class:              "Hahn discrete",
		Symbol:             "CharlierC(n,x,a) = C_n(x,a)",
		Support:            "{0,1,2,...}",
		Weight:             "w_x = a^x/x!",
		Norm:               "h_n = n!*exp(a)/a^n",
		ParameterDomain:    "a > 0",
		Definition:         "Poisson-weight discrete orthogonal polynomials",
		Orthogonality:      "sum_{x>=0} C_m(x,a)*C_n(x,a)*a^x/x! = h_n*delta_{mn}",
		Recurrence:         "satisfies the Hahn-class recurrence 18.22.2 with Table 18.22.1 coefficients",
		DifferenceEquation: "Hahn-class second-order finite-difference equation 18.22.12",
		Derivative:         "Delta_x C_n(x,a) = -n/a*C_{n-1}(x,a)",
		GeneratingFunction: "exp(z)*(1-z/a)^x = sum_{n>=0} C_n(x,a)*z^n/n!",
		Hypergeometric:     "C_n(x,a) = 2F0(-n,-x;-;-1/a)",
		Limits:             "Krawtchouk and Meixner limit to Charlier; Charlier scales to Hermite",
		Source:             "NIST DLMF 18.19-18.23",
	},
	{
		Key:                "meixner_pollaczek",
		Aliases:            []string{"pollaczek", "meixnerpollaczek"},
		Name:               "Meixner-Pollaczek polynomials",
		Class:              "Hahn continuous imaginary-difference",
		Symbol:             "MeixnerPollaczekP(n,lambda,phi,x) = P_n^(lambda)(x;phi)",
		Support:            "(-infinity,infinity)",
		Weight:             "w(x)=|Gamma(lambda+i*x)|^2*exp((2*phi-pi)*x)",
		Norm:               "h_n = 2*pi*Gamma(n+2*lambda)/((2*sin(phi))^(2*lambda)*n!)",
		ParameterDomain:    "lambda > 0, 0 < phi < pi",
		Definition:         "continuous orthogonal polynomials governed by central difference in the imaginary direction",
		Orthogonality:      "int_{-infinity}^{infinity} P_m^(lambda)(x;phi)*P_n^(lambda)(x;phi)*w(x) dx = h_n*delta_{mn}",
		Recurrence:         "(n+1)*p_{n+1}=2*(x*sin(phi)+(n+lambda)*cos(phi))*p_n-(n+2*lambda-1)*p_{n-1}",
		DifferenceEquation: "A(x)*p_n(x+i)-(A(x)+C(x))*p_n(x)+C(x)*p_n(x-i)+2*n*sin(phi)*p_n=0",
		Derivative:         "delta_x P_n^(lambda)(x;phi)=2*sin(phi)*P_{n-1}^(lambda+1/2)(x;phi)",
		GeneratingFunction: "(1-exp(i*phi)*z)^(-lambda+i*x)*(1-exp(-i*phi)*z)^(-lambda-i*x)=sum P_n*z^n",
		Hypergeometric:     "P_n^(lambda)(x;phi) = (2*lambda)_n/n!*exp(i*n*phi)*2F1(-n,lambda+i*x;2*lambda;1-exp(-2*i*phi))",
		Limits:             "continuous dual Hahn -> Meixner-Pollaczek; Meixner-Pollaczek -> Laguerre",
		Source:             "NIST DLMF 18.19-18.23, 18.26.8",
	},
	{
		Key:                "wilson",
		Aliases:            []string{"wilsonw"},
		Name:               "Wilson polynomials",
		Class:              "Wilson continuous",
		Symbol:             "WilsonW(n,y^2,a,b,c,d) = W_n(y^2;a,b,c,d)",
		Support:            "x=y^2, y in (0,infinity)",
		Weight:             "w(y^2)=1/(2*y)*|prod_j Gamma(a_j+i*y)/Gamma(2*i*y)|^2",
		Norm:               "h_n = n!*2*pi*prod_{j<ell} Gamma(n+a_j+a_ell)/((2*n-1+sum_j a_j)*Gamma(n-1+sum_j a_j))",
		ParameterDomain:    "positive real parts and conjugation conditions ensuring positive weight",
		Definition:         "top continuous family in the Wilson branch of the Askey scheme",
		Orthogonality:      "int_0^infinity W_m(y^2)*W_n(y^2)*w(y^2) d(y^2) = h_n*delta_{mn}",
		DifferenceEquation: "central-difference lowering relation in y divided by delta_y(y^2)",
		Derivative:         "delta_y W_n(y^2)/delta_y(y^2) = -n*(n+a+b+c+d-1)*W_{n-1}(y^2;a+1/2,b+1/2,c+1/2,d+1/2)",
		GeneratingFunction: "product of two 2F1 factors = sum W_n*z^n/((a+d)_n*(b+c)_n*n!)",
		Hypergeometric:     "W_n(y^2;a,b,c,d) = (a+b)_n*(a+c)_n*(a+d)_n*4F3(-n,n+a+b+c+d-1,a+i*y,a-i*y; a+b,a+c,a+d; 1)",
		Limits:             "Wilson -> continuous dual Hahn, continuous Hahn, and Jacobi",
		Source:             "NIST DLMF 18.25.2-18.26.18",
	},
	{
		Key:                "racah",
		Aliases:            []string{"racahr"},
		Name:               "Racah polynomials",
		Class:              "Wilson discrete",
		Symbol:             "RacahR(n,y*(y+gamma+delta+1),alpha,beta,gamma,delta)",
		Support:            "y=0,1,...,N with quadratic lattice x=y*(y+gamma+delta+1)",
		Weight:             "omega_y = (alpha+1)_y*(beta+delta+1)_y*(gamma+1)_y*(gamma+delta+2)_y/((-alpha+gamma+delta+1)_y*(-beta+gamma+1)_y*(delta+1)_y*y!)",
		Norm:               "h_n = NIST 18.25.12 finite product in Pochhammer symbols",
		ParameterDomain:    "one upper parameter terminates at -N plus positivity constraints in NIST 18.25.1",
		Definition:         "top finite discrete family in the Wilson/Racah branch",
		Orthogonality:      "sum_{y=0}^{N} R_m(lambda(y))*R_n(lambda(y))*((gamma+delta+1+2*y)/(gamma+delta+1+y))*omega_y = h_n*delta_{mn}",
		DifferenceEquation: "quadratic-lattice finite-difference equation",
		Derivative:         "Delta_y R_n(lambda(y))/Delta_y(lambda(y)) = n*(n+alpha+beta+1)/((alpha+1)*(beta+delta+1)*(gamma+1))*R_{n-1}(lambda(y+1);alpha+1,beta+1,gamma+1,delta)",
		Hypergeometric:     "R_n(lambda(y)) = 4F3(-n,n+alpha+beta+1,-y,y+gamma+delta+1;alpha+1,beta+delta+1,gamma+1;1)",
		Limits:             "Racah -> dual Hahn and Hahn",
		Source:             "NIST DLMF 18.25.9-18.26.21",
	},
	{
		Key:                "askey_wilson",
		Aliases:            []string{"askeywilson", "aw"},
		Name:               "Askey-Wilson polynomials",
		Class:              "Askey-Wilson q-continuous",
		Symbol:             "AskeyWilsonP(n,cos(theta),a,b,c,d,q)",
		Support:            "[-1,1] plus possible discrete masses outside under extended parameters",
		Weight:             "2*pi*sin(theta)*w(cos(theta)) = |(exp(2*i*theta);q)_infty/(a*exp(i*theta),b*exp(i*theta),c*exp(i*theta),d*exp(i*theta);q)_infty|^2",
		Norm:               "h_0=(a*b*c*d;q)_infty/(q,a*b,a*c,a*d,b*c,b*d,c*d;q)_infty; h_n = h_0*(1-a*b*c*d*q^(n-1))*(q,a*b,a*c,a*d,b*c,b*d,c*d;q)_n/((1-a*b*c*d*q^(2*n-1))*(a*b*c*d;q)_n)",
		ParameterDomain:    "0<q<1 and pairwise products inside the unit disk for the simple continuous orthogonality case",
		Definition:         "top continuous q-family; p_n(x) with x=(z+z^-1)/2",
		Orthogonality:      "int_{-1}^{1} p_m(x)*p_n(x)*w(x) dx = h_n*delta_{mn}, with extra discrete masses in extended cases",
		DifferenceEquation: "second-order q-difference equation in z or x; top of the Askey-Wilson q-difference hierarchy",
		Hypergeometric:     "p_n(cos(theta)) = a^(-n)*(a*b,a*c,a*d;q)_n*4phi3(q^-n,a*b*c*d*q^(n-1),a*e^(i*theta),a*e^(-i*theta);a*b,a*c,a*d;q,q)",
		Limits:             "specializations include Al-Salam-Chihara, continuous q-ultraspherical, continuous q-Hermite, and q-classical limits",
		Source:             "NIST DLMF 18.28.1-18.28.8",
	},
	{
		Key:                "q_hahn",
		Aliases:            []string{"qhahn"},
		Name:               "q-Hahn polynomials",
		Class:              "q-Hahn discrete",
		Symbol:             "qHahnQ(n,x,alpha,beta,N,q)",
		Support:            "x=q^(-y), y=0,1,...,N",
		Weight:             "w_y = (alpha*q,q^(-N);q)_y*(alpha*beta*q)^(-y)/((q,beta^(-1)*q^(-N);q)_y)",
		Norm:               "h_n = exact finite q-Hahn norm; NIST references Koekoek-Swarttouw Eq. 3.6.2",
		ParameterDomain:    "terminating finite support with admissible q-parameters",
		Definition:         "q-Hahn-class finite orthogonal polynomials",
		Orthogonality:      "sum_{y=0}^{N} Q_m(q^(-y))*Q_n(q^(-y))*w_y = h_n*delta_{mn}",
		DifferenceEquation: "A(x)*p_n(q*x)+B(x)*p_n(x)+C(x)*p_n(q^(-1)*x)=lambda_n*p_n(x)",
		Hypergeometric:     "Q_n(x;alpha,beta,N;q)=3phi2(q^-n,alpha*beta*q^(n+1),x;alpha*q,q^-N;q,q)",
		Limits:             "q-Hahn is one of the top q-Hahn families; classical Hahn arises as q -> 1 under scaling",
		Source:             "NIST DLMF 18.27.1-18.27.4",
	},
	{
		Key:                "unit_circle",
		Aliases:            []string{"opuc", "szego", "rogers_szego"},
		Name:               "Orthogonal polynomials on the unit circle",
		Class:              "unit-circle",
		Symbol:             "phi_n(z)",
		Support:            "|z|=1",
		Weight:             "w(z) >= 0 on |z|=1",
		Norm:               "orthonormal normalization: (1/(2*pi*i))*int_|z|=1 phi_n(z)*conj(phi_m(z))*w(z)*dz/z = delta_{mn}",
		ParameterDomain:    "positive unit-circle measure",
		Definition:         "proper degree-n polynomials orthonormal on the unit circle",
		Orthogonality:      "(1/(2*pi*i))*int_|z|=1 phi_n(z)*conj(phi_m(z))*w(z)*dz/z = delta_{mn}",
		Recurrence:         "kappa_n*z*phi_n = kappa_{n+1}*phi_{n+1} - phi_{n+1}(0)*phi_{n+1}^*(z)",
		GeneratingFunction: "Szego-Askey and Askey/Rogers-Szego cases are explicit 2F1 or 2phi1 sums",
		Hypergeometric:     "Szego-Askey: phi_n(z)=sum_{ell=0}^{n} (lambda+1)_ell*(lambda)_{n-ell}/(ell!*(n-ell)!)*z^ell",
		Limits:             "symmetric OPUC weights induce line OPs under x=(z+z^-1)/2",
		Source:             "NIST DLMF 18.33.1-18.33.16",
	},
	{
		Key:             "disk_polynomial",
		Aliases:         []string{"disk", "zernike", "multivariate_disk"},
		Name:            "Disk polynomials",
		Class:           "multivariate",
		Symbol:          "DiskR(m,n,alpha,z) = R_{m,n}^(alpha)(z)",
		Support:         "{z=x+i*y : x^2+y^2<1}",
		Weight:          "(1-|z|^2)^alpha",
		Norm:            "orthogonality is diagonal in (m,n); exact normal constants depend on the chosen R_{m,n} normalization",
		ParameterDomain: "alpha > -1",
		Definition:      "R_{m,n}^(alpha)(r*exp(i*theta)) = exp(i*(m-n)*theta)*r^|m-n|*P_min(m,n)^(alpha,|m-n|)(2*r^2-1)/P_min(m,n)^(alpha,|m-n|)(1)",
		Orthogonality:   "double integral over unit disk of R_{m,n}(z)*R_{j,l}(conj(z))*(1-|z|^2)^alpha dxdy = 0 unless (m,n)=(j,l)",
		Hypergeometric:  "finite Jacobi-polynomial representation in NIST 18.37.1 and explicit z,conj(z) sum in 18.37.6",
		Source:          "NIST DLMF 18.37.1-18.37.6",
	},
	{
		Key:             "triangle_polynomial",
		Aliases:         []string{"triangle", "simplex_polynomial", "multivariate_triangle"},
		Name:            "Triangle Jacobi polynomials",
		Class:           "multivariate",
		Symbol:          "TriangleP(m,n,alpha,beta,gamma,x,y)",
		Support:         "0 < y < x < 1",
		Weight:          "(1-x)^alpha*(x-y)^beta*y^gamma",
		Norm:            "diagonal orthogonality constants are products of Jacobi norms after the triangular separation",
		ParameterDomain: "m >= n >= 0, alpha,beta,gamma > -1",
		Definition:      "P_{m,n}^{alpha,beta,gamma}(x,y)=P_{m-n}^{(alpha,beta+gamma+2*n+1)}(2*x-1)*x^n*P_n^(beta,gamma)(2*y/x-1)",
		Orthogonality:   "double integral over 0<y<x<1 of P_{m,n}*P_{j,l}*weight dxdy = 0 unless (m,n)=(j,l)",
		Hypergeometric:  "built from two Jacobi families",
		Source:          "NIST DLMF 18.37.7-18.37.8",
	},
	{
		Key:             "root_system",
		Aliases:         []string{"macdonald", "jack", "koornwinder", "root_system_polynomial"},
		Name:            "Root-system orthogonal polynomials",
		Class:           "multivariate root-system",
		Symbol:          "Jack/Macdonald/Koornwinder families",
		Support:         "torus modulo a finite Weyl group",
		Weight:          "root-system dependent trigonometric weight",
		Norm:            "root-system dependent norm product",
		ParameterDomain: "root-system and parameter dependent",
		Definition:      "Weyl-group symmetric trigonometric polynomials in several variables",
		Orthogonality:   "orthogonal on a torus with respect to a root-system weight",
		Limits:          "one-variable reductions include ultraspherical, Jacobi, continuous q-ultraspherical, and Askey-Wilson polynomials",
		Source:          "NIST DLMF 18.37(iii)",
	},
}

func OrthogonalPolynomialFamiliesString() (string, error) {
	lines := []string{
		"family_count = " + fmt.Sprint(len(orthogonalPolynomialFamilies)),
		"families_by_class:",
	}
	byClass := map[string][]string{}
	for _, fam := range orthogonalPolynomialFamilies {
		byClass[fam.Class] = append(byClass[fam.Class], fam.Key)
	}
	classes := make([]string, 0, len(byClass))
	for class := range byClass {
		classes = append(classes, class)
	}
	sort.Strings(classes)
	for _, class := range classes {
		sort.Strings(byClass[class])
		lines = append(lines, class+" = "+strings.Join(byClass[class], ", "))
	}
	lines = append(lines,
		"universal_relations = orthogonality, three-term recurrence, Christoffel-Darboux kernel, simple/interlacing zeros",
		"commands = orthogonal_family, orthogonal_families, orthogonal_recurrence, orthogonal_orthogonality, orthogonal_weight, orthogonal_norm, orthogonal_derivative, orthogonal_differential_equation, orthogonal_difference_equation, orthogonal_generating_function, christoffel_darboux, askey_scheme, op_application, jacobi_connection_coeff, gegenbauer_connection, laguerre_connection, hermite_linearization, gegenbauer_linearization, wilson_recurrence_data, ultraspherical_positive_sum, vietoris_inequality_data, turan_theorem_data, apery_zeta3_data, matching_polynomial",
		"source = NIST DLMF Chapter 18",
	)
	return strings.Join(lines, "\n"), nil
}

func OrthogonalPolynomialFamilyString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	return formatOrthogonalPolynomialFamily(fam), nil
}

func OrthogonalPolynomialRecurrenceString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(fam.Recurrence) == "" {
		return "", fmt.Errorf("%s does not have a recurrence formula recorded in the current table", fam.Key)
	}
	return formatBlumFields("family = "+fam.Name, "recurrence = "+fam.Recurrence, "source = "+fam.Source), nil
}

func OrthogonalPolynomialOrthogonalityString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	return formatBlumFields("family = "+fam.Name, "support = "+fam.Support, "weight = "+fam.Weight, "orthogonality = "+fam.Orthogonality, "norm = "+fam.Norm, "source = "+fam.Source), nil
}

func OrthogonalPolynomialWeightString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	return formatBlumFields("family = "+fam.Name, "support = "+fam.Support, "weight = "+fam.Weight, "parameter_domain = "+fam.ParameterDomain, "source = "+fam.Source), nil
}

func OrthogonalPolynomialNormString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	return formatBlumFields("family = "+fam.Name, "norm = "+fam.Norm, "orthogonality = "+fam.Orthogonality, "source = "+fam.Source), nil
}

func OrthogonalPolynomialDifferentialEquationString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(fam.DifferentialEquation) == "" {
		return "", fmt.Errorf("%s is not governed by an ordinary differential equation in the current table; try orthogonal_difference_equation", fam.Key)
	}
	return formatBlumFields("family = "+fam.Name, "differential_equation = "+fam.DifferentialEquation, "source = "+fam.Source), nil
}

func OrthogonalPolynomialDerivativeString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(fam.Derivative) == "" {
		return "", fmt.Errorf("%s does not have a derivative/difference-lowering formula recorded in the current table", fam.Key)
	}
	return formatBlumFields("family = "+fam.Name, "derivative_or_difference = "+fam.Derivative, "source = "+fam.Source), nil
}

func OrthogonalPolynomialDifferenceEquationString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(fam.DifferenceEquation) == "" {
		return "", fmt.Errorf("%s does not have a difference equation recorded in the current table", fam.Key)
	}
	return formatBlumFields("family = "+fam.Name, "difference_equation = "+fam.DifferenceEquation, "source = "+fam.Source), nil
}

func OrthogonalPolynomialGeneratingFunctionString(family string) (string, error) {
	fam, err := lookupOrthogonalPolynomialFamily(family)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(fam.GeneratingFunction) == "" {
		return "", fmt.Errorf("%s does not have a generating function recorded in the current table", fam.Key)
	}
	return formatBlumFields("family = "+fam.Name, "generating_function = "+fam.GeneratingFunction, "source = "+fam.Source), nil
}

func OrthogonalPolynomialChristoffelDarbouxString(family string) (string, error) {
	famName := "general orthogonal polynomial family"
	source := "NIST DLMF 18.2.12-18.2.13"
	if strings.TrimSpace(family) != "" && strings.TrimSpace(family) != "general" && strings.TrimSpace(family) != "all" {
		fam, err := lookupOrthogonalPolynomialFamily(family)
		if err != nil {
			return "", err
		}
		famName = fam.Name
		source = fam.Source + "; " + source
	}
	return strings.Join([]string{
		"family = " + famName,
		"kernel = sum_{ell=0}^{n} p_ell(x)*p_ell(y)/h_ell",
		"christoffel_darboux = (k_n/(h_n*k_{n+1}))*(p_{n+1}(x)*p_n(y)-p_n(x)*p_{n+1}(y))/(x-y)",
		"confluent = sum_{ell=0}^{n} p_ell(x)^2/h_ell = (k_n/(h_n*k_{n+1}))*(p_{n+1}'(x)*p_n(x)-p_n'(x)*p_{n+1}(x))",
		"source = " + source,
	}, "\n"), nil
}

func OrthogonalPolynomialAskeySchemeString() (string, error) {
	return strings.Join([]string{
		"scheme = Askey hierarchy and q-Askey hierarchy",
		"top_continuous = Wilson -> continuous_dual_hahn -> meixner_pollaczek -> laguerre -> hermite",
		"top_discrete = Racah -> dual_hahn -> krawtchouk -> charlier",
		"hahn_branch = Hahn -> krawtchouk, meixner, jacobi",
		"q_top_continuous = Askey-Wilson -> al_salam_chihara, continuous_q_ultraspherical, continuous_q_hermite",
		"q_top_discrete = q-Racah and q-Hahn branches",
		"q_hahn_equation = A(x)*p_n(q*x)+B(x)*p_n(x)+C(x)*p_n(q^(-1)*x)=lambda_n*p_n(x)",
		"unit_circle_bridge = symmetric OPUC weights reduce to line OPs under x=(z+z^-1)/2",
		"multivariate = disk, triangle/simplex, and root-system families extend Jacobi/Askey-Wilson data",
		"source = NIST DLMF 18.21.1, 18.26, 18.27, 18.28, 18.33, 18.37",
	}, "\n"), nil
}

func lookupOrthogonalPolynomialFamily(family string) (*orthogonalPolynomialFamilyData, error) {
	key := normalizeOrthogonalPolynomialKey(family)
	if key == "" || key == "all" || key == "list" {
		return nil, fmt.Errorf("family must name one orthogonal polynomial family")
	}
	for _, fam := range orthogonalPolynomialFamilies {
		if key == fam.Key {
			return fam, nil
		}
		for _, alias := range fam.Aliases {
			if key == normalizeOrthogonalPolynomialKey(alias) {
				return fam, nil
			}
		}
	}
	return nil, fmt.Errorf("unsupported orthogonal polynomial family %q", family)
}

func normalizeOrthogonalPolynomialKey(raw string) string {
	key := strings.ToLower(strings.TrimSpace(raw))
	key = strings.Trim(key, "\"'")
	key = strings.ReplaceAll(key, "-", "_")
	key = strings.ReplaceAll(key, " ", "_")
	key = strings.ReplaceAll(key, ".", "")
	key = strings.ReplaceAll(key, "^", "")
	key = strings.ReplaceAll(key, "{", "")
	key = strings.ReplaceAll(key, "}", "")
	key = strings.ReplaceAll(key, "(", "")
	key = strings.ReplaceAll(key, ")", "")
	return key
}

func formatOrthogonalPolynomialFamily(fam *orthogonalPolynomialFamilyData) string {
	fields := []string{
		"family = " + fam.Name,
		"key = " + fam.Key,
		"class = " + fam.Class,
		"symbol = " + fam.Symbol,
		"support = " + fam.Support,
		"weight = " + fam.Weight,
		"norm = " + fam.Norm,
		"parameter_domain = " + fam.ParameterDomain,
		"definition = " + fam.Definition,
		"orthogonality = " + fam.Orthogonality,
	}
	appendIfPresent := func(label, value string) {
		if strings.TrimSpace(value) != "" {
			fields = append(fields, label+" = "+value)
		}
	}
	appendIfPresent("recurrence", fam.Recurrence)
	appendIfPresent("differential_equation", fam.DifferentialEquation)
	appendIfPresent("derivative_or_difference", fam.Derivative)
	appendIfPresent("difference_equation", fam.DifferenceEquation)
	appendIfPresent("generating_function", fam.GeneratingFunction)
	appendIfPresent("hypergeometric", fam.Hypergeometric)
	appendIfPresent("limits", fam.Limits)
	appendIfPresent("zeros", fam.Zeros)
	fields = append(fields, "source = "+fam.Source)
	return strings.Join(fields, "\n")
}

func orthogonalFamilyRecognized(raw string) (string, bool) {
	fam, err := lookupOrthogonalPolynomialFamily(raw)
	if err != nil {
		return "", false
	}
	return fam.Key, true
}

func orthogonalExpandFormalFamily(expr, variable string, fam *orthogonalPolynomialFamilyData, lowerAST, upperAST ast.Expr, order int) (string, error) {
	if fam == nil {
		return "", fmt.Errorf("orthogonal family metadata is missing")
	}
	lines := []string{
		"family = " + fam.Name,
		"basis = " + fam.Symbol,
		"support = " + fam.Support,
		"requested_interval = [" + ast.Format(lowerAST) + ", " + ast.Format(upperAST) + "]",
		"weight = " + fam.Weight,
		"norm = " + fam.Norm,
		"coefficient_formula = c_n = <" + expr + ", p_n>/<p_n, p_n>",
		"inner_product = " + fam.Orthogonality,
	}
	if fam.DifferentialEquation != "" {
		lines = append(lines, "ode_recognition = "+fam.DifferentialEquation)
	}
	if fam.DifferenceEquation != "" {
		lines = append(lines, "difference_recognition = "+fam.DifferenceEquation)
	}
	for n := 0; n <= order; n++ {
		lines = append(lines,
			fmt.Sprintf("basis_%d = %s with n=%d", n, fam.Symbol, n),
			fmt.Sprintf("coeff_%d_formula = inner_product(%s, p_%d)/h_%d", n, expr, n, n),
		)
	}
	lines = append(lines,
		fmt.Sprintf("partial_sum_%d = sum_{n=0}^{%d} c_n*p_n(%s)", order, order, variable),
		"status = formal_registry_expansion",
		"note = exact coefficient evaluation is delegated to the family-specific inner product; no unsupported coefficients were fabricated",
		"source = "+fam.Source,
	)
	return strings.Join(lines, "\n"), nil
}
