package cmd

var replAsymptoticSpecialHelp = map[string]replCommandHelpEntry{
	"watson_lemma": {Name: "watson_lemma", Usage: "watson_lemma(f, x, a, b, z, N)", Description: "Watson-lemma asymptotic for Laplace germs",
		Theory:  "Applies Watson's lemma to integrals of the form integral_0^infinity f(t^a)t^b exp(-z t) dt with a>0 and b>-1. The command extracts the Maclaurin coefficients of f at 0 and returns the first N+1 asymptotic terms Σ a_n Gamma(an+b+1)/z^(an+b+1).",
		Example: "watson_lemma(exp(-x), x, 1, 0, z, 2)", Output: "1/z - 1/(z^2) + 1/(z^3) + remainder = O(1/(z^4))",
		Interpret: "For f(x)=e^{-x}, the Laplace-type integral inherits the Maclaurin coefficients 1,-1,1/2,... and Watson's lemma turns them into inverse powers of z weighted by Gamma factors.", Topic: "calculus"},
	"steepest_descent": {Name: "steepest_descent", Usage: "steepest_descent(g, h, t, t0, z[, endpoint|interior])", Description: "Leading steepest-descent saddle term",
		Theory:  "Certifies h'(t0)=0 and h''(t0) != 0, then reports Dettman's leading simple-saddle descent-path term for integrals g(t) exp(z h(t))dt. The command is a theorem surface: it states the contour/deformation assumptions instead of pretending to solve arbitrary descent contours.",
		Example: "steepest_descent(1, -t^2, t, 0, z)", Output: "leading = exp((z)*(0))*sqrt(pi/(-2*(z)*(-2)))",
		Interpret: "The saddle at 0 is nondegenerate, so the local Gaussian term controls the endpoint descent contribution.", Topic: "calculus"},
	"stationary_phase": {Name: "stationary_phase", Usage: "stationary_phase(g, h, t, a, x[, endpoint|interior])", Description: "Leading stationary-phase term",
		Theory:  "Certifies h'(a)=0 and h''(a) != 0, then reports Dettman's leading stationary-phase term for g(t)exp(i*x*h(t)) as x -> +infinity. Endpoint mode follows Dettman's half-neighborhood theorem; interior mode doubles the local contribution.",
		Example: "stationary_phase(1, t^2, t, 0, x)", Output: "leading = sqrt(pi)*exp(i*pi/4)/sqrt(2*x*2)",
		Interpret: "Away from the stationary point the oscillations cancel to lower order; the certified quadratic phase at 0 supplies the leading term.", Topic: "calculus"},
	"besselj_stationary_phase": {Name: "besselj_stationary_phase", Usage: "besselj_stationary_phase(n, x)", Description: "Bessel J large-x stationary-phase asymptotic",
		Theory:  "Implements Dettman Example 10.3.4: for fixed integer n, the stationary point theta=pi/2 in the integral representation of J_n(x) gives the leading oscillatory term.",
		Example: "besselj_stationary_phase(n, x)", Output: "sqrt(2/(pi*x))*cos(x - n*pi/2 - pi/4)",
		Interpret: "This is the classical large-x Bessel J asymptotic for fixed order.", Topic: "calculus"},
	"airy": {Name: "airy", Usage: "airy(z[, N])", Description: "Alias for the Airy Ai function summary",
		Theory:  "Returns the defining Airy equation y''-z y=0 together with the large-z asymptotic expansion of Ai(z). The correction coefficients follow the standard Airy asymptotic recurrence.",
		Example: "airy(x, 1)", Output: "function = AiryAi(x)",
		Interpret: "This is the decaying Airy branch: along the positive real axis it behaves like exp(-(2/3)x^(3/2)) divided by 2*sqrt(pi)*x^(1/4).", Topic: "calculus"},
	"airy_ai": {Name: "airy_ai", Usage: "airy_ai(z[, N])", Description: "Airy Ai function and asymptotic expansion",
		Theory:  "Summarizes the Airy Ai solution of y''-z y=0 and reports its steepest-descent asymptotic expansion Ai(z) ~ exp(-(2/3)z^(3/2))/(2*sqrt(pi) z^(1/4)) times a descending series in z^(-3/2).",
		Example: "airy_ai(x, 2)", Output: "exp(-(2/3)*(x^(3/2)))/(2*sqrt(pi)*x^(1/4))*(1 - (5/48)/x^(3/2) + ...)",
		Interpret: "Ai is the exponentially decaying Airy branch for positive x, so it is the branch Dettman obtains from the steepest-descent contour.", Topic: "calculus"},
	"airy_bi": {Name: "airy_bi", Usage: "airy_bi(z[, N])", Description: "Airy Bi function and asymptotic expansion",
		Theory:  "Summarizes the companion Airy solution Bi(z) of y''-z y=0 and reports the standard growing asymptotic expansion Bi(z) ~ exp((2/3)z^(3/2))/(sqrt(pi) z^(1/4)) times a descending series in z^(-3/2).",
		Example: "airy_bi(x, 1)", Output: "exp((2/3)*(x^(3/2)))/(sqrt(pi)*x^(1/4))*(1 + (5/48)/x^(3/2) + ...)",
		Interpret: "Bi is the growing Airy branch for positive x, so it complements the decaying Ai solution in the Airy basis.", Topic: "calculus"},
	"fresnel_c": {Name: "fresnel_c", Usage: "fresnel_c(x[, N])", Description: "Fresnel C integral and large-x asymptotic expansion",
		Theory:  "Returns the defining integral C(x)=integral_0^x cos(t^2)dt together with the large-real-x asymptotic expansion around the limiting value sqrt(pi/8), using Dettman's P(x),Q(x) decomposition.",
		Example: "fresnel_c(x, 1)", Output: "sqrt(pi/8) + sin(x^2)/(2*x) - cos(x^2)/(4*x^3) + ...",
		Interpret: "C(x) approaches sqrt(pi/8) with oscillatory corrections whose amplitudes decay like inverse odd powers of x.", Topic: "calculus"},
	"fresnel_s": {Name: "fresnel_s", Usage: "fresnel_s(x[, N])", Description: "Fresnel S integral and large-x asymptotic expansion",
		Theory:  "Returns the defining integral S(x)=integral_0^x sin(t^2)dt together with the large-real-x asymptotic expansion around the limiting value sqrt(pi/8), again using the P(x),Q(x) auxiliary expansions.",
		Example: "fresnel_s(x, 1)", Output: "sqrt(pi/8) - cos(x^2)/(2*x) - sin(x^2)/(4*x^3) + ...",
		Interpret: "S(x) shares the same limiting value as C(x), but the oscillatory correction phase is shifted by the sine/cosine swap.", Topic: "calculus"},
}

func init() {
	for k, v := range replAsymptoticSpecialHelp {
		replCommandHelpRegistry[k] = v
		replCommandTopics[k] = "calculus"
	}
	alias := replAsymptoticSpecialHelp["besselj_stationary_phase"]
	alias.Name = "stationary_phase_bessel"
	alias.Usage = "stationary_phase_bessel(n, x)"
	replCommandHelpRegistry["stationary_phase_bessel"] = alias
	replCommandTopics["stationary_phase_bessel"] = "calculus"
}
