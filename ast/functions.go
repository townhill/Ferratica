package ast

import "strings"

// The names of the functions of the engine. One function has many spellings: elliptic_f and EllipticF, airy_ai and
// AiryAi, asin and arcsin. This table is the only place that says which spellings are the same function, for the
// evaluators, the derivatives, the definite integrals, the output and the LaTeX writer.
//
// A function is identified by its key. The same spelling can be two functions with different numbers of arguments:
// psi(x) is the digamma function and psi(n, x) a polygamma function, EllipticE(m) is the complete integral. The parser
// keeps every name as it is written, so that an answer can be printed in the words of the question; the key is
// looked up where the meaning matters.

// FunctionInfo is one function and its spellings.
type FunctionInfo struct {
	// Key identifies the function. It is in lower case, and it is one of the spellings unless another function
	// has that spelling too.
	Key string
	// Args holds the numbers of arguments with which the spellings mean this function; empty for any number.
	Args []int
	// Spellings are the names in lower case.
	Spellings []string
	// Output is the spelling that a tidied answer has; "" leaves the name as it is written.
	Output string
	// AsWritten are the spellings that a tidied answer keeps although Output is set.
	AsWritten []string
	// LaTeX is the operator of the LaTeX writer; "" for the general rule of latexFuncName.
	LaTeX string
}

func function(key, output, spellings string, args ...int) FunctionInfo {
	return FunctionInfo{Key: key, Output: output, Spellings: strings.Fields(spellings), Args: args}
}

func (f FunctionInfo) latex(name string) FunctionInfo { f.LaTeX = name; return f }

func (f FunctionInfo) asWritten(names ...string) FunctionInfo { f.AsWritten = names; return f }

// functionTable lists the functions. Where a spelling belongs to several, the first one is meant when the number of
// arguments fits none of them.
//
// The elliptic integrals take the parameter m = k^2, not the modulus k (NIST Handbook 19.2.4-19.2.8 write k):
// EllipticF(phi, m), EllipticE(phi, m), EllipticPi(n, phi, m), EllipticK(m), EllipticE(m), and so do the functions of
// Jacobi, jacobi_sn(u, m). Only the formula sheet of the REPL, elliptic_integral_data, is written in the modulus.
var functionTable = []FunctionInfo{
	function("log", "", "log ln", 1),
	function("arcsin", "", "arcsin asin", 1),
	function("arccos", "", "arccos acos", 1),
	function("arctan", "", "arctan atan", 1),
	function("arccot", "", "arccot acot", 1),
	function("arcsec", "", "arcsec asec", 1),
	function("arccsc", "", "arccsc acsc", 1),
	function("arcsinh", "", "arcsinh asinh arsinh", 1),
	function("arccosh", "", "arccosh acosh arcosh", 1),
	function("arctanh", "", "arctanh atanh artanh", 1),
	function("arccoth", "", "arccoth acoth arcoth", 1),
	function("arcsech", "", "arcsech asech arsech", 1),
	function("arccsch", "", "arccsch acsch arcsch", 1),

	// Exponential integrals and the integrals of the circular and hyperbolic functions.
	function("ei", "Ei", "ei", 1),
	function("expintegrale", "Ei", "ei", 2),
	function("expintegrale", "ExpIntegralE", "expintegrale exponentialintegrale", 2),
	function("e1", "E1", "e1", 1),
	function("ein", "Ein", "ein", 1),
	function("li", "li", "li", 1),
	function("si", "Si", "si", 1),
	function("ci", "Ci", "ci", 1),
	function("cin", "Cin", "cin", 1),
	function("shi", "Shi", "shi", 1),
	function("chi", "Chi", "chi", 1),

	// Error functions.
	function("erf", "erf", "erf", 1),
	function("erfc", "erfc", "erfc", 1),
	function("erfi", "erfi", "erfi", 1),
	function("erfinv", "inverf", "erfinv inverf inverseerf erf_inv", 1).asWritten("erfinv", "erf_inv").latex(`\operatorname{erf}^{-1}`),
	function("erfcinv", "inverfc", "erfcinv inverfc inverseerfc erfc_inv", 1).asWritten("erfcinv", "erfc_inv").latex(`\operatorname{erfc}^{-1}`),
	function("fresnels", "FresnelS", "fresnels fresnel_s", 1),
	function("fresnelc", "FresnelC", "fresnelc fresnel_c", 1),
	function("dawsonf", "DawsonF", "dawsonf dawson", 1),
	function("goodwinstaton", "GoodwinStatonG", "goodwinstaton goodwinstatong"),
	function("repeatederfc", "RepeatedErfcIntegral", "repeatederfc ierfc inerfc"),

	// The gamma function and its relatives. FunctionKey tells the upper incomplete function Gamma(s, z) from the
	// lower one, gamma(s, z), by the capital.
	function("gamma", "gamma", "gamma", 1),
	function("gammalower", "gamma", "gamma lowergamma gammalower", 2),
	function("gammainc", "GammaInc", "gammainc gamma_inc incompletegamma uppergamma gammaupper", 2),
	function("loggamma", "", "loggamma lngamma", 1),
	function("digamma", "Digamma", "digamma", 1),
	function("digamma", "", "psi", 1),
	function("polygamma", "PolyGamma", "polygamma", 2),
	function("polygamma", "", "psi", 2),
	function("trigamma", "PolyGamma", "trigamma", 1),
	function("harmonic", "", "harmonic harmonicnumber harmonic_number", 1),
	function("beta", "Beta", "beta", 2),
	function("incompletebeta", "IncompleteBeta", "incompletebeta beta_inc betainc betaincomplete", 3),
	function("regularizedincompletebeta", "RegularizedIncompleteBeta", "regularizedincompletebeta ibeta betaregularized", 3),

	// Zeta functions and polylogarithms.
	function("zeta", "Zeta", "zeta riemannzeta", 1),
	function("hurwitzzeta", "Zeta", "zeta", 2),
	function("hurwitzzeta", "HurwitzZeta", "hurwitzzeta zeta_hurwitz", 2),
	function("periodiczeta", "PeriodicZeta", "periodiczeta periodic_zeta"),
	function("lerchphi", "LerchPhi", "lerchphi lerch lerchtranscendent"),
	function("dirichletl", "DirichletL", "dirichletl dirichlet_l"),
	function("polylog", "PolyLog", "polylog polylogarithm", 2),
	function("dilog", "Li_2", "dilog li2 li_2 dilogarithm", 1),
	function("clausen2", "Cl_2", "clausen2 cl2 cl_2 clausen", 1),
	function("ti2", "", "ti2 ti_2 invtanint inverse_tangent_integral", 1),
	function("lambertw", "", "lambertw lambert_w productlog", 1, 2),

	// Elliptic integrals and functions.
	function("ellipticf", "EllipticF", "ellipticf elliptic_f", 2),
	function("elliptice", "EllipticE", "elliptice elliptic_e", 2),
	function("completeelliptice", "EllipticE", "elliptice elliptic_e", 1),
	function("ellipticpi", "", "ellipticpi elliptic_pi", 3),
	function("completeellipticpi", "", "ellipticpi elliptic_pi", 2),
	function("elliptick", "", "elliptick elliptic_k", 1),
	function("jacobisn", "", "jacobisn jacobi_sn sn", 2).latex(`\operatorname{sn}`),
	function("jacobicn", "", "jacobicn jacobi_cn cn", 2).latex(`\operatorname{cn}`),
	function("jacobidn", "", "jacobidn jacobi_dn dn", 2).latex(`\operatorname{dn}`),

	// Airy functions.
	function("airyai", "", "airyai airy_ai", 1).latex(`\operatorname{Ai}`),
	function("airybi", "", "airybi airy_bi", 1).latex(`\operatorname{Bi}`),
	function("airyaiprime", "", "airyaiprime airy_ai_prime", 1).latex(`\operatorname{Ai}'`),
	function("airybiprime", "", "airybiprime airy_bi_prime", 1).latex(`\operatorname{Bi}'`),

	// Bessel functions and their relatives.
	function("besselj", "BesselJ", "besselj bessel_j", 2),
	function("bessely", "BesselY", "bessely bessel_y", 2),
	function("besseli", "BesselI", "besseli bessel_i", 2),
	function("besselk", "BesselK", "besselk bessel_k", 2),
	function("hankelh1", "HankelH1", "hankelh1 hankel_h1 hankel1 besselh1 bessel_h1"),
	function("hankelh2", "HankelH2", "hankelh2 hankel_h2 hankel2 besselh2 bessel_h2"),
	function("sphericalbesselj", "SphericalBesselJ", "sphericalbesselj spherical_bessel_j"),
	function("sphericalbessely", "SphericalBesselY", "sphericalbessely spherical_bessel_y"),
	function("sphericalhankelh1", "SphericalHankelH1", "sphericalhankelh1 spherical_hankel_h1 sphericalhankel1"),
	function("sphericalhankelh2", "SphericalHankelH2", "sphericalhankelh2 spherical_hankel_h2 sphericalhankel2"),
	function("sphericalbesseli1", "SphericalBesselI1", "sphericalbesseli1 spherical_bessel_i1 modifiedsphericalbesseli1"),
	function("sphericalbesseli2", "SphericalBesselI2", "sphericalbesseli2 spherical_bessel_i2 modifiedsphericalbesseli2"),
	function("sphericalbesselk", "SphericalBesselK", "sphericalbesselk spherical_bessel_k modifiedsphericalbesselk"),
	function("kelvinber", "KelvinBer", "kelvinber ber"),
	function("kelvinbei", "KelvinBei", "kelvinbei bei"),
	function("kelvinker", "KelvinKer", "kelvinker ker"),
	function("kelvinkei", "KelvinKei", "kelvinkei kei"),
	function("struveh", "StruveH", "struveh struve_h"),
	function("struvek", "StruveK", "struvek struve_k"),
	function("struvel", "ModifiedStruveL", "struvel struve_l modifiedstruvel modified_struve_l"),
	function("struvem", "ModifiedStruveM", "struvem modifiedstruvem modified_struve_m"),
	function("lommelsmalls", "LommelSmallS", "lommelsmalls lommels lommel_s smalllommel"),
	function("lommelbigs", "LommelBigS", "lommelbigs lommel_capital_s biglommel"),
	function("lommelsmallsprime", "LommelSmallSPrime", "lommelsmallsprime lommel_small_s_prime"),
	function("lommelbigsprime", "LommelBigSPrime", "lommelbigsprime lommel_big_s_prime"),
	function("angerj", "AngerJ", "angerj anger_j"),
	function("webere", "WeberE", "webere weber_e"),
	function("associatedangerwebera", "AssociatedAngerWeberA", "associatedangerwebera angerwebera anger_weber_a"),
	function("associatedangerweberaprime", "AssociatedAngerWeberAPrime", "associatedangerweberaprime angerweberaprime anger_weber_a_prime"),

	// Hypergeometric functions and their relatives.
	function("hypergeometric1f1", "Hypergeometric1F1", "hypergeometric1f1 hyp1f1 kummerm", 3),
	function("hypergeometric2f1", "Hypergeometric2F1", "hypergeometric2f1 hyp2f1", 4),
	function("hypergeometricpfq", "HypergeometricPFQ", "hypergeometricpfq hyperpfq pfq"),
	function("hypergeometricu", "HypergeometricU", "hypergeometricu hyperu kummeru tricomiu"),
	function("meijerg", "MeijerG", "meijerg meijer_g"),
	function("whittakerm", "WhittakerM", "whittakerm whittaker_m"),
	function("whittakerw", "WhittakerW", "whittakerw whittaker_w"),
	function("paraboliccylinderu", "ParabolicCylinderU", "paraboliccylinderu parabolic_cylinder_u pcfu pcu weberu"),
	function("paraboliccylinderv", "ParabolicCylinderV", "paraboliccylinderv parabolic_cylinder_v pcfv pcv weberv"),
	function("paraboliccylinderd", "ParabolicCylinderD", "paraboliccylinderd parabolic_cylinder_d pcfd pcd"),
	function("paraboliccylinderw", "ParabolicCylinderW", "paraboliccylinderw parabolic_cylinder_w pcfw pcw weberw"),
	function("paraboliccylinderwprime", "ParabolicCylinderWPrime", "paraboliccylinderwprime parabolic_cylinder_w_prime pcfwprime pcwprime weberwprime"),

	// Orthogonal polynomials, for any degree.
	function("legendrep", "", "legendrep legendre_p legendre", 2),
	function("hermiteh", "", "hermiteh hermite_h hermite", 2),
	function("chebyshevt", "", "chebyshevt chebyshev_t", 2),
	function("chebyshevu", "", "chebyshevu chebyshev_u", 2),
	function("laguerrel", "LaguerreL", "laguerrel laguerre_l", 2, 3),
	function("laguerrel", "", "laguerre", 2, 3),
	function("gegenbauerc", "", "gegenbauerc gegenbauer_c gegenbauer ultrasphericalc ultraspherical", 3),
	function("jacobip", "", "jacobip jacobi_p", 4),
}

// functionsBySpelling are the functions of each spelling, in the order of the table.
var functionsBySpelling = func() map[string][]*FunctionInfo {
	out := map[string][]*FunctionInfo{}
	for i := range functionTable {
		f := &functionTable[i]
		for _, s := range f.Spellings {
			out[s] = append(out[s], f)
		}
	}
	return out
}()

// AnyArgs is a number of arguments for LookupFunction that is not known.
const AnyArgs = -1

// LookupFunction finds the function that a name means with a number of arguments. A name whose number of arguments
// fits no function gives the first one with that spelling, so that its caller can say what is wrong with the call.
func LookupFunction(name string, args int) (FunctionInfo, bool) {
	name = strings.TrimSpace(name)
	if args == 2 && (name == "GAMMA" || name == "Gamma") {
		return LookupFunction("gammainc", args) // the capital is the upper function (NIST Handbook 8.2.2)
	}
	found := functionsBySpelling[strings.ToLower(name)]
	if len(found) == 0 {
		return FunctionInfo{}, false
	}
	for _, f := range found {
		if len(f.Args) == 0 {
			return *f, true
		}
		for _, n := range f.Args {
			if n == args {
				return *f, true
			}
		}
	}
	return *found[0], true
}

// FunctionKey is the key of the function that a name means with a number of arguments, and the name in lower case for
// one that is not in the table.
func FunctionKey(name string, args int) string {
	if f, ok := LookupFunction(name, args); ok {
		return f.Key
	}
	return strings.ToLower(strings.TrimSpace(name))
}

// FunctionSpellings are all names, in lower case, of the function with a key.
func FunctionSpellings(key string) []string {
	var out []string
	for i := range functionTable {
		if functionTable[i].Key == key {
			out = append(out, functionTable[i].Spellings...)
		}
	}
	return out
}

// FunctionTable is a copy of the table.
func FunctionTable() []FunctionInfo { return append([]FunctionInfo(nil), functionTable...) }

// FunctionOutputName is the spelling of a name in a tidied answer. ok is false where the name stays as it is.
func FunctionOutputName(name string) (output string, ok bool) {
	lower := strings.ToLower(strings.TrimSpace(name))
	for _, f := range functionsBySpelling[lower] {
		for _, s := range f.AsWritten {
			if s == lower {
				return "", false
			}
		}
		if f.Output != "" {
			return f.Output, true
		}
	}
	return "", false
}

// CatalanName is the printed name of Catalan's constant 1 - 1/3^2 + 1/5^2 - ... (NIST Handbook 25.11.40). It is a
// symbol; the call catalan(n) is a Catalan number.
const CatalanName = "Catalan"

// IsCatalanName reports the constant, in any case, like the other named constants of the evaluators.
func IsCatalanName(name string) bool { return strings.EqualFold(name, CatalanName) }
