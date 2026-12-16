package polynomial

import (
	"fmt"
	"sort"
	"strings"
)

type specialFunctionStrategyEntry struct {
	Canonical         string
	Family            string
	Aliases           []string
	DecisionOrder     []string
	ExactIdentity     []string
	Series            []string
	Asymptotic        []string
	ContinuedFraction []string
	Recurrence        []string
	Numerical         []string
	ErrorControl      []string
	Stokes            []string
	Validity          []string
	Source            []string
}

var specialFunctionStrategyEntries = []specialFunctionStrategyEntry{
	{
		Canonical: "AsymptoticMethods", Family: "general asymptotic strategy",
		Aliases: []string{"asymptotic", "asymptotics", "watson", "laplace_method", "stationary_phase", "steepest_descent", "mellin"},
		DecisionOrder: []string{
			"prefer exact simplification/connection formulas before any limiting expansion",
			"use a convergent Taylor/Frobenius/local series when inside its proved domain",
			"use recurrence or connection formulas to move the argument/order into a stable region",
			"use source-backed continued fractions or quadrature when they are convergent and better conditioned",
			"use Poincare/generalized asymptotic expansions only with explicit sector/scale metadata",
		},
		ExactIdentity: []string{"operations on asymptotic expansions are allowed like formal series, but differentiation requires analyticity/interior-sector hypotheses"},
		Series:        []string{"Poincare expansions are unique for a specified asymptotic scale; generalized scales need explicit phi_(s+1)=o(phi_s) ordering"},
		Asymptotic:    []string{"Watson lemma, Laplace endpoint, saddle/steepest-descent, stationary phase, Mellin-transform, distributional, differential-equation, difference-equation, and sum/sequence methods"},
		ErrorControl:  []string{"do not infer accuracy solely from decreasing divergent terms; require a rigorous bound or independent nonasymptotic cross-check at the smallest intended |z|"},
		Stokes:        []string{"track sectors, boundary rays, Stokes lines, and exponentially small companion terms before using an expansion near a sector boundary"},
		Validity:      []string{"sector and parameter uniformity are part of the strategy key, not display-only annotations"},
		Source:        []string{"NIST DLMF Ch.2 lines 4881-7061; Ch.2.11 lines 7389-7600"},
	},
	{
		Canonical: "Gamma", Family: "gamma and beta",
		Aliases:           []string{"gamma", "digamma", "polygamma", "beta", "barnesg", "qgamma", "qbeta"},
		DecisionOrder:     []string{"recurrence/reflection/multiplication", "regular local series", "continued fraction for quotients/log derivatives", "Stirling/Bernoulli asymptotic in principal sectors"},
		ExactIdentity:     []string{"Gamma(z+1)=z*Gamma(z)", "Gamma(z)*Gamma(1-z)=pi/sin(pi*z)", "Beta(a,b)=Gamma(a)*Gamma(b)/Gamma(a+b)"},
		Series:            []string{"log(Gamma(1+z)) and reciprocal-Gamma series around the origin; polygamma zeta series where convergent"},
		Asymptotic:        []string{"log(Gamma(z)) Stirling-Bernoulli expansion for |ph z|<=pi-delta; derived gamma-ratio asymptotics inherit this sector"},
		ContinuedFraction: []string{"use NIST gamma-function continued fractions/quotient forms before divergent Stirling terms when the quotient form is the target"},
		Recurrence:        []string{"shift z away from poles or small arguments before applying asymptotics; choose direction to avoid growth amplification"},
		Numerical:         []string{"for numerical evaluation, use exact reductions first, recurrence to a stable half-plane/strip second, then series/continued-fraction/asymptotic according to conditioning"},
		ErrorControl:      []string{"Bernoulli correction terms require remainder metadata; divergent Stirling truncation is not a certificate by itself"},
		Validity:          []string{"poles at nonpositive integers and principal-log sectors must be preserved"},
		Source:            []string{"NIST DLMF 5.2, 5.5, 5.7, 5.9-5.11, 5.15, 5.18"},
	},
	{
		Canonical: "IncompleteGamma", Family: "incomplete gamma and exponential integrals",
		Aliases:           []string{"gammainc", "uppergamma", "lowergamma", "gammap", "gammaq", "expintegrale", "e1", "ei", "ein"},
		DecisionOrder:     []string{"P/Q and lower/upper complement identities", "small-z convergent series", "continued fraction for large-z/upper-tail forms", "connection formula across sectors", "large-z exponential asymptotic"},
		ExactIdentity:     []string{"GammaLower(a,z)+GammaInc(a,z)=Gamma(a)", "P(a,z)+Q(a,z)=1", "GammaInc(0,z)=E1(z)", "E_p(z)=z^(p-1)*GammaInc(1-p,z)"},
		Series:            []string{"lower incomplete gamma series near z=0; exponential-integral local expansions with logarithmic terms where required"},
		Asymptotic:        []string{"GammaInc(a,z) and E_p(z) large-z exponential expansions with sector limits and connection corrections"},
		ContinuedFraction: []string{"continued-fraction route for incomplete gamma and generalized exponential integral tails before using a divergent tail series"},
		Recurrence:        []string{"shift a or p by recurrence only in the stable direction for the target normalized function"},
		Numerical:         []string{"choose P/series for small z and Q/continued-fraction for upper tails; avoid subtracting nearly equal complements"},
		ErrorControl:      []string{"near Stokes rays, include the exponentially small connection term or reject numeric certification"},
		Stokes:            []string{"E_p(z) connection formulas repair accuracy when ph z approaches former sector boundaries"},
		Validity:          []string{"principal branches avoid the negative real axis and the origin where powers/logs occur"},
		Source:            []string{"NIST DLMF 8.2, 8.4, 8.7-8.9, 8.11, 8.19-8.20; Ch.2.11"},
	},
	{
		Canonical: "ErrorFresnelVoigt", Family: "error, Fresnel, Dawson, Voigt",
		Aliases:           []string{"erf", "erfc", "erfi", "fresnel", "fresnelc", "fresnels", "dawson", "dawsonf", "voigtu", "voigtv", "faddeeva"},
		DecisionOrder:     []string{"erf/erfc/Faddeeva exact connections", "entire Maclaurin series", "continued fractions or stable recurrences for tail/complex forms", "large-argument sector asymptotics"},
		ExactIdentity:     []string{"erfc(z)=1-erf(z)", "DawsonF(z)=sqrt(pi)/2*exp(-z^2)*erfi(z)", "VoigtU+i*VoigtV=sqrt(pi/(4*t))*exp(w^2)*erfc(w)"},
		Series:            []string{"entire erf/erfi/Fresnel/Dawson power series; repeated erfc integral series"},
		Asymptotic:        []string{"erfc/Faddeeva/Dawson/Fresnel large-argument expansions require sector and Stokes annotations"},
		ContinuedFraction: []string{"use erfc/Faddeeva continued-fraction style tail representations where available before direct cancellation-prone complements"},
		Numerical:         []string{"for large positive real z, compute erfc directly rather than 1-erf(z); for Voigt, route through the Faddeeva connection"},
		ErrorControl:      []string{"avoid complement subtraction in the tails unless the lost-significance risk is explicitly certified"},
		Stokes:            []string{"complex erfc/Faddeeva expansions change behavior across Stokes rays tied to exp(-z^2)"},
		Validity:          []string{"Voigt integral definition assumes real x and t>0; complex continuation follows erfc/Faddeeva"},
		Source:            []string{"NIST DLMF 7.2, 7.5, 7.7, 7.9, 7.12, 7.18, 7.19"},
	},
	{
		Canonical: "BesselCylinder", Family: "Bessel and related cylinder functions",
		Aliases:           []string{"besselj", "bessely", "besseli", "besselk", "hankelh1", "hankelh2", "struve", "lommel", "anger", "weber"},
		DecisionOrder:     []string{"connection/recurrence identities", "power series near ordinary points", "Miller/Olver recurrence for order sequences", "continued fractions for quotients", "Hankel/Debye/asymptotic expansions"},
		ExactIdentity:     []string{"J/Y/H/I/K connection formulas and Wronskians are exact normalization checks"},
		Series:            []string{"use ascending power series for small |z| where convergence and parameter poles are controlled"},
		Asymptotic:        []string{"large-z Hankel/Debye expansions and large-order uniform expansions carry explicit sectors/turning-point regimes"},
		ContinuedFraction: []string{"Bessel quotient continued fractions are preferred for logarithmic derivatives and ratio queries"},
		Recurrence:        []string{"Miller backward recurrence for recessive solutions; Olver boundary-value algorithm when forward/backward recursion is unstable"},
		Numerical:         []string{"select forward recurrence only for dominant stable solutions; otherwise use backward or boundary-value strategy"},
		ErrorControl:      []string{"recurrence strategy must record stability direction and normalization condition"},
		Validity:          []string{"branch cuts and integer-order limiting formulas are part of the canonical function data"},
		Source:            []string{"NIST DLMF 3.6, 3.10, 10.2-10.44, 11.2-11.13"},
	},
	{
		Canonical: "ConfluentHypergeometric", Family: "confluent hypergeometric and Whittaker",
		Aliases:           []string{"hyp1f1", "kummerm", "hyperu", "tricomiu", "whittakerm", "whittakerw", "paraboliccylinder"},
		DecisionOrder:     []string{"Slater/Kummer exact reductions", "M(a,b,z) power series", "U/Whittaker connection formulas", "continued fractions for quotients", "large-z asymptotics"},
		ExactIdentity:     []string{"Kummer transformation M(a,b,z)=exp(z)*M(b-a,b,-z)", "Whittaker and parabolic-cylinder reductions to confluent hypergeometric functions"},
		Series:            []string{"M(a,b,z) has a direct convergent hypergeometric series; U uses connection formulas where direct series is singular"},
		Asymptotic:        []string{"U(a,b,z)~z^(-a) and Whittaker large-z forms need principal-branch sector metadata"},
		ContinuedFraction: []string{"use NIST quotient continued fractions for confluent/Whittaker functions when evaluating ratios or logarithmic derivatives"},
		Recurrence:        []string{"contiguous recurrences require the same stability checks as second-order difference equations"},
		ErrorControl:      []string{"branch-cut rejection is preferable to silently using the wrong principal continuation"},
		Validity:          []string{"principal U/Whittaker branch has cut (-infinity,0]"},
		Source:            []string{"NIST DLMF 12.2-12.14, 13.2-13.20; Ch.3.6, Ch.3.10"},
	},
	{
		Canonical: "HypergeometricMeijer", Family: "Gauss/generalized hypergeometric and Meijer G",
		Aliases:           []string{"hyp2f1", "hypergeometric2f1", "hypergeometricpfq", "meijerg"},
		DecisionOrder:     []string{"terminating/reduction identities", "Euler/Pfaff/connection transformations", "convergent pFq series", "analytic-continuation formulas", "Meijer-G Mellin-Barnes/asymptotic route"},
		ExactIdentity:     []string{"Euler/Pfaff transformations and terminating summations are exact and must precede numerical continuation"},
		Series:            []string{"pFq convergence depends on p and q; 2F1 has unit disk before continuation"},
		Asymptotic:        []string{"Meijer-G and pFq asymptotics are contour/pole-balance dependent and need source-specific sector metadata"},
		ContinuedFraction: []string{"use hypergeometric quotient continued fractions for ratio/log-derivative tasks where NIST provides them"},
		Numerical:         []string{"choose transformations to reduce |z| or move away from branch cuts before summing"},
		ErrorControl:      []string{"record branch and convergence class; never infer convergence from a finite partial sum alone"},
		Validity:          []string{"2F1 principal continuation has cut [1,+infinity); Meijer-G depends on contour pole separation"},
		Source:            []string{"NIST DLMF 15.2-15.10, 16.2-16.21; Ch.3.10"},
	},
	{
		Canonical: "ContinuedFractionMethods", Family: "continued fractions and rational approximation",
		Aliases:           []string{"continued_fraction", "continuedfractions", "qd", "quotientdifference", "pade", "chebyshev", "rational_approximation"},
		DecisionOrder:     []string{"use known source formula first", "derive S/J fraction from a series only if coefficients are exact/nonzero", "evaluate by stable backward/forward-series/Steed algorithm", "fall back to Pade/Chebyshev only with explicit approximation status"},
		ExactIdentity:     []string{"nth convergent of the constructed C-fraction can match nth partial series sum, but this does not guarantee a better convergence domain"},
		ContinuedFraction: []string{"S-fraction coefficients can be generated by the quotient-difference rhombus rule; J-fraction convergents match even S-fraction convergents"},
		Numerical:         []string{"backward recurrence is generally more stable than raw forward A_n/B_n recurrence; forward-series and Steed algorithms avoid scaling issues"},
		ErrorControl:      []string{"the quotient-difference algorithm is frequently unstable and should use exact or high-precision arithmetic"},
		Validity:          []string{"continued-fraction convergence domain is formula-specific and must not be inherited blindly from the original power series"},
		Source:            []string{"NIST DLMF 3.10 lines 9667-9848"},
	},
}

// SpecialFunctionStrategyString returns the source-backed strategy metadata used
// to choose safe symbolic/numeric routes for special functions.
func SpecialFunctionStrategyString(topicRaw ...string) (string, error) {
	if len(topicRaw) > 1 {
		return "", fmt.Errorf("usage: special_function_strategy([name|list])")
	}
	if len(topicRaw) == 0 || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "" || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "list" || normalizeSpecialFunctionRegistryKey(topicRaw[0]) == "all" {
		names := make([]string, 0, len(specialFunctionStrategyEntries))
		for _, entry := range specialFunctionStrategyEntries {
			names = append(names, entry.Canonical+" ("+entry.Family+")")
		}
		sort.Strings(names)
		return strings.Join([]string{
			"strategy_registry = NIST special-function evaluation/asymptotic strategies",
			"decision_order = exact identities -> convergent/local series -> stable recurrence/connection -> continued fraction/quadrature -> asymptotic expansion with sector and error metadata",
			"entries = " + strings.Join(names, "; "),
			"source = NIST DLMF Chapters 2-3 plus function-family chapters",
		}, "\n"), nil
	}
	entry, ok := specialFunctionStrategyLookup(topicRaw[0])
	if !ok {
		return "", fmt.Errorf("unknown special-function strategy entry %q", topicRaw[0])
	}
	return formatSpecialFunctionStrategyEntry(entry), nil
}

func specialFunctionStrategyLookup(name string) (specialFunctionStrategyEntry, bool) {
	key := normalizeSpecialFunctionRegistryKey(name)
	if canonical, ok := specialFunctionCanonicalRegistryName(name); ok {
		key = normalizeSpecialFunctionRegistryKey(canonical)
	}
	for _, entry := range specialFunctionStrategyEntries {
		if normalizeSpecialFunctionRegistryKey(entry.Canonical) == key {
			return entry, true
		}
		for _, alias := range entry.Aliases {
			if normalizeSpecialFunctionRegistryKey(alias) == key {
				return entry, true
			}
		}
	}
	if registryEntry, ok := specialFunctionRegistryLookup(name); ok {
		familyKey := normalizeSpecialFunctionRegistryKey(registryEntry.Family)
		for _, entry := range specialFunctionStrategyEntries {
			if normalizeSpecialFunctionRegistryKey(entry.Family) == familyKey {
				return entry, true
			}
		}
	}
	return specialFunctionStrategyEntry{}, false
}

func formatSpecialFunctionStrategyEntry(entry specialFunctionStrategyEntry) string {
	lines := []string{
		"canonical = " + entry.Canonical,
		"family = " + entry.Family,
		"aliases = " + strings.Join(entry.Aliases, ", "),
	}
	appendClass := func(label string, vals []string) {
		for i, val := range vals {
			key := label
			if len(vals) > 1 {
				key = fmt.Sprintf("%s_%d", label, i+1)
			}
			lines = append(lines, key+" = "+val)
		}
	}
	appendClass("decision_order", entry.DecisionOrder)
	appendClass("exact", entry.ExactIdentity)
	appendClass("series", entry.Series)
	appendClass("asymptotic", entry.Asymptotic)
	appendClass("continued_fraction", entry.ContinuedFraction)
	appendClass("recurrence", entry.Recurrence)
	appendClass("numerical", entry.Numerical)
	appendClass("error_control", entry.ErrorControl)
	appendClass("stokes", entry.Stokes)
	appendClass("validity", entry.Validity)
	appendClass("source", entry.Source)
	return strings.Join(lines, "\n")
}
