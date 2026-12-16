package algebraic

import (
	"math/big"
	"sort"

	"ferratica/polynomial"
)

// poleSupportSpecializationAttempts is how many parameter points are tried when a point loses
// the degree of the denominator or of the discriminant. One point that keeps both decides the
// fast path; the others exist only to step off a vanishing leading coefficient.
const poleSupportSpecializationAttempts = 4

// poleSupportSpecializationPrimes are the values the parameters take, cycled per attempt.
// Distinct primes keep accidental cancellations between parameters rare.
var poleSupportSpecializationPrimes = []int64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

// stripDiscriminantSupport removes from remaining every factor it shares with disc, by repeated
// gcd and exact division, and returns what is left. ok is false when a gcd or a division failed
// or was not exact, so the caller chooses what an undecided strip means.
func stripDiscriminantSupport(
	remaining, disc *polynomial.PolyOverField,
	gcd func(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, error),
	divide func(a, b *polynomial.PolyOverField) (*polynomial.PolyOverField, *polynomial.PolyOverField, error),
) (rest *polynomial.PolyOverField, ok bool) {
	maxSteps := remaining.Degree() + 1
	for steps := 0; remaining.Degree() > 0 && steps < maxSteps; steps++ {
		common, err := gcd(remaining, disc)
		if err != nil || common == nil || common.IsZero() {
			return nil, false
		}
		if common.Degree() <= 0 {
			return remaining, true
		}
		quotient, rem, err := divide(remaining, common)
		if err != nil || quotient == nil || rem == nil || !rem.IsZero() {
			return nil, false
		}
		remaining = quotient
	}
	return remaining, true
}

// specializationProvesUnramifiedSupport reports whether one specialisation of the other
// variables PROVES that den has a factor in baseVar coprime to disc. false means "not proved",
// never "no such factor": the caller then runs the exact test.
//
// Let phi evaluate every variable but baseVar at a rational point where the leading coefficient
// of den (in baseVar) does not vanish, and let G_N = gcd(den, disc^N) over Q(others)[baseVar],
// taken primitive in Z[others][baseVar]. G_N divides den there (Gauss), so lc(G_N) | lc(den) and
// phi keeps the degree of G_N; phi(G_N) divides both phi(den) and phi(disc)^N. Hence
//
//	deg gcd(phi(den), phi(disc)^N) >= deg gcd(den, disc^N)        for every N.
//
// This is the inequality of Brown 1971, Sec. 4.3, Algorithm M step (8) (p.491: "these relations
// imply ... deg(G~) >= d"), used there for primes and in Sec. 4.5-4.6 (pp.493-495) for
// evaluations x_v = b. So if stripping phi(disc) from phi(den) leaves positive degree, stripping
// disc from den leaves at least that degree: den has support away from the discriminant.
//
// The other direction does not hold (an unlucky point can only enlarge the image gcd), which is
// why a specialised "nothing left" proves nothing. The exact test this guards is a subresultant
// PRS over Q(others); on a degree-8 denominator in six parameters it ran 768 s
// (Ferratica-2bt70).
func specializationProvesUnramifiedSupport(den, disc *polynomial.PolyMV, baseVar string) bool {
	if den == nil || disc == nil || den.IsZero() || disc.IsZero() || baseVar == "" {
		return false
	}
	denDegree := polyMVDegreeInVarLocal(den, baseVar)
	discDegree := polyMVDegreeInVarLocal(disc, baseVar)
	if denDegree <= 0 || discDegree <= 0 {
		return false
	}
	others := poleSupportOtherVariables(den, disc, baseVar)
	if len(others) == 0 {
		// Already univariate over Q: the exact test is cheap and decides both ways.
		return false
	}
	for attempt := 0; attempt < poleSupportSpecializationAttempts; attempt++ {
		subs := make(map[string]*polynomial.RationalFunc, len(others))
		for i, name := range others {
			prime := poleSupportSpecializationPrimes[(i+attempt*len(others))%len(poleSupportSpecializationPrimes)]
			subs[name] = polynomial.NewRationalConst(big.NewRat(prime+int64(attempt), 1))
		}
		denImage, ok := specializedUnivariateImage(den, subs, baseVar, denDegree)
		if !ok {
			continue
		}
		// The inequality needs only the denominator's leading coefficient. The discriminant is
		// held to its full degree as well, so a point where it merely lost roots is skipped.
		discImage, ok := specializedUnivariateImage(disc, subs, baseVar, discDegree)
		if !ok {
			continue
		}
		rest, ok := stripDiscriminantSupport(denImage, discImage, polynomial.PolyGCD, polynomial.PolyDivide)
		return ok && rest != nil && rest.Degree() > 0
	}
	return false
}

// specializedUnivariateImage substitutes subs into p and returns the image as a polynomial in
// baseVar, or ok = false when the image is not a polynomial of the required degree.
func specializedUnivariateImage(
	p *polynomial.PolyMV,
	subs map[string]*polynomial.RationalFunc,
	baseVar string,
	wantDegree int,
) (*polynomial.PolyOverField, bool) {
	image, err := substitutePolyMVWithMap(p, subs)
	if err != nil || image == nil || image.IsZero() || image.Den == nil || !image.Den.IsConstant() {
		return nil, false
	}
	if polyMVDegreeInVarLocal(image.Num, baseVar) != wantDegree {
		return nil, false
	}
	out := polynomial.PolyMVToPolyOverField(image.Num, baseVar)
	if out == nil || out.IsZero() || out.Degree() != wantDegree {
		return nil, false
	}
	return out, true
}

// poleSupportOtherVariables lists, sorted, the variables of den and disc other than baseVar.
func poleSupportOtherVariables(den, disc *polynomial.PolyMV, baseVar string) []string {
	seen := map[string]bool{}
	for _, p := range []*polynomial.PolyMV{den, disc} {
		for _, name := range collectPolyMVVars(p) {
			if name != baseVar {
				seen[name] = true
			}
		}
	}
	names := make([]string, 0, len(seen))
	for name := range seen {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}
