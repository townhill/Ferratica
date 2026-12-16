package algebraic

import "ferratica/polynomial"

// GenusViaPuiseux computes genus using a Puiseux-based fallback.
func GenusViaPuiseux(F *polynomial.PolyOverField, xVar, yVar string) (int, error) {
	if F == nil {
		return 0, nil
	}
	// Degree in y
	n := F.Degree()
	if n <= 0 {
		return 0, nil
	}

	// Try Puiseux expansions at x=0 to approximate ramification.
	branches, err := PuiseuxExpansion(F, xVar, yVar, 1)
	if err != nil || len(branches) == 0 {
		ext := NewAlgebraicExtension(F, xVar, yVar)
		return GenusGeneral(ext)
	}

	totalRam := 0
	for _, b := range branches {
		if b == nil || b.Ramification <= 0 {
			continue
		}
		totalRam += b.Ramification - 1
	}

	genusEst := (-2*n + totalRam + 2) / 2
	if genusEst < 0 {
		genusEst = 0
	}

	// Fallback to general heuristic if estimate seems too low.
	ext := NewAlgebraicExtension(F, xVar, yVar)
	gGeneral, _ := GenusGeneral(ext)
	if gGeneral > genusEst {
		return gGeneral, nil
	}
	return genusEst, nil
}
