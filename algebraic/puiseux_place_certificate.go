package algebraic

import (
	"fmt"

	"ferratica/polynomial"
)

// PuiseuxPlaceCertificate records the local-uniformizer convention used by a
// Puiseux branch and verifies that the branch satisfies the curve equation to a
// requested order. This is Phase 2 infrastructure for Trager-style residue and
// divisor code: Trager Ch.5 defines residues and orders at a place through a
// local uniformizing parameter, and Theorem 5.2 uses the branch index r with
// x-x0=t^r for finite residues.
type PuiseuxPlaceCertificate struct {
	BasePoint                *polynomial.RationalFunc
	IsInfinity               bool
	Ramification             int
	CheckedVanishingOrder    int
	VanishingOrderLowerBound int
	LocalParameter           string
	SourceCitations          []string
}

// CertifyPuiseuxPlace verifies that place.PuiseuxBranch is an actual local
// branch of the model by substituting the branch into the local defining
// equation and checking vanishing through minVanishingOrder in the local
// uniformizer. Finite places use x-a=t^e; infinity uses the reciprocal model.
func CertifyPuiseuxPlace(place *PuiseuxPlace, minVanishingOrder int) (*PuiseuxPlaceCertificate, error) {
	if place == nil || place.Extension == nil || place.PuiseuxBranch == nil {
		return nil, fmt.Errorf("CertifyPuiseuxPlace: nil place, extension, or branch")
	}
	if minVanishingOrder <= 0 {
		minVanishingOrder = 1
	}
	if place.local != nil {
		// A branch in a scaled uniformizer x - a = mu*s^e is a branch of the local model
		// F(a + mu*s, y) at s = 0; certify it there (Ferratica-0y53q.7).
		cert, err := ensurePuiseuxPlaceCertified(place.local, minVanishingOrder)
		if err != nil {
			return nil, err
		}
		place.PuiseuxBranch = place.local.PuiseuxBranch
		out := *cert
		out.BasePoint = place.BasePoint
		out.LocalParameter = fmt.Sprintf("%s-a=%s*t^%d", place.Extension.BaseVar, place.UniformizerScale.RatString(), cert.Ramification)
		return &out, nil
	}
	ram := place.Ramification
	if ram <= 0 {
		ram = place.PuiseuxBranch.Ramification
	}
	if ram <= 0 {
		ram = 1
	}

	localF, xVar, yVar, localParam, err := localModelForPuiseuxCertificate(place, ram)
	if err != nil {
		return nil, err
	}

	series := place.PuiseuxBranch
	termsNeeded := minVanishingOrder + 2
	if termsNeeded < 3 {
		termsNeeded = 3
	}
	if series.NumTerms < termsNeeded {
		extended, err := ExtendPuiseux(localF, series, xVar, yVar, termsNeeded-series.NumTerms)
		if err != nil {
			return nil, fmt.Errorf("CertifyPuiseuxPlace: branch extension failed: %w", err)
		}
		if extended != nil {
			series = extended
		}
	}

	remainder, err := evaluatePuiseux(localF, series, xVar, yVar)
	if err != nil {
		return nil, fmt.Errorf("CertifyPuiseuxPlace: branch substitution failed: %w", err)
	}
	if first, ok := firstNonzeroPuiseuxCoeff(remainder); ok && first < minVanishingOrder {
		return nil, fmt.Errorf("CertifyPuiseuxPlace: branch fails model equation at local order %d before required order %d", first, minVanishingOrder)
	}
	if series != place.PuiseuxBranch {
		place.PuiseuxBranch = series
	}

	return &PuiseuxPlaceCertificate{
		BasePoint:                place.BasePoint,
		IsInfinity:               place.IsInfinity,
		Ramification:             ram,
		CheckedVanishingOrder:    minVanishingOrder,
		VanishingOrderLowerBound: minVanishingOrder,
		LocalParameter:           localParam,
		SourceCitations: []string{
			"Trager/images/Chapter 5/page_270.png",
			"Trager/images/Chapter 5/page_274.png",
		},
	}, nil
}

func ensurePuiseuxPlaceCertified(place *PuiseuxPlace, minVanishingOrder int) (*PuiseuxPlaceCertificate, error) {
	if place == nil {
		return nil, fmt.Errorf("ensurePuiseuxPlaceCertified: nil place")
	}
	if minVanishingOrder <= 0 {
		minVanishingOrder = 1
	}
	if place.Certificate != nil && place.Certificate.CheckedVanishingOrder >= minVanishingOrder {
		return place.Certificate, nil
	}
	cert, err := CertifyPuiseuxPlace(place, minVanishingOrder)
	if err != nil {
		return nil, err
	}
	place.Certificate = cert
	return cert, nil
}

func localModelForPuiseuxCertificate(place *PuiseuxPlace, ram int) (*polynomial.PolyOverField, string, string, string, error) {
	ext := place.Extension
	if place.IsInfinity {
		recExt, err := reciprocalExtension(ext)
		if err != nil {
			return nil, "", "", "", fmt.Errorf("CertifyPuiseuxPlace: reciprocal extension failed: %w", err)
		}
		return recExt.MinimalPoly, recExt.BaseVar, recExt.ExtVar, fmt.Sprintf("%s=1/t", ext.BaseVar), nil
	}

	if place.BasePoint == nil || !place.BasePoint.IsConstant() {
		return nil, "", "", "", fmt.Errorf("CertifyPuiseuxPlace: finite place requires constant base point")
	}
	local := ext.MinimalPoly
	if !place.BasePoint.IsZero() {
		shifted, err := shiftPolyByConstant(ext.MinimalPoly, ext.BaseVar, place.BasePoint)
		if err != nil {
			return nil, "", "", "", fmt.Errorf("CertifyPuiseuxPlace: local shift failed: %w", err)
		}
		local = shifted
	}
	return local, ext.BaseVar, ext.ExtVar, fmt.Sprintf("%s-a=t^%d", ext.BaseVar, ram), nil
}

// firstNonzeroPuiseuxCoeff returns the ABSOLUTE local exponent (in units of 1/Ram) of the
// lowest nonzero coefficient of the expansion. For a regular branch the base is 0 and this is
// the slice index, as before; for a pole branch the reported exponent is correctly negative
// instead of being read off an offset slice (Ferratica-syp3).
func firstNonzeroPuiseuxCoeff(exp *puiseuxExpansion) (int, bool) {
	k, ok := exp.firstNonzeroUnit()
	if !ok {
		return 0, false
	}
	return int(k), true
}
