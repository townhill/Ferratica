package algebraic

import (
	"math/big"
)

// ResidueViaPuiseux computes the residue of f dx at x=0 using Puiseux series.
// It computes branches with a small number of terms and sums t^{-1} coefficients.
func ResidueViaPuiseux(f *AlgebraicFunction, maxTerms int) (*big.Rat, error) {
	if f == nil || f.Extension == nil || f.Extension.MinimalPoly == nil {
		return big.NewRat(0, 1), nil
	}
	if maxTerms <= 0 {
		maxTerms = 3
	}
	ext := f.Extension
	min := ext.MinimalPoly
	branches, err := PuiseuxExpansion(min, ext.BaseVar, ext.ExtVar, maxTerms)
	if err != nil {
		return big.NewRat(0, 1), nil
	}
	total := big.NewRat(0, 1)
	for _, b := range branches {
		if b == nil || len(b.Coefficients) == 0 {
			continue
		}
		ram := b.Ramification
		if ram <= 0 {
			ram = 1
		}
		ySeries := &PuiseuxPower{
			Ramification: ram,
			StartExp:     int(b.InitialExp.Num().Int64()),
			Terms:        b.Coefficients,
			MaxTerms:     maxTerms,
		}
		xSeries := PuiseuxFromMonomial(big.NewRat(1, 1), ram, 1)
		series, err := SubstituteToPuiseux(f, xSeries, ySeries, maxTerms)
		if err != nil {
			continue
		}
		// dx = ram * t^{ram-1}
		dx := PuiseuxFromMonomial(big.NewRat(int64(ram), 1), ram-1, 1)
		full := series.Mul(dx, maxTerms)
		res := full.ExtractResidueCoeff()
		total.Add(total, res)
	}
	return total, nil
}
