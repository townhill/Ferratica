package algebraic

import (
	"math/big"
)

// PuiseuxTerm represents a single term c * t^{ExpNum/ExpDen}.
type PuiseuxTerm struct {
	ExpNum int
	ExpDen int
	Coeff  *big.Rat
}

// PuiseuxPower is a truncated fractional power series Σ c_k t^{(k0+k)/n}.
type PuiseuxPower struct {
	Ramification int        // n
	StartExp     int        // k0 (numerator)
	Terms        []*big.Rat // coefficients c_0, c_1, ...
	MaxTerms     int        // truncation bound
}

// PuiseuxFromMonomial builds c * t^{expNum/expDen}.
func PuiseuxFromMonomial(c *big.Rat, expNum, expDen int) *PuiseuxPower {
	if expDen == 0 {
		expDen = 1
	}
	if c == nil {
		c = big.NewRat(0, 1)
	}
	return &PuiseuxPower{
		Ramification: expDen,
		StartExp:     expNum,
		Terms:        []*big.Rat{new(big.Rat).Set(c)},
		MaxTerms:     4,
	}
}

// PuiseuxFromRational builds a constant series.
func PuiseuxFromRational(c *big.Rat, ram int) *PuiseuxPower {
	if ram == 0 {
		ram = 1
	}
	if c == nil {
		c = big.NewRat(0, 1)
	}
	return &PuiseuxPower{
		Ramification: ram,
		StartExp:     0,
		Terms:        []*big.Rat{new(big.Rat).Set(c)},
		MaxTerms:     4,
	}
}

// Add adds two series with same ramification; truncates to max terms.
func (p *PuiseuxPower) Add(other *PuiseuxPower) *PuiseuxPower {
	if p == nil {
		return other
	}
	if other == nil {
		return p
	}
	ram := p.Ramification
	if ram == 0 {
		ram = other.Ramification
	}
	if other.Ramification != 0 && ram != other.Ramification {
		// Different ramification; fallback to first
		return p
	}
	start := p.StartExp
	if other.StartExp < start {
		start = other.StartExp
	}
	maxLen := maxInt(len(p.Terms)+(p.StartExp-start), len(other.Terms)+(other.StartExp-start))
	out := make([]*big.Rat, maxLen)
	for i, c := range p.Terms {
		idx := i + (p.StartExp - start)
		out[idx] = ratAdd(out[idx], c)
	}
	for i, c := range other.Terms {
		idx := i + (other.StartExp - start)
		out[idx] = ratAdd(out[idx], c)
	}
	return &PuiseuxPower{
		Ramification: ram,
		StartExp:     start,
		Terms:        truncateTerms(out, p.MaxTerms),
		MaxTerms:     p.MaxTerms,
	}
}

// Mul multiplies two series, truncating to max terms and provided order.
func (p *PuiseuxPower) Mul(other *PuiseuxPower, maxOrder int) *PuiseuxPower {
	if p == nil || other == nil {
		return nil
	}
	ram := p.Ramification
	if ram == 0 {
		ram = other.Ramification
	}
	startExp := p.StartExp + other.StartExp
	maxTerms := p.MaxTerms
	if other.MaxTerms < maxTerms {
		maxTerms = other.MaxTerms
	}
	out := make([]*big.Rat, maxTerms)
	for i, a := range p.Terms {
		if a == nil {
			continue
		}
		for j, b := range other.Terms {
			if b == nil {
				continue
			}
			idx := i + j
			if idx >= maxTerms {
				continue
			}
			out[idx] = ratAdd(out[idx], new(big.Rat).Mul(a, b))
		}
	}
	if maxOrder > 0 {
		// drop terms beyond order
		maxIdx := maxOrder
		if maxIdx < len(out) {
			out = out[:maxIdx]
		}
	}
	return &PuiseuxPower{
		Ramification: ram,
		StartExp:     startExp,
		Terms:        truncateTerms(out, maxTerms),
		MaxTerms:     maxTerms,
	}
}

// ExtractResidueCoeff returns coefficient of t^{-1}.
func (p *PuiseuxPower) ExtractResidueCoeff() *big.Rat {
	if p == nil {
		return big.NewRat(0, 1)
	}
	for i, c := range p.Terms {
		expNum := p.StartExp + i
		if expNum == -p.Ramification {
			if c != nil {
				return new(big.Rat).Set(c)
			}
			return big.NewRat(0, 1)
		}
	}
	return big.NewRat(0, 1)
}

func truncateTerms(terms []*big.Rat, max int) []*big.Rat {
	if max <= 0 || len(terms) <= max {
		return terms
	}
	return terms[:max]
}

func ratAdd(a, b *big.Rat) *big.Rat {
	if a == nil && b == nil {
		return nil
	}
	if a == nil {
		return new(big.Rat).Set(b)
	}
	if b == nil {
		return new(big.Rat).Set(a)
	}
	return new(big.Rat).Add(a, b)
}

func maxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}
