package polynomial

import (
	"errors"
	"fmt"
	"math/big"
)

// Quadratic Hensel lifting (Ferratica-atqx).
//
// The existing lift advances ONE p-adic digit per iteration because it keeps the Bezout
// coefficients only modulo p: each step solves the correction mod p and adds it scaled by p^j. The
// number of stages is therefore linear in the coefficient bit length, and every stage also
// manipulates larger integers as p^j grows, so the measured cost is roughly quadratic in bits.
//
// The standard remedy (von zur Gathen & Gerhard, Modern Computer Algebra, Algorithm 15.10) keeps
// s and t modulo the CURRENT modulus and doubles the modulus each stage: m, m^2, m^4, ...  That
// turns O(k) stages into O(log k).
//
// One Hensel step, given f == g*h (mod m), s*g + t*h == 1 (mod m) and h monic:
//
//	e  = f - g*h                              (mod m^2)
//	s*e = q*h + r,  deg r < deg h             (mod m^2)
//	g* = g + t*e + q*g                        (mod m^2)
//	h* = h + r                                (mod m^2)
//	b  = s*g* + t*h* - 1                      (mod m^2)
//	s*b = c*h* + d, deg d < deg h*            (mod m^2)
//	s* = s - d                                (mod m^2)
//	t* = t - t*b - c*g*                       (mod m^2)
//
// h stays monic because deg r < deg h, so every division here is by a monic polynomial and is
// valid modulo a composite m.
//
// THE STEP CHECKS ITSELF. Both invariants are re-verified after each stage. Hensel lifting sits
// under every factorization in the system, so a silently wrong lift would corrupt results far from
// here; on any invariant failure this returns an error and the caller falls back to the linear
// lift rather than proceeding.

// reducePolyIntMod reduces every coefficient into [0, m).
func reducePolyIntMod(f *PolyInt, m *big.Int) *PolyInt {
	if f == nil {
		return &PolyInt{}
	}
	out := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		if c == nil {
			out[i] = new(big.Int)
			continue
		}
		out[i] = new(big.Int).Mod(c, m)
	}
	return trimPolyIntQuad(&PolyInt{Coeffs: out})
}

func trimPolyIntQuad(f *PolyInt) *PolyInt {
	i := len(f.Coeffs) - 1
	for i >= 0 && (f.Coeffs[i] == nil || f.Coeffs[i].Sign() == 0) {
		i--
	}
	if i < 0 {
		return &PolyInt{Coeffs: []*big.Int{}}
	}
	return &PolyInt{Coeffs: f.Coeffs[:i+1]}
}

func mulPolyIntMod(a, b *PolyInt, m *big.Int) *PolyInt {
	return reducePolyIntMod(mulPolyInt(a, b), m)
}

func addPolyIntMod(a, b *PolyInt, m *big.Int) *PolyInt {
	return reducePolyIntMod(addPolyInt(a, b), m)
}

func subPolyIntMod(a, b *PolyInt, m *big.Int) *PolyInt {
	return reducePolyIntMod(subPolyInt(a, b), m)
}

// divModMonicMod divides a by the MONIC polynomial d modulo m, returning quotient and remainder.
// Monicity is what makes this valid for composite m: no leading-coefficient inverse is needed.
func divModMonicMod(a, d *PolyInt, m *big.Int) (*PolyInt, *PolyInt, error) {
	dd := d.Degree()
	if dd < 0 {
		return nil, nil, errors.New("hensel: division by the zero polynomial")
	}
	lead := d.Coeffs[dd]
	if lead == nil || new(big.Int).Mod(lead, m).Cmp(big.NewInt(1)) != 0 {
		return nil, nil, fmt.Errorf("hensel: divisor is not monic modulo m (leading coefficient %v)", lead)
	}
	rem := reducePolyIntMod(a, m)
	da := rem.Degree()
	if da < dd {
		return &PolyInt{Coeffs: []*big.Int{}}, rem, nil
	}
	quo := make([]*big.Int, da-dd+1)
	for i := range quo {
		quo[i] = new(big.Int)
	}
	work := make([]*big.Int, da+1)
	for i := 0; i <= da; i++ {
		if i < len(rem.Coeffs) && rem.Coeffs[i] != nil {
			work[i] = new(big.Int).Set(rem.Coeffs[i])
		} else {
			work[i] = new(big.Int)
		}
	}
	for i := da; i >= dd; i-- {
		c := new(big.Int).Mod(work[i], m)
		if c.Sign() == 0 {
			continue
		}
		quo[i-dd].Set(c)
		for j := 0; j <= dd; j++ {
			if d.Coeffs[j] == nil || d.Coeffs[j].Sign() == 0 {
				continue
			}
			t := new(big.Int).Mul(c, d.Coeffs[j])
			work[i-dd+j].Sub(work[i-dd+j], t)
			work[i-dd+j].Mod(work[i-dd+j], m)
		}
	}
	return trimPolyIntQuad(&PolyInt{Coeffs: quo}), reducePolyIntMod(&PolyInt{Coeffs: work[:dd]}, m), nil
}

// henselStepQuadratic performs one doubling step, from modulus m to m^2.
func henselStepQuadratic(f, g, h, s, t *PolyInt, m *big.Int) (*PolyInt, *PolyInt, *PolyInt, *PolyInt, *big.Int, error) {
	m2 := new(big.Int).Mul(m, m)

	e := subPolyIntMod(f, mulPolyIntMod(g, h, m2), m2)
	q, r, err := divModMonicMod(mulPolyIntMod(s, e, m2), h, m2)
	if err != nil {
		return nil, nil, nil, nil, nil, err
	}
	gNew := addPolyIntMod(g, addPolyIntMod(mulPolyIntMod(t, e, m2), mulPolyIntMod(q, g, m2), m2), m2)
	hNew := addPolyIntMod(h, r, m2)

	b := subPolyIntMod(
		addPolyIntMod(mulPolyIntMod(s, gNew, m2), mulPolyIntMod(t, hNew, m2), m2),
		&PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}, m2)
	c, d, err := divModMonicMod(mulPolyIntMod(s, b, m2), hNew, m2)
	if err != nil {
		return nil, nil, nil, nil, nil, err
	}
	sNew := subPolyIntMod(s, d, m2)
	tNew := subPolyIntMod(t, addPolyIntMod(mulPolyIntMod(t, b, m2), mulPolyIntMod(c, gNew, m2), m2), m2)

	// Self-check: both Hensel invariants must hold at the new modulus.
	if chk := subPolyIntMod(f, mulPolyIntMod(gNew, hNew, m2), m2); chk.Degree() >= 0 {
		return nil, nil, nil, nil, nil, fmt.Errorf(
			"hensel quadratic step: f != g*h modulo m^2 (residual degree %d)", chk.Degree())
	}
	bez := subPolyIntMod(
		addPolyIntMod(mulPolyIntMod(sNew, gNew, m2), mulPolyIntMod(tNew, hNew, m2), m2),
		&PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}, m2)
	if bez.Degree() >= 0 {
		return nil, nil, nil, nil, nil, fmt.Errorf(
			"hensel quadratic step: s*g + t*h != 1 modulo m^2 (residual degree %d)", bez.Degree())
	}
	return gNew, hNew, sNew, tNew, m2, nil
}

// henselLiftQuadratic lifts the modular factorization to modulus pk by DOUBLING the modulus each
// stage, mirroring henselLiftMetered's structure and result so the two can be compared directly.
//
// Overshooting pk is safe (the bead's requirement is only that the lift REACH the target), so the
// loop doubles until the modulus is at least pk and the result is reduced to pk at the end.
func henselLiftQuadratic(f *PolyInt, factorsModP []*PolyModP, p *big.Int, pk *big.Int, meter *factorWorkMeter) ([]*PolyInt, error) {
	if len(factorsModP) == 0 {
		return nil, errors.New("hensel quadratic: no modular factors")
	}
	if len(factorsModP) == 1 {
		return []*PolyInt{reduceCentered(f, pk)}, nil
	}

	lc := f.LeadingCoeff()
	g := polyModPToPolyInt(factorsModP[0].Scale(lc))
	hMod := factorsModP[1]
	for i := 2; i < len(factorsModP); i++ {
		var err error
		hMod, err = hMod.Mul(factorsModP[i])
		if err != nil {
			return nil, err
		}
	}
	h := polyModPToPolyInt(hMod)

	sMod, tMod, gcdMod, err := PolyExtendedGCDModP(toModP(g, p), hMod)
	if err != nil {
		return nil, err
	}
	if !gcdMod.IsOne() {
		return nil, errors.New("hensel quadratic: factors are not coprime mod p")
	}
	s := polyModPToPolyInt(sMod)
	t := polyModPToPolyInt(tMod)

	m := new(big.Int).Set(p)
	// The base modulus must already satisfy both invariants; if it does not, the caller's setup
	// differs from what this routine assumes and the linear path should handle it.
	if chk := subPolyIntMod(f, mulPolyIntMod(g, h, m), m); chk.Degree() >= 0 {
		return nil, errors.New("hensel quadratic: f != g*h mod p at the base modulus")
	}
	if bez := subPolyIntMod(addPolyIntMod(mulPolyIntMod(s, g, m), mulPolyIntMod(t, h, m), m),
		&PolyInt{Coeffs: []*big.Int{big.NewInt(1)}}, m); bez.Degree() >= 0 {
		return nil, errors.New("hensel quadratic: s*g + t*h != 1 mod p at the base modulus")
	}

	for m.Cmp(pk) < 0 {
		if meter != nil {
			if err := meter.charge("hensel", polyWorkUnits(f.Degree(), bitLenOf(m))); err != nil {
				return nil, err
			}
		}
		g, h, s, t, m, err = henselStepQuadratic(f, g, h, s, t, m)
		if err != nil {
			return nil, err
		}
	}

	rest, err := henselLiftQuadratic(reduceCentered(h, pk), factorsModP[1:], p, pk, meter)
	if err != nil {
		return nil, err
	}
	return append([]*PolyInt{reduceCentered(g, pk)}, rest...), nil
}

// reduceCentered reduces coefficients into the symmetric range (-m/2, m/2], which is the
// representation the recombination step expects.
func reduceCentered(f *PolyInt, m *big.Int) *PolyInt {
	if f == nil {
		return &PolyInt{}
	}
	half := new(big.Int).Rsh(m, 1)
	out := make([]*big.Int, len(f.Coeffs))
	for i, c := range f.Coeffs {
		if c == nil {
			out[i] = new(big.Int)
			continue
		}
		v := new(big.Int).Mod(c, m)
		if v.Cmp(half) > 0 {
			v.Sub(v, m)
		}
		out[i] = v
	}
	return trimPolyIntQuad(&PolyInt{Coeffs: out})
}
