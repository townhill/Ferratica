// divisor_class_certified_test.go
//
// IsPrincipal decides only on CERTIFIED data (Ferratica-atoj): "degree != 0 => not
// principal" (Stichtenoth Thm 1.4.11, p.19) reads the degree sum D_P deg P with every place degree
// certified by Kummer's theorem through a certified factorization (certifiedDivisorDegree), and
// "degree 0 => principal" additionally needs a CERTIFIED genus 0 over the exact constant field Q
// (hessCertifiedGenus0, Stichtenoth Cor 3.7.4 with Thm 3.6.3). The legacy raw-degree test
// (D.Degree(), the coefficient sum) and the legacy genus-0 shortcut (Genus(basis) == 0, which is
// also 0 for every non-binomial model of degree >= 3) are gone: on a place of residue degree > 1
// they answered both ways wrongly. Without certified data the answer comes from an exact L(-D) or
// a verified generator, or it is UNDECIDED -- never a false "false".
package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// y^33 = x - 1 is genus 0 (x = y^33 + 1). Over x = 0 the residue y^33 + 1 = Phi_2 Phi_6 Phi_22
// Phi_66 has the rational place P = (0, -1), which the Puiseux enumeration now finds (its roots
// are read off a certified factorization; FactorUnivariateQ left y^33 + 1 unfactored).
// P - INF = div(y + 1) is principal: IsPrincipal must say TRUE (or be undecided), never false.
func TestIsPrincipalY33RationalPlace(t *testing.T) {
	ext := hessCertYm(33)
	basis := &IntegralBasis{Extension: ext}
	idx := hessRationalBranchIdx(t, ext, 0, -1)
	P := hessFinitePlace(linearPrime("x", 0), idx)
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
	if !hessCertifiedGenus0(ext) {
		t.Fatalf("y^33 = x - 1 must be certified genus 0")
	}
	for _, c := range []struct {
		label string
		infK  int
		want  bool
	}{
		{"P - INF", -1, true},
		{"P - 2 INF", -2, false},
		{"P", 0, false},
	} {
		D := mustDivisor(ext, func(d *Divisor) {
			d.AddPlace(P, 1)
			if c.infK != 0 {
				d.AddPlace(inf, c.infK)
			}
		})
		if wd, ok := certifiedDivisorDegree(D, basis); !ok || wd != 1+c.infK {
			t.Errorf("%s: certified degree %d ok=%v, want %d", c.label, wd, ok, 1+c.infK)
		}
		got, err := IsPrincipal(D, basis)
		if err != nil {
			t.Errorf("%s: IsPrincipal undecided (%v); the place is certified, a verdict is expected", c.label, err)
			continue
		}
		if got != c.want {
			t.Errorf("%s: IsPrincipal = %v, want %v", c.label, got, c.want)
		}
	}
}

// y^2 = x^2 + 1 (a conic, genus 0): the place R over x^2 + 1 is ramified of degree 2, the place
// I over x - 1 is inert (y^2 = 2) of degree 2, and infinity splits into two rational places
// INF0, INF1 (y/x -> ±1). Hess has no BranchIdx convention for the infinite places of an
// even-degree quadratic and the hyperelliptic solver needs an odd degree, so the old code reached
// its legacy shortcut "Genus = 0 => principal iff D.Degree() == 0" -- with the RAW degree, which
// counts R and I as 1. Every case below has raw degree != certified degree, and the old verdict
// was wrong in each.
func TestIsPrincipalRawDegreeWouldBeWrong(t *testing.T) {
	basis := buildHyperellipticBasis(t, polyFromCoeffs(map[int]int64{2: 1, 0: 1}))
	ext := basis.Extension
	R := hessFinitePlace(quadraticPrime("x", 1), 0)
	I := hessFinitePlace(linearPrime("x", 1), 0)
	inf0 := Place{Kind: PlaceInfinite, BranchIdx: 0}
	inf1 := Place{Kind: PlaceInfinite, BranchIdx: 1}
	if !hessCertifiedGenus0(ext) {
		t.Fatalf("y^2 = x^2 + 1 must be certified genus 0 (Cor 3.7.4: x^2 + 1 has multiplicity 1)")
	}
	for _, pl := range []struct {
		name string
		p    Place
		deg  int
	}{{"R", R, 2}, {"I", I, 2}, {"INF0", inf0, 1}, {"INF1", inf1, 1}} {
		if d, ok := certifiedPlaceDegree(basis, pl.p); !ok || d != pl.deg {
			t.Errorf("certifiedPlaceDegree(%s) = %d ok=%v, want %d", pl.name, d, ok, pl.deg)
		}
	}
	// The infinite places are certified through the Newton polygon (two places of degree 1), not
	// through Hess, which declines to name them.
	if _, ok := hessWeightedDegree(mustDivisor(ext, func(d *Divisor) { d.AddPlace(inf0, 1) }), basis); ok {
		t.Errorf("Hess named an infinite place of an even-degree quadratic")
	}
	for _, c := range []struct {
		label   string
		coeffs  map[Place]int
		certDeg int
		want    bool
	}{
		// raw 0, true degree 1: the old shortcut said principal.
		{"R - INF0", map[Place]int{R: 1, inf0: -1}, 1, false},
		{"I - INF1", map[Place]int{I: 1, inf1: -1}, 1, false},
		// raw -1, true degree 0: the old shortcut said not principal. R - 2 INF0 = div(y (y - x)^s)
		// for the sign s that moves INF1 to INF0 (div(y) = R - INF0 - INF1, div(y - x) = ±(INF0 - INF1)).
		{"R - 2 INF0", map[Place]int{R: 1, inf0: -2}, 0, true},
		{"I - INF0 - INF1", map[Place]int{I: 1, inf0: -1, inf1: -1}, 0, true},
		// raw 0 and true degree 0: decided by the certified genus 0.
		{"I - R", map[Place]int{I: 1, R: -1}, 0, true},
		{"INF0 - INF1", map[Place]int{inf0: 1, inf1: -1}, 0, true},
	} {
		D := mustDivisor(ext, func(d *Divisor) {
			for p, k := range c.coeffs {
				d.AddPlace(p, k)
			}
		})
		if wd, ok := certifiedDivisorDegree(D, basis); !ok || wd != c.certDeg {
			t.Errorf("%s: certified degree %d ok=%v, want %d (raw %d)", c.label, wd, ok, c.certDeg, D.Degree())
		}
		got, err := IsPrincipal(D, basis)
		if err != nil || got != c.want {
			t.Errorf("%s: IsPrincipal = %v, %v; want %v (raw degree %d, certified %d)", c.label, got, err, c.want, D.Degree(), c.certDeg)
		}
	}
}

// y^4 = x + 4 (genus 0): over x = 0 the residue y^4 - 4 = (y^2 - 2)(y^2 + 2) gives two places of
// degree 2 and no rational one. Their DEGREE is certain -- every place over x has degree 2
// (Kummer, certified factorization) -- and that is all the degree verdicts need. The old code fell
// back to Genus = 0 and the raw degree, wrong both ways. Since Ferratica-0y53q.7 the
// Newton-certified place list names both (Place{x,0} and Place{x,1}, one per residue factor) and
// Hess resolves each to its simple residue factor (Kummer, Stichtenoth Thm 3.3.7).
func TestIsPrincipalKummerCommonDegree(t *testing.T) {
	basis := hessRadicalBasis(t, 4, polyFromCoeffs(map[int]int64{1: 1, 0: 4}))
	ext := basis.Extension
	x := linearPrime("x", 0)
	P0, P1 := hessFinitePlace(x, 0), hessFinitePlace(x, 1)
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
	for _, p := range []Place{P0, P1} {
		if wd, ok := hessWeightedDegree(mustDivisor(ext, func(d *Divisor) { d.AddPlace(p, 1) }), basis); !ok || wd != 2 {
			t.Errorf("Hess weighted degree of Place{x,%d} = %d ok=%v, want the residue-factor degree 2", p.BranchIdx, wd, ok)
		}
	}
	for _, p := range []Place{P0, P1} {
		if d, ok := certifiedPlaceDegree(basis, p); !ok || d != 2 {
			t.Errorf("certifiedPlaceDegree(Place{x,%d}) = %d ok=%v, want 2", p.BranchIdx, d, ok)
		}
	}
	if _, ok := certifiedPlaceDegree(basis, hessFinitePlace(x, 2)); ok {
		t.Errorf("certifiedPlaceDegree accepted BranchIdx 2 over a prime with two places")
	}
	for _, c := range []struct {
		label  string
		coeffs map[Place]int
		want   bool
	}{
		{"P0 - 2 INF", map[Place]int{P0: 1, inf: -2}, true},             // raw -1: the old code said false
		{"P0 - INF", map[Place]int{P0: 1, inf: -1}, false},              // raw 0: the old code said true
		{"P0 - P1", map[Place]int{P0: 1, P1: -1}, true},                 // degree 0, genus 0
		{"P0 + P1 - 4 INF", map[Place]int{P0: 1, P1: 1, inf: -4}, true}, // div(x)
		{"2 P0 - 3 INF", map[Place]int{P0: 2, inf: -3}, false},
	} {
		D := mustDivisor(ext, func(d *Divisor) {
			for p, k := range c.coeffs {
				d.AddPlace(p, k)
			}
		})
		got, err := IsPrincipal(D, basis)
		if err != nil || got != c.want {
			t.Errorf("%s: IsPrincipal = %v, %v; want %v", c.label, got, err, c.want)
		}
	}
}

// y^6 = x + 1 (genus 0): over x = 0, y^6 - 1 = Phi_1 Phi_2 Phi_3 Phi_6 has places of degrees 1, 1,
// 2, 2. The old code answered from the raw degree: false for Place{x, 2} - 2 INF (principal if
// the name means a place of degree 2) and true for Place{x, 2} - INF (principal only if it means a
// place of degree 1). Since Ferratica-0y53q.7 Place{x,2} and Place{x,3} name the two
// degree-2 places (the Newton-certified place list appends them after the rational places), so
// their degree is CERTIFIED and the verdicts are decided; an index past the list names no
// certified place, and IsPrincipal must not answer false for it. The rational places stay
// decided.
func TestIsPrincipalUncertifiedDegreeIsUndecided(t *testing.T) {
	basis := hessRadicalBasis(t, 6, polyFromCoeffs(map[int]int64{1: 1, 0: 1}))
	ext := basis.Extension
	x := linearPrime("x", 0)
	inf := Place{Kind: PlaceInfinite, BranchIdx: 0}
	for _, idx := range []int{2, 3} {
		named := hessFinitePlace(x, idx)
		if d, ok := certifiedPlaceDegree(basis, named); !ok || d != 2 {
			t.Fatalf("Place{x,%d}: certified degree %d ok=%v, want 2", idx, d, ok)
		}
		for _, c := range []struct {
			k    int
			want bool
		}{{-2, true}, {-1, false}} {
			D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(named, 1); d.AddPlace(inf, c.k) })
			if got, err := IsPrincipal(D, basis); err != nil || got != c.want {
				t.Errorf("Place{x,%d} %+d INF: IsPrincipal = %v, %v; want %v (genus 0, degree %d)", idx, c.k, got, err, c.want, 2+c.k)
			}
		}
	}
	amb := hessFinitePlace(x, 4)
	if _, ok := certifiedPlaceDegree(basis, amb); ok {
		t.Fatalf("certifiedPlaceDegree certified an index past the four places over x = 0")
	}
	for _, k := range []int{-1, -2} {
		D := mustDivisor(ext, func(d *Divisor) { d.AddPlace(amb, 1); d.AddPlace(inf, k) })
		got, err := IsPrincipal(D, basis)
		if err == nil && !got {
			t.Errorf("Place{x,4} %+d INF: IsPrincipal = false with no error; the degree is not certified", k)
		}
		t.Logf("Place{x,4} %+d INF: IsPrincipal = %v, err = %v", k, got, err)
	}
	// The rational places over x = 0 (y = ±1) are certified and decided.
	for _, b := range []int64{1, -1} {
		P := hessFinitePlace(x, hessRationalBranchIdx(t, ext, 0, b))
		good := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -1) })
		if got, err := IsPrincipal(good, basis); err != nil || !got {
			t.Errorf("P(0,%d) - INF: IsPrincipal = %v, %v; want true", b, got, err)
		}
		bad := mustDivisor(ext, func(d *Divisor) { d.AddPlace(P, 1); d.AddPlace(inf, -2) })
		if got, err := IsPrincipal(bad, basis); err != nil || got {
			t.Errorf("P(0,%d) - 2 INF: IsPrincipal = %v, %v; want false", b, got, err)
		}
	}
}

// The certified genus-0 shortcut on radicals reads Stichtenoth Cor 3.7.4's hypothesis -- a place
// of Q(x) with gcd(v(u), n) = 1 -- in addition to the Riemann-Hurwitz genus.
func TestCertifiedGenus0Cor374Hypothesis(t *testing.T) {
	type tc struct {
		name      string
		n         int
		u         map[int]int64
		known     bool
		coprime   bool
		g         int
		certified bool
	}
	// u = x^2 (x-1)^3 (x-2)^3, built by multiplication: gcd(6, 2, 3, 3) = 1, so y^6 = u is
	// absolutely irreducible (Capelli over Qbar(x), Lang VI Thm 9.1), but no place has
	// gcd(v, 6) = 1 (v = 2, 3, 3, and deg u = 8 at infinity).
	u := polyFromCoeffs(map[int]int64{1: 1}).Mul(polyFromCoeffs(map[int]int64{1: 1}))
	for _, r := range []int64{1, 1, 1, 2, 2, 2} {
		u = u.Mul(polyFromCoeffs(map[int]int64{1: 1, 0: -r}))
	}
	cases := []tc{
		{"y^3 = x", 3, map[int]int64{1: 1}, true, true, 0, true},
		{"y^2 = x^2 + 1", 2, map[int]int64{2: 1, 0: 1}, true, true, 0, true},
		{"y^4 = x + 4", 4, map[int]int64{1: 1, 0: 4}, true, true, 0, true},
		{"y^3 = x^3 + 1", 3, map[int]int64{3: 1, 0: 1}, true, true, 1, false},
	}
	for _, c := range cases {
		basis := hessRadicalBasis(t, c.n, polyFromCoeffs(c.u))
		checkGenusEntry(t, c.name, basis.Extension, c.known, c.coprime, c.g, c.certified)
	}
	minPoly := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalOne(), 6).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalFunc(u.Neg(), polynomial.NewPolyConst(big.NewRat(1, 1)))))
	// 2g - 2 = -12 + (6-2) + 2*(6-3) + (6 - gcd(6, 8)) = 2: g = 2.
	checkGenusEntry(t, "y^6 = x^2 (x-1)^3 (x-2)^3", hessExtFromPOF(minPoly), true, false, 2, false)
}

func checkGenusEntry(t *testing.T, name string, ext *AlgebraicExtension, known, coprime bool, g int, certified bool) {
	t.Helper()
	model, why := hessFiniteModel(ext)
	if model == nil {
		t.Fatalf("%s: model: %s", name, why)
	}
	e := hessKnownGenusEntry(ext, model)
	if e.known != known || e.coprimePlace != coprime || (known && e.g != g) {
		t.Errorf("%s: genus entry %+v, want known=%v coprime=%v g=%d", name, e, known, coprime, g)
	}
	if got := hessCertifiedGenus0(ext); got != certified {
		t.Errorf("%s: hessCertifiedGenus0 = %v, want %v", name, got, certified)
	}
}
