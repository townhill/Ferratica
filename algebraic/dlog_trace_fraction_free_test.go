package algebraic

// Tests for the fraction-free derivative trace (Ferratica-32hws).
//
// algebraicDLogTraceFractionFree computes Tr_{K/Q}(c(z)·D(v)/v) with ring operations in
// Q[x][z]/(P) only (Lang, Algebra, XIII §4, Prop. 4.16). It must be the SAME element of
// Q(x)[y]/(F) that the tower inverse produces, because the gate compares it with h unchanged. So:
//
//   - the small hand-built family and the real GPE6 factors check exact agreement with the tower
//     route, where both routes are fast;
//   - the degree-six lattice terms of 1/((x+1)·y) on y^3 = x^3 + 2 are the reproducer: the tower
//     route ran 3h39m without finishing its first term, so that test runs through the
//     process-isolated guard and proves WHICH route ran by the route's own counter, not by timing;
//   - the decline tests pin the scope: a shape outside it must come back (nil, false, nil), never
//     an error and never a guess.

import (
	"math/big"
	"testing"
	"time"

	"ferratica/polynomial"
)

// ffTestPolyZ builds Σ coeffs[i]·z^i as a polynomial over the field in the residue variable z.
func ffTestPolyZ(coeffs ...*big.Rat) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c.Sign() == 0 {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(c), i))
	}
	return out
}

// ffTestYPoly builds Σ coeffs[k]·y^k; a nil entry is a zero coefficient.
func ffTestYPoly(coeffs ...*polynomial.RationalFunc) *polynomial.PolyOverField {
	out := polynomial.NewPolyOverFieldZero()
	for k, c := range coeffs {
		if c == nil || c.IsZero() {
			continue
		}
		out = out.Add(polynomial.NewPolyOverFieldMonomial("y", c, k))
	}
	return out
}

// ffTestDLog differentiates v = vPoly on ext with the plain d/dx.
func ffTestDLog(t *testing.T, label string, ext *AlgebraicExtension, vPoly *polynomial.PolyOverField) (v, dv *AlgebraicFunction) {
	t.Helper()
	v = NewAlgebraicFunction(vPoly, ext)
	dv, err := v.Deriv(polynomial.CreateBaseDiffOperator("x"))
	if err != nil {
		t.Fatalf("%s: derivative: %v", label, err)
	}
	return v, dv
}

func ffTestMinusOne() *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(-1, 1))
}

// TestDLogTraceFractionFree_AgreesWithTowerInverse is the differential test on small inputs, where
// both routes are fast: six curves, residue polynomials (monic and not, linear to cubic, including
// a non-monic one), a family of log arguments that put z in numerators, in the y^0 and top-y
// coefficients, and behind x-denominators, and four coefficients c(z) (the bare root, a quadratic,
// a constant and a non-monic linear one that is reduced modulo P). Three of the curves are not
// pure radicals (a y-term in F, and a non-unit leading coefficient), so the shift recurrence of
// the multiplication matrix and the reduction modulo F multiply by the lower coefficients f_i of F,
// which y^n = M(x) never does.
func TestDLogTraceFractionFree_AgreesWithTowerInverse(t *testing.T) {
	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	k := func(n, d int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, d)) }
	one := k(1, 1)
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	frac := func(a, b *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(a, b) }

	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	z2 := z.Mul(z)

	cubic := lbk5Extension(x3.Add(k(2, 1)), 3)     // y^3 - x^3 - 2
	sqrtCubic := lbk5Extension(x3.Add(k(1, 1)), 2) // y^2 - x^3 - 1
	quartic := lbk5Extension(x.Add(k(1, 1)), 4)    // y^4 - x - 1

	curveFrom := func(coeffs ...*polynomial.RationalFunc) *AlgebraicExtension {
		return NewAlgebraicExtension(ffTestYPoly(coeffs...), "x", "y")
	}
	quadWithY := curveFrom(num(x3.Add(one).Neg()), num(x), num(one)) // y^2 + x*y - x^3 - 1
	cubicWithY := curveFrom(num(x2.Add(one)), num(x), nil, num(one)) // y^3 + x*y + x^2 + 1
	nonMonic := curveFrom(num(x3.Add(one).Neg()), nil, num(k(2, 1))) // 2*y^2 - x^3 - 1

	type pCase struct {
		name string
		p    *polynomial.PolyOverField
	}
	type vCase struct {
		name string
		v    *polynomial.PolyOverField
	}
	type scenario struct {
		curve string
		ext   *AlgebraicExtension
		ps    []pCase
		vs    []vCase
		// cs restricts the coefficient cases to these indices of cCases (nil: all of them). The
		// non-radical curves use only c = 3z - 1/2 (a general c(z), reduced modulo P) because the
		// tower route costs seconds per combination there; the bare root is covered above.
		cs []int
	}
	scenarios := []scenario{
		{
			curve: "y^3 = x^3+2",
			ext:   cubic,
			ps: []pCase{
				{"z^2+z+1", ffTestPolyZ(rat(1, 1), rat(1, 1), rat(1, 1))},
				{"z^3-2", ffTestPolyZ(rat(-2, 1), rat(0, 1), rat(0, 1), rat(1, 1))},
				{"4z^2-4z+4", ffTestPolyZ(rat(4, 1), rat(-4, 1), rat(4, 1))},
				{"z-3", ffTestPolyZ(rat(-3, 1), rat(1, 1))},
			},
			vs: []vCase{
				{"y+z*x+1", ffTestYPoly(num(z.Mul(x).Add(one)), num(one))},
				{"y^2+z*y+x", ffTestYPoly(num(x), num(z), num(one))},
				{"z^2*y-x", ffTestYPoly(num(x.Neg()), num(z2))},
				{"(y+z)/(x+1)", ffTestYPoly(frac(z, x.Add(one)), frac(one, x.Add(one)))},
				{"(x*z+1)*y^2+(z^2-x)/(x^2+1)", ffTestYPoly(frac(z2.Sub(x), x2.Add(one)), nil, num(x.Mul(z).Add(one)))},
			},
		},
		{
			curve: "y^2 = x^3+1",
			ext:   sqrtCubic,
			ps:    []pCase{{"z^2-2", ffTestPolyZ(rat(-2, 1), rat(0, 1), rat(1, 1))}},
			vs: []vCase{
				{"y+z*x", ffTestYPoly(num(z.Mul(x)), num(one))},
				{"(y+z)/(x-1)", ffTestYPoly(frac(z, x.Sub(one)), frac(one, x.Sub(one)))},
			},
		},
		{
			curve: "y^4 = x+1",
			ext:   quartic,
			ps:    []pCase{{"z^2+1", ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))}},
			vs: []vCase{
				{"y^3+z*y+x", ffTestYPoly(num(x), num(z), nil, num(one))},
			},
		},
		{
			curve: "y^2 + x*y = x^3+1",
			ext:   quadWithY,
			ps:    []pCase{{"z^2+1", ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))}},
			vs:    []vCase{{"z*y+x^2+1", ffTestYPoly(num(x2.Add(one)), num(z))}},
			cs:    []int{3},
		},
		{
			curve: "y^3 + x*y + x^2+1 = 0",
			ext:   cubicWithY,
			ps:    []pCase{{"z^2+z+1", ffTestPolyZ(rat(1, 1), rat(1, 1), rat(1, 1))}},
			vs:    []vCase{{"y^2+z*x", ffTestYPoly(num(z.Mul(x)), nil, num(one))}},
			cs:    []int{3},
		},
		{
			curve: "2*y^2 = x^3+1",
			ext:   nonMonic,
			ps:    []pCase{{"z^2-2", ffTestPolyZ(rat(-2, 1), rat(0, 1), rat(1, 1))}},
			vs:    []vCase{{"y+z*x", ffTestYPoly(num(z.Mul(x)), num(one))}},
			cs:    []int{3},
		},
	}
	cCases := []struct {
		name string
		c    *polynomial.PolyOverField
	}{
		{"c=z (nil)", nil},
		{"c=z^2+1", ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))},
		{"c=5", ffTestPolyZ(rat(5, 1))},
		{"c=3z-1/2", ffTestPolyZ(rat(-1, 2), rat(3, 1))},
	}

	compared, nonzero, total := 0, 0, 0
	var towerTime, ffTime time.Duration
	for _, sc := range scenarios {
		cases := cCases
		if sc.cs != nil {
			cases = nil
			for _, i := range sc.cs {
				cases = append(cases, cCases[i])
			}
		}
		for _, pc := range sc.ps {
			for _, vc := range sc.vs {
				for _, cc := range cases {
					total++
					label := sc.curve + " | P=" + pc.name + " | v=" + vc.name + " | " + cc.name
					v, dv := ffTestDLog(t, label, sc.ext, vc.v)
					towerStart := time.Now()
					tower, okT, errT := algebraicDLogTraceByTowerInverse(pc.p, v, dv, cc.c)
					towerTime += time.Since(towerStart)
					if errT != nil {
						t.Fatalf("%s: tower route errored: %v", label, errT)
					}
					if !okT {
						t.Logf("%s: the tower route itself declines; skipped", label)
						continue
					}
					ffStart := time.Now()
					ff, okF, errF := algebraicDLogTraceFractionFree(pc.p, v, dv, cc.c)
					ffTime += time.Since(ffStart)
					if errF != nil {
						t.Fatalf("%s: fraction-free route errored: %v", label, errF)
					}
					if !okF {
						t.Errorf("%s: the fraction-free route declined where the tower route answered", label)
						continue
					}
					if diff := ff.Add(tower.Scale(ffTestMinusOne())); !algebraicFunctionIsZero(diff) {
						t.Errorf("%s: the routes DISAGREE\n  fraction-free = %v\n  tower         = %v", label, ff.Rep, tower.Rep)
					}
					compared++
					if !algebraicFunctionIsZero(ff) {
						nonzero++
					}
				}
			}
		}
	}
	if compared < 30 {
		t.Fatalf("only %d of %d combinations were compared, want at least 30", compared, total)
	}
	// A guard that compared nothing but zero traces would prove nothing.
	if nonzero < compared/2 {
		t.Fatalf("only %d of %d compared traces are nonzero; the agreement check is nearly vacuous", nonzero, compared)
	}
	t.Logf("exact agreement on %d of %d combinations (%d with a nonzero trace); route time: fraction-free %s, tower %s",
		compared, total, nonzero, ffTime.Round(time.Millisecond), towerTime.Round(time.Millisecond))
}

// TestDLogTraceFractionFree_AgreesOnRealGeneratorFactors repeats the comparison on real pipeline
// data: the VerifyAs factors the compact direct-generator path hands to the derivative gate for
// the degree-six GPE6 residue field, each with a generalized c(z).
func TestDLogTraceFractionFree_AgreesOnRealGeneratorFactors(t *testing.T) {
	if testing.Short() {
		t.Skip("runs the slow comparison route")
	}
	t.Setenv("BL_REDUCED_GENERATOR", "1")
	fx := buildGPE6Fixture(t)
	terms, _, ok, err := EmitElementaryGeneratorLogTerms(fx.lattice, fx.elem, fx.basis, fx.divisors, fx.denPoly)
	if err != nil || !ok {
		t.Fatalf("emission: ok=%v err=%v", ok, err)
	}
	ext := fx.basis.Extension
	D := polynomial.CreateBaseDiffOperator("x")

	const budget = 4
	compared := 0
	for ti, term := range terms {
		for si, sub := range term.VerifyAs {
			if compared >= budget {
				break
			}
			if sub.RootCoeffPoly == nil {
				continue // the historical bare-z path; the generalized coefficient is what is new here
			}
			label := "real VerifyAs factor"
			v := NewAlgebraicFunction(sub.AlgArgument, ext)
			dv, derr := v.Deriv(D)
			if derr != nil {
				t.Fatalf("term %d slot %d deriv: %v", ti, si, derr)
			}
			tower, okT, errT := algebraicDLogTraceByTowerInverse(sub.CoeffPoly, v, dv, sub.RootCoeffPoly)
			if errT != nil || !okT {
				t.Fatalf("%s (term %d slot %d): tower route ok=%v err=%v", label, ti, si, okT, errT)
			}
			usedBefore, _ := dlogFractionFreeSnapshot()
			start := time.Now()
			ff, okF, errF := algebraicDLogTraceFractionFree(sub.CoeffPoly, v, dv, sub.RootCoeffPoly)
			elapsed := time.Since(start)
			if errF != nil || !okF {
				t.Fatalf("%s (term %d slot %d): fraction-free route ok=%v err=%v", label, ti, si, okF, errF)
			}
			if usedAfter, _ := dlogFractionFreeSnapshot(); usedAfter != usedBefore+1 {
				t.Fatalf("%s: the use counter went %d -> %d, want +1", label, usedBefore, usedAfter)
			}
			if diff := ff.Add(tower.Scale(ffTestMinusOne())); !algebraicFunctionIsZero(diff) {
				t.Errorf("%s (term %d slot %d): the routes DISAGREE\n  fraction-free = %v\n  tower         = %v",
					label, ti, si, ff.Rep, tower.Rep)
			}
			t.Logf("term %d slot %d: fraction-free %s, agrees with the tower route", ti, si, elapsed.Round(time.Millisecond))
			compared++
		}
	}
	if compared == 0 {
		t.Fatal("no real VerifyAs factor was compared")
	}
	t.Logf("exact agreement on %d real VerifyAs factors", compared)
}

// ffDoubleCoefficient returns term with c(z) replaced by 2·c(z), copying instead of mutating. A
// nil RootCoeffPoly is the bare coefficient z, whose double is 2z. When the term carries a
// VerifyAs representation the gate differentiates THAT instead of the term itself, so the factors
// are doubled too; otherwise the edit would be invisible to the gate.
func ffDoubleCoefficient(term LogTerm) LogTerm {
	// c is the coefficient c(z) to double; residue is the term's P(z), which names the variable.
	double := func(c, residue *polynomial.PolyOverField) *polynomial.PolyOverField {
		if c == nil {
			zVar := "z"
			if residue != nil {
				zVar = residue.Var
			}
			return polynomial.NewPolyOverFieldMonomial(zVar, polynomial.NewRationalConst(big.NewRat(2, 1)), 1)
		}
		return c.Add(c)
	}
	out := term
	out.RootCoeffPoly = double(term.RootCoeffPoly, term.CoeffPoly)
	if len(term.VerifyAs) > 0 {
		subs := make([]LogTerm, len(term.VerifyAs))
		for i, sub := range term.VerifyAs {
			sub.RootCoeffPoly = double(sub.RootCoeffPoly, sub.CoeffPoly)
			subs[i] = sub
		}
		out.VerifyAs = subs
	}
	return out
}

const ffDegreeSixLatticeCase = "dlogfractionfree/degree-six-lattice-terms"

func init() {
	// The integrand y^2/((x+1)(x^3+2)) = 1/((x+1)·y) on y^3 = x^3 + 2 has residues in a field of
	// degree 6. Its two RootSum terms have deg P = 6 and log arguments of x-degree 6; the tower
	// route never finished the first of them (3h39m), so this whole case must run in a child
	// process the parent can kill (bounded_subprocess_test.go).
	BLRegisterSubprocCase(ffDegreeSixLatticeCase, func(t *testing.T) {
		x := polynomial.NewPolyVar("x")
		one := polynomial.NewPolyConst(big.NewRat(1, 1))
		M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1)))
		den := x.Add(one).Mul(M)
		fx := lbk5Curve(t, M, 3, one, 2, den)

		out := TryMixedResidueLatticeCertificateOutcome(fx.Rz, fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, 60*time.Second)
		if !out.OK || len(out.EmittedTerms) != 2 {
			t.Fatalf("pipeline did not emit the two lattice terms: status=%q ok=%v emitted=%d nonElementary=%v elementary=%v",
				out.Status, out.OK, len(out.EmittedTerms), out.NonElementaryCertificate != nil, out.ElementaryCertificate != nil)
		}
		for i, term := range out.EmittedTerms {
			if term.CoeffPoly == nil || term.CoeffPoly.Degree() != 6 {
				deg := -2
				if term.CoeffPoly != nil {
					deg = term.CoeffPoly.Degree()
				}
				t.Fatalf("emitted term %d has CoeffPoly degree %d, want 6", i, deg)
			}
			t.Logf("emitted term %d: deg P = %d, VerifyAs factors = %d, c(z) set = %v",
				i, term.CoeffPoly.Degree(), len(term.VerifyAs), term.RootCoeffPoly != nil)
		}

		usedBefore, declinedBefore := dlogFractionFreeSnapshot()
		start := time.Now()
		verified, mismatch, err := verifyLogPartDerivative(fx.h, out.EmittedTerms, fx.basis, fx.D, fx.field)
		elapsed := time.Since(start)
		if err != nil || !verified || mismatch {
			t.Fatalf("the exact derivative gate did not verify the terms: verified=%v mismatch=%v err=%v", verified, mismatch, err)
		}
		usedAfter, declinedAfter := dlogFractionFreeSnapshot()
		t.Logf("gate verified in %s; fraction-free used %d times, declined %d times",
			elapsed.Round(time.Millisecond), usedAfter-usedBefore, declinedAfter-declinedBefore)
		if usedAfter-usedBefore < 2 {
			t.Fatalf("the fraction-free route answered %d times, want at least 2 (one per term)", usedAfter-usedBefore)
		}

		// NEGATIVE: doubling one term's coefficient changes the sum of derivatives, so the same gate
		// must now report an exact mismatch rather than certify it.
		wrong := append([]LogTerm(nil), out.EmittedTerms...)
		wrong[0] = ffDoubleCoefficient(wrong[0])
		verified, mismatch, err = verifyLogPartDerivative(fx.h, wrong, fx.basis, fx.D, fx.field)
		if err != nil || verified || !mismatch {
			t.Fatalf("a doubled coefficient must be an exact mismatch: verified=%v mismatch=%v err=%v", verified, mismatch, err)
		}
	})
}

// TestDLogTraceFractionFree_DegreeSixLatticeTermsVerify is the reproducer. Before the fix the
// derivative gate on these terms never terminated, and the gate runs `go test -timeout 0`, so the
// hang bound has to be a killable child process. The bound is generous because it only catches a
// genuine non-termination; correctness here is the gate's exact verdict plus the route counter.
func TestDLogTraceFractionFree_DegreeSixLatticeTermsVerify(t *testing.T) {
	start := time.Now()
	BLRunBounded(t, ffDegreeSixLatticeCase, 300*time.Second)
	t.Logf("subtest wall time %s", time.Since(start).Round(time.Millisecond))
}

// TestDLogTraceFractionFree_DeclinesOutsideScope pins the scope. Each shape below is outside it and
// must come back as a decline, (nil, false, nil), with the decline counter advancing, so the
// caller falls back to the tower route; a reducible P (a zero-divisor Δ) is caught by the exact
// norm rather than guessed at. A denominator that carries z before reduction is INSIDE the scope
// (the reduction modulo P removes it, exactly as in the tower route) and is the positive control.
func TestDLogTraceFractionFree_DeclinesOutsideScope(t *testing.T) {
	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	a := polynomial.NewPolyVar("a")
	k := func(n, d int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, d)) }
	one := k(1, 1)
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	frac := func(p, q *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, q) }

	x3 := x.Mul(x).Mul(x)
	cubic := lbk5Extension(x3.Add(k(2, 1)), 3)
	quintic := lbk5Extension(x.Add(k(1, 1)), 5)
	zSquaredPlusOne := ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))
	plain := ffTestYPoly(num(z.Mul(x).Add(one)), num(one)) // y + z·x + 1

	// z^2 - a: a coefficient that is a symbolic parameter, not a rational number.
	pSymbolic := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(rat(1, 1)), 2).
		Add(polynomial.NewPolyOverFieldConst(num(a.Neg())))
	// a·z: a symbolic coefficient in c(z).
	cSymbolic := polynomial.NewPolyOverFieldMonomial("z", num(a), 1)
	// y^2 + 1 written in the EXTENSION variable: the residue variable collides with y.
	pInY := polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(rat(1, 1)), 2).
		Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(rat(1, 1))))

	cases := []struct {
		name string
		ext  *AlgebraicExtension
		p    *polynomial.PolyOverField
		v    *polynomial.PolyOverField
		c    *polynomial.PolyOverField
	}{
		{"P with a symbolic coefficient (z^2-a)", cubic, pSymbolic, plain, nil},
		{"curve of degree 5", quintic, zSquaredPlusOne, ffTestYPoly(num(z), num(one)), nil},
		{"v with a symbolic parameter (y+a*x)", cubic, zSquaredPlusOne, ffTestYPoly(num(a.Mul(x)), num(one)), nil},
		{"c(z) with a symbolic coefficient", cubic, zSquaredPlusOne, plain, cSymbolic},
		{"residue variable equal to the extension variable", cubic, pInY, ffTestYPoly(num(x), num(one)), nil},
		{"reducible P: v = z-1 is a zero divisor of Q[x][z]/(z^2-1)", cubic,
			ffTestPolyZ(rat(-1, 1), rat(0, 1), rat(1, 1)), ffTestYPoly(num(z.Sub(one))), nil},
	}
	for _, tc := range cases {
		v, dv := ffTestDLog(t, tc.name, tc.ext, tc.v)
		_, declinedBefore := dlogFractionFreeSnapshot()
		got, ok, err := algebraicDLogTraceFractionFree(tc.p, v, dv, tc.c)
		if err != nil {
			t.Errorf("%s: a decline must not be an error, got %v", tc.name, err)
		}
		if ok || got != nil {
			t.Errorf("%s: want a decline, got ok=%v result=%v", tc.name, ok, got)
		}
		if _, declinedAfter := dlogFractionFreeSnapshot(); declinedAfter != declinedBefore+1 {
			t.Errorf("%s: the decline counter went %d -> %d, want +1", tc.name, declinedBefore, declinedAfter)
		}
	}

	// Positive control: 1/(z+2) as the y^0 coefficient puts z in a denominator before reduction.
	label := "z in a denominator before reduction"
	withZDen := ffTestYPoly(frac(one, z.Add(k(2, 1))), num(one))
	v, dv := ffTestDLog(t, label, cubic, withZDen)
	usedBefore, _ := dlogFractionFreeSnapshot()
	ff, ok, err := algebraicDLogTraceFractionFree(zSquaredPlusOne, v, dv, nil)
	if err != nil || !ok {
		t.Fatalf("%s: want an answer, got ok=%v err=%v", label, ok, err)
	}
	if usedAfter, _ := dlogFractionFreeSnapshot(); usedAfter != usedBefore+1 {
		t.Fatalf("%s: the use counter went %d -> %d, want +1", label, usedBefore, usedAfter)
	}
	tower, okT, errT := algebraicDLogTraceByTowerInverse(zSquaredPlusOne, v, dv, nil)
	if errT != nil || !okT {
		t.Fatalf("%s: tower route ok=%v err=%v", label, okT, errT)
	}
	if diff := ff.Add(tower.Scale(ffTestMinusOne())); !algebraicFunctionIsZero(diff) {
		t.Fatalf("%s: the routes DISAGREE\n  fraction-free = %v\n  tower         = %v", label, ff.Rep, tower.Rep)
	}
}

// ---------------------------------------------------------------------------------------
// ffMonicGCD: the budgeted plain Euclid that replaced hzGCD / hzLCM in the route
// ---------------------------------------------------------------------------------------

// ffTestHz builds the dense polynomial Σ c[i]·x^i from integers (ascending powers).
func ffTestHz(c ...int64) hzPoly {
	p := make(hzPoly, len(c))
	for i, v := range c {
		p[i] = big.NewRat(v, 1)
	}
	return hzTrim(p)
}

// ffTestHzRat builds the dense polynomial Σ c[i]·x^i from rationals (ascending powers).
func ffTestHzRat(c ...*big.Rat) hzPoly {
	p := make(hzPoly, len(c))
	for i, v := range c {
		p[i] = new(big.Rat).Set(v)
	}
	return hzTrim(p)
}

// TestFFMonicGCD_AgreesWithExtendedEuclid compares the plain budgeted Euclid with hzGCD, the
// extended Euclid it replaces, on a table that covers the shapes the route feeds it: coprime pairs,
// one operand dividing the other, a large common factor times small coprime cofactors, repeated
// factors, a zero operand, both zero, constants, rational non-monic inputs and a negative leading
// coefficient. Both return the MONIC gcd, so equality is exact polynomial equality.
func TestFFMonicGCD_AgreesWithExtendedEuclid(t *testing.T) {
	rat := big.NewRat

	// g: a deterministic degree-30 polynomial, the large common factor.
	g := make([]int64, 31)
	for i := range g {
		g[i] = int64((i*7+3)%11) - 5
	}
	big30 := ffTestHz(g...)
	cofactorU := ffTestHz(2, 1)    // x + 2
	cofactorW := ffTestHz(5, 1, 1) // x^2 + x + 5

	// Degree-12 members of the pseudo-random family used for the degree-120 cost test.
	pa, pb := make([]int64, 13), make([]int64, 13)
	for i := range pa {
		pa[i] = int64((i*i+3*i+1)%17) - 8
		pb[i] = int64((i*i*i+2)%19) - 9
	}

	cubicTimesLinear := ffTestHz(-3, -1, 3, 1) // (x^2-1)(x+3) = x^3 + 3x^2 - x - 3
	xMinus1 := ffTestHz(-1, 1)

	cases := []struct {
		name string
		a, b hzPoly
	}{
		{"coprime: x^2+1, x^3+x+1", ffTestHz(1, 0, 1), ffTestHz(1, 1, 0, 1)},
		{"b divides a: (x^2-1)(x+3), x-1", cubicTimesLinear, xMinus1},
		{"a divides b: x-1, (x^2-1)(x+3)", xMinus1, cubicTimesLinear},
		{"degree-30 common factor times coprime cofactors", hzMul(big30, cofactorU), hzMul(big30, cofactorW)},
		{"equal operands", ffTestHz(4, -3, 0, 2), ffTestHz(4, -3, 0, 2)},
		{"repeated factors: (x-1)^2(x+2), (x-1)(x+2)^2", hzMul(hzMul(xMinus1, xMinus1), ffTestHz(2, 1)),
			hzMul(xMinus1, hzMul(ffTestHz(2, 1), ffTestHz(2, 1)))},
		{"fifth power against a cubic multiple: (x+1)^5, (x+1)^3(x-2)",
			hzMul(hzMul(hzMul(ffTestHz(1, 1), ffTestHz(1, 1)), hzMul(ffTestHz(1, 1), ffTestHz(1, 1))), ffTestHz(1, 1)),
			hzMul(hzMul(ffTestHz(1, 1), ffTestHz(1, 1)), hzMul(ffTestHz(1, 1), ffTestHz(-2, 1)))},
		{"zero first operand", nil, ffTestHz(1, 0, 1)},
		{"zero second operand", ffTestHz(1, 0, 1), nil},
		{"both zero", nil, nil},
		{"constants 5 and 7", ffTestHz(5), ffTestHz(7)},
		{"constant against a linear polynomial", ffTestHz(3), ffTestHz(1, 1)},
		{"zero and a constant", nil, ffTestHz(5)},
		{"rational non-monic, coprime: (3/2)x^2-1/6, (5/3)x+1/9",
			ffTestHzRat(rat(-1, 6), rat(0, 1), rat(3, 2)), ffTestHzRat(rat(1, 9), rat(5, 3))},
		{"rational non-monic, common root -1/3: (3/2)x^2-1/6, (5/3)x+5/9",
			ffTestHzRat(rat(-1, 6), rat(0, 1), rat(3, 2)), ffTestHzRat(rat(5, 9), rat(5, 3))},
		{"negative leading coefficients: -2x^3+x+6, -x^2+1", ffTestHz(6, 1, 0, -2), ffTestHz(1, 0, -1)},
		{"smaller degree first, coprime: x+5, x^4+x+1", ffTestHz(5, 1), ffTestHz(1, 1, 0, 0, 1)},
		{"degree-12 pseudo-random pair", ffTestHz(pa...), ffTestHz(pb...)},
	}
	if len(cases) < 12 {
		t.Fatalf("the table has %d pairs, want at least 12", len(cases))
	}
	for _, tc := range cases {
		want := hzGCD(tc.a, tc.b)
		got, ok, work := ffMonicGCDCounted(tc.a, tc.b)
		if !ok {
			t.Errorf("%s: ffMonicGCD ran out of budget (work %d)", tc.name, work)
			continue
		}
		if !hzEq(got, want) {
			t.Errorf("%s: ffMonicGCD = %s, hzGCD = %s", tc.name, hzString(got), hzString(want))
		}
		// The gcd is symmetric, and the plain wrapper returns the same value.
		if swapped, okSwap := ffMonicGCD(tc.b, tc.a); !okSwap || !hzEq(swapped, want) {
			t.Errorf("%s: ffMonicGCD(b, a) = %s (ok=%v), want %s", tc.name, hzString(swapped), okSwap, hzString(want))
		}
		// A nonzero gcd is monic and divides both operands exactly.
		if len(got) > 0 {
			if got[len(got)-1].Cmp(big.NewRat(1, 1)) != 0 {
				t.Errorf("%s: the gcd %s is not monic", tc.name, hzString(got))
			}
			for _, operand := range []hzPoly{tc.a, tc.b} {
				if _, rem, okDiv := hzDivMod(operand, got); !okDiv || len(rem) != 0 {
					t.Errorf("%s: the gcd %s does not divide %s", tc.name, hzString(got), hzString(operand))
				}
			}
		}
	}
	t.Logf("ffMonicGCD equals the extended Euclid on %d pairs", len(cases))
}

// TestFFMonicGCD_BudgetExhaustionIsExactNotWrong pins the claim every fallback rests on: a miss of
// the work budget changes the REPRESENTATION of the answer, never its value. The budget is lowered
// to 1, so every ffMonicGCD of two nonconstant polynomials gives up, and the route then runs with a
// plain-product common denominator (or none when the denominators are equal), a content of 1 and no
// final cancellation. It must still succeed and equal the tower route exactly.
func TestFFMonicGCD_BudgetExhaustionIsExactNotWrong(t *testing.T) {
	defer func(old int) { ffGCDWorkBudget = old }(ffGCDWorkBudget)
	ffGCDWorkBudget = 1
	if _, ok := ffMonicGCD(ffTestHz(1, 0, 1), ffTestHz(1, 1, 0, 1)); ok {
		t.Fatal("with a work budget of 1 the Euclid of two coprime nonconstant polynomials must give up")
	}

	rat := big.NewRat
	x := polynomial.NewPolyVar("x")
	z := polynomial.NewPolyVar("z")
	k := func(n, d int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, d)) }
	one := k(1, 1)
	num := func(p *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(p, one) }
	frac := func(a, b *polynomial.PolyMV) *polynomial.RationalFunc { return polynomial.NewRationalFunc(a, b) }
	x2 := x.Mul(x)
	x3 := x2.Mul(x)
	z2 := z.Mul(z)

	cubic := lbk5Extension(x3.Add(k(2, 1)), 3)     // y^3 - x^3 - 2
	sqrtCubic := lbk5Extension(x3.Add(k(1, 1)), 2) // y^2 - x^3 - 1
	quartic := lbk5Extension(x.Add(k(1, 1)), 4)    // y^4 - x - 1

	pCyclo := ffTestPolyZ(rat(1, 1), rat(1, 1), rat(1, 1)) // z^2 + z + 1
	pCubicRoot := ffTestPolyZ(rat(-2, 1), rat(0, 1), rat(0, 1), rat(1, 1))
	pNonMonic := ffTestPolyZ(rat(4, 1), rat(-4, 1), rat(4, 1))
	pLinear := ffTestPolyZ(rat(-3, 1), rat(1, 1))
	pSqrt2 := ffTestPolyZ(rat(-2, 1), rat(0, 1), rat(1, 1))
	pGaussian := ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))
	cSquare := ffTestPolyZ(rat(1, 1), rat(0, 1), rat(1, 1))
	cAffine := ffTestPolyZ(rat(-1, 2), rat(3, 1))

	combos := []struct {
		name string
		ext  *AlgebraicExtension
		p, v *polynomial.PolyOverField
		c    *polynomial.PolyOverField
	}{
		{"cubic | z^2+z+1 | y+z*x+1 | c=z", cubic, pCyclo, ffTestYPoly(num(z.Mul(x).Add(one)), num(one)), nil},
		{"cubic | z^2+z+1 | y+z*x+1 | c=3z-1/2", cubic, pCyclo, ffTestYPoly(num(z.Mul(x).Add(one)), num(one)), cAffine},
		{"cubic | z^2+z+1 | (y+z)/(x+1) | c=z", cubic, pCyclo, ffTestYPoly(frac(z, x.Add(one)), frac(one, x.Add(one))), nil},
		{"cubic | z^3-2 | y^2+z*y+x | c=5", cubic, pCubicRoot, ffTestYPoly(num(x), num(z), num(one)), ffTestPolyZ(rat(5, 1))},
		{"cubic | 4z^2-4z+4 | z^2*y-x | c=z", cubic, pNonMonic, ffTestYPoly(num(x.Neg()), num(z2)), nil},
		{"cubic | z-3 | y^2+z*y+x | c=z", cubic, pLinear, ffTestYPoly(num(x), num(z), num(one)), nil},
		{"cubic | z-3 | (x*z+1)*y^2+(z^2-x)/(x^2+1) | c=z^2+1", cubic, pLinear,
			ffTestYPoly(frac(z2.Sub(x), x2.Add(one)), nil, num(x.Mul(z).Add(one))), cSquare},
		{"y^2=x^3+1 | z^2-2 | y+z*x | c=z", sqrtCubic, pSqrt2, ffTestYPoly(num(z.Mul(x)), num(one)), nil},
		{"y^2=x^3+1 | z^2-2 | (y+z)/(x-1) | c=z^2+1", sqrtCubic, pSqrt2,
			ffTestYPoly(frac(z, x.Sub(one)), frac(one, x.Sub(one))), cSquare},
		{"y^4=x+1 | z^2+1 | y^3+z*y+x | c=z", quartic, pGaussian, ffTestYPoly(num(x), num(z), nil, num(one)), nil},
	}
	if len(combos) < 8 {
		t.Fatalf("only %d combinations, want at least 8", len(combos))
	}
	for _, tc := range combos {
		v, dv := ffTestDLog(t, tc.name, tc.ext, tc.v)
		tower, okT, errT := algebraicDLogTraceByTowerInverse(tc.p, v, dv, tc.c)
		if errT != nil || !okT {
			t.Fatalf("%s: tower route ok=%v err=%v", tc.name, okT, errT)
		}
		usedBefore, _ := dlogFractionFreeSnapshot()
		ff, okF, errF := algebraicDLogTraceFractionFree(tc.p, v, dv, tc.c)
		if errF != nil || !okF {
			t.Errorf("%s: with the budget exhausted the fraction-free route must still succeed, got ok=%v err=%v", tc.name, okF, errF)
			continue
		}
		if usedAfter, _ := dlogFractionFreeSnapshot(); usedAfter != usedBefore+1 {
			t.Errorf("%s: the use counter went %d -> %d, want +1", tc.name, usedBefore, usedAfter)
		}
		if diff := ff.Add(tower.Scale(ffTestMinusOne())); !algebraicFunctionIsZero(diff) {
			t.Errorf("%s: with the budget exhausted the routes DISAGREE\n  fraction-free = %v\n  tower         = %v", tc.name, ff.Rep, tower.Rep)
		}
	}
	t.Logf("budget exhausted: the fraction-free route still equals the tower route on %d combinations", len(combos))
}

// TestFFMonicGCD_CoprimeInputsStayCheap feeds the plain Euclid two coprime dense polynomials of
// degree 120 with small integer coefficients, the shape on which the extended Euclid it replaces
// took minutes. Either the gcd completes and is 1, or the budget runs out; in both cases the call
// returns. There is no timing assertion: the elapsed time and the work units are logged. The budget
// itself is then enforced, deterministically, on the same inputs: a lowered work budget and a
// lowered coefficient-bit bound each make it give up, and the work it reports never exceeds the
// budget by more than one division step.
func TestFFMonicGCD_CoprimeInputsStayCheap(t *testing.T) {
	const degree = 120
	ca, cb := make([]int64, degree+1), make([]int64, degree+1)
	for i := range ca {
		ca[i] = int64((i*i+3*i+1)%17) - 8
		cb[i] = int64((i*i*i+2)%19) - 9
	}
	a, b := ffTestHz(ca...), ffTestHz(cb...)
	t.Logf("operand degrees %d and %d", hzDeg(a), hzDeg(b))

	start := time.Now()
	g, ok, work := ffMonicGCDCounted(a, b)
	elapsed := time.Since(start)
	t.Logf("default budget (%d units, %d bits): ok=%v deg(gcd)=%d work=%d elapsed=%s",
		ffGCDWorkBudget, ffGCDMaxCoeffBits, ok, hzDeg(g), work, elapsed.Round(time.Millisecond))
	if ok && hzDeg(g) != 0 {
		t.Fatalf("the operands are coprime, but ffMonicGCD reports the gcd %s", hzString(g))
	}

	// Deterministic enforcement of both bounds on the same inputs.
	oldWork, oldBits := ffGCDWorkBudget, ffGCDMaxCoeffBits
	defer func() { ffGCDWorkBudget, ffGCDMaxCoeffBits = oldWork, oldBits }()

	ffGCDWorkBudget, ffGCDMaxCoeffBits = 500, oldBits
	_, okWork, workUsed := ffMonicGCDCounted(a, b)
	if okWork {
		t.Errorf("a work budget of 500 must not suffice for two dense degree-%d operands (work %d)", degree, workUsed)
	}
	if workUsed > 500+degree+1 {
		t.Errorf("the work counter %d overshot the budget 500 by more than one division step (%d)", workUsed, degree+1)
	}

	ffGCDWorkBudget, ffGCDMaxCoeffBits = oldWork, 64
	_, okBits, bitsWork := ffMonicGCDCounted(a, b)
	if okBits {
		t.Errorf("a 64-bit coefficient bound must not suffice for two dense degree-%d operands (work %d)", degree, bitsWork)
	}
	t.Logf("work budget 500: gave up after %d units; 64-bit bound: gave up after %d units", workUsed, bitsWork)
}
