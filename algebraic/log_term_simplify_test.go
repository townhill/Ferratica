// log_term_simplify_test.go
//
// Exact display simplification of emitted log terms (log_term_simplify.go): c*log(v) becomes
// (c/k)*log(v^k) for the smallest 2 <= k <= n with v^k in K(x). It is an identity of derivatives,
// so these tests check the identity exactly (not just the shape), the choice of the smallest k, the
// bookkeeping (ResidueScale), what is NOT touched, and the family of integrals that motivated it
// (the cusp and y^n = x, where the generator search finds the least order l and returns a root of
// the K(x) answer).
package algebraic

import (
	"math/big"
	"testing"

	"ferratica/polynomial"
)

func simplRat(n int64) *polynomial.RationalFunc {
	return polynomial.NewRationalConst(big.NewRat(n, 1))
}

// dlogOf returns c * v'/v for the base derivation.
func simplDlog(t *testing.T, c *polynomial.RationalFunc, v *AlgebraicFunction) *AlgebraicFunction {
	t.Helper()
	dv, err := v.Deriv(nil)
	if err != nil {
		t.Fatalf("Deriv: %v", err)
	}
	inv, err := v.Inv()
	if err != nil {
		t.Fatalf("Inv: %v", err)
	}
	return dv.Mul(inv).Scale(c)
}

func assertSameDlog(t *testing.T, label string, a, b LogTerm) {
	t.Helper()
	da := simplDlog(t, a.Coeff, a.Argument)
	db := simplDlog(t, b.Coeff, b.Argument)
	diff := da.Add(db.Scale(simplRat(-1)))
	if diff.Rep != nil && !diff.Rep.IsZero() {
		t.Errorf("%s: the simplified term has a different logarithmic derivative: %v vs %v", label, da, db)
	}
}

func TestSimplifyLogTermByRootInK(t *testing.T) {
	type tc struct {
		name   string
		n      int
		f      map[int]int64
		arg    func(ext *AlgebraicExtension) *AlgebraicFunction
		coeff  int64
		wantK  int // 0: unchanged
		wantIn string
	}
	cases := []tc{
		{"y^2=x, log y", 2, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{nil, {1}}) }, 3, 2, "x"},
		{"y^3=x, log y", 3, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{nil, {1}}) }, 3, 3, "x"},
		{"y^4=x, log y", 4, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{nil, {1}}) }, 4, 4, "x"},
		{"y^4=x, log y^2 (smallest k is 2, not 4)", 4, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{nil, nil, {1}}) }, 4, 2, "x"},
		{"y^3=x, log y^2 (k = 3: y^4 = x*y is not y-free)", 3, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{nil, nil, {1}}) }, 3, 3, "x^2"},
		{"cusp y^2=x^3, log(y/x) = log t, t^2 = x", 2, map[int]int64{3: 1}, func(e *AlgebraicExtension) *AlgebraicFunction {
			y := polyAlgebraic(e, [][]int64{nil, {1}})
			x := polyAlgebraic(e, [][]int64{{0, 1}})
			inv, _ := x.Inv()
			return y.Mul(inv)
		}, 2, 2, "x"},
		{"cusp, log(2y/x): the constant 4 in (2y/x)^2 = 4x is dropped", 2, map[int]int64{3: 1}, func(e *AlgebraicExtension) *AlgebraicFunction {
			y := polyAlgebraic(e, [][]int64{nil, {2}})
			x := polyAlgebraic(e, [][]int64{{0, 1}})
			inv, _ := x.Inv()
			return y.Mul(inv)
		}, 2, 2, "x"},
		{"y^3=x, log(y-1): no power is y-free", 3, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{{-1}, {1}}) }, 1, 0, ""},
		{"y^2=x, log(y+1): no power is y-free", 2, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{{1}, {1}}) }, 1, 0, ""},
		{"already in K(x)", 2, map[int]int64{1: 1}, func(e *AlgebraicExtension) *AlgebraicFunction { return polyAlgebraic(e, [][]int64{{-1, 1}}) }, 1, 0, ""},
	}
	for _, c := range cases {
		basis := hessRadicalBasis(t, c.n, polyFromCoeffs(c.f))
		ext := basis.Extension
		v := c.arg(ext)
		in := LogTerm{Coeff: simplRat(c.coeff), Argument: v}
		out, ok := simplifyLogTermByRootInK(in)
		if c.wantK == 0 {
			if ok || out.Argument != v || out.Coeff != in.Coeff {
				t.Errorf("%s: the term must be returned unchanged (ok=%v)", c.name, ok)
			}
			continue
		}
		if !ok {
			t.Errorf("%s: not simplified", c.name)
			continue
		}
		if out.Argument.Rep.Degree() != 0 {
			t.Errorf("%s: the new argument %v still contains y", c.name, out.Argument)
		}
		wantCoeff := new(big.Rat).Quo(big.NewRat(c.coeff, 1), big.NewRat(int64(c.wantK), 1))
		gotCoeff, okc := ratFromConstRationalFunc(out.Coeff)
		if !okc || gotCoeff.Cmp(wantCoeff) != 0 {
			t.Errorf("%s: coefficient %v, want c/k = %v (k = %d)", c.name, out.Coeff, wantCoeff, c.wantK)
		}
		if out.ResidueScale != c.wantK {
			t.Errorf("%s: ResidueScale %d, want %d", c.name, out.ResidueScale, c.wantK)
		}
		// The identity of derivatives, exactly.
		assertSameDlog(t, c.name, in, out)
		// The expected argument, as a function of x.
		var want *AlgebraicFunction
		switch c.wantIn {
		case "x":
			want = polyAlgebraic(ext, [][]int64{{0, 1}})
		case "x^2":
			want = polyAlgebraic(ext, [][]int64{{0, 0, 1}})
		}
		if want != nil && !hessSpansEqual(t, []*AlgebraicFunction{out.Argument}, []*AlgebraicFunction{want}) {
			t.Errorf("%s: argument %v, want a multiple of %s", c.name, out.Argument, c.wantIn)
		}
	}
}

// ResidueScale s means div(Argument) = s*D_c with Coeff = c/s: the new term's scale is s*k.
func TestSimplifyLogTermKeepsResidueScaleConsistent(t *testing.T) {
	basis := hessRadicalBasis(t, 4, polyFromCoeffs(map[int]int64{1: 1}))
	ext := basis.Extension
	v := polyAlgebraic(ext, [][]int64{nil, nil, {1}}) // y^2, k = 2
	in := LogTerm{Coeff: simplRat(3), Argument: v, ResidueScale: 5}
	out, ok := simplifyLogTermByRootInK(in)
	if !ok || out.ResidueScale != 10 {
		t.Fatalf("ResidueScale = %d (ok=%v), want 5*2 = 10", out.ResidueScale, ok)
	}
	// residue c = scale * Coeff is preserved.
	cin, _ := ratFromConstRationalFunc(in.Coeff)
	cout, _ := ratFromConstRationalFunc(out.Coeff)
	rin := new(big.Rat).Mul(cin, big.NewRat(int64(in.ResidueScale), 1))
	rout := new(big.Rat).Mul(cout, big.NewRat(int64(out.ResidueScale), 1))
	if rin.Cmp(rout) != 0 {
		t.Errorf("the residue s*Coeff changed: %v -> %v", rin, rout)
	}
}

// What must never be touched: RootSum terms, arcsin/arctan, a term with a VerifyAs proof, a nil
// coefficient.
func TestSimplifyLogTermLeavesOtherShapesAlone(t *testing.T) {
	basis := hessRadicalBasis(t, 2, polyFromCoeffs(map[int]int64{1: 1}))
	ext := basis.Extension
	y := polyAlgebraic(ext, [][]int64{nil, {1}})
	base := LogTerm{Coeff: simplRat(1), Argument: y}
	for name, lt := range map[string]LogTerm{
		"RootSum":  {Coeff: simplRat(1), Argument: y, CoeffPoly: hessPolyPrime(map[int]int64{1: 1})},
		"arctan":   {Coeff: simplRat(1), Argument: y, IsArctan: true},
		"arcsin":   {Coeff: simplRat(1), Argument: y, IsArcsin: true},
		"VerifyAs": {Coeff: simplRat(1), Argument: y, VerifyAs: []LogTerm{base}},
		"no coeff": {Argument: y},
	} {
		if out, ok := simplifyLogTermByRootInK(lt); ok {
			t.Errorf("%s: simplified to %v", name, out)
		}
	}
	// The list form returns the very same slice when nothing changes, so every term keeps its
	// identity and any proof capability that covers the list stays valid.
	list := []LogTerm{{Coeff: simplRat(1), Argument: polyAlgebraic(ext, [][]int64{{-1, 1}})}}
	if out, changed := simplifyLogTermsByRootInK(list); changed || &out[0] != &list[0] {
		t.Errorf("an unchanged list must be returned as is (changed=%v)", changed)
	}
	// A changed list replaces only the changed term and keeps the others' objects.
	other := LogTerm{Coeff: simplRat(2), Argument: polyAlgebraic(ext, [][]int64{{-1}, {1}})}
	mixed := []LogTerm{other, base}
	out, changed := simplifyLogTermsByRootInK(mixed)
	if !changed || len(out) != 2 || out[0].Argument != other.Argument || out[1].Argument.Rep.Degree() != 0 {
		t.Errorf("mixed list: changed=%v out=%v", changed, out)
	}
}

// ---------------------------------------------------------------------------------------
// The family: y^n = x (n = 2..5) and the cusp y^2 = x^3.
//
// The generator search now returns the LEAST order l, so on these rational curves it finds
// generators in y (2*log(y/x) on the cusp, n*log(y) on y^n = x) for integrals whose antiderivative
// is log(x). The emitted term must be the base-field 1*log(x). Where the answer genuinely needs y
// -- no power v^k, k <= n, of its argument lies in K(x) -- the argument keeps y.
// ---------------------------------------------------------------------------------------

func TestIntegrateLogPartFamilyBaseFieldArguments(t *testing.T) {
	one := big.NewRat(1, 1)
	x := polynomial.NewPolyVar("x")
	invX := polynomial.NewRationalFunc(polynomial.NewPolyConst(one), x)
	invXm1 := polynomial.NewRationalFunc(polynomial.NewPolyConst(one), x.Sub(polynomial.NewPolyConst(one)))

	type curve struct {
		name string
		n    int
		f    map[int]int64
		// atOne: the places over x = 1 are all rational (y^n = 1 has the only rational roots y = +-1
		// for even n and y = 1 for odd n, but the other places are not rational for n >= 3).
		fibreOverOneRational bool
	}
	curves := []curve{
		{"y^2=x", 2, map[int]int64{1: 1}, true},
		{"y^3=x", 3, map[int]int64{1: 1}, false},
		{"y^4=x", 4, map[int]int64{1: 1}, false},
		{"y^5=x", 5, map[int]int64{1: 1}, false},
		{"y^2=x^3", 2, map[int]int64{3: 1}, true},
	}
	for _, c := range curves {
		basis := hessRadicalBasis(t, c.n, polyFromCoeffs(c.f))
		ext := basis.Extension
		xFn := polyAlgebraic(ext, [][]int64{{0, 1}})
		x1Fn := polyAlgebraic(ext, [][]int64{{-1, 1}})

		run := func(label string, rf *polynomial.RationalFunc, want *AlgebraicFunction) {
			f := NewAlgebraicFunction(polynomial.NewPolyOverFieldConst(rf), ext)
			logs, err := IntegrateLogPart(f, basis, nil, nil, nil)
			if err != nil {
				t.Errorf("%s %s: IntegrateLogPart: %v", c.name, label, err)
				return
			}
			if len(logs) != 1 {
				t.Errorf("%s %s: %d log terms, want 1", c.name, label, len(logs))
				return
			}
			lt := logs[0]
			if cf, okc := ratFromConstRationalFunc(lt.Coeff); !okc || cf.Cmp(one) != 0 {
				t.Errorf("%s %s: coefficient %v, want 1", c.name, label, lt.Coeff)
			}
			if lt.Argument.Rep.Degree() != 0 {
				t.Errorf("%s %s: argument %v contains y; a power of it lies in K(x) so the answer must be base-field", c.name, label, lt.Argument)
			}
			if !hessSpansEqual(t, []*AlgebraicFunction{lt.Argument}, []*AlgebraicFunction{want}) {
				t.Errorf("%s %s: argument %v, want a multiple of %v", c.name, label, lt.Argument, want)
			}
			// The exact identity: d/dx [1 * log(arg)] = f, since f = 1/(x - a).
			if d := simplDlog(t, lt.Coeff, lt.Argument).Add(f.Scale(simplRat(-1))); d.Rep != nil && !d.Rep.IsZero() {
				t.Errorf("%s %s: d log(arg) != f", c.name, label)
			}
		}
		run("∫dx/x", invX, xFn)
		if c.fibreOverOneRational {
			run("∫dx/(x-1)", invXm1, x1Fn)
		}
	}
}

// Where the answer needs y: dy/(y-1) = dx/(n y^(n-1) (y-1)) integrates to log(y-1), and no power
// (y-1)^k, k <= n, lies in K(x) (the extension is the full y^n = x), so the argument keeps y.
func TestIntegrateFamilyKeepsYWhenNoPowerIsInBaseField(t *testing.T) {
	for n := 3; n <= 5; n++ {
		basis := hessRadicalBasis(t, n, polyFromCoeffs(map[int]int64{1: 1}))
		ext := basis.Extension
		y := polyAlgebraic(ext, [][]int64{nil, {1}})
		yM1 := polyAlgebraic(ext, [][]int64{{-1}, {1}})
		den := yM1.Scale(simplRat(int64(n)))
		for i := 0; i < n-1; i++ {
			den = den.Mul(y)
		}
		f, err := den.Inv()
		if err != nil {
			t.Fatal(err)
		}
		res, err := Integrate(f, basis, polynomial.CreateBaseDiffOperator("x"))
		if err != nil || res == nil || !res.IsElementary {
			t.Errorf("y^%d=x: Integrate(dy/(y-1)) = (%v, %v)", n, res != nil, err)
			continue
		}
		if len(res.LogTerms) != 1 {
			t.Errorf("y^%d=x: %d log terms, want 1", n, len(res.LogTerms))
			continue
		}
		lt := res.LogTerms[0]
		if cf, okc := ratFromConstRationalFunc(lt.Coeff); !okc || cf.Cmp(big.NewRat(1, 1)) != 0 {
			t.Errorf("y^%d=x: coefficient %v, want 1", n, lt.Coeff)
		}
		if lt.Argument.Rep.Degree() < 1 {
			t.Errorf("y^%d=x: argument %v is in K(x), but log(y-1) needs y", n, lt.Argument)
		}
		if out, ok := simplifyLogTermByRootInK(lt); ok {
			t.Errorf("y^%d=x: the argument %v has a power in K(x) (%v), so it should have been simplified", n, lt.Argument, out.Argument)
		}
		if !hessSpansEqual(t, []*AlgebraicFunction{lt.Argument}, []*AlgebraicFunction{yM1}) {
			t.Errorf("y^%d=x: argument %v, want a multiple of y-1", n, lt.Argument)
		}
	}
}
