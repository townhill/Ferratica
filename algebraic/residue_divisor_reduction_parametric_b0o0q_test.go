package algebraic

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Tests for Ferratica-b0o0q: on y^2 = a3*x^3 + a2*x^2 + a1*x + a0 the only place-reduction
// model is weierstrassSqrtCubicModel, which exists at sigma exactly when N = 3*a1*a3 - a2^2 vanishes
// there. When N is nonzero with all coefficients of one sign it has no zero at a positive integer
// point, so the scan declines before its search. Before the change
// (f+g*x)/((d+e*x)*sqrt(a+b*x+c*x^3)) examined 16384 sigma (the examined budget), none usable.

// b0o0qFamily is a cubic radicand written once and instantiated twice: with parameter symbols (the
// generic curve) and with integers (the curve at sigma), so the predicate is checked against the
// model function itself.
type b0o0qFamily struct {
	name      string
	params    []string
	build     func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV
	wantNever bool // no positive integer sigma has a model, and the predicate proves it
	wantN     string
}

func b0o0qFamilies() []b0o0qFamily {
	one, three := i53aC(1), i53aC(3)
	return []b0o0qFamily{
		{"a+b*x+c*x^3", []string{"a", "b", "c"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(p["a"], p["b"], nil, p["c"])
		}, true, "3*c*b"},
		{"x^3+a*x+b", []string{"a", "b"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(p["b"], p["a"], nil, one)
		}, true, "3*a"},
		{"x^3+a*x^2+1 (N = -a^2, all negative)", []string{"a"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(one, nil, p["a"], one)
		}, true, "-a^2"},
		{"a*x^3+b*x^2+(b^2+c)*x+1 (N = 3*a*b^2+3*a*c-b^2, mixed)", []string{"a", "b", "c"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(one, p["b"].Mul(p["b"]).Add(p["c"]), p["b"], p["a"])
		}, false, ""},
		{"x^3+a*x^2+b*x+1 (N = 3*b-a^2, zero at a=b=3)", []string{"a", "b"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(one, p["b"], p["a"], one)
		}, false, ""},
		{"x^3+(a-b)*x+1 (N = 3*a-3*b, zero at a=b)", []string{"a", "b"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(one, p["a"].Sub(p["b"]), nil, one)
		}, false, ""},
		{"x^3+a (N = 0 identically: every sigma has the model)", []string{"a"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(p["a"], nil, nil, one)
		}, false, ""},
		{"x^3+3*a*x^2+3*a^2*x+b (N = 0 identically: a shifted x^3 + const)", []string{"a", "b"}, func(p map[string]*polynomial.PolyMV) *polynomial.PolyMV {
			return itcnoPoly(p["b"], three.Mul(p["a"]).Mul(p["a"]), three.Mul(p["a"]), one)
		}, false, ""},
	}
}

func (f b0o0qFamily) generic() *polynomial.PolyMV {
	p := map[string]*polynomial.PolyMV{}
	for _, name := range f.params {
		p[name] = i53aV(name)
	}
	return f.build(p)
}

func (f b0o0qFamily) at(pt []int) *polynomial.PolyMV {
	p := map[string]*polynomial.PolyMV{}
	for i, name := range f.params {
		p[name] = i53aC(int64(pt[i]))
	}
	return f.build(p)
}

// TestSqrtCubicModelObstruction_AgreesWithTheModel: the predicate's "never" is compared with
// weierstrassSqrtCubicModel at every point of {1..6}^n (the scan's whole box). Where the predicate
// does not say "never", either the model exists somewhere in the box or the family is listed as one
// the sign test cannot decide.
func TestSqrtCubicModelObstruction_AgreesWithTheModel(t *testing.T) {
	for _, fam := range b0o0qFamilies() {
		fam := fam
		t.Run(fam.name, func(t *testing.T) {
			never, why := sqrtCubicModelImpossibleAtPositiveSigma(fam.generic(), "x", fam.params)
			if never != fam.wantNever {
				t.Fatalf("never = %v (%q), want %v", never, why, fam.wantNever)
			}
			if fam.wantNever && !strings.Contains(why, fam.wantN) {
				t.Errorf("reason %q does not show N = %s", why, fam.wantN)
			}
			withModel := 0
			for T := 1; T <= parametricReductionMaxShell; T++ {
				parametricForEachShellPoint(len(fam.params), T, func(pt []int) bool {
					if _, _, _, ok := weierstrassSqrtCubicModel(fam.at(pt), "x"); ok {
						withModel++
						if never {
							t.Errorf("sigma %v has the sqrt-cubic model although the predicate proved none", pt)
						}
					}
					return false
				})
			}
			if !never && fam.wantN == "" && !strings.Contains(fam.name, "mixed") && withModel == 0 {
				t.Errorf("no sigma of the box has a model: the family does not exercise the keep-searching side")
			}
		})
	}
}

// TestSqrtCubicModelObstruction_Declines: shapes the predicate must leave alone.
func TestSqrtCubicModelObstruction_Declines(t *testing.T) {
	a, b, one := i53aV("a"), i53aV("b"), i53aC(1)
	cases := []struct {
		name   string
		M      *polynomial.PolyMV
		params []string
	}{
		{"quartic", itcnoPoly(one, a, nil, nil, one), []string{"a"}},
		{"quadratic", itcnoPoly(one, a, one), []string{"a"}},
		{"a variable outside the parameters (not substituted by sigma)", itcnoPoly(one, a.Mul(b), nil, one), []string{"a"}},
		{"nil", nil, []string{"a"}},
	}
	for _, tc := range cases {
		if never, why := sqrtCubicModelImpossibleAtPositiveSigma(tc.M, "x", tc.params); never {
			t.Errorf("%s: never = true (%q), want the predicate to stay silent", tc.name, why)
		}
	}
}

// TestParametricPlaceReduction_SqrtCubicWithoutModelDeclinesBeforeSearch: the scan examines no
// sigma on such a curve, for 2, 4 and 7 parameters (the last is the measured 6 s integrand), and
// the fallback the log part calls declines the same way.
func TestParametricPlaceReduction_SqrtCubicWithoutModelDeclinesBeforeSearch(t *testing.T) {
	a, b, c, dd, e, f, g := i53aV("a"), i53aV("b"), i53aV("c"), i53aV("d"), i53aV("e"), i53aV("f"), i53aV("g")
	one, x := i53aC(1), i53aV("x")
	cases := []struct {
		name   string
		M      *polynomial.PolyMV
		numer  *polynomial.PolyMV
		den    *polynomial.PolyMV
		params string
	}{
		{"1/((x+d)*sqrt(x^3+a*x+1))", itcnoPoly(one, a, nil, one), one, x.Add(dd), "a,d"},
		{"1/((x+d)*sqrt(a+b*x+c*x^3))", itcnoPoly(a, b, nil, c), one, x.Add(dd), "a,b,c,d"},
		{"(f+g*x)/((d+e*x)*sqrt(a+b*x+c*x^3))", itcnoPoly(a, b, nil, c), f.Add(g.Mul(x)), dd.Add(e.Mul(x)), "a,b,c,d,e,f,g"},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			fx := itcnoFixture(t, tc.M, 2, tc.numer, tc.den)
			in := itcnoInput(fx)
			if got := strings.Join(parametricCollectParams(in, "x", "y"), ","); got != tc.params {
				t.Fatalf("fixture parameters = %s, want %s", got, tc.params)
			}
			if !residuePolynomialHasParameterCoefficients(fx.Rz, fx.field) {
				t.Fatalf("residue polynomial %s is not parametric: the scan would never be reached", fx.Rz)
			}
			scan := scanParametricPlaceReduction(in)
			if scan.Certificate != nil {
				t.Fatalf("certified without a model: %s", scan.Certificate.Description)
			}
			if len(scan.Trials) != 0 {
				t.Fatalf("%d sigma examined, want none; decline = %q", len(scan.Trials), scan.Decline)
			}
			if !strings.Contains(scan.Decline, "no sqrt-cubic model at any positive integer sigma") {
				t.Errorf("decline = %q, want the sqrt-cubic decline", scan.Decline)
			}
			if cert, ok := parametricPlaceReductionFallback(fx.A, fx.DPrime, fx.den, fx.h, fx.basis, fx.D, fx.field, fx.Rz); ok || cert != nil {
				t.Errorf("parametricPlaceReductionFallback returned ok=%v cert=%v, want a decline", ok, cert)
			}
			// The torsion order bound reads sigmas without a model, so its context must still build.
			if ctx, why := newParametricReductionContext(in); ctx == nil {
				t.Errorf("without the scan's flag the context declined: %s", why)
			}
		})
	}
}

// TestParametricPlaceReduction_SqrtCubicWithModelPointsStillSearches: when N has a zero in the box
// (or is identically zero) the scan still runs, and the sigma on N = 0 is not turned away as
// model-less.
func TestParametricPlaceReduction_SqrtCubicWithModelPointsStillSearches(t *testing.T) {
	a, b, c, one, x := i53aV("a"), i53aV("b"), i53aV("c"), i53aC(1), i53aV("x")
	cases := []struct {
		name  string
		M     *polynomial.PolyMV
		sigma map[string]int
	}{
		// a = 6, b = 12: M = (x+2)^3 - 7, squarefree (a = b = 3 gives (x+1)^3, which G2 rejects).
		{"x^3+a*x^2+b*x+1 at a=6, b=12", itcnoPoly(one, b, a, one), map[string]int{"a": 6, "b": 12, "c": 1}},
		{"x^3+(a-b)*x+1 at a=b=2", itcnoPoly(one, a.Sub(b), nil, one), map[string]int{"a": 2, "b": 2, "c": 1}},
		{"x^3+a at a=1", itcnoPoly(a, nil, nil, one), map[string]int{"a": 1, "c": 1}},
	}
	for _, tc := range cases {
		in := itcnoInput(itcnoFixture(t, tc.M, 2, one, x.Sub(c)))
		in.requirePlaceReductionModel = true
		ctx, why := newParametricReductionContext(in)
		if ctx == nil {
			t.Errorf("%s: the scan's context declined although a sigma with a model exists: %s", tc.name, why)
			continue
		}
		if _, status, reason := ctx.specialize(tc.sigma); status == parametricSigmaNoModel {
			t.Errorf("%s: sigma %v has the model but was turned away: %q", tc.name, tc.sigma, reason)
		}
	}
}
