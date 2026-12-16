package polynomial

import (
	"math/big"
	"math/cmplx"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-jkxx7. buildQuarticRoots took its biquadratic path only when the ORIGINAL
// quartic had no z^3 and no z term, and sent everything else to Ferrari's general formula. That
// formula pairs the signs of its square roots through the 2q/W term, so it is only valid when the
// depressed quartic y^4 + p y^2 + q y + r has q != 0. The residue polynomial of
// (1+x+x^2+x^3)/(1+x^4), 32z^4 - 32z^3 + 24z^2 - 8z + 1, depresses to y^4 + (3/8)y^2 + 1/256 under
// z = y + 1/4, and Ferrari returned two distinct values, 1/4 +- 0.433i, neither of them a root.
// The rendered log part was then refuted at a complex point and the integral printed Undecided.

// quarticFromRats builds c4 z^4 + c3 z^3 + c2 z^2 + c1 z + c0.
func quarticFromRats(c ...*big.Rat) *PolyOverField {
	p := NewPolyOverFieldZero()
	for i, ci := range c {
		exp := 4 - i
		if ci.Sign() == 0 {
			continue
		}
		p = p.Add(NewPolyOverFieldMonomial("z", NewRationalConst(ci), exp))
	}
	return p
}

// assertRootExprsAreRoots evaluates every root expression on principal branches (cdEval, the
// evaluator the refuter uses) and requires each to be a root of p, and the roots to be distinct
// when p is squarefree.
func assertRootExprsAreRoots(t *testing.T, p *PolyOverField, c []*big.Rat) {
	t.Helper()
	got := BuildExactRootExpressions(p)
	if !got.Supported || len(got.Roots) != 4 {
		t.Fatalf("want 4 supported roots, got supported=%v n=%d (%s)", got.Supported, len(got.Roots), got.Reason)
	}
	eval := func(z complex128) complex128 {
		var acc complex128
		for _, ci := range c {
			f, _ := ci.Float64()
			acc = acc*z + complex(f, 0)
		}
		return acc
	}
	scale := 0.0
	for _, ci := range c {
		f, _ := ci.Float64()
		scale += cmplx.Abs(complex(f, 0))
	}
	vals := make([]complex128, 0, 4)
	for i, r := range got.Roots {
		e, errs := parser.Parse(r.Expr)
		if len(errs) > 0 || e == nil {
			t.Fatalf("root %d does not parse: %q", i, r.Expr)
		}
		v, err := cdEval(e, "x", map[string]complex128{})
		if err != nil {
			t.Fatalf("root %d does not evaluate: %v (%q)", i, err, r.Expr)
		}
		z := v.v
		mag := cmplx.Abs(z)
		if res := cmplx.Abs(eval(z)); res > 1e-9*scale*(1+mag*mag*mag*mag) {
			t.Fatalf("root %d = %v is not a root: |p(z)| = %g\nexpr: %s", i, z, res, r.Expr)
		}
		for j, w := range vals {
			if cmplx.Abs(z-w) < 1e-7*(1+mag) {
				t.Fatalf("roots %d and %d coincide (%v): the four expressions are not the four roots", j, i, z)
			}
		}
		vals = append(vals, z)
	}
}

func TestBuildExactRootExpressions_QuarticRootsAreRoots(t *testing.T) {
	r := func(n, d int64) *big.Rat { return big.NewRat(n, d) }
	cases := []struct {
		name string
		c    []*big.Rat // c4..c0
	}{
		// The jkxx7 residue polynomial: depressed q = 0 although z^3 and z are present.
		{"residues of (1+x+x^2+x^3)/(1+x^4)", []*big.Rat{r(32, 1), r(-32, 1), r(24, 1), r(-8, 1), r(1, 1)}},
		// Same shape, real roots after the shift: (z-1)^4 - 5(z-1)^2 + 4 = (z-3)(z-2)z(z+1).
		{"shifted biquadratic with real roots", []*big.Rat{r(1, 1), r(-4, 1), r(1, 1), r(6, 1), r(0, 1)}},
		// Shifted biquadratic with a negative discriminant: (z+2)^4 + 1.
		{"shifted z^4 + 1", []*big.Rat{r(1, 1), r(8, 1), r(24, 1), r(32, 1), r(17, 1)}},
		// Plain biquadratic (the old fast path).
		{"z^4 + 3z^2 + 1", []*big.Rat{r(1, 1), r(0, 1), r(3, 1), r(0, 1), r(1, 1)}},
		// Generic Ferrari (q != 0), the existing fixture.
		{"z^4 + 2z^3 + 3z^2 + 4z + 5", []*big.Rat{r(1, 1), r(2, 1), r(3, 1), r(4, 1), r(5, 1)}},
		// Residue polynomial of (1+x)/(1+x^4): q != 0, roots in Q(zeta_8).
		{"residues of (1+x)/(1+x^4)", []*big.Rat{r(256, 1), r(0, 1), r(32, 1), r(-16, 1), r(2, 1)}},
		// P = -p^2/12 - r = 0 with q != 0: y^4 - 6y^2 + y - 3 makes Cardano's U = 0.
		{"Ferrari with U = 0", []*big.Rat{r(1, 1), r(0, 1), r(-6, 1), r(1, 1), r(-3, 1)}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			assertRootExprsAreRoots(t, quarticFromRats(tc.c...), tc.c)
		})
	}
}

// TestRationalQuarticLogPartsAreNotRefuted runs the rows end to end. Before the fix
// (1+x+x^2+x^3)/(1+x^4) printed Undecided: the exact core's log part was right in its field, and
// the rendered roots were not roots, so the refuter withheld it. Each answer must now ship and
// survive the same independent refuter the final veto runs. A quartic whose resolvent cubic has a
// rational root, such as the residue polynomial of (1+x)/(1+x^4), must render with square roots
// only.
func TestRationalQuarticLogPartsAreNotRefuted(t *testing.T) {
	cases := []struct {
		expr   string
		noCbrt bool
	}{
		{"(1+x+x^2+x^3)/(1+x^4)", true},
		{"(1+x+x^2)/(1+x^4)", true},
		{"(1+x)/(1+x^4)", true},
		{"(2+x)/(1+x^4)", true},
		{"x/(1+x+x^2+x^3+x^4)", false},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString: %v", err)
			}
			if IsNoElementaryAnswerOutput(got) || strings.Contains(got, "Non-elementary") {
				t.Fatalf("a rational function always integrates; got %q", got)
			}
			if refuted, detail := preExactIndependentRefutationLimits(tc.expr, got, "x", nil, preExactVetoLimits); refuted {
				t.Fatalf("answer refuted: %s\n%s", detail, got)
			}
			if tc.noCbrt && strings.Contains(got, "cbrt(") {
				t.Fatalf("the residues lie in a square-root tower; got a cube root:\n%s", got)
			}
		})
	}
}
