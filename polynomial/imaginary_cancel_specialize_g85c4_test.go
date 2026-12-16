package polynomial

import (
	"errors"
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-g85c4: the lowest-terms normalization over K = Q(i)(params)
// (integrate_imaginary_constant_cancel.go) ran the generic Euclidean algorithm over K(params)[x] on
// every coefficient that mentions i, and with several parameters that algorithm does not finish
// even when the gcd is 1. The RUBI row (f+g*x+h*x^2+i*x^3+j*x^4)/(a+b*x+c*x^2)^(5/2), whose i is
// the imaginary unit, allocated 90+ GB in it and never returned. A trivial gcd at a degree-
// preserving specialization of the parameters proves the generic gcd trivial, so the coefficient
// is returned unchanged at once; a genuine common factor modulo i^2+1 is still cancelled.

// g85c4CancelBudget bounds one cancel call. The pre-fix run exceeded minutes; the specialized
// gcd over Q(i) takes milliseconds.
const g85c4CancelBudget = 5 * time.Second

// TestCancelCoefficientCoprimeParametricG85c4: parametric coefficients whose numerator and
// denominator are coprime over K(params) return unchanged, quickly, through the specialization.
func TestCancelCoefficientCoprimeParametricG85c4(t *testing.T) {
	field := klwpdImaginaryField(t)
	consts := constantFieldAlgebraicVariables(field)
	x, i := NewPolyVar("x"), NewPolyVar("i")
	a, b, c := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c")
	f, g, h, j := NewPolyVar("f"), NewPolyVar("g"), NewPolyVar("h"), NewPolyVar("j")
	x2, x3, x4 := x.Mul(x), x.Mul(x).Mul(x), x.Mul(x).Mul(x).Mul(x)
	quad := a.Add(b.Mul(x)).Add(c.Mul(x2))
	quartic := f.Add(g.Mul(x)).Add(h.Mul(x2)).Add(i.Mul(x3)).Add(j.Mul(x4))
	// i in another coefficient, and in two of them
	quarticI1 := f.Add(i.Mul(x)).Add(h.Mul(x2)).Add(g.Mul(x3)).Add(j.Mul(x4))
	quarticI2 := f.Add(i.Mul(x)).Add(h.Mul(x2)).Add(i.Mul(g).Mul(x3)).Add(j.Mul(x4))
	// a sextic numerator over a cubic power of the quadratic
	sextic := quartic.Add(a.Mul(x4).Mul(x)).Add(i.Mul(b).Mul(x4).Mul(x2))
	// i in the denominator as well: (a + i*b*x + c*x^2)^2
	quadI := a.Add(i.Mul(b).Mul(x)).Add(c.Mul(x2))

	// reduces: (a + i*b*x + c*x^2)^2 expands with an i^2*b^2*x^2 term, so since Ferratica-cz847
	// the coefficient comes back REDUCED modulo i^2+1 (changed = true), certified equal in K(x), and
	// still not cancelled: the denominator keeps degree 4 in x.
	for _, tc := range []struct {
		name     string
		num, den *PolyMV
		reduces  bool
	}{
		{"the RUBI row: quartic/(quad)^2", quartic, quad.Mul(quad), false},
		{"quartic/(quad)^3", quartic, quad.Mul(quad).Mul(quad), false},
		{"i in the linear coefficient", quarticI1, quad.Mul(quad), false},
		{"i in two coefficients", quarticI2, quad.Mul(quad), false},
		{"sextic/(quad)^3", sextic, quad.Mul(quad).Mul(quad), false},
		{"i in the denominator too", quartic, quadI.Mul(quadI), true},
		{"i only in the denominator", f.Add(g.Mul(x)).Add(h.Mul(x2)).Add(j.Mul(x4)), quadI.Mul(quadI), true},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			cf := NewRationalFunc(tc.num, tc.den)
			start := time.Now()
			got, changed, err := cancelCoefficientOverConstantField(cf, "x", field, consts)
			elapsed := time.Since(start)
			if err != nil {
				t.Fatalf("cancel: %v", err)
			}
			if tc.reduces {
				if !changed || polyMVDegreeInVar(got.Den, "i") > 1 {
					t.Fatalf("changed=%v result %v: want the representative reduced modulo i^2+1", changed, got)
				}
				if deg := polyMVDegreeInVar(got.Den, "x"); deg != 4 {
					t.Fatalf("denominator degree in x = %d, want 4: a coprime coefficient was cancelled (%v)", deg, got)
				}
				cross := NewRationalFunc(got.Num.Mul(cf.Den).Sub(got.Den.Mul(cf.Num)), polyOne)
				if red, rerr := ReduceRationalFuncModuloField(cross, field); rerr != nil || red == nil || !red.IsZero() {
					t.Fatalf("result %v is not equal to %v in K(x): residual %v err=%v", got, cf, red, rerr)
				}
			} else if changed {
				t.Fatalf("a coprime coefficient was changed: %v", got)
			}
			if elapsed > g85c4CancelBudget {
				t.Fatalf("cancel took %v, want under %v (the parametric Euclid ran)", elapsed, g85c4CancelBudget)
			}
			t.Logf("%s: unchanged in %v", tc.name, elapsed.Round(time.Microsecond))
		})
	}
}

// TestCancelCoefficientParametricCommonFactorG85c4: the specialization must not suppress a genuine
// common factor modulo i^2+1 when parameters are present (positive control for the early exit).
func TestCancelCoefficientParametricCommonFactorG85c4(t *testing.T) {
	field := klwpdImaginaryField(t)
	consts := constantFieldAlgebraicVariables(field)
	x, i := NewPolyVar("x"), NewPolyVar("i")
	a, b, d := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("d")
	onePlusIx := polyOne.Add(i.Mul(x))
	xx1 := polyOne.Add(x.Mul(x))
	for _, tc := range []struct {
		name     string
		num, den *PolyMV
		wantDeg  int
	}{
		{"(a+b*x)(1+ix)/(1+x^2)", a.Add(b.Mul(x)).Mul(onePlusIx), xx1, 1},
		{"a(1+ix)/((1+x^2)(d+x))", a.Mul(onePlusIx), xx1.Mul(d.Add(x)), 2},
		{"(a+i*b*x)(1+ix)/((1+x^2)(a+b*x))", a.Add(i.Mul(b).Mul(x)).Mul(onePlusIx), xx1.Mul(a.Add(b.Mul(x))), 2},
	} {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			cf := NewRationalFunc(tc.num, tc.den)
			got, changed, err := cancelCoefficientOverConstantField(cf, "x", field, consts)
			if err != nil {
				t.Fatalf("cancel: %v", err)
			}
			if !changed {
				t.Fatalf("nothing cancelled for %s", tc.name)
			}
			if deg := polyMVDegreeInVar(got.Den, "x"); deg != tc.wantDeg {
				t.Errorf("denominator degree in x = %d, want %d (result %v)", deg, tc.wantDeg, got)
			}
			cross := NewRationalFunc(got.Num.Mul(cf.Den).Sub(got.Den.Mul(cf.Num)), polyOne)
			red, rerr := ReduceRationalFuncModuloField(cross, field)
			if rerr != nil || red == nil || !red.IsZero() {
				t.Fatalf("result %v is not equal to %v in K(x): residual %v err=%v", got, cf, red, rerr)
			}
		})
	}
}

// TestRubiBatch08ImaginaryQuarticOverQuadraticG85c4: the reported row and its family through the
// public API, with i the imaginary unit (not a parameter, as in the RUBI harness). Each must
// return an elementary answer that the complex numeric verifier confirms.
func TestRubiBatch08ImaginaryQuarticOverQuadraticG85c4(t *testing.T) {
	params := []string{"a", "b", "c", "f", "g", "h", "j"}
	for _, expr := range []string{
		"(f+g*x+h*x^2+i*x^3+j*x^4)/(a+b*x+c*x^2)^(5/2)",
		"(f+g*x+h*x^2+i*x^3+j*x^4)/(a+b*x-c*x^2)^(5/2)",
		"(f+g*x+h*x^2+i*x^3+j*x^4)/(a+b*x+c*x^2)^(3/2)",
		"(f+g*x+h*x^2+i*x^3+j*x^4)*sqrt(a+b*x+c*x^2)",
		"(f+i*x+h*x^2+g*x^3+j*x^4)/(a+b*x+c*x^2)^(5/2)",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(expr, "x", params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", expr, got)
			}
			// The pre-fix run never returned; a wall-clock bound would flake under shard load, so
			// termination is asserted by the run itself and slowness only logged.
			if elapsed > 60*time.Second {
				t.Logf("SLOW: %q took %v", expr, elapsed)
			}
			if v := verifyRenderedAnswerNumeric(expr, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", expr, v, got)
			}
		})
	}
}

// TestPolyGCDModuloFieldSpecializationG85c4: the shortcut lives in PolyGCDModuloField. A coprime
// parametric pair returns the constant 1 inside the budget; a pair with a genuine common factor
// modulo i^2+1 still returns that monic gcd; a parameter-free pair is unaffected.
func TestPolyGCDModuloFieldSpecializationG85c4(t *testing.T) {
	field := klwpdImaginaryField(t)
	x, i := NewPolyVar("x"), NewPolyVar("i")
	a, b, c := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c")
	f, g, h, j := NewPolyVar("f"), NewPolyVar("g"), NewPolyVar("h"), NewPolyVar("j")
	x2 := x.Mul(x)
	quad := a.Add(b.Mul(x)).Add(c.Mul(x2))
	quartic := f.Add(g.Mul(x)).Add(h.Mul(x2)).Add(i.Mul(x2).Mul(x)).Add(j.Mul(x2).Mul(x2))
	toPOF := func(p *PolyMV) *PolyOverField { return PolyMVToPolyOverField(p, "x") }

	t.Run("coprime parametric pair is 1", func(t *testing.T) {
		start := time.Now()
		gcd, err := PolyGCDModuloField(toPOF(quartic), toPOF(quad.Mul(quad)), field)
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("gcd: %v", err)
		}
		if gcd.Degree() != 0 {
			t.Fatalf("gcd = %v, want a constant", gcd)
		}
		if elapsed > g85c4CancelBudget {
			t.Fatalf("gcd took %v, want under %v", elapsed, g85c4CancelBudget)
		}
	})
	t.Run("common factor x-i with parameters", func(t *testing.T) {
		xMinusI := x.Sub(i)
		p1 := xMinusI.Mul(x.Sub(a)).Mul(polyOne.Add(i.Mul(b)))
		p2 := polyOne.Add(x2).Mul(x.Sub(c)) // (x-i)(x+i)(x-c)
		gcd, err := PolyGCDModuloField(toPOF(p1), toPOF(p2), field)
		if err != nil {
			t.Fatalf("gcd: %v", err)
		}
		if gcd.Degree() != 1 {
			t.Fatalf("gcd = %v, want degree 1 (x - i)", gcd)
		}
		// gcd(i) = 0 modulo i^2+1: the root is i.
		atI, err := polyOverFieldToRationalFuncMultivariate(gcd)
		if err != nil {
			t.Fatalf("convert: %v", err)
		}
		sub, err := substituteInRational(atI, map[string]*RationalFunc{"x": NewRationalFunc(i, polyOne)})
		if err != nil {
			t.Fatalf("substitute: %v", err)
		}
		red, rerr := ReduceRationalFuncModuloField(sub, field)
		if rerr != nil || red == nil || !red.IsZero() {
			t.Fatalf("gcd %v does not vanish at x = i: %v (err %v)", gcd, red, rerr)
		}
	})
	t.Run("common factor x-a with parameters", func(t *testing.T) {
		p1 := x.Sub(a).Mul(x.Sub(i))
		p2 := x.Sub(a).Mul(x.Add(i)).Mul(x.Sub(b))
		gcd, err := PolyGCDModuloField(toPOF(p1), toPOF(p2), field)
		if err != nil {
			t.Fatalf("gcd: %v", err)
		}
		if gcd.Degree() != 1 {
			t.Fatalf("gcd = %v, want degree 1 (x - a)", gcd)
		}
	})
	t.Run("parameter-free pair unchanged", func(t *testing.T) {
		gcd, err := PolyGCDModuloField(toPOF(polyOne.Add(x2)), toPOF(polyOne.Add(i.Mul(x))), field)
		if err != nil || gcd.Degree() != 1 {
			t.Fatalf("gcd = %v err=%v, want x - i", gcd, err)
		}
	})
}

// The second defect of the batch-08 run (same bead): 1/(x*sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4)) has
// the radicand constant term 2+2*a-2*(1+a) = 0, hidden by presentation. The inverse-x
// quadratic-radical route (tryIntegrateInvVarSqrtSymbolicQuadratic) checked the constant term only
// syntactically and shipped -log(...)/sqrt(0) as a theorem certificate, and the verifier's field
// builder then adjoined y with y^2 = 0 and panicked in the radical-reuse step (inverse of zero),
// killing the whole RUBI test binary.

// TestBuilderSqrtOfZeroIsZeroG85c4: sqrt(0) builds as the field element 0 with no extension.
func TestBuilderSqrtOfZeroIsZeroG85c4(t *testing.T) {
	for _, src := range []string{"sqrt(0)", "sqrt(2+2*a-2*(1+a))", "x*sqrt(2+2*a-2*(1+a)) + 1", "log(1+sqrt(2+2*a-2*(1+a)))"} {
		src := src
		t.Run(src, func(t *testing.T) {
			parsed, errs := parser.Parse(src)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("parse %q: %v", src, errs)
			}
			fb := NewFieldBuilder("x")
			rf, err := fb.BuildNormalized(parsed)
			if err != nil {
				t.Fatalf("build %q: %v", src, err)
			}
			for _, ext := range fb.Field.Extensions {
				if ext != nil && ext.Type == ExtensionAlgebraic {
					t.Fatalf("%q adjoined the algebraic extension %s (minimal polynomial %v); sqrt(0) must be 0", src, ext.Var, ext.MinimalPoly)
				}
			}
			t.Logf("%q -> %v", src, rf)
		})
	}
}

// TestIsExprSyntacticZeroExactG85c4: a coefficient that is zero only after normalization is zero;
// a nonzero one is not.
func TestIsExprSyntacticZeroExactG85c4(t *testing.T) {
	for _, tc := range []struct {
		src  string
		want bool
	}{
		{"0", true},
		{"2+2*a-2*(1+a)", true},
		{"(a+b)^2-a^2-2*a*b-b^2", true},
		{"a", false},
		{"2+2*a-2*(1+b)", false},
		{"a^2-b^2", false},
	} {
		parsed, errs := parser.Parse(tc.src)
		if len(errs) > 0 || parsed == nil {
			t.Fatalf("parse %q: %v", tc.src, errs)
		}
		if got := isExprSyntacticZero(parsed); got != tc.want {
			t.Errorf("isExprSyntacticZero(%q) = %v, want %v", tc.src, got, tc.want)
		}
	}
}

// TestRubiBatch08VanishingConstantQuarticG85c4: the reported row and its family (RUBI 1.2.2.2 with
// the constant term 2+2*a-2*(1+a)) integrate to a numerically verified elementary answer; the
// inverse-x route must decline (its primitive divides by sqrt(C)).
func TestRubiBatch08VanishingConstantQuarticG85c4(t *testing.T) {
	params := []string{"a", "b", "c"}
	for _, expr := range []string{
		"1/(x*sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4))",
		"1/(x^3*sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4))",
		"x/sqrt(2+2*a-2*(1+a)+b*x^2+c*x^4)",
		"1/(x*sqrt(b*x^2+c*x^4))",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(expr, "x", params)
			t.Logf("%v answer=%.300s", time.Since(start).Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", expr, got)
			}
			if strings.Contains(got, "sqrt(2 + 2*a + (-2)*(1 + a))") || strings.Contains(got, "sqrt(0)") {
				t.Fatalf("%q: the answer divides by sqrt(0): %s", expr, got)
			}
			if v := verifyRenderedAnswerNumeric(expr, got, "x"); v != renderedMatch {
				t.Fatalf("%q: numeric verdict %v, want Match\nanswer: %s", expr, v, got)
			}
		})
	}
	// The route sees the quadratic form the F(x^n)/x reduction hands it (u = x^2).
	t.Run("inverse-x route declines on a vanishing constant term", func(t *testing.T) {
		parsed, errs := parser.Parse("1/(x*sqrt(2+2*a-2*(1+a)+b*x+c*x^2))")
		if len(errs) > 0 {
			t.Fatalf("parse: %v", errs)
		}
		if got, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(parsed, "x"); ok {
			t.Fatalf("route accepted a radicand with constant term 0: %s", got)
		}
		control, errs := parser.Parse("1/(x*sqrt(a+b*x+c*x^2))")
		if len(errs) > 0 {
			t.Fatalf("parse: %v", errs)
		}
		if _, ok := tryIntegrateInvVarSqrtSymbolicQuadratic(control, "x"); !ok {
			t.Fatalf("route declined the nonzero-constant control")
		}
	})
}

// The third defect of the batch-08 run (same bead): x^3*(A+B*x^2)/(a+b*x^2+c*x^4)^3 allocated
// 1.6 TB in SplitFactor. Its Rothstein-Trager residue polynomial R(z) is q(z)^2 (the integrand is
// odd, so the residues at +-x0 coincide); the subresultant PRS gcd of R and R' is gamma*q with a
// degree-42 content gamma that Content() cannot remove, the monic normalization turned every
// coefficient into a 50 KB fraction and the quotient R/gcd into a quadratic with 491 KB of
// coefficients. Yun's gcd now takes Brown's modular gcd first on parametric inputs
// (squarefreeGCDAndQuotients), behind the exact coprimality certificate.

// TestRubiBatch08OddQuarticResiduesG85c4: the row and its family return elementary answers in
// bounded time (the pre-fix run never returned); the answers are confirmed by the complex numeric
// verifier where it can evaluate them.
func TestRubiBatch08OddQuarticResiduesG85c4(t *testing.T) {
	params := []string{"A", "B", "a", "b", "c"}
	for _, expr := range []string{
		"x^3*(A+B*x^2)/(a+b*x^2+c*x^4)^3",
		"x*(A+B*x^2)/(a+b*x^2+c*x^4)^3",
		"x^5*(A+B*x^2)/(a+b*x^2+c*x^4)^3",
		"x^3*(A+B*x^2)/(a+b*x^2+c*x^4)^2",
	} {
		expr := expr
		t.Run(expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(expr, "x", params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.300s", elapsed.Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", expr, err)
			}
			if isNonElementaryOutputString(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q, want an elementary antiderivative", expr, got)
			}
			if elapsed > 60*time.Second {
				t.Logf("SLOW: %q took %v", expr, elapsed)
			}
			switch v := verifyRenderedAnswerNumeric(expr, got, "x"); v {
			case renderedMatch:
			case renderedMismatch:
				t.Fatalf("%q: numeric verdict Mismatch\nanswer: %s", expr, got)
			default:
				t.Logf("%q: numeric verifier %v (root sums over parametric residues are not always evaluable)", expr, v)
			}
		})
	}
}

// TestSquarefreeParametricPerfectSquareG85c4: Yun's algorithm on a parametric perfect square
// returns the small primitive layer, not an associate with an unremovable content.
func TestSquarefreeParametricPerfectSquareG85c4(t *testing.T) {
	z, a, b, c := NewPolyVar("z"), NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c")
	// q = (b^2-4ac) z^2 + (a+b) z + c, a primitive quadratic over Q[a,b,c].
	disc := b.Mul(b).Sub(NewPolyConst(big.NewRat(4, 1)).Mul(a).Mul(c))
	q := disc.Mul(z).Mul(z).Add(a.Add(b).Mul(z)).Add(c)
	content := a.Mul(a).Mul(c).Mul(disc) // a nontrivial content on the input
	A := PolyMVToPolyOverField(content.Mul(q).Mul(q), "z")
	start := time.Now()
	layers, err := Squarefree(A)
	if err != nil {
		t.Fatalf("Squarefree: %v", err)
	}
	if time.Since(start) > g85c4CancelBudget {
		t.Fatalf("Squarefree took %v", time.Since(start))
	}
	if len(layers) != 3 || layers[1].Degree() != 0 || layers[2].Degree() != 2 {
		t.Fatalf("layers = %v, want [c, 1, quadratic]", layers)
	}
	if n := len(layers[2].String()); n > 2000 {
		t.Fatalf("the quadratic layer carries %d characters of coefficients: %.300s", n, layers[2].String())
	}
	// Exactness: c * A_1 * A_2^2 == A.
	prod := layers[0].Mul(layers[1]).Mul(layers[2].Mul(layers[2]))
	diff, err := polyOverFieldToRationalFuncMultivariate(prod.Sub(A))
	if err != nil || !diff.Simplify().IsZero() {
		t.Fatalf("layers do not multiply back to A: residual %v err=%v", diff, err)
	}
}

// The fourth group of the batch-08 run (same bead): RUBI 1.2.2.4 rows with a quadratic radical in
// x^2 against a quartic in x^2 over Q(a,b,c,d,e) never returned. Two parametric-swell sites were
// given structural budgets (CLAUDE.md section 7 overrides, documented at each): the extended Euclid
// of the pole-root logarithms (polyXGCDWeightBudgeted) and the exact-remainder completion of the
// conic log part (completeLogPartWithExactRemainder, algebraic package). A decline there is "not
// handled"; the rows then either answer through another route or return Undecided in bounded time.
func TestRubiBatch08QuarticQuadraticRadicalFamilyTerminatesG85c4(t *testing.T) {
	if testing.Short() {
		t.Skip("minutes of parametric integration")
	}
	params := []string{"a", "b", "c", "d", "e"}
	for _, tc := range []struct {
		expr       string
		wantAnswer bool // an elementary answer is expected; false allows Undecided
	}{
		// One row of each kind keeps the test near a minute; the whole family is screened by the
		// batch-08 RUBI run (bead notes).
		{"x^7/((d+e*x^2)*(a+b*x^2+c*x^4)^(3/2))", true},
		{"x^8/((a+b*x^2+c*x^4)*sqrt(d+e*x^2))", false},
	} {
		tc := tc
		t.Run(tc.expr, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(tc.expr, "x", params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%.200s", elapsed.Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", tc.expr, err)
			}
			if strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed nothing", tc.expr)
			}
			if tc.wantAnswer {
				if isNonElementaryOutputString(got) {
					t.Fatalf("%q printed %q, want an elementary antiderivative", tc.expr, got)
				}
				if v := verifyRenderedAnswerNumeric(tc.expr, got, "x"); v == renderedMismatch {
					t.Fatalf("%q: numeric verdict Mismatch\nanswer: %s", tc.expr, got)
				}
			} else if strings.Contains(got, "Non-elementary") {
				t.Fatalf("%q: a budget decline must not become a non-elementary verdict: %s", tc.expr, got)
			}
		})
	}
}

// TestPolyXGCDWeightBudgetedG85c4: the budgeted extended Euclid agrees with PolyXGCD on small
// inputs and declines with the budget error on a parametric pair whose cofactors exceed the cap.
func TestPolyXGCDWeightBudgetedG85c4(t *testing.T) {
	x, a, b := NewPolyVar("x"), NewPolyVar("a"), NewPolyVar("b")
	p := PolyMVToPolyOverField(x.Mul(x).Add(a.Mul(x)).Add(b), "x")
	q := PolyMVToPolyOverField(x.Add(a), "x")
	g1, s1, t1, err := polyXGCDWeightBudgeted(p, q, 100000)
	if err != nil {
		t.Fatalf("budgeted xgcd: %v", err)
	}
	g2, s2, t2, err := PolyXGCD(p, q)
	if err != nil {
		t.Fatalf("xgcd: %v", err)
	}
	for _, pair := range [][2]*PolyOverField{{g1, g2}, {s1, s2}, {t1, t2}} {
		d, derr := polyOverFieldToRationalFuncMultivariate(pair[0].Sub(pair[1]))
		if derr != nil || !d.Simplify().IsZero() {
			t.Fatalf("budgeted and plain xgcd differ: %v vs %v", pair[0], pair[1])
		}
	}
	// A cap of 1 cannot hold the inputs themselves: the budget error, not a wrong answer.
	if _, _, _, err := polyXGCDWeightBudgeted(p, q, 1); !errors.Is(err, errPolynomialCoefficientWorkBudget) {
		t.Fatalf("expected the budget error, got %v", err)
	}
}

// TestInverseTrigConstantArgumentG85c4: once sqrt(0) builds as 0, an inverse trigonometric call
// whose argument squares to 1 identically must become a constant extension (as arcsin(1) always
// did through the then-meaningless y^2 = 0 division), not an error: arcsin(1)*x integrates as on
// main. The shard gate found the first version of the guard turning it into an error.
func TestInverseTrigConstantArgumentG85c4(t *testing.T) {
	for _, tc := range []struct{ expr, wantSub string }{
		{"arcsin(1)*x", "arcsin(1)"},
		{"x*arccos(1)", "arccos(1)"},
		{"arcsec(1)+x", "arcsec(1)"},
	} {
		got, err := IntegrateString(tc.expr, "x")
		if err != nil {
			t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
		}
		if !strings.Contains(got, tc.wantSub) || isNonElementaryOutputString(got) {
			t.Fatalf("IntegrateString(%q) = %q, want the constant %s kept in an elementary answer", tc.expr, got, tc.wantSub)
		}
	}
	// The degenerate component itself: the builder returns the constant extension, no panic.
	parsed, errs := parser.Parse("arcsin(sqrt(1+b*x^2-b*x^2))")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	fb := NewFieldBuilder("x")
	if _, err := fb.BuildNormalized(parsed); err != nil {
		t.Fatalf("build: %v", err)
	}
}
