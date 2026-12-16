package polynomial

// Ferratica-as7d: int(1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2)), x) (RUBI 1.1.2.5
// line 114, "Unintegrable") hung in the general-index Trager App. A.1 route. Two defects:
//
//   - isotypicNormalForm conjugated by generators the denominator no longer involved,
//     multiplying numerator and denominator by the denominator itself each time, so the
//     coefficient 1/(R1^2*R2*R3) arrived carrying den^3 in both parts; and
//   - radicalAlgebraNormalForm inverted the reduced denominator by fraction-free Bareiss
//     elimination on the prod(n_i)-dimensional multiplication matrix over Q(params)(x). For a
//     monomial denominator that matrix is a generalized permutation matrix whose k x k minors are
//     products of k entries: the 8 x 8 solve over Q(a,...,f)(x) never returned.
//
// The tests check each normal form EXACTLY (sum_e g_e*y^e times the raw denominator, reduced
// modulo every y_i^{n_i} = R_i, equals the raw numerator), pin the size of the coefficient
// (a deterministic stand-in for the cost, see memory "degree budgets don't bound work"), and
// check that the whole RUBI 1.1.2.5 radical-product family terminates.

import (
	"math/big"
	"strings"
	"testing"
	"time"
)

var radicalProductParams = []string{"a", "b", "c", "d", "e", "f"}

// radicalGensForTest returns the tower's generators via the general route's own gate.
func radicalGensForTest(t *testing.T, field *DifferentialField) []radicalCompositumGenerator {
	t.Helper()
	gens, _, ok := radicalCompositumApplicableGens(field)
	if !ok {
		t.Fatalf("tower is not a radical compositum the general route accepts")
	}
	return gens
}

// requireNormalFormReproduces checks (sum_e g_e*y^e)*den == num in A = F[y]/(y_i^{n_i}-R_i).
func requireNormalFormReproduces(t *testing.T, gcoef map[int]*RationalFunc, gens []radicalCompositumGenerator, num, den *PolyMV) {
	t.Helper()
	moduli := make([]int, len(gens))
	for i, g := range gens {
		moduli[i] = g.N
	}
	sum := rationalZero
	for idx, c := range gcoef {
		if c == nil || c.IsZero() {
			continue
		}
		e := expOfIndexRadical(idx, moduli)
		mono := polyOne
		for i, g := range gens {
			for p := 0; p < e[i]; p++ {
				mono = mono.Mul(NewPolyVar(g.Var))
			}
		}
		sum = sum.Add(c.Mul(NewRationalFunc(mono, polyOne)))
	}
	diff := sum.Mul(NewRationalFunc(den, polyOne)).Sub(NewRationalFunc(num, polyOne))
	var err error
	for _, g := range gens {
		diff, err = reduceGeneratorInRationalFuncGeneral(diff, g.Var, g.N, g.R)
		if err != nil {
			t.Fatalf("reducing the check modulo %s^%d: %v", g.Var, g.N, err)
		}
	}
	if d := diff.Simplify(); d == nil || !d.IsZero() {
		t.Fatalf("normal form does not reproduce the integrand: residual %s", diff.String())
	}
}

// requireCoefficientDenDegreeAtMost pins that no spurious common factor survives in g_e.
func requireCoefficientDenDegreeAtMost(t *testing.T, g *RationalFunc, maxDeg int) {
	t.Helper()
	den, err := PolyMVToPolyOverFieldSafe(g.Den, "x")
	if err != nil {
		t.Fatalf("coefficient denominator is not a polynomial in x: %v", err)
	}
	if den.Degree() > maxDeg {
		t.Fatalf("coefficient denominator has x-degree %d > %d: a spurious common factor survived (%d chars)",
			den.Degree(), maxDeg, len(g.Den.String()))
	}
}

func integrandNumDen(t *testing.T, expr string, params []string) (*PolyMV, *PolyMV, *DifferentialField) {
	t.Helper()
	fNum, fDen, field := buildIsotypicTestTower(t, expr, params)
	rf, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		t.Fatalf("integrand conversion: %v", err)
	}
	return rf.Num, rf.Den, field
}

// TestIsotypicNormalForm_NoSpuriousFactorFromAbsentGenerators: the denominator is rational after
// the first conjugation, so the remaining generators must be skipped, not conjugated.
func TestIsotypicNormalForm_NoSpuriousFactorFromAbsentGenerators(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		mask   uint
		maxDeg int // x-degree of the exact coefficient's denominator
	}{
		// 1/(y1^3*y2*y3) = y1*y2*y3/(R1^2*R2*R3): degree 2+2+2+2.
		{"1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))", radicalProductParams, 7, 8},
		// Four square roots, y4^2 = x: y1*y2*y3*y4/(R1^2*R2*R3*x).
		{"1/((a+b*x)^(3/2)*sqrt(c+d*x)*sqrt(e+f*x)*sqrt(x))", radicalProductParams, 15, 5},
		// Two square roots, higher power: y1*y2/(R1^3*R2).
		{"1/((a+b*x^2)^(5/2)*sqrt(c+d*x^2))", []string{"a", "b", "c", "d"}, 3, 8},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := integrandNumDen(t, tc.expr, tc.params)
			gens, _, ok := sqrtCompositumApplicableGens(field)
			if !ok {
				t.Fatalf("expected an all-square-root compositum")
			}
			iso := sqrtCompositumWithTimeout(t, 60*time.Second, func() map[uint]*RationalFunc {
				m, err := isotypicNormalForm(num, den, gens)
				if err != nil {
					t.Errorf("isotypicNormalForm: %v", err)
				}
				return m
			})
			if len(iso) != 1 || iso[tc.mask] == nil {
				t.Fatalf("expected exactly the component 0x%x, got %v", tc.mask, iso)
			}
			requireCoefficientDenDegreeAtMost(t, iso[tc.mask], tc.maxDeg)
			general := make(map[int]*RationalFunc, len(iso))
			for m, c := range iso {
				general[int(m)] = c
			}
			requireNormalFormReproduces(t, general, radicalGensForTest(t, field), num, den)
		})
	}
}

// TestRadicalAlgebraNormalForm_ParametricProductsTerminate: the general route's own normal form
// on the as7d tower (all square roots: conjugation) and on mixed-index towers with monomial
// denominators (closed-form inverse), each checked exactly.
func TestRadicalAlgebraNormalForm_ParametricProductsTerminate(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
		maxDeg int
	}{
		{"1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))", radicalProductParams, 8},
		{"(a+b*x^2)^(3/2)/(sqrt(c+d*x^2)*sqrt(e+f*x^2))", radicalProductParams, 4},
		// Mixed index, monomial denominator y1^2*y2 with y1^3 = R1, y2^2 = R2: y1*y2/(R1*R2).
		{"1/((a+b*x)^(2/3)*sqrt(c+d*x))", []string{"a", "b", "c", "d"}, 2},
		// Cube root, fourth root and square root: dimension 24, monomial denominator.
		{"1/((a+b*x)^(1/3)*(c+d*x)^(3/4)*sqrt(e+f*x))", radicalProductParams, 3},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := integrandNumDen(t, tc.expr, tc.params)
			gens := radicalGensForTest(t, field)
			gcoef := sqrtCompositumWithTimeout(t, 60*time.Second, func() map[int]*RationalFunc {
				m, err := radicalAlgebraNormalForm(num, den, gens)
				if err != nil {
					t.Errorf("radicalAlgebraNormalForm: %v", err)
				}
				return m
			})
			nonzero := 0
			for _, c := range gcoef {
				if c != nil && !c.IsZero() {
					nonzero++
					requireCoefficientDenDegreeAtMost(t, c, tc.maxDeg)
				}
			}
			if nonzero != 1 {
				t.Fatalf("a product of radical powers has exactly one monomial term, got %d", nonzero)
			}
			requireNormalFormReproduces(t, gcoef, gens, num, den)
		})
	}
}

// TestRadicalAlgebraMonomialInverse_MatchesLinearSolve: the closed-form inverse of a single-term
// element equals the Bareiss solution of M*c = e_0 (small numeric tower, where the solve is cheap).
func TestRadicalAlgebraMonomialInverse_MatchesLinearSolve(t *testing.T) {
	R1 := NewRationalFunc(NewPolyVar("x").Add(NewPolyConst(big.NewRat(2, 1))), polyOne)
	R2 := NewRationalFunc(NewPolyVar("x").Mul(NewPolyVar("x")).Add(NewPolyConst(big.NewRat(3, 1))), polyOne)
	gens := []radicalCompositumGenerator{{Var: "y1", N: 3, R: R1}, {Var: "y2", N: 2, R: R2}}
	moduli := []int{3, 2}
	total := 6
	for fIdx := 1; fIdx < total; fIdx++ {
		c := NewRationalFunc(NewPolyVar("x").Add(NewPolyConst(big.NewRat(5, 1))), polyOne)
		Dcoef := map[int]*RationalFunc{fIdx: c}
		closed, ok := radicalAlgebraMonomialInverse(Dcoef, gens, moduli, total)
		if !ok {
			t.Fatalf("index %d: closed-form inverse declined a single-term element", fIdx)
		}
		M := NewRFMatrix(total, total+1)
		for col := 0; col < total; col++ {
			e := expOfIndexRadical(col, moduli)
			f := expOfIndexRadical(fIdx, moduli)
			r := make([]int, len(moduli))
			factor := rationalOne
			for i, n := range moduli {
				s := e[i] + f[i]
				if s >= n {
					s -= n
					factor = factor.Mul(gens[i].R)
				}
				r[i] = s
			}
			row := indexOfExpRadical(r, moduli)
			M.Set(row, col, M.Get(row, col).Add(c.Mul(factor)))
		}
		M.Set(0, total, rationalOne)
		solved, err := SolveLinearSystemAugmentedBareiss(M)
		if err != nil {
			t.Fatalf("index %d: Bareiss: %v", fIdx, err)
		}
		for i := 0; i < total; i++ {
			if d := closed[i].Sub(solved[i]).Simplify(); d == nil || !d.IsZero() {
				t.Fatalf("index %d, component %d: closed form %s != solve %s", fIdx, i, closed[i].String(), solved[i].String())
			}
		}
	}
	if _, ok := radicalAlgebraMonomialInverse(map[int]*RationalFunc{1: rationalOne, 2: rationalOne}, gens, moduli, total); ok {
		t.Fatalf("a two-term element must be left to the linear solve")
	}
}

// TestRadicalCompositum_As7dFamilyTerminates: the RUBI 1.1.2.5 radical-product family around
// line 114, end to end. RUBI returns Unintegrable for every one; each is a genus-2 hyperelliptic
// integral with generic parameters, so an elementary answer would be wrong.
func TestRadicalCompositum_As7dFamilyTerminates(t *testing.T) {
	family := []string{
		"1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))",
		"(a+b*x^2)^(3/2)/(sqrt(c+d*x^2)*sqrt(e+f*x^2))",
		"sqrt(c+d*x^2)/((a+b*x^2)^(3/2)*(e+f*x^2)^(3/2))",
		"(a+b*x^2)^(3/2)*sqrt(c+d*x^2)/sqrt(e+f*x^2)",
		"(a+b*x^2)^(3/2)*sqrt(c+d*x^2)/(e+f*x^2)^(3/2)",
	}
	for _, expr := range family {
		t.Run(expr, func(t *testing.T) {
			type outcome struct {
				res string
				err error
			}
			out := sqrtCompositumWithTimeout(t, 180*time.Second, func() outcome {
				r, e := IntegrateStringWithParams(expr, "x", radicalProductParams)
				return outcome{r, e}
			})
			// RUBI batch 20 (Ferratica-khymv): the even three-quadratic-radical integrands are genus 1 in u = x^2 and now get a
			// certified Legendre elliptic answer; that satisfies the pin as a non-elementary verdict does
			// (special_answer_pin_helpers_test.go). An elementary or uncertified answer still fails.
			if out.err == nil && out.res != "" && !strings.Contains(out.res, "Non-elementary") && !specialAnswerCertifies(expr, out.res) {
				t.Fatalf("expected no elementary answer for a generic genus-2 integral, got %q", out.res)
			}
		})
	}
}

// TestRadicalCompositum_As7dGeneralRouteTerminates calls the route that hung directly.
func TestRadicalCompositum_As7dGeneralRouteTerminates(t *testing.T) {
	fNum, fDen, field := buildIsotypicTestTower(t, "1/((a+b*x^2)^(3/2)*sqrt(c+d*x^2)*sqrt(e+f*x^2))", radicalProductParams)
	type outcome struct {
		res     *IntegrationResult
		handled bool
	}
	out := sqrtCompositumWithTimeout(t, 120*time.Second, func() outcome {
		r, h, _ := integrateRadicalCompositumByIsotypicComponents(fNum, fDen, field, NoOpTracer{})
		return outcome{r, h}
	})
	if out.handled && out.res != nil && out.res.IsElementary {
		t.Fatalf("a generic genus-2 integral must not be reported elementary")
	}
}

// TestRadicalNormalForm_GeneratorNormsForSumDenominators (Ferratica-vz4t): mixed-index
// towers whose denominator is a SUM of radicals used to reach the prod(n_i)-dimensional Bareiss
// solve; the parametric one never returned. Each is now rationalized generator by generator
// (Trager App. A.1 automorphism y -> zeta*y, zeta adjoined modulo Phi_n) and checked exactly.
func TestRadicalNormalForm_GeneratorNormsForSumDenominators(t *testing.T) {
	cases := []struct {
		expr   string
		params []string
	}{
		{"1/(((a+b*x)^(1/3)+sqrt(c+d*x))*sqrt(e+f*x))", radicalProductParams},
		{"1/(x^(1/3)+sqrt(1+x))", nil},
		{"(1+x)^(1/4)/(x^(1/3)+(1+x)^(1/4))", nil},
		{"x/(1+x^(1/3)+sqrt(x+2))", nil},
		{"1/((a+b*x)^(2/3)+(c+d*x)^(1/3))", []string{"a", "b", "c", "d"}},
	}
	for _, tc := range cases {
		t.Run(tc.expr, func(t *testing.T) {
			num, den, field := integrandNumDen(t, tc.expr, tc.params)
			gens := radicalGensForTest(t, field)
			if allRadicalIndicesAreTwo(func() []int {
				m := make([]int, len(gens))
				for i, g := range gens {
					m[i] = g.N
				}
				return m
			}()) {
				t.Fatalf("expected a mixed-index tower")
			}
			gcoef := sqrtCompositumWithTimeout(t, 60*time.Second, func() map[int]*RationalFunc {
				m, err := radicalAlgebraNormalForm(num, den, gens)
				if err != nil {
					t.Errorf("radicalAlgebraNormalForm: %v", err)
				}
				return m
			})
			if len(gcoef) == 0 {
				t.Fatalf("empty normal form")
			}
			for _, c := range gcoef {
				if c != nil && (polyHasVariable(c.Num, radicalZetaVar) || polyHasVariable(c.Den, radicalZetaVar)) {
					t.Fatalf("zeta leaked into a coefficient: %s", c.String())
				}
			}
			requireNormalFormReproduces(t, gcoef, gens, num, den)
		})
	}
}
