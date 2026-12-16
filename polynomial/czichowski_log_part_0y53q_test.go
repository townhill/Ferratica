package polynomial

import (
	"errors"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
)

// Ferratica-0y53q.4 (review finding R2). With BL_RESIDUE_BACKEND=czichowski, ResidueReduce
// used the squarefree Gröbner eliminant as the residue polynomial but kept the PRS pairing, which
// selects the subresultant by multiplicity; every multiplicity was 1, so every residue got a
// degree-1 argument and the answer came back with elementary = true:
//
//	x/(x^4+3)         -> Σ_{z^2+1/48} z·log(x)         (correct: log argument x^2 + 12z)
//	Ex 2.4.1 / 2.6.1  -> Σ z·log(-5zx-1)               (correct: x^3 + 2zx^2 - 3x - 4z)
//	x^3/(x^4+x^2+1)   -> Σ z·log(x)
//
// Bronstein §2.6 (Thm 2.6.1, p.53; IntRationalLogPart and Example 2.6.1, p.54) takes the log
// argument S_i = pp_x(P_{i+1}) from the reduced Gröbner basis itself. Every case below checks the
// result three ways: the production exact verifier, an independent complex-numeric evaluation of
// Σ_{q(α)=0} α·S'(α,x)/S(α,x) against A/D, and (where the book gives it) the exact S_i.

func czTestPOF(t *testing.T, s, v string) *PolyOverField {
	t.Helper()
	return mustBuildPolyOverFieldForTest(t, s, v)
}

func czTestRat(t *testing.T, r *RationalFunc) *big.Rat {
	t.Helper()
	v, ok := rationalFuncAsRat(r.Simplify())
	if !ok {
		t.Fatalf("coefficient %s is not rational", r)
	}
	return v
}

func czTestEvalQ(t *testing.T, p *PolyOverField, x complex128) complex128 {
	t.Helper()
	var out complex128
	for j := 0; j <= p.Degree(); j++ {
		c := polyOverFieldCoeffAt(p, j)
		if c.IsZero() {
			continue
		}
		f, _ := czTestRat(t, c).Float64()
		out += complex(f, 0) * cmplx.Pow(x, complex(float64(j), 0))
	}
	return out
}

// czTestEvalArg evaluates S(α, x) and dS/dx(α, x) where S has coefficients polynomial in zVar.
func czTestEvalArg(t *testing.T, s *PolyOverField, zVar string, alpha, x complex128) (complex128, complex128) {
	t.Helper()
	var val, der complex128
	for j := 0; j <= s.Degree(); j++ {
		c := polyOverFieldCoeffAt(s, j)
		if c.IsZero() {
			continue
		}
		cz, err := rationalFuncToZPoly(c, zVar)
		if err != nil {
			t.Fatalf("coefficient %s of %s: %v", c, s, err)
		}
		cv := czTestEvalQ(t, cz, alpha)
		val += cv * cmplx.Pow(x, complex(float64(j), 0))
		if j > 0 {
			der += cv * complex(float64(j), 0) * cmplx.Pow(x, complex(float64(j-1), 0))
		}
	}
	return val, der
}

// czTestRoots returns the complex roots of a squarefree polynomial with rational coefficients
// by Durand-Kerner iteration (independent of all package arithmetic).
func czTestRoots(t *testing.T, q *PolyOverField) []complex128 {
	t.Helper()
	n := q.Degree()
	coeffs := make([]complex128, n+1)
	lc, _ := czTestRat(t, q.LeadingCoeff()).Float64()
	for j := 0; j <= n; j++ {
		c := polyOverFieldCoeffAt(q, j)
		if c.IsZero() {
			continue
		}
		f, _ := czTestRat(t, c).Float64()
		coeffs[j] = complex(f/lc, 0)
	}
	eval := func(z complex128) complex128 {
		var v complex128
		for j := n; j >= 0; j-- {
			v = v*z + coeffs[j]
		}
		return v
	}
	roots := make([]complex128, n)
	for i := range roots {
		roots[i] = cmplx.Pow(complex(0.4, 0.9), complex(float64(i), 0))
	}
	for iter := 0; iter < 2000; iter++ {
		for i := range roots {
			den := complex(1, 0)
			for j := range roots {
				if j != i {
					den *= roots[i] - roots[j]
				}
			}
			roots[i] -= eval(roots[i]) / den
		}
	}
	for _, r := range roots {
		if cmplx.Abs(eval(r)) > 1e-9 {
			t.Fatalf("root iteration did not converge for %s", q)
		}
	}
	return roots
}

// czTestCheckNumerically checks Σ_parts Σ_{q(α)=0} α·S'(α,x)/S(α,x) == A(x)/D(x) at several
// complex points, for D = d/dx over Q.
func czTestCheckNumerically(t *testing.T, num, den *PolyOverField, parts []LogPart) {
	t.Helper()
	for _, x := range []complex128{complex(0.37, 0.81), complex(-1.3, 0.23), complex(2.1, -0.7), complex(-0.45, -1.62)} {
		var sum complex128
		for _, lp := range parts {
			if lp.CoeffPoly.Degree() < 1 {
				t.Fatalf("log part with constant residue polynomial %s", lp.CoeffPoly)
			}
			for _, alpha := range czTestRoots(t, lp.CoeffPoly) {
				s, ds := czTestEvalArg(t, lp.ArgPoly, lp.CoeffPoly.Var, alpha, x)
				sum += alpha * ds / s
			}
		}
		want := czTestEvalQ(t, num, x) / czTestEvalQ(t, den, x)
		if cmplx.Abs(sum-want) > 1e-8*math.Max(1, cmplx.Abs(want)) {
			t.Fatalf("at x=%v: Σ α S'/S = %v, want A/D = %v (parts %v)", x, sum, want, describeLogParts(parts))
		}
	}
}

func describeLogParts(parts []LogPart) string {
	var b strings.Builder
	for i, lp := range parts {
		if i > 0 {
			b.WriteString("; ")
		}
		b.WriteString("Σ_{" + lp.CoeffPoly.String() + "} z·log(" + lp.ArgPoly.String() + ")")
	}
	return b.String()
}

func czTestResidueReduce(t *testing.T, num, den *PolyOverField, D *DiffOperator) []LogPart {
	t.Helper()
	t.Setenv("BL_RESIDUE_BACKEND", "czichowski")
	parts, elementary, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("Czichowski ResidueReduce(%s / %s): %v", num, den, err)
	}
	if !elementary {
		t.Fatalf("Czichowski ResidueReduce(%s / %s): elementary = false", num, den)
	}
	if len(parts) == 0 {
		t.Fatalf("Czichowski ResidueReduce(%s / %s): no log parts", num, den)
	}
	return parts
}

func TestCzichowskiBackend_RationalLogPartsAreCorrect_0y53q4(t *testing.T) {
	cases := []struct{ name, num, den string }{
		{"review x/(x^4+3)", "x", "x^4+3"},
		{"Bronstein Ex 2.4.1 / 2.6.1", "x^4-3*x^2+6", "x^6-5*x^4+5*x^2+4"},
		{"review x^3/(x^4+x^2+1)", "x^3", "x^4+x^2+1"},
		{"1/(x^2+1)", "1", "x^2+1"},
		{"cubic residue polynomial 1/(x^3+x+1)", "1", "x^3+x+1"},
		{"quartic residue polynomial 1/(x^4+1)", "1", "x^4+1"},
		{"quadratic residue, quadratic argument 2x/(x^4+1)", "2*x", "x^4+1"},
		{"quadratic residue, quadratic argument x^3/(x^4+3x^2+1)", "x^3", "x^4+3*x^2+1"},
		{"three basis elements 1/(x^3+x)", "1", "x^3+x"},
		{"rational residues 1/(x^3-x)", "1", "x^3-x"},
		{"Bronstein Ex 2.5.2 log part 12/(x^2-x-2)", "12", "x^2-x-2"},
		{"non-monic denominator 1/(3x^2+2)", "1", "3*x^2+2"},
		{"mixed degrees (x^2+2)/((x^2+1)(x^2-3)(x+5))", "x^2+2", "(x^2+1)*(x^2-3)*(x+5)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			num := czTestPOF(t, tc.num, "x")
			den := czTestPOF(t, tc.den, "x")
			D := CreateBaseDiffOperator("x")
			parts := czTestResidueReduce(t, num, den, D)

			zVar := parts[0].CoeffPoly.Var
			if err := verifyResidueLogParts(num, den, D, zVar, parts, nil); err != nil {
				t.Fatalf("exact verification failed: %v (%s)", err, describeLogParts(parts))
			}
			czTestCheckNumerically(t, num, den, parts)
			t.Logf("%s / %s: %s", tc.num, tc.den, describeLogParts(parts))

			// Every root of the denominator is the root of exactly one log argument: the old
			// backend's degree-1 arguments failed this count (Σ deg q · deg S < deg D).
			count := 0
			for _, lp := range parts {
				count += lp.CoeffPoly.Degree() * lp.ArgPoly.Degree()
			}
			if count != den.Degree() {
				t.Fatalf("Σ deg q·deg S = %d, want deg D = %d (%s)", count, den.Degree(), describeLogParts(parts))
			}

			// The default backend must agree numerically too.
			t.Setenv("BL_RESIDUE_BACKEND", "")
			defParts, defElem, err := ResidueReduce(num, den, D)
			if err != nil || !defElem {
				t.Fatalf("default backend: elementary=%v err=%v", defElem, err)
			}
			czTestCheckNumerically(t, num, den, defParts)
		})
	}
}

// Example 2.6.1 (p.54): B = {4t^2+1, x^3+2tx^2-3x-4t}, Q_1 = 4t^2+1, S_1 = P_2.
func TestCzichowskiBackend_BronsteinExample261ExactBasis_0y53q4(t *testing.T) {
	num := czTestPOF(t, "x^4-3*x^2+6", "x")
	den := czTestPOF(t, "x^6-5*x^4+5*x^2+4", "x")
	D := CreateBaseDiffOperator("x")
	Dd, err := D.DerivPolyOverField(den)
	if err != nil {
		t.Fatal(err)
	}
	zc := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t"), polyOne))
	poly := num.Sub(zc.Mul(Dd))

	eliminant, terms, err := czichowskiLogTerms(den, poly, "x", "t")
	if err != nil {
		t.Fatalf("czichowskiLogTerms: %v", err)
	}
	wantQ := czTestPOF(t, "t^2+1/4", "t")
	if !eliminant.Sub(wantQ).IsZero() {
		t.Fatalf("eliminant P_1 = %s, want %s", eliminant, wantQ)
	}
	if len(terms) != 1 {
		t.Fatalf("got %d terms, want 1", len(terms))
	}
	if !terms[0].Q.Sub(wantQ).IsZero() {
		t.Fatalf("Q_1 = %s, want %s", terms[0].Q, wantQ)
	}
	// S_1 = x^3 + 2t x^2 - 3x - 4t.
	two := NewRationalFunc(NewPolyVar("t").Mul(NewPolyConst(big.NewRat(2, 1))), polyOne)
	minusFour := NewRationalFunc(NewPolyVar("t").Mul(NewPolyConst(big.NewRat(-4, 1))), polyOne)
	wantS := NewPolyOverFieldMonomial("x", rationalOne, 3).
		Add(NewPolyOverFieldMonomial("x", two, 2)).
		Add(NewPolyOverFieldMonomial("x", NewRationalConst(big.NewRat(-3, 1)), 1)).
		Add(NewPolyOverFieldConst(minusFour))
	if !terms[0].S.Sub(wantS).IsZero() {
		t.Fatalf("S_1 = %s, want %s", terms[0].S, wantS)
	}
}

// Parametric constant field: x/(x^4+a) and 1/(x^2+a), K = Q(a).
func TestCzichowskiBackend_ParametricConstantField_0y53q4(t *testing.T) {
	for _, tc := range []struct{ num, den string }{
		{"x", "x^4+a"},
		{"1", "x^2+a"},
		{"1", "x^3-a*x"},
	} {
		num := czTestPOF(t, tc.num, "x")
		den := czTestPOF(t, tc.den, "x")
		D := CreateBaseDiffOperator("x")
		D.ConstantVars = map[string]bool{"a": true}
		parts := czTestResidueReduce(t, num, den, D)
		if err := verifyResidueLogParts(num, den, D, parts[0].CoeffPoly.Var, parts, nil); err != nil {
			t.Fatalf("%s/%s: exact verification failed: %v (%s)", tc.num, tc.den, err, describeLogParts(parts))
		}
	}
}

// Monomial extensions: the Czichowski backend returns a log part only when every residue is a
// constant and the exact check passes; a non-constant residue is a decline, never a verdict.
func TestCzichowskiBackend_MonomialExtensions_0y53q4(t *testing.T) {
	xOver := NewRationalFunc(polyOne, NewPolyVar("x"))

	// t = log x, f = (1/x)/t = Dt/t: log part log(t).
	Dlog := CreateBaseDiffOperator("x")
	Dlog.VarDeriv["t"] = xOver
	num := NewPolyOverFieldConst(xOver)
	den := NewPolyOverFieldVar("t")
	parts := czTestResidueReduce(t, num, den, Dlog)
	if err := verifyResidueLogParts(num, den, Dlog, parts[0].CoeffPoly.Var, parts, nil); err != nil {
		t.Fatalf("log tower: %v", err)
	}

	// t = exp x, f = 1/(t+1): residue -1, log part -log(t+1), f - D(L) = 1 lies in k[t].
	Dexp := CreateBaseDiffOperator("x")
	Dexp.VarDeriv["t"] = NewRationalFunc(NewPolyVar("t"), polyOne)
	num = NewPolyOverFieldConst(rationalOne)
	den = czTestPOF(t, "t+1", "t")
	parts = czTestResidueReduce(t, num, den, Dexp)
	if err := verifyResidueLogParts(num, den, Dexp, parts[0].CoeffPoly.Var, parts, nil); err != nil {
		t.Fatalf("exp tower: %v", err)
	}

	// t = log x, f = 1/t: residue z = x is not a constant (∫ 1/log x = li(x)).
	t.Setenv("BL_RESIDUE_BACKEND", "czichowski")
	num = NewPolyOverFieldConst(rationalOne)
	den = NewPolyOverFieldVar("t")
	_, elementary, err := ResidueReduce(num, den, Dlog)
	if err == nil || !errors.Is(err, errCzichowskiDeclined) {
		t.Fatalf("1/log x: Czichowski backend returned elementary=%v err=%v, want a decline", elementary, err)
	}
	t.Setenv("BL_RESIDUE_BACKEND", "")
	if _, defElem, defErr := ResidueReduce(num, den, Dlog); defErr != nil || defElem {
		t.Fatalf("1/log x: default backend elementary=%v err=%v, want non-elementary", defElem, defErr)
	}
}

// The verifier must reject the wrong answers the old backend produced.
func TestVerifyResidueLogParts_RejectsReviewCounterexamples_0y53q4(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	z := NewRationalFunc(NewPolyVar("z"), polyOne)
	cases := []struct {
		name, num, den, q string
		arg               *PolyOverField
	}{
		{"x/(x^4+3) with log(x)", "x", "x^4+3", "z^2+1/48", NewPolyOverFieldVar("x")},
		{"x^3/(x^4+x^2+1) with log(x)", "x^3", "x^4+x^2+1", "z^2-1/12", NewPolyOverFieldVar("x")},
		{"Ex 2.4.1 with log(-5zx-1)", "x^4-3*x^2+6", "x^6-5*x^4+5*x^2+4", "z^2+1/4",
			NewPolyOverFieldMonomial("x", z.Mul(NewRationalConst(big.NewRat(-5, 1))), 1).Sub(NewPolyOverFieldConst(rationalOne))},
	}
	for _, tc := range cases {
		num := czTestPOF(t, tc.num, "x")
		den := czTestPOF(t, tc.den, "x")
		q := czTestPOF(t, tc.q, "z")
		err := verifyResidueLogParts(num, den, D, "z", []LogPart{{CoeffPoly: q, ArgPoly: tc.arg}}, nil)
		if err == nil {
			t.Fatalf("%s: verifier accepted a wrong log part", tc.name)
		}
	}
}
