package algebraic

import (
	"fmt"
	"math/big"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-ol8n: polynomial.Squarefree's element 0 is now the exact unit of the identity
// A = c * A_1 * A_2^2 * ... (it used to be the gcd content, wrong by the leftover unit of the
// monic gcds). Two callers in this package depended on that identity and needed code changes:
//
//	splitSquareAndOddKernel / normalizeQuadraticSquarefree (quadratic_squarefree_normalize.go)
//	exactSquareRootPolyMV                                    (log_part.go)
//
// Values captured on the unchanged code (the "was" comments below):
//
//	normalize y^2 = (2x+1)^2 (x+3):      scale 4x+2, newRad x+3          scale^2 newRad = 4 * radicand
//	normalize y^2 = -(x-1)^2 (x-2):      scale -x+1, newRad x-2          sign lost
//	normalize y^2 = (2x+1)^3:            scale 8x+4, newRad 8x+4         scale^2 newRad = 64 * radicand
//	normalize y^2 = (a x+1)^2 (x^3+1):   scale a^2 x+a, newRad x^3+1     off by a^2
//	exactSquareRootPolyMV((2a+1)^2) = 4a+2    (q^2 = 4p),  (-(a-1)^2) = -a+1 (not a square at all)

// sqkPoly parses a polynomial in x with symbolic constants as a PolyOverField over K(params).
func sqkPoly(t *testing.T, src string) *polynomial.PolyOverField {
	t.Helper()
	r := rrmRat(t, src)
	if !r.Den.IsOne() {
		t.Fatalf("%s is not a polynomial in x with a constant-free denominator (%v)", src, r)
	}
	return polynomial.PolyMVToPolyOverField(r.Num, "x")
}

// y_old = scale * y_new: scale^2 * newRad reproduces the original radicand exactly, in K(x).
func TestNormalizeQuadraticSquarefreeIsExactInTheRadicand(t *testing.T) {
	constantsOnly := polynomial.CreateBaseDiffOperator("x")
	for _, radicand := range []string{
		// Q coefficients: the leftover unit used to be dropped.
		"(2*x+1)^2*(x+3)",
		"-(x-1)^2*(x-2)",
		"(2*x+1)^3",
		"(2*x+1)^2*(3*x+1)^2*(x+5)",
		"-(2*x+1)^2*(x+3)",
		"(2*x+1)^2*(3*x+1)^3*(x-5)",
		"(x+1/2)^2*(x-1/3)",
		"(1/2)*(x-1)^2*(x+2)",
		// Controls that were already exact.
		"x^2*(x+1)",
		"4*(x-1)^2*(x+2)",
		"(x-1)^2*(x+2)",
		// A symbolic constant a (a derivation-free symbol, i.e. an element of K): the unit is a
		// rational function of a, and the Q[a] renormalization applies.
		"(a*x+1)^2*(x^3+1)",
		"(a*x+1)^2*(x+1)",
		"(a*x+1)^2*(x-1)*(x+2)",
		"-(a*x-1)^2*(x+a)",
		"(a*x+b)^2*(x^2+1)",
		"(2*a*x+1)^2*(3*x+a)",
		"((a^2+1)*x^2-2*a)^2*(x-1)",
		"(a*x+1)^2*(x+2)/a^2",
		"(a*x+1)^2*(x+2)/(a+1)",
	} {
		radicand := radicand
		t.Run(radicand, func(t *testing.T) {
			ext := rrmRadicalExt(t, 2, radicand)
			scale, newExt, ok, err := normalizeQuadraticSquarefree(ext, constantsOnly)
			if err != nil {
				t.Fatalf("normalizeQuadraticSquarefree: %v", err)
			}
			if !ok {
				t.Fatalf("declined (radicand has a square factor that must be extracted)")
			}
			newRad := newExt.MinimalPoly.Const.Neg()
			if polyMVContainsVar(newRad.Den, "x") {
				t.Fatalf("normalised radicand %v still has a denominator in x", newRad)
			}
			if back := scale.Mul(scale).Mul(newRad).Sub(rrmRat(t, radicand)); !back.IsZero() {
				t.Fatalf("scale^2 * newRad != radicand: scale = %v, newRad = %v, difference %v", scale, newRad, back)
			}
		})
	}

	// The sign of the radicand is kept: y_new^2 = -(x-2), not x-2.
	ext := rrmRadicalExt(t, 2, "-(x-1)^2*(x-2)")
	_, newExt, ok, err := normalizeQuadraticSquarefree(ext, constantsOnly)
	if err != nil || !ok {
		t.Fatalf("-(x-1)^2(x-2): ok=%v err=%v", ok, err)
	}
	if diff := newExt.MinimalPoly.Const.Neg().Sub(rrmRat(t, "-(x-2)")); !diff.IsZero() {
		t.Errorf("-(x-1)^2(x-2): new radicand %v, want -(x-2)", newExt.MinimalPoly.Const.Neg())
	}

	// A symbolic constant with no derivation entry is NOT admissible without a D that says so
	// (nil D: only the base variable is allowed): a decline, never a panic.
	ext = rrmRadicalExt(t, 2, "(a*x+1)^2*(x^3+1)")
	if _, _, ok, err := normalizeQuadraticSquarefree(ext, nil); err != nil || ok {
		t.Errorf("nil D with a symbolic parameter: want a clean decline, got ok=%v err=%v", ok, err)
	}
}

// splitSquareAndOddKernel returns (S, K) with S^2 * K == p exactly and both Q[params]-polynomial
// (convertible without panic), including when Squarefree's own pieces have rational-function
// coefficients over Q(params).
func TestSplitSquareAndOddKernelIsExactOverTheParameterRing(t *testing.T) {
	for _, src := range []string{
		"(2*x+1)^2*(x+3)",
		"-(x-1)^2*(x-2)",
		"(2*x+1)^3",
		"(2*x+1)^2*(3*x+1)^2",
		"(a*x+1)^2*(x^3+1)",
		"(a*x+1)^2*(x+1)",
		"(a*x+b)^2*(x+1)^3",
		"-(a*x-1)^2*(x+a)",
		"(a*x+1)^3",
		"((a^2+1)*x^2-2*a)^2*(x-1)",
		"(a*b*x+1)^2*(x+b)",
		"a*(x+1)^2",
		"(a+1)*(a*x+1)^2*(x-3)",
		"x^8+6*x^6+12*x^4+8*x^2",
		"6*x^2+5*x+1",
	} {
		src := src
		t.Run(src, func(t *testing.T) {
			p := sqkPoly(t, src)
			s, k, err := splitSquareAndOddKernel(p)
			if err != nil {
				t.Fatalf("splitSquareAndOddKernel: %v", err)
			}
			if diff := s.Mul(s).Mul(k).Sub(p); !diff.IsZero() {
				t.Fatalf("S^2 * K != p: S = %v, K = %v, difference %v", s, k, diff)
			}
			if _, ok := s.ToPolyMVOK(); !ok {
				t.Errorf("S = %v has non-polynomial parameter coefficients", s)
			}
			if _, ok := k.ToPolyMVOK(); !ok {
				t.Errorf("K = %v has non-polynomial parameter coefficients", k)
			}
		})
	}

	// The renormalization itself, for p = (a*x+1)^2 (x^3+1) with a square part that has a
	// rational-function coefficient (x + 1/a): S is the Q[a] primitive part a*x+1 and K = x^3+1.
	p := sqkPoly(t, "(a*x+1)^2*(x^3+1)")
	sqfPart := sqkPoly(t, "a*x+1")
	invA := polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), polynomial.NewPolyVar("a"))
	s0 := polynomial.NewPolyOverFieldMonomial("x", polynomial.NewRationalOne(), 1).Add(polynomial.NewPolyOverFieldConst(invA))
	s, k, err := renormalizeSquareAndKernelOverParameterRing(p, s0)
	if err != nil {
		t.Fatalf("renormalize: %v", err)
	}
	if diff := s.Sub(sqfPart); !diff.IsZero() {
		t.Errorf("S = %v, want a*x+1", s)
	}
	if diff := k.Sub(sqkPoly(t, "x^3+1")); !diff.IsZero() {
		t.Errorf("K = %v, want x^3+1", k)
	}

	// A square part that does not divide p is an ERROR, never a panic or a wrong pair.
	if _, _, err := renormalizeSquareAndKernelOverParameterRing(p, sqkPoly(t, "x+2")); err == nil {
		t.Errorf("a non-divisor square part must be an error")
	}
}

// pmvSq is p*p.
func pmvSq(p *polynomial.PolyMV) *polynomial.PolyMV { return p.Mul(p) }

// exactSquareRootPolyMV: q*q == p exactly when p is a square in Q[params] (q a polynomial, sign
// free), and a decline when it is not, including when the square-free unit is not a square of Q.
func TestExactSquareRootPolyMVIsExact(t *testing.T) {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	cst := func(n int64) *polynomial.PolyMV { return polynomial.NewPolyConst(big.NewRat(n, 1)) }
	a := polynomial.NewPolyVar("a")
	b := polynomial.NewPolyVar("b")
	c := polynomial.NewPolyVar("c")

	type sq struct {
		name string
		p    *polynomial.PolyMV
		root *polynomial.PolyMV // the expected root up to sign; nil = must decline
	}
	var cases []sq
	add := func(name string, p, root *polynomial.PolyMV) { cases = append(cases, sq{name, p, root}) }

	// The cases of the bead.
	add("(2a+1)^2", pmvSq(cst(2).Mul(a).Add(one)), cst(2).Mul(a).Add(one))
	add("(2a+1)^2(3a+1)^2", pmvSq(cst(2).Mul(a).Add(one).Mul(cst(3).Mul(a).Add(one))), cst(2).Mul(a).Add(one).Mul(cst(3).Mul(a).Add(one)))
	add("(b*a+1)^2", pmvSq(b.Mul(a).Add(one)), b.Mul(a).Add(one))
	add("-(a-1)^2", pmvSq(a.Sub(one)).Neg(), nil)
	add("-(2a+1)^2", pmvSq(cst(2).Mul(a).Add(one)).Neg(), nil)
	// Unchanged cases.
	add("4a^2", cst(4).Mul(a).Mul(a), cst(2).Mul(a))
	add("(a-1)^2(a-2)^2", pmvSq(a.Sub(one).Mul(a.Sub(cst(2)))), a.Sub(one).Mul(a.Sub(cst(2))))
	add("(a+1)^2", pmvSq(a.Add(one)), a.Add(one))
	// Family: parametric units, several variables, constants, non-squares.
	for k := int64(1); k <= 6; k++ {
		add(fmt.Sprintf("k=%d (k*a+1)^2", k), pmvSq(cst(k).Mul(a).Add(one)), cst(k).Mul(a).Add(one))
		add(fmt.Sprintf("k=%d (k*a+b)^2", k), pmvSq(cst(k).Mul(a).Add(b)), cst(k).Mul(a).Add(b))
		add(fmt.Sprintf("k=%d (b*a+k)^2", k), pmvSq(b.Mul(a).Add(cst(k))), b.Mul(a).Add(cst(k)))
		add(fmt.Sprintf("k=%d -(k*a+1)^2", k), pmvSq(cst(k).Mul(a).Add(one)).Neg(), nil)
	}
	add("(b*a+1)^2(c*a+1)^2", pmvSq(b.Mul(a).Add(one).Mul(c.Mul(a).Add(one))), b.Mul(a).Add(one).Mul(c.Mul(a).Add(one)))
	add("(b*c*a+1)^2", pmvSq(b.Mul(c).Mul(a).Add(one)), b.Mul(c).Mul(a).Add(one))
	add("(b+1)^2*(a-1)^2", pmvSq(b.Add(one).Mul(a.Sub(one))), b.Add(one).Mul(a.Sub(one)))
	add("9", cst(9), cst(3))
	add("(a-1)^2(a-2)", pmvSq(a.Sub(one)).Mul(a.Sub(cst(2))), nil)
	add("2(a+1)^2", cst(2).Mul(pmvSq(a.Add(one))), nil)
	add("(b*a+1)^2(a-2)", pmvSq(b.Mul(a).Add(one)).Mul(a.Sub(cst(2))), nil)
	add("b*(a+1)^2", b.Mul(pmvSq(a.Add(one))), nil)

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			q, ok := exactSquareRootPolyMV(tc.p)
			if tc.root == nil {
				if ok {
					t.Fatalf("%s is not a square but got root %v", tc.p, q)
				}
				return
			}
			if !ok || q == nil {
				t.Fatalf("declined a square %v", tc.p)
			}
			if diff := q.Mul(q).Sub(tc.p); !diff.IsZero() {
				t.Fatalf("q*q != p: q = %v, q*q = %v, p = %v", q, q.Mul(q), tc.p)
			}
			if !q.Sub(tc.root).IsZero() && !q.Add(tc.root).IsZero() {
				t.Errorf("q = %v, want %v up to sign", q, tc.root)
			}
		})
	}
}
