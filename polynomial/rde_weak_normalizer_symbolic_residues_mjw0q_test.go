package polynomial

import (
	"math/big"
	"testing"
	"time"
)

// Regression tests for Ferratica-mjw0q: RUBI 4.3.2.1 row 1172,
// (a+i*a*tan(e+f*x))^m*(c+d*tan(e+f*x))^n, ran past the 10-minute RUBI limit inside the Risch DE
// driver's weak normalizer (Bronstein, Symbolic Integration I, WeakNormalizer, p.183):
//
//   - the positive integer roots of r = resultant_t(a - z*Dd1, d1) were never decided when the
//     field carried a second algebraic constant (alpha_sqrt_m4, sqrt(-4), adjoined by a parallel-Risch
//     factorization next to i), although d1 and a mention only i; the historic search then ran;
//   - where they were decided, the specialized resultant returned sigma(m) and sigma(n), the
//     specialized SYMBOLIC residues, as candidates, and each cost an exact gcd over Q(i)(c, d, m, n).
//
// Every positive integer root of r is a root of the specialized resultant at EVERY admissible point,
// so the candidate sets of several points are intersected; and r has its coefficients in Q(vars)(i),
// a subfield of the constant field, so the other constant cannot matter.

// mjw0qField is Q(x) with the parameters c, d, m, n and the algebraic constants listed (i: i^2+1,
// alpha_sqrt_m4: alpha^2+4).
func mjw0qField(t *testing.T, constants ...string) *FieldBuilder {
	t.Helper()
	fb := NewFieldBuilderWithParams("x", []string{"c", "d", "m", "n"})
	for _, name := range constants {
		v := NewPolyVar(name)
		var minPoly *PolyMV
		switch name {
		case "i":
			minPoly = v.Mul(v).Add(polyOne)
		case "alpha_sqrt_m4":
			minPoly = v.Mul(v).Add(NewPolyConst(big.NewRat(4, 1)))
		default:
			t.Fatalf("unknown constant %q", name)
		}
		if err := fb.Field.AddAlgebraicConstant(minPoly, name, 0); err != nil {
			t.Fatal(err)
		}
	}
	return fb
}

// mjw0qDriver is the driver WeakNormalizerWithField builds, for calling its steps directly.
func mjw0qDriver(t *testing.T, field *DifferentialField) *rdeDriver {
	t.Helper()
	info, err := AnalyzeMonomialWithField(field.DerivOp, "x", field)
	if err != nil {
		t.Fatal(err)
	}
	k, _, err := newRDECoeffField(field.DerivOp, field, "x", 0)
	if err != nil {
		t.Fatal(err)
	}
	return &rdeDriver{D: field.DerivOp, field: field, t: "x", info: info, k: k}
}

func mjw0qPoly(t *testing.T, fb *FieldBuilder, src string) *PolyOverField {
	t.Helper()
	r := rjcsr3RF(t, fb, src)
	if !r.Den.IsConstant() {
		t.Fatalf("%s is not a polynomial", src)
	}
	return convertPolyMVToPolyOverField(r.Num, "x").Mul(NewPolyOverFieldConst(NewRationalFunc(polyOne, r.Den)))
}

// The candidate set of r = resultant_x(a - z*Dd1, d1) for d1 = x*(x-1) and a with residue R0 at x
// and R1 at x - 1 (a = R0*(x-1) + R1*x): symbolic residues leave no candidate, a positive integer
// residue is always kept, whatever the other residue is and whatever constants the field has.
func TestMjw0qRootCandidatesDropSymbolicResidues(t *testing.T) {
	for _, tc := range []struct {
		name      string
		constants []string
		r0, r1    string
		want      []int
	}{
		{"two-symbolic", nil, "m", "n", []int{}},
		{"symbolic-sum", nil, "m+n", "m-n", []int{}},
		{"symbolic-and-2", nil, "m", "2", []int{2}},
		{"3-and-symbolic", nil, "3", "n", []int{3}},
		{"two-integers", nil, "1", "4", []int{1, 4}},
		{"negative-and-symbolic", nil, "-2", "m", []int{}},
		{"i-symbolic", []string{"i"}, "m*i", "n", []int{}},
		{"i-and-2", []string{"i"}, "m+i", "2", []int{2}},
		// The field of the RUBI row: i and alpha_sqrt_m4 = sqrt(-4) together (a product of fields),
		// the inputs mention only i. This was "not determined" before.
		{"i-alpha-symbolic", []string{"i", "alpha_sqrt_m4"}, "m*i", "n", []int{}},
		{"i-alpha-and-3", []string{"i", "alpha_sqrt_m4"}, "m+i", "3", []int{3}},
		{"i-alpha-two-integers", []string{"i", "alpha_sqrt_m4"}, "i^2+3", "1", []int{1, 2}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fb := mjw0qField(t, tc.constants...)
			d := mjw0qDriver(t, fb.Field)
			d1 := mjw0qPoly(t, fb, "x*(x-1)")
			dd1 := mjw0qPoly(t, fb, "2*x-1")
			a := mjw0qPoly(t, fb, "("+tc.r0+")*(x-1)+("+tc.r1+")*x")
			got, ok := d.positiveIntegerRootCandidates(d1, a, dd1)
			if !ok {
				t.Fatalf("candidates not determined for residues %s, %s", tc.r0, tc.r1)
			}
			if !mjw0qSameIntegers(got, tc.want) {
				t.Fatalf("candidates for residues %s, %s = %v, want %v", tc.r0, tc.r1, got, tc.want)
			}
		})
	}
}

func mjw0qSameIntegers(got, want []int) bool {
	if len(got) != len(want) {
		return false
	}
	seen := map[int]int{}
	for _, g := range got {
		seen[g]++
	}
	for _, w := range want {
		if seen[w] == 0 {
			return false
		}
		seen[w]--
	}
	return true
}

// The weak normalizer itself (q = prod gcd(a - n*Dd1, d1)^n): residue 2 at x - 1 next to a symbolic
// residue gives q = (x-1)^2, also over the two-constant field where it used to return 1.
func TestMjw0qWeakNormalizerTwoConstantField(t *testing.T) {
	for _, tc := range []struct {
		constants []string
		f         string
		want      int
	}{
		{nil, "m/x+2/(x-1)", 2},
		{[]string{"i"}, "(m+i)/x+2/(x-1)", 2},
		{[]string{"i", "alpha_sqrt_m4"}, "(m+i)/x+2/(x-1)", 2},
		{[]string{"i", "alpha_sqrt_m4"}, "m*i/(1+i*x)+n*d/(c+d*x)", 0},
		{[]string{"i", "alpha_sqrt_m4"}, "3*i/(1+i*x)+n*d/(c+d*x)", 3},
	} {
		fb := mjw0qField(t, tc.constants...)
		q, err := WeakNormalizerWithField(rjcsr3RF(t, fb, tc.f), fb.Field.DerivOp, "x", fb.Field)
		if err != nil || q.Degree() != tc.want {
			t.Fatalf("constants %v: WeakNormalizer(%s) = %v, %v; want degree %d", tc.constants, tc.f, q, err, tc.want)
		}
	}
}

// integerConstant decides elements of Q(params)(i) also when the field has a second constant that
// the element does not mention.
func TestMjw0qIntegerConstantTwoConstantField(t *testing.T) {
	fb := mjw0qField(t, "i", "alpha_sqrt_m4")
	d := mjw0qDriver(t, fb.Field)
	for _, tc := range []struct {
		r    string
		want rdeDecision
		n    int
	}{
		{"i^2+3", rdeSolved, 2},
		{"(i^2-5)/2", rdeSolved, -3},
		{"i", rdeDecidedNoSolution, 0},
		{"m*i", rdeDecidedNoSolution, 0},
		{"(i^2+3)/4", rdeDecidedNoSolution, 0},
	} {
		n, dec := d.k.integerConstant(rjcsr3RF(t, fb, tc.r))
		if dec != tc.want || (dec == rdeSolved && n != tc.n) {
			t.Fatalf("integerConstant(%s) = %d, %v; want %d, %v", tc.r, n, dec, tc.n, tc.want)
		}
	}
	// An element mentioning both constants stays undecided (they may be dependent).
	if _, dec := d.k.integerConstant(rjcsr3RF(t, fb, "i*alpha_sqrt_m4")); dec != rdeUndecided {
		t.Fatalf("integerConstant(i*alpha_sqrt_m4) = %v, want undecided", dec)
	}
}

// The equation of the RUBI row's nested request, coefficient of t2^1 at the base level:
// Dy + (m*i/(1+i*x) + n*d/(c+d*x))*y = 1/(1+x^2) over Q(i)(c, d, m, n)(x). g has a simple pole at
// x = -i where f is regular, so by Lemma 6.1.1 (p.182) there is no solution; the driver must DECIDE
// that (before: undecided, then the historic search, 28-75 s per call).
func TestMjw0qRowEquationDecidedQuickly(t *testing.T) {
	for _, constants := range [][]string{{"i"}, {"i", "alpha_sqrt_m4"}} {
		fb := mjw0qField(t, constants...)
		f := rjcsr3RF(t, fb, "m*i/(1+i*x)+n*d/(c+d*x)")
		g := rjcsr3RF(t, fb, "1/(1+x^2)")
		start := time.Now()
		_, dec, reason, _, err := rischDEChapter6(f, g, fb.Field.DerivOp, fb.Field, "x", 0)
		elapsed := time.Since(start)
		if err != nil || dec != rdeDecidedNoSolution {
			t.Fatalf("constants %v: decision %v (%s), err %v; want a decided negative", constants, dec, reason, err)
		}
		// A hang guard, not a benchmark.
		if elapsed > 30*time.Second {
			t.Fatalf("constants %v: decided in %v", constants, elapsed)
		}
	}
}

// The step (a, b) <- ExtendedEuclidean(den(f)/d1, d1, num(f)) is taken in K[t]: with den(f) written with an
// unreduced i^2 (x^2 - i^2 = x^2 + 1 modulo i^2 + 1), d1 (from gcds in K[t]) divides den(f) only modulo the
// relation. Plain division reported "d1 does not divide den(f)" and left the equation undecided.
func TestMjw0qWeakNormalizerDividesInConstantField(t *testing.T) {
	for _, tc := range []struct {
		constants []string
		f         string
		want      int
	}{
		{[]string{"i"}, "(2*x)/(x^2-i^2)", 2},             // residues 1, 1 at x = +-i: q = x^2 + 1
		{[]string{"i"}, "(m*x)/(x^2-i^2)", 0},             // residues m/2 at x = +-i: q = 1
		{[]string{"i"}, "(4*x)/(x^2-i^2)+m/(x-c)", 2 * 2}, // residues 2, 2 at x = +-i: q = (x^2+1)^2
		{[]string{"i", "alpha_sqrt_m4"}, "(2*x)/(x^2-i^2)", 2},
	} {
		fb := mjw0qField(t, tc.constants...)
		q, err := WeakNormalizerWithField(rjcsr3RF(t, fb, tc.f), fb.Field.DerivOp, "x", fb.Field)
		if err != nil || q.Degree() != tc.want {
			t.Fatalf("constants %v: WeakNormalizer(%s) = %v, %v; want degree %d", tc.constants, tc.f, q, err, tc.want)
		}
	}
}

// A nested constant (c1^2 = a + i*b, which the builder makes from sqrt(a+i*b)) must not be read in a field that
// holds c1 alone: there i would be a free symbol, and r = c1^4 - 2*a*c1^2 + a^2 + b^2 + 3, which IS 3, came out
// as "not an integer" (review of mjw0q). The answer must be 3 or undecided, never a decided negative.
func TestMjw0qIntegerConstantNestedConstant(t *testing.T) {
	fb := NewFieldBuilderWithParams("x", []string{"a", "b"})
	iP, c1 := NewPolyVar("i"), NewPolyVar("c1")
	if err := fb.Field.AddAlgebraicConstant(iP.Mul(iP).Add(polyOne), "i", 0); err != nil {
		t.Fatal(err)
	}
	minPoly := c1.Mul(c1).Sub(NewPolyVar("a")).Sub(iP.Mul(NewPolyVar("b")))
	if err := fb.Field.AddAlgebraicConstant(minPoly, "c1", 0); err != nil {
		t.Fatal(err)
	}
	d := mjw0qDriver(t, fb.Field)
	r := rjcsr3RF(t, fb, "c1^4-2*a*c1^2+a^2+b^2+3")
	if n, dec := d.k.integerConstant(r); dec == rdeDecidedNoSolution || (dec == rdeSolved && n != 3) {
		t.Fatalf("integerConstant(c1^4-2*a*c1^2+a^2+b^2+3) = %d, %v; the element is 3", n, dec)
	}
	if fld := rdeSingleConstantField(fb.Field, "c1"); fld != nil {
		t.Fatalf("rdeSingleConstantField read c1 alone although its relation mentions i")
	}
}
