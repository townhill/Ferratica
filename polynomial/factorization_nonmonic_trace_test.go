package polynomial

import (
	"math/big"
	"testing"
)

// Ferratica-86wt: the trace-pruned recombination tier (19..26 Hensel-lifted modular
// factors) on NON-MONIC input.
//
// The historic pruning invariant read P1(u_i) = -coeff_{d_i-1}(u_i) off every lifted factor as if
// all were monic, but lifted[0] carries lc(f), and for a true factor g with lc(g) not dividing
// g_{m-1} the root sum -g_{m-1}/lc(g) is not an integer, so the residue mod p^k of the subset sum
// is huge and the TRUE subset is refuted. The tier then returned reducible factors with err == nil:
// FactorUnivariateQ((2x+1)(3x+1) prod_{i=1}^{17} (x-i)) answered 6x^2+5x+1, and
// prod_{k=2}^{20} (kx+1) came back with degrees [4 15]. Every factor of the legacy API (and of
// FactorUnivariateQWithCertificate, which shares it) must now be irreducible and certified.
//
// Source: M. van Hoeij, Factoring Polynomials and the Knapsack Problem, J. Number Theory 95
// (2002), Section 2.3 Remark 4 (p.184): for non-monic f with leading coefficient c_N, a monic
// rational factor g has c_N^i Tr_i(g) in Z (not Tr_i(g)), so Tr_i is replaced by c_N^i Tr_i.
// The bound |Tr_i(g)| <= d B^i of p.174 (B a bound on the complex roots of f, here the Cauchy bound
// rho) then gives |lc(f) Tr_1(g/lc(g))| <= |lc(f)| deg(g) rho, which the pruning test uses.
//
// The test is a family, not the single repro: the number of lifted factors (19, 20, 22, 26),
// negative, large and coprime leading coefficients, a rational (denominator-carrying) input,
// non-monic irreducible quadratics and a cubic next to the linears, a squared layer, and a monic
// control. Each case must (1) really reach the trace-pruned tier, (2) multiply back to f exactly,
// (3) have every non-constant factor divide f, (4) have exactly the expected irreducible degrees,
// and (5) be reported CERTIFIED by FactorUnivariateQWithCertificate.
//
// Every non-monic case has at least TWO true factors with a non-integer monic root sum (or a
// lc(f)-carrying lift): a single refuted true factor is returned correctly as the leftover
// cofactor, so it could not tell the old invariant from the new one.
//
// EXACT PRODUCT FOR THE WHOLE FAMILY (Ferratica-4r0j). Two conventions of the factor list
// used to make exact product equality impossible for two members of the family (c and h), which
// therefore asserted the product only up to a nonzero rational constant. Both reproduced in the
// brute-force tier with a handful of factors, so they were never the trace tier's doing:
//
//   - the SIGN was lost when lc(f) < 0: factorUnivariateQCore normalized each squarefree layer to
//     a positive leading coefficient and returned no -1 constant factor
//     (FactorUnivariateQ(-(x-1)(x-2)(x-3)(x-4)) returned the four monic factors, product == -f).
//     Bead 4r0j FIXED it: the list is now [kappa?, factors...] with kappa = f / prod(non-constant
//     factors) a separate constant factor at index 0 (MCA Algorithm 15.5 step 1 moves the sign
//     into the constant), so case c returns a NEGATIVE constant factor in front of the same 19
//     linear factors;
//   - Squarefree (Yun, squarefree.go) scaled the layers of multiplicity >= 2 wrongly for non-monic
//     input (Squarefree((2x+1)^2 (3x+1)^2) = [1, 1, 36x^2+30x+6], whose product is 36 f), because
//     its element 0 was only the gcd content. That defect was bead Ferratica-ol8n and is
//     FIXED in Squarefree itself: element 0 is now the exact unit c' = lc(f) / prod lc(A_i)^i, so
//     Squarefree((2x+1)^2 (3x+1)^2) = [1/36, 1, 36x^2+30x+6] with the layers unchanged. The factor
//     list's constant is still computed as kappa = f / prod(non-constant factors) (4r0j), and for
//     case h it equals Squarefree's element 0 (1/36, in front of the layer's factors, the first of
//     them carrying the layer's scalar); TestFactorUnivariateQConstantMatchesSquarefreeUnit pins
//     that equality.
//
// Every case, c and h included, therefore asserts exact product equality.
//
// No wall-clock assertions.

// nmRatPoly builds sum_e coeffs[e] v^e with exact rational coefficients.
func nmRatPoly(v string, coeffs map[int]*big.Rat) *PolyOverField {
	out := NewPolyOverFieldZero()
	for e, c := range coeffs {
		if c.Sign() == 0 {
			continue
		}
		if e == 0 {
			out = out.Add(NewPolyOverFieldConst(NewRationalConst(new(big.Rat).Set(c))))
		} else {
			out = out.Add(NewPolyOverFieldMonomial(v, NewRationalConst(new(big.Rat).Set(c)), e))
		}
	}
	return &PolyOverField{Var: v, Head: out.Head, Const: out.Const}
}

// nmLin is a x + b over Z.
func nmLin(a, b int64) *PolyOverField {
	return cfPoly("x", map[int]int64{1: a, 0: b})
}

// nmRootsProduct is prod_{i=lo}^{hi} (x - i).
func nmRootsProduct(lo, hi int64) *PolyOverField {
	out := NewPolyOverFieldConst(NewRationalOne())
	for i := lo; i <= hi; i++ {
		out = out.Mul(nmLin(1, -i))
	}
	return out
}

// nmOnes is a slice of n ones (n linear factors).
func nmOnes(n int) []int {
	out := make([]int, n)
	for i := range out {
		out[i] = 1
	}
	return out
}

// nmDegrees is the sorted degree multiset: ones linear factors plus the listed extra degrees.
func nmDegrees(ones int, extra ...int) []int {
	out := append(nmOnes(ones), extra...)
	// insertion sort (tiny slices)
	for i := 1; i < len(out); i++ {
		for j := i; j > 0 && out[j-1] > out[j]; j-- {
			out[j-1], out[j] = out[j], out[j-1]
		}
	}
	return out
}

// nmNonzeroConstantMultiple reports whether a = c * b for a nonzero rational constant c.
func nmNonzeroConstantMultiple(a, b *PolyOverField) bool {
	if a == nil || b == nil || a.IsZero() || b.IsZero() {
		return false
	}
	q, rem, err := PolyDivide(a, b)
	return err == nil && q != nil && rem != nil && rem.IsZero() && q.Degree() == 0 && !q.IsZero()
}

// nmCheckFactors asserts the properties of the family on one factor list: the product equals f
// EXACTLY (Ferratica-4r0j, see the file comment), every non-constant factor divides f, and
// the non-constant degrees are want.
func nmCheckFactors(t *testing.T, label string, f *PolyOverField, fs []*PolyOverField, want []int) {
	t.Helper()
	if !cfSameRational(t, cfProduct(fs), f) {
		t.Errorf("%s: product of the factors differs from the input (factors %v)", label, fs)
	}
	for _, g := range fs {
		if g == nil || g.Degree() < 1 {
			continue
		}
		_, rem, err := PolyDivide(f, g)
		if err != nil || rem == nil || !rem.IsZero() {
			t.Errorf("%s: factor %v does not divide the input (rem=%v err=%v)", label, g, rem, err)
		}
	}
	if got := cfNonConstDegrees(fs); !cfIntsEqual(got, want) {
		t.Errorf("%s: non-constant factor degrees %v, want %v (factors %v)", label, got, want, fs)
	}
}

func TestNonMonicTracePrunedRecombination(t *testing.T) {
	half, third := big.NewRat(1, 2), big.NewRat(1, 3)
	one := big.NewRat(1, 1)

	type tc struct {
		name string
		f    *PolyOverField
		want []int
	}
	var cases []tc

	// a. (2x+1)(3x+1) prod_{i=1}^{top} (x-i): top+2 = 19, 20, 22, 26 linear modular factors.
	for _, top := range []int64{17, 18, 20, 24} {
		cases = append(cases, tc{
			name: "a_2x1_3x1_times_roots_1_to_" + big.NewInt(top).String(),
			f:    nmLin(2, 1).Mul(nmLin(3, 1)).Mul(nmRootsProduct(1, top)),
			want: nmOnes(int(top) + 2),
		})
	}

	// b. prod_{k=2}^{20} (kx+1): 19 non-monic linear factors.
	{
		f := NewPolyOverFieldConst(NewRationalOne())
		for k := int64(2); k <= 20; k++ {
			f = f.Mul(nmLin(k, 1))
		}
		cases = append(cases, tc{name: "b_prod_kx_plus_1_k_2_to_20", f: f, want: nmOnes(19)})
	}

	// c. negative leading coefficients: (-2x+1)(3x-1) prod_{i=1}^{17} (x-i). lc(f) = -6 < 0: the
	// sign of f used to be dropped by the factor list; it is now the constant factor at index 0
	// (Ferratica-4r0j), so the product is exactly f.
	cases = append(cases, tc{
		name: "c_negative_leading_coefficient_of_f",
		f:    nmLin(-2, 1).Mul(nmLin(3, -1)).Mul(nmRootsProduct(1, 17)),
		want: nmOnes(19),
	})

	// c2. negative leading coefficients on the factors but lc(f) = 6 > 0: (-2x+1)(-3x+1) prod_{i=1}^{17}
	// (x-i). Exact product equality.
	cases = append(cases, tc{
		name: "c2_negative_factor_leading_coefficients_positive_f",
		f:    nmLin(-2, 1).Mul(nmLin(-3, 1)).Mul(nmRootsProduct(1, 17)),
		want: nmOnes(19),
	})

	// d. large coprime leading coefficients: (101x+1)(103x-7) prod_{i=1}^{17} (x-i).
	cases = append(cases, tc{
		name: "d_large_coprime_leading_coefficients",
		f:    nmLin(101, 1).Mul(nmLin(103, -7)).Mul(nmRootsProduct(1, 17)),
		want: nmOnes(19),
	})

	// e. rational input: (x + 1/2)(x + 1/3) prod_{i=1}^{17} (x-i). The factor list convention
	// folds the scalar into a factor, so only the product and the degrees are compared.
	cases = append(cases, tc{
		name: "e_rational_coefficients",
		f: nmRatPoly("x", map[int]*big.Rat{1: one, 0: half}).
			Mul(nmRatPoly("x", map[int]*big.Rat{1: one, 0: third})).
			Mul(nmRootsProduct(1, 17)),
		want: nmOnes(19),
	})

	// f. non-monic irreducible quadratics whose leading coefficient divides no other coefficient:
	// (2x^2+3x+5)(3x^2+x+7) prod_{i=1}^{17} (x-i). 2x^2+3x+5 has discriminant 9-40 = -31 < 0 and
	// 3x^2+x+7 has discriminant 1-84 = -83 < 0, so both are irreducible over Q. The quadratics
	// contribute 2..4 modular factors, so 19..21 lifted factors for every good prime.
	cases = append(cases, tc{
		name: "f_nonmonic_irreducible_quadratics",
		f: cfPoly("x", map[int]int64{2: 2, 1: 3, 0: 5}).
			Mul(cfPoly("x", map[int]int64{2: 3, 1: 1, 0: 7})).
			Mul(nmRootsProduct(1, 17)),
		want: nmDegrees(17, 2, 2),
	})

	// g. a non-monic irreducible cubic next to a non-monic linear: (2x^3+x+1)(3x+1) prod_{i=1}^{17}
	// (x-i). The rational roots of 2x^3+x+1 can only be ±1, ±1/2, and its values there are 4, -2,
	// 7/4, 1/4, none zero, so it is irreducible over Q. 18 linear + 1..3 modular factors of the
	// cubic = 19..21. The (3x+1) is essential: a LONE non-monic factor among monic linears cannot
	// expose the bug, because when only one true subset is refuted that factor is simply left over
	// as the final cofactor, which is correct. Two refuted true subsets get glued into one reducible
	// cofactor (the old code returned [1 x17, 4] here).
	cases = append(cases, tc{
		name: "g_nonmonic_irreducible_cubic",
		f:    cfPoly("x", map[int]int64{3: 2, 1: 1, 0: 1}).Mul(nmLin(3, 1)).Mul(nmRootsProduct(1, 17)),
		want: nmDegrees(18, 3),
	})

	// h. a squared layer: ((2x+1)(3x+1) prod_{i=1}^{17} (x-i))^2. The squarefree layer of
	// multiplicity 2 has 19 linear factors and the factor list repeats each by its multiplicity,
	// so 38 linear factors. The layer is 6 * base (lc 36), so the layer factors multiply to 36 f
	// and the constant factor of the list is 1/36, which is also Squarefree's element 0 since
	// bead ol8n was fixed in Squarefree; the product is exactly f (see the file comment).
	{
		base := nmLin(2, 1).Mul(nmLin(3, 1)).Mul(nmRootsProduct(1, 17))
		cases = append(cases, tc{name: "h_squared_layer", f: base.Mul(base), want: nmOnes(38)})
	}

	// i. 26 non-monic linears: prod_{k=2}^{27} (k x + (-1)^k).
	{
		f := NewPolyOverFieldConst(NewRationalOne())
		for k := int64(2); k <= 27; k++ {
			sign := int64(1)
			if k%2 == 1 {
				sign = -1
			}
			f = f.Mul(nmLin(k, sign))
		}
		cases = append(cases, tc{name: "i_26_nonmonic_linears", f: f, want: nmOnes(26)})
	}

	// Monic control: prod_{i=1}^{20} (x-i), 20 lifted factors, the invariant must be unchanged.
	cases = append(cases, tc{
		name: "control_monic_roots_1_to_20",
		f:    nmRootsProduct(1, 20),
		want: nmOnes(20),
	})

	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			// Legacy API.
			rec := &cfTraceRecorder{}
			fs, err := FactorUnivariateQWithOptions(c.f, FactorizationOptions{Tracer: rec})
			if err != nil {
				t.Fatalf("FactorUnivariateQ: error %v", err)
			}
			if !rec.saw("trace-pruned recombination found") {
				t.Fatalf("the input did not reach the trace-pruned tier (progress: %v)", rec.msgs)
			}
			nmCheckFactors(t, "FactorUnivariateQ", c.f, fs, c.want)

			// The legacy list with its certificate.
			cfs, cert, err := FactorUnivariateQWithCertificate(c.f)
			if err != nil {
				t.Fatalf("FactorUnivariateQWithCertificate: error %v", err)
			}
			if !cert {
				t.Errorf("FactorUnivariateQWithCertificate: not certified (degrees %v)", cfNonConstDegrees(cfs))
			}
			nmCheckFactors(t, "FactorUnivariateQWithCertificate", c.f, cfs, c.want)
		})
	}
}
