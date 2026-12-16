package polynomial

import (
	"math/big"
	"testing"
	"time"
)

// Tests for the evaluation/interpolation resultant in z and the specialized residue refutation of a
// logarithmic derivative (Ferratica-mjw0q; rde_z_resultant.go, rde_log_derivative_specialized.go).

func TestMjw0qInterpolateQ(t *testing.T) {
	// p(z) = 3 - 2z + z^3/2 through 4 points.
	p := func(z int64) *big.Rat {
		zr := big.NewRat(z, 1)
		v := big.NewRat(3, 1)
		v.Sub(v, new(big.Rat).Mul(big.NewRat(2, 1), zr))
		v.Add(v, new(big.Rat).Mul(big.NewRat(1, 2), new(big.Rat).Mul(zr, new(big.Rat).Mul(zr, zr))))
		return v
	}
	var xs, ys []*big.Rat
	for _, z := range []int64{0, 1, 3, 4} {
		xs = append(xs, big.NewRat(z, 1))
		ys = append(ys, p(z))
	}
	got := rdeInterpolateQ(xs, ys)
	want := []*big.Rat{big.NewRat(3, 1), big.NewRat(-2, 1), new(big.Rat), big.NewRat(1, 2)}
	if !rdeSameRats(got, want) {
		t.Fatalf("interpolation = %v, want %v", got, want)
	}
}

// rdeZResultantCoords agrees with the symbolic resultant over Q(z) and over Q(i)(z), including inputs whose formal
// degree in t drops at one integer z (that point must be skipped).
func TestMjw0qZResultantMatchesSymbolic(t *testing.T) {
	for _, tc := range []struct {
		name      string
		constants []string
		B, S0, S1 string
	}{
		{"q-cubic", nil, "x^3+2*x+5", "3*x^2-x+1", "x^2+4"},
		{"q-degree-drop-at-2", nil, "x^2-3*x+7", "2*x^2+1", "x^2-x"},
		{"q-linear-S1", nil, "2*x^4-x+1", "x^3+5", "4*x^3-6*x^2"},
		{"qi-quadratic", []string{"i"}, "x^2+i*x+3", "(2+i)*x+1", "2*x-i"},
		{"qi-cubic", []string{"i"}, "i*x^3+(1+i)*x^2+3", "x^2+i", "3*x^2-2*i*x+1"},
		{"qi-with-second-constant", []string{"i", "alpha_sqrt_m4"}, "x^3+i*x+2", "x+i", "3*x^2+i"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			fb := mjw0qField(t, tc.constants...)
			B, S0, S1 := mjw0qPoly(t, fb, tc.B), mjw0qPoly(t, fb, tc.S0), mjw0qPoly(t, fb, tc.S1)
			alpha := ""
			var fld *DifferentialField
			if len(tc.constants) > 0 {
				alpha = "i"
				fld = rdeSingleConstantField(fb.Field, "i")
			}
			coords, ok := rdeZResultantCoords(B, S0, S1, alpha, fld)
			if !ok {
				t.Fatal("not computed")
			}
			// Symbolic reference: resultant over Q(alpha)(z), then each value of z compared.
			z := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("zz"), polyOne))
			var sym *PolyOverField
			var err error
			if fld == nil {
				sym, err = Resultant(B, S0.Sub(S1.Mul(z)))
			} else {
				sym, err = ResultantWithField(B, S0.Sub(S1.Mul(z)), fld)
			}
			if err != nil || sym == nil || normalizePolyOverFieldInput(sym).Degree() > 0 {
				t.Fatalf("symbolic resultant: %v, %v", sym, err)
			}
			symRF := normalizePolyOverFieldInput(sym).Const
			for _, z0 := range []int64{-3, 2, 5, 11} {
				val, err := substituteInRational(symRF, map[string]*RationalFunc{"zz": NewRationalConst(big.NewRat(z0, 1))})
				if err != nil {
					t.Fatal(err)
				}
				want, ok := rdeConstantCoords(val, alpha, len(coords), fld)
				if !ok {
					t.Fatalf("reference value %v not in the power basis", val)
				}
				for j := range coords {
					got := new(big.Rat)
					pw := big.NewRat(1, 1)
					for _, c := range coords[j] {
						got.Add(got, new(big.Rat).Mul(c, pw))
						pw.Mul(pw, big.NewRat(z0, 1))
					}
					if got.Cmp(want[j]) != 0 {
						t.Fatalf("z = %d, coordinate %d: interpolated %v, symbolic %v", z0, j, got, want[j])
					}
				}
			}
		})
	}
}

// mjw0qLogCoeffField is Q(params)(x)(t), t = log(x), with the given constants, and its coefficient field below t,
// k = C(x), whose logarithmic-derivative questions the Chapter 6 driver asks.
func mjw0qLogCoeffField(t *testing.T, constants ...string) (*FieldBuilder, *rdeCoeffField) {
	t.Helper()
	fb := mjw0qField(t, constants...)
	if err := fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t"); err != nil {
		t.Fatal(err)
	}
	k, _, err := newRDECoeffField(fb.Field.DerivOp, fb.Field, "t", 0)
	if err != nil {
		t.Fatal(err)
	}
	return fb, k
}

// The question the driver left undecided on the Euler-chart image of the RUBI row (RdeBoundDegreePrim p.198 and
// PolyRischDECancelPrim p.212): is alpha = Dz/z with z in C(x)? Its residues depend on m and n, so no; the
// symbolic residue resultant (degree 7 over Q(i)(c, d, m, n)) exceeded its work limit.
func TestMjw0qEulerImageLogDerivativeDecided(t *testing.T) {
	const alpha = "(((-2*x^4-4*x^2-2)*m)*c^2+(((4*x^4+4*x^2)*n)*i*d)*c+((-2*x^4+4*x^2-2)*m+(-4*x^4+4*x^2)*n)*d^2)/" +
		"((x^7+3*x^5+3*x^3+x)*c^2+(x^7-x^5-x^3+x)*d^2)"
	for _, constants := range [][]string{{"i"}, {"i", "alpha_sqrt_m4"}} {
		fb, k := mjw0qLogCoeffField(t, constants...)
		start := time.Now()
		_, dec := k.logDerivative(rjcsr3RF(t, fb, alpha))
		if dec != rdeDecidedNoSolution {
			t.Fatalf("constants %v: logDerivative decision %v, want a decided negative", constants, dec)
		}
		if elapsed := time.Since(start); elapsed > 30*time.Second {
			t.Fatalf("constants %v: decided in %v", constants, elapsed) // a hang guard, not a benchmark
		}
	}
}

// The specialized refutation itself: it refutes symbolic and non-integer residues, and never an f that IS a
// logarithmic derivative (integer residues, with and without i).
func TestMjw0qSpecializedResidueRefutation(t *testing.T) {
	for _, tc := range []struct {
		constants []string
		f         string
		refuted   bool
	}{
		{nil, "m/x+n/(x-1)", true},
		{nil, "m/(x^2+c)", true},
		{nil, "1/(2*x)+3/(x-1)", true},
		{nil, "2/x+3/(x-1)", false},                 // D(x^2 (x-1)^3)/(x^2 (x-1)^3)
		{nil, "(2*x)/(x^2+c)", false},               // D(x^2+c)/(x^2+c)
		{[]string{"i"}, "m*i/(1+i*x)", true},        // residue m at x = i
		{[]string{"i"}, "i/(1+i*x)+2/(x-c)", false}, // D((1+i*x)(x-c)^2)/((1+i*x)(x-c)^2)
		{[]string{"i"}, "1/(x-i)+n/(c+d*x)", true},  // residue n/d... n at x = -c/d
		{[]string{"i"}, "(1+i)/(x-1)", true},        // residue 1+i is not an integer
	} {
		fb, k := mjw0qLogCoeffField(t, tc.constants...)
		f := rjcsr3RF(t, fb, tc.f)
		B := convertPolyMVToPolyOverField(f.Den, "x")
		A := convertPolyMVToPolyOverField(f.Num, "x")
		dB := fb.Field.DerivOp.DerivRationalFunc(NewRationalFunc(f.Den, polyOne))
		N := convertPolyMVToPolyOverField(dB.Num, "x")
		dConst := NewPolyOverFieldConst(NewRationalFunc(dB.Den, polyOne))
		if got := k.residuesRefuteBySpecialization(B, A.Mul(dConst), N); got != tc.refuted {
			t.Fatalf("constants %v, f = %s: refuted = %v, want %v", tc.constants, tc.f, got, tc.refuted)
		}
	}
}
