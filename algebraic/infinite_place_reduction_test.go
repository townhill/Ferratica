package algebraic

// Regression for Ferratica-tyluj (review finding A2): mixed exact-plus-log integrands on
// curves of degree >= 3 failed with "constructed logarithmic part failed exact derivative
// verification". Two defects stacked:
//
//  1. Hermite reduction removes multiple poles at FINITE places only, so a remainder such as
//     D((2x+3)·y) + D(log(y+x-1)) on y^3 = x^3 + 2 kept a triple pole at each place over x = ∞
//     and reached the log part outside the precondition of Trager Thm 4.5 / Cor 4.6 (printed
//     p.270). Fixed by Schultz's infinite-place reduction (4.7)-(4.9), pp.12-13
//     (infinite_place_reduction.go).
//  2. The rational-residue log term was balanced at infinity by a multiple of one infinite place
//     instead of by the residues there, which is Trager's divisor (Ch.5 §5.3, printed p.278) only
//     when they vanish: on y^3 = x^3 + 1 the generator came back as (y+x-1)/(y-x). Fixed by the
//     residue divisor over all places (log_divisor_infinity.go) and, at the exact gate, by the
//     unit completion at infinity (infinity_unit_completion.go).
//
// Every elementary answer is checked here by EXACT differentiation in the function field
// (D(rational part) + Σ dlog(terms) == h modulo the curve); the integrands are constructed as
// D(v) + c·dlog(u) with v and u written down explicitly, so the witness is exact by construction.

import (
	"errors"
	"math/big"
	"os"
	"testing"

	"ferratica/polynomial"
)

// tyPolyX builds Σ coeffs[i]·x^i.
func tyPolyX(coeffs ...int64) *polynomial.PolyMV {
	p := polynomial.NewPolyConst(big.NewRat(0, 1))
	x := polynomial.NewPolyVar("x")
	pow := polynomial.NewPolyConst(big.NewRat(1, 1))
	for _, c := range coeffs {
		if c != 0 {
			p = p.Add(pow.Mul(polynomial.NewPolyConst(big.NewRat(c, 1))))
		}
		pow = pow.Mul(x)
	}
	return p
}

// tyElem builds Σ ys[i]·y^i on ext (nil entries are zero).
func tyElem(ext *AlgebraicExtension, ys ...*polynomial.PolyMV) *AlgebraicFunction {
	one := polynomial.NewPolyConst(big.NewRat(1, 1))
	rep := polynomial.NewPolyOverFieldZero()
	for i, c := range ys {
		if c == nil || c.IsZero() {
			continue
		}
		rf := polynomial.NewRationalFunc(c, one)
		if i == 0 {
			rep = rep.Add(polynomial.NewPolyOverFieldConst(rf))
		} else {
			rep = rep.Add(polynomial.NewPolyOverFieldMonomial(ext.ExtVar, rf, i))
		}
	}
	return NewAlgebraicFunction(rep, ext)
}

// tyCurve builds y^n = Σ coeffs[i]·x^i.
func tyCurve(t *testing.T, n int, coeffs ...int64) *AlgebraicExtension {
	t.Helper()
	return radicalExtension(t, n, tyPolyX(coeffs...))
}

// tyMixed returns h = D(v) + c·dlog(u).
func tyMixed(t *testing.T, v, u *AlgebraicFunction, c *big.Rat, D *polynomial.DiffOperator) *AlgebraicFunction {
	t.Helper()
	dv, err := v.Deriv(D)
	if err != nil {
		t.Fatalf("D(v): %v", err)
	}
	du, err := u.Deriv(D)
	if err != nil {
		t.Fatalf("D(u): %v", err)
	}
	uInv, err := u.Inv()
	if err != nil {
		t.Fatalf("1/u: %v", err)
	}
	return dv.Add(du.Mul(uInv).Scale(polynomial.NewRationalConst(c)))
}

// tyAssertExactPrimitive checks D(res.RationalPart) + Σ dlog(res.LogTerms) == h exactly.
func tyAssertExactPrimitive(t *testing.T, h *AlgebraicFunction, res *IntegrationResult, D *polynomial.DiffOperator) {
	t.Helper()
	if res == nil || !res.IsElementary {
		t.Fatalf("expected an elementary result, got %+v", res)
	}
	if len(res.ArctanTerms) > 0 {
		t.Fatalf("unexpected arctan terms in an algebraic-core answer: %v", res.ArctanTerms)
	}
	rem := h
	if rp := res.RationalPart; rp != nil && rp.Rep != nil && !rp.Rep.IsZero() {
		drp, err := rp.Deriv(D)
		if err != nil {
			t.Fatalf("D(rational part): %v", err)
		}
		rem = h.Add(drp.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	}
	if len(res.LogTerms) == 0 {
		if rem.Rep != nil && !rem.Rep.IsZero() {
			t.Fatalf("no log terms, but h - D(rational part) = %v is not zero", rem)
		}
		return
	}
	basis, err := ComputeIntegralBasis(h.Extension)
	if err != nil {
		t.Fatalf("integral basis: %v", err)
	}
	ok, mismatch, verr := verifyLogPartDerivative(rem, res.LogTerms, basis, D, polynomial.NewDifferentialField(h.Extension.BaseVar))
	if verr != nil || !ok || mismatch {
		t.Fatalf("answer does not differentiate back to h exactly: verified=%v mismatch=%v err=%v\n  rational part = %v\n  log terms = %v",
			ok, mismatch, verr, res.RationalPart, res.LogTerms)
	}
}

// TestTylujInfinitePlaceReductionReportedRepro pins the reduction itself on the reported
// integrand: v is (2x+3)·y up to an additive constant and the remainder is exactly dlog(y+x-1).
func TestTylujInfinitePlaceReductionReportedRepro(t *testing.T) {
	ext := tyCurve(t, 3, 2, 0, 0, 1) // y^3 = x^3 + 2
	D := polynomial.CreateBaseDiffOperator("x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	v := tyElem(ext, nil, tyPolyX(3, 2))
	u := tyElem(ext, tyPolyX(-1, 1), tyPolyX(1))
	h := tyMixed(t, v, u, big.NewRat(1, 1), D)
	dlogU := tyMixed(t, tyElem(ext), u, big.NewRat(1, 1), D)

	red, status, why := reduceInfinitePlacePoles(h, basis, D, nil)
	if status != infinitePlaceReductionApplied || red == nil {
		t.Fatalf("reduction status %v (%s), want applied", status, why)
	}
	if red.N != 2 {
		t.Errorf("Schultz bound N = %d, want 2 (v = (2x+3)·y has a pole of order 2 at each place over ∞)", red.N)
	}
	diff := red.Remainder.Add(dlogU.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1))))
	if diff.Rep != nil && !diff.Rep.IsZero() {
		t.Fatalf("remainder %v is not dlog(y+x-1)", red.Remainder)
	}
	dExact, err := red.Exact.Add(v.Scale(polynomial.NewRationalConst(big.NewRat(-1, 1)))).Deriv(D)
	if err != nil {
		t.Fatal(err)
	}
	if dExact.Rep != nil && !dExact.Rep.IsZero() {
		t.Fatalf("exact part %v differs from (2x+3)·y by a non-constant", red.Exact)
	}

	// An integrand with at most simple poles over ∞ is left alone.
	if _, st, _ := reduceInfinitePlacePoles(dlogU, basis, D, nil); st != infinitePlaceReductionNotNeeded {
		t.Fatalf("dlog(y+x-1) has simple poles at infinity; status %v, want not needed", st)
	}

	res, err := IntegrateWithField(h, nil, D, nil)
	if err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	tyAssertExactPrimitive(t, h, res, D)
}

// TestTylujMixedExactPlusLogFamily is the generated family: poly(x)·y^i (i = 1, 2) plus
// c·log(A + B·y + C·y^2) on cubic and quartic curves, each with a pole of order >= 2 at infinity
// in the exact part and a log part whose argument has poles at infinity.
//
// Three members are typed DECLINES today and are accepted as such, never as a wrong answer or a
// verdict: 2·log(y^2 + x·y + 1) on y^3 = x^3 + x + 1, y^4 = x^4 + x + 1 and y^4 = x^4 + 3x^2 + 1 has
// zeros at a place of residue degree 2 over a LINEAR prime (x + 1, resp. x), which the finite
// residue divisor cannot see (the rational-only Puiseux enumeration, Ferratica-q4zy); the
// certified degree check of the full residue divisor rejects the incomplete divisor.
func TestTylujMixedExactPlusLogFamily(t *testing.T) {
	type curve struct {
		name   string
		n      int
		coeffs []int64
		slow   bool // BL_SLOW_TESTS=1 only: the same mathematics, more wall time
	}
	curves := []curve{
		{"y^3=x^3+2", 3, []int64{2, 0, 0, 1}, false},
		{"y^3=x^3+1", 3, []int64{1, 0, 0, 1}, false},
		{"y^3=x^3+x+1", 3, []int64{1, 1, 0, 1}, false},
		{"y^3=x^3-x+3", 3, []int64{3, -1, 0, 1}, true},
		{"y^4=x^4+2", 4, []int64{2, 0, 0, 0, 1}, false},
		{"y^4=x^4+x+1", 4, []int64{1, 1, 0, 0, 1}, true},
		{"y^4=x^4+3x^2+1", 4, []int64{1, 0, 3, 0, 1}, false},
	}
	slowTests := os.Getenv("BL_SLOW_TESTS") == "1"
	type member struct {
		name string
		v    func(*AlgebraicExtension) *AlgebraicFunction
		u    func(*AlgebraicExtension) *AlgebraicFunction
		c    *big.Rat
	}
	members := []member{
		{"(2x+3)y + log(y+x-1)",
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, nil, tyPolyX(3, 2)) },
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, tyPolyX(-1, 1), tyPolyX(1)) },
			big.NewRat(1, 1)},
		{"x^2y^2 + 2log(y^2+xy+1)",
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, nil, nil, tyPolyX(0, 0, 1)) },
			func(e *AlgebraicExtension) *AlgebraicFunction {
				return tyElem(e, tyPolyX(1), tyPolyX(0, 1), tyPolyX(1))
			},
			big.NewRat(2, 1)},
		{"(x+1)y+3y^2 - log(y-2x+1)/2",
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, nil, tyPolyX(1, 1), tyPolyX(3)) },
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, tyPolyX(1, -2), tyPolyX(1)) },
			big.NewRat(-1, 2)},
		{"x^3y + log(y-x+3)",
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, nil, tyPolyX(0, 0, 0, 1)) },
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, tyPolyX(3, -1), tyPolyX(1)) },
			big.NewRat(1, 1)},
		{"xy^2 + log(xy+1)",
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, nil, nil, tyPolyX(0, 1)) },
			func(e *AlgebraicExtension) *AlgebraicFunction { return tyElem(e, tyPolyX(1), tyPolyX(0, 1)) },
			big.NewRat(1, 1)},
	}
	knownDecline := map[string]bool{
		"y^3=x^3+x+1/x^2y^2 + 2log(y^2+xy+1)":    true,
		"y^4=x^4+x+1/x^2y^2 + 2log(y^2+xy+1)":    true,
		"y^4=x^4+3x^2+1/x^2y^2 + 2log(y^2+xy+1)": true,
	}
	// The decline on y^3 = x^3 + x + 1 spends tens of seconds in the pre-existing error-path
	// rebuilds (rebuildMultiOrbitLogPart; 28 s before this change as well) before it declines, so
	// it runs with the slow set; y^4 = x^4 + 3x^2 + 1 keeps the decline covered in about a second.
	slowMember := map[string]bool{
		"y^3=x^3+x+1/x^2y^2 + 2log(y^2+xy+1)": true,
	}
	D := polynomial.CreateBaseDiffOperator("x")
	for _, cv := range curves {
		ext := tyCurve(t, cv.n, cv.coeffs...)
		for _, m := range members {
			name := cv.name + "/" + m.name
			if (cv.slow || slowMember[name]) && !slowTests {
				continue
			}
			t.Run(name, func(t *testing.T) {
				h := tyMixed(t, m.v(ext), m.u(ext), m.c, D)
				res, err := IntegrateWithField(h, nil, D, nil)
				if knownDecline[name] && err != nil {
					if !errors.Is(err, ErrLogPartVerificationFailed) || errors.Is(err, ErrNonElementaryLogPart) {
						t.Fatalf("expected the typed log-part decline, got %v", err)
					}
					return
				}
				if err != nil {
					t.Fatalf("IntegrateWithField: %v", err)
				}
				tyAssertExactPrimitive(t, h, res, D)
			})
		}
	}
}

// TestTylujPartsAloneStillIntegrate: the exact part and the log part of the reported integrand
// on their own.
func TestTylujPartsAloneStillIntegrate(t *testing.T) {
	ext := tyCurve(t, 3, 2, 0, 0, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	v := tyElem(ext, nil, tyPolyX(3, 2))
	u := tyElem(ext, tyPolyX(-1, 1), tyPolyX(1))
	for name, h := range map[string]*AlgebraicFunction{
		"D((2x+3)y)":      tyMixed(t, v, tyElem(ext, tyPolyX(1)), big.NewRat(0, 1), D),
		"D(log(y+x-1))":   tyMixed(t, tyElem(ext), u, big.NewRat(1, 1), D),
		"D(log(y+x-1))/3": tyMixed(t, tyElem(ext), u, big.NewRat(1, 3), D),
	} {
		t.Run(name, func(t *testing.T) {
			res, err := IntegrateWithField(h, nil, D, nil)
			if err != nil {
				t.Fatalf("IntegrateWithField: %v", err)
			}
			tyAssertExactPrimitive(t, h, res, D)
		})
	}
}

// TestTylujResiduesAtInfinitePlaces pins the exact per-place residues at infinity: dlog(y+x-1)
// has residue -1 at every place over ∞ (y + x - 1 has a simple pole at each), and on
// y^4 = x^4 + 3x^2 + 1 the function y^2 + x·y + 1 has a double pole at the places y/x -> 1 and
// y/x -> ±i but is a unit at y/x -> -1, so 2·dlog of it has residues -4, 0, -4.
func TestTylujResiduesAtInfinitePlaces(t *testing.T) {
	D := polynomial.CreateBaseDiffOperator("x")

	ext3 := tyCurve(t, 3, 1, 0, 0, 1) // y^3 = x^3 + 1: places over ∞ of degrees 1 and 2
	h3 := tyMixed(t, tyElem(ext3), tyElem(ext3, tyPolyX(-1, 1), tyPolyX(1)), big.NewRat(1, 1), D)
	res, degs, ok := rationalResiduesAtInfinitePlaces(h3, ext3)
	if !ok {
		t.Fatal("residues at infinity declined on y^3 = x^3 + 1")
	}
	assertRats(t, "y^3=x^3+1", res, []int64{-1, -1})
	if len(degs) != 2 || degs[0]+degs[1] != 3 {
		t.Fatalf("residue degrees %v, want two places of total degree 3", degs)
	}

	ext4 := tyCurve(t, 4, 1, 0, 3, 0, 1)
	h4 := tyMixed(t, tyElem(ext4), tyElem(ext4, tyPolyX(1), tyPolyX(0, 1), tyPolyX(1)), big.NewRat(2, 1), D)
	res4, degs4, ok4 := rationalResiduesAtInfinitePlaces(h4, ext4)
	if !ok4 {
		t.Fatal("residues at infinity declined on y^4 = x^4 + 3x^2 + 1")
	}
	weighted := new(big.Rat)
	nonzero := 0
	for i, r := range res4 {
		weighted.Add(weighted, new(big.Rat).Mul(r, big.NewRat(int64(degs4[i]), 1)))
		if r.Sign() != 0 {
			if r.Cmp(big.NewRat(-4, 1)) != 0 {
				t.Fatalf("residue %v at place %d, want -4 or 0 (residues %v)", r, i, res4)
			}
			nonzero += degs4[i]
		}
	}
	if nonzero != 3 || weighted.Cmp(big.NewRat(-12, 1)) != 0 {
		t.Fatalf("residues %v (degrees %v): want -4 at three geometric points and 0 at one", res4, degs4)
	}

	// A higher-order pole at infinity has no residue VALUE there: decline.
	hBad := tyElem(ext3, nil, tyPolyX(1)) // y dx: a triple pole at each place over ∞
	if _, _, okBad := rationalResiduesAtInfinitePlaces(hBad, ext3); okBad {
		t.Fatal("residues at infinity reported for a differential with a triple pole there")
	}
}

func assertRats(t *testing.T, label string, got []*big.Rat, want []int64) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("%s: got %v, want %v", label, got, want)
	}
	for i := range want {
		if got[i] == nil || got[i].Cmp(big.NewRat(want[i], 1)) != 0 {
			t.Fatalf("%s: got %v, want %v", label, got, want)
		}
	}
}

// TestTylujUnitCompletionAtInfinity: the O-balanced finite generator (y+x-1)/(y-x) has the right
// finite divisor, and the completion adds the unit y - x whose divisor carries the residues at
// infinity; the completed sum reproduces dlog(y+x-1) exactly.
func TestTylujUnitCompletionAtInfinity(t *testing.T) {
	ext := tyCurve(t, 3, 1, 0, 0, 1) // y^3 = x^3 + 1, where y - x is a unit
	D := polynomial.CreateBaseDiffOperator("x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	u := tyElem(ext, tyPolyX(-1, 1), tyPolyX(1))
	h := tyMixed(t, tyElem(ext), u, big.NewRat(1, 1), D)
	unit := tyElem(ext, tyPolyX(0, -1), tyPolyX(1)) // y - x
	unitInv, err := unit.Inv()
	if err != nil {
		t.Fatal(err)
	}
	wrong := []LogTerm{{Coeff: polynomial.NewRationalOne(), Argument: u.Mul(unitInv)}}
	if ok, mismatch, _ := verifyLogPartDerivative(h, wrong, basis, D); ok || !mismatch {
		t.Fatalf("precondition: the O-balanced candidate must NOT verify (ok=%v mismatch=%v)", ok, mismatch)
	}
	completed, ok := completeLogPartWithUnitAtInfinity(h, wrong, basis, D, nil)
	if !ok || len(completed) != 2 {
		t.Fatalf("unit completion declined (ok=%v, %d terms)", ok, len(completed))
	}
	if v, mm, verr := verifyLogPartDerivative(h, completed, basis, D); verr != nil || !v || mm {
		t.Fatalf("completed log part does not verify: %v %v %v", v, mm, verr)
	}
	// A candidate that is ALREADY complete has nothing to complete.
	if _, okDone := completeLogPartWithUnitAtInfinity(h, []LogTerm{{Coeff: polynomial.NewRationalOne(), Argument: u}}, basis, D, nil); okDone {
		t.Fatal("completion reported for terms that already integrate h")
	}
}

// TestTylujResiduePolynomialAtInfinityScale: Schultz eq. (4.11) roots are -r·(x·f)(P). The
// pole denominator of dlog(y+x-1) on y^3 = x^3 + 1 is 2x^3 - 3x^2 + 3x (leading coefficient 2),
// and the sampled polynomial used to have its roots divided by that 2 (root -1/2).
func TestTylujResiduePolynomialAtInfinityScale(t *testing.T) {
	ext := tyCurve(t, 3, 1, 0, 0, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	basis, err := ComputeIntegralBasis(ext)
	if err != nil {
		t.Fatal(err)
	}
	h := tyMixed(t, tyElem(ext), tyElem(ext, tyPolyX(-1, 1), tyPolyX(1)), big.NewRat(1, 1), D)
	R, err := computeResiduePolynomialAtInfinity(h, basis, D, nil)
	if err != nil || R == nil || R.Degree() != 3 {
		t.Fatalf("R_inf = %v, err = %v; want a cubic", R, err)
	}
	at := func(z *big.Rat) *big.Rat {
		v := new(big.Rat)
		for k := 0; k <= R.Degree(); k++ {
			c := getConstantRat(polyOverFieldCoeffAt(R, k))
			term := new(big.Rat).Set(c)
			for i := 0; i < k; i++ {
				term.Mul(term, z)
			}
			v.Add(v, term)
		}
		return v
	}
	if at(big.NewRat(-1, 1)).Sign() != 0 || at(big.NewRat(-1, 2)).Sign() == 0 {
		t.Fatalf("R_inf = %v: want the residue -1 (triple root), not -1/2", R)
	}
}

// TestTylujVerificationFailureIsTypedDecline: the gate's failure is a typed decline that never
// reads as a non-elementary verdict.
func TestTylujVerificationFailureIsTypedDecline(t *testing.T) {
	var err error = &LogPartVerificationError{Reason: "x"}
	wrapped := errors.Join(errors.New("IntegrateLogPart failed"), err)
	if !errors.Is(wrapped, ErrLogPartVerificationFailed) {
		t.Fatal("LogPartVerificationError does not match ErrLogPartVerificationFailed")
	}
	if errors.Is(wrapped, ErrNonElementaryLogPart) {
		t.Fatal("a failed verification must never match the non-elementary sentinel")
	}
}

// TestTylujNonElementaryStaysUndecided: sound negatives. y·dx on y^3 = x^3 + 2 is not elementary
// (Chebyshev: m = 0, n = 3, p = 1/3, and none of p, (m+1)/n, (m+1)/n + p is an integer). The
// reduction peels off x·y/2 and leaves the holomorphic y/(x^3 + 2), and the pipeline must not
// return an elementary answer; at the public level it stays a non-elementary/undecided outcome,
// never "integration failed".
func TestTylujNonElementaryStaysUndecided(t *testing.T) {
	ext := tyCurve(t, 3, 2, 0, 0, 1)
	D := polynomial.CreateBaseDiffOperator("x")
	for name, h := range map[string]*AlgebraicFunction{
		"y":       tyElem(ext, nil, tyPolyX(1)),
		"x^2 + y": tyElem(ext, tyPolyX(0, 0, 1), tyPolyX(1)),
	} {
		t.Run(name, func(t *testing.T) {
			res, err := IntegrateWithField(h, nil, D, nil)
			if err == nil && res != nil && res.IsElementary {
				t.Fatalf("a non-elementary integrand came back elementary: %v + %v", res.RationalPart, res.LogTerms)
			}
			if err != nil && errors.Is(err, ErrLogPartVerificationFailed) {
				t.Fatalf("unexpected failed-verification decline: %v", err)
			}
		})
	}
}

func TestInfinitePlaceReductionAlgebraicScalars(t *testing.T) {
	for _, ext := range []*AlgebraicExtension{tyCurve(t, 2, 2, 0, 1), tyCurve(t, 3, 2, 0, 0, 1)} {

		basis, err := ComputeIntegralBasis(ext)
		if err != nil {
			t.Fatal(err)
		}
		x := mxVarRF("x")
		for _, n := range []int{2, 3} {
			field := polynomial.NewDifferentialField("x")
			a := mxVarRF("a")
			relation := thetaPower("a", n).Sub(polynomial.NewRationalFuncFromInt(2))
			if err := field.AddAlgebraicConstant(relation.Num, "a", 0); err != nil {
				t.Fatal(err)
			}
			D := field.DerivOp
			v := tyElem(ext, nil, tyPolyX(3, 2)).Scale(a.Add(polynomial.NewRationalOne()).Inv())
			u := tyElem(ext, tyPolyX(-1, 1), tyPolyX(1))
			logPart := tyMixed(t, tyElem(ext), u, big.NewRat(1, 1), D).Scale(a)
			dv, err := v.Deriv(D)
			if err != nil {
				t.Fatal(err)
			}
			// A high-degree term vanishes only in the constant field.
			h := dv.Add(logPart).Add(v.Scale(relation.Mul(x).Mul(x)))
			red, status, why := reduceInfinitePlacePoles(h, basis, D, field)
			if status != infinitePlaceReductionApplied || red == nil || red.N != 2 || !decomposesExactly(h, red.Exact, logPart, D, field) {
				t.Fatalf("degree %d: %v %s %+v", n, status, why, red)
			}
			if _, st, _ := reduceInfinitePlacePoles(logPart, basis, D, field); st != infinitePlaceReductionNotNeeded {
				t.Fatalf("degree %d: simple poles changed", n)
			}
			invalid := dv.Scale(relation.Inv())
			if _, st, _ := reduceInfinitePlacePoles(invalid, basis, D, field); st != infinitePlaceReductionDeclined {
				t.Fatalf("degree %d: accepted a zero denominator", n)
			}
		}
	}
}
