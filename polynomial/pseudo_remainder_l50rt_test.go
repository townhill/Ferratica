package polynomial

import (
	"math/big"
	"runtime"
	"testing"
)

// Ferratica-l50rt: the subresultant PRS reads only the pseudo-remainder of each step
// (Bronstein, Symbolic Integration I, algorithm SubResultant, printed p.24), so it now calls the
// remainder-only entry points. They skip one piece of work, the pseudo-quotient b^deg(A) * A of
// a divisor of degree 0, whose pseudo-remainder is 0 by definition (p.9). On RUBI 4.3.4 line 50
// that quotient, formed in the last step of every PRS that ends at a constant, took 1.2 s of
// each 2 s residue-interpolation node.

func l50rtRat(p *PolyMV) *RationalFunc { return NewRationalFunc(p, polyOne) }

func l50rtInt(k int64) *PolyMV { return NewPolyConst(big.NewRat(k, 1)) }

// l50rtPoly is sum_i coeffs[i] * v^i (a nil coefficient is 0).
func l50rtPoly(v string, coeffs ...*PolyMV) *PolyOverField {
	out := NewPolyOverFieldZero()
	for i, c := range coeffs {
		if c == nil {
			continue
		}
		out = out.Add(NewPolyOverFieldMonomial(v, l50rtRat(c), i))
	}
	return out
}

// l50rtDense is (1 + a + b + c)^k, a coefficient with C(k+3, 3) terms.
func l50rtDense(k int) *PolyMV {
	return polyMVPow(polyOne.Add(NewPolyVar("a")).Add(NewPolyVar("b")).Add(NewPolyVar("c")), k)
}

func l50rtSame(p, q *PolyOverField) bool {
	if p == nil || q == nil {
		return p == q
	}
	return normalizePolyOverFieldInput(p.Sub(q)).IsZero()
}

func l50rtSameErr(e1, e2 error) bool {
	if e1 == nil || e2 == nil {
		return e1 == e2
	}
	return e1.Error() == e2.Error()
}

type l50rtDivisionCase struct {
	name    string
	A, B    *PolyOverField
	maxWork int
}

func l50rtDivisionCases() []l50rtDivisionCase {
	a, b, c := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c")
	dense := l50rtDense(3)
	// The coefficient of the existing structural work-guard tests: 1 + w + 2w^2 + ... + 8w^8.
	wide := polyOne
	for i := int64(1); i <= 8; i++ {
		wide = wide.Add(polyMVPow(NewPolyVar("w"), int(i)).Mul(l50rtInt(i)))
	}
	return []l50rtDivisionCase{
		// Degree-0 divisors: the remainder is 0 and the quotient is what the remainder path skips.
		{name: "parametric constant divisor", A: l50rtPoly("z", a, b, c, polyOne), B: l50rtPoly("z", a.Add(b))},
		{name: "rational-function constant divisor", A: l50rtPoly("z", polyOne, a.Mul(b), nil, c),
			B: NewPolyOverFieldConst(NewRationalFunc(a.Sub(b), c.Add(polyOne)))},
		{name: "dense constant divisor", A: l50rtPoly("z", dense, a, dense, b, dense), B: l50rtPoly("z", dense)},
		{name: "constant dividend, constant divisor", A: l50rtPoly("z", a), B: l50rtPoly("z", b.Add(l50rtInt(2)))},
		// Divisors of positive degree: the remainder path is the full division.
		{name: "linear divisor", A: l50rtPoly("z", a, b, c, polyOne), B: l50rtPoly("z", b, a)},
		{name: "quadratic divisor", A: l50rtPoly("z", dense, a, nil, b, c, polyOne), B: l50rtPoly("z", c, polyOne, a)},
		{name: "dividend of lower degree", A: l50rtPoly("z", a, b), B: l50rtPoly("z", polyOne, nil, c)},
		{name: "zero dividend", A: NewPolyOverFieldZero(), B: l50rtPoly("z", a, polyOne)},
		{name: "zero divisor", A: l50rtPoly("z", a, polyOne), B: NewPolyOverFieldZero()},
		// The coefficient-work guard declines the same way on both paths.
		{name: "work guard", A: l50rtPoly("z", nil, nil, wide), B: l50rtPoly("z", polyOne, wide), maxWork: 4},
		{name: "work guard, constant divisor", A: l50rtPoly("z", nil, nil, wide), B: l50rtPoly("z", wide), maxWork: 4},
	}
}

// The remainder entry points return the remainder and the error of the full division, with the
// same field-work charges, on every case: degree-0 divisors, positive-degree divisors, the
// degenerate inputs and the coefficient-work decline.
func TestPseudoRemainderMatchesPseudoDivision(t *testing.T) {
	plain := NewDifferentialField("z")
	withConstant := NewDifferentialField("z")
	s := NewPolyVar("s")
	if err := withConstant.AddAlgebraicConstant(s.Mul(s).Sub(l50rtInt(2)), "s", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	fields := []struct {
		name  string
		field *DifferentialField
	}{{"nil field", nil}, {"plain field", plain}, {"field with sqrt(2)", withConstant}}

	for _, tc := range l50rtDivisionCases() {
		t.Run(tc.name, func(t *testing.T) {
			_, wantRem, wantErr := polyPseudoDivideWithCoefficientWorkLimit(tc.A, tc.B, tc.maxWork)
			gotRem, gotErr := polyPseudoRemainderWithCoefficientWorkLimit(tc.A, tc.B, tc.maxWork)
			if !l50rtSameErr(gotErr, wantErr) || !l50rtSame(gotRem, wantRem) {
				t.Fatalf("coefficient-work path: remainder %v err %v, division gives %v err %v", gotRem, gotErr, wantRem, wantErr)
			}
			for _, f := range fields {
				const limit = 1 << 30
				divMeter, remMeter := newFieldWorkMeter(limit), newFieldWorkMeter(limit)
				_, wantRem, wantErr := polyPseudoDivideWithFieldBudgets(tc.A, tc.B, f.field, tc.maxWork, divMeter)
				gotRem, gotErr := polyPseudoRemainderWithFieldBudgets(tc.A, tc.B, f.field, tc.maxWork, remMeter)
				if !l50rtSameErr(gotErr, wantErr) || !l50rtSame(gotRem, wantRem) {
					t.Fatalf("%s: remainder %v err %v, division gives %v err %v", f.name, gotRem, gotErr, wantRem, wantErr)
				}
				if remMeter.spent != divMeter.spent || remMeter.tripped != divMeter.tripped {
					t.Fatalf("%s: the remainder path charged %d (tripped %v), the division %d (tripped %v)",
						f.name, remMeter.spent, remMeter.tripped, divMeter.spent, divMeter.tripped)
				}
			}
		})
	}
}

// The division still returns the pseudo-quotient of a degree-0 divisor, b^deg(A) * A, so callers
// that read it are unaffected.
func TestPseudoDivisionByConstantStillFormsQuotient(t *testing.T) {
	a, b := NewPolyVar("a"), NewPolyVar("b")
	A := l50rtPoly("z", a, b, polyOne)
	beta := a.Add(b)
	B := l50rtPoly("z", beta)
	want := A.Mul(NewPolyOverFieldConst(l50rtRat(polyMVPow(beta, 2))))
	for _, f := range []*DifferentialField{nil, NewDifferentialField("z")} {
		q, r, err := polyPseudoDivideWithFieldBudgets(A, B, f, 0, newFieldWorkMeter(1<<30))
		if err != nil || !l50rtSame(q, want) || !r.IsZero() {
			t.Fatalf("field %v: quotient %v remainder %v err %v; want quotient %v, remainder 0", f != nil, q, r, err, want)
		}
	}
}

// Resultants whose PRS ends at a nonzero constant, against their closed forms. Every one takes
// the remainder-only step on its last, degree-0 remainder.
func TestResultantWithConstantLastRemainderClosedForms(t *testing.T) {
	a, b, c := NewPolyVar("a"), NewPolyVar("b"), NewPolyVar("c")
	cases := []struct {
		name string
		A, B *PolyOverField
		want *PolyMV
	}{
		// prod over the roots alpha of A of B(alpha).
		{"Res(z - a, z - b) = a - b", l50rtPoly("z", a.Neg(), polyOne), l50rtPoly("z", b.Neg(), polyOne), a.Sub(b)},
		{"Res(z^2 + a, z + b) = b^2 + a", l50rtPoly("z", a, nil, polyOne), l50rtPoly("z", b, polyOne), b.Mul(b).Add(a)},
		{"Res(z^2 + bz + a, 2z + b) = 4a - b^2", l50rtPoly("z", a, b, polyOne), l50rtPoly("z", b, l50rtInt(2)),
			a.Mul(l50rtInt(4)).Sub(b.Mul(b))},
		// Res(f, f') = -disc(f) for a monic cubic: 4a^3 + 27b^2.
		{"Res(z^3 + az + b, 3z^2 + a)", l50rtPoly("z", b, a, nil, polyOne), l50rtPoly("z", a, nil, l50rtInt(3)),
			polyMVPow(a, 3).Mul(l50rtInt(4)).Add(b.Mul(b).Mul(l50rtInt(27)))},
		// Res(z^2 - a, z^2 - b) = prod (alpha^2 - b) over alpha = ±sqrt(a): (a - b)^2.
		{"Res(z^2 - a, z^2 - b) = (a - b)^2", l50rtPoly("z", a.Neg(), nil, polyOne), l50rtPoly("z", b.Neg(), nil, polyOne),
			polyMVPow(a.Sub(b), 2)},
		// Res(z^2 + c, a z + b) = a^2 * prod (alpha + b/a) = b^2 + a^2 c.
		{"Res(z^2 + c, az + b) = b^2 + a^2 c", l50rtPoly("z", c, nil, polyOne), l50rtPoly("z", b, a),
			b.Mul(b).Add(a.Mul(a).Mul(c))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			want := NewPolyOverFieldConst(l50rtRat(tc.want))
			for _, route := range []struct {
				name string
				run  func() (*PolyOverField, error)
			}{
				{"Resultant", func() (*PolyOverField, error) { return Resultant(tc.A, tc.B) }},
				{"ResultantWithField", func() (*PolyOverField, error) {
					return ResultantWithField(tc.A, tc.B, NewDifferentialField("z"))
				}},
				{"ResultantWithFieldBudgets", func() (*PolyOverField, error) {
					return ResultantWithFieldBudgets(tc.A, tc.B, NewDifferentialField("z"), 1<<20, 1<<20)
				}},
			} {
				got, err := route.run()
				if err != nil || !l50rtSame(got, want) {
					t.Fatalf("%s: got %v (err %v), want %v", route.name, got, err, want)
				}
			}
		})
	}
}

// What the remainder path saves: the pseudo-quotient of a dense degree-0 divisor. The ceiling is
// on allocated bytes, which do not depend on the machine's load. The division by
// (1+a+b+c)^3 of a sextic with coefficients (1+a+b+c)^2 forms b^6 * A, seven coefficients of
// C(23, 3) = 1771 terms each; the remainder allocates next to nothing.
func TestPseudoRemainderByConstantDoesNotFormQuotient(t *testing.T) {
	coeff := l50rtDense(2)
	A := l50rtPoly("z", coeff, coeff, coeff, coeff, coeff, coeff, coeff)
	B := l50rtPoly("z", l50rtDense(3))
	measure := func(run func()) uint64 {
		var before, after runtime.MemStats
		runtime.GC()
		runtime.ReadMemStats(&before)
		run()
		runtime.ReadMemStats(&after)
		return after.TotalAlloc - before.TotalAlloc
	}
	for _, f := range []*DifferentialField{nil, NewDifferentialField("z")} {
		var rem *PolyOverField
		var err error
		remBytes := measure(func() { rem, err = polyPseudoRemainderWithFieldBudgets(A, B, f, 0, newFieldWorkMeter(1<<40)) })
		if err != nil || !rem.IsZero() {
			t.Fatalf("field %v: remainder %v err %v, want 0", f != nil, rem, err)
		}
		divBytes := measure(func() { _, _, err = polyPseudoDivideWithFieldBudgets(A, B, f, 0, newFieldWorkMeter(1<<40)) })
		if err != nil {
			t.Fatalf("field %v: division: %v", f != nil, err)
		}
		t.Logf("field %v: remainder %d bytes, division %d bytes", f != nil, remBytes, divBytes)
		if divBytes < 1<<20 {
			t.Fatalf("field %v: the division allocated only %d bytes: the fixture no longer forms a large quotient", f != nil, divBytes)
		}
		if remBytes*50 > divBytes {
			t.Errorf("field %v: the remainder allocated %d bytes, more than 1/50 of the division's %d: it forms the quotient again",
				f != nil, remBytes, divBytes)
		}
	}
}
