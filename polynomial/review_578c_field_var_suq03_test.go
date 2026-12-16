package polynomial

// Ferratica-suq03: PolyOverField arithmetic identified different variables.
//
// resolveFieldVar documented a panic on incompatible variables but swallowed the mismatch and
// returned the first variable, so NewPolyOverFieldVar("x").Add(NewPolyOverFieldVar("y")) was
// 2*x, .Sub was 0 and .Mul was x^2. Add/Sub/Mul normalize their operands first (a constant
// carries Var ""), so a mismatch there is two genuine polynomials in different variables. The
// other operations that combine two polynomials (the Euclidean family, resultants, pseudo-
// division) already refuse the mismatch with an error; the tests below pin that, and cover the
// two places that were still silent: ComposeModXk (it defaulted the result variable to g's
// variable and relabelled h) and the number-field division PolyDivideInK/PolyDivideInKFull.

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func suq03Rat(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }

func suq03Const(n int64) *PolyOverField { return NewPolyOverFieldConst(suq03Rat(n, 1)) }

// suq03Panic runs f and returns the panic message ("" with ok=false when it did not panic).
func suq03Panic(f func()) (msg string, panicked bool) {
	defer func() {
		if r := recover(); r != nil {
			msg = fmt.Sprint(r)
			panicked = true
		}
	}()
	f()
	return "", false
}

// suq03Quad returns v^2 + 1.
func suq03Quad(v string) *PolyOverField {
	x := NewPolyOverFieldVar(v)
	return x.Mul(x).Add(suq03Const(1))
}

func Test578c_suq03_AddSubMulOfDifferentVariablesPanicNamingBoth(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	y := NewPolyOverFieldVar("y")
	zxy := suq03Quad("x")
	zyy := suq03Quad("y")
	ops := []struct {
		name string
		f    func(p, q *PolyOverField)
	}{
		{"Add", func(p, q *PolyOverField) { p.Add(q) }},
		{"Sub", func(p, q *PolyOverField) { p.Sub(q) }},
		{"Mul", func(p, q *PolyOverField) { p.Mul(q) }},
	}
	pairs := []struct {
		name string
		p, q *PolyOverField
		a, b string
	}{
		{"x,y", x, y, "x", "y"},
		{"y,x", y, x, "y", "x"},
		{"x^2+1,y^2+1", zxy, zyy, "x", "y"},
		{"x,t", x, NewPolyOverFieldVar("t"), "x", "t"},
	}
	for _, op := range ops {
		for _, pr := range pairs {
			t.Run(op.name+"/"+pr.name, func(t *testing.T) {
				msg, panicked := suq03Panic(func() { op.f(pr.p, pr.q) })
				if !panicked {
					t.Fatalf("%s of %s and %s must panic: they are polynomials in different variables", op.name, pr.a, pr.b)
				}
				for _, v := range []string{pr.a, pr.b} {
					if !strings.Contains(msg, `"`+v+`"`) {
						t.Errorf("panic message %q does not name variable %q", msg, v)
					}
				}
			})
		}
	}
}

func Test578c_suq03_SameOrConstantOperandsStayCorrect(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	y := NewPolyOverFieldVar("y")
	zero := NewPolyOverFieldZero()
	three := suq03Const(3)
	cases := []struct {
		name string
		got  *PolyOverField
		want string
	}{
		{"x+x", x.Add(x), "2*x"},
		{"x-x", x.Sub(x), "0"},
		{"x*x", x.Mul(x), "x^2"},
		{"const+x", three.Add(x), "x + 3"},
		{"x+const", x.Add(three), "x + 3"},
		{"x-const", x.Sub(three), "x - 3"},
		{"const-x", three.Sub(x), "-x + 3"},
		{"zero+y", zero.Add(y), "y"},
		{"y+zero", y.Add(zero), "y"},
		{"zero-y", zero.Sub(y), "-y"},
		{"y-zero", y.Sub(zero), "y"},
		{"y*const", y.Mul(three), "3*y"},
		{"const*y", three.Mul(y), "3*y"},
		{"y*zero", y.Mul(zero), "0"},
		{"const+const", three.Add(suq03Const(4)), "7"},
		{"(x+1)*(x-1)", x.Add(suq03Const(1)).Mul(x.Sub(suq03Const(1))), "x^2 - 1"},
		{"y*y+y", y.Mul(y).Add(y), "y^2 + y"},
		{"nil+y", (*PolyOverField)(nil).Add(y), "y"},
		{"y+nil", y.Add(nil), "y"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			if got := c.got.String(); got != c.want {
				t.Fatalf("got %q, want %q", got, c.want)
			}
		})
	}
}

// The Euclidean family, resultants and pseudo-division were already guarded (resolveFieldVarErr):
// pin that they report the mismatch as an error and never return a value.
func Test578c_suq03_ErrorReturningOperationsRefuseMixedVariables(t *testing.T) {
	px, py := suq03Quad("x"), suq03Quad("y")
	one := suq03Const(1)
	type op struct {
		name string
		f    func() error
	}
	ops := []op{
		{"PolyDivide", func() error { _, _, err := PolyDivide(px, py); return err }},
		{"PolyPseudoDivide", func() error { _, _, err := PolyPseudoDivide(px, py); return err }},
		{"PolyGCD", func() error { _, err := PolyGCD(px, py); return err }},
		{"PolyExtendedGCD", func() error { _, _, _, err := PolyExtendedGCD(px, py); return err }},
		{"PolyHalfExtendedGCD", func() error { _, _, err := PolyHalfExtendedGCD(px, py); return err }},
		{"PolyExtendedGCDHalfFull", func() error { _, _, _, err := PolyExtendedGCDHalfFull(px, py); return err }},
		{"PolyXGCD", func() error { _, _, _, err := PolyXGCD(px, py); return err }},
		{"PolyModInverse", func() error { _, err := PolyModInverse(px, py); return err }},
		{"PolyLCM", func() error { _, err := PolyLCM(px, py); return err }},
		{"PolyDivideExact", func() error { _, err := PolyDivideExact(px, py); return err }},
		{"Resultant", func() error { _, err := Resultant(px, py); return err }},
		{"SubresultantPRS", func() error { _, err := SubresultantPRS(px, py); return err }},
		{"PolyGCDTuned", func() error { _, err := PolyGCDTuned(px, py); return err }},
		{"ExtendedEuclidean", func() error { _, _, err := ExtendedEuclidean(px, py, one); return err }},
		{"PolyDivideModuloField", func() error { _, _, err := PolyDivideModuloField(px, py, nil); return err }},
		{"PolyGCDModuloField", func() error { _, err := PolyGCDModuloField(px, py, nil); return err }},
		{"PolyDivideInK", func() error { _, _, err := PolyDivideInK(px, py, suq03Quad("a"), "a", "x"); return err }},
		{"PolyDivideInKFull", func() error { _, _, err := PolyDivideInKFull(px, py, suq03Quad("a"), "a", "x"); return err }},
		{"PolyGCDInNumberFieldFull", func() error {
			_, err := PolyGCDInNumberFieldFull(px, py, suq03Quad("a"), "a", "x")
			return err
		}},
	}
	for _, o := range ops {
		t.Run(o.name, func(t *testing.T) {
			var err error
			if msg, panicked := suq03Panic(func() { err = o.f() }); panicked {
				t.Fatalf("%s must report the mismatch as an error, not panic: %s", o.name, msg)
			}
			if err == nil {
				t.Fatalf("%s of polynomials in x and y returned no error", o.name)
			}
			if !strings.Contains(err.Error(), "incompatible field variables") {
				t.Fatalf("%s error %q does not report incompatible variables", o.name, err)
			}
		})
	}
}

// Same-variable and constant operands must be unaffected by the guards.
func Test578c_suq03_GuardedOperationsStillWorkOnCompatibleOperands(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	p := x.Mul(x).Sub(suq03Const(1)) // x^2 - 1
	q := x.Sub(suq03Const(1))        // x - 1
	g, err := PolyGCD(p, q)
	if err != nil || g.String() != "x - 1" {
		t.Fatalf("PolyGCD(x^2-1, x-1) = %v, %v", g, err)
	}
	quo, rem, err := PolyDivide(p, q)
	if err != nil || quo.String() != "x + 1" || !rem.IsZero() {
		t.Fatalf("PolyDivide(x^2-1, x-1) = %v, %v, %v", quo, rem, err)
	}
	// A constant divisor carries Var "" and is compatible with any variable.
	quo, rem, err = PolyDivide(p, suq03Const(2))
	if err != nil || !rem.IsZero() || quo.Degree() != 2 {
		t.Fatalf("PolyDivide(x^2-1, 2) = %v, %v, %v", quo, rem, err)
	}
	// Number-field division with matching variables: x^2+1 by x+1 over Q(a).
	a := NewPolyOverFieldVar("a")
	minPoly := a.Mul(a).Sub(suq03Const(2)) // a^2 - 2
	quo, rem, err = PolyDivideInK(suq03Quad("x"), x.Add(suq03Const(1)), minPoly, "a", "x")
	if err != nil {
		t.Fatalf("PolyDivideInK(x^2+1, x+1) failed: %v", err)
	}
	if quo.String() != "x - 1" || rem.String() != "2" {
		t.Fatalf("PolyDivideInK(x^2+1, x+1) = (%v, %v), want (x - 1, 2)", quo, rem)
	}
	quo, rem, err = PolyDivideInKFull(suq03Quad("x"), x.Add(suq03Const(1)), minPoly, "a", "x")
	if err != nil || quo.String() != "x - 1" || rem.String() != "2" {
		t.Fatalf("PolyDivideInKFull(x^2+1, x+1) = (%v, %v), %v", quo, rem, err)
	}
	// A constant divisor is compatible with a polynomial in any variable.
	if _, _, err := PolyDivideInKFull(suq03Quad("x"), suq03Const(1), minPoly, "a", "x"); err != nil {
		t.Fatalf("PolyDivideInKFull by a constant failed: %v", err)
	}
}

// g(h) mod x^k is a polynomial in h's variable. g's variable is the one h is substituted for, so
// g in x and h in y composed to a polynomial in y; the old default (g's variable) relabelled h
// and then multiplied x by y as if they were the same variable.
func Test578c_suq03_ComposeModXkResultVariableIsHsVariable(t *testing.T) {
	g := suq03Quad("x") // x^2 + 1
	h := NewPolyOverFieldVar("y").Add(NewPolyOverFieldVar("y").Mul(NewPolyOverFieldVar("y")))
	// g(h) = (y + y^2)^2 + 1 = y^4 + 2*y^3 + y^2 + 1.
	cases := []struct {
		k    int
		want string
	}{
		{3, "y^2 + 1"},
		{4, "2*y^3 + y^2 + 1"},
		{5, "y^4 + 2*y^3 + y^2 + 1"},
		{9, "y^4 + 2*y^3 + y^2 + 1"},
	}
	for _, c := range cases {
		t.Run(fmt.Sprintf("k=%d", c.k), func(t *testing.T) {
			got, err := ComposeModXk(g, h, c.k, "")
			if err != nil {
				t.Fatalf("ComposeModXk: %v", err)
			}
			if got.String() != c.want {
				t.Fatalf("g(h) mod y^%d = %q, want %q", c.k, got, c.want)
			}
			// Naming the result variable explicitly gives the same value.
			got, err = ComposeModXk(g, h, c.k, "y")
			if err != nil || got.String() != c.want {
				t.Fatalf("ComposeModXk(..., %q) = %v, %v; want %q", "y", got, err, c.want)
			}
		})
	}
	// A truncation variable that is not h's variable would relabel h: refuse it.
	_, err := ComposeModXk(g, h, 4, "x")
	if err == nil || !strings.Contains(err.Error(), `"y"`) || !strings.Contains(err.Error(), `"x"`) {
		t.Fatalf("ComposeModXk with truncation variable x on h in y must error naming both, got %v", err)
	}
	// A constant h has no variable of its own: any truncation variable is fine.
	got, err := ComposeModXk(g, suq03Const(2), 3, "")
	if err != nil || got.String() != "5" {
		t.Fatalf("g(2) mod x^3 = %v, %v; want 5", got, err)
	}
	// Same variable throughout (the pre-existing use) is unchanged.
	gx := suq03Quad("x")
	hx := NewPolyOverFieldVar("x").Add(NewPolyOverFieldVar("x").Mul(NewPolyOverFieldVar("x")))
	got, err = ComposeModXk(gx, hx, 4, "x")
	if err != nil || got.String() != "2*x^3 + x^2 + 1" {
		t.Fatalf("g(h) mod x^4 = %v, %v", got, err)
	}
}

// differentiateRealLogParts converted the numerator and the denominator of each log argument to a
// PolyOverField on that PolyMV's own main variable, and multiplied them. For an argument whose
// numerator has the constant y1 as main variable and whose denominator is a polynomial in x, that
// multiplied a polynomial in y1 by one in x; PolyOverField.Mul identified the two variables, so the
// derivative of the log part was computed with y1 read as x. The production caller was
// ApplyRiobooSimplification, reached by integrating sqrt(quadratic) integrands
// (TestAlgebraicSqrtQuadraticCorrectness); with the mismatch now refused it panicked. The sum is
// formed in the multivariate rational function instead.
func Test578c_suq03_RealLogPartsOfMixedVariableArguments(t *testing.T) {
	x := NewPolyVar("x")
	y1 := NewPolyVar("y1")
	one := NewPolyConst(big.NewRat(1, 1))
	D := NewDifferentialField("x").DerivOp
	cases := []struct {
		name     string
		num, den *PolyMV
	}{
		{"(y1*x+1)/(x^2+1)", y1.Mul(x).Add(one), x.Mul(x).Add(one)},
		{"(y1+x)/(x^2+1)", y1.Add(x), x.Mul(x).Add(one)},
		{"(x^2+1)/(y1*x+1)", x.Mul(x).Add(one), y1.Mul(x).Add(one)},
		{"(y1^2*x+x)/(x+y1)", y1.Mul(y1).Mul(x).Add(x), x.Add(y1)},
		{"y1*x/(x^2+y1)", y1.Mul(x), x.Mul(x).Add(y1)},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			arg := NewRationalFunc(c.num, c.den)
			coeff := NewRationalConst(big.NewRat(3, 2))
			n, d, err := differentiateRealLogParts([]*RealLogTerm{{Coeff: coeff, Arg: arg}}, D)
			if err != nil {
				t.Fatalf("differentiateRealLogParts: %v", err)
			}
			got, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
			if err != nil || got == nil {
				t.Fatalf("could not read the result as a rational function: %v", err)
			}
			// c * D(v) / v with D(x) = 1 and D(y1) = 0, formed independently of PolyOverField.
			want := coeff.Mul(D.DerivRationalFunc(arg)).Div(arg)
			if diff := got.Sub(want).Simplify(); diff == nil || !diff.IsZero() {
				t.Fatalf("D(%s log %s) = %s, want %s", coeff, arg, got, want)
			}
		})
	}
	// Two terms: the sum is the sum of the terms.
	a1 := NewRationalFunc(y1.Mul(x).Add(one), x.Mul(x).Add(one))
	a2 := NewRationalFunc(x.Add(y1), one)
	parts := []*RealLogTerm{{Coeff: NewRationalConst(big.NewRat(1, 1)), Arg: a1}, {Coeff: NewRationalConst(big.NewRat(-2, 1)), Arg: a2}}
	n, d, err := differentiateRealLogParts(parts, D)
	if err != nil {
		t.Fatal(err)
	}
	got, err := polyOverFieldFracToRationalFuncMultivariate(n, d)
	if err != nil {
		t.Fatal(err)
	}
	want := D.DerivRationalFunc(a1).Div(a1).Add(NewRationalConst(big.NewRat(-2, 1)).Mul(D.DerivRationalFunc(a2)).Div(a2))
	if diff := got.Sub(want).Simplify(); diff == nil || !diff.IsZero() {
		t.Fatalf("two-term derivative = %s, want %s", got, want)
	}
	// The end-to-end integrand that panicked (TestAlgebraicSqrtQuadraticCorrectness).
	out, ierr := IntegrateString("arctan(x+sqrt(1-x^2))", "x")
	if ierr != nil {
		t.Fatalf("IntegrateString(arctan(x+sqrt(1-x^2))): %v", ierr)
	}
	if strings.TrimSpace(out) == "" || IsNoElementaryAnswerOutput(out) {
		t.Fatalf("expected an elementary primitive, got %q", out)
	}
}
