package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

// Ferratica-6nbz4. Tests for nested_tower_transport.go on results that carry logarithms.
// A result with logarithms comes back from the curve unchecked by the service (its certificate is the
// curve's), so the transport itself is tested here against an independent exact check: the result is
// built on the curve, transported, and differentiated in the tower ring.

// nestedTowerTransportCase is a tower with an antiderivative g + c1*log(v1) + c2*log(v2) written in its
// own generators, and the derivative f of that antiderivative.
type nestedTowerTransportCase struct {
	rep        *nestedTowerRepresentation
	g          *RationalFunc
	v1, v2     *PolyMV
	c1, c2     *RationalFunc
	fNum, fDen *PolyOverField
}

func newNestedTowerTransportCase(t *testing.T, expr string) *nestedTowerTransportCase {
	t.Helper()
	rep, _ := nestedTowerMustRepresent(t, expr)
	D := rep.source.DerivOp
	x, theta := NewPolyVar("x"), NewPolyVar(rep.block.theta.Var)
	low, top := NewPolyVar(rep.block.gens[0].Var), NewPolyVar(rep.topVar())
	c := &nestedTowerTransportCase{
		rep: rep,
		// The denominator x + low involves an algebraic generator: on the curve it is a polynomial
		// in Y that the transport must prove a unit.
		g:  NewRationalFunc(top.Mul(low).Add(theta), x.Add(low)),
		v1: top.Add(x),
		v2: low.Mul(top).Add(polyOne),
		c1: NewRationalConst(big.NewRat(3, 1)),
		c2: NewRationalConst(big.NewRat(-1, 2)),
	}
	term := func(coeff *RationalFunc, v *PolyMV) *RationalFunc {
		vr := NewRationalFunc(v, polyOne)
		return coeff.Mul(D.DerivRationalFunc(vr)).Div(vr)
	}
	f := D.DerivRationalFunc(c.g).Add(term(c.c1, c.v1)).Add(term(c.c2, c.v2))
	c.fNum, c.fDen = nestedTowerTestOverTop(t, rep, f)
	return c
}

// onCurve builds the curve's result for g + sum coeff_i*log(arg_i): every part through psi.
func (c *nestedTowerTransportCase) onCurve(coeffs []*RationalFunc, args []*PolyMV) *IntegrationResult {
	res := &IntegrationResult{
		IsElementary:             true,
		CertifiedInFunctionField: true,
		RationalPartNum:          c.rep.towerToCurvePoly(c.g.Num),
		RationalPartDen:          c.rep.towerToCurvePoly(c.g.Den),
	}
	for i, v := range args {
		res.LogParts = append(res.LogParts, LogPart{CoeffPoly: NewPolyOverFieldConst(coeffs[i]), ArgPoly: c.rep.towerToCurvePoly(v)})
	}
	return res
}

// curveFraction is psi(num)/psi(den) as a fraction in the curve's symbols. The images may have
// denominators in k(theta) (the reducible control's do); they are scalars and go to either side.
func (c *nestedTowerTransportCase) curveFraction(t *testing.T, num, den *PolyMV) *RationalFunc {
	t.Helper()
	r, err := polyOverFieldFracToRationalFuncMultivariate(c.rep.towerToCurvePoly(num), c.rep.towerToCurvePoly(den))
	if err != nil {
		t.Fatalf("curve image of %s over %s: %v", num.String(), den.String(), err)
	}
	return r
}

// equalsInTower reports whether got = num/den in the tower ring, by cross multiplication (den and the
// denominator of got are units there).
func (c *nestedTowerTransportCase) equalsInTower(got *RationalFunc, num, den *PolyMV) bool {
	return towerElemIsZero(c.rep.tower.fromPolyMV(got.Num.Mul(den).Sub(num.Mul(got.Den))))
}

var nestedTowerTransportTowers = []string{
	"sqrt(x+sqrt(x+log(x)))",
	"sqrt(x+sqrt(x+exp(x)))",
	"(x+sqrt(x+log(x)))^(1/3)",
	"sqrt(exp(x)+sqrt(x+log(x)))",
	"sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x", // the reducible control: a product of two fields
}

// A rational part with an algebraic denominator and two logarithms, built on the curve, come back as
// an antiderivative of the tower's integrand: the transported result is differentiated in the tower
// ring. A result built with a wrong logarithm does not pass the same check, so the check reads what
// the transport returned.
func TestNestedTowerTransportOfLogTerms6nbz4(t *testing.T) {
	for _, expr := range nestedTowerTransportTowers {
		t.Run(expr, func(t *testing.T) {
			c := newNestedTowerTransportCase(t, expr)
			moved, err := c.rep.transportResult(c.onCurve([]*RationalFunc{c.c1, c.c2}, []*PolyMV{c.v1, c.v2}))
			if err != nil {
				t.Fatalf("transport: %v", err)
			}
			if !moved.IsElementary || !moved.CertifiedInFunctionField || len(moved.LogParts) != 2 {
				t.Fatalf("transported result lost its verdict or a term: %+v", moved)
			}
			for _, lp := range moved.LogParts {
				if polyOverFieldDependsOnVar(lp.ArgPoly, c.rep.curveVar) || lp.ArgPoly.Var != c.rep.topVar() {
					t.Fatalf("log argument %s is not written over the tower's top generator %s", lp.ArgPoly.String(), c.rep.topVar())
				}
			}
			if ok, why := c.rep.verifyResultInTowerRing(moved, c.fNum, c.fDen); !ok {
				t.Fatalf("the transported result is not an antiderivative in the tower ring: %s", why)
			}
			for name, wrong := range map[string]*IntegrationResult{
				"argument":    c.onCurve([]*RationalFunc{c.c1, c.c2}, []*PolyMV{c.v2, c.v2}),
				"coefficient": c.onCurve([]*RationalFunc{c.c2, c.c2}, []*PolyMV{c.v1, c.v2}),
				"missing log": c.onCurve([]*RationalFunc{c.c1}, []*PolyMV{c.v1}),
			} {
				movedWrong, err := c.rep.transportResult(wrong)
				if err != nil {
					t.Fatalf("transport of the wrong %s: %v", name, err)
				}
				if ok, why := c.rep.verifyResultInTowerRing(movedWrong, c.fNum, c.fDen); ok || !strings.Contains(why, "differs from the integrand") {
					t.Fatalf("wrong %s accepted or misreported: ok=%v (%q)", name, ok, why)
				}
			}
		})
	}
}

// A root-sum term, the sum over s(z) = 0 of z*log(v1 + z*v2): the summation variable is a scalar for
// phi. The coefficient polynomial is kept as it is, and the argument comes back as v1 + z*v2 in the
// tower ring with z carried along.
func TestNestedTowerTransportOfRootSumTerm6nbz4(t *testing.T) {
	for _, expr := range nestedTowerTransportTowers {
		t.Run(expr, func(t *testing.T) {
			c := newNestedTowerTransportCase(t, expr)
			z := NewPolyVar("z")
			sOfZ, err := PolyMVToPolyOverFieldSafe(z.Mul(z).Sub(nestedTowerTestRat(2, 1)), "z")
			if err != nil {
				t.Fatalf("s(z): %v", err)
			}
			arg := c.v1.Add(z.Mul(c.v2))
			res := c.onCurve(nil, nil)
			res.LogParts = []LogPart{{CoeffPoly: sOfZ, ArgPoly: c.rep.towerToCurvePoly(arg)}}
			moved, err := c.rep.transportResult(res)
			if err != nil {
				t.Fatalf("transport: %v", err)
			}
			lp := moved.LogParts[0]
			got, err := polyOverFieldToRationalFuncMultivariate(lp.ArgPoly)
			if err != nil {
				t.Fatalf("transported argument: %v", err)
			}
			if !c.equalsInTower(got, arg, polyOne) || !rationalFuncDependsOnVar(got, "z") {
				t.Fatalf("argument came back as %s, want %s", lp.ArgPoly.String(), arg.String())
			}
			if lp.CoeffPoly != sOfZ || rationalFuncDependsOnVar(got, c.rep.curveVar) {
				t.Fatalf("coefficient polynomial changed, or the curve generator survives: %s, %s", lp.CoeffPoly.String(), lp.ArgPoly.String())
			}
		})
	}
}

// Real logarithm and arctangent terms, the non-elementary remainder and the display substitutions:
// arguments go through phi (compared in the tower ring with the element they were built from),
// coefficients and flags are kept, and the substitution map is a copy.
func TestNestedTowerTransportOfRealTermsAndRemainder6nbz4(t *testing.T) {
	for _, expr := range nestedTowerTransportTowers {
		t.Run(expr, func(t *testing.T) {
			c := newNestedTowerTransportCase(t, expr)
			two := NewRationalConst(big.NewRat(2, 1))
			res := c.onCurve(nil, nil)
			res.RealLogParts = []*RealLogTerm{{Coeff: two, Arg: c.curveFraction(t, c.v1, c.v2)}, nil}
			res.ArctanParts = []*RealLogTerm{{Coeff: c.c2, Arg: c.curveFraction(t, c.v2, c.v1), IsArctan: true}}
			res.NonElementaryPart = c.curveFraction(t, c.v1, c.g.Den)
			res.VarSubstitutions = map[string]string{"z": "r"}

			moved, err := c.rep.transportResult(res)
			if err != nil {
				t.Fatalf("transport: %v", err)
			}
			if len(moved.RealLogParts) != 1 || len(moved.ArctanParts) != 1 {
				t.Fatalf("terms: %d real logarithms and %d arctangents, want 1 and 1", len(moved.RealLogParts), len(moved.ArctanParts))
			}
			realLog, atan := moved.RealLogParts[0], moved.ArctanParts[0]
			if !realLog.Coeff.Sub(two).IsZero() || realLog.IsArctan || !c.equalsInTower(realLog.Arg, c.v1, c.v2) {
				t.Fatalf("real logarithm came back as %s*log(%s)", realLog.Coeff.String(), realLog.Arg.String())
			}
			if !atan.Coeff.Sub(c.c2).IsZero() || !atan.IsArctan || !c.equalsInTower(atan.Arg, c.v2, c.v1) {
				t.Fatalf("arctangent came back as %s*atan(%s), IsArctan=%v", atan.Coeff.String(), atan.Arg.String(), atan.IsArctan)
			}
			if !c.equalsInTower(moved.NonElementaryPart, c.v1, c.g.Den) {
				t.Fatalf("remainder came back as %s", moved.NonElementaryPart.String())
			}
			if rationalFuncDependsOnVar(realLog.Arg, c.rep.curveVar) || rationalFuncDependsOnVar(moved.NonElementaryPart, c.rep.curveVar) {
				t.Fatalf("the curve generator %s survives the transport", c.rep.curveVar)
			}
			// The input is not modified, and the substitutions are a copy.
			if !rationalFuncDependsOnVar(res.RealLogParts[0].Arg, c.rep.curveVar) {
				t.Fatalf("the curve result's own term was rewritten")
			}
			moved.VarSubstitutions["z"] = "changed"
			if res.VarSubstitutions["z"] != "r" {
				t.Fatalf("the substitutions are shared with the curve result")
			}
		})
	}
}

// What the transport does not map is an error, which the hook treats as "not handled": never a
// result with a part left on the curve.
func TestNestedTowerTransportRefusals6nbz4(t *testing.T) {
	c := newNestedTowerTransportCase(t, "sqrt(x+sqrt(x+log(x)))")
	onCurveVar := NewRationalFunc(NewPolyVar(c.rep.curveVar), polyOne)
	low := NewPolyVar(c.rep.block.gens[0].Var)
	sqrt2 := NewAlgebraicNumber(NewPolyVar("a").Mul(NewPolyVar("a")).Sub(nestedTowerTestRat(2, 1)), NewPolyVar("a"), 0)
	cases := map[string]struct {
		edit func(res *IntegrationResult)
		want string
	}{
		"exp-weighted log part": {func(res *IntegrationResult) { res.ExpLogParts = []ExpLogPart{{}} }, "does not map"},
		"working integrand":     {func(res *IntegrationResult) { res.WorkingNum = NewPolyOverFieldZero() }, "does not map"},
		"algebraic-number coefficient": {func(res *IntegrationResult) {
			res.LogParts = []LogPart{{AlgebraicCoeff: sqrt2, ArgPoly: c.rep.towerToCurvePoly(c.v1)}}
		}, "algebraic-number coefficient"},
		"log coefficient on the curve": {func(res *IntegrationResult) {
			res.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldConst(onCurveVar), ArgPoly: c.rep.towerToCurvePoly(c.v1)}}
		}, "log coefficient involves the curve generator"},
		"real coefficient on the curve": {func(res *IntegrationResult) {
			res.RealLogParts = []*RealLogTerm{{Coeff: onCurveVar, Arg: c.curveFraction(t, c.v1, c.v2)}}
		}, "coefficient involves the curve generator"},
		"tower generator in a curve polynomial": {func(res *IntegrationResult) {
			res.NonElementaryPart = NewRationalFunc(NewPolyVar(c.rep.curveVar).Mul(low), polyOne)
		}, "involves a generator of the tower"},
	}
	for name, tc := range cases {
		t.Run(name, func(t *testing.T) {
			res := c.onCurve(nil, nil)
			tc.edit(res)
			if moved, err := c.rep.transportResult(res); err == nil || moved != nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want an error naming %q, got result %v, error %v", tc.want, moved, err)
			}
		})
	}
	if moved, err := c.rep.transportResult(nil); err == nil || moved != nil {
		t.Fatalf("a missing result was transported: %v, %v", moved, err)
	}
}

// On the reducible control the tower ring is K0(y2) x K0(y2), and y3 - (x + y2) vanishes on one
// component: it is a zero divisor, so a fraction over it is refused, in the rational part and in a
// real term alike. The same element as a NUMERATOR is transported.
func TestNestedTowerTransportRefusesZeroDivisorDenominators6nbz4(t *testing.T) {
	c := newNestedTowerTransportCase(t, "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x")
	x := NewPolyVar("x")
	low, top := NewPolyVar(c.rep.block.gens[0].Var), NewPolyVar(c.rep.topVar())
	zeroDivisor := top.Sub(x.Add(low))
	if c.rep.isTowerUnit(zeroDivisor) {
		t.Fatalf("%s was proved a unit of the reducible tower ring", zeroDivisor.String())
	}

	overIt := c.onCurve(nil, nil)
	overIt.RationalPartNum = c.rep.towerToCurvePoly(polyOne)
	overIt.RationalPartDen = c.rep.towerToCurvePoly(zeroDivisor)
	if moved, err := c.rep.transportResult(overIt); err == nil || moved != nil || !strings.Contains(err.Error(), "not invertible modulo F") {
		t.Fatalf("rational part over a zero divisor: result %v, error %v", moved, err)
	}

	realTerm := c.onCurve(nil, nil)
	realTerm.RealLogParts = []*RealLogTerm{{Coeff: rationalOne, Arg: c.curveFraction(t, c.v1, zeroDivisor)}}
	if moved, err := c.rep.transportResult(realTerm); err == nil || moved != nil || !strings.Contains(err.Error(), "not proved invertible modulo F") {
		t.Fatalf("real term over a zero divisor: result %v, error %v", moved, err)
	}

	asNumerator := c.onCurve(nil, nil)
	asNumerator.RationalPartNum = c.rep.towerToCurvePoly(zeroDivisor)
	asNumerator.RationalPartDen = c.rep.towerToCurvePoly(polyOne)
	moved, err := c.rep.transportResult(asNumerator)
	if err != nil {
		t.Fatalf("a zero divisor as numerator was refused: %v", err)
	}
	got, err := polyOverFieldFracToRationalFuncMultivariate(moved.RationalPartNum, moved.RationalPartDen)
	if err != nil || !c.equalsInTower(got, zeroDivisor, polyOne) {
		t.Fatalf("numerator came back as %v (err %v), want %s", got, err, zeroDivisor.String())
	}
}

// The ARGUMENT of a logarithm must be a unit too. On the reducible control y3 - (x + y2) is zero on the
// component y3 = x + y2, where its logarithm is not a function: a result with that term is refused in
// each of the three places a logarithm can sit, and so is a product with it. An arctangent of the same
// element is defined (1 + v^2 is 1 on one component and 1 + 4*(x+y2)^2 on the other) and is transported;
// an arctangent of an element with 1 + v^2 = 0 on a component is not. The tower-ring check of the legacy
// path refuses the same logarithm, by its own unit proof.
func TestNestedTowerTransportRefusesZeroDivisorLogArguments6nbz4(t *testing.T) {
	c := newNestedTowerTransportCase(t, "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x")
	x := NewPolyVar("x")
	low, top := NewPolyVar(c.rep.block.gens[0].Var), NewPolyVar(c.rep.topVar())
	zeroDivisor := top.Sub(x.Add(low))
	const refused = "not proved invertible modulo F"
	logOf := func(v *PolyMV) *IntegrationResult {
		res := c.onCurve(nil, nil)
		res.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: c.rep.towerToCurvePoly(v)}}
		return res
	}
	realTerm := func(num, den *PolyMV, isArctan bool) *IntegrationResult {
		res := c.onCurve(nil, nil)
		res.RealLogParts = []*RealLogTerm{{Coeff: rationalOne, Arg: c.curveFraction(t, num, den), IsArctan: isArctan}}
		return res
	}
	for name, res := range map[string]*IntegrationResult{
		"log part":             logOf(zeroDivisor),
		"log part, a multiple": logOf(zeroDivisor.Mul(c.v1)),
		"real log, numerator":  realTerm(zeroDivisor, c.v1, false),
	} {
		if moved, err := c.rep.transportResult(res); err == nil || moved != nil || !strings.Contains(err.Error(), refused) {
			t.Fatalf("%s of a zero divisor: result %v, error %v", name, moved, err)
		}
	}
	if _, err := c.rep.transportResult(logOf(c.v1)); err != nil {
		t.Fatalf("the logarithm of the unit %s was refused: %v", c.v1.String(), err)
	}
	if _, err := c.rep.transportResult(realTerm(zeroDivisor, polyOne, true)); err != nil {
		t.Fatalf("the arctangent of %s, which has 1 + v^2 a unit, was refused: %v", zeroDivisor.String(), err)
	}
	arcsine := realTerm(c.v1, c.v2, false)
	arcsine.RealLogParts[0].IsArcsin = true
	if moved, err := c.rep.transportResult(arcsine); err == nil || moved != nil || !strings.Contains(err.Error(), "arcsine") {
		t.Fatalf("an arcsine term was transported: %v, %v", moved, err)
	}
	noArgument := c.onCurve(nil, nil)
	noArgument.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldConst(rationalOne)}}
	if moved, err := c.rep.transportResult(noArgument); err == nil || moved != nil || !strings.Contains(err.Error(), "no argument") {
		t.Fatalf("a log term without an argument was transported: %v, %v", moved, err)
	}

	// The legacy path's check, on the tower side: same element, same refusal.
	arg, err := PolyMVToPolyOverFieldSafe(zeroDivisor, c.rep.topVar())
	if err != nil {
		t.Fatalf("log argument: %v", err)
	}
	num, den := nestedTowerTestOverTop(t, c.rep, c.g)
	legacy := &IntegrationResult{IsElementary: true, RationalPartNum: num, RationalPartDen: den,
		LogParts: []LogPart{{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: arg}}}
	if ok, why := c.rep.verifyResultInTowerRing(legacy, c.fNum, c.fDen); ok || !strings.Contains(why, "logarithm's argument is not a proved unit") {
		t.Fatalf("tower-ring check on log of a zero divisor: ok=%v (%q)", ok, why)
	}
}

// The predicate behind those refusals, on a tower that is a field: a nonzero element has a logarithm,
// zero has none but has an arctangent, and what is not an element of the curve ring is never accepted.
func TestNestedTowerCurveLogArgumentDefined6nbz4(t *testing.T) {
	c := newNestedTowerTransportCase(t, "sqrt(x+sqrt(x+log(x)))")
	y := NewPolyVar(c.rep.curveVar)
	frac := func(num, den *PolyMV) *RationalFunc { return NewRationalFunc(num, den) }
	for _, tc := range []struct {
		name     string
		v        *RationalFunc
		isArctan bool
		want     bool
	}{
		{"nonzero element of a field", frac(y.Add(polyOne), y.Mul(y).Add(NewPolyVar("x"))), false, true},
		{"zero", rationalZero, false, false},
		{"arctangent of zero", rationalZero, true, true},
		{"arctangent of a field element", frac(y, polyOne), true, true},
		{"tower generator on the curve", frac(NewPolyVar(c.rep.topVar()), polyOne), false, false},
		{"missing", nil, false, false},
	} {
		if got := c.rep.curveLogArgumentDefined(c.rep.curve, tc.v, tc.isArctan); got != tc.want {
			t.Fatalf("%s: defined=%v, want %v", tc.name, got, tc.want)
		}
	}
}

// A root sum is over the roots of s(z), which occur in the argument. The unit proof adjoins the root:
// v1*(1 - z) over z^2 = 1 is 0 at the root 1 and is refused on every tower, fields included, although
// it is a unit for an indeterminate z; v1 + z*v2 over z^2 = 2 and v1 + z over the single root of
// z - 3 are units at every root and are transported.
func TestNestedTowerTransportOfRootSumNeedsUnitAtEveryRoot6nbz4(t *testing.T) {
	for _, expr := range nestedTowerTransportTowers {
		t.Run(expr, func(t *testing.T) {
			c := newNestedTowerTransportCase(t, expr)
			z := NewPolyVar("z")
			rootSum := func(s, arg *PolyMV) *IntegrationResult {
				sOfZ, err := PolyMVToPolyOverFieldSafe(s, "z")
				if err != nil {
					t.Fatalf("s(z): %v", err)
				}
				res := c.onCurve(nil, nil)
				res.LogParts = []LogPart{{CoeffPoly: sOfZ, ArgPoly: c.rep.towerToCurvePoly(arg)}}
				return res
			}
			vanishing := rootSum(z.Mul(z).Sub(polyOne), c.v1.Mul(polyOne.Sub(z)))
			if moved, err := c.rep.transportResult(vanishing); err == nil || moved != nil || !strings.Contains(err.Error(), "not proved invertible modulo F") {
				t.Fatalf("an argument that vanishes at a root was transported: %v, %v", moved, err)
			}
			for name, res := range map[string]*IntegrationResult{
				"quadratic": rootSum(z.Mul(z).Sub(nestedTowerTestRat(2, 1)), c.v1.Add(z.Mul(c.v2))),
				"one root":  rootSum(z.Sub(nestedTowerTestRat(3, 1)), c.v1.Add(z)),
			} {
				if _, err := c.rep.transportResult(res); err != nil {
					t.Fatalf("%s: a root sum with a unit argument at every root was refused: %v", name, err)
				}
			}
			// s(z) must be a polynomial over the coefficient field: not one in the curve generator.
			onCurve := rootSum(z.Mul(z).Sub(nestedTowerTestRat(2, 1)), c.v1)
			onCurve.LogParts[0].CoeffPoly = polyOverFieldFromCoeffs(c.rep.curveVar, []*RationalFunc{rationalOne, rationalOne})
			if moved, err := c.rep.transportResult(onCurve); err == nil || moved != nil {
				t.Fatalf("a root sum over a polynomial in the curve generator was transported: %v", moved)
			}
		})
	}
}
