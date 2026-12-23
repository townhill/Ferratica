package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-6nbz4: the re-presentation of a nested radical tower over a log or exp monomial
// as one curve k(theta)[Y]/(F). The fields are built from parsed expressions with the service's own
// builder, as the pipeline builds them.

// nestedTowerTestField builds the field of expr and returns it with expr as a fraction in its
// generators.
func nestedTowerTestField(t *testing.T, expr string, params ...string) (*DifferentialField, *RationalFunc) {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	builder := newIntegrationServiceBuilder(parsed, "x", params)
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	return builder.Field, rf
}

// nestedTowerTestPoly parses a polynomial in free symbols.
func nestedTowerTestPoly(t *testing.T, expr string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", expr, errs)
	}
	rf, err := NewFieldBuilder("x").Build(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", expr, err)
	}
	return rf
}

func nestedTowerMustRepresent(t *testing.T, expr string) (*nestedTowerRepresentation, *RationalFunc) {
	t.Helper()
	field, rf := nestedTowerTestField(t, expr)
	rep, why := buildNestedTowerRepresentation(field)
	if rep == nil {
		t.Fatalf("%s: tower %s was declined: %s", expr, field.displayTower(), why)
	}
	return rep, rf
}

// The five towers of the bead: degree, monomial and the curve F, compared as polynomials. %[1]s is the
// curve generator, %[2]s the monomial theta; a third verb names the lower exponential of the
// two-monomial tower.
func TestNestedTowerRepresentationCurves6nbz4(t *testing.T) {
	for _, tc := range []struct {
		expr      string
		degree    int
		thetaType ExtensionType
		curve     string
		gens      int
	}{
		{"sqrt(x+sqrt(x+log(x)))", 4, ExtensionLog, "%[1]s^4 - 2*x*%[1]s^2 + x^2 - x - %[2]s", 2},
		{"sqrt(x+sqrt(x+exp(x)))", 4, ExtensionExp, "%[1]s^4 - 2*x*%[1]s^2 + x^2 - x - %[2]s", 2},
		{"(x+sqrt(x+log(x)))^(1/3)", 6, ExtensionLog, "%[1]s^6 - 2*x*%[1]s^3 + x^2 - x - %[2]s", 2},
		{"sqrt(x+sqrt(x+sqrt(x+log(x))))", 8, ExtensionLog, "((%[1]s^2 - x)^2 - x)^2 - x - %[2]s", 3},
		{"sqrt(exp(x)+sqrt(x+log(x)))", 4, ExtensionLog, "(%[1]s^2 - %[3]s)^2 - x - %[2]s", 2},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			rep, _ := nestedTowerMustRepresent(t, tc.expr)
			if rep.degree() != tc.degree || len(rep.block.gens) != tc.gens {
				t.Fatalf("degree %d with %d generators, want %d with %d", rep.degree(), len(rep.block.gens), tc.degree, tc.gens)
			}
			if rep.block.theta.Type != tc.thetaType {
				t.Fatalf("theta %s has type %v, want %v", rep.block.theta.Var, rep.block.theta.Type, tc.thetaType)
			}
			lowerExp := ""
			for _, ext := range rep.block.lower {
				if ext.Type == ExtensionExp && ext != rep.block.theta {
					lowerExp = ext.Var
				}
			}
			want := nestedTowerTestPoly(t, fmt.Sprintf(tc.curve, rep.curveVar, rep.block.theta.Var, lowerExp))
			got, err := polyOverFieldToRationalFuncMultivariate(rep.minimalPoly)
			if err != nil {
				t.Fatalf("F as a fraction: %v", err)
			}
			if !got.Sub(want).IsZero() {
				t.Fatalf("F = %s, want %s", rep.minimalPoly.String(), want.String())
			}
			if rep.minimalPoly.Degree() != tc.degree || !rep.minimalPoly.LeadingCoeff().IsOne() {
				t.Fatalf("F = %s is not monic of degree %d", rep.minimalPoly.String(), tc.degree)
			}
			// The new field: the generators below the block, then the curve.
			if n := len(rep.field.Extensions); n != len(rep.block.lower)+1 {
				t.Fatalf("curve field has %d extensions, want %d", n, len(rep.block.lower)+1)
			}
			top := rep.field.GetTopExtension()
			if top.Type != ExtensionAlgebraic || top.Var != rep.curveVar || rep.source.Contains(rep.curveVar) {
				t.Fatalf("curve generator %s (type %v) is not a fresh algebraic generator", top.Var, top.Type)
			}
			if rep.field.TopLevelRequest {
				t.Fatalf("the curve field must not inherit TopLevelRequest")
			}
		})
	}
}

// The images p_i(Y) are the tower generators: phi(p_i) = y_i, and the tower's derivative of the
// generator is phi of the curve's D(Y). The second statement is checked here independently of
// checkDerivationDescends, by cross-multiplying the two fractions in the tower ring.
func TestNestedTowerRepresentationImagesAndDerivation6nbz4(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x+sqrt(x+log(x)))",
		"sqrt(x+sqrt(x+exp(x)))",
		"(x+sqrt(x+log(x)))^(1/3)",
		"sqrt(x+sqrt(x+sqrt(x+log(x))))",
		"sqrt(exp(x)+sqrt(x+log(x)))",
		"sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x",
	} {
		t.Run(expr, func(t *testing.T) {
			rep, _ := nestedTowerMustRepresent(t, expr)
			for i, g := range rep.block.gens {
				back, err := rep.curveToTowerPoly(rep.images[i])
				if err != nil {
					t.Fatalf("image of %s back to the tower: %v", g.Var, err)
				}
				backRF, err := polyOverFieldToRationalFuncMultivariate(back)
				if err != nil {
					t.Fatalf("image of %s as a fraction: %v", g.Var, err)
				}
				if !backRF.Sub(NewRationalFunc(NewPolyVar(g.Var), polyOne)).IsZero() {
					t.Fatalf("p_%d(Y) = %s maps back to %s, want %s", i+1, rep.images[i].String(), back.String(), g.Var)
				}
			}
			// D_tower(Y) = a/b and phi(D_curve(Y)) = c/d  <=>  a*d - c*b = 0 in the tower ring.
			gen := rep.tower.toRationalFunc(rep.powers[1])
			inTower := rep.source.DerivOp.DerivRationalFunc(gen)
			onCurve := rep.field.DerivOp.VarDeriv[rep.curveVar]
			c, err := rep.curveToTowerElem(onCurve.Num)
			if err != nil {
				t.Fatalf("numerator of D(Y): %v", err)
			}
			d, err := rep.curveToTowerElem(onCurve.Den)
			if err != nil {
				t.Fatalf("denominator of D(Y): %v", err)
			}
			a, b := rep.tower.fromPolyMV(inTower.Num), rep.tower.fromPolyMV(inTower.Den)
			if !towerElemIsZero(towerElemSub(rep.tower.mul(a, d), rep.tower.mul(c, b))) {
				t.Fatalf("the curve's D(%s) = %s is not the tower's derivative %s of the generator", rep.curveVar, onCurve.String(), inTower.String())
			}
		})
	}
}

// tower -> curve -> tower is the identity: on the integrand itself and on sample elements built from
// the tower's own generators (products that need reduction, and a fraction with a scalar denominator).
func TestNestedTowerRepresentationRoundTrip6nbz4(t *testing.T) {
	for _, expr := range []string{
		"sqrt(x+sqrt(x+log(x)))",
		"sqrt(x+sqrt(x+exp(x)))",
		"(x+sqrt(x+log(x)))^(1/3)",
		"sqrt(x+sqrt(x+sqrt(x+log(x))))",
		"sqrt(exp(x)+sqrt(x+log(x)))",
		"sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x",
	} {
		t.Run(expr, func(t *testing.T) {
			rep, integrand := nestedTowerMustRepresent(t, expr)
			x, theta := NewPolyVar("x"), NewPolyVar(rep.block.theta.Var)
			samples := []*PolyMV{integrand.Num, integrand.Den, theta.Mul(x).Add(polyOne)}
			all := polyOne
			for _, g := range rep.block.gens {
				y := NewPolyVar(g.Var)
				samples = append(samples, y, y.Mul(y).Mul(y).Add(x.Mul(y)), y.Mul(theta).Add(x))
				all = all.Mul(y.Add(x))
			}
			samples = append(samples, all, all.Mul(all))
			for _, p := range samples {
				onCurve := rep.towerToCurvePoly(p)
				if onCurve.Degree() >= rep.degree() {
					t.Fatalf("image %s of %s is not reduced modulo F", onCurve.String(), p.String())
				}
				back, err := rep.curveToTowerPoly(onCurve)
				if err != nil {
					t.Fatalf("back to the tower: %v", err)
				}
				backRF, err := polyOverFieldToRationalFuncMultivariate(back)
				if err != nil {
					t.Fatalf("round trip as a fraction: %v", err)
				}
				diff := backRF.Sub(NewRationalFunc(p, polyOne))
				if !diff.Den.IsConstant() || !towerElemIsZero(rep.tower.fromPolyMV(diff.Num)) {
					t.Fatalf("round trip of %s gives %s", p.String(), back.String())
				}
				// The normal form is unique, so the round trip of an element already in normal form is
				// that element, symbol for symbol.
				if normal := rep.tower.toRationalFunc(rep.tower.fromPolyMV(p)); !backRF.Sub(normal).IsZero() {
					t.Fatalf("round trip of %s is %s, not its normal form %s", p.String(), backRF.String(), normal.String())
				}
			}
			// A fraction: 1/(theta+1) times the top generator.
			frac := NewRationalFunc(NewPolyVar(rep.topVar()), theta.Add(polyOne))
			moved, err := rep.curveToTowerRational(NewRationalFunc(mustPolyMVOfCurve(t, rep, frac.Num), frac.Den))
			if err != nil || !moved.Sub(frac).IsZero() {
				t.Fatalf("fraction %s came back as %v (err %v)", frac.String(), moved, err)
			}
		})
	}
}

func mustPolyMVOfCurve(t *testing.T, rep *nestedTowerRepresentation, p *PolyMV) *PolyMV {
	t.Helper()
	r, err := polyOverFieldToRationalFuncMultivariate(rep.towerToCurvePoly(p))
	if err != nil || !r.Den.IsConstant() {
		t.Fatalf("curve image of %s is not a polynomial: %v", p.String(), err)
	}
	return r.Num
}

// Out of scope: every one is a decline with a reason, and none is represented.
func TestNestedTowerRepresentationDeclines6nbz4(t *testing.T) {
	for _, tc := range []struct {
		expr   string
		params []string
		reason string
	}{
		{"sqrt(1+sqrt(x))", nil, "no logarithm or exponential"},
		// An algebraic generator BELOW a monomial: the builder puts log(x) above the two radicals, and
		// exp(sqrt(x)) above sqrt(x). Neither is a block of algebraic generators on top of the tower.
		{"sqrt(1+sqrt(x))*log(x)", nil, "lies above the algebraic generator"},
		{"sqrt(x+sqrt(x+exp(sqrt(x))))", nil, "lies above the algebraic generator"},
		{"sqrt(x+sqrt(a*x+log(x)))", []string{"a"}, "free symbol a"},
		{"sqrt(x+sqrt(x+sqrt(x+sqrt(x+log(x)))))", nil, "work cap"},
		{"sqrt(x+log(x))", nil, ""},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			field, _ := nestedTowerTestField(t, tc.expr, tc.params...)
			rep, why := buildNestedTowerRepresentation(field)
			if tc.reason == "" {
				// A single radical over the monomial is in the re-presentation's scope (it is its own
				// curve); the wrapper's hook never asks for it, because its base variable is theta.
				if rep == nil || rep.degree() != 2 {
					t.Fatalf("single radical: rep %v, reason %q", rep, why)
				}
				return
			}
			if rep != nil || !strings.Contains(why, tc.reason) {
				t.Fatalf("tower %s: represented=%v, reason %q, want a decline mentioning %q", field.displayTower(), rep != nil, why, tc.reason)
			}
		})
	}
}

// nestedTowerTestOverTop writes a fraction of polynomials as numerator and denominator in the tower's
// top generator, the form the wrapper's integrand and a result's rational part have.
func nestedTowerTestOverTop(t *testing.T, rep *nestedTowerRepresentation, r *RationalFunc) (num, den *PolyOverField) {
	t.Helper()
	num, err := PolyMVToPolyOverFieldSafe(r.Num, rep.topVar())
	if err != nil {
		t.Fatalf("numerator over %s: %v", rep.topVar(), err)
	}
	den, err = PolyMVToPolyOverFieldSafe(r.Den, rep.topVar())
	if err != nil {
		t.Fatalf("denominator over %s: %v", rep.topVar(), err)
	}
	return num, den
}

func nestedTowerTestRat(n, d int64) *PolyMV { return NewPolyConst(big.NewRat(n, d)) }

// The reducible control: y2^2 = log(x), y3^2 = (x + y2)^2. The tower is represented, F is squarefree
// (the representation was built) and REDUCIBLE, with the witness F = ((Y-x)^2 - theta)*((Y+x)^2 - theta).
func TestNestedTowerReducibleControlWitness6nbz4(t *testing.T) {
	rep, _ := nestedTowerMustRepresent(t, "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x")
	if rep.degree() != 4 {
		t.Fatalf("degree %d, want 4", rep.degree())
	}
	wantF := nestedTowerTestPoly(t, fmt.Sprintf("%[1]s^4 - 2*(x^2+%[2]s)*%[1]s^2 + (x^2-%[2]s)^2", rep.curveVar, rep.block.theta.Var))
	gotF, err := polyOverFieldToRationalFuncMultivariate(rep.minimalPoly)
	if err != nil || !gotF.Sub(wantF).IsZero() {
		t.Fatalf("F = %s (err %v), want %s", rep.minimalPoly.String(), err, wantF.String())
	}
	factors := rep.reducibilityWitness()
	if len(factors) != 2 {
		t.Fatalf("witness has %d factors, want 2: %v", len(factors), factors)
	}
	want := []*RationalFunc{
		nestedTowerTestPoly(t, fmt.Sprintf("(%[1]s-x)^2 - %[2]s", rep.curveVar, rep.block.theta.Var)),
		nestedTowerTestPoly(t, fmt.Sprintf("(%[1]s+x)^2 - %[2]s", rep.curveVar, rep.block.theta.Var)),
	}
	seen := make([]bool, len(want))
	for _, f := range factors {
		got, err := polyOverFieldToRationalFuncMultivariate(f)
		if err != nil {
			t.Fatalf("factor %s as a fraction: %v", f.String(), err)
		}
		for i, w := range want {
			if got.Sub(w).IsZero() {
				seen[i] = true
			}
		}
	}
	if !seen[0] || !seen[1] {
		t.Fatalf("witness %v is not ((Y-x)^2-theta)*((Y+x)^2-theta)", factors)
	}
	if note := rep.towerStructureNote(); !strings.Contains(note, "REDUCIBLE") {
		t.Fatalf("structure note does not report the witness: %s", note)
	}
}

// A tower that is a field has no witness, and its note claims nothing beyond "squarefree".
func TestNestedTowerFieldHasNoReducibilityWitness6nbz4(t *testing.T) {
	for _, expr := range []string{"sqrt(x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+exp(x)))", "(x+sqrt(x+log(x)))^(1/3)"} {
		t.Run(expr, func(t *testing.T) {
			rep, _ := nestedTowerMustRepresent(t, expr)
			if factors := rep.reducibilityWitness(); factors != nil {
				t.Fatalf("witness %v for an irreducible F = %s", factors, rep.minimalPoly.String())
			}
			note := rep.towerStructureNote()
			if strings.Contains(note, "REDUCIBLE") || strings.Contains(note, "irreducible") || !strings.Contains(note, "squarefree") {
				t.Fatalf("structure note claims more than was proved: %s", note)
			}
		})
	}
}

// The tower-ring check on the reducible control. The antiderivative ((2/3)*y2^3 + x)*y3/(y2 + x) is
// correct on BOTH components y3 = +(x+y2) and y3 = -(x+y2), so it is accepted; a tampered one is not;
// and an answer correct on ONE component only is rejected: (2/3)*y2^3 + x differentiates to (y2+x)/x,
// which is y3/x only where y3 = x + y2.
func TestNestedTowerRingCheckOnReducibleControl6nbz4(t *testing.T) {
	rep, integrand := nestedTowerMustRepresent(t, "sqrt(x^2+log(x)+2*x*sqrt(log(x)))/x")
	fNum, fDen := nestedTowerTestOverTop(t, rep, integrand)
	x := NewPolyVar("x")
	y2, y3 := NewPolyVar(rep.block.gens[0].Var), NewPolyVar(rep.block.gens[1].Var)
	inner := nestedTowerTestRat(2, 3).Mul(y2).Mul(y2).Mul(y2).Add(x)
	result := func(g *RationalFunc) *IntegrationResult {
		num, den := nestedTowerTestOverTop(t, rep, g)
		return &IntegrationResult{IsElementary: true, RationalPartNum: num, RationalPartDen: den}
	}
	for _, tc := range []struct {
		name   string
		answer *RationalFunc
		ok     bool
		reason string
	}{
		{"both components", NewRationalFunc(inner.Mul(y3), y2.Add(x)), true, ""},
		{"tampered coefficient", NewRationalFunc(nestedTowerTestRat(1, 3).Mul(y2).Mul(y2).Mul(y2).Add(x).Mul(y3), y2.Add(x)), false, "differs from the integrand"},
		{"one component only", NewRationalFunc(inner, polyOne), false, "differs from the integrand"},
		{"plus a non-constant", NewRationalFunc(inner.Mul(y3), y2.Add(x)).Add(NewRationalFunc(y2, polyOne)), false, "differs from the integrand"},
		// y3 - x - y2 vanishes on one component: a zero divisor, never divided by.
		{"zero divisor in the denominator", NewRationalFunc(inner, y3.Sub(x).Sub(y2)), false, "not a proved unit"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ok, why := rep.verifyResultInTowerRing(result(tc.answer), fNum, fDen)
			if ok != tc.ok || (!tc.ok && !strings.Contains(why, tc.reason)) {
				t.Fatalf("answer %s: ok=%v (%q), want ok=%v mentioning %q", tc.answer.String(), ok, why, tc.ok, tc.reason)
			}
		})
	}
	// The certificate is only ever added: a rejected result is left exactly as it was.
	wrong := result(NewRationalFunc(inner, polyOne))
	certifyLegacyResultInTowerRing(rep, wrong, fNum, fDen, &NoOpTracer{})
	if wrong.CertifiedInFunctionField || !wrong.IsElementary {
		t.Fatalf("a rejected result was changed: certified=%v elementary=%v", wrong.CertifiedInFunctionField, wrong.IsElementary)
	}
	right := result(NewRationalFunc(inner.Mul(y3), y2.Add(x)))
	certifyLegacyResultInTowerRing(rep, right, fNum, fDen, &NoOpTracer{})
	if !right.CertifiedInFunctionField {
		t.Fatalf("the correct result was not certified")
	}
}

// The tower-ring check with logarithms, on towers that are fields: f is BUILT as
// D(G) + sum c_i*D(v_i)/v_i, so the result is an antiderivative by construction, and changing a
// coefficient or an argument must be caught. Results the check does not cover are declined, not judged.
func TestNestedTowerRingCheckWithLogTerms6nbz4(t *testing.T) {
	for _, expr := range []string{"sqrt(x+sqrt(x+log(x)))", "sqrt(x+sqrt(x+exp(x)))", "(x+sqrt(x+log(x)))^(1/3)", "sqrt(exp(x)+sqrt(x+log(x)))"} {
		t.Run(expr, func(t *testing.T) {
			rep, _ := nestedTowerMustRepresent(t, expr)
			D := rep.source.DerivOp
			x, theta := NewPolyVar("x"), NewPolyVar(rep.block.theta.Var)
			low, top := NewPolyVar(rep.block.gens[0].Var), NewPolyVar(rep.topVar())
			g := NewRationalFunc(top.Mul(low).Add(theta), x.Add(low))
			v1, v2 := top.Add(x), low.Mul(top).Add(polyOne)
			c1, c2 := NewRationalConst(big.NewRat(3, 1)), NewRationalConst(big.NewRat(-1, 2))
			term := func(c *RationalFunc, v *PolyMV) *RationalFunc {
				vr := NewRationalFunc(v, polyOne)
				return c.Mul(D.DerivRationalFunc(vr)).Div(vr)
			}
			f := D.DerivRationalFunc(g).Add(term(c1, v1)).Add(term(c2, v2))
			fNum, fDen := nestedTowerTestOverTop(t, rep, f)
			logPart := func(c *RationalFunc, v *PolyMV) LogPart {
				arg, err := PolyMVToPolyOverFieldSafe(v, rep.topVar())
				if err != nil {
					t.Fatalf("log argument: %v", err)
				}
				return LogPart{CoeffPoly: NewPolyOverFieldConst(c), ArgPoly: arg}
			}
			build := func(g *RationalFunc, parts ...LogPart) *IntegrationResult {
				num, den := nestedTowerTestOverTop(t, rep, g)
				return &IntegrationResult{IsElementary: true, RationalPartNum: num, RationalPartDen: den, LogParts: parts}
			}
			if ok, why := rep.verifyResultInTowerRing(build(g, logPart(c1, v1), logPart(c2, v2)), fNum, fDen); !ok {
				t.Fatalf("the constructed antiderivative was not verified: %s", why)
			}
			for name, wrong := range map[string]*IntegrationResult{
				"coefficient": build(g, logPart(c2, v1), logPart(c2, v2)),
				"argument":    build(g, logPart(c1, v2), logPart(c2, v2)),
				"missing log": build(g, logPart(c1, v1)),
			} {
				if ok, why := rep.verifyResultInTowerRing(wrong, fNum, fDen); ok || !strings.Contains(why, "differs from the integrand") {
					t.Fatalf("wrong %s accepted or misreported: ok=%v (%q)", name, ok, why)
				}
			}
			// Not covered: a coefficient that is not a constant, and an arctangent term.
			if ok, why := rep.verifyResultInTowerRing(build(g, logPart(NewRationalFunc(x, polyOne), v1)), fNum, fDen); ok || !strings.Contains(why, "not a constant") {
				t.Fatalf("non-constant coefficient: ok=%v (%q)", ok, why)
			}
			atan := logPart(c1, v1)
			atan.IsArctan = true
			if ok, why := rep.verifyResultInTowerRing(build(g, atan), fNum, fDen); ok || !strings.Contains(why, "does not cover") {
				t.Fatalf("arctangent term: ok=%v (%q)", ok, why)
			}
		})
	}
}
