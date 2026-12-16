package polynomial

import (
	"math"
	"math/big"
	"strings"
	"testing"

	"ferratica/parser"
)

// Tests of integrate_trig_radical_by_parts.go and integrate_trig_radical_family.go.

// trbpEval evaluates M^q and N M^q of a type at real u (the caller picks u with M > 0).
func trbpEval(ty trbpType, u float64) (m, n float64) {
	switch ty.main {
	case "sin":
		return math.Sin(u), math.Cos(u)
	case "cos":
		return math.Cos(u), math.Sin(u)
	case "csc":
		return 1 / math.Sin(u), 1 / math.Tan(u)
	}
	return 1 / math.Cos(u), math.Tan(u)
}

func trbpFnValue(ty trbpType, f *trbpFn, u float64) float64 {
	m, n := trbpEval(ty, u)
	v := 0.0
	for k, c := range f.alpha {
		cf, _ := new(big.Rat).Quo(c.Num.Const, c.Den.Const).Float64()
		q, _ := f.qs[k].Float64()
		v += cf * math.Pow(m, q)
	}
	for k, c := range f.beta {
		cf, _ := new(big.Rat).Quo(c.Num.Const, c.Den.Const).Float64()
		q, _ := f.qs[k].Float64()
		v += cf * n * math.Pow(m, q)
	}
	return v
}

// the elementary part G and the leftover of the reduction satisfy G' + leftover = f numerically.
func TestTrbpIntegrateReductionIdentity(t *testing.T) {
	cx := newEkCtx()
	points := map[string][]float64{"sin": {0.4, 1.1, 2.3}, "cos": {-0.4, 0.3, 1.2}, "csc": {0.4, 1.1, 2.3}, "sec": {-0.4, 0.3, 1.2}}
	for name, ty := range trbpTypes {
		f := newTrbpFn()
		for _, q := range []*big.Rat{big.NewRat(-7, 2), big.NewRat(-3, 2), big.NewRat(1, 2), big.NewRat(5, 2), big.NewRat(9, 2)} {
			f.addAlpha(cx, q, ekConst(int64(2*q.Num().Int64()+3)))
		}
		f.addBeta(cx, big.NewRat(-5, 2), ekConst(-4))
		f.addBeta(cx, big.NewRat(3, 2), ekConst(7))
		g, left, ok := ty.integrate(cx, f)
		if !ok {
			t.Fatalf("%s: integrate declined", name)
		}
		for _, u := range points[name] {
			h := 1e-6
			dg := (trbpFnValue(ty, g, u+h) - trbpFnValue(ty, g, u-h)) / (2 * h)
			got := dg + trbpFnValue(ty, left, u)
			want := trbpFnValue(ty, f, u)
			if math.Abs(got-want) > 1e-5*(1+math.Abs(want)) {
				t.Errorf("%s u=%v: G' + leftover = %v, f = %v", name, u, got, want)
			}
		}
		for k := range left.alpha {
			if q, _ := left.qs[k].Float64(); math.Abs(math.Abs(q)-0.5) > 1e-12 {
				t.Errorf("%s: leftover exponent %v is not +-1/2", name, q)
			}
		}
	}
}

// the sums of the corpus have NO leftover: sin^(-3/2) + sin^(1/2) has the elementary antiderivative -2 cos/sqrt(sin).
func TestTrbpSumsAreElementary(t *testing.T) {
	cx := newEkCtx()
	f := newTrbpFn()
	f.addAlpha(cx, big.NewRat(-3, 2), ekConst(1))
	f.addAlpha(cx, big.NewRat(1, 2), ekConst(1))
	_, left, ok := trbpTypes["sin"].integrate(cx, f)
	if !ok || len(left.alpha) != 0 {
		t.Fatalf("sin^(-3/2)+sin^(1/2): leftover %v ok %v", left.alpha, ok)
	}
	single := newTrbpFn()
	single.addAlpha(cx, big.NewRat(1, 2), ekConst(1))
	_, left, ok = trbpTypes["sin"].integrate(cx, single)
	if !ok || len(left.alpha) != 1 {
		t.Fatalf("sqrt(sin) alone must keep its elliptic part: leftover %v", left.alpha)
	}
}

type trbpCase struct {
	name, family string
	phases       []string
}

var trbpCases = []trbpCase{
	{"corpus sin", "x^2/sin(%s+f*x)^(3/2)+x^2*sqrt(sin(%s+f*x))", []string{"c", "e"}},
	{"corpus csc", "x^2/csc(%s+f*x)^(3/2)-(1/3)*x^2*sqrt(csc(%s+f*x))", []string{"c", "e"}},
	{"degree 1", "x/sin(%s+f*x)^(3/2)+x*sqrt(sin(%s+f*x))", []string{"c", "e"}},
	{"degree 2 cos", "x^2/cos(%s+f*x)^(3/2)+x^2*sqrt(cos(%s+f*x))", []string{"c", "e"}},
	{"degree 2 sec", "x^2/sec(%s+f*x)^(3/2)-(1/3)*x^2*sqrt(sec(%s+f*x))", []string{"c", "e"}},
	{"coefficient and lower term", "g*x^2/sin(%s+f*x)^(3/2)+g*x^2*sqrt(sin(%s+f*x))+x*cos(%s+f*x)/sqrt(sin(%s+f*x))", []string{"c", "e"}},
}

func trbpExpr(family, phase string) string { return strings.ReplaceAll(family, "%s", phase) }

func TestTrbpEndToEndCertified(t *testing.T) {
	for _, tc := range trbpCases {
		for _, ph := range tc.phases {
			expr := trbpExpr(tc.family, ph)
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatalf("%s: %v", expr, errs)
			}
			params := []string{ph, "f", "g"}
			answer, ok := trbpRun(parsed, "x", params, nil)
			if !ok {
				t.Errorf("%s (%s): declined", tc.name, ph)
				continue
			}
			if !verifyHypergeometricAnswerByComplexAD(expr, answer, "x").Certifies() {
				t.Errorf("%s (%s): answer not certified: %s", tc.name, ph, answer)
			}
			tampered := "(11/10)*(" + answer + ")"
			if verifyHypergeometricAnswerByComplexAD(expr, tampered, "x").Certifies() {
				t.Errorf("%s (%s): tampered answer certified", tc.name, ph)
			}
		}
	}
}

func TestTrbpDeclinesOutsideTheClass(t *testing.T) {
	for _, expr := range []string{
		"x^2*sqrt(sin(c+f*x))",                      // the top coefficient alone has no elementary antiderivative
		"x^2*sin(c+f*x)^(-3/2)",                     // likewise
		"sqrt(sin(c+f*x))",                          // no polynomial factor: the one-radical route's class
		"x^2/sin(c+f*x)^(3/2)+x^2*sqrt(cos(c+f*x))", // two different main atoms
		"x^3/cos(c+f*x)^(3/2)+x^3*sqrt(cos(c+f*x))", // x^2 times the integral of the first stage is elliptic: no elementary G at k = 2
		"x^2*sqrt(sin(c+f*x^2))",                    // argument not linear
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatalf("%s: %v", expr, errs)
		}
		if _, ok := trbpRun(parsed, "x", []string{"c", "f"}, nil); ok {
			t.Errorf("%s: should decline", expr)
		}
	}
}

func TestTrbpThroughTheService(t *testing.T) {
	expr := "x^2/cos(x)^(3/2)+x^2*sqrt(cos(x))"
	res, err := IntegrateString(expr, "x")
	if err != nil {
		t.Fatal(err)
	}
	if !specialAnswerCertifies(expr, res) {
		t.Errorf("not a certified special-function answer: %s", res)
	}
}

// With a declared phase named e (aliased inside the request, re-certified on the caller's text).
func TestTrbpThroughTheServiceWithPhaseE(t *testing.T) {
	expr := "x^2/sin(e+f*x)^(3/2)+x^2*sqrt(sin(e+f*x))"
	res, err := IntegrateStringWithParams(expr, "x", []string{"e", "f"})
	if err != nil {
		t.Fatal(err)
	}
	if !specialAnswerCertifies(expr, res) {
		t.Errorf("not a certified special-function answer: %s", res)
	}
}
