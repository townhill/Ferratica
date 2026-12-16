package polynomial

// Tests for hyperelliptic_antiinvariant.go (bead Ferratica-qjoq):
// DecideAntiInvariantHyperellipticIntegral and the end-to-end integrands that reach it through
// the single-radical algebraic route (algebraic/hyperelliptic_infinity_torsion.go).

import (
	"math/big"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

type hyperellipticDecision struct {
	res     *IntegrationResult
	decided bool
}

// hyperellipticTestRF parses expr into a RationalFunc in x and the given parameters.
func hyperellipticTestRF(t *testing.T, expr string, params []string) *RationalFunc {
	t.Helper()
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", expr, errs)
	}
	rf, err := NewFieldBuilderWithParams("x", params).BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("build %q: %v", expr, err)
	}
	return rf.Simplify()
}

// requireAnswerVerifiesForParams differentiates the printed answer in complex arithmetic at
// positive and NEGATIVE values of the single parameter (x off the real axis) and compares it with
// the integrand. An empty param name means no parameter.
func requireAnswerVerifiesForParams(t *testing.T, answer, integrand, param string) {
	t.Helper()
	sets := []map[string]complex128{{}}
	if param != "" {
		sets = []map[string]complex128{
			{param: complex(2.3, 0)}, {param: complex(-1.3, 0)},
			{param: complex(0.7, 0)}, {param: complex(-0.4, 0)},
		}
	}
	for _, params := range sets {
		v, err := verifyByComplexADAtRootSumAware(answer, integrand, "x", params, sqrtCompositumSampleXs)
		if err != nil {
			t.Fatalf("verification error for params=%v: %v", params, err)
		}
		if v.checked == 0 {
			t.Fatalf("no sample points checked for params=%v (excluded: %v)", params, v.excluded)
		}
		if v.worst >= 1e-8 {
			t.Fatalf("answer does not differentiate to the integrand for params=%v: worst=%v answer=%q integrand=%q excluded=%v",
				params, v.worst, answer, integrand, v.excluded)
		}
	}
}

func hyperellipticE2E(t *testing.T, expr string, params []string) torsionE2E {
	t.Helper()
	return sqrtCompositumWithTimeout(t, 240*time.Second, func() torsionE2E {
		o, err := IntegrateExpr(expr, "x", &IntegrateOptions{Params: params, AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			return torsionE2E{err: err}
		}
		return torsionE2E{text: publicIntegrationText(o), res: o}
	})
}

// TestDecideAntiInvariantHyperelliptic_Elementary: C*y dx on y^2 = Q with a nonzero residue at
// infinity and torsion [inf+ - inf-]: the integral is (rho/N)*s*log(A + (B/s)*y), verified by
// complex differentiation at positive and negative parameters. x^2/(x^6+c^3) is the bead's
// example: int x^2/sqrt(x^6+c^3) dx = (1/3)*log(x^3 + sqrt(x^6+c^3)).
func TestDecideAntiInvariantHyperelliptic_Elementary(t *testing.T) {
	cases := []struct {
		name, Q, C string
	}{
		{"x^6+c^3", "x^6 + c^3", "x^2/(x^6 + c^3)"},
		{"x^6+c^3 scaled", "x^6 + c^3", "3*x^2/(x^6 + c^3)"},
		{"x^4-c^2", "x^4 - c^2", "x/(x^4 - c^2)"},
		{"x^8+c^4", "x^8 + c^4", "x^3/(x^8 + c^4)"},
		{"4*(x^6+c^3), lc a square", "4*x^6 + 4*c^3", "x^2/(4*x^6 + 4*c^3)"},
		{"trager shifted", "(x+c)^4+10*(x+c)^2-96*(x+c)-71", "(x+c)/((x+c)^4+10*(x+c)^2-96*(x+c)-71)"},
	}
	params := []string{"c"}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.Q, params)
			C := hyperellipticTestRF(t, tc.C, params)
			res, decided := DecideAntiInvariantHyperellipticIntegral(C, Q, "x", "w9", nil)
			if !decided || res == nil || !res.IsElementary {
				t.Fatalf("decided=%v res=%v", decided, res)
			}
			if len(res.RealLogParts) != 1 {
				t.Fatalf("want exactly one logarithmic term, got %d", len(res.RealLogParts))
			}
			qrf, _ := polyOverFieldToRationalFuncMultivariate(Q)
			answer := torsionTermAnswer(t, res, "w9", Q)
			integrand := "(" + C.String() + ")*sqrt(" + qrf.String() + ")"
			requireAnswerVerifiesForParams(t, answer, integrand, "c")
		})
	}
}

// TestDecideAntiInvariantHyperelliptic_ZeroResidueExact: C = B' + (Q'/(2Q))*B is d(B*y)/y, so all
// residues vanish and the integral is B*y with no logarithm.
func TestDecideAntiInvariantHyperelliptic_ZeroResidueExact(t *testing.T) {
	params := []string{"c"}
	for _, Qs := range []string{"x^6 + c^3", "x^4 - c^2", "x^8 + c^4"} {
		for _, Bs := range []string{"x", "x^2 + c", "c^2*x^3 + x"} {
			t.Run(Qs+" / "+Bs, func(t *testing.T) {
				Q := brownTestPoly(t, Qs, params)
				B := hyperellipticTestRF(t, Bs, params)
				Qrf, _ := polyOverFieldToRationalFuncMultivariate(Q)
				Qp, _ := Q.Differentiate()
				Qprf, _ := polyOverFieldToRationalFuncMultivariate(Qp)
				Bp := CreateBaseDiffOperator("x").DerivRationalFunc(B)
				C := Bp.Add(Qprf.Mul(B).Div(Qrf.Mul(NewRationalConst(big.NewRat(2, 1))))).Simplify()
				res, decided := DecideAntiInvariantHyperellipticIntegral(C, Q, "x", "w9", nil)
				if !decided || res == nil || !res.IsElementary {
					t.Fatalf("decided=%v res=%v", decided, res)
				}
				if len(res.RealLogParts) != 0 {
					t.Fatalf("a zero-residue exact differential has no logarithm: %v", res.RealLogParts)
				}
				got, err := polyOverFieldFracToRationalFuncMultivariate(res.RationalPartNum, res.RationalPartDen)
				if err != nil {
					t.Fatal(err)
				}
				want := B.Mul(NewRationalFunc(NewPolyVar("w9"), polyOne)).Simplify()
				if !got.Sub(want).Simplify().IsZero() {
					t.Fatalf("integral = %s, want %s", got.String(), want.String())
				}
			})
		}
	}
}

// TestDecideAntiInvariantHyperelliptic_NonElementary: certified non-elementary verdicts, both for
// a torsion [inf+ - inf-] whose residue-matched remainder is a first-kind differential, and for a
// non-torsion class (the as7d generic genus-2 sextic).
func TestDecideAntiInvariantHyperelliptic_NonElementary(t *testing.T) {
	cases := []struct {
		name, Q, C string
		params     []string
		mention    string // a phrase the certified reason must contain
	}{
		{"x^6+c^3 first kind", "x^6 + c^3", "(x^2 + 1)/(x^6 + c^3)", []string{"c"}, "TORSION"},
		{"x^6+c^3 first kind 2", "x^6 + c^3", "(x^2 + 1 + c)/(x^6 + c^3)", []string{"c"}, ""},
		{"x^4-c^2 first kind", "x^4 - c^2", "(2*x + 1)/(x^4 - c^2)", []string{"c"}, ""},
		{"as7d non-torsion", "(a+b*x^2)*(c+d*x^2)*(e+f*x^2)", "(a+b*x^2)/((c+d*x^2)*(e+f*x^2))",
			[]string{"a", "b", "c", "d", "e", "f"}, "non-torsion"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.Q, tc.params)
			C := hyperellipticTestRF(t, tc.C, tc.params)
			out := sqrtCompositumWithTimeout(t, 240*time.Second, func() hyperellipticDecision {
				r, d := DecideAntiInvariantHyperellipticIntegral(C, Q, "x", "w9", nil)
				return hyperellipticDecision{r, d}
			})
			res, decided := out.res, out.decided
			if !decided || res == nil || res.IsElementary || strings.TrimSpace(res.NonElementaryReason) == "" {
				t.Fatalf("expected a certified non-elementary verdict, decided=%v res=%v", decided, res)
			}
			t.Logf("reason: %s", res.NonElementaryReason)
			if tc.mention != "" && !strings.Contains(res.NonElementaryReason, tc.mention) {
				t.Fatalf("reason %q does not mention %q", res.NonElementaryReason, tc.mention)
			}
		})
	}
}

// TestDecideAntiInvariantHyperelliptic_Declines: inputs outside the contract, or where a sound
// verdict needs a construction that is not available, give (nil, false) and never a verdict.
func TestDecideAntiInvariantHyperelliptic_Declines(t *testing.T) {
	params := []string{"c"}
	cases := []struct {
		name, Q, C string
	}{
		{"odd degree", "x^5 + c", "x^2/(x^5 + c)"},
		{"non-squarefree", "(x^2 + c)^2*(x^2 + 1)", "x/((x^2 + c)^2*(x^2 + 1))"},
		{"degree 2", "x^2 + c", "x/(x^2 + c)"},
		{"pole outside the roots of Q", "x^6 + c^3", "1/((x^2 + 1)*(x^6 + c^3))"},
		// The residue at infinity is nonzero and [inf+ - inf-] is torsion, but the logarithm
		// argument needs sqrt(lc Q) = sqrt(2), which is outside K: documented decline.
		{"lc not a square in K", "2*x^6 + 2*c^3", "x^2/(2*x^6 + 2*c^3)"},
		{"lc not a square, parametric", "c*x^6 + c^4", "x^2/(c*x^6 + c^4)"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			Q := brownTestPoly(t, tc.Q, params)
			C := hyperellipticTestRF(t, tc.C, params)
			res, decided := DecideAntiInvariantHyperellipticIntegral(C, Q, "x", "w9", nil)
			if decided || res != nil {
				t.Fatalf("expected no verdict, got decided=%v res=%+v", decided, res)
			}
		})
	}
	// Degenerate inputs.
	Q := brownTestPoly(t, "x^6 + c^3", params)
	C := hyperellipticTestRF(t, "x^2/(x^6 + c^3)", params)
	for name, args := range map[string]struct {
		C       *RationalFunc
		Q       *PolyOverField
		b, e    string
		wantNil bool
	}{
		"zero C":         {rationalZero, Q, "x", "w9", true},
		"nil C":          {nil, Q, "x", "w9", true},
		"nil Q":          {C, nil, "x", "w9", true},
		"empty base":     {C, Q, "", "w9", true},
		"empty ext":      {C, Q, "x", "", true},
		"ext equals var": {C, Q, "x", "x", true},
	} {
		if res, decided := DecideAntiInvariantHyperellipticIntegral(args.C, args.Q, args.b, args.e, nil); decided || res != nil {
			t.Fatalf("%s: expected no verdict", name)
		}
	}
}

// TestIntegrateRationalFunctionPurelyRational: rational antiderivatives are returned (and
// re-verified); a logarithmic part makes it decline.
func TestIntegrateRationalFunctionPurelyRational(t *testing.T) {
	params := []string{"c"}
	for _, expr := range []string{"1/(x^2 + c)^2*x", "x^2 + c", "(3*x^2 + c)/(x^3 + c*x)^2", "c/(x^2)"} {
		f := hyperellipticTestRF(t, expr, params)
		R, ok := IntegrateRationalFunctionPurelyRational(f, "x")
		if !ok {
			t.Fatalf("%s: expected a rational antiderivative", expr)
		}
		if !CreateBaseDiffOperator("x").DerivRationalFunc(R).Sub(f).Simplify().IsZero() {
			t.Fatalf("%s: antiderivative %s does not differentiate back", expr, R.String())
		}
	}
	for _, expr := range []string{"1/(x + c)", "1/(x^2 + c)", "x/(x^2 + c)"} {
		f := hyperellipticTestRF(t, expr, params)
		if R, ok := IntegrateRationalFunctionPurelyRational(f, "x"); ok {
			t.Fatalf("%s has a logarithmic antiderivative, got the rational %s", expr, R.String())
		}
	}
	if R, ok := IntegrateRationalFunctionPurelyRational(rationalZero, "x"); !ok || !R.IsZero() {
		t.Fatal("the integral of zero is zero")
	}
}

// TestHyperellipticInfinityTorsion_EndToEnd runs IntegrateExpr (parameter c) on integrands that
// reach the single-radical algebraic route: the elementary answers must differentiate back at
// positive and negative c, the non-elementary verdicts must print as certified, and an integrand
// whose log term needs sqrt(2) must be neither reported non-elementary nor answered unverified.
func TestHyperellipticInfinityTorsion_EndToEnd(t *testing.T) {
	cases := []struct {
		integrand string
		want      string // "elementary", "nonelementary" or "noverdict"
	}{
		{"x^2/sqrt(x^6+c^3)", "elementary"},
		{"x^2/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", "elementary"},
		{"3*x^2/sqrt(x^6+c^3)", "elementary"},
		{"x/sqrt(x^4-c^2)", "elementary"},
		{"x^3/sqrt(x^8+c^4)", "elementary"},
		{"(x^2+1)/sqrt(x^6+c^3)", "nonelementary"},
		{"(x^2+1)/(sqrt(x^2+c)*sqrt(x^4-c*x^2+c^2))", "nonelementary"},
		{"x^2/sqrt(2*x^6+2*c^3)", "noverdict"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			r := hyperellipticE2E(t, tc.integrand, []string{"c"})
			text := ""
			if r.err != nil {
				t.Logf("IntegrateExpr returned an error (no verdict): %.200v", r.err)
			} else {
				text = r.text
				t.Logf("public text: %s", text)
			}
			switch tc.want {
			case "elementary":
				if r.err != nil || text == "" || strings.Contains(text, "Non-elementary") || text == UndecidedIntegralText {
					t.Fatalf("expected an elementary answer, got %q (err %v)", text, r.err)
				}
				requireAnswerVerifiesForParams(t, text, tc.integrand, "c")
			case "nonelementary":
				// Since RUBI batch 26 a last-resort route may answer a proved-non-elementary row in certified
				// hypergeometric functions (integrate_bppf_power_product.go); that is no elementary claim.
				if r.err != nil || (text != "Non-elementary integral" && !specialAnswerCertifies(tc.integrand, text)) {
					t.Fatalf("public text %q (err %v), want %q", text, r.err, "Non-elementary integral")
				}
			default:
				if text == "Non-elementary integral" {
					t.Fatalf("%s must not be reported non-elementary (lc = 2 needs sqrt(2) in the log argument)", tc.integrand)
				}
				if r.err == nil && text != "" && text != UndecidedIntegralText {
					requireAnswerVerifiesForParams(t, text, tc.integrand, "c")
				}
			}
		})
	}
}

// TestHyperellipticInfinityTorsion_TragerExample: the rational-coefficient thesis example is still
// answered (by Phase 6F), and its parametric translate x -> x + a is answered too and verified at
// positive and negative a.
func TestHyperellipticInfinityTorsion_TragerExample(t *testing.T) {
	cases := []struct {
		integrand string
		params    []string
		param     string
	}{
		{"x/sqrt(x^4+10*x^2-96*x-71)", nil, ""},
		{"(x+a)/sqrt((x+a)^4+10*(x+a)^2-96*(x+a)-71)", []string{"a"}, "a"},
	}
	for _, tc := range cases {
		t.Run(tc.integrand, func(t *testing.T) {
			r := hyperellipticE2E(t, tc.integrand, tc.params)
			t.Logf("public text: %.300s (err %v)", r.text, r.err)
			if r.err != nil || r.text == "" || strings.Contains(r.text, "Non-elementary") || r.text == UndecidedIntegralText {
				t.Fatalf("expected an elementary answer, got %q (err %v)", r.text, r.err)
			}
			requireAnswerVerifiesForParams(t, r.text, tc.integrand, tc.param)
		})
	}
}
