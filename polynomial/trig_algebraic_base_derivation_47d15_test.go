package polynomial

import (
	"strings"
	"testing"
)

// Ferratica-47d15: (a+a·sin(e+f·x))^m·(A+B·sin(e+f·x))·(c−c·sin(e+f·x))^(n/2) builds the
// tower Q(x)(tan u)(y) with D(u) = (f/2)(1+u²). The factor 1+u² of the pole denominator is
// special under that derivation (D(V) ≡ 0 mod V), so Trager's Hermite step — stated for d/du,
// Ch.4 printed p.266 conditions (4) — failed with "inconsistent linear system mod V" for n > 0
// and stalled for n < 0, and the rows were reported as errors or as non-elementary. The
// algebraic entry now integrates f/D(u) with d/du (rewriteToStandardBaseDerivation).
var sineHalfIntegerPower47d15Rows = []struct {
	expr   string
	params []string
}{
	{"(a+a*sin(e+f*x))^2*(A+B*sin(e+f*x))*(c-c*sin(e+f*x))^(7/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^2*(A+B*sin(e+f*x))*(c-c*sin(e+f*x))^(1/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^3*(A+B*sin(e+f*x))*(c-c*sin(e+f*x))^(5/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^3*(A+B*sin(e+f*x))*(c-c*sin(e+f*x))^(3/2)", []string{"A", "B", "a", "c", "e", "f"}},
	// Variations in the same family: one factor, a cosine twin, and numeric parameters.
	{"(a+a*sin(e+f*x))*(c-c*sin(e+f*x))^(3/2)", []string{"a", "c", "e", "f"}},
	{"(1+sin(x))^2*(2+3*sin(x))*sqrt(5-5*sin(x))", nil},
	{"(a+a*cos(e+f*x))^2*(A+B*cos(e+f*x))*(c-c*cos(e+f*x))^(1/2)", []string{"A", "B", "a", "c", "e", "f"}},
}

func TestSineHalfIntegerPowerRowsIntegrateAndVerify(t *testing.T) {
	for _, row := range sineHalfIntegerPower47d15Rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			out, err := IntegrateExpr(row.expr, "x", &IntegrateOptions{
				Params: row.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("%v", err)
			}
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("status %v (%q); certificate %+v", out.Status, out.Formatted, out.Certificate)
			}
			if out.Certificate == nil || !out.Certificate.Verified {
				t.Fatalf("answer not verified: %+v", out.Certificate)
			}
		})
	}
}

// The negative-power rows reach Trager's log part, whose residue orbit over Q(A,B,a,c,f) is
// f²c³z² − 2a⁴(3A+7B)²: non-monic, which used to switch off the tangent-line argument and ship
// the local block y − y_a (wrong divisor), reported as non-elementary. They are now integrated
// in the function field; the string API still reports them as unsupported because the
// RootSum answer skips secondary verification (Ferratica-xxwqk), which is a status
// defect, not a verdict.
var sineNegativeHalfPower47d15Rows = []struct {
	expr   string
	params []string
}{
	{"(a+a*sin(e+f*x))^2*(A+B*sin(e+f*x))/(c-c*sin(e+f*x))^(1/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^2*(A+B*sin(e+f*x))/(c-c*sin(e+f*x))^(3/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^2*(A+B*sin(e+f*x))/(c-c*sin(e+f*x))^(9/2)", []string{"A", "B", "a", "c", "e", "f"}},
	{"(a+a*sin(e+f*x))^3*(A+B*sin(e+f*x))/(c-c*sin(e+f*x))^(11/2)", []string{"A", "B", "a", "c", "e", "f"}},
}

func TestSineNegativeHalfPowerRowsAreNotReportedNonElementary(t *testing.T) {
	for _, row := range sineNegativeHalfPower47d15Rows {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			// The half-angle substitution route (Ferratica-mdz9k) answers these rows first;
			// check its answer, then switch the new routes off so this test keeps exercising the
			// exact core's log part.
			monomialBaseRequireSubstitutionAnswer(t, row.expr, row.params)
			monomialBaseCoreStage(t)
			out, err := IntegrateExpr(row.expr, "x", &IntegrateOptions{
				Params: row.params, AllowSplit: true, AllowHeuristics: true, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("%v", err)
			}
			if out.Status == IntegrationStatusNonElementary || strings.Contains(out.Formatted, "Non-elementary") {
				t.Fatalf("reported non-elementary: status %v, %q", out.Status, out.Formatted)
			}
			if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
				t.Fatalf("no elementary exact result with a log part: status %v, exact %+v", out.Status, out.ExactResult)
			}
			if !strings.Contains(out.Formatted, "log(") {
				t.Fatalf("formatted answer carries no logarithm: %q", out.Formatted)
			}
		})
	}
}

// Core-only analogues over d/dx of the same residue structure: a PARAMETRIC quadratic residue
// orbit over a linear pole prime on the conic y² = c(1+x²). The tangent-line argument y − z(1+x)
// has divisor 2·P₊ − ∞₊ − ∞₋, so the orbit sum carries the coefficient z/2 (Trager Ch.5 §5.3:
// residue over the multiplicity of the realized divisor). Orbits over Q keep their older
// explicit arctan/log completion (see quadraticTangentBranchArgument).
func TestQuadraticOrbitTangentArgumentOverLinearPole(t *testing.T) {
	for _, row := range []struct {
		expr   string
		params []string
	}{
		{"sqrt(c*(1+x^2))/((x-1)*(x^2+1))", []string{"c"}},
		{"B*sqrt(c*(1+x^2))/((x-1)*(x^2+1)*f)", []string{"B", "c", "f"}},
	} {
		row := row
		t.Run(row.expr, func(t *testing.T) {
			out, err := IntegrateExpr(row.expr, "x", &IntegrateOptions{
				Params: row.params, AllowSplit: true, AllowHeuristics: false, Verify: true,
				DisplayMode: AlgebraicLogDisplayExplicit,
			})
			if err != nil {
				t.Fatalf("%v", err)
			}
			if out.ExactResult == nil || !out.ExactResult.IsElementary || len(out.ExactResult.LogParts) == 0 {
				t.Fatalf("exact core did not integrate: status %v, %q, exact %+v", out.Status, out.Formatted, out.ExactResult)
			}
			// The public string may come from the Euler last-resort route, which replaces an
			// uncertified core RootSum; the core's own log part carries the tangent orbit with the
			// multiplicity-2 coefficient z/2.
			halfZ := false
			for _, lp := range out.ExactResult.LogParts {
				if lp.RootCoeffPoly != nil && strings.Contains(lp.RootCoeffPoly.String(), "1/2") {
					halfZ = true
				}
			}
			if !halfZ {
				t.Fatalf("no log part with the tangent coefficient z/2: %+v (formatted %q)", out.ExactResult.LogParts, out.Formatted)
			}
		})
	}
}
