package polynomial

import (
	"strings"
	"testing"

	"ferratica/parser"
)

// quarticExpLogPart integrates src over the exp tower and returns its single log part.
func quarticExpLogPart(t *testing.T, src string) LogPart {
	t.Helper()
	parsed, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %s: %v", src, errs)
	}
	builder := NewFieldBuilderWithParams("x", nil)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build %s: %v", src, err)
	}
	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil || res == nil || len(res.LogParts) != 1 {
		t.Fatalf("integrate %s: err=%v res=%+v", src, err, res)
	}
	return res.LogParts[0]
}

// The exact core writes ∫ e^x*sech(2x) dx = Σ_{16z^4+1=0} z*log(1 - 2*z*t1), t1 = e^x. Its explicit
// rendering is k/√2*log((t1²−√2t1+1)/(t1²+√2t1+1)) + k√2*(arctan(√2t1−1) + arctan(√2t1+1)) with
// k = 1/2: the log orientation that the base-field formatter uses for Σ_{256z^4+1=0} z*log(4zx−1),
// and the one whose derivative is 2t1²/(t1^4+1). The inverted orientation differentiates to
// 2/(t1^4+1) and was refuted by complex AD (RUBI batch 16, e^x*sech(2*x) undecided).
func TestQuarticLogOrientationExpTowerB16(t *testing.T) {
	lp := quarticExpLogPart(t, "exp(x)*sech(2*x)")
	if lp.CoeffPoly.Degree() != 4 || lp.ArgPoly.Degree() != 1 {
		t.Fatalf("unexpected log-part shape coeff=%s arg=%s", lp.CoeffPoly.String(), lp.ArgPoly.String())
	}
	got := tryFormatSqrtTanLogLinear(lp, "x")
	if got == "" {
		t.Fatalf("formatter declined coeff=%s arg=%s", lp.CoeffPoly.String(), lp.ArgPoly.String())
	}
	for _, want := range []string{
		"log((t1^2-sqrt(2)*t1+1)/(t1^2+sqrt(2)*t1+1))",
		"arctan(sqrt(2)*t1-1)",
		"arctan(sqrt(2)*t1+1)",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("explicit form %q lacks %q", got, want)
		}
	}
	if strings.Contains(got, "log((t1^2+sqrt(2)*t1+1)/(t1^2-sqrt(2)*t1+1))") {
		t.Errorf("explicit form %q has the inverted log orientation", got)
	}
}

// The base-field formatter and the tower formatter must agree on the same residue data: the log part
// of ∫ 2x²/(x^4+1) dx renamed to a tower generator renders with the same orientation.
func TestQuarticLogOrientationMatchesBaseFieldB16(t *testing.T) {
	parsed, errs := parser.Parse("2*x^2/(x^4+1)")
	if len(errs) > 0 {
		t.Fatalf("parse: %v", errs)
	}
	builder := NewFieldBuilderWithParams("x", nil)
	fNum, fDen, err := builder.BuildFraction(parsed)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	res, err := Integrate(fNum, fDen, builder.Field)
	if err != nil || res == nil || len(res.LogParts) != 1 {
		t.Fatalf("integrate: err=%v res=%+v", err, res)
	}
	lp := res.LogParts[0]
	base := tryFormatX2OverX4Plus1LogLinear(lp, "x")
	tower := tryFormatSqrtTanLogLinear(lp, "w") // "x" is not the base variable here, so the tower path applies
	if base == "" || tower == "" {
		t.Fatalf("formatters declined: base=%q tower=%q (coeff=%s arg=%s)", base, tower, lp.CoeffPoly.String(), lp.ArgPoly.String())
	}
	if base != tower {
		t.Errorf("orientation disagreement:\n base : %s\n tower: %s", base, tower)
	}
}

// End to end: the answer is shipped (no refutation veto) and carries the correct log.
func TestExpSechTwoXShipsCertifiedAnswerB16(t *testing.T) {
	out, err := IntegrateString("exp(x)*sech(2*x)", "x")
	if err != nil {
		t.Fatalf("IntegrateString: %v", err)
	}
	if strings.Contains(out, "Non-elementary") || strings.Contains(out, UndecidedIntegralText) {
		t.Fatalf("no answer shipped: %s", out)
	}
	if !strings.Contains(out, "log(") || !strings.Contains(out, "arctan(") {
		t.Fatalf("unexpected answer shape: %s", out)
	}
}
