package polynomial

import (
	"ferratica/parser"
	"testing"
	"time"
)

func TestParallelRischPolynomial_SucceedsOnBasicCases(t *testing.T) {
	tests := []struct {
		name string
		expr string
	}{
		{"OneOverX", "1/x"},                      // log(x)
		{"OneOverXPlus1", "1/(x+1)"},             // log(x+1)
		{"XOverX2Plus1", "x/(x^2+1)"},            // (1/2)*log(x^2+1)
		{"ExpOverExpPlus1", "exp(x)/(exp(x)+1)"}, // log(exp(x)+1)
		{"Log", "log(x)"},                        // x*log(x)-x
		{"LogOverX", "log(x)/x"},                 // (1/2)*log(x)^2
		{"Log2OverX", "log(x)^2/x"},              // (1/3)*log(x)^3
		{"XLogX", "x*log(x)"},                    // (x^2/2)*log(x) - x^2/4
		{"Exp", "exp(x)"},                        // exp(x)
		{"XExpX", "x*exp(x)"},                    // x*exp(x)-exp(x)
		{"X2ExpX", "x^2*exp(x)"},                 // x^2*exp(x)-2x*exp(x)+2exp(x)
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.expr)
			if len(errs) > 0 {
				t.Fatalf("parse(%q) error: %s", tc.expr, errs[0].Message)
			}

			builder := NewFieldBuilder("x")
			rf, err := builder.BuildNormalized(parsed)
			if err != nil {
				t.Fatalf("BuildNormalized(%q) error: %v", tc.expr, err)
			}

			anti, logTerms, ok := tryParallelRischPolynomialWithLogs(rf, builder.Field)
			if !ok {
				t.Fatalf("tryParallelRischPolynomialWithLogs(%q): expected success", tc.expr)
			}

			D := builder.Field.DerivOp
			got := D.DerivRationalFunc(anti).Simplify()
			for _, term := range logTerms {
				if term.Arg == nil || parallelCoeffIsZero(term.Coeff, builder.Field) {
					continue
				}
				Dq := D.DerivPolyMV(term.Arg)
				if Dq == nil || Dq.IsZero() {
					continue
				}
				w := Dq.Div(NewRationalFunc(term.Arg, polyOne)).Simplify()
				got = got.Add(w.Mul(term.Coeff)).Simplify()
			}
			want := rf.Simplify()
			if !rationalFuncEqual(got, want) {
				t.Fatalf("D(anti)+logparts != f for %q: got %s, want %s (anti=%s, logTerms=%d)", tc.expr, got, want, anti, len(logTerms))
			}
		})
	}
}

func TestParallelRischPolynomialWithLogs_FailsOnOneOverX2(t *testing.T) {
	parsed, errs := parser.Parse("1/x^2")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}
	if _, _, ok := tryParallelRischPolynomialWithLogs(rf, builder.Field); ok {
		t.Fatalf("expected heuristic to fail for 1/x^2 (needs rational v with x in denominator)")
	}
}

func TestParallelRischPolynomial_FailsOnKnownNonElementary(t *testing.T) {
	// ∫ exp(x)*log(x) dx involves the exponential integral (Ei), so the heuristic
	// should fail (and let the full integrator decide).
	parsed, errs := parser.Parse("exp(x)*log(x)")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}
	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}
	if _, _, ok := tryParallelRischPolynomialWithLogs(rf, builder.Field); ok {
		t.Fatalf("expected heuristic to fail for non-elementary integral candidate")
	}
}

func TestParallelRischASTCandidates_FractionalPowerProductRulePlusLog(t *testing.T) {
	expr := "(5*x^2+3*(e^x+x)^(1/3)+e^x*(3*x+2*x^2))/(x*(e^x+x)^(1/3))"
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	cands := GenerateCandidatesForParallelRisch(parsed, "x")
	keys := candidateKeySet(cands)
	if !keys["(log x)"] {
		t.Fatalf("candidate generator omitted log(x)")
	}
	if !keys["(* x (^ (+ (^ e x) x) 2/3))"] && !keys["(* (^ (+ (^ e x) x) 2/3) x)"] {
		t.Fatalf("candidate generator omitted x*(e^x+x)^(2/3); keys=%v", keys)
	}
	inCap := false
	for i, c := range cands {
		if i >= 180 {
			break
		}
		if c.Key == "(* x (^ (+ (^ e x) x) 2/3))" || c.Key == "(* (^ (+ (^ e x) x) 2/3) x)" {
			inCap = true
			break
		}
	}
	if !inCap {
		t.Fatalf("x*(e^x+x)^(2/3) candidate appears only after the Step C cap")
	}

	builder := NewFieldBuilder("x")
	integrand, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized integrand: %v", err)
	}
	rawCandidates := []string{"log(x)", "x*(e^x+x)^(2/3)"}
	cols := make([]candidateColumn, 0, len(rawCandidates))
	for _, raw := range rawCandidates {
		candAST, candErrs := parser.Parse(raw)
		if len(candErrs) > 0 {
			t.Fatalf("parse candidate %q: %s", raw, candErrs[0].Message)
		}
		phi, err := builder.BuildNormalized(candAST)
		if err != nil {
			t.Fatalf("BuildNormalized candidate %q: %v", raw, err)
		}
		dphi := builder.Field.DerivOp.DerivRationalFunc(phi).Simplify()
		cols = append(cols, candidateColumn{phi: phi, dphi: dphi})
	}
	if anti, ok := solveDerivativeCombinationForAntiderivative(integrand, builder.Field, cols, time.Time{}); !ok || anti == nil {
		t.Fatalf("minimal candidate solve failed; dlog=%s, dproduct=%s, integrand=%s", cols[0].dphi, cols[1].dphi, integrand)
	}

	fullBuilder := NewFieldBuilder("x")
	anti, fullIntegrand, ok := tryParallelRischFromASTCandidatesInBuilder(fullBuilder, parsed, time.Time{})
	if !ok || anti == nil {
		t.Fatalf("tryParallelRischFromASTCandidates(%q): expected exact product-rule antiderivative", expr)
	}

	got := fullBuilder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	if CertifyZeroInField(got.Sub(fullIntegrand), fullBuilder.Field).Status != ZeroInFieldZero {
		t.Fatalf("D(%s) != %s; got %s", anti, expr, got)
	}
}

func TestIntegrateString_FractionalPowerProductRulePlusLog(t *testing.T) {
	testCases := []struct {
		name string
		expr string
	}{
		{
			name: "ReportedExpPlusXCubeRoot",
			expr: "(5*x^2+3*(e^x+x)^(1/3)+e^x*(3*x+2*x^2))/(x*(e^x+x)^(1/3))",
		},
		{
			name: "ScaledProductRuleVariation",
			expr: "2*(e^x+x)^(2/3)+(4/3)*x*(e^x+1)/(e^x+x)^(1/3)+5/x",
		},
	}

	for _, tc := range testCases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q) error: %v", tc.expr, err)
			}
			if got == "" || IsNoElementaryAnswerOutput(got) {
				t.Fatalf("IntegrateString(%q) = %q, want elementary product-rule primitive", tc.expr, got)
			}
			ver := VerifyByDifferentiation(tc.expr, got, "x")
			if ver == nil || !ver.Valid {
				t.Fatalf("verification failed for %q -> %q: %+v", tc.expr, got, ver)
			}
		})
	}
}
