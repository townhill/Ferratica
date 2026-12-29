package cmd

import (
	"encoding/json"
	"strings"
	"testing"

	"ferratica/polynomial"
)

// `integrate --output json`: "status" is "non_elementary" only for a proof (integrate_eval.go,
// outcomeStatus), the residual integrals of a partial result are reported, and "answer_latex" uses
// only commands LaTeX defines.

func TestOutcomeStatusFollowsTheSemantics(t *testing.T) {
	const sentinel = "Non-elementary integral"
	with := func(s polynomial.IntegrationSemanticStatus) *polynomial.IntegrationOutcome {
		return &polynomial.IntegrationOutcome{Semantics: s}
	}
	for _, tc := range []struct {
		name, answer string
		outcome      *polynomial.IntegrationOutcome
		want         string
	}{
		{"proved", sentinel, with(polynomial.IntegrationSemanticProvedNonElementary), "non_elementary"},
		{"abelian certificate", sentinel, with(polynomial.IntegrationSemanticCertifiedAbelianIntegral), "non_elementary"},
		{"partial residual", sentinel, with(polynomial.IntegrationSemanticPartialResidual), "undecided"},
		{"unsupported", sentinel, with(polynomial.IntegrationSemanticUnsupported), "undecided"},
		{"unsupported special function", sentinel, with(polynomial.IntegrationSemanticUnsupportedSpecialFunction), "undecided"},
		{"elementary but unrendered", sentinel, with(polynomial.IntegrationSemanticProvedElementary), "undecided"},
		{"no outcome", sentinel, nil, "undecided"},
		{"undecided text", polynomial.UndecidedIntegralText, with(polynomial.IntegrationSemanticPartialResidual), "undecided"},
		{"stopped at the time limit", polynomial.UndecidedIntegralText, nil, "undecided"},
		{"answer", "log(x)", with(polynomial.IntegrationSemanticProvedElementary), "antiderivative"},
		{"answer, no outcome", "log(x)", nil, "antiderivative"},
	} {
		if got := outcomeStatus(tc.answer, tc.outcome); got != tc.want {
			t.Errorf("%s: outcomeStatus = %q, want %q", tc.name, got, tc.want)
		}
	}
}

func TestReportOutcomeResiduals(t *testing.T) {
	residuals := []polynomial.IntegrationResidual{
		{Expr: "exp(exp(x))", Variable: "x", Reason: "non-elementary residual from exact core"},
		{Expr: "1/log(x)", Variable: "x"},
	}
	out := integrateJSON{Status: "undecided"}
	out.reportOutcome(&polynomial.IntegrationOutcome{Semantics: polynomial.IntegrationSemanticPartialResidual, Residuals: residuals})
	if len(out.Residuals) != 2 || out.Residuals[0] != (residualJSON{"exp(exp(x))", "x", "non-elementary residual from exact core"}) ||
		out.Residuals[1] != (residualJSON{Integrand: "1/log(x)", Variable: "x"}) {
		t.Fatalf("residuals %+v", out.Residuals)
	}
	encoded, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(encoded), `"residuals":[{"integrand":"exp(exp(x))","variable":"x","reason":"non-elementary residual from exact core"},{"integrand":"1/log(x)","variable":"x"}]`) {
		t.Errorf("JSON %s", encoded)
	}
	// Only a partial_residual outcome reports them, and the key is absent when there are none.
	for _, o := range []*polynomial.IntegrationOutcome{
		{Semantics: polynomial.IntegrationSemanticUnsupportedSpecialFunction, Residuals: residuals},
		{Semantics: polynomial.IntegrationSemanticProvedNonElementary, Residuals: residuals},
		{Semantics: polynomial.IntegrationSemanticPartialResidual},
		nil,
	} {
		out := integrateJSON{Status: "undecided"}
		out.reportOutcome(o)
		encoded, err := json.Marshal(out)
		if err != nil {
			t.Fatal(err)
		}
		if strings.Contains(string(encoded), "residuals") {
			t.Errorf("unexpected residuals: %s", encoded)
		}
	}
}

// End to end: the status agrees with the semantics for every integral without an answer, and the
// answer text is a verdict only when the status is.
func TestIntegrateJSONNonElementaryOnlyWhenProved(t *testing.T) {
	for _, tc := range []struct{ expr, status, semantics string }{
		// The reported integrand: an elementary part plus a remainder the algebraic core certifies.
		{"RootOf(y^2-x^3-1,y)", "non_elementary", "proved_non_elementary"},
		{"x*RootOf(y^2-x^3-1,y)", "non_elementary", "proved_non_elementary"},
		{"1/RootOf(y^2-x^3-1,y)", "non_elementary", "certified_abelian_integral"},
		{"x^x", "non_elementary", "proved_non_elementary"},
		{"exp(exp(x))+log(x)", "non_elementary", "proved_non_elementary"},
		{"x^x*(log(x^2)/2+1)+log(x)", "undecided", "partial_residual"}, // elementary where log(x^2) = 2*log(x)
		{"exp(sin(x))", "non_elementary", "proved_non_elementary"},
		{"exp(sin(x))*exp(2*x)", "non_elementary", "proved_non_elementary"},
		{"x^x*(log(x^2)/2+1)", "undecided", "unsupported"}, // elementary only where log(x^2) = 2*log(x)
	} {
		evalTestFlags(t)
		outputSyntaxFlag = "json"
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{tc.expr, "x"}) })
		if runErr != nil {
			t.Fatalf("%s: %v", tc.expr, runErr)
		}
		got := decodeVerificationJSON(t, out)
		if got.Status != tc.status || got.Semantics != tc.semantics {
			t.Errorf("%s: status %q, semantics %q; want %q, %q", tc.expr, got.Status, got.Semantics, tc.status, tc.semantics)
		}
		proof := got.Semantics == "proved_non_elementary" || got.Semantics == "certified_abelian_integral"
		if (got.Status == "non_elementary") != proof {
			t.Errorf("%s: status %q with semantics %q", tc.expr, got.Status, got.Semantics)
		}
		wantAnswer := polynomial.UndecidedIntegralText
		if proof {
			wantAnswer = "Non-elementary integral"
		}
		if got.Answer != wantAnswer {
			t.Errorf("%s: answer %q, want %q", tc.expr, got.Answer, wantAnswer)
		}
	}
}

func TestIntegrateJSONAnswerLaTeXSpecialFunctions(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"ln(x)*exp(x)", `\operatorname{Ei}\left(x\right)`},
		{"sin(x)/x", `\operatorname{Si}\left(x\right)`},
		{"cos(x)/x", `\operatorname{Ci}\left(x\right)`},
		{"1/log(x)", `\operatorname{li}\left(x\right)`},
		{"erf(x)", `\operatorname{erf}\left(x\right)`},
		{"erfc(x)", `\operatorname{erfc}\left(x\right)`},
	} {
		evalTestFlags(t)
		outputSyntaxFlag = "json"
		var runErr error
		out := captureStdoutRepl(t, func() { runErr = integrateCmd.RunE(integrateCmd, []string{tc.expr, "x"}) })
		if runErr != nil {
			t.Fatalf("%s: %v", tc.expr, runErr)
		}
		var got struct {
			AnswerLaTeX string `json:"answer_latex"`
		}
		if err := json.Unmarshal([]byte(out), &got); err != nil {
			t.Fatalf("%s: %v\n%s", tc.expr, err, out)
		}
		if !strings.Contains(got.AnswerLaTeX, tc.want) {
			t.Errorf("%s: answer_latex %s, want it to contain %s", tc.expr, got.AnswerLaTeX, tc.want)
		}
		for _, bad := range []string{`\erf`, `\ei\`, `\si\`, `\ci\`, `\li\`} {
			if strings.Contains(got.AnswerLaTeX, bad) {
				t.Errorf("%s: answer_latex %s has the undefined command %s", tc.expr, got.AnswerLaTeX, bad)
			}
		}
	}
}
