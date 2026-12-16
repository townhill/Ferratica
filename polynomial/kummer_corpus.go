package polynomial

import (
	"fmt"
	"sort"
	"strings"

	"ferratica/parser"
)

const (
	kummerCorpusCategoryElementaryWin    = "elementary_win"
	kummerCorpusCategoryCertifiedDecline = "certified_decline"
	kummerCorpusCategoryProofBudgetLimit = "proof_budget_limit"
	kummerCorpusCategoryNotApplicable    = "not_applicable"

	kummerCorpusRecommendationDeferCyclotomic = "defer_cyclotomic_projectors_no_elementary_win_surface"
	kummerCorpusRecommendationReviewA4        = "review_cyclotomic_projectors_elementary_wins_present"
)

type kummerRouteCorpusCase struct {
	Name     string
	Expr     string
	Variable string
}

type kummerRouteCorpusEntry struct {
	Case       kummerRouteCorpusCase
	Diagnostic kummerRouteDiagnostic
	Category   string
	// Resolution records how the category was decided: "diagnostic" when the typed
	// shape/budget diagnosis already settles it, "route_attempt" when the real-route
	// integration attempt decided win-vs-decline, "parse_error" when the case text did not
	// parse, so the route was never attempted.
	Resolution string
}

// kummerCorpusAttemptRealRoute runs the actual radical-compositum candidate
// (tryIntegrateSeparableRadicalSum, the same entry the integration service uses) on the case,
// classifying candidate_pieces_not_attempted diagnostics into a real elementary win or a
// certified decline. The route itself only accepts exactly-certified or
// branch-safe-numerically-verified answers, so a true return here is a genuine win.
//
// The call is synchronous and has no wall clock: production integration code uses no fixed wall
// clocks, and a worker goroutine abandoned on expiry would keep running beside the caller. A
// caller that needs a hang bound (the gate test) supplies it. A case that does not parse was
// never attempted, so it is reported as not applicable rather than as a certified decline.
func kummerCorpusAttemptRealRoute(expr, variable string) (category, resolution string) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return kummerCorpusCategoryNotApplicable, "parse_error"
	}
	normalized := normalizeIntegrationServiceAST(parsed, variable)
	if _, ok := tryIntegrateSeparableRadicalSum(normalized, variable); ok {
		return kummerCorpusCategoryElementaryWin, "route_attempt"
	}
	return kummerCorpusCategoryCertifiedDecline, "route_attempt"
}

type kummerRouteCorpusSummary struct {
	Total                    int
	HigherDegreeNonMonomial  int
	ElementaryWins           int
	CertifiedDeclines        int
	ProofBudgetLimits        int
	NotApplicable            int
	ByReason                 map[string]int
	Entries                  []kummerRouteCorpusEntry
	CyclotomicRecommendation string
}

func defaultKummerRouteCorpusCases() []kummerRouteCorpusCase {
	return []kummerRouteCorpusCase{
		{
			Name:     "independent 3x3 cube-root sum denominator",
			Expr:     "1/((1+x)^(1/3)+(1+x^2)^(1/3))",
			Variable: "x",
		},
		{
			Name:     "independent mixed 2x3 sum denominator",
			Expr:     "1/(sqrt(1+x)+(1+x^2)^(1/3))",
			Variable: "x",
		},
		{
			Name:     "3x3x2 norm-model budget denominator",
			Expr:     "1/((1+x)^(1/3)+(1+x^2)^(1/3)+(1+x^3)^(1/2))",
			Variable: "x",
		},
		{
			Name:     "4x4 norm-model budget denominator",
			Expr:     "1/((1+x)^(1/4)+(1-x)^(1/4))",
			Variable: "x",
		},
		{
			// The RUBI P1 input (Ferratica-6g3n): x^(1/3) and sqrt(x) generate the
			// genuine degree-6 basis Q(x)(x^(1/6)); the Q(x)-only Kummer inverse rationalizes
			// 1/(y1*y2-1) and the decomposed pieces integrate in Q(x)(sqrt(x)) — the corpus's
			// first real elementary win, achieved WITHOUT cyclotomic machinery.
			Name:     "mixed same-base 3x2 sum denominator (RUBI P1)",
			Expr:     "1/((-1)/x^(1/3)+sqrt(x))",
			Variable: "x",
		},
		{
			Name:     "degree-2 sign-flip control",
			Expr:     "1/(sqrt(1+x)+sqrt(1-x))",
			Variable: "x",
		},
		{
			Name:     "higher-degree monomial denominator control",
			Expr:     "1/((1+x)^(1/3)*(1+x^2)^(1/3))",
			Variable: "x",
		},
	}
}

func kummerRouteCorpusReport(cases []kummerRouteCorpusCase) kummerRouteCorpusSummary {
	summary := kummerRouteCorpusSummary{
		Total:    len(cases),
		ByReason: make(map[string]int),
	}
	for _, tc := range cases {
		variable := tc.Variable
		if strings.TrimSpace(variable) == "" {
			variable = "x"
		}
		diag := diagnoseKummerRouteString(tc.Expr, variable)
		category := kummerCorpusCategoryNotApplicable
		resolution := "diagnostic"
		if kummerDiagnosticIsHigherDegreeNonMonomial(diag) {
			summary.HigherDegreeNonMonomial++
			switch diag.Status {
			case kummerRouteStatusCandidate, kummerRouteStatusAccepted:
				// The diagnostic dry run never attempts the per-piece integrations (it must be
				// bounded on ordinary traced calls); the corpus resolves candidates by running
				// the real route.
				category, resolution = kummerCorpusAttemptRealRoute(tc.Expr, variable)
			case kummerRouteStatusDeclined:
				if kummerReasonIsProofBudgetLimit(diag.Reason) {
					category = kummerCorpusCategoryProofBudgetLimit
				} else {
					category = kummerCorpusCategoryCertifiedDecline
				}
			}
			switch category {
			case kummerCorpusCategoryElementaryWin:
				summary.ElementaryWins++
			case kummerCorpusCategoryCertifiedDecline:
				summary.CertifiedDeclines++
			case kummerCorpusCategoryProofBudgetLimit:
				summary.ProofBudgetLimits++
			default:
				summary.NotApplicable++
			}
		} else {
			summary.NotApplicable++
		}
		reason := diag.Reason
		if strings.TrimSpace(reason) == "" {
			reason = "<" + category + ">"
		}
		summary.ByReason[reason]++
		summary.Entries = append(summary.Entries, kummerRouteCorpusEntry{
			Case:       kummerRouteCorpusCase{Name: tc.Name, Expr: tc.Expr, Variable: variable},
			Diagnostic: diag,
			Category:   category,
			Resolution: resolution,
		})
	}
	summary.CyclotomicRecommendation = kummerCorpusRecommendation(summary)
	return summary
}

func kummerDiagnosticIsHigherDegreeNonMonomial(diag kummerRouteDiagnostic) bool {
	return diag.HasHigherDegree && diag.DenominatorKind == "sum" && diag.DenominatorTerms >= 2
}

func kummerReasonIsProofBudgetLimit(reason string) bool {
	return reason == kummerReasonNormModelTooLarge ||
		reason == kummerReasonSingleRadicalDenominatorCertBudget ||
		reason == kummerReasonCrossRadicalDegreeBudget ||
		strings.Contains(reason, "budget")
}

func kummerCorpusRecommendation(summary kummerRouteCorpusSummary) string {
	if summary.ElementaryWins > 0 {
		return kummerCorpusRecommendationReviewA4
	}
	return kummerCorpusRecommendationDeferCyclotomic
}

// KummerRouteCorpusString exposes the bounded A3 ROI accounting report used by
// the radical-compositum plan to decide whether A4/A5 cyclotomic projectors
// have enough current elementary-win surface to justify broad implementation.
func KummerRouteCorpusString() string {
	return formatKummerRouteCorpusReport(kummerRouteCorpusReport(defaultKummerRouteCorpusCases()))
}

func formatKummerRouteCorpusReport(summary kummerRouteCorpusSummary) string {
	var b strings.Builder
	fmt.Fprintf(&b, "kummer_route_corpus: total=%d; higher_degree_non_monomial=%d; elementary_wins=%d; certified_declines=%d; proof_budget_limits=%d; not_applicable=%d; recommendation=%s",
		summary.Total,
		summary.HigherDegreeNonMonomial,
		summary.ElementaryWins,
		summary.CertifiedDeclines,
		summary.ProofBudgetLimits,
		summary.NotApplicable,
		summary.CyclotomicRecommendation,
	)
	reasons := make([]string, 0, len(summary.ByReason))
	for reason := range summary.ByReason {
		reasons = append(reasons, reason)
	}
	sort.Strings(reasons)
	if len(reasons) > 0 {
		b.WriteString("\nreasons:")
		for _, reason := range reasons {
			fmt.Fprintf(&b, "\n  %s=%d", reason, summary.ByReason[reason])
		}
	}
	if len(summary.Entries) > 0 {
		b.WriteString("\ncases:")
		for _, entry := range summary.Entries {
			fmt.Fprintf(
				&b,
				"\n  %s: category=%s; status=%s; reason=%s; degrees=%s; basis=%d; denominator=%s/%d",
				entry.Case.Name,
				entry.Category,
				entry.Diagnostic.Status,
				emptyAs(entry.Diagnostic.Reason, "<accepted>"),
				formatKummerIntSlice(entry.Diagnostic.RadicalDegrees),
				entry.Diagnostic.BasisDimension,
				emptyAs(entry.Diagnostic.DenominatorKind, "unknown"),
				entry.Diagnostic.DenominatorTerms,
			)
		}
	}
	return b.String()
}
