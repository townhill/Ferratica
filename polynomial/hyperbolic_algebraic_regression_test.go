package polynomial

import (
	"fmt"
	"strings"
	"testing"
)

// Ferratica-23vv (final round, item 5b; follow-up bead cllv): the builder reads hyperbolic calls
// as opaque constants, so no exact field certificate can decide a hyperbolic answer, and the compact
// hyperbolic spelling (cosh(x), sqrt(1-tanh(x)^2)) is no longer accepted without one. What ships now is
// the exact core's exp spelling, which the independent refuter does not refute and complex AD confirms.
// The pin is therefore "no refuted answer ships": never a non-elementary verdict, no log(exp( form, no
// refuted Success, and a Success must carry either the original hyperbolic tokens or, for the exp
// spelling, an independently verified derivative (pin23vvAnswerChecks); the 1/2 factor check is kept.
// cllv restores the hyperbolic spelling.
func TestHyperbolicAlgebraicRadical(t *testing.T) {
	tests := []struct {
		name        string
		expr        string
		allowTokens []string
		requireHalf bool
	}{
		{
			name: "tanh(x)/sqrt(1-tanh(x)^2)",
			expr: "tanh(x)/sqrt(1-tanh(x)^2)",
			allowTokens: []string{
				"sqrt(1-(tanh(x))^2)",
				"cosh(x)",
			},
		},
		{
			name: "tanh(2*x)/sqrt(1-tanh(2*x)^2)",
			expr: "tanh(2*x)/sqrt(1-tanh(2*x)^2)",
			allowTokens: []string{
				"sqrt(1-(tanh(2*x))^2)",
				"cosh(2*x)",
			},
			requireHalf: true,
		},
	}

	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			noRefutedAnswerShips23vv(t, tc.expr, nil, func(result string) string {
				if strings.Contains(result, "log(exp(") {
					return "an incorrect log(exp(...)) form"
				}
				ok := false
				for _, token := range tc.allowTokens {
					if strings.Contains(result, token) {
						ok = true
						break
					}
				}
				if !ok {
					// The exp spelling: accept it only when complex AD confirms the derivative.
					if good, why := pin23vvAnswerChecks(tc.expr, result, "x"); !good {
						return fmt.Sprintf("neither one of %v nor an independently verified exp spelling: %s", tc.allowTokens, why)
					}
				}
				if tc.requireHalf {
					if !(strings.Contains(result, "1/2") || strings.Contains(result, "/2") || strings.Contains(result, "1/4")) {
						return "expected a fractional factor"
					}
				}
				return ""
			})
		})
	}
}
