package polynomial

import (
	"os"
	"strings"
)

// allowUnsafeArctanTanCollapse controls string-level branch-unsafe identities
// such as arctan(tan(u)) -> u. Disabled by default.
func allowUnsafeArctanTanCollapse() bool {
	v, ok := os.LookupEnv("BL_UNSAFE_ARCTAN_TAN_COLLAPSE")
	if !ok {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(v)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}

// allowLegacyStringSimplifiers controls whether three regex/string-based math rewrite passes
// (simplifyExpPowers, simplifySqrtPowers, simplifyFuncPowerParens) are applied in FinalizeOutput.
// They are superseded by the AST output pipeline and disabled by default. Set
// BL_LEGACY_STRING_SIMPLIFIERS=1 to re-enable them.
//
// The gate does NOT cover the tan-half-angle string rewrites (simplifyTanHalfAngle,
// simplifyTanHalfAngleAnyArg, ApplyTrigSimplification): FinalizeOutput runs those unconditionally,
// because they still handle Weierstrass forms the AST pipeline does not. An earlier version of this
// comment listed them as gated, which they never were. What guards them instead is the exactness
// check (acceptStringRewrite, rewrite_exactness.go): each rewrite is kept only when it is certified
// equal to its input over the differential field the two strings generate (or, for an antiderivative
// display, equal up to an additive constant), and the input is returned unchanged otherwise
// (Ferratica-oxmgk).
func allowLegacyStringSimplifiers() bool {
	v, ok := os.LookupEnv("BL_LEGACY_STRING_SIMPLIFIERS")
	if !ok {
		return false
	}
	switch strings.ToLower(strings.TrimSpace(v)) {
	case "1", "true", "yes", "on":
		return true
	default:
		return false
	}
}
