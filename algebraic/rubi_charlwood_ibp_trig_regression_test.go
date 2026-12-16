package algebraic_test

// Regression for the RUBI-audit Charlwood expected-elementary SKIPs fixed by two general
// last-resort routes (both differentiation-checked before returning, placed at the final
// would-be "Non-elementary integral" point so they never preempt succeeding paths):
//
//  1. PRIMITIVE-COFACTOR INTEGRATION BY PARTS (Ferratica-822g,
//     polynomial/integrate_primitive_cofactor_ibp.go): ∫f·w = w·∫f − ∫(∫f)·w' for a
//     primitive factor w ∈ {arcsin…log}, recursing through the full pipeline — covers
//     multi-primitive products (arcsin·log; log·asinh), non-quadratic radical cofactors
//     (x³·arcsin(x)/√(1−x⁴), via conjugate rationalization of the substitution image of
//     ∫x³/√(1−x⁴)) and trig-tower cofactors (log(sin x)/(1+sin x)).
//
//  2. TRIG ODD-COFACTOR SUBSTITUTION (Ferratica-fkuo,
//     polynomial/integrate_trig_odd_cofactor_substitution.go): trig integrands of one
//     common argument that turn algebraic under u = sin θ / u = cos θ, with sec/csc/tan/cot
//     normalized to sin/cos, rational radicands square-extracted, and a sign-carrying
//     √(u²R)/u variant for global (both-branch) validity — ∫sec(x)/√(sec⁴x−1) dx.
//
// Verification here is the complex-capable numeric derivative check shared with the
// cubic-root regression (results may contain complex intermediates and floor-corrected
// arctan terms).

import (
	"testing"
)

// TestCharlwoodPrimitiveCofactorIBPFamily: products of primitive extensions with algebraic,
// radical, and trig cofactors (RUBI audit Charlwood #43, #48, #51, #56 shapes plus family
// variations).
// charlwoodPrimitiveCofactorCorpus is resolved identically by the parent and by the
// process-isolated child, so a case key alone identifies the work.
func charlwoodPrimitiveCofactorCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"arcsin(x)*log(x)", 0.05, 0.95},                       // RUBI audit (Charlwood #43)
		{"arccos(x)*log(x)", 0.05, 0.95},                       // same mixed-primitive IBP over sqrt(1-x^2)
		{"arcsinh(x)*log(x)", 0.05, 2.0},                       // same mixed-primitive IBP over sqrt(1+x^2)
		{"x*log(1+x^2)*log(x+sqrt(1+x^2))/sqrt(1+x^2)", -3, 3}, // RUBI audit (Charlwood #48)
		{"x^3*arcsin(x)/sqrt(1-x^4)", -0.9, 0.9},               // RUBI audit (Charlwood #51)
		{"log(sin(x))/(1+sin(x))", 0.2, 2.8},                   // RUBI audit (Charlwood #56)
	}
}

// TestCharlwoodPrimitiveCofactorIBPFamily runs each case under the process-isolated hang bound.
// polynomial.IntegrateString reaches IntegrateExpr with TimeLimit ZERO, and even when set that
// limit is cooperative and cannot interrupt a single exact operation, so a genuine non-termination
// must be caught by killing a child rather than by abandoning a goroutine (the previous time.After
// pattern) or by a package timeout (the gate runs -timeout 0). Ferratica-3xyw.
func TestCharlwoodPrimitiveCofactorIBPFamily(t *testing.T) {
	runCubicRootCorpus(t, "charlwood-ibp")
}

// TestCharlwoodTrigOddCofactorSubstitution: trig-radical integrands rationalized by the
// u = sin θ substitution with the sign-carrying radical form.
func charlwoodTrigOddCofactorCorpus() []cubicRootCase {
	return []cubicRootCase{
		{"sec(x)/sqrt(-1+sec(x)^4)", 0.15, 1.4}, // RUBI audit (Charlwood #58)
	}
}

// TestCharlwoodTrigOddCofactorSubstitution is process-isolated for the same reason as every other
// caller of assertCubicRootAntiderivativeInChild: that helper calls the unbounded
// polynomial.IntegrateString synchronously (Ferratica-3xyw).
func TestCharlwoodTrigOddCofactorSubstitution(t *testing.T) {
	runCubicRootCorpus(t, "charlwood-trig-odd")
}
