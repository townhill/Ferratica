package polynomial

import (
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// Rectified real primitive for the no-constant-term member of the affine trig-reciprocal family,
//
//	∫ dx / (c·cos(θ) + b·sin(θ)),   θ affine in x with constant θ'
//
// which is the family Ferratica-pi8b reports as emitting a log whose argument is negative
// on the real line.
//
// WHY THE HALF-ANGLE FORM CANNOT BE REPAIRED BY A SIGN. Running the integrand through t=tan(θ/2)
// gives ∫2dt/(−c·t² + 2b·t + c), whose denominator has discriminant 4(b²+c²) > 0 — ALWAYS two
// distinct real roots r₁ ≠ r₂. The partial-fraction primitive is therefore (1/√D)·log((t−r₁)/(t−r₂))
// up to sign, and a ratio of two real linear factors is NEGATIVE strictly between its roots and
// POSITIVE outside them. So no choice of overall sign is real-valued on all three t-intervals:
// flipping it merely swaps which branches evaluate and which return NaN.
//
// That is worth stating plainly because pi8b reports the defect as affecting only "some root
// orderings", with 1/(cos+sin) and 1/(2cos+sin) believed correct. They are not. Measured, both the
// reported cases and the two believed correct are positive only on the MIDDLE branch:
//
//	1/(cos−sin)  poles in t at −2.4142, 0.4142   middle arg +1.0000   outer args −0.2612, −3.8284
//	1/(cos+sin)  poles in t at −0.4142, 2.4142   middle arg +1.0000   outer args −0.2612, −3.8284
//
// The two "correct" cases only looked correct because the regression test sampled them at
// x = 0.3, 0.7, 1.1, 2.0 — every one of which lies inside that middle branch.
//
// A second, independent defect of any tan(θ/2) form: tan(θ/2) has a pole at θ=π, where the
// integrand is perfectly smooth, so back-substitution introduces a SPURIOUS singularity. Bronstein
// names exactly this (pdf/done/Bronstein.md): integrands rational in sin and cos "can always be
// transformed into rational functions via the change of variable u=tan(x/2), but the transcendental
// terms produced by Rioboo's algorithm can have new singularities when that change of variable is
// reversed"; rectifying transformations remove them (Exercise 2.8 works the arctan case).
//
// THE RECTIFIED FORM. Write the denominator as a single cosine,
//
//	c·cos θ + b·sin θ = R·cos(θ − φ),   R = √(b²+c²),  cos φ = c/R,  sin φ = b/R
//
// so the integral is (1/R)∫sec(θ−φ) dθ. Since d/du atanh(sin u) = cos u/(1 − sin²u) = sec u,
//
//	∫ sec u du = atanh(sin u)
//
// and with sin(θ−φ) = sin θ cos φ − cos θ sin φ = (c·sin θ − b·cos θ)/R the primitive is
//
//	(1/(θ'·R))·atanh((c·sin θ − b·cos θ)/R).
//
// This has NEITHER defect. Its argument is sin(θ−φ), so |arg| ≤ 1 everywhere, with equality exactly
// when cos(θ−φ) = 0 — that is, exactly at the integrand's own poles. The primitive is therefore real
// and finite on precisely the integrand's domain, with no spurious pole at θ=π and no branch on
// which it evaluates to NaN.
//
// Verified against Simpson quadrature to 9 decimal places on branches where the half-angle form is
// NaN, for (c,b) = (1,−1), (1,1), (3,1), (1,3), (2,1) and (5,−2).
func tryIntegrateReciprocalPureSinCos(parsed ast.Expr, variable string) (string, bool) {
	bin, ok := parsed.(*ast.BinaryExpr)
	if !ok || bin == nil || bin.Op != ast.BinaryDiv || !isOneLiteral(bin.Left) {
		return "", false
	}

	sinCoeff, cosCoeff, theta, ok := matchPureSinCosDenominator(bin.Right, variable)
	if !ok {
		return "", false
	}

	// Both coefficients must be present. A lone c·cos(θ) or b·sin(θ) is the classic
	// log|sec+tan| / log|tan(θ/2)| case, which other handlers already own; taking it here would
	// shadow them for no gain.
	if trigSymbolicIsZero(sinCoeff) || trigSymbolicIsZero(cosCoeff) {
		return "", false
	}

	// θ' must be a nonzero constant: the chain rule contributes the 1/θ' factor below, and a
	// non-constant θ' is a different (and generally non-elementary) problem.
	deriv, ok := parseDerivativeExpr(theta, variable)
	if !ok || deriv == nil || !isConstantWrtVar(deriv, variable) {
		return "", false
	}
	derivStr := cleanSymbolicTerm(formatExpr(deriv))
	if trigSymbolicIsZero(derivStr) {
		return "", false
	}

	thetaStr := stripOuterParens(formatExpr(theta))
	if thetaStr == "" {
		return "", false
	}

	b := wrapTrigFactor(sinCoeff)
	c := wrapTrigFactor(cosCoeff)
	scale := ""
	if strings.TrimSpace(derivStr) != "1" {
		scale = wrapTrigFactor(derivStr) + "*"
	}
	// R^2 = b^2 + c^2 = (b - i*c)(b + i*c) vanishes when b = s*i*c (s = +-1): then
	// c*cos(theta) + b*sin(theta) = c*exp(s*i*theta) (Euler, NIST Handbook 4.14.1-4.14.2) and
	// int 1/(c*exp(s*i*theta)) dx = s*i/(theta'*(c*cos(theta) + b*sin(theta))). The rectified atanh form
	// would divide by sqrt(0) (RUBI 4.7.7 1/(a*cos(c+d*x)+i*a*sin(c+d*x)), Ferratica-3pgle).
	// The two linear factors are tested separately: the field builder does not reduce i^2.
	for _, s := range []string{"", "-"} {
		if radicalStringIsZero("(" + b + ")-(" + s + "i*(" + c + "))") {
			den := "(" + scale + "(" + c + "*cos(" + thetaStr + ")+" + b + "*sin(" + thetaStr + ")))"
			return normalizeKeptPatternResult(s + "i/" + den), true
		}
	}
	// Parenthesise before squaring. wrapTrigFactor leaves a bare negative literal alone, so
	// "-1^2" would parse as -(1^2) and R would come out as sqrt(0) for cos(x)-sin(x).
	r := "sqrt((" + b + ")^2+(" + c + ")^2)"

	// (c·sin θ − b·cos θ)/R — this is sin(θ − φ), hence bounded by 1 in modulus.
	arg := "(" + c + "*sin(" + thetaStr + ")-" + b + "*cos(" + thetaStr + "))/" + r

	return normalizeKeptPatternResult("(1/(" + scale + r + "))*atanh(" + arg + ")"), true
}

// matchPureSinCosDenominator matches b·sin(θ) + c·cos(θ) with NO constant term, both coefficients
// constant with respect to variable and both trig calls sharing the same argument θ. It returns the
// sin and cos coefficients as symbolic strings together with θ.
//
// Deliberately strict: exactly two additive terms, one sin and one cos. Anything else — a constant
// term, a repeated function, mismatched arguments — belongs to the general affine family handled by
// tryIntegrateReciprocalAffineSinCos and is declined here rather than approximated.
func matchPureSinCosDenominator(expr ast.Expr, variable string) (sinCoeff, cosCoeff string, theta ast.Expr, ok bool) {
	terms := collectAddTerms(expr)
	if len(terms) != 2 {
		return "", "", nil, false
	}

	var sinArg, cosArg ast.Expr
	for _, term := range terms {
		fn, arg, coeff, matched := matchScaledSinCosTerm(term, variable)
		if !matched || arg == nil {
			return "", "", nil, false
		}
		if !symbolicCoeffIsConstant(coeff, variable) {
			return "", "", nil, false
		}
		switch fn {
		case "sin":
			if sinArg != nil {
				return "", "", nil, false // two sines: not this family
			}
			sinCoeff, sinArg = coeff, arg
		case "cos":
			if cosArg != nil {
				return "", "", nil, false // two cosines: not this family
			}
			cosCoeff, cosArg = coeff, arg
		default:
			return "", "", nil, false
		}
	}
	if sinArg == nil || cosArg == nil || !sameExprKey(sinArg, cosArg) {
		return "", "", nil, false
	}
	return sinCoeff, cosCoeff, sinArg, true
}

// symbolicCoeffIsConstant reports whether a coefficient produced by matchScaledSinCosTerm is free
// of the integration variable. The coefficient comes back as a string, so it is re-parsed rather
// than pattern-matched: x*sin(x) + cos(x) must be declined, and a textual check for the variable
// name would also reject a harmless parameter that merely contains that letter.
func symbolicCoeffIsConstant(coeff, variable string) bool {
	trimmed := strings.TrimSpace(coeff)
	if trimmed == "" {
		return false
	}
	parsed, errs := parser.Parse(trimmed)
	if len(errs) > 0 || parsed == nil {
		return false
	}
	return isConstantWrtVar(parsed, variable)
}
