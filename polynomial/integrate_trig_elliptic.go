package polynomial

// Trigonometric integrands with ONE square root of a linear form, reduced to Legendre's incomplete
// elliptic integrals F, E and Pi (RUBI 4.1.x / 4.2.x). Post-failure route.
//
// CLASS. f(x) = R(sin u, cos u) * (A + B*t)^(k/2), k odd, u = p*x + q, with R rational with parameters
// in its coefficients, and t one of sin u, cos u (E1), or R(sin u, cos u)*(A + B*sin(u)^2)^(k/2) (E2). The
// spellings tan, cot, sec, csc and a base c*T^(+-1) of the radical are accepted: the ratio of
// base^r to T^(+-r) is locally constant and is kept as written in the answer.
//
// MATHEMATICS (NIST Handbook chapter 19, Legendre forms 19.2.4, 19.2.5, 19.2.7).
//  1. Half angle (E1). For a cosine radical put v = u, for a sine radical v = u - pi/2 (so sin u = cos v,
//     cos u = -sin v), phi = v/2, S = sin phi, C = cos phi, w = S^2. Then cos v = 1 - 2w, sin v = 2 S C
//     and A + B cos v = T0 (1 - m w) with T0 = A + B, m = 2B/(A + B). For E2 phi = u, w = sin(u)^2 and
//     T = T0 (1 - m w) with T0 = A, m = -B/A.
//  2. Every rational function of (S, C) is c0(w) + c1(w) S + c2(w) C + c3(w) S C (S^2 = w, C^2 = 1 - w).
//     The components c1, c2, c3 times Delta = sqrt(1 - m w) are ELEMENTARY (S dphi = -d(C), C dphi = d(S),
//     S C dphi = dw/2) and are integrated by the ordinary pipeline as a nested request.
//  3. The component c0: int c0(w) Delta dphi = int g(w)/Delta dphi with g = c0 (1 - m w). With
//     Phi[h] = (1 - 2w)(1 - m w) h - m w (1 - w) h + 2 w (1 - w)(1 - m w) h', the identity
//     D[S C Delta h(w)] = Phi[h]/Delta follows from dw/dphi = 2 S C, D(S C) = 1 - 2w, D Delta = -m S C/Delta.
//     Together with D F = 1/Delta (19.2.4), D E = Delta = (1 - m w)/Delta (19.2.5) and
//     D Pi(nu) = 1/((1 - nu w) Delta) (19.2.7), the antiderivative is
//        S C Delta h(w) + cF F(phi|m) + cE E(phi|m) + sum_nu c_nu Pi(nu; phi|m).
//     The poles of g sit at w0 in {0, 1, 1/m} (degenerate: h has the same pole order, no Pi) or at other
//     w0 = 1/nu (h has order one less and a Pi(nu) absorbs the simple pole); the polynomial part of
//     degree n of g needs h of degree n - 2 because Phi raises the degree by two (m != 0). The unknowns
//     (numerator of h, cF, cE, c_nu) are the solution of a linear system over K = Q(parameters), solved
//     exactly. Poles at other places (an irreducible quadratic in w, as for 1/(a + b sin u)) are
//     DECLINED: they need Pi with algebraic nu.
//  4. Written back in the original sin u, cos u; phi = u/2 or (u - pi/2)/2 or u; the radical is
//     sqrt(T) = [sqrt(T)/sqrt(T/T0)] * Delta with the bracket locally constant.
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides. A
// decline is "not handled", never a verdict. The route is a post-failure fallback (it never runs on
// an integrand that already has an antiderivative) and declines inside nested requests.

import (
	"fmt"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

type ellipticMode int

const (
	ellipticModeCos   ellipticMode = iota // radical linear in cos u, phi = u/2
	ellipticModeSin                       // radical linear in sin u, phi = (u - pi/2)/2
	ellipticModeSq                        // radical linear in sin(u)^2, phi = u
	ellipticModeShift                     // radical linear in sin(u) cos(u), phi = u - pi/4
	ellipticModeT                         // two-radical route: sin u is the variable t of K(t) (integrate_trig_elliptic_tworad.go)
)

const (
	ellipticMaxAtoms  = 4
	ellipticMaxPower  = 24
	ellipticMaxDegree = 40
)

// ---- hook ----

func ellipticTrigShape(e ast.Expr, variable string) bool {
	hasTrig, hasRadical := false, false
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.BinaryExpr:
			if v.Op == ast.BinaryPow {
				if r, ok := ratOfExpr(v.Right); ok && !r.IsInt() && containsVariable(v.Left, variable) {
					hasRadical = true
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.CallExpr:
			if v.Callee != nil {
				name := strings.ToLower(v.Callee.Name)
				if isTrigName(name) {
					hasTrig = true
				}
				if name == "sqrt" {
					hasRadical = true
				}
			}
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return hasTrig && hasRadical
}

func trigEllipticFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ellipticTrigShape(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	// Radical splits up to a locally constant unit (integrate_trig_elliptic_radical_split.go):
	// sqrt(e*tan u) = sqrt(e sin u cos u)/cos u (shift mode), and (a+b*sec u)^r = (a cos u+b)^r cos(u)^(-r)
	// (cos mode, csc/sin mirror), which leaves ONE radical when the powers of cos u combine to an integer.
	// They run first: a radicand with a reciprocal power is linear in no mode, and the plain run spends
	// seconds per mode declining it. A split answer that does not certify falls back to the plain run.
	var answer string
	var ver *VerificationResult
	linear := func() (string, bool) {
		return integrateByLinearTerms(parsed, variable, func(term string) (string, bool) {
			out, okT := trigEllipticFallbackOutcome(term, variable, nil, opts, nil)
			if !okT {
				return "", false
			}
			return out.Formatted, true
		})
	}
	linearFirst := linearTermsHaveSymbolicCoefficients(parsed, variable)
	if linearFirst {
		if total, ok := linear(); ok {
			if v := verifyHypergeometricAnswerByComplexAD(expr, total, variable); v.Certifies() {
				answer, ver = total, v
			}
		}
	}
	for _, run := range []func() (string, bool){
		func() (string, bool) { return ellipticRunSplits(parsed, variable, params, opts) },
		func() (string, bool) { return ellipticRun(parsed, variable, params, opts) },
	} {
		if ver != nil {
			break
		}
		candidate, ok := run()
		if !ok {
			continue
		}
		v := verifyHypergeometricAnswerByComplexAD(expr, candidate, variable)
		if !v.Certifies() {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic not certified on %q: %s (%s)\n", expr, candidate, v.Details)
			}
			continue
		}
		answer, ver = candidate, v
		break
	}
	if ver == nil {
		// A + B sec u + C sec(u)^2 beside the radical: one reduction per term (integrateByLinearTerms)
		if linearFirst {
			return nil, false
		}
		total, ok := linear()
		if !ok {
			return nil, false
		}
		v := verifyHypergeometricAnswerByComplexAD(expr, total, variable)
		if !v.Certifies() {
			return nil, false
		}
		answer, ver = total, v
	}
	reason := "Half-angle substitution to Legendre form and reduction to F, E, Pi (NIST Handbook 19.2.4, 19.2.5, 19.2.7), " +
		"the components odd in sin or cos integrated elementarily; the answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "trig-elliptic-reduction", "Trigonometric Elliptic Reduction", reason), true
}

func ellipticRun(parsed ast.Expr, variable string, params []string, opts *IntegrateOptions) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "trig-elliptic panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	return ellipticAnswer(parsed, variable, params, opts)
}
