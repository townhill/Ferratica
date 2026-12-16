package polynomial

// R(x) * prod (a_i + b_i x)^(k_i/2) with k_i odd and THREE or FOUR distinct linear forms under half-integer
// powers (RUBI 1.1.1.x "Linear" products, special rows): the curve y^2 = prod (a_i + b_i x) has genus 1 and
// the antiderivative is reduced to Legendre F, E, Pi. Post-failure route, outermost request only.
//
// MATHEMATICS (NIST Handbook chapter 19: 19.2.4, 19.2.5, 19.2.7 for D F, D E, D Pi; 19.14 and 19.29 for the
// reduction of integrals over a product of linear factors to Legendre form).
//  1. f = R_tot(x)/S(x) with S = prod sqrt(l_i) and R_tot = R*Q a product of integer powers of linear forms
//     times a polynomial; the user's radicals equal the principal ones up to a locally constant unit, which is
//     kept as the written ratio when a fractional power of a product was split (Corless-Jeffrey Thm 1-5).
//  2. With the branch points ordered a, b, c, (d), the Mobius map w = (x-ra)(rb-rd)/((x-rd)(rb-ra)) (affine
//     when there are three radicals) sends them to 0, 1, 1/m, infinity, m = (rc-rd)(rb-ra)/((rc-ra)(rb-rd)).
//     Every linear form is x - r = c(r) (w - w(r))/D(w), D = gamma w + delta, so Q D^4 = Lambda' w(1-w)(1-m w)
//     and dx/S = eps (alpha delta - beta gamma)/sqrt(Lambda') dw/(sin t cos t Delta) with w = sin(t)^2,
//     Delta = sqrt(1 - m sin(t)^2), eps = S/Y = +-1 locally constant.
//  3. R_tot(x(w)) is a rational function of w = sin(t)^2: its image is reduced by the exact one-radical
//     engine of integrate_trig_elliptic*.go (mode ellipticModeSq), one call per power of w in the numerator,
//     with m, w(infinity) and the w-images of the other poles as stand-in symbols (rational numbers for
//     numeric rows). Only c0(w) is non-zero, so no nested pipeline call is needed.
//  4. The engine's answer in t is written back with sin t = sqrt(w), cos t = sqrt(1-w), t = arcsin(sqrt(w)).
//
// ACCEPTANCE. Only verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand decides (plus the
// real-axis check of integrate_log_polylog_realaxis.go when it can evaluate). A decline is "not handled",
// never a verdict.

import (
	"fmt"
	"os"
	"reflect"
	"runtime"

	"ferratica/ast"
	"ferratica/parser"
)

func linearRadicalEllipticFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !linearRadicalEllipticOutermost(opts) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !containsVariable(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	// The branch points are assigned to a, b, c, (d) in the order of appearance (sorted when rational) and then
	// rotated: every assignment is a correct chart, but the cross-ratio and the pole images of one of them can be
	// far better conditioned for the numeric certificate.
	for rot := 0; rot < 4; rot++ {
		answer, ok := linearRadicalEllipticAnswer(parsed, variable, opts, rot)
		if !ok {
			if rot == 0 {
				return nil, false
			}
			continue
		}
		if out, ok := linearRadicalEllipticAccept(expr, variable, answer, params, failed, opts, user); ok {
			return out, true
		}
	}
	return nil, false
}

func linearRadicalEllipticAccept(expr, variable, answer string, params []string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "linrad-elliptic not certified on %q: %s (%s)\n", expr, answer, ver.Details)
		}
		return nil, false
	}
	if okReal, why := lpRealAxisAccept(expr, answer, variable); !okReal && why != lpNoRealSample {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "linrad-elliptic real axis refuted on %q: %s\n", expr, why)
		}
		return nil, false
	}
	if _, bad := radicalRelationDefect(answer, variable, params); bad {
		return nil, false
	}
	reason := "Mobius chart of the curve y^2 = prod of the linear forms under half-integer powers to Legendre form (NIST Handbook 19.2.4, " +
		"19.2.5, 19.2.7, 19.14, 19.29), reduced to F, E, Pi by the exact Legendre reduction; the locally constant ratio of the user's radicals " +
		"to the principal radicals is kept. The answer was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "linear-radical-elliptic", "Linear Radicals, Elliptic Reduction", reason), true
}

func linearRadicalEllipticAnswer(parsed ast.Expr, variable string, opts *IntegrateOptions, rot int) (answer string, ok bool) {
	return linearRadicalEllipticAnswerWith(parsed, variable, opts, rot, 1)
}

// linearRadicalEllipticAnswerWith is linearRadicalEllipticAnswer admitting up to maxQuads quadratic radicands;
// with maxQuads = 2 it answers only an integrand that has exactly two (the end-of-chain pass).
func linearRadicalEllipticAnswerWith(parsed ast.Expr, variable string, opts *IntegrateOptions, rot, maxQuads int) (answer string, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "linrad-elliptic panic: %v\n", r)
			}
			answer, ok = "", false
		}
	}()
	p, ok := lrParseWith(parsed, variable, maxQuads)
	if !ok || (maxQuads > 1 && p.quads != maxQuads) {
		return "", false
	}
	pl, ok := lrBuildPlan(p, rot)
	if !ok {
		return "", false
	}
	out, ok := pl.answer(variable, opts, pl.canonical(variable), parsed)
	if !ok {
		return "", false
	}
	return sfbpKey(out), true
}

// linearRadicalEllipticOutermost is the outermost-request test, widened by exactly one frame for the request
// that integrateOverRadicalComponents makes on the exactly rewritten integrand (sqrt(1/x)*sqrt(x) = +-1 and
// the like): that wrapper returns the inner outcome as the request's own, so the outer chain never runs.
func linearRadicalEllipticOutermost(opts *IntegrateOptions) bool {
	if opts != nil && opts.nestedWork {
		return false
	}
	// Never inside another route's image (integrateInnerOutcome): the image of sqrt(1+i*sin(x)) under the trig Euler
	// chart, sqrt((w^2+2*w-1)/(2*w))/(i*w), is in this class, and answering it there made that chart return an
	// elliptic answer under its exact-proof flag (TestTrigEulerChartDeclinesKlwpd pins the decline).
	if routeFramesOnStack(innerOutcomeFuncName) > 0 {
		return false
	}
	frames := routeFramesOnStack(integrateExprPipelineFuncName)
	switch frames {
	case 1:
		return true
	case 2:
		return routeFramesOnStack(radicalComponentsFuncName) == 1
	}
	return false
}

var radicalComponentsFuncName string

func init() {
	radicalComponentsFuncName = runtime.FuncForPC(reflect.ValueOf(integrateOverRadicalComponents).Pointer()).Name()
}
