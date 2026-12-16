package polynomial

// Two quadratic radicands in the linear-radical elliptic route (RUBI 1.2.1.4 batch 21):
//
//	1/(sqrt(a+b*x+c*x^2)*sqrt(d+f*x^2)),  1/(sqrt(a+b*x+c*x^2)*sqrt(d+e*x+f*x^2)),  1/(sqrt(2+3*x+5*x^2)*sqrt(3-x+2*x^2)).
//
// integrate_linrad_elliptic.go splits a quadratic radicand through its roots (sqrt(Q) = rho*sqrt(c)*sqrt(x-r1)*
// sqrt(x-r2), rho a locally constant unit kept as written) and reduces a product of three or four linear radicals
// to Legendre F, E, Pi. It admits ONE quadratic radicand in its own placement, because products of two binomials
// in x^2 are answered by the Appell F1 routes, which it must not preempt (batch 20 regression screen). This pass
// admits exactly two, at the very end of the post-failure chain, so every older route (the Appell ones included)
// has declined first. The mathematics and the acceptance (complex-AD certificate on the ORIGINAL integrand, the
// real-axis check) are those of the route; nothing else changes.

// linearRadicalTwoQuadraticsFallbackOutcome is the end-of-chain pass.
func linearRadicalTwoQuadraticsFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !linearRadicalEllipticOutermost(opts) {
		return nil, false
	}
	parsed := mustParseOrNil(expr)
	if parsed == nil || !containsVariable(parsed, variable) {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	for rot := 0; rot < 4; rot++ {
		answer, ok := linearRadicalEllipticAnswerWith(parsed, variable, opts, rot, 2)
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
