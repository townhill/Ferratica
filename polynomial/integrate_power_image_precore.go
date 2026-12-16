package polynomial

// The polynomial-cofactor power-image certificate (power_image_polynomial_cofactor_certificate.go) run BEFORE the
// exact core, for the one shape the core is known to grind on (Ferratica-fywtx): three or more power
// bases with exponents free of the variable, at least one of them not rational, times a polynomial. The core
// adjoins a logarithm and an exponential per base and solves its Risch differential equation through that tower
// over Q(params); on RUBI 1.1.1.4 rows 138 and 139, (a+b*x)^m*(c+d*x)^n*(e+f*x)^p*(g+h*x)^k for k = 3, 2 with
// eleven parameters, it did not return in ten minutes. The certificate decides the SAME equation
// D(y) + (Dt/t)*y = G over C(x) (Bronstein, Symbolic Integration I, Theorem 5.9.1, pp.160-161) by exact linear
// algebra at one rational parameter point, in milliseconds.
//
// Only a PROOF is used: when the certificate holds, the integrand has no elementary antiderivative for generic
// parameters, and the verdict is returned in place of the core's; the post-failure routes (Appell F1 among them)
// then run on it as on any other verdict. When it does not hold nothing is decided and the core runs as before,
// so no elementary answer is lost. A proof holds wherever the integrand is met, so nested requests are decided
// too (their callers read a verdict as "no elementary primitive", which is what it says).
//
// The SOLVABLE case of the same equation is power_image_polynomial_cofactor_solve.go (Ferratica-2d86r): it
// runs right after this certificate and returns the elementary answer.

import (
	"fmt"
	"os"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// powerImagePreCoreMinPowers is the least number of power bases of the gated shape (see the file comment): with
// fewer the core's tower is short and its own answer stands.
const powerImagePreCoreMinPowers = 3

const powerImagePolynomialCofactorReason = "No elementary antiderivative exists for generic parameters: with t = prod B_j^(m_j) " +
	"(B_j squarefree and pairwise coprime polynomials, no m_j an integer, some m_j not rational) a hyperexponential monomial over C(x), " +
	"Bronstein, Symbolic Integration I, Theorem 5.9.1 (pp.160-161) needs D(y) + (Dt/t)*y = G to have a solution y in C(x) for the polynomial cofactor G. " +
	"The residues m_j of Dt/t are not integers, so y = prod(B_j)*P with P a polynomial (Lemma 6.1.1, p.182, and the leading coefficient (n+m_j) at a root of B_j), " +
	"of degree bounded by the leading coefficient at infinity; the resulting linear system for P has no solution, proved by a rank computation " +
	"over Q(i) at one rational parameter point (a nonzero minor there is nonzero over Q(i)(params)). Every inequality used was proved by exact evaluation."

// powerImagePolynomialCofactorPreCoreOutcome returns the proved non-elementary verdict of the file comment, or
// ok=false ("not decided": the exact core runs as before).
func powerImagePolynomialCofactorPreCoreOutcome(expr, variable string, opts *IntegrateOptions) (*IntegrationOutcome, bool) {
	if opts == nil {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil || !ttpImageShape(parsed, variable) {
		return nil, false
	}
	params := opts.Params
	if len(params) == 0 {
		params = extractSymbolicParams(parsed, variable)
	}
	start := time.Now()
	certified := powerImagePolynomialCofactorCertified(parsed, variable, params)
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "power-image polynomial-cofactor pre-core: certified=%v in %.2fs for %q\n", certified, time.Since(start).Seconds(), expr)
	}
	if !certified {
		return nil, false
	}
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: "Non-elementary integral",
		Certificate: &IntegrationCertificate{
			Engine:   "service-preexact-candidate",
			Method:   "power-image-polynomial-cofactor-rde",
			Verified: false,
			Reason:   powerImagePolynomialCofactorReason,
		},
		Status:    IntegrationStatusNonElementary,
		Semantics: IntegrationSemanticProvedNonElementary,
	}, true
}

// powerImagePolynomialCofactorCertified reports the proof for an image with at least
// powerImagePreCoreMinPowers power bases. false decides nothing.
func powerImagePolynomialCofactorCertified(image ast.Expr, variable string, params []string) (certified bool) {
	defer func() {
		if recover() != nil {
			certified = false
		}
	}()
	r, ok := pwcRead(image, variable, params)
	if !ok || len(r.powers) < powerImagePreCoreMinPowers {
		return false
	}
	return r.provedPolynomialCofactor()
}
