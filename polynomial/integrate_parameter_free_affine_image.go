package polynomial

// A parametric product of powers of linear and quadratic polynomials whose affine image has NO parameters
// (RUBI 1.2.1.6 row 142, Ferratica-czkc3). Post-failure route, outermost request only.
//
// THE GAP. (g+h*x)/((A+b*x+c*x^2)^(1/3)*(D+E*x+F*x^2)) with A, D, E tied to b, c, g, h as in RUBI's rule is
// elementary, but only as a whole: its parts (g/..., h*x/...) are not, because the residue divisor on the
// genus-1 curve w^3 = quadratic is a torsion divisor only for the sum. Over Q(b,c,f,g,h) the exact core
// must decide that torsion with five parameters and does not finish. With mu the common vertex of the
// two quadratics and nu the root of g+h*x, the substitution x = mu + (nu-mu)*v turns the integrand into
// a constant times (v-1)/((v^2-1/9)^(1/3)*(v^2+1/3)): the parameters only place and scale the picture.
//
// THE MATH (the affine descent's steps 1 and 2, integrate_parameter_affine_descent.go; Bronstein,
// Symbolic Integration I, Lemma 3.2.2, the chain rule for a substitution with constant coefficients).
// Let f = C * prod_i B_i(x)^(e_i), B_i of degree 1 or 2 over K = Q(parameters), e_i rational. The
// LANDMARKS are the roots of the linear B_i and the vertices of the quadratic ones, all in K. For two
// distinct landmarks mu, nu put lambda = nu - mu and x = mu + lambda*v. Then B_i(mu + lambda*v) =
// kappa_i * b_i(v) with kappa_i in K the leading coefficient and b_i monic; the route applies only when
// EVERY b_i has rational-number coefficients. In that case
//
//	f dx = C * lambda * prod_i rho_i * prod_i b_i(v)^(e_i) dv,   rho_i = B_i(x)^(e_i) / b_i(v(x))^(e_i),
//
// where rho_i has zero logarithmic derivative (B_i = kappa_i*b_i(v(x)) identically) and is therefore
// locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1, p.30); for an integer e_i it is the
// constant kappa_i^(e_i). With G' = prod_i b_i(v)^(e_i), an integrand over Q that the pipeline decides as a
// nested request, the antiderivative is C * lambda * prod_i rho_i * G((x-mu)/lambda).
//
// A cube root the nested answer spells cbrt(E) is respelled E^(1/3), the generator the image itself used
// (hyperbolicPrincipalCubeRootText); both spellings are tried.
//
// ACCEPTANCE. Only the branch-aware complex-AD certificate against the ORIGINAL integrand decides. A
// decline is "not handled", never a verdict.

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const parameterFreeAffineImageReason = "Affine substitution x = mu + lambda*v between two landmarks (roots of the linear factors, vertices of the quadratic ones) " +
	"under which every factor becomes a constant times a polynomial with rational-number coefficients (chain rule, Bronstein, Symbolic Integration I, Lemma 3.2.2); " +
	"the ratio of each power as written to the power of its image has zero logarithmic derivative, hence is locally constant (Corless-Jeffrey, The Unwinding Number, Thm 1 p.30), and is kept as written. " +
	"The parameter-free image was integrated by the pipeline, and the answer was checked against the original integrand by branch-aware complex-AD differentiation."

// maxParameterFreeAffineFactors bounds the number of x-dependent factors (a cost guard: the number of
// landmark pairs tried is quadratic in it).
const maxParameterFreeAffineFactors = 6

// affineImageFactor is one factor B^e of the integrand.
type affineImageFactor struct {
	node   ast.Expr        // the factor as written
	exp    *big.Rat        // e
	coeffs []*RationalFunc // B = sum coeffs[i]*x^i over K, degree 1 or 2
}

func parameterFreeAffineImageFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	if !b21Outermost(opts) || !strings.Contains(expr, "^") && !strings.Contains(expr, "sqrt") && !strings.Contains(expr, "cbrt") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	if len(params) == 0 {
		return nil, false
	}
	for _, answer := range parameterFreeAffineImageCandidates(parsed, variable, params) {
		ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
		if !ver.Certifies() {
			continue
		}
		if _, bad := radicalRelationDefect(answer, variable, params); bad {
			continue
		}
		if opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
			continue
		}
		reason := parameterFreeAffineImageReason
		if failed != nil {
			reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
		}
		return sfbpOutcome(expr, variable, opts, user, answer, ver, "parameter-free-affine-image", "Parameter-Free Affine Image", reason), true
	}
	return nil, false
}

// parameterFreeAffineImageCandidates returns the uncertified candidate antiderivatives (none when the
// integrand is not in the class or no landmark pair gives a parameter-free image).
func parameterFreeAffineImageCandidates(parsed ast.Expr, variable string, params []string) []string {
	var constants []ast.Expr
	var factors []*affineImageFactor
	fractional, parametric := false, false
	for _, f := range flattenMulFactors(cloneExprAST(parsed)) {
		if !containsVariable(f, variable) {
			constants = append(constants, f)
			continue
		}
		base, exp, expSym, ok := peelRadicalFactor(f, variable)
		if !ok || expSym != nil || exp == nil || exp.Sign() == 0 {
			return nil
		}
		rf, deg, ok := sqrtQuadraticHermitePoly(base, variable, params)
		if !ok || deg < 1 || deg > 2 {
			return nil
		}
		polys, _, ok := polyMVCoeffsByVar(rf.Num, variable)
		if !ok {
			return nil
		}
		coeffs := make([]*RationalFunc, deg+1)
		for i := range coeffs {
			coeffs[i] = NewRationalFunc(polys[i], rf.Den).Simplify()
			if _, isRat := rationalFuncAsRat(coeffs[i]); !isRat {
				parametric = true
			}
		}
		if !exp.IsInt() {
			fractional = true
		}
		factors = append(factors, &affineImageFactor{node: f, exp: exp, coeffs: coeffs})
	}
	if !fractional || !parametric || len(factors) < 2 || len(factors) > maxParameterFreeAffineFactors {
		return nil
	}
	two := NewRationalFunc(NewPolyConst(big.NewRat(2, 1)), polyOne)
	var landmarks []*RationalFunc
	for _, f := range factors {
		var point *RationalFunc
		if len(f.coeffs) == 2 {
			point = f.coeffs[0].Div(f.coeffs[1])
		} else {
			point = f.coeffs[1].Div(two.Mul(f.coeffs[2]))
		}
		point = NewRationalFunc(polyZero, polyOne).Sub(point).Simplify()
		known := false
		for _, other := range landmarks {
			if other.Sub(point).Simplify().IsZero() {
				known = true
			}
		}
		if !known {
			landmarks = append(landmarks, point)
		}
	}
	v := freshVariableName("v", parsed)
	var out []string
	for i, mu := range landmarks {
		for k, nu := range landmarks {
			if i == k {
				continue
			}
			out = append(out, parameterFreeAffineImageAt(factors, constants, variable, v, mu, nu.Sub(mu).Simplify())...)
			if len(out) > 0 {
				return out // one parameter-free image is enough: the others are its affine copies
			}
		}
	}
	return out
}

// parameterFreeAffineImageAt builds the image under x = mu + lambda*v, integrates it when it is free of
// parameters and assembles the candidates (both cube-root spellings).
func parameterFreeAffineImageAt(factors []*affineImageFactor, constants []ast.Expr, variable, v string, mu, lambda *RationalFunc) []string {
	var imageParts []string
	var units []ast.Expr
	back, err := parseStandaloneExpr("((" + variable + ") - (" + mu.String() + "))/(" + lambda.String() + ")")
	if err != nil || back == nil {
		return nil
	}
	for _, f := range factors {
		// B(mu + lambda*v) = kappa*b(v), b monic.
		var kappa *RationalFunc
		var monic []*RationalFunc
		if len(f.coeffs) == 2 {
			kappa = f.coeffs[1].Mul(lambda)
			monic = []*RationalFunc{f.coeffs[0].Add(f.coeffs[1].Mul(mu)).Div(kappa)}
		} else {
			kappa = f.coeffs[2].Mul(lambda).Mul(lambda)
			twoC2 := f.coeffs[2].Add(f.coeffs[2])
			monic = []*RationalFunc{
				f.coeffs[0].Add(f.coeffs[1].Mul(mu)).Add(f.coeffs[2].Mul(mu).Mul(mu)).Div(kappa),
				twoC2.Mul(mu).Add(f.coeffs[1]).Mul(lambda).Div(kappa),
			}
		}
		text := ""
		for degree, c := range monic {
			r, isRat := rationalFuncAsRat(c.Simplify())
			if !isRat {
				return nil // the image keeps a parameter under this pair of landmarks
			}
			term := "(" + r.RatString() + ")"
			if degree == 1 {
				term += "*" + v
			}
			text += term + " + "
		}
		if len(f.coeffs) == 2 {
			text += v
		} else {
			text += v + "^2"
		}
		imageBase := "(" + text + ")"
		imageParts = append(imageParts, imageBase+"^("+f.exp.RatString()+")")
		if f.exp.IsInt() {
			kappaPower, perr := parseStandaloneExpr("(" + rfIntPower(kappa.Simplify(), f.exp.Num().Int64()).String() + ")")
			if perr != nil || kappaPower == nil {
				return nil
			}
			units = append(units, kappaPower)
			continue
		}
		imageNode, perr := parseStandaloneExpr(imageBase + "^(" + f.exp.RatString() + ")")
		if perr != nil || imageNode == nil {
			return nil
		}
		units = append(units, ast.NewDiv(cloneExprAST(f.node), substituteSymbolAST(imageNode, v, cloneExprAST(back))))
	}
	inner, ok := postFailureFormula(integrateInnerOutcome(strings.Join(imageParts, "*"), v, nil))
	if !ok {
		return nil
	}
	lambdaExpr, err := parseStandaloneExpr("(" + lambda.String() + ")")
	if err != nil || lambdaExpr == nil {
		return nil
	}
	var out []string
	seen := map[string]bool{}
	for _, text := range []string{hyperbolicPrincipalCubeRootText(inner), inner} {
		g, perr := parseStandaloneExpr(text)
		if perr != nil || g == nil {
			continue
		}
		var total ast.Expr = cloneExprAST(lambdaExpr)
		for _, c := range constants {
			total = ast.NewMul(total, cloneExprAST(c))
		}
		for _, u := range units {
			total = ast.NewMul(total, cloneExprAST(u))
		}
		total = ast.NewMul(total, substituteSymbolAST(g, v, cloneExprAST(back)))
		if answer := strings.TrimSpace(formatExpr(total)); answer != "" && !seen[answer] {
			seen[answer] = true
			out = append(out, answer)
		}
	}
	return out
}
