package polynomial

// Affine descent of parametric radicands (Ferratica-uzrxh).
//
// THE GAP. RUBI's parametric algebraic rows are built from numeric ones by scaling and shifting
// the variable: (2+e*x)^(1/2)*(12-3*e^2*x^2)^(1/4) (1.2.1.2 lines 929-939) is
// (2+u)^(1/2)*(12-3*u^2)^(1/4) at u = e*x, and 1/((d+e*x)*(d^2+3*e^2*x^2)^(1/3)) (line 698) is
// 1/((1+u)*(1+3*u^2)^(1/3)) at u = e*x/d up to the constant (d^2)^(1/3). The exact core answers
// the parameter-free image at once (the curve y^4 = 3*(2-u)*(2+u)^3 is rational, and the residues
// at the places over u = infinity are read off Puiseux expansions over Q) but declines the
// parametric original, where those expansions would need the fourth root of -3*e^4 over Q(e)
// (computeResiduePolynomialAtInfinity: "the Puiseux residues there could not all be computed"),
// and for the cube root the log part needs the divisor construction over a parametric genus-1
// curve (parametricOrbitGcdConstructionIsSound admits only genus 0).
//
// THE MATH. Let f be an algebraic integrand whose radicals of x are P_i(x)^(k/n_i) with P_i a
// polynomial of degree at most 2 over K = Q(params). Suppose lambda, mu in K, lambda != 0, make
// every P_i(lambda*u + mu) = kappa_i * Q_i(u) with kappa_i in K and Q_i in Q[u] (the search below
// is exact: kappa_i is a coefficient of P_i(lambda*u+mu), and Q_i must have rational coefficients).
//
//  1. Substitution. With x = lambda*u + mu, dx = lambda*du, so for g(u) := f(lambda*u + mu) and
//     any G with G'(u) = g(u), F(x) := lambda*G((x-mu)/lambda) satisfies F'(x) = lambda*G'(u)*(1/lambda)
//     = g(u) = f(x): the chain rule for a linear change of variable with constant coefficients
//     (Bronstein, Symbolic Integration I, Lemma 3.2.2, section 3.2: D(G(u)) = G'(u)*D(u), and
//     D(u) = 1/lambda). Nothing is assumed about branches here: every subexpression of
//     G((x-mu)/lambda) is evaluated at the same complex numbers as G is at u = (x-mu)/lambda.
//  2. Radicals with kappa_i = 1. Q_i((x-mu)/lambda) and P_i(x) are the same rational function of
//     x, so they take the same value at every x, and so do their principal n-th roots: the image's
//     radical Q_i(u)^(1/n) IS the integrand's radical P_i(x)^(1/n) under the substitution, exactly.
//  3. Radicals with kappa_i != 1. P_i(x)^(1/n) and kappa_i^(1/n)*Q_i(u)^(1/n) are both n-th roots
//     of the same value, so their ratio
//         zeta_i := P_i(x)^(1/n) / (kappa_i^(1/n) * Q_i((x-mu)/lambda)^(1/n))
//     is an n-th root of unity at every x, continuous where the radicals are analytic, hence
//     LOCALLY CONSTANT with D(zeta_i) = 0 off the branch cuts (Corless-Jeffrey, The Unwinding
//     Number, SIGSAM Bull. 30(2) 1996, Thm 5 p.31: the two sides differ by the unit
//     exp(2*pi*i*K/n) of the unwinding number K). Then f(x) = [prod kappa_i^(k/n) zeta_i^k] * g(u)
//     exactly, the bracket is locally constant, and F(x) = lambda * prod kappa_i^(k/n) zeta_i^k *
//     G((x-mu)/lambda) is an antiderivative on every region. The unit is carried in the answer as
//     written (its exponent reduced modulo n, since zeta_i^n = 1), exactly as RUBI carries
//     (1-9*e^2*x^2/d^2)^(1/3)/(d^2-9*e^2*x^2)^(1/3) in its answer to line 715, and as the sign
//     carriers of the square-factor route (integrate_square_factor_radical.go) do for n = 2.
//
// Elementarity is preserved in both directions (the substitution is an isomorphism of the
// differential fields K(x, radicals) and K(u, radicals), the constants kappa_i^(1/n) are constants),
// so a non-elementary image would transport; the route declines in that case and leaves the
// verdict to the routes that follow, since the image was integrated under nestedWork (no
// special-function answers) and its decline is not a proof.
//
//  4. Radicands that stay parametric: PARAMETER COMPRESSION. When no kappa_i makes Q_i rational
//     (RUBI 1.2.1.2 (a+b*x+c*x^2)^(3/2)/(d+e*x)^7: with x = (u-d)/e the linear factor is u^7 and
//     the radicand is (a*e^2-b*d*e+c*d^2 + (b*e-2*c*d)*u + c*u^2)/e^2), every coefficient of the
//     image radicand that is not a rational number is replaced by a FRESH parameter symbol K_j
//     (D(K_j) = 0), the image is integrated over Q(K_1, ..., x-free symbols)(u), and the answer is
//     specialised by substituting the coefficients back for the K_j. The image radicand then equals
//     the integrand's radicand identically as a rational function of x and the parameters, so (as
//     in step 2) the two principal powers agree pointwise and no unit arises. An identity
//     D(G) = g that holds for generic K_j holds at the specialised values (the K_j are constants of
//     the derivation; Bronstein section 3.2), so the specialised answer is exact wherever it is
//     defined; where it is not, see step 4b. The exact core, which needs minutes to half an hour on the five-
//     parameter denominator (d+e*x)^n (its parametric Hermite reduction and log-part completion
//     swell), answers the compressed image in a fraction of a second. What it gains from is the
//     pole: compression is used only under the shift x = (u - p0)/p1 that makes a parametric
//     linear factor p1*x + p0 the monomial u. Under any other substitution the image is the
//     original problem with renamed coefficients, and an image is never descended again
//     (IntegrateOptions.affineDescentImage), so the route terminates (Ferratica-cetwy).
//
//  4a. The OTHER linear factors of a compressed image (Ferratica-o9htk). Under the pole
//     shift of step 4, a second parametric linear factor q1*x + q0 becomes
//     (q0 - q1*p0/p1) + (q1/p1)*u, and the image of sqrt(a+b*x+c*x^2)/((d+e*x)*(f+g*x)^4) kept
//     the four parameters d, e, f, g beside K1, K2, K3: its Hermite reduction ran a gcd in seven
//     variables and did not return in 8 minutes. The two coefficients are now fresh symbols as
//     well (K4 + K5*u), by the argument of step 4 unchanged: the image factor equals the
//     integrand's factor identically after substitution, and D(G) = g for generic K_j holds at
//     the specialised values. Equal coefficients share a symbol. Only linear images are
//     compressed, and only beside a compressed radicand under a pole shift. The values need not
//     be independent (this is a specialisation, not an embedding), so a generic image can be
//     harder than the special one; when the compressed image is not answered the route runs
//     once more with these factors as composed, which is the route as it was.
//
//  4b. A specialisation that does not specialise well (Ferratica-occw3). A formula computed
//     with independent indeterminates may be used after substitution only where it "specializes
//     well, i.e. that no division by 0 occurs" (Bronstein, Symbolic Integration I, §2.8 p.68,
//     where Thm 2.8.4 proves it for LogToAtan; nothing proves it here). The values of the K_j can
//     satisfy a relation the generic image does not: in RUBI 1.1.6.5 sqrt(a*x+b*x^2)/(x^2*(c+d*x))
//     the pole shift x = (u-c)/d gives the radicand K1 + K2*u + K3*u^2 and the factor x^2 the image
//     (K4 + K5*u)^2, and the radicand vanishes at that factor's root u1 = -K4/K5 because it vanishes
//     at x = 0. The generic answer's log term for the factor divides by R(u1), which is 0 after
//     substitution, so the "answer" was 0/0 at every point and was shipped (the gate's refuter
//     skips undefined samples). The place over x = 0 is ramified in the integrand and not in the
//     generic image, so the generic answer has the wrong shape there, not merely a removable
//     singularity. The route now reads the specialised answer exactly (answerDividesByIdenticalZero,
//     identical_zero_divisor.go) and declines when a divisor, a negative power's base or a log
//     argument is identically 0 as a rational function of x and the parameters; the gate's refuter
//     runs the same check on every route's candidate. The pipeline then integrates the original.
//     The retry of step 4a (factors as composed) is the same image with the factors' symbols put
//     back, the radicand compressed alike; it is skipped when the zero divisor is not identically 0
//     with only those symbols put back, since the relation it hits then needs the radicand's values
//     and the retry would lose it too (for the row above, 15 s for the same 0/0).
//
// WHAT IS NOT DONE. Radicands of degree >= 3, nested radicals, non-rational exponents and any
// transcendental function of x decline (the descent is only defined for the shapes above). The
// image must come back as a parseable formula with Status success (or independently verified); a
// rendered root sum is accepted on a rendered Match against the image, pushed forward by
// identifier substitution in its text, and the chain-rule factor and units are folded into its
// plain part and every block's coefficient (distributeFactorOverRootSums,
// rootsum_template_distribute.go), after which it must also Match the original integrand. The
// candidate is accepted only by the acceptance gate (acceptLastResortPreExact: the independent
// complex-AD refuter at parameter bindings of both signs, then the reviewed allowlist entry
// "parameter-affine-descent"). The route runs as a last-resort fallback, and BEFORE the exact core
// only for the shape the core is known to grind on (affineDescentPreCoreShape: a parametric linear
// POLE, a linear factor to a negative integer power, times a parametric quadratic radicand).

import (
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// affineDescentRadicand is one distinct radicand of the integrand, P(x) in K[x] of degree 1 or 2,
// with its image under the chosen substitution.
type affineDescentRadicand struct {
	key      string         // P.String(): the identity of the radicand
	poly     *PolyOverField // P(x)
	base     ast.Expr       // the radicand as first written (for the unit of step 3)
	kappa    *RationalFunc  // kappa in K; nil until a substitution is chosen (1 when compressed)
	image    *PolyOverField // Q(u) = P(lambda*u+mu)/kappa (rational coefficients unless compressed)
	imageAST ast.Expr       // Q(u) as an expression in u (with the fresh K_j when compressed)
}

// affineDescentOccurrence is one radical node of the integrand: which radicand, to which exponent k/n.
type affineDescentOccurrence struct {
	rad *affineDescentRadicand
	exp *big.Rat
}

// affineDescentCandidate is one substitution x = lambda*u + mu with the radicands' images.
type affineDescentCandidate struct {
	lambda, mu *RationalFunc
	kappas     []*RationalFunc
	images     []*PolyOverField
	compressed []bool // the radicand's image keeps parametric coefficients (step 4)
	units      int    // radicands with kappa != 1 (fewer is better: no unit to carry)
	nCompress  int    // compressed radicands (fewer is better: the image stays the same problem)
	poleShift  bool   // the substitution makes a parametric linear pole exactly u
	coaxial    bool   // x = u + mu at the common vertex of every quadratic (integrate_coaxial_quadratic_descent.go)
}

// tryIntegrateParameterAffineDescent is the route. ok=false is "not handled", never a verdict.
func tryIntegrateParameterAffineDescent(expr ast.Expr, variable string, opts *IntegrateOptions) (string, bool) {
	res, _, ok := tryIntegrateParameterAffineDescentDetailed(expr, variable, opts, false)
	return res, ok
}

// tryIntegrateParameterAffineDescentDetailed is the route with the special-function retry of the
// image: when allowSpecial is set and a COMPRESSED image has no elementary answer, the image is
// integrated once more with the post-failure special-function fallbacks enabled (nestedWork off),
// and a special-function antiderivative of the image is pushed forward like any other; special
// reports that case, so the caller records a special-function certificate, never an elementary
// one. Only the pre-core caller asks for it (the shape the exact core grinds on for an hour
// before its own fallbacks run: RUBI 1.2.1.2 1/((d+e*x)^2*(a+b*x+c*x^2)^(7/3))); the last-resort
// caller leaves the special-function routes to the pipeline, which runs them on the original.
// A special-function answer is a certified antiderivative and never a verdict about elementarity.
func tryIntegrateParameterAffineDescentDetailed(expr ast.Expr, variable string, opts *IntegrateOptions, allowSpecial bool) (res string, special bool, ok bool) {
	// First with the other linear factors compressed too (step 4a); when that image is not
	// answered, the image with those factors as composed, which is what the route did before
	// (Ferratica-o9htk).
	fc := &affineDescentFactorCompression{}
	res, special, ok = affineDescentAttempt(expr, variable, opts, allowSpecial, fc)
	if ok || !fc.used || fc.radicandRelation {
		return res, special, ok
	}
	return affineDescentAttempt(expr, variable, opts, allowSpecial, nil)
}

// affineDescentFactorCompression switches step 4a on for one attempt; used reports that some
// linear factor of the image received fresh symbols. radicandRelation reports that the attempt's
// answer did not specialise well (step 4b) and that the zero divisor needs the radicand's values:
// with only the factors' symbols put back it is not identically 0. The retry's image is exactly
// this image with the factors' symbols put back (their coefficients composed), so it compresses the
// radicand alike, loses the same relation, and is not run.
type affineDescentFactorCompression struct{ used, radicandRelation bool }

// affineDescentAttempt is one run of the route; fc = nil leaves the other linear factors as
// composed.
func affineDescentAttempt(expr ast.Expr, variable string, opts *IntegrateOptions, allowSpecial bool, fc *affineDescentFactorCompression) (res string, special bool, ok bool) {
	if expr == nil || variable == "" || opts == nil || opts.integrationDeadlineExpired() {
		return "", false, false
	}
	if opts.affineDescentImage {
		// The integrand is itself a descent image, an isomorphic problem (step 1 of the header):
		// descending it again only renames it. Without this the last-resort caller of the image's
		// pipeline re-descended (a+b*x)^(4/3)/((e+f*x)*sqrt(c+d*x)) with fresh parameters at every
		// level, without end (Ferratica-cetwy).
		return "", false, false
	}
	u := freshPullbackVar(expr, variable)
	// Quadratics with a common axis are all made even by one shift (step 4 at lambda = 1; see
	// integrate_coaxial_quadratic_descent.go); every other shape goes through the search.
	rads, cand, ok := coaxialQuadraticDescent(expr, variable, u)
	if !ok {
		rads, ok = collectAffineDescentRadicands(expr, variable)
		if !ok || len(rads) == 0 {
			return "", false, false
		}
		parametric := false
		for _, r := range rads {
			if !affineDescentRationalCoefficients(r.poly) {
				parametric = true
				break
			}
		}
		if !parametric {
			return "", false, false // nothing to descend: every radicand is already over Q
		}
		// The pre-core route is specifically for a parametric pole beside a quadratic.
		// Make that pole a monomial before ranking images by parameter compression. A
		// parameter-free radicand can otherwise leave a parametric pole, yielding a
		// much more expensive RootSum trace in the image's exact acceptance check.
		linear := collectAffineDescentLinearFactors(expr, variable, false)
		var poles []*PolyOverField
		if allowSpecial {
			poles = collectAffineDescentLinearFactors(expr, variable, true)
		}
		cand, ok = chooseAffineDescentWithPolePreference(rads, linear, poles, u)
		if !ok {
			return "", false, false
		}
	}
	// Fresh parameter symbols for the compressed coefficients (step 4), and what they stand for.
	taken := map[string]bool{}
	collectSymbolNames(expr, taken)
	taken[u], taken[variable] = true, true
	for _, p := range opts.Params {
		taken[p] = true
	}
	compressedNames := map[string]ast.Expr{}
	var compressedOrder []string
	sharedByValue := map[string]string{} // coaxial images: equal coefficient values share a symbol
	for i, r := range rads {
		r.kappa, r.image = cand.kappas[i], cand.images[i]
		if !cand.compressed[i] {
			imageAST, perr := parseStandaloneExpr(r.image.String())
			if perr != nil || imageAST == nil {
				return "", false, false
			}
			r.imageAST = imageAST
			continue
		}
		var imageAST ast.Expr
		for deg := 0; deg <= r.image.Degree(); deg++ {
			c := polyOverFieldCoeffAt(r.image, deg)
			if c == nil || c.IsZero() {
				continue
			}
			var coeff ast.Expr
			if q, isNum := ratValueIfConstant(c); isNum {
				coeff = ast.NewNumberLiteral(q)
			} else {
				valueKey := c.Simplify().String()
				name, shared := sharedByValue[valueKey]
				if !shared || !cand.coaxial {
					name = freshAffineDescentSymbol(taken)
					valueAST, verr := parseStandaloneExpr(c.String())
					if verr != nil || valueAST == nil {
						return "", false, false
					}
					compressedNames[name] = valueAST
					compressedOrder = append(compressedOrder, name)
					sharedByValue[valueKey] = name
				}
				coeff = ast.NewVariable(name)
			}
			var term ast.Expr = coeff
			if deg == 1 {
				term = ast.NewMul(coeff, ast.NewVariable(u))
			} else if deg > 1 {
				term = ast.NewMul(coeff, ast.NewPower(ast.NewVariable(u), ast.NewNumberLiteral(big.NewRat(int64(deg), 1))))
			}
			if imageAST == nil {
				imageAST = term
			} else {
				imageAST = ast.NewAdd(imageAST, term)
			}
		}
		if imageAST == nil {
			return "", false, false
		}
		r.imageAST = imageAST
	}
	lambdaAST, lerr := parseStandaloneExpr(cand.lambda.String())
	muAST, merr := parseStandaloneExpr(cand.mu.String())
	if lerr != nil || merr != nil || lambdaAST == nil || muAST == nil {
		return "", false, false
	}
	// x = lambda*u + mu as an expression in u.
	var xOfU ast.Expr = ast.NewMul(cloneExprAST(lambdaAST), ast.NewVariable(u))
	if !cand.mu.IsZero() {
		xOfU = ast.NewAdd(xOfU, cloneExprAST(muAST))
	}
	d := &affineDescent{variable: variable, u: u, rads: rads, xOfU: xOfU, lambda: cand.lambda, mu: cand.mu, coaxial: cand.coaxial}
	factorNames := map[string]bool{} // the symbols of step 4a, as opposed to the radicands'
	if fc != nil && cand.nCompress > 0 && cand.poleShift {
		// Step 4a: the other linear factors of a compressed image get fresh symbols too.
		byValue := map[string]string{}
		d.compressCoeff = func(c *RationalFunc) ast.Expr {
			key := c.String()
			if name, seen := byValue[key]; seen {
				return ast.NewVariable(name)
			}
			valueAST, verr := parseStandaloneExpr(key)
			if verr != nil || valueAST == nil {
				return nil
			}
			name := freshAffineDescentSymbol(taken)
			byValue[key] = name
			compressedNames[name] = valueAST
			compressedOrder = append(compressedOrder, name)
			factorNames[name] = true
			fc.used = true
			return ast.NewVariable(name)
		}
	}
	image := d.rebuild(expr, big.NewRat(1, 1))
	if image == nil || d.failed {
		return "", false, false
	}
	imageText := strings.TrimSpace(formatExpr(image))
	if imageText == "" {
		return "", false, false
	}
	var params []string
	for _, p := range opts.Params {
		if p != "" && p != u && exprMentionsAny(image, []string{p}) {
			params = append(params, p)
		}
	}
	params = append(params, compressedOrder...)
	sub, err := IntegrateExpr(imageText, u, &IntegrateOptions{
		Params:             params,
		AllowSplit:         opts.AllowSplit,
		AllowHeuristics:    opts.AllowHeuristics,
		Verify:             opts.Verify,
		DisplayMode:        opts.DisplayMode,
		TimeLimit:          opts.TimeLimit,
		nestedWork:         true,
		affineDescentImage: true,
	})
	if err == nil && sub != nil && allowSpecial && cand.nCompress > 0 &&
		(strings.TrimSpace(sub.Formatted) == "" || isNonElementaryOutputString(sub.Formatted)) {
		// The special-function retry (see the function comment).
		if retry, rerr := IntegrateExpr(imageText, u, &IntegrateOptions{
			Params:             params,
			AllowSplit:         opts.AllowSplit,
			AllowHeuristics:    opts.AllowHeuristics,
			Verify:             opts.Verify,
			DisplayMode:        opts.DisplayMode,
			TimeLimit:          opts.TimeLimit,
			affineDescentImage: true,
		}); rerr == nil && retry != nil && rubiSpecialFunctionCall.MatchString(retry.Formatted) &&
			retry.Semantics == IntegrationSemanticCertifiedSpecialFunction {
			sub, special = retry, true
		}
	}
	if err != nil || sub == nil {
		return "", false, false
	}
	got := strings.TrimSpace(sub.Formatted)
	if got == "" || isNonElementaryOutputString(got) {
		return "", false, false
	}
	rootSum := containsNonParserDisplayNotation(got)
	var gAST ast.Expr
	if rootSum {
		// A rendered root sum (the compressed image 1/(u^2*(K1+K2*u+K3*u^2)^5) has residues in
		// K(sqrt(K2^2-4*K1*K3))): no parse tree, so its evidence is the rendered evaluator's
		// Match against the image integrand (the merge route's rule), and the push-forward below
		// substitutes identifiers in the text.
		if !answerHasRootSum(got) || verifyRenderedRootSumNumeric(imageText, got, u) != renderedMatch {
			return "", false, false
		}
	} else {
		var errs []parser.ParseError
		if gAST, errs = parser.Parse(got); len(errs) > 0 || gAST == nil {
			return "", false, false
		}
		if sub.Status != IntegrationStatusSuccess {
			// Status is not a reliable proxy (radical_components.go says why): the exact core marks an
			// answer "unsupported" whenever its own secondary re-verification was skipped, which it is
			// for every algebraic answer printing both sqrt( and log( -- the shape of the fourth-root
			// images here. Decide by this package's independent checks against the IMAGE integrand: the
			// exact field certificate, else the principal-branch complex-AD identity test at parameter
			// bindings of both signs. The pushed-forward candidate is gated again by the caller.
			if !radicalTransportCertifiesExactly(got, imageText, u) &&
				!radicalTransportVerifies(got, imageText, u, radicalTransportBindings(radicalTransportParams(u, image, gAST))) {
				return "", false, false
			}
		}
	}
	// u = (x - mu)/lambda as an expression in x, computed as the linear polynomial
	// (1/lambda)*x - mu/lambda and printed from it (e*x + d for lambda = 1/e, mu = -d/e).
	inv := cand.lambda.Inv().Simplify()
	uPoly := NewPolyOverFieldMonomial(variable, inv, 1)
	if !cand.mu.IsZero() {
		uPoly = uPoly.Add(NewPolyOverFieldConst(cand.mu.Neg().Mul(inv).Simplify()))
	}
	uOfX, uerr := parseStandaloneExpr(normalizePolyOverFieldInput(uPoly).String())
	if uerr != nil || uOfX == nil {
		return "", false, false
	}
	var answer ast.Expr
	if !rootSum {
		answer = substituteSymbolAST(gAST, u, uOfX)
		for _, name := range compressedOrder {
			answer = substituteSymbolAST(answer, name, cloneExprAST(compressedNames[name]))
		}
	}
	// Constants and units of steps 1 and 3.
	var factor ast.Expr
	if !cand.lambda.IsOne() {
		factor = cloneExprAST(lambdaAST)
	}
	mulInto := func(f ast.Expr) {
		if factor == nil {
			factor = f
		} else {
			factor = ast.NewMul(factor, f)
		}
	}
	for _, occ := range d.occurrences {
		if occ.rad.kappa.IsOne() {
			continue
		}
		kappaAST, kerr := parseStandaloneExpr(occ.rad.kappa.String())
		if kerr != nil || kappaAST == nil {
			return "", false, false
		}
		mulInto(ast.NewPower(cloneExprAST(kappaAST), ast.NewNumberLiteral(new(big.Rat).Set(occ.exp))))
		n := new(big.Int).Set(occ.exp.Denom())
		k := new(big.Int).Mod(occ.exp.Num(), n) // zeta^n = 1, so only k mod n matters
		if k.Sign() == 0 {
			continue
		}
		root := ast.NewNumberLiteral(new(big.Rat).SetFrac(big.NewInt(1), n))
		zeta := ast.NewDiv(
			ast.NewPower(cloneExprAST(occ.rad.base), cloneExprAST(root)),
			ast.NewMul(ast.NewPower(cloneExprAST(kappaAST), cloneExprAST(root)),
				ast.NewPower(substituteSymbolAST(cloneExprAST(occ.rad.imageAST), u, cloneExprAST(uOfX)), cloneExprAST(root))))
		if k.Cmp(big.NewInt(1)) == 0 {
			mulInto(zeta)
		} else {
			mulInto(ast.NewPower(zeta, ast.NewNumberLiteral(new(big.Rat).SetInt(k))))
		}
	}
	if rootSum {
		// Push the rendered root sum forward in the text: every identifier u becomes (x-mu)/lambda
		// and every fresh K_j its expression (constants: the roots z stay constants; P(z) never
		// mentions u). The constants and units multiply the whole sum; they are folded into the
		// plain part and the blocks' coefficients below (rootsum_template_distribute.go).
		subst := map[string]string{u: "(" + formatExpr(uOfX) + ")"}
		for name, val := range compressedNames {
			subst[name] = "(" + formatExpr(val) + ")"
		}
		pushed := scanIdentifiers(got, func(ident string, isCall bool) string {
			if isCall {
				return ident
			}
			if r, ok := subst[ident]; ok {
				return r
			}
			return ident
		})
		candidate := pushed
		if factor != nil {
			// The factor is folded into the plain part and into each block's coefficient
			// (distributeFactorOverRootSums), so the answer is a top-level sum of a plain part
			// and blocks, the one rendered root-sum shape every reader understands.
			var ok bool
			if candidate, ok = distributeFactorOverRootSums(formatExpr(factor), pushed); !ok {
				return "", false, false
			}
		}
		if _, _, rerr := rsBuildEnvExpr(candidate); rerr != nil {
			return "", false, false
		}
		// The pushed-forward sum is checked against the ORIGINAL integrand, not only the image.
		if verifyRenderedRootSumNumeric(strings.TrimSpace(formatExpr(expr)), candidate, variable) != renderedMatch {
			return "", false, false
		}
		return candidate, special, true
	}
	if factor != nil {
		answer = ast.NewMul(factor, answer)
	}
	// The specialisation of step 4 is valid only where the generic answer "specializes well, i.e.
	// that no division by 0 occurs" (Bronstein §2.8 p.68). Its values need not be generic: a divisor
	// of the image's answer can be identically 0 after the substitution (step 4b), and then the
	// answer is undefined everywhere, not an antiderivative. Decline; the substitution of the
	// variable alone is an isomorphism and cannot create such a divisor.
	if answerDividesByIdenticalZero(answer) != "" {
		if fc != nil && fc.used {
			partial := substituteSymbolAST(gAST, u, uOfX)
			for _, name := range compressedOrder {
				if factorNames[name] {
					partial = substituteSymbolAST(partial, name, cloneExprAST(compressedNames[name]))
				}
			}
			fc.radicandRelation = answerDividesByIdenticalZero(partial) == ""
		}
		return "", false, false
	}
	return strings.TrimSpace(formatExpr(answer)), special, true
}

// affineDescentSubstitution renders the substitution of a shipped candidate for its certificate.
func affineDescentSubstitution(variable, u string, lambda, mu *RationalFunc) string {
	x := fmt.Sprintf("(%s)*%s", lambda.String(), u)
	if !mu.IsZero() {
		x += fmt.Sprintf(" + (%s)", mu.String())
	}
	return fmt.Sprintf("%s = %s, d%s = (%s) d%s", variable, x, variable, lambda.String(), u)
}

// affineDescent rebuilds the integrand over u, replacing every radical's radicand by its image
// Q_i(u) and every other occurrence of x by lambda*u + mu.
type affineDescent struct {
	variable, u string
	rads        []*affineDescentRadicand
	xOfU        ast.Expr
	lambda, mu  *RationalFunc
	occurrences []affineDescentOccurrence
	failed      bool
	coaxial     bool // every quadratic factor, at any exponent, is one of rads
	// compressCoeff, when set, returns a fresh symbol standing for the non-rational coefficient
	// c of a linear factor's image (step 4a), or nil when c cannot be carried.
	compressCoeff func(c *RationalFunc) ast.Expr
}

// rebuild walks e with the multiplicative exponent context scale: the EFFECTIVE exponent of a
// radical node is its own exponent times scale, which is -1 under the right operand of a quotient
// and m under an integer power ^m (a radical in a denominator, (b*e-c*e*x)^(1/3) in
// 1/((b*e-c*e*x)^(1/3)*...), is P^(-1/3), and its constant and unit must be raised to -1/3, not
// 1/3). Inside a sum or a call argument the context restarts at 1, since the factorization of
// values no longer applies there (a radical under a sum is not a factor of the integrand), and the
// occurrence's exponent is then only what the units of step 3 need: for a radicand with kappa = 1
// nothing depends on it, and a radicand with kappa != 1 under a sum or a call declines.
func (d *affineDescent) rebuild(e ast.Expr, scale *big.Rat) ast.Expr {
	if e == nil || d.failed {
		return nil
	}
	if base, exp, ok := splitRadicalFactor(e); ok && containsVariable(base, d.variable) {
		rad := d.radicandOf(base)
		if rad == nil || scale == nil {
			d.failed = true
			return nil
		}
		d.occurrences = append(d.occurrences, affineDescentOccurrence{rad: rad, exp: new(big.Rat).Mul(exp, scale)})
		return radicalNodeWithBase(e, cloneExprAST(rad.imageAST))
	}
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == d.variable {
			return cloneExprAST(d.xOfU)
		}
		return cloneExprAST(e)
	case *ast.NumberLiteral:
		return cloneExprAST(e)
	case *ast.UnaryExpr:
		inner := d.rebuild(n.Expr, scale)
		if inner == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}
	case *ast.BinaryExpr:
		// A polynomial in x (a linear factor, or the base of an integer power) is composed exactly
		// and printed in u, so that (d+e*x)^7 becomes u^7 rather than (d + e*((u-d)/e))^7.
		if n.Op == ast.BinaryPow {
			if m, isLit := extractSimpleRationalLiteral(n.Right); isLit && m.IsInt() && containsVariable(n.Left, d.variable) {
				if rad := d.radicandOf(n.Left); rad != nil && rad.imageAST != nil {
					// An integer power of a collected quadratic (index 1): its image is the
					// (compressed) polynomial, exact pointwise, and the exponent is recorded
					// so that a kappa != 1 contributes kappa^m (no unit: k mod 1 = 0).
					d.occurrences = append(d.occurrences, affineDescentOccurrence{rad: rad, exp: new(big.Rat).Mul(m, scale)})
					return ast.NewPower(cloneExprAST(rad.imageAST), cloneExprAST(n.Right))
				}
				if composed := d.composedPolynomial(n.Left); composed != nil {
					return ast.NewPower(composed, cloneExprAST(n.Right))
				}
			}
		} else if n.Op != ast.BinaryMul && n.Op != ast.BinaryDiv && containsVariable(e, d.variable) {
			if d.coaxial {
				// A bare quadratic factor (exponent 1 or -1) of a coaxial product: its even image.
				if rad := d.radicandOf(e); rad != nil && rad.imageAST != nil {
					d.occurrences = append(d.occurrences, affineDescentOccurrence{rad: rad, exp: new(big.Rat).Set(scale)})
					return cloneExprAST(rad.imageAST)
				}
			}
			if composed := d.composedPolynomial(e); composed != nil {
				return composed
			}
		}
		var l, r ast.Expr
		switch n.Op {
		case ast.BinaryMul:
			l, r = d.rebuild(n.Left, scale), d.rebuild(n.Right, scale)
		case ast.BinaryDiv:
			l, r = d.rebuild(n.Left, scale), d.rebuild(n.Right, new(big.Rat).Neg(scale))
		case ast.BinaryPow:
			m, isInt := extractSimpleRationalLiteral(n.Right)
			if !isInt || !m.IsInt() {
				// Only a radical node reaches here with a non-integer exponent (handled above);
				// any other non-integer or symbolic power of a subexpression of x is out of shape.
				if containsVariable(n.Left, d.variable) {
					d.failed = true
					return nil
				}
				m = nil
			}
			inner := scale
			if m != nil {
				inner = new(big.Rat).Mul(scale, m)
			}
			l, r = d.rebuild(n.Left, inner), cloneExprAST(n.Right)
		default:
			// A sum: the context restarts (see the doc comment); radicands with a constant to
			// extract are not admitted under a sum, which d.sumDepth records.
			l, r = d.rebuildUnderSum(n.Left), d.rebuildUnderSum(n.Right)
		}
		if l == nil || r == nil {
			return nil
		}
		return &ast.BinaryExpr{Op: n.Op, Left: l, Right: r}
	case *ast.CallExpr:
		if n.Callee == nil {
			d.failed = true
			return nil
		}
		args := make([]ast.Expr, 0, len(n.Args))
		for _, a := range n.Args {
			ra := d.rebuildUnderSum(a)
			if ra == nil {
				return nil
			}
			args = append(args, ra)
		}
		return ast.NewCall(n.Callee.Name, args...)
	}
	d.failed = true
	return nil
}

// composedPolynomial returns P(lambda*u+mu) printed in u when e is a polynomial in x over K free
// of radicals (nil otherwise).
func (d *affineDescent) composedPolynomial(e ast.Expr) ast.Expr {
	p, err := BuildPolyOverField(cloneExprAST(e), d.variable)
	if err != nil || p == nil || d.lambda == nil || d.mu == nil {
		return nil
	}
	img := composePolyOverFieldAffine(normalizePolyOverFieldInput(p), d.lambda, d.mu, d.u)
	if d.compressCoeff != nil && img.Degree() == 1 {
		if compressed := d.compressedLinear(img); compressed != nil {
			return compressed
		}
	}
	out, perr := parseStandaloneExpr(img.String())
	if perr != nil || out == nil {
		return nil
	}
	return out
}

// compressedLinear returns the linear image c0 + c1*u with every non-rational coefficient replaced
// by a fresh symbol (step 4a), or nil when there is nothing to compress or a coefficient cannot
// be carried.
func (d *affineDescent) compressedLinear(img *PolyOverField) ast.Expr {
	var terms [2]ast.Expr
	changed := false
	for deg := 0; deg <= 1; deg++ {
		c := polyOverFieldCoeffAt(img, deg)
		if c == nil || c.IsZero() {
			continue
		}
		var coeff ast.Expr
		if q, isNum := ratValueIfConstant(c); isNum {
			coeff = ast.NewNumberLiteral(q)
		} else {
			if coeff = d.compressCoeff(c.Simplify()); coeff == nil {
				return nil
			}
			changed = true
		}
		if deg == 1 {
			coeff = ast.NewMul(coeff, ast.NewVariable(d.u))
		}
		terms[deg] = coeff
	}
	switch {
	case !changed || terms[1] == nil:
		return nil
	case terms[0] == nil:
		return terms[1]
	}
	return ast.NewAdd(terms[0], terms[1])
}

// rebuildUnderSum rebuilds a subexpression that is not a factor of the whole integrand (an operand
// of a sum or a call argument): the radicals it contains are not factors whose constants and units
// multiply the answer, so the route admits them only when they need no constant (kappa = 1), where
// the image radical IS the integrand's radical pointwise and nothing has to be carried.
func (d *affineDescent) rebuildUnderSum(e ast.Expr) ast.Expr {
	before := len(d.occurrences)
	out := d.rebuild(e, big.NewRat(1, 1))
	for _, occ := range d.occurrences[before:] {
		if !occ.rad.kappa.IsOne() {
			d.failed = true
			return nil
		}
	}
	// Drop the recorded occurrences: no constant or unit to carry for them.
	d.occurrences = d.occurrences[:before]
	return out
}

// radicandOf identifies the radicand of a radical node by its polynomial, not its spelling.
func (d *affineDescent) radicandOf(base ast.Expr) *affineDescentRadicand {
	p, err := BuildPolyOverField(cloneExprAST(base), d.variable)
	if err != nil || p == nil {
		return nil
	}
	key := normalizePolyOverFieldInput(p).String()
	for _, r := range d.rads {
		if r.key == key {
			return r
		}
	}
	return nil
}

// radicalNodeWithBase returns the radical node e (sqrt(B), cbrt(B) or B^(k/n)) with its base replaced.
func radicalNodeWithBase(e, base ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.CallExpr:
		return ast.NewCall(n.Callee.Name, base)
	case *ast.BinaryExpr:
		return ast.NewPower(base, cloneExprAST(n.Right))
	}
	return nil
}

// affineDescentMinIntegerQuadraticPower is the least |m| for which an INTEGER power of a parametric
// quadratic polynomial, (a+b*x+c*x^2)^m, is collected as a radicand of index 1 (step 4 of the
// header applies to it exactly as to a radical: the image (K1+K2*u+K3*u^2)^m is the same polynomial
// pointwise, no unit). The exact core answers the lower powers in seconds; at |m| >= 4 over five
// parameters its rational integration returns a multi-megabyte answer that the RUBI harness cannot
// verify inside its two-minute cap (1/((d+e*x)^2*(a+b*x+c*x^2)^5), 1.2.1.2 line 2227), while the
// compressed image is answered in a fraction of a second. A routing threshold, not a correctness
// statement: both paths yield certified antiderivatives.
const affineDescentMinIntegerQuadraticPower = 4

// collectAffineDescentRadicands lists the distinct radicands of the variable, and the parametric
// quadratic polynomials raised to an integer power |m| >= affineDescentMinIntegerQuadraticPower.
// ok=false declines: a radicand that is not a polynomial of degree 1 or 2 in the variable over K
// (nested radicals, rational radicands, higher degree), or a transcendental function of the variable.
func collectAffineDescentRadicands(expr ast.Expr, variable string) ([]*affineDescentRadicand, bool) {
	var rads []*affineDescentRadicand
	seen := map[string]bool{}
	ok := true
	var walk func(e ast.Expr)
	walk = func(e ast.Expr) {
		if e == nil || !ok {
			return
		}
		if bin, isPow := e.(*ast.BinaryExpr); isPow && bin.Op == ast.BinaryPow && containsVariable(bin.Left, variable) {
			if m, isLit := extractSimpleRationalLiteral(bin.Right); isLit && m.IsInt() && new(big.Int).Abs(m.Num()).Cmp(big.NewInt(affineDescentMinIntegerQuadraticPower)) >= 0 {
				if p, err := BuildPolyOverField(cloneExprAST(bin.Left), variable); err == nil && p != nil {
					p = normalizePolyOverFieldInput(p)
					if p.Degree() == 2 && !affineDescentRationalCoefficients(p) {
						if key := p.String(); !seen[key] {
							seen[key] = true
							rads = append(rads, &affineDescentRadicand{key: key, poly: p, base: cloneExprAST(bin.Left)})
						}
						return
					}
				}
			}
		}
		if base, _, isRad := splitRadicalFactor(e); isRad {
			if !containsVariable(base, variable) {
				return // a constant radical: left as it is
			}
			p, err := BuildPolyOverField(cloneExprAST(base), variable)
			if err != nil || p == nil {
				ok = false
				return
			}
			p = normalizePolyOverFieldInput(p)
			if p.Degree() < 1 || p.Degree() > 2 {
				ok = false
				return
			}
			if !affineDescentSquarefree(p) {
				// A radicand with a repeated root ((a^2*x^2)^(1/4), (x^2*(x+1)^2)^(1/4)) is not
				// a genuine radical: its binomial y^n - P is reducible, which the function-algebra
				// component routes (radical_components.go, binomial_components.go) own; this route
				// must not answer ahead of them.
				ok = false
				return
			}
			key := p.String()
			if !seen[key] {
				seen[key] = true
				rads = append(rads, &affineDescentRadicand{key: key, poly: p, base: cloneExprAST(base)})
			}
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			if n.Op == ast.BinaryPow && containsVariable(n.Right, variable) {
				ok = false // x in an exponent: not algebraic
				return
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee == nil {
				ok = false
				return
			}
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt":
				// Reached only when splitRadicalFactor declined it (an odd shape): decline.
				ok = false
				return
			}
			for _, a := range n.Args {
				if containsVariable(a, variable) {
					ok = false // a transcendental function of the variable: not this route's shape
					return
				}
			}
		}
	}
	walk(expr)
	return rads, ok
}

// affineDescentSquarefree reports whether p has no repeated root over K (gcd(p, p') constant); a
// failed gcd counts as not squarefree, so the route declines.
func affineDescentSquarefree(p *PolyOverField) bool {
	if p == nil || p.Degree() < 2 {
		return p != nil && p.Degree() == 1
	}
	dp, err := p.Differentiate()
	if err != nil || dp == nil || dp.IsZero() {
		return false
	}
	g, err := PolyGCDTuned(p, dp)
	if err != nil || g == nil {
		return false
	}
	return g.Degree() == 0
}

// affineDescentRationalCoefficients reports whether every coefficient is a rational number.
func affineDescentRationalCoefficients(p *PolyOverField) bool {
	if p == nil {
		return false
	}
	for i := 0; i <= p.Degree(); i++ {
		if _, isNum := ratValueIfConstant(polyOverFieldCoeffAt(p, i)); !isNum {
			return false
		}
	}
	return true
}

// composePolyOverFieldAffine returns P(lambda*u + mu) as a polynomial in u (Horner).
func composePolyOverFieldAffine(p *PolyOverField, lambda, mu *RationalFunc, u string) *PolyOverField {
	lin := NewPolyOverFieldMonomial(u, lambda, 1)
	if !mu.IsZero() {
		lin = lin.Add(NewPolyOverFieldConst(mu))
	}
	result := NewPolyOverFieldConst(polyOverFieldCoeffAt(p, p.Degree()))
	for i := p.Degree() - 1; i >= 0; i-- {
		result = result.Mul(lin).Add(NewPolyOverFieldConst(polyOverFieldCoeffAt(p, i)))
	}
	return normalizePolyOverFieldInput(result)
}

// affineDescentKappa writes the image polynomial as kappa*Q with Q over Q: kappa = 1 when the
// coefficients are already rational, else the first nonzero coefficient (highest degree first) that
// divides every coefficient into a rational number. ok=false when no coefficient does.
func affineDescentKappa(img *PolyOverField) (kappa *RationalFunc, Q *PolyOverField, ok bool) {
	if img == nil || img.IsZero() {
		return nil, nil, false
	}
	if affineDescentRationalCoefficients(img) {
		return NewRationalOne(), img, true
	}
	for i := img.Degree(); i >= 0; i-- {
		c := polyOverFieldCoeffAt(img, i)
		if c == nil || c.IsZero() {
			continue
		}
		q, err := img.DivByCoeff(c)
		if err != nil || q == nil {
			continue
		}
		q = normalizePolyOverFieldInput(q)
		if affineDescentRationalCoefficients(q) {
			return c, q, true
		}
	}
	return nil, nil, false
}

// rationalSquareScale writes r in K as c*m^2 with c a rational number and m in K, exactly (certified
// by multiplying back), or declines. It is exactSquareRootRF without the demand that c be a square.
func rationalSquareScale(r *RationalFunc) (m *RationalFunc, c *big.Rat, ok bool) {
	if r == nil || r.IsZero() {
		return nil, nil, false
	}
	S := r.Num.Mul(r.Den)
	T := polyOne
	if !S.IsConstant() {
		factors, fok := squarefreeFactorsMV(S)
		if !fok {
			return nil, nil, false
		}
		for j, f := range factors {
			if f == nil {
				continue
			}
			mult := j + 1
			if mult%2 == 1 && !f.IsConstant() {
				return nil, nil, false
			}
			for k := 0; k < mult/2; k++ {
				T = T.Mul(f)
			}
		}
	}
	cPoly, err := PolyMVExactDiv(S, T.Mul(T))
	if err != nil || cPoly == nil || !cPoly.IsConstant() || cPoly.IsZero() || cPoly.Const == nil {
		return nil, nil, false
	}
	c = new(big.Rat).Set(cPoly.Const)
	m = NewRationalFunc(T, polyOne).Div(NewRationalFunc(r.Den, polyOne)).Simplify()
	check := m.Mul(m).Mul(NewRationalConst(c)).Sub(r)
	if check == nil || !check.Simplify().IsZero() {
		return nil, nil, false
	}
	return m, c, true
}

// collectAffineDescentLinearFactors returns the distinct parametric linear polynomials that occur
// as factors (to an integer or rational literal power) outside the radicals. With polesOnly only
// the factors whose effective exponent is negative, the parametric POLES, are returned: a
// denominator factor, or a numerator factor raised to a negative power.
func collectAffineDescentLinearFactors(expr ast.Expr, variable string, polesOnly bool) []*PolyOverField {
	var out []*PolyOverField
	seen := map[string]bool{}
	var walk func(e ast.Expr, inDen bool)
	walk = func(e ast.Expr, inDen bool) {
		if e == nil {
			return
		}
		if _, _, isRad := splitRadicalFactor(e); isRad {
			return
		}
		pole := inDen
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr, inDen)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryMul:
				walk(n.Left, inDen)
				walk(n.Right, inDen)
				return
			case ast.BinaryDiv:
				walk(n.Left, inDen)
				walk(n.Right, !inDen)
				return
			case ast.BinaryPow:
				r, isLit := extractSimpleRationalLiteral(n.Right)
				if !isLit {
					return
				}
				if r.Sign() < 0 {
					pole = !pole
				}
				e = n.Left
			}
			if polesOnly && !pole {
				return
			}
			if !containsVariable(e, variable) {
				return
			}
			p, err := BuildPolyOverField(cloneExprAST(e), variable)
			if err != nil || p == nil {
				return
			}
			p = normalizePolyOverFieldInput(p)
			if p.Degree() != 1 || affineDescentRationalCoefficients(p) {
				return
			}
			if key := p.String(); !seen[key] {
				seen[key] = true
				out = append(out, p)
			}
		}
	}
	walk(expr, false)
	return out
}

// freshAffineDescentSymbol returns a parameter name not in taken (K1, K2, ...; K is not a reserved
// prefix of the integrator's own names, reserved_symbol_names.go).
func freshAffineDescentSymbol(taken map[string]bool) string {
	for i := 1; ; i++ {
		name := fmt.Sprintf("K%d", i)
		if !taken[name] && !taken[strings.ToLower(name)] {
			taken[name] = true
			return name
		}
	}
}

// affineDescentPreCoreShape reports the shape the route runs on BEFORE the exact core: a product
// (one term) with a parametric linear factor to an integer power and a parametric quadratic
// radicand, which the core's parametric Hermite reduction and log-part completion grind on for
// minutes to half an hour (RUBI 1.2.1.2 (a+b*x+c*x^2)^(k/2)/(d+e*x)^n, 1/((d+e*x)^n*(...)^(k/2))).
func affineDescentPreCoreShape(expr ast.Expr, variable string) bool {
	rads, ok := collectAffineDescentRadicands(expr, variable)
	if !ok || len(rads) == 0 {
		return false
	}
	quadratic := false
	for _, r := range rads {
		if r.poly.Degree() == 2 && !affineDescentRationalCoefficients(r.poly) {
			quadratic = true
		}
	}
	if !quadratic {
		return false
	}
	// Only a parametric linear POLE qualifies. The pole is what the exact core's parametric
	// Hermite reduction and log part choke on; a numerator linear factor beside the radicand,
	// (b1+c1*x)/(a+2*b*x+c*x^2)^4 or the Ostrogradsky remainder (p+q*x)/(Q*sqrt(Q)) that the
	// imaginary-poles route (integrate_quadratic_radical_imaginary_poles.go) integrates through
	// the pipeline, is answered by the core and the Ostrogradsky route in their own presentation,
	// which the re-parsing callers read; the descent's pushed-forward root sum is not.
	linear := collectAffineDescentLinearFactors(expr, variable, true)
	if len(linear) == 0 {
		return false
	}
	// The radicands must be coprime to the linear factor: when the pole is a root of the
	// radicand (1/((d+e*x)^4*(d^2-e^2*x^2)^(7/2)), RUBI 1.2.1.2 line 857, d^2-e^2*x^2 =
	// (d-e*x)*(d+e*x)) the exact core answers in a certified form, while the compressed image
	// (K1*u+K2*u^2)^(7/2)/u^4 comes back with constants such as (-d^2)^(-7/2) that no check can
	// certify. Leave such rows to the core (the route still runs as a last resort after it).
	one := NewRationalOne()
	for _, l := range linear {
		p1, p0 := polyOverFieldCoeffAt(l, 1), polyOverFieldCoeffAt(l, 0)
		if p1 == nil || p1.IsZero() {
			continue
		}
		root := NewRationalZero()
		if p0 != nil && !p0.IsZero() {
			root = p0.Neg().Div(p1).Simplify()
		}
		for _, r := range rads {
			at := composePolyOverFieldAffine(r.poly, one, root, variable)
			c0 := polyOverFieldCoeffAt(at, 0)
			if c0 == nil || c0.Simplify().IsZero() {
				return false
			}
		}
	}
	return true
}

// chooseAffineDescent searches the substitutions x = lambda*u + mu suggested by the radicands and
// the parametric linear factors, and keeps the one under which every radicand's image is kappa*Q
// with Q over Q, or, failing that, a compressed image (step 4), preferring the fewest compressed
// radicands and then the fewest with kappa != 1 (no unit to carry).
func chooseAffineDescent(rads []*affineDescentRadicand, linear []*PolyOverField, u string) (*affineDescentCandidate, bool) {
	return chooseAffineDescentWithPolePreference(rads, linear, nil, u)
}

// chooseAffineDescentWithPolePreference uses the same exact substitutions and
// branch transport as chooseAffineDescent. For the pre-core pole route, it first
// prefers making a pole u; ties keep the ordinary compression/unit ordering.
func chooseAffineDescentWithPolePreference(rads []*affineDescentRadicand, linear, poles []*PolyOverField, u string) (*affineDescentCandidate, bool) {
	zero := NewRationalZero()
	two := NewRationalConst(big.NewRat(2, 1))
	mus := []*RationalFunc{zero}
	seenMu := map[string]bool{zero.String(): true}
	for _, r := range rads {
		if r.poly.Degree() != 2 {
			continue
		}
		p2, p1 := polyOverFieldCoeffAt(r.poly, 2), polyOverFieldCoeffAt(r.poly, 1)
		if p1 == nil || p1.IsZero() || p2 == nil || p2.IsZero() {
			continue
		}
		mu := p1.Neg().Div(p2.Mul(two)).Simplify() // completing the square
		if key := mu.String(); !seenMu[key] {
			seenMu[key] = true
			mus = append(mus, mu)
		}
	}
	// A linear factor p1*x + p0 suggests mu = -p0/p1 and lambda = 1/p1 (the factor becomes u).
	type shift struct{ lambda, mu *RationalFunc }
	var linearShifts []shift
	poleShiftKeys := map[string]bool{}
	for _, p := range poles {
		p1, p0 := polyOverFieldCoeffAt(p, 1), polyOverFieldCoeffAt(p, 0)
		if p1 == nil || p1.IsZero() {
			continue
		}
		mu := NewRationalZero()
		if p0 != nil && !p0.IsZero() {
			mu = p0.Neg().Div(p1).Simplify()
		}
		lambda := NewRationalOne().Div(p1).Simplify()
		poleShiftKeys[mu.String()+"|"+lambda.String()] = true
	}
	for _, l := range linear {
		p1, p0 := polyOverFieldCoeffAt(l, 1), polyOverFieldCoeffAt(l, 0)
		if p1 == nil || p1.IsZero() {
			continue
		}
		mu := NewRationalZero()
		if p0 != nil && !p0.IsZero() {
			mu = p0.Neg().Div(p1).Simplify()
		}
		if key := mu.String(); !seenMu[key] {
			seenMu[key] = true
			mus = append(mus, mu)
		}
		linearShifts = append(linearShifts, shift{lambda: NewRationalOne().Div(p1).Simplify(), mu: mu})
	}
	var best *affineDescentCandidate
	better := func(a, b *affineDescentCandidate) bool {
		if b == nil {
			return true
		}
		if len(poles) > 0 && a.poleShift != b.poleShift {
			return a.poleShift
		}
		if a.nCompress != b.nCompress {
			return a.nCompress < b.nCompress
		}
		return a.units < b.units
	}
	for _, mu := range mus {
		var lambdas []*RationalFunc
		seenL := map[string]bool{}
		addLambda := func(l *RationalFunc) {
			if l == nil || l.IsZero() {
				return
			}
			l = l.Simplify()
			if key := l.String(); !seenL[key] {
				seenL[key] = true
				lambdas = append(lambdas, l)
			}
		}
		one := NewRationalOne()
		// The lambdas of a linear shift at this mu: x = lambda*u + mu maps that linear factor to u.
		shiftLambda := map[string]bool{}
		for _, sh := range linearShifts {
			if sh.mu.String() == mu.String() {
				addLambda(sh.lambda)
				shiftLambda[sh.lambda.Simplify().String()] = true
			}
		}
		for _, r := range rads {
			shifted := composePolyOverFieldAffine(r.poly, one, mu, u)
			switch shifted.Degree() {
			case 1:
				p1, p0 := polyOverFieldCoeffAt(shifted, 1), polyOverFieldCoeffAt(shifted, 0)
				if p1 == nil || p1.IsZero() {
					continue
				}
				addLambda(one.Div(p1)) // Q = u + p0/p1 when p0/p1 is rational: kappa = 1
				if p0 != nil && !p0.IsZero() {
					addLambda(p0.Div(p1)) // Q = u + 1 with kappa = p0
				}
			case 2:
				p2, p0 := polyOverFieldCoeffAt(shifted, 2), polyOverFieldCoeffAt(shifted, 0)
				if p2 == nil || p2.IsZero() {
					continue
				}
				if m, _, ok := rationalSquareScale(p2); ok { // p2*lambda^2 rational
					addLambda(one.Div(m))
				}
				if p0 != nil && !p0.IsZero() {
					if m, _, ok := rationalSquareScale(p0.Div(p2)); ok { // p2*lambda^2/p0 rational
						addLambda(m)
					}
				}
			}
		}
		for _, lambda := range lambdas {
			cand := &affineDescentCandidate{lambda: lambda, mu: mu, poleShift: poleShiftKeys[mu.String()+"|"+lambda.String()]}
			for _, r := range rads {
				img := composePolyOverFieldAffine(r.poly, lambda, mu, u)
				if img == nil || img.IsZero() || img.Degree() != r.poly.Degree() {
					cand = nil
					break
				}
				kappa, Q, ok := affineDescentKappa(img)
				if !ok {
					if len(linear) == 0 || !shiftLambda[lambda.String()] {
						// Step 4 (compression) is admitted only beside a parametric linear factor to
						// an integer power, the shape whose compressed image the core answers at
						// once; a compressed image of another shape ((K1+K2*u^2)^(4/3)/u^(11/3)
						// from RUBI 1.2.1.2 line 1411) can be slower than the original. And only
						// under that factor's own shift, which makes it the monomial u: under any
						// other substitution the pole stays parametric and compression merely
						// renames coefficients, so the image is the original problem again. For
						// (a+b*x)^(4/3)/((e+f*x)*sqrt(c+d*x)), x = (a/b)*u kept e+(a*f/b)*u beside
						// the compressed K1+K2*u and the image was descended again without end
						// (Ferratica-cetwy).
						cand = nil
						break
					}
					// Step 4: keep the image with its parametric coefficients, to be compressed.
					cand.kappas = append(cand.kappas, NewRationalOne())
					cand.images = append(cand.images, img)
					cand.compressed = append(cand.compressed, true)
					cand.nCompress++
					continue
				}
				if !kappa.IsOne() {
					cand.units++
				}
				cand.kappas = append(cand.kappas, kappa)
				cand.images = append(cand.images, Q)
				cand.compressed = append(cand.compressed, false)
			}
			if cand == nil {
				continue
			}
			if better(cand, best) {
				best = cand
			}
		}
	}
	if best == nil {
		return nil, false
	}
	return best, true
}
