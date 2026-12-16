package polynomial

// A radicand that is a binomial or a trinomial in a SHIFTED variable, written out as a polynomial
// (Ferratica-ukqrq, RUBI 1.3 lines 787, 792, 1001):
//
//	x/sqrt(a+8*x-8*x^2+4*x^3-x^4),                              a+8*x-8*x^2+4*x^3-x^4 = (a+3) - 2*(x-1)^2 - (x-1)^4,
//	x/sqrt(a+b*c^4+4*b*c^3*d*x+...+b*d^4*x^4),                  the radicand is a + b*d^4*(x+c/d)^4.
//
// Written in the shifted variable these integrands are read by routes that already exist (the trinomial Appell F1
// route, the shifted-binomial 2F1 route, the binomial power product route); written out, no route sees the
// structure, and after the core's proof the pipeline had only the verdict to report. This route finds the shift.
//
// THE SHIFT IS UNIQUE. Let P = p_N*x^N + p_(N-1)*x^(N-1) + ... over K = Q(parameters), N >= 3, p_N != 0. By the
// binomial theorem the coefficient of u^(N-1) in P(u - h) is p_(N-1) - N*h*p_N, which vanishes exactly for
//
//	h = p_(N-1) / (N*p_N).
//
// If P = Q(x + h') with Q = A + B*u^N, or Q = A + B*u^n + C*u^(2n), 2n = N, n >= 2, then Q has no term u^(N-1)
// (n <= N-2), so h' = h. Hence P is a binomial or such a trinomial in SOME shifted variable if and only if
// Q(u) = P(u - h) is one for this h, and the test below is complete. All arithmetic is exact in K (ekPoly).
//
// THE CHANGE OF VARIABLE u = x + h is affine with du = dx, so int f(x) dx = G(x + h) for any antiderivative G of
// the image g(u) = f(u - h). No radical is merged, split or extracted: P(x) and Q(x + h) are the same polynomial,
// so the principal radicals are the same function and no unwinding unit arises (Corless-Jeffrey, The Unwinding
// Number: a unit appears only when a power of a product, a quotient or a power is rewritten, Thm 1-5 pp.30-31).
//
// THE IMAGE is handed DIRECTLY to the existing special-function routes (as the tangent pullback hands its image to
// the quartic routes, integrate_tangent_quartic_pullback.go), in the order the pipeline itself tries them on a
// request: appellF1FallbackOutcome (the trinomial in u^n and binomial products), the binomial power product route
// as written (bppfOutcome), quadradBinomialFallbackOutcome (one binomial, 2F1; it declines by its own frame guard
// when this route runs on the parameter-radical image), and the binomial power product route with its integer
// powers expanded (integrate_bppf_expanded_powers.go; the cofactor x^m becomes (u - h)^m). Each certifies its
// answer against the image. The answer written back with u = x + h is then certified against the request as given
// to this route by branch-aware complex AD and checked on the real axis; only that decides. A decline is "not
// handled", never a verdict.
//
// IT DISPLACES NOTHING: last in the post-failure chain, and only on the requests of bppfLastResortRequest: the
// outermost request proper, or the parameter-radical image after a proof of the core. AFTER A PROOF it follows the
// proof with the special-function answer, like the routes it hands the image to. The quartic elliptic,
// even-quartic and quadratic-power routes, which decline after a proof (user decision 2026-11-25,
// Ferratica-d3ix8), are not called.
//
// WORK LIMIT (CLAUDE.md section 7 override, inherited from ekCtx): the exact arithmetic that finds the shift is
// metered and declines at depressedRadicandWorkLimit. The correct version has no bound. The bound is on operand
// sizes, not on time, so the outcome does not depend on machine load; TestDepressedRadicandWorkHeadroomUkqrq pins
// at least 4x headroom over the rows above.

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	// depressedRadicandWorkLimit bounds the monomial operations of finding the shift (see ekCtx).
	depressedRadicandWorkLimit = 200000
	// depressedRadicandMinDegree: a quadratic radicand is the business of the genus-0 routes.
	depressedRadicandMinDegree = 3
)

// depressedRadicand is a polynomial radicand P with P(x) = Q(x + shift), Q a binomial A + B*u^N or a trinomial
// A + B*u^n + C*u^(2n), n >= 2.
type depressedRadicand struct {
	shift *RationalFunc // h, never zero
	q     ekPoly        // Q, coefficients in ascending order
}

// depressRadicand reads base as a polynomial of degree >= 3 in the variable over K and returns its depressed
// form when that is a binomial or a trinomial as above and the shift is not zero. ok=false is "not of this shape".
// The arithmetic is metered by cx and panics with errEllipticDecline at its limit (depressedPlanWithinLimit
// recovers that).
func depressRadicand(cx *ekCtx, base ast.Expr, variable string) (*depressedRadicand, bool) {
	w, err := qeToEkw(cx, base, variable)
	if err != nil {
		return nil, false
	}
	den := w.den.trim()
	if len(den) != 1 {
		return nil, false
	}
	denInv, err := ekInv(cx, den[0])
	if err != nil {
		return nil, false
	}
	p := ekpScale(cx, w.num, denInv).trim()
	degree := p.deg()
	if degree < depressedRadicandMinDegree {
		return nil, false
	}
	leadInv, err := ekInv(cx, ekMul(cx, ekConst(int64(degree)), p[degree]))
	if err != nil {
		return nil, false
	}
	shift := ekMul(cx, p[degree-1], leadInv)
	if shift.IsZero() {
		return nil, false // already depressed: the routes before this one have read it as written
	}
	q := ekpCompose(cx, p, ekPoly{ekNeg(shift), ekConst(1)})
	if !depressedBinomialOrTrinomial(q) {
		return nil, false
	}
	return &depressedRadicand{shift: shift, q: q}, true
}

// depressedBinomialOrTrinomial reports q = A + B*u^N or A + B*u^n + C*u^(2n) with 2n = N, n >= 2, and A != 0
// (A = 0 is a power of the shifted variable times a lower polynomial, not this route's shape).
func depressedBinomialOrTrinomial(q ekPoly) bool {
	q = q.trim()
	degree := q.deg()
	if degree < depressedRadicandMinDegree || q[0].IsZero() {
		return false
	}
	middle := 0 // the one exponent other than 0 and N that may carry a coefficient
	if degree%2 == 0 && degree/2 >= 2 {
		middle = degree / 2
	}
	for i := 1; i < degree; i++ {
		if i != middle && !q[i].IsZero() {
			return false
		}
	}
	return true
}

// depressedSparseAST writes q as the sum of its nonzero terms c_i*x^i, the form the binomial and trinomial readers
// expect (ekpToAST writes the Horner form).
func depressedSparseAST(q ekPoly, variable string) (ast.Expr, error) {
	var sum ast.Expr
	for i, c := range q.trim() {
		if c.IsZero() {
			continue
		}
		term, err := ekToAST(c)
		if err != nil {
			return nil, fmt.Errorf("depressed radicand: coefficient of degree %d: %w", i, err)
		}
		if i > 0 {
			power := ast.NewPower(ast.NewVar(variable), ast.NewInteger(big.NewInt(int64(i))))
			if r, isRat := evalNumericRationalConstant(term); isRat && r.Cmp(big.NewRat(1, 1)) == 0 {
				term = power
			} else {
				term = ast.NewMul(term, power)
			}
		}
		if sum == nil {
			sum = term
		} else {
			sum = ast.NewAdd(sum, term)
		}
	}
	if sum == nil {
		return nil, errors.New("depressed radicand: zero polynomial")
	}
	return sum, nil
}

// depressedRadicalBase returns the base of a radical node: the argument of sqrt, or the base of a power whose
// exponent is free of the variable and not an integer.
func depressedRadicalBase(e ast.Expr, variable string) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && strings.EqualFold(n.Callee.Name, "sqrt") && len(n.Args) == 1 {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow && !containsVariable(n.Right, variable) {
			if r, ok := evalNumericRationalConstant(n.Right); !ok || !r.IsInt() {
				return n.Left, true
			}
		}
	}
	return nil, false
}

// depressedPlan is the image of a request under u = x + shift, written again in the variable.
type depressedPlan struct {
	image ast.Expr // f(x - shift), every depressed radicand written as Q(x)
	back  ast.Expr // x + shift
}

// depressedScan finds the radicals of expr whose radicands are depressed by one common nonzero shift: the shift
// and, by the printed radicand, its depressed form. ok=false when there is none or two shifts differ.
func depressedScan(cx *ekCtx, expr ast.Expr, variable string) (shift *RationalFunc, replacement map[string]ast.Expr, ok bool) {
	replacement = map[string]ast.Expr{}
	read := map[string]bool{} // every radicand already tried, depressed or not
	consistent := true
	var scan func(e ast.Expr)
	scan = func(e ast.Expr) {
		if !consistent || e == nil {
			return
		}
		if base, isRadical := depressedRadicalBase(e, variable); isRadical && containsVariable(base, variable) {
			key := sfbpKey(base)
			if !read[key] {
				read[key] = true
				if d, depressed := depressRadicand(cx, base, variable); depressed {
					q, err := depressedSparseAST(d.q, variable)
					if err != nil || shift != nil && !ekEq(cx, shift, d.shift) {
						consistent = false
						return
					}
					shift, replacement[key] = d.shift, q
				}
			}
		}
		switch n := e.(type) {
		case *ast.CallExpr:
			for _, a := range n.Args {
				scan(a)
			}
		case *ast.BinaryExpr:
			scan(n.Left)
			scan(n.Right)
		case *ast.UnaryExpr:
			scan(n.Expr)
		}
	}
	scan(expr)
	return shift, replacement, consistent && shift != nil
}

// planDepressedRadicand builds the image of expr. Radicals of other radicands stay in the image with x replaced.
func planDepressedRadicand(cx *ekCtx, expr ast.Expr, variable string) (*depressedPlan, bool) {
	shift, replacement, ok := depressedScan(cx, expr, variable)
	if !ok {
		return nil, false
	}
	shiftAST, err := ekToAST(shift)
	if err != nil {
		return nil, false
	}
	negatedAST, err := ekToAST(ekNeg(shift))
	if err != nil {
		return nil, false
	}
	x := ast.NewVar(variable)
	// x - h and x + h, written with whichever of h and -h prints shorter (x - 1 for h = -1, x - c/d for h = -c/d).
	var forward, back ast.Expr = ast.NewSub(x, shiftAST), ast.NewAdd(x, cloneExprAST(shiftAST))
	if len(sfbpKey(negatedAST)) < len(sfbpKey(shiftAST)) {
		forward, back = ast.NewAdd(x, negatedAST), ast.NewSub(x, cloneExprAST(negatedAST))
	}
	var rewrite func(e ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		if base, isRadical := depressedRadicalBase(e, variable); isRadical {
			if q, depressed := replacement[sfbpKey(base)]; depressed {
				switch n := e.(type) {
				case *ast.CallExpr:
					return &ast.CallExpr{Callee: n.Callee, Args: []ast.Expr{cloneExprAST(q)}}
				case *ast.BinaryExpr:
					return &ast.BinaryExpr{Op: n.Op, Left: cloneExprAST(q), Right: n.Right}
				}
			}
		}
		switch n := e.(type) {
		case *ast.Symbol:
			if n.Name == variable {
				return cloneExprAST(forward)
			}
		case *ast.CallExpr:
			args := make([]ast.Expr, len(n.Args))
			for i, a := range n.Args {
				args[i] = rewrite(a)
			}
			return &ast.CallExpr{Callee: n.Callee, Args: args}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: n.Op, Left: rewrite(n.Left), Right: rewrite(n.Right)}
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: n.Op, Expr: rewrite(n.Expr)}
		}
		return e
	}
	return &depressedPlan{image: rewrite(expr), back: back}, true
}

// depressedImageRoute is one of the routes the image is handed to.
type depressedImageRoute func(image, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool)

func depressedTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, "depressed-radicand: "+format+"\n", args...)
	}
}

// depressedPlanWithinLimit is planDepressedRadicand under the work limit: exhaustion (the panic errEllipticDecline
// of the meter) is a decline. Any other panic is a defect and is not swallowed.
func depressedPlanWithinLimit(expr ast.Expr, variable string, limit int64) (plan *depressedPlan, ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if err, isErr := r.(error); !isErr || !errors.Is(err, errEllipticDecline) {
				panic(r)
			}
			plan, ok = nil, false
		}
	}()
	return planDepressedRadicand(&ekCtx{limit: limit}, expr, variable)
}

// depressedImageRoutes are the routes the image is handed to, in the pipeline's own order for a request.
var depressedImageRoutes = []depressedImageRoute{appellF1FallbackOutcome, bppfOutcome, quadradBinomialFallbackOutcome, bppfExpandedImageOutcome}

// depressedRadicandFallbackOutcome is the last post-failure route of integrateExprPipeline (see the file comment);
// request is bppfLastResortRequest of the pipeline's frame.
func depressedRadicandFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request == lastResortNone || opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	plan, planned := depressedPlanWithinLimit(parsed, variable, depressedRadicandWorkLimit)
	if !planned {
		return nil, false
	}
	image := sfbpKey(plan.image)
	depressedTrace("image of %q: %s", expr, image)
	for _, route := range depressedImageRoutes {
		if opts.integrationDeadlineExpired() {
			return nil, false
		}
		inner, answered := route(image, variable, failed, opts, nil)
		if !answered || inner == nil || outcomeHasNoAntiderivative(inner) {
			continue
		}
		if out, ok := depressedWriteBack(expr, variable, parsed, plan, image, inner, failed, opts, user); ok {
			return out, true
		}
	}
	return nil, false
}

// depressedWriteBack writes the image answer back with u = x + h and accepts it only when it is certified against
// expr itself and passes the real-axis gate.
func depressedWriteBack(expr, variable string, parsed ast.Expr, plan *depressedPlan, image string, inner, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	imageAnswer, errs := parser.Parse(inner.Formatted)
	if len(errs) > 0 || imageAnswer == nil {
		depressedTrace("image answer does not parse: %s", inner.Formatted)
		return nil, false
	}
	answer := sfbpKey(substituteSymbolAST(imageAnswer, variable, plan.back))
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		depressedTrace("not certified on %q: %s (%s)", expr, answer, ver.Details)
		return nil, false
	}
	if bppfRefutedOnRealAxis("depressed-radicand", expr, answer, variable, opts, parsed) {
		return nil, false
	}
	method := ""
	if inner.Certificate != nil {
		method = inner.Certificate.Method
	}
	reason := "The radicand is a binomial or a trinomial in the shifted variable u = " + sfbpKey(plan.back) + ": for a polynomial " +
		"p_N*x^N + p_(N-1)*x^(N-1) + ... the shift h = p_(N-1)/(N*p_N) is the only one that removes the term of degree N-1 " +
		"(binomial theorem), and the identity P(x) = Q(x + h) is exact over Q(parameters). The change of variable is affine " +
		"(du = dx) and rewrites nothing under a radical sign. The image " + image + " was integrated by the route " + method +
		", and the answer written back was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "depressed-radicand-shift", "Radicand Depressed by an Affine Shift", reason), true
}
