package polynomial

// Radicals of proportional radicands, written through ONE of them up to a locally constant unit
// (Ferratica-mrc5h; RUBI 5.3.4 e^(5*i*arctan(a*x))*x^2/(c+a^2*c*x^2)^(27/2)).
//
// THE DEFECT. For radicands P and Q = k*P with k free of x, the field builder adjoins y1^2 = P and y2^2 = Q as
// two independent algebraic generators. Over K = Q(params) they ARE Kummer-independent when k is not a square of
// K (Lang, Algebra, Ch. VI Thm 8.1-8.2, printed pp.294-295), but y2/y1 = sqrt(k) is then a NEW CONSTANT:
// D(y2/y1) = (y2/y1)*(DQ/(2Q) - DP/(2P)) = 0. Liouville's theorem and Trager's algorithm are stated over a
// field whose constants are those of the ground field, so the exact core has nothing to say on that tower: it
// declines, and the integrand, which is a function of x and ONE radical, falls to the substitution routes.
//
// MATHEMATICS. Let Q = k*P with D(k) = 0, and f in (0,1) rational. For principal powers D(B^f) = f*(DB/B)*B^f
// off the cut of B, so
//
//	kappa = Q^f / P^f   has   D(kappa)/kappa = f*(DQ/Q - DP/P) = 0:
//
// kappa is LOCALLY CONSTANT. Corless-Jeffrey, The Unwinding Number (SIGSAM Bulletin 30(2), 1996), Theorem 5(b),
// p.31, gives it: (z1*z2)^w = z1^w*z2^w*exp(2*pi*i*w*K(ln z1 + ln z2)), so kappa = k^f times a root of unity
// that is constant between the cuts. A power Q^p with p = n + f, n = floor(p), is Q^n * Q^f exactly (an integer
// shift of a principal power), hence
//
//	Q^p = Q^n * kappa * P^f.
//
// The fractional parts of one member's powers share ONE unit: with L the least common denominator of the exponents
// and f = k/L, 0 < k < L, the principal powers satisfy B^f = (B^(1/L))^k, so kappa_f = kappa^k with
// kappa = Q^(1/L)/P^(1/L). Separate units would be treated as independent constants, and an integrand elementary
// only by kappa_(2/3) = kappa_(1/3)^2 would get a special-function answer. For the same reason a factor 1/Q^p is
// written as Q^(-p), p replaced by -p in the rule above: every factor then carries kappa^k with 0 < k < L, so that
// 1/kappa and kappa^(L-1)*P/Q, equal because kappa^L = Q/P exactly, are spelled alike.
//
// Let g(x, kappa) be the integrand with every such power written that way and kappa an undetermined constant,
// and G(x, kappa) an antiderivative of g. Where kappa is constant, d/dx G(x, kappa(x)) = g(x, kappa) = the
// integrand, so G(x, Q^(1/L)/P^(1/L)) is an antiderivative in the integrand's OWN principal radicals. Nothing is
// merged in the answer, and no sign of sqrt(k) is chosen.
//
// exp(r*i*arctan(u)), r an integer and u real, is first written (1+i*u)^r*(1+u^2)^(-r/2), the identity the
// field builder itself uses (exp_imaginary_angle.go: Bronstein, Symbolic Integration I, Lemma 9.3.3 case 1c,
// printed p.287; the branch argument is in that file's comment). That exposes the radical sqrt(1+u^2) the
// builder would adjoin. It is done only for odd r and only when 1+u^2 is PROVED not to be a square of K(x),
// the builder's own condition.
//
// SCOPE. Radicands are rational functions of x over K whose ratio is free of x and not 1; powers have a rational
// non-integer exponent (sqrt included). The first radicand of each proportionality class, in reading order, is
// the carrier P. A POST-FAILURE route, tried only when the exact core left no formula and proved nothing, and
// after the power-unit transport, so that every route above keeps its answer: placed directly after the
// inverse-trig substitution route it replaced the answers of RUBI 5.3.4 rows 314, 316, 331 and 332 (before
// it, of rows 309-334 and 380-383 as well). Outermost request only (bppfLastResortRequest): at the end of the
// inner request of the constant-base rewrite (e^u written exp(u)) it took rows 314 and 316 from the
// square-factor route, which comes later in the outer chain.
// The reported rows 379 and 384 themselves are answered by the arctan-atanh rewrite once the inverse-trig route
// declines their theta image by shape (integrateImagePipeline, imageMaxTrigPower); this route answers what no
// other route does, such as log(x)*sqrt(1+a^2*x^2)/(c+a^2*c*x^2)^(3/2).
//
// The image is an inner request (it has one radical per class, so it does not come back here) and keeps the
// request's deadline. The written-back answer is checked against the ORIGINAL integrand, with the engine's
// both-sign complex comparison or the branch-aware complex-AD certificate, and on the real axis. Every decline
// is "not handled", never a verdict: that the image has no elementary antiderivative for an undetermined kappa
// is not used.

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

const (
	pruMethod = "proportional-radical-unit"
	// pruPrefix starts the names of the undetermined constants.
	pruPrefix = "krad"
	// pruMaxRadicands bounds the distinct radicands read from one integrand: the proportionality test is one
	// exact quotient in K(x) per pair.
	pruMaxRadicands = 8
)

// pruAtom is one radicand: its first spelling, its value in K(x), and the index of its carrier (itself for a
// carrier).
type pruAtom struct {
	radicand ast.Expr
	rf       *RationalFunc
	carrier  int
	den      *big.Int // least common denominator L of the exponents the radicand is raised to
}

// pruUnit is one undetermined constant: name stands for member^root / carrier^root, root = 1/L.
type pruUnit struct {
	name            string
	member, carrier ast.Expr
	root            *big.Rat
}

// pruReader reads the radicands of an integrand and writes its image.
type pruReader struct {
	variable string
	params   []string
	atoms    []pruAtom
	byKey    map[string]int // spelling of a radicand -> atom index; -1: not a radicand of K(x)
	units    []pruUnit
	unitOf   map[int]int // atom index of the member -> unit index
	taken    map[string]bool
	overflow bool
}

func pruTrace(format string, args ...any) {
	if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
		fmt.Fprintf(os.Stderr, time.Now().Format("15:04:05.000 ")+pruMethod+": "+format+"\n", args...)
	}
}

// pruFractionalPower reads sqrt(R) or R^p with p a rational non-integer literal; it returns R and p.
func pruFractionalPower(e ast.Expr) (ast.Expr, *big.Rat, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if radicand, ok := sqrtCallRadicand(n); ok {
			return radicand, big.NewRat(1, 2), true
		}
	case *ast.BinaryExpr:
		if n == nil || n.Op != ast.BinaryPow {
			return nil, nil, false
		}
		if p, ok := evalNumericRationalConstant(n.Right); ok && p != nil && !p.IsInt() {
			return n.Left, p, true
		}
	}
	return nil, nil, false
}

// atomIndex returns the atom of a radicand, adding it on first sight; -1 when the radicand is free of x or is
// not a rational function of x over K.
func (r *pruReader) atomIndex(radicand ast.Expr) int {
	key := sfbpKey(radicand)
	if idx, seen := r.byKey[key]; seen {
		return idx
	}
	r.byKey[key] = -1
	if !containsVariable(radicand, r.variable) {
		return -1
	}
	rf := sqrtRadicandRational(radicand, r.variable, r.params)
	if rf == nil || rf.Simplify().IsZero() { // a zero radicand is proportional to nothing
		return -1
	}
	for i, have := range r.atoms {
		if d := have.rf.Sub(rf); d != nil && d.Simplify().IsZero() {
			r.byKey[key] = i
			return i
		}
	}
	if len(r.atoms) >= pruMaxRadicands {
		r.overflow = true
		return -1
	}
	idx := len(r.atoms)
	atom := pruAtom{radicand: radicand, rf: rf, carrier: idx, den: big.NewInt(1)}
	for i, have := range r.atoms {
		if have.carrier != i {
			continue
		}
		if ratio := rf.Div(have.rf).Simplify(); ratio != nil && !rationalFuncDependsOnVar(ratio, r.variable) {
			atom.carrier = i
			break
		}
	}
	r.atoms = append(r.atoms, atom)
	r.byKey[key] = idx
	return idx
}

// collect registers every radicand of e in reading order, with the denominators of its exponents, so that carriers
// and units do not depend on the order in which the image is written.
func (r *pruReader) collect(e ast.Expr) {
	if radicand, p, ok := pruFractionalPower(e); ok {
		if idx := r.atomIndex(radicand); idx >= 0 {
			have := r.atoms[idx].den
			gcd := new(big.Int).GCD(nil, nil, have, p.Denom())
			r.atoms[idx].den = new(big.Int).Mul(have, new(big.Int).Quo(p.Denom(), gcd))
		}
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		for _, a := range n.Args {
			r.collect(a)
		}
	case *ast.BinaryExpr:
		r.collect(n.Left)
		r.collect(n.Right)
	case *ast.UnaryExpr:
		r.collect(n.Expr)
	}
}

// unitPower returns member^frac / carrier^frac, 0 < frac < 1, as a power of the member's unit.
func (r *pruReader) unitPower(member int, frac *big.Rat) ast.Expr {
	k := new(big.Rat).Mul(frac, new(big.Rat).SetInt(r.atoms[member].den))
	unit := ast.Expr(ast.NewVar(r.unitName(member)))
	if k.Cmp(big.NewRat(1, 1)) == 0 {
		return unit
	}
	return ast.NewPower(unit, ast.NewNumberLiteral(k))
}

// unitName names the unit of a member, on first use.
func (r *pruReader) unitName(member int) string {
	if idx, ok := r.unitOf[member]; ok {
		return r.units[idx].name
	}
	name := ""
	for k := len(r.units) + 1; ; k++ {
		if name = fmt.Sprintf("%s%d", pruPrefix, k); !r.taken[name] {
			break
		}
	}
	r.taken[name] = true
	r.unitOf[member] = len(r.units)
	atom := r.atoms[member]
	r.units = append(r.units, pruUnit{name: name, member: atom.radicand, carrier: r.atoms[atom.carrier].radicand,
		root: new(big.Rat).SetFrac(big.NewInt(1), atom.den)})
	return name
}

// pruPower writes base^p, as sqrt(base) for p = 1/2.
func pruPower(base ast.Expr, p *big.Rat) ast.Expr {
	if p.Cmp(big.NewRat(1, 2)) == 0 {
		return ast.NewCall("sqrt", cloneExprAST(base))
	}
	return ast.NewPower(cloneExprAST(base), ast.NewNumberLiteral(new(big.Rat).Set(p)))
}

// image returns e with every power Q^p of a non-carrier radicand written Q^floor(p) * kappa^k * P^frac(p).
func (r *pruReader) image(e ast.Expr) ast.Expr {
	if radicand, p, idx, ok := r.memberPower(e); ok {
		return r.memberImage(radicand, p, idx)
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = r.image(a)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryDiv {
			return r.quotientImage(n)
		}
		return &ast.BinaryExpr{Op: n.Op, Left: r.image(n.Left), Right: r.image(n.Right)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: r.image(n.Expr)}
	}
	return e
}

// memberPower reads Q^p with Q a non-carrier radicand; idx is the atom of Q.
func (r *pruReader) memberPower(e ast.Expr) (radicand ast.Expr, p *big.Rat, idx int, ok bool) {
	radicand, p, ok = pruFractionalPower(e)
	if !ok {
		return nil, nil, -1, false
	}
	idx = r.atomIndex(radicand)
	return radicand, p, idx, idx >= 0 && r.atoms[idx].carrier != idx
}

// memberImage writes Q^p as Q^floor(p) * kappa^k * P^frac(p).
func (r *pruReader) memberImage(radicand ast.Expr, p *big.Rat, idx int) ast.Expr {
	carrier := r.atoms[r.atoms[idx].carrier].radicand
	floor := new(big.Rat).SetInt(ratFloor(p))
	frac := new(big.Rat).Sub(p, floor)
	out := ast.Expr(ast.NewMul(r.unitPower(idx, frac), pruPower(carrier, frac)))
	if floor.Sign() != 0 {
		out = ast.NewMul(ast.NewPower(cloneExprAST(radicand), ast.NewNumberLiteral(floor)), out)
	}
	return out
}

// quotientImage writes A/(B*Q^p) as the image of A*Q^(-p)/B, for every factor Q^p of the denominator with Q a
// non-carrier radicand (1/Q^p = Q^(-p) for principal powers).
func (r *pruReader) quotientImage(n *ast.BinaryExpr) ast.Expr {
	num := r.image(n.Left)
	var den ast.Expr
	var walk func(ast.Expr)
	walk = func(f ast.Expr) {
		if product, ok := f.(*ast.BinaryExpr); ok && product.Op == ast.BinaryMul {
			walk(product.Left)
			walk(product.Right)
			return
		}
		if radicand, p, idx, ok := r.memberPower(f); ok {
			num = ast.NewMul(num, r.memberImage(radicand, new(big.Rat).Neg(p), idx))
			return
		}
		if f = r.image(f); den == nil {
			den = f
		} else {
			den = ast.NewMul(den, f)
		}
	}
	walk(n.Right)
	if den == nil {
		return num
	}
	return ast.NewDiv(num, den)
}

// ratFloor is the floor of a rational number.
func ratFloor(p *big.Rat) *big.Int {
	// Euclidean division: for the positive denominator of a big.Rat the quotient is the floor.
	q, _ := new(big.Int).DivMod(p.Num(), p.Denom(), new(big.Int))
	return q
}

// writeBack puts member^(1/L) / carrier^(1/L) for every constant of the image's answer.
func (r *pruReader) writeBack(answer ast.Expr) ast.Expr {
	for _, u := range r.units {
		answer = substituteSymbolAST(answer, u.name, ast.NewDiv(pruPower(u.member, u.root), pruPower(u.carrier, u.root)))
	}
	return answer
}

// pruExposeImaginaryArctan writes exp(r*i*arctan(u)), r an odd integer and u real, as
// (1+i*u)^r*(1+u^2)^(-r/2) when 1+u^2 is proved not to be a square of K(x) (see the file comment). Other
// nodes are returned as they are.
func pruExposeImaginaryArctan(e ast.Expr, fb *FieldBuilder, variable string, params []string) ast.Expr {
	if exponent, ok := pruExpExponent(e); ok {
		if rewritten, ok := pruImaginaryArctanValue(exponent, fb, variable, params); ok {
			return rewritten
		}
	}
	switch n := e.(type) {
	case *ast.CallExpr:
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = pruExposeImaginaryArctan(a, fb, variable, params)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: pruExposeImaginaryArctan(n.Left, fb, variable, params),
			Right: pruExposeImaginaryArctan(n.Right, fb, variable, params)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: pruExposeImaginaryArctan(n.Expr, fb, variable, params)}
	}
	return e
}

// pruExpExponent reads exp(b) or e^b with e Euler's number.
func pruExpExponent(e ast.Expr) (ast.Expr, bool) {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n != nil && n.Callee != nil && strings.EqualFold(n.Callee.Name, "exp") && len(n.Args) == 1 {
			return n.Args[0], true
		}
	case *ast.BinaryExpr:
		if n != nil && n.Op == ast.BinaryPow && isEulerSymbolExpr(n.Left) {
			return n.Right, true
		}
	}
	return nil, false
}

// pruImaginaryArctanValue returns (1+i*u)^r*(1+u^2)^(-r/2) for the exponent r*i*arctan(u).
func pruImaginaryArctanValue(exponent ast.Expr, fb *FieldBuilder, variable string, params []string) (ast.Expr, bool) {
	rr, u, ok := fb.readImaginaryArctanExponent(exponent)
	if !ok || !rr.IsInt() || new(big.Int).Rem(rr.Num(), big.NewInt(2)).Sign() == 0 {
		return nil, false
	}
	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	onePlusU2 := ast.NewAdd(one, ast.NewPower(cloneExprAST(u), ast.NewNumberLiteral(big.NewRat(2, 1))))
	rf := sqrtRadicandRational(onePlusU2, variable, params)
	if rf == nil {
		return nil, false
	}
	// A square 1+u^2 = s^2 makes exp(i*arctan(u)) = (1+i*u)/|s| only piecewise an element of K(x); an undecided
	// test declines as well.
	if _, square, decided := exactSquareRootRFDecided(rf); square || !decided {
		return nil, false
	}
	onePlusIU := ast.NewAdd(one, ast.NewMul(ast.NewVariable("i"), cloneExprAST(u)))
	half := new(big.Rat).Quo(new(big.Rat).Neg(rr), big.NewRat(2, 1))
	return ast.NewMul(ast.NewPower(onePlusIU, ast.NewNumberLiteral(new(big.Rat).Set(rr))),
		ast.NewPower(onePlusU2, ast.NewNumberLiteral(half))), true
}

// newPRUReader reads the radicands of exposed; ok is false when no radicand has a carrier other than itself.
func newPRUReader(exposed ast.Expr, variable string, params []string) (*pruReader, bool) {
	r := &pruReader{variable: variable, params: params, byKey: map[string]int{}, unitOf: map[int]int{}, taken: map[string]bool{}}
	collectSymbolNames(exposed, r.taken)
	for _, p := range params {
		r.taken[p] = true
	}
	r.collect(exposed)
	if r.overflow {
		return nil, false
	}
	for i, a := range r.atoms {
		if a.carrier != i {
			return r, true
		}
	}
	return nil, false
}

// pruCheck certifies answer against the ORIGINAL integrand: the both-sign complex comparison for an elementary
// answer, the branch-aware complex-AD certificate otherwise or when that comparison is inconclusive.
func pruCheck(expr, answer, variable string) (*VerificationResult, bool) {
	if !containsNamedSpecialFunction(answer) {
		switch verifyRenderedAnswerNumeric(expr, answer, variable) {
		case renderedMatch:
			return newVerified("both-sign complex numeric Match against the original integrand (verifyRenderedAnswerNumeric)"), true
		case renderedMismatch:
			return nil, false
		}
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	return ver, ver.Certifies()
}

// pruImageOf reads the integrand and returns the reader, the image text and the image's parameters (the
// request's plus one symbol per unit), or ok=false when no two radicands are proportional.
func pruImageOf(parsed ast.Expr, variable string, opts *IntegrateOptions) (*pruReader, string, []string, bool) {
	var params []string
	if opts != nil && len(opts.Params) > 0 {
		params = append(params, opts.Params...)
	} else {
		params = extractSymbolicParams(parsed, variable)
	}
	exposed := pruExposeImaginaryArctan(parsed, NewFieldBuilderWithParams(variable, params), variable, params)
	r, ok := newPRUReader(exposed, variable, params)
	if !ok {
		return nil, "", nil, false
	}
	imageParams := append([]string(nil), params...)
	rawImage := r.image(exposed)
	for _, u := range r.units {
		imageParams = append(imageParams, u.name)
	}
	// Half-integer powers of one radicand in a product are combined (sqrt(P)*P^(-5/2) = P^(-2), exact for
	// principal powers), so an image whose radicals cancel reaches the rational integrator as a rational function.
	return r, sfbpKey(cancelSameRadicandFactors(rawImage, variable, imageParams)), imageParams, true
}

// proportionalRadicalUnitFallbackOutcome is the post-failure route of integrateExprPipeline (see the file
// comment).
func proportionalRadicalUnitFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, request lastResortRequest) (*IntegrationOutcome, bool) {
	if request != lastResortOutermost || outcomeProvesNonElementary(failed) || !outcomeHasNoAntiderivative(failed) ||
		opts != nil && (opts.nestedWork || opts.integrationDeadlineExpired()) {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	r, image, imageParams, ok := pruImageOf(parsed, variable, opts)
	if !ok {
		return nil, false
	}
	pruTrace("image of %q: %s", expr, image)
	inner, err := integrateInnerSplitOutcomeWith(image, variable, imageParams, shareCoreMemoWithinDeadline(opts))
	if err != nil || inner == nil || inner.Status != IntegrationStatusSuccess || outcomeHasNoAntiderivative(inner) {
		pruTrace("no antiderivative of the image %s", image)
		return nil, false
	}
	imageAnswer, errs := parser.Parse(inner.Formatted)
	if len(errs) > 0 || imageAnswer == nil {
		pruTrace("image answer does not parse: %s", inner.Formatted)
		return nil, false
	}
	answer := sfbpKey(r.writeBack(imageAnswer))
	pruTrace("image answered by %s; checking the written-back answer", r.innerMethod(inner))
	ver, certified := pruCheck(expr, answer, variable)
	if !certified {
		pruTrace("not certified on %q: %s", expr, answer)
		return nil, false
	}
	if bppfRefutedOnRealAxis(pruMethod, expr, answer, variable, opts, parsed) ||
		opts != nil && !certifiesWithEulerRestored(expr, answer, variable, opts.eulerAlias) {
		return nil, false
	}
	pruTrace("certified on %q", expr)
	return sfbpOutcome(expr, variable, opts, user, answer, ver, pruMethod, "Proportional Radicands up to a Locally Constant Unit",
		r.reason(image, inner, failed)), true
}

// reason is the certificate text.
func (r *pruReader) reason(image string, inner, failed *IntegrationOutcome) string {
	units := make([]string, 0, len(r.units))
	for _, u := range r.units {
		units = append(units, u.name+" = "+sfbpKey(ast.NewDiv(pruPower(u.member, u.root), pruPower(u.carrier, u.root))))
	}
	method := r.innerMethod(inner)
	reason := "Radicands whose ratio is free of the integration variable: each power equals the same power of one carrier " +
		"radicand times a factor of zero logarithmic derivative, hence locally constant (Corless-Jeffrey, The Unwinding " +
		"Number, Theorem 5 p.31): " + strings.Join(units, ", ") + ". The image " + image +
		", with that factor an undetermined constant, was integrated by the route " + method +
		", and the answer written back in the integrand's own radicals was checked against the original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return reason
}

// innerMethod names the route that integrated the image.
func (r *pruReader) innerMethod(inner *IntegrationOutcome) string {
	if inner == nil || inner.Certificate == nil {
		return ""
	}
	return inner.Certificate.Method
}
