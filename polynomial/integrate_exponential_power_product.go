package polynomial

// Products of exponentials under non-integer powers, integrated in the integrand's OWN principal powers
// (RUBI 6.7.1 line 1049, F^(a+b*x)*(cosh(c+d*x)+sinh(c+d*x))^n; Ferratica-69lb9).
//
// THE GAP. The exact core reads (cosh(u)+sinh(u))^n, (exp(u))^n and (e^u)^n as the hyperexponential monomial
// exp(n*u) and answers exp(n*u)/(n*u'). As functions with principal powers these differ:
// (e^u)^n = e^(n*u)*exp(2*pi*i*n*K(u)), K the unwinding number (Corless-Jeffrey 1996, eq. (5)-(6) p.29 and
// Theorem 5(c) p.31), and K(u) != 0 once Im(u) leaves (-pi, pi]. The final refutation veto
// (refutation_veto.go) finds such a sample and withholds the answer, and since the veto runs last, no other
// route gets a turn: the row was Undecided. With numeric powers the exp-power substitution
// (integrate_hyperbolic_exp_power_substitution.go) writes s^p back as exp(p*u) and ships the same defect where
// its certificate's samples keep K = 0: (cosh(2*x)+sinh(2*x))^(1/3) was answered off by exp(2*pi*i/3) for
// Im(x) > pi/2.
//
// MATHEMATICS. Let f = C * prod_j A_j where C is free of x and each factor A_j is
//   - exp(u), or G^u with G free of x (G^u = exp(u*log(G)), the principal power; e^u for Euler's e),
//   - cosh(u) + sinh(u) = e^u or cosh(u) - sinh(u) = e^(-u) (NIST Handbook 4.28.1, 4.28.2; any order and
//     signs of the two terms, both with the same argument u),
//   - B^p, or a quotient, with B such a product and p free of x,
// with every argument u affine in x. Each such B is a nonzero constant times an exponential, so D(B)/B is the
// constant L_B = sum of the slopes u' (times log(G) for G^u, negated for e^(-u)). For the principal power
// B^p = exp(p*Log(B)), D(B^p) = p*(D(B)/B)*B^p wherever B is off its cut (-inf, 0]: this is the chain rule for
// Log, valid on EVERY branch region, with no identification of B^p with exp(p*u). Hence D(f) = k*f with the
// constant k = sum of the factors' logarithmic derivatives, and for k != 0
//     int f dx = f/k,
// written with the integrand's own powers. In Bronstein's terms (Symbolic Integration I, 2nd ed., Sec. 5.9),
// f is the element t of the hyperexponential monomial over C(x) with Dt/t = k (a nonzero constant is never the
// logarithmic derivative of a C(x)-radical, so t is a monomial); Theorem 5.9.1 (pp.160-161) and
// IntegrateHyperexponentialPolynomial (p.162) reduce int a*t to the Risch differential equation
// Dv + (Dt/t)*v = a, eq. (5.16), here Dv + k*v = 1, whose solution in C(x) is v = 1/k (unique by Lemma 5.9.1,
// p.160). The answer is q = v*t = f/k with t the integrand ITSELF, not a re-reading of it as exp(n*u).
//
// k = 0 (proved by an exact zero test) declines: f is then locally constant and the power rule's business.
// A k that is not identically zero is not separately proved nonzero by algebra here; the answer is accepted
// only by verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand, which evaluates f/k at every
// one of its parameter sets and certifies only when at least five samples per set are defined and agree, so
// an identically vanishing k (undefined answer) can never certify. A decline is "not handled", never a verdict.
//
// PLACEMENT. Before the exact core when some power has an exponent depending on a parameter (the core's
// exp(n*u) answer would otherwise be the one vetoed), and in the post-failure chain just before the
// exp-power substitution for numeric non-integer exponents, so that numeric powers keep every route that
// answers them today (exp-quadratic-radical-substitution, the algebraic route, ...) and only the
// substitution's s^p -> exp(p*u) answers are replaced. Integer powers alone never trigger the route: exp(u)^m
// is exp(m*u) exactly and stays with the core. A leaf: it makes no inner request.

import (
	"fmt"
	"math/big"
	"os"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

const eppMethod = "exponential-power-product"

// eppCoeff is the multiplier a factor's logarithmic derivative carries: a rational times symbolic exponents.
type eppCoeff struct {
	rat  *big.Rat
	syms []ast.Expr
}

// times multiplies the coefficient by an exponent p free of x.
func (c eppCoeff) times(p ast.Expr) eppCoeff {
	out := eppCoeff{rat: new(big.Rat).Set(c.rat), syms: append([]ast.Expr(nil), c.syms...)}
	for _, f := range flattenMul(p) {
		if r, ok := eppRational(f); ok {
			out.rat.Mul(out.rat, r)
			continue
		}
		out.syms = append(out.syms, cloneExprAST(f))
	}
	return out
}

// eppMaxLiteralPower bounds the integer powers of literals eppRational evaluates.
const eppMaxLiteralPower = 64

// eppRational evaluates a numeric literal expression, with integer powers (2^3) as well as + - * /.
func eppRational(e ast.Expr) (*big.Rat, bool) {
	if r, ok := ratOfExpr(e); ok {
		return r, true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		v, ok := eppRational(n.Expr)
		if !ok || (n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus) {
			return nil, false
		}
		if n.Op == ast.UnaryMinus {
			v.Neg(v)
		}
		return v, true
	case *ast.BinaryExpr:
		l, okL := eppRational(n.Left)
		r, okR := eppRational(n.Right)
		if !okL || !okR {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.Add(l, r), true
		case ast.BinarySub:
			return l.Sub(l, r), true
		case ast.BinaryMul:
			return l.Mul(l, r), true
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return l.Quo(l, r), true
		case ast.BinaryPow:
			if !r.IsInt() || !r.Num().IsInt64() || r.Num().Int64() > eppMaxLiteralPower || r.Num().Int64() < -eppMaxLiteralPower {
				return nil, false
			}
			k := r.Num().Int64()
			if k < 0 && l.Sign() == 0 {
				return nil, false
			}
			out := big.NewRat(1, 1)
			base := new(big.Rat).Set(l)
			if k < 0 {
				base.Inv(base)
				k = -k
			}
			for ; k > 0; k-- {
				out.Mul(out, base)
			}
			return out, true
		}
	}
	return nil, false
}

func (c eppCoeff) neg() eppCoeff {
	return eppCoeff{rat: new(big.Rat).Neg(c.rat), syms: c.syms}
}

// eppTerm is rat * prod(factors), one summand of k.
type eppTerm struct {
	rat     *big.Rat
	factors []ast.Expr
}

// eppScan walks f and collects the summands of k = D(f)/f.
type eppScan struct {
	variable      string
	terms         []eppTerm
	symbolicPower bool // a power whose exponent depends on a parameter
	numericPower  bool // a power whose exponent is a non-integer constant
}

func (s *eppScan) add(c eppCoeff, factors ...ast.Expr) {
	rat := new(big.Rat).Set(c.rat)
	all := append([]ast.Expr(nil), c.syms...)
	for _, f := range factors {
		for _, g := range flattenMul(f) {
			if r, ok := eppRational(g); ok {
				rat.Mul(rat, r)
				continue
			}
			all = append(all, cloneExprAST(g))
		}
	}
	s.terms = append(s.terms, eppTerm{rat: rat, factors: all})
}

// slope is u' for an affine u, the only arguments whose exponential has a constant logarithmic derivative.
func (s *eppScan) slope(u ast.Expr) (ast.Expr, bool) {
	alpha, _, ok := hepAffine(u, s.variable)
	if !ok || alpha == nil || containsVariable(alpha, s.variable) {
		return nil, false
	}
	return alpha, true
}

// eppConstantNames are the symbols that are numbers, not parameters, in an exponent.
var eppConstantNames = map[string]bool{"pi": true, "e": true, "i": true, "E": true, "I": true}

func (s *eppScan) exponentDependsOnParameter(p ast.Expr) bool {
	for _, name := range extractSymbolicParams(p, s.variable) {
		if !eppConstantNames[name] {
			return true
		}
	}
	return false
}

// walk adds the logarithmic derivative of e, times c, to the terms. It reports false for any factor that is not
// an exponential in the sense of the file comment.
func (s *eppScan) walk(e ast.Expr, c eppCoeff) bool {
	if !containsVariable(e, s.variable) {
		return true
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		// -B has the logarithmic derivative of B.
		if n.Op != ast.UnaryMinus && n.Op != ast.UnaryPlus {
			return false
		}
		return s.walk(n.Expr, c)
	case *ast.CallExpr:
		if n.Callee == nil || len(n.Args) != 1 || !strings.EqualFold(n.Callee.Name, "exp") {
			return false
		}
		alpha, ok := s.slope(n.Args[0])
		if !ok {
			return false
		}
		s.add(c, alpha)
		return true
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryMul:
			return s.walk(n.Left, c) && s.walk(n.Right, c)
		case ast.BinaryDiv:
			return s.walk(n.Left, c) && s.walk(n.Right, c.neg())
		case ast.BinaryAdd, ast.BinarySub:
			return s.hyperbolicPair(n, c)
		case ast.BinaryPow:
			return s.power(n, c)
		}
	}
	return false
}

// power handles G^u (G free of x) and B^p (p free of x).
func (s *eppScan) power(n *ast.BinaryExpr, c eppCoeff) bool {
	if containsVariable(n.Right, s.variable) {
		if containsVariable(n.Left, s.variable) {
			return false
		}
		alpha, ok := s.slope(n.Right)
		if !ok {
			return false
		}
		if sym, isSym := n.Left.(*ast.Symbol); isSym && sym.Name == "e" {
			// A bare e under an x-dependent exponent is Euler's number (a declared parameter e has been aliased
			// at the IntegrateExpr boundary, reserved_symbol_names.go), and log(e) = 1.
			s.add(c, alpha)
			return true
		}
		s.add(c, alpha, ast.NewCall("log", cloneExprAST(n.Left)))
		return true
	}
	if r, ok := eppRational(n.Right); ok {
		if !r.IsInt() {
			s.numericPower = true
		}
	} else if s.exponentDependsOnParameter(n.Right) {
		s.symbolicPower = true
	} else {
		s.numericPower = true
	}
	return s.walk(n.Left, c.times(n.Right))
}

// hyperbolicPair reads +-cosh(u) +- sinh(u) with unit signs: equal signs give +-e^u (logarithmic derivative u'),
// opposite signs +-e^(-u) (logarithmic derivative -u').
func (s *eppScan) hyperbolicPair(n *ast.BinaryExpr, c eppCoeff) bool {
	lName, lArg, lSign, ok1 := eppSignedHyperbolic(n.Left)
	rName, rArg, rSign, ok2 := eppSignedHyperbolic(n.Right)
	if !ok1 || !ok2 || lName == rName {
		return false
	}
	if n.Op == ast.BinarySub {
		rSign = -rSign
	}
	if strings.TrimSpace(formatExpr(lArg)) != strings.TrimSpace(formatExpr(rArg)) {
		return false
	}
	alpha, ok := s.slope(lArg)
	if !ok {
		return false
	}
	if lSign*rSign < 0 {
		c = c.neg()
	}
	s.add(c, alpha)
	return true
}

// eppSignedHyperbolic reads cosh(u), sinh(u) or their negatives.
func eppSignedHyperbolic(e ast.Expr) (string, ast.Expr, int, bool) {
	sign := 1
	for {
		u, ok := e.(*ast.UnaryExpr)
		if !ok {
			break
		}
		if u.Op == ast.UnaryMinus {
			sign = -sign
		} else if u.Op != ast.UnaryPlus {
			return "", nil, 0, false
		}
		e = u.Expr
	}
	call, ok := e.(*ast.CallExpr)
	if !ok || call.Callee == nil || len(call.Args) != 1 {
		return "", nil, 0, false
	}
	name := strings.ToLower(call.Callee.Name)
	if name != "cosh" && name != "sinh" {
		return "", nil, 0, false
	}
	return name, call.Args[0], sign, true
}

// eppLogDerivative is k as an expression, with the rational summands collected and the positive summands first;
// when every summand is negative it returns -k and negated = true, so that the answer reads -f/(...) rather than
// f/(-(...)). The second result is k when k is a rational number (nil otherwise).
func eppLogDerivative(terms []eppTerm) (k ast.Expr, rational *big.Rat, negated bool) {
	constant := new(big.Rat)
	var symbolic []eppTerm
	for _, t := range terms {
		switch {
		case t.rat.Sign() == 0:
		case len(t.factors) == 0:
			constant.Add(constant, t.rat)
		default:
			symbolic = append(symbolic, t)
		}
	}
	if len(symbolic) == 0 {
		return ast.NewNumberLiteral(constant), constant, false
	}
	negated = constant.Sign() <= 0
	for _, t := range symbolic {
		negated = negated && t.rat.Sign() < 0
	}
	sign := 1
	if negated {
		sign = -1
	}
	var out ast.Expr
	appendTerm := func(rat *big.Rat, prod ast.Expr) {
		positive := rat.Sign()*sign > 0
		switch {
		case out == nil && positive:
			out = prod
		case out == nil:
			out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: prod}
		case positive:
			out = ast.NewAdd(out, prod)
		default:
			out = ast.NewSub(out, prod)
		}
	}
	for _, wantPositive := range []bool{true, false} {
		for _, t := range symbolic {
			if (t.rat.Sign()*sign > 0) != wantPositive {
				continue
			}
			appendTerm(t.rat, eppTermMagnitude(t))
		}
	}
	if constant.Sign() != 0 {
		appendTerm(constant, ast.NewNumberLiteral(new(big.Rat).Abs(constant)))
	}
	return rewriteNeutralElements(out), nil, negated
}

// eppTermMagnitude is |rat| * prod(factors) of a summand with at least one factor (no literal 1).
func eppTermMagnitude(t eppTerm) ast.Expr {
	var prod ast.Expr
	if abs := new(big.Rat).Abs(t.rat); abs.Cmp(big.NewRat(1, 1)) != 0 {
		prod = ast.NewNumberLiteral(abs)
	}
	for _, f := range t.factors {
		if prod == nil {
			prod = cloneExprAST(f)
		} else {
			prod = ast.NewMul(prod, cloneExprAST(f))
		}
	}
	return prod
}

// exponentialPowerProductAnswer returns f/k for an integrand of the file comment's shape, before any check against
// the integrand. symbolicOnly admits only integrands with a power whose exponent depends on a parameter.
func exponentialPowerProductAnswer(parsed ast.Expr, variable string, symbolicOnly bool) (string, bool) {
	if parsed == nil || !containsVariable(parsed, variable) {
		return "", false
	}
	scan := &eppScan{variable: variable}
	if !scan.walk(parsed, eppCoeff{rat: big.NewRat(1, 1)}) || len(scan.terms) == 0 {
		return "", false
	}
	if !scan.symbolicPower && (symbolicOnly || !scan.numericPower) {
		return "", false
	}
	k, rational, negated := eppLogDerivative(scan.terms)
	if rational != nil {
		if rational.Sign() == 0 {
			return "", false
		}
		inv := new(big.Rat).Inv(rational)
		if inv.Cmp(big.NewRat(1, 1)) == 0 {
			return strings.TrimSpace(formatExpr(parsed)), true
		}
		return strings.TrimSpace(formatExpr(ast.NewMul(ast.NewNumberLiteral(inv), cloneExprAST(parsed)))), true
	}
	if radicalStringIsZero(formatExpr(k)) {
		return "", false
	}
	var numerator ast.Expr = cloneExprAST(parsed)
	if negated {
		numerator = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: numerator}
	}
	return strings.TrimSpace(formatExpr(ast.NewDiv(numerator, k))), true
}

// exponentialPowerProductPreCoreOutcome is the route before the exact core: exponents with a parameter only.
func exponentialPowerProductPreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return eppOutcome(expr, variable, nil, opts, user, true)
}

// exponentialPowerProductFallbackOutcome is the post-failure route, for numeric non-integer exponents as well.
func exponentialPowerProductFallbackOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	return eppOutcome(expr, variable, failed, opts, user, false)
}

func eppOutcome(expr, variable string, failed *IntegrationOutcome, opts *IntegrateOptions, user Tracer, symbolicOnly bool) (*IntegrationOutcome, bool) {
	// A non-integer power is required, so a "^" is; that and a parse are the whole cost for other integrands.
	if !strings.Contains(expr, "^") {
		return nil, false
	}
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return nil, false
	}
	answer, ok := exponentialPowerProductAnswer(parsed, variable, symbolicOnly)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
			fmt.Fprintf(os.Stderr, "%s not certified on %q: %s (%s)\n", eppMethod, expr, answer, ver.Details)
		}
		return nil, false
	}
	reason := "A constant times a product of exponentials (exp(u), G^u, cosh(u)+-sinh(u) = e^(+-u), NIST Handbook " +
		"4.28.1-4.28.2) under powers free of x, every u affine: D(f) = k*f with k the constant sum of the factors' " +
		"logarithmic derivatives, since D(B^p) = p*(D(B)/B)*B^p for the principal power on every branch region, so " +
		"int f = f/k (Bronstein, Symbolic Integration I, Thm 5.9.1 and IntegrateHyperexponentialPolynomial, " +
		"pp.160-162: RischDE(k, 1) = 1/k), written with the integrand's own powers rather than exp(p*u), which " +
		"differs by exp(2*pi*i*p*K(u)) (Corless-Jeffrey 1996, Thm 5(c) p.31); the answer was checked against the " +
		"original integrand."
	if failed != nil {
		reason += fmt.Sprintf(" Earlier routes returned status %q without an answer.", failed.Status)
	}
	return sfbpOutcome(expr, variable, opts, user, answer, ver, eppMethod, "Exponential Power Product", reason), true
}
