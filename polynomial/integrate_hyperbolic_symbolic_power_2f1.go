package polynomial

// Products of powers of b*H(u)^m and H(u), H = coth or tanh, u = c + d*x, with a non-integer total exponent (RUBI 6.4
// (b*coth(c+d*x)^m)^p, 1/(b*coth(c+d*x)^m)^p, batch 25).
//
// MATHEMATICS. Put t = H(u). Both coth and tanh satisfy D_u H = 1 - H^2, so dt = d*(1 - t^2) dx. A factor (b*t^m)^q
// is U*t^(m*q) with U = (b*t^m)^q/t^(m*q) LOCALLY CONSTANT (its logarithmic derivative is q*m*t'/t - m*q*t'/t = 0;
// Corless-Jeffrey 1996, Thm 5: the principal powers differ by exp(2*pi*i*q*K), K piecewise constant). So the integrand
// is f = K*t^s with K locally constant and s = sum_j m_j*q_j + k, and
//
//	int f dx = f*t/(d*(s+1)) * 2F1(1, (s+1)/2; (s+3)/2; t^2),
//
// since d/dt[t^(s+1)*2F1(1, (s+1)/2; (s+3)/2; t^2)] = (s+1)*t^s/(1 - t^2): termwise, t^(s+1+2n) with the ratio
// ((s+1)/2)_n/((s+3)/2)_n = (s+1)/(s+1+2n) (NIST Handbook 15.2.1). For coth, t^2 >= 1 on the real axis lies on the
// principal cut [1, inf) of 2F1, as in RUBI's reference answers; the derivative identity holds on both sides. The
// answer is accepted only by verifyHypergeometricAnswerByComplexAD against the ORIGINAL integrand.
//
// A PRE-CORE route: the core, given (b*coth(c+d*x)^m)^(3/2), fails with an error in its resultant over two exp towers
// before any post-failure route runs. The shape read below admits nothing but these factors, and a rational s
// (an elementary integral: w = t^(1/q) rationalizes t^s/(1 - t^2)) is declined, so tanh(x)^(3/2) keeps its
// elementary answer; a symbolic s is the generic, non-elementary case.

import (
	"fmt"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// hsp2f1Read reads the integrand: the call H(u) and the exponent s, or ok=false.
type hsp2f1Read struct {
	call  *ast.CallExpr
	terms []ast.Expr // s = sum of terms
}

func (r *hsp2f1Read) callOK(e ast.Expr, variable string) bool {
	name, c := epCallName(e)
	if c == nil || (name != "coth" && name != "tanh") || len(c.Args) != 1 || !containsVariable(c.Args[0], variable) {
		return false
	}
	if r.call == nil {
		r.call = c
		return true
	}
	return sfbpKey(r.call) == sfbpKey(c)
}

// power reads base^exp*sign where base is H(u), or a product of x-free factors and one H(u)^m.
func (r *hsp2f1Read) power(base, exp ast.Expr, negate bool, variable string) bool {
	if containsVariable(exp, variable) {
		return false
	}
	scale := cloneExprAST(exp)
	if negate {
		scale = ast.NewMul(lpInt(-1), scale)
	}
	if r.callOK(base, variable) {
		r.terms = append(r.terms, scale)
		return true
	}
	var num, den []ast.Expr
	epFlattenMul(base, &num, &den)
	found := false
	for i, f := range append(append([]ast.Expr(nil), num...), den...) {
		if !containsVariable(f, variable) {
			continue
		}
		if found {
			return false
		}
		found = true
		inner := ast.Expr(lpInt(1))
		h := f
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			h, inner = p.Left, p.Right
		}
		if !r.callOK(h, variable) || containsVariable(inner, variable) {
			return false
		}
		if i >= len(num) {
			inner = ast.NewMul(lpInt(-1), cloneExprAST(inner))
		}
		r.terms = append(r.terms, ast.NewMul(cloneExprAST(scale), cloneExprAST(inner)))
	}
	return found
}

// hsp2f1Shape reads f = K*prod (b_j*H(u)^m_j)^q_j * H(u)^k; ok=false for any other factor.
func hsp2f1Shape(parsed ast.Expr, variable string) (*hsp2f1Read, bool) {
	r := &hsp2f1Read{}
	var num, den []ast.Expr
	epFlattenMul(parsed, &num, &den)
	for i, f := range append(append([]ast.Expr(nil), num...), den...) {
		if !containsVariable(f, variable) {
			continue
		}
		negate := i >= len(num)
		if p, ok := f.(*ast.BinaryExpr); ok && p.Op == ast.BinaryPow {
			if !r.power(p.Left, p.Right, negate, variable) {
				return nil, false
			}
			continue
		}
		if name, c := epCallName(f); c != nil && name == "sqrt" && len(c.Args) == 1 {
			if !r.power(c.Args[0], ast.NewDiv(lpInt(1), lpInt(2)), negate, variable) {
				return nil, false
			}
			continue
		}
		if !r.power(f, lpInt(1), negate, variable) {
			return nil, false
		}
	}
	return r, r.call != nil && len(r.terms) > 0
}

// hyperbolicSymbolicPower2F1Answer is the answer of the file comment, unchecked.
func hyperbolicSymbolicPower2F1Answer(expr, variable string) (string, bool) {
	parsed, errs := parser.Parse(expr)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}
	r, ok := hsp2f1Shape(parsed, variable)
	if !ok {
		return "", false
	}
	slope, _, affine := invTrigAffine(r.call.Args[0], variable)
	if !affine || sfbpIsZero(slope) {
		return "", false
	}
	var s ast.Expr
	for _, term := range r.terms {
		s = sfbpAdd2(s, term)
	}
	sText := sfbpKey(s)
	if _, numeric := evalNumericRationalConstant(s); numeric {
		// A rational s is an elementary integral (w = t^(1/q) makes t^s/(1 - t^2) rational): the core's.
		return "", false
	}
	h := sfbpKey(r.call)
	return fmt.Sprintf("(%s)*(%s)/((%s)*((%s)+1))*Hypergeometric2F1(1,((%s)+1)/2,((%s)+3)/2,(%s)^2)",
		strings.TrimSpace(formatExpr(parsed)), h, sfbpKey(slope), sText, sText, sText, h), true
}

// hyperbolicSymbolicPower2F1PreCoreOutcome is the pre-core route of integrateExprPipeline.
func hyperbolicSymbolicPower2F1PreCoreOutcome(expr, variable string, opts *IntegrateOptions, user Tracer) (*IntegrationOutcome, bool) {
	// The outermost request only: inside derivative-divides (tanh(a+b*log(x))^p in u = log(x)) it would preempt the
	// Appell F1 route of the whole request (tanh_log_power_appell_b16_test.go).
	if opts != nil && opts.nestedWork {
		return nil, false
	}
	if !strings.Contains(expr, "coth") && !strings.Contains(expr, "tanh") {
		return nil, false
	}
	answer, ok := hyperbolicSymbolicPower2F1Answer(expr, variable)
	if !ok {
		return nil, false
	}
	ver := verifyHypergeometricAnswerByComplexAD(expr, answer, variable)
	if !ver.Certifies() {
		return nil, false
	}
	reason := "t = coth(u) or tanh(u), dt = d*(1 - t^2) dx, the powers of b*t^m written as locally constant units times t^s (Corless-Jeffrey 1996), and int t^s/(1 - t^2) dt = t^(s+1)/(s+1)*2F1(1, (s+1)/2; (s+3)/2; t^2) (NIST Handbook 15.2.1); checked against the original integrand."
	return sfbpOutcome(expr, variable, opts, user, answer, ver, "hyperbolic-symbolic-power-2f1", "Symbolic Powers of coth/tanh by 2F1", reason), true
}
