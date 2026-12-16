package polynomial

// Exact check of answers built from Kummer's M(a, a+1, w(x)) (Ferratica-x6img).
//
// MATH. NIST Handbook of Mathematical Functions (DLMF numbering), Ch. 13:
//
//	13.2.2  M(a,b,z) = sum_s (a)_s / ((b)_s s!) z^s, entire in z, undefined for b = 0, -1, -2, ...
//
// For b = a+1, (a)_s/(a+1)_s = a/(a+s), so
//
//	z M'(a,a+1,z) = sum_s a s/(a+s) z^s/s! = a (e^z - M(a,a+1,z))   for ALL complex z
//
// (equivalently 13.3.17 with n = 1 and 13.6.1, M(a,a,z) = e^z). By the chain rule T = M(a,a+1,w(x))
// satisfies D(T) = (a D(w)/w) (exp(w) - T): T is a monomial over K = Q(x)(exp(w)) whose derivative is
// LINEAR in T. The identity holds where w != 0 and, both sides being analytic in x, everywhere.
//
// ALGORITHM. Each distinct Hypergeometric1F1(a,b,w) of the answer, a and b rational constants with
// b - a = 1 and b not a nonpositive integer, is replaced by a fresh indeterminate T_j. Both sides, w_j
// and exp(w_j) are built in ONE branch-safe FieldBuilder. A clone of the field's derivation is then
// given D(T_j) = a_j D(w_j)/w_j (exp(w_j) - T_j); the derivation of a field is determined by its values
// on the generators, so the clone's D(answer) is the exact total derivative of the answer. The
// difference to the integrand, reduced modulo the algebraic tower, is certified zero by
// CertifyZeroInField, which never differentiates: a formal identity in the independent
// indeterminates T_j specializes to the actual functions M(a_j,a_j+1,w_j(x)).
//
// SOUNDNESS. Only a certificate is returned; every unsupported shape returns nil. An algebraic tower
// (a sqrt in the answer or in w) must pass builderSquareRootsKummerIndependentWith, so a zero in the
// builder is a zero for every choice of the roots (Lang VI Thm 8.1/9.1; odd_radical_field_x6img.go).
// No hyperbolic call is admitted (Ferratica-cllv: the builder reads them as opaque constants).
// A call M may occur only RATIONALLY (sums, products, quotients, integer powers; see
// kummerMCallsOccurOnlyRationally, Ferratica-x6img): inside log/exp/sqrt, a non-integer power
// or an exponent the builder adjoins a generator whose derivative it computed under D(T_j) = 0, which
// the clone cannot repair.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

const (
	kummerMVerifierMaxNodes  = 240
	kummerMVerifierMaxParams = 2
)

type kummerMCall struct {
	key  string
	name string // the fresh indeterminate
	a    *big.Rat
	w    ast.Expr
}

// kummerMCallsOccurOnlyRationally reports whether every Hypergeometric1F1 call of e sits only in the
// rational function field over its surroundings: as an element of sums, differences, products,
// quotients, unary minus and integer powers (Ferratica-x6img).
//
// Why: the builder treats each T_j as a PARAMETER (D(T_j) = 0) and adjoins one generator per
// log/exp/sqrt/non-integer power/power-with-variable-exponent it meets, fixing that generator's
// derivative at build time. When T_j lies inside such an expression the stored derivative is wrong,
// and the later D(T_j) installed on a clone of the operator cannot repair it. Measured unsound
// (all wrongly VERIFIED, D(answer) != 1): x+log(M(1/2,3/2,x)), x+exp(M), x+log(M(.,.,x^2)),
// x+sqrt(M), x+M^(1/2), x+2^M. For rational uses the clone's derivation, being determined by its
// values on the generators, IS the exact total derivative, so those stay admitted.
func kummerMCallsOccurOnlyRationally(e ast.Expr) bool {
	const m = "Hypergeometric1F1"
	switch t := e.(type) {
	case nil:
		return true
	case *ast.CallExpr:
		if t.Callee != nil && strings.EqualFold(t.Callee.Name, m) {
			return true // own arguments are validated by kummerMCallParts
		}
		for _, a := range t.Args {
			if astHasCall(a, m) {
				return false
			}
		}
		return true
	case *ast.UnaryExpr:
		return kummerMCallsOccurOnlyRationally(t.Expr)
	case *ast.BinaryExpr:
		if t.Op == ast.BinaryPow {
			if astHasCall(t.Right, m) {
				return false
			}
			if astHasCall(t.Left, m) {
				if q, ok := evalNumericRationalConstant(t.Right); !ok || !q.IsInt() {
					return false
				}
			}
			return kummerMCallsOccurOnlyRationally(t.Left)
		}
		return kummerMCallsOccurOnlyRationally(t.Left) && kummerMCallsOccurOnlyRationally(t.Right)
	}
	return true
}

// verifyKummerMByDerivativeRule returns a verified record when D(answer) = integrand is proved by the
// derivative rule of M(a,a+1,w) above, and nil whenever it does not apply or cannot decide.
func verifyKummerMByDerivativeRule(integrand, answer string, parsedIntegrand, parsedIntegral ast.Expr, variable string) (res *VerificationResult) {
	defer func() {
		if recover() != nil {
			res = nil
		}
	}()
	if parsedIntegrand == nil || parsedIntegral == nil {
		return nil
	}
	if astNodeCount(parsedIntegrand) > kummerMVerifierMaxNodes || astNodeCount(parsedIntegral) > kummerMVerifierMaxNodes {
		return nil
	}
	allowed := []string{"exp", "sqrt", "log", "ln", "hypergeometric1f1"}
	if !astCallsWithin(parsedIntegrand, allowed...) || !astCallsWithin(parsedIntegral, allowed...) {
		return nil
	}
	if astHasCall(parsedIntegrand, "Hypergeometric1F1") || !astHasCall(parsedIntegral, "Hypergeometric1F1") {
		return nil
	}
	if !kummerMCallsOccurOnlyRationally(parsedIntegral) {
		return nil
	}
	params := radicalTransportParams(variable, parsedIntegrand, parsedIntegral)
	if len(params) > kummerMVerifierMaxParams {
		return nil
	}
	used := map[string]bool{}
	collectSymbolNames(parsedIntegrand, used)
	collectSymbolNames(parsedIntegral, used)

	calls := map[string]*kummerMCall{}
	var order []string
	ok := true
	var rewrite func(e ast.Expr) ast.Expr
	rewrite = func(e ast.Expr) ast.Expr {
		switch t := e.(type) {
		case *ast.UnaryExpr:
			return &ast.UnaryExpr{Op: t.Op, Expr: rewrite(t.Expr)}
		case *ast.BinaryExpr:
			return &ast.BinaryExpr{Op: t.Op, Left: rewrite(t.Left), Right: rewrite(t.Right)}
		case *ast.CallExpr:
			if t.Callee == nil || !strings.EqualFold(t.Callee.Name, "Hypergeometric1F1") {
				args := make([]ast.Expr, len(t.Args))
				for i, a := range t.Args {
					args[i] = rewrite(a)
				}
				return &ast.CallExpr{Callee: t.Callee, Args: args}
			}
			key := formatExprKey(t)
			if c, seen := calls[key]; seen {
				return &ast.Symbol{Name: c.name}
			}
			a, w, good := kummerMCallParts(t, variable)
			if !good {
				ok = false
				return e
			}
			name := fmt.Sprintf("Tkm%d", len(order)+1)
			for used[name] {
				name += "_"
			}
			used[name] = true
			calls[key] = &kummerMCall{key: key, name: name, a: a, w: w}
			order = append(order, key)
			return &ast.Symbol{Name: name}
		}
		return e
	}
	subst := rewrite(parsedIntegral)
	if !ok || len(order) == 0 {
		return nil
	}

	allParams := append([]string{}, params...)
	for _, k := range order {
		allParams = append(allParams, calls[k].name)
	}
	sort.Strings(allParams)
	fb := NewFieldBuilderWithParams(variable, allParams)
	fb.SetBranchSafeRadicals(true)

	answerRF, err := fb.Build(subst)
	if err != nil {
		return nil
	}
	integrandRF, err := fb.Build(parsedIntegrand)
	if err != nil {
		return nil
	}
	type genRFs struct{ w, e *RationalFunc }
	gens := map[string]genRFs{}
	for _, k := range order {
		c := calls[k]
		wRF, err := fb.Build(c.w)
		if err != nil {
			return nil
		}
		eRF, err := fb.Build(ast.NewCall("exp", c.w))
		if err != nil {
			return nil
		}
		gens[k] = genRFs{w: wRF, e: eRF}
	}
	fb.Field.SyncDerivationFromExtensions()
	if fieldHasAlgebraicExtension(fb.Field) &&
		!builderSquareRootsKummerIndependentWith(fb.Field, variable, allParams, true, nil) {
		return nil
	}

	D := fb.Field.DerivOp.Clone()
	if D == nil {
		return nil
	}
	base := fb.Field.DerivOp
	for _, k := range order {
		c, g := calls[k], gens[k]
		if g.w == nil || g.w.IsZero() {
			return nil
		}
		dw := base.DerivRationalFunc(g.w)
		if dw == nil {
			return nil
		}
		// D(T) = a D(w)/w (exp(w) - T)
		aRF := NewRationalConst(c.a)
		tRF := NewRationalFunc(NewPolyVar(c.name), polyOne)
		rule := aRF.Mul(dw).Div(g.w).Mul(g.e.Sub(tRF)).Simplify()
		delete(D.ConstantVars, c.name)
		D.VarDeriv[c.name] = rule
	}
	derivRF := D.DerivRationalFunc(answerRF)
	if derivRF == nil {
		return nil
	}
	diff := derivRF.Simplify().Sub(integrandRF)
	if fieldHasAlgebraicExtension(fb.Field) {
		r, err := ReduceRationalFuncModuloField(diff, fb.Field)
		if err != nil || r == nil {
			return nil
		}
		diff = r
	}
	if CertifyZeroInField(diff, fb.Field).Status != ZeroInFieldZero {
		return nil
	}
	return newVerified("✓ verified exactly: D(M(a,a+1,w)) = (a w'/w)(exp(w) - M(a,a+1,w)) (DLMF 13.2.2, 13.3.17, 13.6.1), the answer differentiated in the field Q(x)(exp(w)) with M a monomial, and the difference to the integrand certified zero")
}

// kummerMCallParts validates one Hypergeometric1F1(a,b,w) call: a, b rational constants with b = a+1
// and b not a nonpositive integer, w depending on the variable and free of 1F1.
func kummerMCallParts(c *ast.CallExpr, variable string) (*big.Rat, ast.Expr, bool) {
	if len(c.Args) != 3 {
		return nil, nil, false
	}
	a, okA := evalNumericRationalConstant(c.Args[0])
	b, okB := evalNumericRationalConstant(c.Args[1])
	if !okA || !okB || a == nil || b == nil {
		return nil, nil, false
	}
	if new(big.Rat).Sub(b, a).Cmp(big.NewRat(1, 1)) != 0 {
		return nil, nil, false
	}
	if b.IsInt() && b.Sign() <= 0 {
		return nil, nil, false
	}
	w := c.Args[2]
	if astHasCall(w, "Hypergeometric1F1") {
		return nil, nil, false
	}
	syms := map[string]bool{}
	collectSymbolNames(w, syms)
	if !syms[variable] {
		return nil, nil, false
	}
	return a, w, true
}
