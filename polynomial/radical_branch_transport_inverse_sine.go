package polynomial

// Inverse sines hide a square root (Ferratica-vaztl).
//
// Sources: R. M. Corless, D. J. Jeffrey, "The Unwinding Number", SIGSAM Bull. 30(2) (1996),
// Thm 5(b) p.31 and eq.(10) / Thm 2 p.30 (pdf/Corless_Jeffrey_The_Unwinding_Number_SIGSAM_Bulletin_1996.pdf);
// Trager, Integration of Algebraic Functions, App. A.1 p.290, which gives only a differential
// isomorphism between the merged and the original radical generators and says nothing about
// branches.
//
// The pipeline merges sqrt(x-1)*sqrt(-x-1) into one generator y = sqrt(1-x^2), and the algebraic
// core then writes arcsin(x), which presumes y is the PRINCIPAL sqrt of its radicand. On (-1,1)
// both radicands are negative, so sqrt(x-1)*sqrt(-x-1) = -sqrt(1-x^2) (K = -1 there) and the
// integrand is -1/sqrt(1-x^2), not arcsin'(x). The square-root transport
// (radical_branch_transport.go) repairs every sqrt of an answer, but arcsin(w) has none: its
// derivative w'/sqrt(1-w^2) carries the radical implicitly. This file exposes it.
//
// Exposure. For a site arcsin(w) whose implicit radicand M = 1 - w^2 is NOT an integrand radical
// (planSqrtTransport finds sqrt(M) = c * prod sqrt(P_i)), and whose principal value is not
// provably that product, the call is replaced, when the answer is affine in it, by
//
//	arctan(W / sqrt(Mn)),   W = w/c,  Mn = M/c^2,
//
// (and by -arctan(...) for arccos, the dropped pi/2 being constant). With t^2 = Mn,
// d/dx arctan(W/t) = W'/t using only the field identity t^2 = Mn, so it holds for either root
// t -> -t; and 1 + W^2/t^2 = 1/(c^2 t^2) never vanishes. Mn is exactly the product of the
// integrand radicands, so the ordinary transport rewrites sqrt(Mn) to +-prod sqrt(P_i) with no
// stray constant and the samples pick the sign. A non-affine site (arcsin(x)^2, x*arcsin(x)) is
// never rewritten: there the additive constant matters; it is guarded instead.
//
// Branch-exact sites are left alone. sqrt(M) = c * prod sqrt(P_i) holds for every complex x
// (so arcsin(w) is already right) when c is a positive rational number and either |S| = 1
// (Thm 5(b) with z1 = c^2 > 0: K(ln c^2 + ln P) = K(ln P) = 0, eq.(10)) or |S| = 2 with
// sqrtMergeIsBranchSafe (its own Thm 5 proof). Anything else (3+ factors, x or a parameter in c,
// c negative, no factors) is treated as not branch-exact: conservative, and the exposed form is
// correct regardless.
//
// Exactness on the real line (widening of the |S| >= 2 case). The repo's semantics are x real and
// parameters real, so "branch-exact" need only hold there. Thm 5(b) (p.31) with w = 1/2 and Thm 4
// (p.30): sqrt(prod P_i) = prod sqrt(P_i) * exp(pi*i*K(sum ln P_i)). At a real point where k of
// the P_i are negative (none zero), Im(sum ln P_i) = k*pi on the principal log, and eq.(6) gives
// K = floor((pi - k*pi)/(2*pi)) = floor((1-k)/2); the factor (-1)^K is 1 iff k mod 4 is 0 or 1.
// Multiplying by c^2 > 0 changes no argument. The signs of the P_i are constant on each open cell
// of a CAD of R^(params+1) for the numerators and denominators, and a real point where some P_j is
// negative has a neighbourhood meeting an open cell, so one exact sample per open cell decides
// every real point (at a zero of some P_i both sides are 0). See radicandsMergeExactlyOnReals.

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// inverseSineSite describes one arcsin/arccos call whose hidden radical needs transport.
type inverseSineSite struct {
	arccos      bool
	w           ast.Expr
	rewrite     sqrtTransportRewrite
	branchExact bool
}

// inverseSineCallArg returns the argument of a one-argument arcsin/asin/arccos/acos call that
// contains the variable.
func inverseSineCallArg(e ast.Expr, variable string) (arg ast.Expr, arccos, ok bool) {
	c, isCall := e.(*ast.CallExpr)
	if !isCall || c.Callee == nil || len(c.Args) != 1 {
		return nil, false, false
	}
	switch strings.ToLower(c.Callee.Name) {
	case "arcsin", "asin":
	case "arccos", "acos":
		arccos = true
	default:
		return nil, false, false
	}
	if !exprMentionsAny(c.Args[0], []string{variable}) {
		return nil, false, false
	}
	return c.Args[0], arccos, true
}

// inverseSineSiteFor decides whether the inverse sine of w needs transport against integrand iAST.
func inverseSineSiteFor(w ast.Expr, arccos bool, iAST ast.Expr, variable string, params []string) (inverseSineSite, bool) {
	radicand := ast.NewSub(ast.NewInteger(big.NewInt(1)), ast.NewPower(w, ast.NewInteger(big.NewInt(2))))
	plan, ok := planSqrtTransport(iAST, []ast.Expr{ast.NewCall("sqrt", radicand)}, nil, variable, params)
	if !ok || len(plan) != 1 || plan[0].coeff == nil {
		return inverseSineSite{}, false
	}
	return inverseSineSite{arccos: arccos, w: w, rewrite: plan[0], branchExact: inverseSineRewriteIsBranchExact(plan[0], variable, params)}, true
}

// inverseSineRewriteIsBranchExact: see the file header for the proof.
func inverseSineRewriteIsBranchExact(r sqrtTransportRewrite, variable string, params []string) bool {
	val, isConst := ratValueIfConstant(r.coeff)
	if !isConst || val == nil || val.Sign() <= 0 {
		return false
	}
	switch len(r.factors) {
	case 1:
		return true
	}
	if len(r.factors) >= 2 {
		if len(r.factors) == 2 && sqrtMergeIsBranchSafe(r.factors[0], r.factors[1], variable) {
			return true
		}
		return radicandsMergeExactlyOnReals(r.factors, variable, params)
	}
	return false
}

// radicandsMergeExactlyOnReals decides, exactly, whether sqrt(prod P_i) = prod sqrt(P_i) on
// principal branches for EVERY real x and every real parameter value: an open CAD of the
// numerators and denominators (open_cad.go) and, at each cell's rational sample, the number k of
// negative P_i must satisfy k mod 4 in {0, 1} (derivation in the file header). It proves
// exactness on the real line only, not off the real axis; the guard and the transport run their own
// numeric checks. A radicand that is not rational, a zero or unevaluable sample, or a CAD
// beyond its limits answers false (conservative).
func radicandsMergeExactlyOnReals(factors []ast.Expr, variable string, params []string) bool {
	var polys []*PolyMV
	used := map[string]bool{}
	for _, f := range factors {
		rf := sqrtRadicandRational(f, variable, params)
		if rf == nil || rf.Num == nil || rf.Den == nil {
			return false
		}
		for _, p := range []*PolyMV{rf.Num, rf.Den} {
			if p.IsConstant() {
				continue
			}
			polys = append(polys, p)
			for _, v := range collectPolyVariables(p) {
				used[v] = true
			}
		}
	}
	var vars []string
	for _, p := range params {
		if used[p] && p != variable {
			vars = append(vars, p)
		}
	}
	sort.Strings(vars)
	vars = append(vars, variable)
	var samples [][]*big.Rat
	if len(polys) == 0 {
		samples = [][]*big.Rat{make([]*big.Rat, len(vars))}
	} else {
		cells, ok := openCAD(polys, vars, defaultOpenCADLimits)
		if !ok {
			return false
		}
		for _, c := range cells {
			if len(c.sample) != len(vars) {
				return false
			}
			samples = append(samples, c.sample)
		}
	}
	for _, sample := range samples {
		k := 0
		for _, f := range factors {
			e := f
			for i, v := range vars {
				if sample[i] != nil {
					e = substituteSymbolAST(e, v, ast.NewNumberLiteral(new(big.Rat).Set(sample[i])))
				}
			}
			val, ok := evalNumericRationalConstant(e)
			if !ok || val == nil || val.Sign() == 0 {
				return false
			}
			if val.Sign() < 0 {
				k++
			}
		}
		if k%4 > 1 {
			return false
		}
	}
	return true
}

// inverseSineAffineRebuild copies e, replacing every qualifying linear site by its exposed form.
// linear means the expression's value enters the answer affinely with a variable-free coefficient.
func inverseSineAffineRebuild(e ast.Expr, linear bool, iAST ast.Expr, variable string, params []string, changed *bool) ast.Expr {
	free := func(x ast.Expr) bool { return !exprMentionsAny(x, []string{variable}) }
	switch t := e.(type) {
	case *ast.CallExpr:
		if w, arccos, ok := inverseSineCallArg(t, variable); ok && linear {
			if site, need := inverseSineSiteFor(w, arccos, iAST, variable, params); need && !site.branchExact {
				if exposed, okE := exposeInverseSineSite(site, variable, params); okE {
					*changed = true
					return exposed
				}
			}
		}
		args := make([]ast.Expr, len(t.Args))
		for i, a := range t.Args {
			args[i] = inverseSineAffineRebuild(a, false, iAST, variable, params, changed)
		}
		return &ast.CallExpr{Callee: t.Callee, Args: args}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: t.Op, Expr: inverseSineAffineRebuild(t.Expr, linear, iAST, variable, params, changed)}
	case *ast.BinaryExpr:
		var lin, rin bool
		switch t.Op {
		case ast.BinaryAdd, ast.BinarySub:
			lin, rin = linear, linear
		case ast.BinaryMul:
			lin, rin = linear && free(t.Right), linear && free(t.Left)
		case ast.BinaryDiv:
			lin = linear && free(t.Right)
		}
		return &ast.BinaryExpr{Op: t.Op,
			Left:  inverseSineAffineRebuild(t.Left, lin, iAST, variable, params, changed),
			Right: inverseSineAffineRebuild(t.Right, rin, iAST, variable, params, changed)}
	}
	return cloneExprAST(e)
}

// exposeInverseSineSite builds arctan(W/sqrt(Mn)) (negated for arccos) for a needed, branch-inexact site.
func exposeInverseSineSite(site inverseSineSite, variable string, params []string) (ast.Expr, bool) {
	w := sqrtRadicandRational(site.w, variable, params)
	m := sqrtRadicandRational(ast.NewSub(ast.NewInteger(big.NewInt(1)), ast.NewPower(site.w, ast.NewInteger(big.NewInt(2)))), variable, params)
	c := site.rewrite.coeff
	if w == nil || m == nil || c == nil || c.IsZero() {
		return nil, false
	}
	bigW := w.Div(c).Simplify()
	mn := m.Div(c.Mul(c)).Simplify()
	wAST, errW := parser.Parse(bigW.String())
	mAST, errM := parser.Parse(mn.String())
	if len(errW) > 0 || len(errM) > 0 || wAST == nil || mAST == nil {
		return nil, false
	}
	out := ast.Expr(ast.NewCall("arctan", ast.NewDiv(wAST, ast.NewCall("sqrt", mAST))))
	if site.arccos {
		out = &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: out}
	}
	return out, true
}

// exposeInverseSineRadicals returns a copy of aAST in which every affine, needed, branch-inexact
// inverse sine is replaced by its exposed arctan form. changed is false (and aAST returned
// as-is) when nothing was replaced.
func exposeInverseSineRadicals(aAST, iAST ast.Expr, variable string, params []string) (ast.Expr, bool) {
	if aAST == nil || iAST == nil || !inverseSineAppears(aAST, variable) {
		return aAST, false
	}
	changed := false
	out := inverseSineAffineRebuild(aAST, true, iAST, variable, params, &changed)
	if !changed {
		return aAST, false
	}
	return out, true
}

func inverseSineAppears(e ast.Expr, variable string) bool {
	found := false
	var walk func(ast.Expr)
	walk = func(x ast.Expr) {
		if found || x == nil {
			return
		}
		switch t := x.(type) {
		case *ast.CallExpr:
			if _, _, ok := inverseSineCallArg(t, variable); ok {
				found = true
				return
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		}
	}
	walk(e)
	return found
}

// answerHasBranchUnsafeInverseSine reports whether any inverse sine of the answer (in any position)
// needs transport and is not branch-exact.
func answerHasBranchUnsafeInverseSine(aAST, iAST ast.Expr, variable string, params []string) bool {
	unsafe := false
	var walk func(ast.Expr)
	walk = func(x ast.Expr) {
		if unsafe || x == nil {
			return
		}
		switch t := x.(type) {
		case *ast.CallExpr:
			if w, arccos, ok := inverseSineCallArg(t, variable); ok {
				if site, need := inverseSineSiteFor(w, arccos, iAST, variable, params); need && !site.branchExact {
					unsafe = true
					return
				}
			}
			for _, a := range t.Args {
				walk(a)
			}
		case *ast.UnaryExpr:
			walk(t.Expr)
		case *ast.BinaryExpr:
			walk(t.Left)
			walk(t.Right)
		}
	}
	walk(aAST)
	return unsafe
}

// guardBranchUnsafeInverseSineAnswer withholds an answer whose inverse sine hides a radical the
// transport could not repair, when the real axis refutes it. Declining is never a non-elementary
// verdict. Unreadable answers are left alone (declining to check is not a refutation).
func guardBranchUnsafeInverseSineAnswer(expr, variable string, outcome *IntegrationOutcome, err error) *IntegrationOutcome {
	if err != nil || outcome == nil || variable == "" {
		return outcome
	}
	formatted := strings.TrimSpace(outcome.Formatted)
	if formatted == "" || isNonElementaryOutputString(formatted) || formatted == UndecidedIntegralText ||
		containsNonParserDisplayNotation(formatted) {
		return outcome
	}
	aAST, errs := parser.Parse(formatted)
	if len(errs) > 0 || aAST == nil {
		return outcome
	}
	iAST, errs := parser.Parse(expr)
	if len(errs) > 0 || iAST == nil {
		return outcome
	}
	params := radicalTransportParams(variable, iAST, aAST)
	if !answerHasBranchUnsafeInverseSine(aAST, iAST, variable, params) {
		return outcome
	}
	if !realAxisRefutes(formatted, expr, variable, radicalTransportBindings(params)) {
		return outcome
	}
	reason := fmt.Sprintf(
		"the answer %s differs from the integrand at real x: its inverse sine hides sqrt(1-w^2), which equals the integrand's "+
			"radical product only up to the unwinding factor exp(pi*i*K) (Corless-Jeffrey Thm 5, p.31), and the radical transport "+
			"could not rewrite it, so no answer valid on every real interval was found (Ferratica-vaztl)", formatted)
	ver := newRefuted(fmt.Errorf("D(answer) != integrand on the real line"), "refuted on the real axis: "+reason)
	return &IntegrationOutcome{
		Expr:      expr,
		Variable:  variable,
		Formatted: UndecidedIntegralText,
		Status:    IntegrationStatusUnsupported,
		Semantics: IntegrationSemanticUnsupported,
		Certificate: &IntegrationCertificate{
			Engine:       "inverse-sine-branch",
			Method:       "inverse-sine-branch",
			Verified:     false,
			Verification: ver,
			Reason:       reason,
		},
	}
}
