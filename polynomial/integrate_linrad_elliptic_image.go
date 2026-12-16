package polynomial

// The Legendre image of the linear-radical elliptic route and the write-back (see integrate_linrad_elliptic.go).

import (
	"fmt"
	"os"

	"ferratica/ast"
)

const (
	lrThetaVar = "qth"
	lrSymM     = "zlrm"
	lrSymV     = "zlrv"
	lrSymP     = "zlrp"
)

// lrStandIn names a stand-in of K (a rational constant is passed to the engine directly).
type lrStandIn struct {
	name  string
	value lrs
}

func (pl *lrPlan) standIns() []lrStandIn {
	out := []lrStandIn{{lrSymM, pl.m}}
	if pl.quartic {
		out = append(out, lrStandIn{lrSymV, pl.winf})
	}
	for i, it := range pl.extra {
		out = append(out, lrStandIn{fmt.Sprintf("%s%d", lrSymP, i), pl.wOf(it.root)})
	}
	return out
}

func lrPowAST(base ast.Expr, n int) ast.Expr {
	if n == 0 {
		return sfbpOne()
	}
	return ast.NewPower(base, qInt(n))
}

// image is w^j * w^na (1-w)^nb (1-m w)^nc prod (w-w_p)^np (w-winf)^(-M) / sqrt(1 - m w), w = sin(theta)^2,
// with the stand-ins as symbols (or numbers when every stand-in is rational).
func (pl *lrPlan) image(j int, sins []lrStandIn) ast.Expr {
	w := ast.NewPower(ast.NewCall("sin", ast.NewVar(lrThetaVar)), qInt(2))
	return pl.imageWith(lrPowAST(cloneExprAST(w), j), sins)
}

// imageWith is image with the factor w^j replaced by mult (a polynomial in w = sin(theta)^2).
func (pl *lrPlan) imageWith(mult ast.Expr, sins []lrStandIn) ast.Expr {
	val := func(s lrStandIn) ast.Expr {
		if pl.numerics {
			return s.value.ast()
		}
		return ast.NewVar(s.name)
	}
	w := ast.NewPower(ast.NewCall("sin", ast.NewVar(lrThetaVar)), qInt(2))
	mA := val(sins[0])
	prod := ast.NewMul(mult, lrPowAST(cloneExprAST(w), pl.rad[0].n))
	mul := func(e ast.Expr) { prod = ast.NewMul(prod, e) }
	mul(lrPowAST(ast.NewSub(sfbpOne(), cloneExprAST(w)), pl.rad[1].n))
	oneMinusMw := ast.NewSub(sfbpOne(), ast.NewMul(cloneExprAST(mA), cloneExprAST(w)))
	mul(lrPowAST(cloneExprAST(oneMinusMw), pl.rad[2].n))
	k := 1
	if pl.quartic {
		k = 2
	}
	for i, it := range pl.extra {
		mul(lrPowAST(ast.NewSub(cloneExprAST(w), val(sins[k+i])), it.n))
	}
	if pl.quartic {
		mul(lrPowAST(ast.NewSub(cloneExprAST(w), val(sins[1])), -pl.exponentSum()))
	}
	return ast.NewDiv(prod, ast.NewCall("sqrt", oneMinusMw))
}

// engineSum is sum_j pi_j G_j(theta) with the stand-ins replaced by their values.
func (pl *lrPlan) engineSum(opts *IntegrateOptions) (ast.Expr, bool) {
	sins := pl.standIns()
	var params []string
	if !pl.numerics {
		for _, s := range sins {
			params = append(params, s.name)
		}
	}
	var total ast.Expr
	for j, pj := range pl.numerator() {
		if pj.isZero() {
			continue
		}
		ans, ok, _ := ellipticAnswerInMode(pl.image(j, sins), lrThetaVar, params, opts, ellipticModeSq)
		if !ok {
			if os.Getenv("BL_PREEXACT_DECISIONS") != "" {
				fmt.Fprintf(os.Stderr, "linrad-elliptic: engine declined on w^%d\n", j)
			}
			return nil, false
		}
		g, ok := sfbpParse(ans)
		if !ok {
			return nil, false
		}
		if !pl.numerics {
			for _, s := range sins {
				g = substituteSymbolAST(g, s.name, s.value.ast())
			}
		}
		term := ast.Expr(ast.NewMul(pj.ast(), g))
		if total == nil {
			total = term
		} else {
			total = ast.NewAdd(total, term)
		}
	}
	return total, total != nil
}

// lrRewriteTheta replaces sin(theta), cos(theta) and theta by the expressions of x.
func lrRewriteTheta(e ast.Expr, sinR, cosR, thR ast.Expr) ast.Expr {
	switch n := e.(type) {
	case *ast.Symbol:
		if n.Name == lrThetaVar {
			return cloneExprAST(thR)
		}
		return e
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			if a, ok := n.Args[0].(*ast.Symbol); ok && a.Name == lrThetaVar {
				switch n.Callee.Name {
				case "sin":
					return cloneExprAST(sinR)
				case "cos":
					return cloneExprAST(cosR)
				}
			}
		}
		args := make([]ast.Expr, len(n.Args))
		for i, a := range n.Args {
			args[i] = lrRewriteTheta(a, sinR, cosR, thR)
		}
		return &ast.CallExpr{Callee: n.Callee, Args: args}
	case *ast.BinaryExpr:
		return &ast.BinaryExpr{Op: n.Op, Left: lrRewriteTheta(n.Left, sinR, cosR, thR), Right: lrRewriteTheta(n.Right, sinR, cosR, thR)}
	case *ast.UnaryExpr:
		return &ast.UnaryExpr{Op: n.Op, Expr: lrRewriteTheta(n.Expr, sinR, cosR, thR)}
	}
	return e
}

// answer assembles EPS * C_tot * S * D^2 / (sqrt(w) sqrt(1-w) sqrt(1-m w)) * sum_j pi_j G_j(theta(x)).
func (pl *lrPlan) answer(variable string, opts *IntegrateOptions, canon, user ast.Expr) (ast.Expr, bool) {
	sum, ok := pl.engineSum(opts)
	if !ok {
		return nil, false
	}
	x := ast.NewVar(variable)
	wx := pl.wAST(x)
	sinR := ast.NewCall("sqrt", cloneExprAST(wx))
	cosR := ast.NewCall("sqrt", ast.NewSub(sfbpOne(), cloneExprAST(wx)))
	thR := ast.NewCall("arcsin", cloneExprAST(sinR))
	sum = lrRewriteTheta(sum, sinR, cosR, thR)
	ctot := lrDiv(lrMul(lrMul(lrInt(2), lrSub(lrMul(pl.alpha, pl.delta), lrMul(pl.beta, pl.gamma))), pl.constant()), pl.lambda())
	var s ast.Expr = sfbpOne()
	for _, it := range pl.rad {
		lin := lrAdd(it.f.u, lrMul(it.f.v, lrExpr(x)))
		s = ast.NewMul(s, ast.NewCall("sqrt", lin.ast()))
	}
	den := ast.NewMul(ast.NewMul(cloneExprAST(sinR), cloneExprAST(cosR)),
		ast.NewCall("sqrt", ast.NewSub(sfbpOne(), ast.NewMul(pl.m.ast(), cloneExprAST(wx)))))
	out := ast.Expr(ast.NewDiv(ast.NewMul(ast.NewMul(ctot.ast(), s), pl.dSquared(x)), den))
	out = ast.NewMul(out, sum)
	if pl.p.split {
		out = ast.NewMul(ast.NewDiv(cloneExprAST(user), cloneExprAST(canon)), out)
	}
	return out, true
}

// canonical is kappa * prod (u+vx)^q * P(x), the integrand with every radical principal.
func (pl *lrPlan) canonical(variable string) ast.Expr {
	x := lrExpr(ast.NewVar(variable))
	out := pl.p.kappa.ast()
	for _, f := range pl.p.factors {
		if f.q.Sign() == 0 {
			continue
		}
		lin := lrAdd(f.u, lrMul(f.v, x))
		out = ast.NewMul(out, ast.NewPower(lin.ast(), lrRatAST(f.q)))
	}
	var poly lrs = lrInt(0)
	for k, c := range pl.p.num {
		poly = lrAdd(poly, lrMul(c, lrPow(x, k)))
	}
	return ast.NewMul(out, poly.ast())
}
