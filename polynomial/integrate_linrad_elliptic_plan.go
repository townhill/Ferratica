package polynomial

// The Mobius chart of the linear-radical elliptic route (see integrate_linrad_elliptic.go): the choice of
// the branch points a, b, c, (d), the map w = (x-ra)(rb-rd)/((x-rd)(rb-ra)) and every constant it produces.

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

type lrItem struct {
	f    *lrFactor
	n    int // exponent of the linear form in R_tot = R*Q (integer)
	root lrs // -u/v
	c    lrs // alpha - root*gamma (e_d for the branch point d)
}

type lrPlan struct {
	p        *lrParsed
	rad      []*lrItem // a, b, c, (d)
	extra    []*lrItem
	quartic  bool
	ra, rb   lrs
	rc, rd   lrs
	alpha    lrs
	beta     lrs
	gamma    lrs
	delta    lrs
	m, winf  lrs
	numerics bool
}

func lrFloorHalf(k int64) int { // floor((k+1)/2)
	n := k + 1
	if n >= 0 {
		return int(n / 2)
	}
	return int(-((-n + 1) / 2))
}

func lrBuildPlan(p *lrParsed, rot int) (*lrPlan, bool) {
	pl := &lrPlan{p: p}
	for _, f := range p.factors {
		if f.q.Sign() == 0 {
			continue
		}
		it := &lrItem{f: f, root: lrDiv(lrNeg(f.u), f.v)}
		switch {
		case f.q.IsInt() && f.q.Num().IsInt64():
			it.n = int(f.q.Num().Int64())
			pl.extra = append(pl.extra, it)
		case f.q.Denom().Cmp(big.NewInt(2)) == 0 && f.q.Num().IsInt64():
			it.n = lrFloorHalf(f.q.Num().Int64())
			pl.rad = append(pl.rad, it)
		default:
			return nil, false
		}
	}
	if len(pl.rad) != 3 && len(pl.rad) != 4 {
		return nil, false
	}
	if len(pl.extra) > 3 {
		return nil, false
	}
	pl.sortRadicals()
	if rot > 0 {
		n := len(pl.rad)
		rotated := append(append([]*lrItem{}, pl.rad[rot%n:]...), pl.rad[:rot%n]...)
		pl.rad = rotated
	}
	pl.quartic = len(pl.rad) == 4
	pl.setChart()
	return pl, true
}

// sortRadicals orders rational branch points increasingly (m in (0,1), w in [0,1] between a and b).
func (pl *lrPlan) sortRadicals() {
	for _, it := range pl.rad {
		if !it.root.isRat() {
			return
		}
	}
	sort.SliceStable(pl.rad, func(i, j int) bool { return pl.rad[i].root.r.Cmp(pl.rad[j].root.r) < 0 })
}

func (pl *lrPlan) setChart() {
	pl.ra, pl.rb, pl.rc = pl.rad[0].root, pl.rad[1].root, pl.rad[2].root
	rba := lrSub(pl.rb, pl.ra)
	if !pl.quartic {
		pl.alpha, pl.beta, pl.gamma, pl.delta = rba, pl.ra, lrInt(0), lrInt(1)
		pl.m = lrDiv(rba, lrSub(pl.rc, pl.ra))
	} else {
		pl.rd = pl.rad[3].root
		rbd := lrSub(pl.rb, pl.rd)
		pl.alpha = lrMul(pl.rd, rba)
		pl.beta = lrNeg(lrMul(pl.ra, rbd))
		pl.gamma = rba
		pl.delta = lrNeg(rbd)
		pl.m = lrDiv(lrMul(lrSub(pl.rc, pl.rd), rba), lrMul(lrSub(pl.rc, pl.ra), rbd))
		pl.winf = lrDiv(rbd, rba)
	}
	all := append(append([]*lrItem{}, pl.rad...), pl.extra...)
	for i, it := range all {
		if pl.quartic && i == 3 {
			it.c = lrMul(lrSub(pl.rd, pl.ra), lrSub(pl.rb, pl.rd)) // e_d = beta - rd*delta
			continue
		}
		it.c = lrSub(pl.alpha, lrMul(it.root, pl.gamma))
	}
	pl.numerics = pl.m.isRat() && (!pl.quartic || pl.winf.isRat())
	for _, it := range pl.extra {
		pl.numerics = pl.numerics && pl.wOf(it.root).isRat()
	}
}

// wOf is w(r), the image of the point r.
func (pl *lrPlan) wOf(r lrs) lrs {
	if !pl.quartic {
		return lrDiv(lrSub(r, pl.ra), lrSub(pl.rb, pl.ra))
	}
	return lrDiv(lrMul(lrSub(r, pl.ra), lrSub(pl.rb, pl.rd)), lrMul(lrSub(r, pl.rd), lrSub(pl.rb, pl.ra)))
}

// exponentSum is M = N + sum of all integer exponents of linear forms (the power of D).
func (pl *lrPlan) exponentSum() int {
	m := len(pl.p.num) - 1
	for _, it := range pl.rad {
		m += it.n
	}
	for _, it := range pl.extra {
		m += it.n
	}
	return m
}

// constant is K_c: every x-free factor produced by the chart.
func (pl *lrPlan) constant() lrs {
	k := pl.p.kappa
	all := append(append([]*lrItem{}, pl.rad...), pl.extra...)
	for _, it := range all {
		k = lrMul(k, lrPow(lrMul(it.f.v, it.c), it.n))
	}
	k = lrMul(k, lrPow(lrInt(-1), pl.rad[1].n))
	k = lrMul(k, lrPow(lrNeg(lrDiv(lrInt(1), pl.m)), pl.rad[2].n))
	if pl.quartic {
		k = lrMul(k, lrPow(pl.gamma, -pl.exponentSum()))
	}
	return k
}

// lambda is Lambda' with Q(x(w)) D^4 = Lambda' w (1-w)(1-m w).
func (pl *lrPlan) lambda() lrs {
	l := lrInt(1)
	for i, it := range pl.rad {
		l = lrMul(l, lrMul(it.f.v, it.c))
		_ = i
	}
	return lrDiv(l, pl.m)
}

// numerator is P_w(w) = sum_k p_k (alpha w + beta)^k (gamma w + delta)^(N-k).
func (pl *lrPlan) numerator() lrPoly {
	nn := len(pl.p.num) - 1
	aw := lrPoly{pl.beta, pl.alpha}
	gw := lrPoly{pl.delta, pl.gamma}
	var out lrPoly
	for k, pk := range pl.p.num {
		term := lrPolyMul(lrPolyPow(aw, k), lrPolyPow(gw, nn-k))
		out = lrPolyAdd(out, lrPolyScale(term, pk))
	}
	return out
}

// dSquared is D(w(x))^2 as an expression of x: D = (rb-rd)(rd-ra)/(x-rd).
func (pl *lrPlan) dSquared(x ast.Expr) ast.Expr {
	if !pl.quartic {
		return sfbpOne()
	}
	num := lrMul(lrSub(pl.rb, pl.rd), lrSub(pl.rd, pl.ra))
	d := ast.NewDiv(num.ast(), ast.NewSub(cloneExprAST(x), pl.rd.ast()))
	return ast.NewPower(d, qInt(2))
}

func (pl *lrPlan) wAST(x ast.Expr) ast.Expr {
	if !pl.quartic {
		return ast.NewDiv(ast.NewSub(cloneExprAST(x), pl.ra.ast()), lrSub(pl.rb, pl.ra).ast())
	}
	num := ast.NewMul(ast.NewSub(cloneExprAST(x), pl.ra.ast()), lrSub(pl.rb, pl.rd).ast())
	den := ast.NewMul(ast.NewSub(cloneExprAST(x), pl.rd.ast()), lrSub(pl.rb, pl.ra).ast())
	return ast.NewDiv(num, den)
}
