// Evaluation of the integrand in talg: trig elements per mode and the radical atoms.

package polynomial

import (
	"math/big"
	"strings"

	"ferratica/ast"
)

// ellipticAtom is one radical factor base^(r2/2), r2 odd, of the integrand.
type ellipticAtom struct {
	x    talg
	base ast.Expr
	r    *big.Rat
	r2   int
}

// ellipticEval evaluates the integrand in talg.
type ellipticEval struct {
	cx       *ekCtx
	variable string
	mode     ellipticMode
	argKey   string
	arg      ast.Expr
	atoms    []ellipticAtom
	inRad    bool
	steps    int
	// tCos selects t = cos u (cos -> t, sec -> 1/t) instead of t = sin u in ellipticModeT, the
	// two-radical route of integrate_trig_elliptic_tworad.go.
	tCos bool
}

func ratOfExpr(e ast.Expr) (*big.Rat, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return new(big.Rat).Set(n.Value), true
	case *ast.UnaryExpr:
		v, ok := ratOfExpr(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			return v.Neg(v), true
		}
		return v, ok
	case *ast.BinaryExpr:
		l, okL := ratOfExpr(n.Left)
		r, okR := ratOfExpr(n.Right)
		if !okL || !okR {
			return nil, false
		}
		switch n.Op {
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, false
			}
			return l.Quo(l, r), true
		case ast.BinaryMul:
			return l.Mul(l, r), true
		}
	}
	return nil, false
}

func (ev *ellipticEval) trigElement(name string) (talg, error) {
	cx := ev.cx
	_ = cx
	w := ekpW()
	oneMinus2w := ekwPoly(ekPoly{ekConst(1), ekConst(-2)})
	sc := func(c int64) talg {
		t := algZero()
		t[3] = ekwFromK(ekConst(c))
		return t
	}
	sinE, cosE := algZero(), algZero()
	if ev.mode == ellipticModeT {
		kept, recip := "sin", "csc"
		if ev.tCos {
			kept, recip = "cos", "sec"
		}
		switch name {
		case kept:
			return algFromKW(ekwPoly(ekpW())), nil
		case recip:
			return algInv(cx, algFromKW(ekwPoly(ekpW())))
		}
		return talg{}, errEllipticDecline
	}
	switch ev.mode {
	case ellipticModeCos:
		sinE, cosE = sc(2), algFromKW(oneMinus2w)
	case ellipticModeSin:
		sinE, cosE = algFromKW(oneMinus2w), sc(-2)
	case ellipticModeSq:
		sinE[1] = ekwOne()
		cosE[2] = ekwOne()
	default: // sin u = sigma (S + C), cos u = sigma (C - S), sigma = 1/sqrt(2) (ekSigma)
		sig := ekwFromK(ekSigma())
		sinE[1], sinE[2] = sig, sig
		cosE[1], cosE[2] = ekwNeg(sig), sig
	}
	_ = w
	switch name {
	case "sin":
		return sinE, nil
	case "cos":
		return cosE, nil
	case "tan", "cot", "sec", "csc":
		var num, den talg
		switch name {
		case "tan":
			num, den = sinE, cosE
		case "cot":
			num, den = cosE, sinE
		case "sec":
			num, den = algOne(), cosE
		default:
			num, den = algOne(), sinE
		}
		inv, err := algInv(cx, den)
		if err != nil {
			return talg{}, err
		}
		return algMul(cx, num, inv)
	}
	return talg{}, errEllipticDecline
}

func isTrigName(name string) bool {
	switch name {
	case "sin", "cos", "tan", "cot", "sec", "csc":
		return true
	}
	return false
}

// tval is a value of the integrand: a * prod_i sqrt(base_i)^rad[i]. An atom node base^(r2/2) is
// sqrt(base)^r2 exactly (z^(k/2) = (z^(1/2))^k for principal powers), so rad[i] counts every half power and
// the integer part base^((m-par)/2) of sqrt(base)^m is formed by the decomposition (ellipticDecompose,
// tworadDecompose) only after it has decided the mode on the odd atoms.
type tval struct {
	a   talg
	rad [ellipticMaxAtoms]int
}

func (ev *ellipticEval) eval(e ast.Expr) (tval, error) {
	cx := ev.cx
	_ = cx
	ev.steps++
	if ev.steps > 4000 {
		return tval{}, errEllipticDecline
	}
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return tval{algFromKW(ekwFromK(NewRationalConst(new(big.Rat).Set(n.Value)))), [ellipticMaxAtoms]int{}}, nil
	case *ast.Symbol:
		c, err := ekFromAST(cx, n, ev.variable)
		if err != nil {
			return tval{}, err
		}
		return tval{algFromKW(ekwFromK(c)), [ellipticMaxAtoms]int{}}, nil
	case *ast.UnaryExpr:
		v, err := ev.eval(n.Expr)
		if err != nil {
			return v, err
		}
		if n.Op == ast.UnaryMinus {
			return tval{algNeg(v.a), v.rad}, nil
		}
		return v, nil
	case *ast.CallExpr:
		if n.Callee == nil {
			return tval{}, errEllipticDecline
		}
		name := strings.ToLower(n.Callee.Name)
		if name == "sqrt" && len(n.Args) == 1 {
			return ev.radical(n.Args[0], big.NewRat(1, 2))
		}
		if !isTrigName(name) || len(n.Args) != 1 {
			return tval{}, errEllipticDecline
		}
		key := sfbpKey(n.Args[0])
		if ev.argKey == "" {
			ev.argKey, ev.arg = key, n.Args[0]
		} else if key != ev.argKey {
			return tval{}, errEllipticDecline
		}
		t, err := ev.trigElement(name)
		return tval{t, [ellipticMaxAtoms]int{}}, err
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			r, ok := ratOfExpr(n.Right)
			if !ok {
				return tval{}, errEllipticDecline
			}
			if r.IsInt() {
				if !r.Num().IsInt64() || r.Num().Int64() > ellipticMaxPower || r.Num().Int64() < -ellipticMaxPower {
					return tval{}, errEllipticDecline
				}
				k := int(r.Num().Int64())
				b, err := ev.eval(n.Left)
				if err != nil {
					return b, err
				}
				pw, err := algPow(cx, b.a, k)
				if err != nil {
					return tval{}, err
				}
				var sc [ellipticMaxAtoms]int
				for i := range sc {
					sc[i] = b.rad[i] * k
				}
				return tval{pw, sc}, nil
			}
			return ev.radical(n.Left, r)
		}
		l, err := ev.eval(n.Left)
		if err != nil {
			return l, err
		}
		r, err := ev.eval(n.Right)
		if err != nil {
			return r, err
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			rb := r.a
			if n.Op == ast.BinarySub {
				rb = algNeg(rb)
			}
			if l.a.isZero() {
				return tval{rb, r.rad}, nil
			}
			if rb.isZero() {
				return l, nil
			}
			if l.rad != r.rad {
				return tval{}, errEllipticDecline
			}
			s, err := algAdd(cx, l.a, rb)
			return tval{s, l.rad}, err
		case ast.BinaryMul:
			pr, err := algMul(cx, l.a, r.a)
			if err != nil {
				return tval{}, err
			}
			var sum [ellipticMaxAtoms]int
			for i := range sum {
				sum[i] = l.rad[i] + r.rad[i]
			}
			return tval{pr, sum}, nil
		case ast.BinaryDiv:
			inv, err := algInv(cx, r.a)
			if err != nil {
				return tval{}, err
			}
			pr, err := algMul(cx, l.a, inv)
			if err != nil {
				return tval{}, err
			}
			var diff [ellipticMaxAtoms]int
			for i := range diff {
				diff[i] = l.rad[i] - r.rad[i]
			}
			return tval{pr, diff}, nil
		}
	}
	return tval{}, errEllipticDecline
}

// radical evaluates base^r, r = r2/2 with r2 odd, as sqrt(base)^r2: the value is 1 and rad counts r2, so the
// integer power base^((r2-1)/2), an inversion through the norm over Q(parameters) when r2 < 0, is formed only
// for a mode the decomposition accepts (RUBI 4.7.6 sec(u)^(5/2)/(a+b*sec(u)+c*tan(u))^(5/2) spent minutes
// inverting a radicand in modes that then declined). The joint radical sqrt(prod base_i) is read at the end
// (ellipticDecompose).
func (ev *ellipticEval) radical(base ast.Expr, r *big.Rat) (tval, error) {
	cx := ev.cx
	_ = cx
	if ev.inRad || r.Denom().Cmp(big.NewInt(2)) != 0 || !r.Num().IsInt64() || len(ev.atoms) >= ellipticMaxAtoms {
		return tval{}, errEllipticDecline
	}
	ev.inRad = true
	x, err := ev.eval(base)
	ev.inRad = false
	if err != nil {
		return tval{}, err
	}
	if x.rad != ([ellipticMaxAtoms]int{}) || x.a.isZero() {
		return tval{}, errEllipticDecline
	}
	r2 := int(r.Num().Int64())
	ev.atoms = append(ev.atoms, ellipticAtom{x.a, cloneExprAST(base), new(big.Rat).Set(r), r2})
	var rad [ellipticMaxAtoms]int
	rad[len(ev.atoms)-1] = r2
	return tval{algOne(), rad}, nil
}

// ellipticParts is the decomposition computed from the integrand: integrand = lc * (F[0] + F[1] S +
// F[2] C + F[3] S C) * radExpr, where radExpr is sqrt(tAST) (or tAST^-1-free: see ellipticDecompose).
