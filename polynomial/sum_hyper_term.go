package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// This file reads a summand as a sum of hypergeometric terms in the summation index k, for the
// sum command (sum_closed_form.go). A term t(k) is hypergeometric when t(k+1)/t(k) is a rational
// function of k (Modern Computer Algebra, Section 23.4). The terms read here are products of
//
//   - a rational function of k,
//   - powers c^(p*k) of a constant c, with p an integer,
//   - factorial(a*k + b), with integers a > 0 and b,
//   - binomial(a*k + b, g*k + d), with integers a, g >= 0 and d,
//
// and their integer powers. Two terms are similar when their quotient is a rational function of
// k; similar terms are collected into one class r(k)*H(k), with r rational and H (the kernel) a
// product of the last three kinds. Gosper's algorithm runs on each class separately.

// sumMaxTerms bounds the number of terms a summand is expanded into.
const sumMaxTerms = 256

// sumMaxShift bounds the integer offset b of factorial(a*k + b) and the fixed lower index m of
// binomial(top, m): the offset is multiplied out into the rational part.
const sumMaxShift = 256

// sumNormalizer rewrites a summand into the shape the decomposition reads. Every subexpression
// that is free of k and is not a rational function of the symbols (sqrt(2), pi, exp(a), 2^n) is
// replaced by a fresh symbol, so that all later arithmetic is exact arithmetic of rational
// functions. An identity proved with the fresh symbol holds for every value of it, hence for the
// constant it stands for; only a decision about its value (is it zero, is it below 1 in absolute
// value) needs the constant itself, and that is made numerically with a wide margin or not at all.
type sumNormalizer struct {
	k          string
	taken      map[string]bool   // symbols of the input
	opaqueSym  map[string]string // constant text -> fresh symbol
	opaqueText map[string]string // fresh symbol -> constant text
}

func newSumNormalizer(k string, exprs ...ast.Expr) *sumNormalizer {
	z := &sumNormalizer{k: k, taken: map[string]bool{k: true}, opaqueSym: map[string]string{}, opaqueText: map[string]string{}}
	for _, e := range exprs {
		sumCollectSymbols(e, z.taken)
	}
	return z
}

func sumCollectSymbols(e ast.Expr, into map[string]bool) {
	switch n := e.(type) {
	case *ast.Symbol:
		into[n.Name] = true
	case *ast.UnaryExpr:
		sumCollectSymbols(n.Expr, into)
	case *ast.BinaryExpr:
		sumCollectSymbols(n.Left, into)
		sumCollectSymbols(n.Right, into)
	case *ast.CallExpr:
		for _, a := range n.Args {
			sumCollectSymbols(a, into)
		}
	}
}

// freshSymbol returns a symbol that does not occur in the input.
func (z *sumNormalizer) freshSymbol(prefix string) string {
	for i := 1; ; i++ {
		name := fmt.Sprintf("%s%d", prefix, i)
		if !z.taken[name] {
			z.taken[name] = true
			return name
		}
	}
}

// sumPlainRational reads e as a rational function of its symbols, and reports whether it is
// one: no extension of the field was needed, and it does not mention the constants e and pi,
// which the field builder would otherwise take for free parameters.
func sumPlainRational(e ast.Expr, k string) (*RationalFunc, bool) {
	syms := map[string]bool{}
	sumCollectSymbols(e, syms)
	if syms["e"] || syms["pi"] || syms["i"] {
		return nil, false
	}
	if !sumRationalSyntax(e) {
		return nil, false
	}
	rf, builder, err := parseStandaloneRational(ast.Format(e), k)
	if err != nil || rf == nil {
		return nil, false
	}
	if builder != nil && builder.Field != nil && len(builder.Field.Extensions) > 0 {
		return nil, false
	}
	return rf.Simplify(), true
}

// sumRationalSyntax reports whether e is built from numbers and symbols by the four operations
// and integer powers alone. The field builder accepts more without an extension (2^n is a
// constant for it when n is not the variable), so its verdict alone does not make e rational.
func sumRationalSyntax(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	case *ast.UnaryExpr:
		return sumRationalSyntax(n.Expr)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			v, ok := evalNumericRationalConstant(n.Right)
			return ok && v.IsInt() && sumRationalSyntax(n.Left)
		}
		return sumRationalSyntax(n.Left) && sumRationalSyntax(n.Right)
	}
	return false
}

// constant returns e, which is free of k, unchanged when it is a rational function of the
// symbols, and the fresh symbol that stands for it otherwise.
func (z *sumNormalizer) constant(e ast.Expr) (ast.Expr, error) {
	syms := map[string]bool{}
	sumCollectSymbols(e, syms)
	if syms["i"] {
		return nil, fmt.Errorf("a summand with the imaginary unit is not supported")
	}
	if _, ok := sumPlainRational(e, z.k); ok {
		return e, nil
	}
	text := ast.Format(e)
	if sym, ok := z.opaqueSym[text]; ok {
		return ast.NewVariable(sym), nil
	}
	sym := z.freshSymbol("sumconst")
	z.opaqueSym[text], z.opaqueText[sym] = sym, text
	return ast.NewVariable(sym), nil
}

// sumAffine reads e as slope*k + rest, with a rational number slope and rest free of k.
func sumAffine(e ast.Expr, k string) (slope *big.Rat, rest *RationalFunc, err error) {
	rf, ok := sumPlainRational(e, k)
	if !ok {
		return nil, nil, fmt.Errorf("%s is not a polynomial of degree one in %s", ast.Format(e), k)
	}
	shifted, err := algorithmHyperShiftRationalFunc(rf, k, 1)
	if err != nil {
		return nil, nil, err
	}
	slope, ok = algorithmHyperConstantRat(shifted.Sub(rf).Simplify())
	if !ok {
		return nil, nil, fmt.Errorf("%s is not a polynomial of degree one in %s", ast.Format(e), k)
	}
	kRF := NewRationalFunc(NewPolyVar(k), polyOne)
	rest = rf.Sub(kRF.Mul(NewRationalConst(slope))).Simplify()
	if rationalFuncDependsOnVar(rest, k) {
		return nil, nil, fmt.Errorf("%s is not a polynomial of degree one in %s", ast.Format(e), k)
	}
	return slope, rest, nil
}

func sumIntLiteral(v int64) ast.Expr {
	return ast.NewNumberLiteral(big.NewRat(v, 1))
}

// sumScaledIndex returns the expression slope*k, written k, -k or slope*k.
func sumScaledIndex(slope int, k string) ast.Expr {
	switch slope {
	case 1:
		return ast.NewVariable(k)
	case -1:
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: ast.NewVariable(k)}
	}
	return ast.NewMul(sumIntLiteral(int64(slope)), ast.NewVariable(k))
}

func sumSmallInt(r *big.Rat, bound int64) (int, bool) {
	if r == nil || !r.IsInt() || !r.Num().IsInt64() {
		return 0, false
	}
	v := r.Num().Int64()
	if v > bound || v < -bound {
		return 0, false
	}
	return int(v), true
}

// normalize rewrites the summand; see sumNormalizer.
func (z *sumNormalizer) normalize(e ast.Expr) (ast.Expr, error) {
	if !containsVariable(e, z.k) {
		return z.constant(e)
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return n, nil
	case *ast.UnaryExpr:
		inner, err := z.normalize(n.Expr)
		if err != nil {
			return nil, err
		}
		return &ast.UnaryExpr{Op: n.Op, Expr: inner}, nil
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			if !containsVariable(n.Right, z.k) {
				v, ok := evalNumericRationalConstant(n.Right)
				if !ok {
					return nil, fmt.Errorf("the power %s, whose exponent is not an integer, is not a hypergeometric term in %s", ast.Format(n), z.k)
				}
				if _, ok := sumSmallInt(v, 64); !ok {
					return nil, fmt.Errorf("the power %s, whose exponent is not a small integer, is not a hypergeometric term in %s", ast.Format(n), z.k)
				}
				base, err := z.normalize(n.Left)
				if err != nil {
					return nil, err
				}
				return ast.NewPower(base, ast.NewNumberLiteral(v)), nil
			}
			if containsVariable(n.Left, z.k) {
				return nil, fmt.Errorf("%s has %s in both base and exponent, so it is not a hypergeometric term", ast.Format(n), z.k)
			}
			return z.exponential(n.Left, n.Right)
		}
		left, err := z.normalize(n.Left)
		if err != nil {
			return nil, err
		}
		right, err := z.normalize(n.Right)
		if err != nil {
			return nil, err
		}
		return &ast.BinaryExpr{Op: n.Op, Left: left, Right: right}, nil
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = strings.ToLower(strings.TrimSpace(n.Callee.Name))
		}
		switch {
		case name == "exp" && len(n.Args) == 1:
			return z.exponential(ast.NewVariable("e"), n.Args[0])
		case name == "factorial" && len(n.Args) == 1:
			slope, rest, err := sumAffine(n.Args[0], z.k)
			if err != nil {
				return nil, err
			}
			a, okA := sumSmallInt(slope, 64)
			b, okB := algorithmHyperConstantRat(rest)
			if !okA || a <= 0 || !okB || !b.IsInt() {
				return nil, fmt.Errorf("%s is supported only for an argument a*%s + b with integers a > 0 and b", ast.Format(n), z.k)
			}
			if _, ok := sumSmallInt(b, sumMaxShift); !ok {
				return nil, fmt.Errorf("the offset in %s is too large", ast.Format(n))
			}
			return ast.NewCall("factorial", n.Args[0]), nil
		case (name == "binomial" || name == "binom" || name == "choose") && len(n.Args) == 2:
			if _, _, err := sumAffine(n.Args[0], z.k); err != nil {
				return nil, err
			}
			slope, rest, err := sumAffine(n.Args[1], z.k)
			if err != nil {
				return nil, err
			}
			g, okG := sumSmallInt(slope, 64)
			d, okD := algorithmHyperConstantRat(rest)
			if !okG || g < 0 || !okD || !d.IsInt() {
				return nil, fmt.Errorf("%s is supported only for a lower index g*%s + d with integers g >= 0 and d", ast.Format(n), z.k)
			}
			if _, ok := sumSmallInt(d, sumMaxShift); !ok {
				return nil, fmt.Errorf("the offset in %s is too large", ast.Format(n))
			}
			return ast.NewCall("binomial", n.Args[0], n.Args[1]), nil
		}
		return nil, fmt.Errorf("%s is not a hypergeometric term in %s", ast.Format(n), z.k)
	}
	return nil, fmt.Errorf("%s is not a hypergeometric term in %s", ast.Format(e), z.k)
}

// exponential rewrites base^expo, with expo = (p/d)*k + b, as
//
//	(base^(1/d))^(p*k) * base^b.
//
// For an integer p, (z^a)^p = exp(a*log z)^p = exp(p*a*log z) = z^(a*p) on the principal branch,
// for every nonzero z and every a, so the first factor is exact; z^(u+v) = z^u * z^v gives the
// second. The constants of both factors are free of k.
func (z *sumNormalizer) exponential(base, expo ast.Expr) (ast.Expr, error) {
	shown := ast.Format(expo)
	slope, rest, err := sumAffine(expo, z.k)
	if err != nil {
		return nil, fmt.Errorf("the exponent %s is not a polynomial of degree one in %s, so the power is not a hypergeometric term", shown, z.k)
	}
	if v, ok := evalNumericRationalConstant(base); ok && v.Sign() == 0 {
		return nil, fmt.Errorf("a power of zero with %s in the exponent is not supported", z.k)
	}
	p, okP := sumSmallInt(new(big.Rat).SetInt(slope.Num()), 64)
	d, okD := sumSmallInt(new(big.Rat).SetInt(slope.Denom()), 64)
	if !okP || !okD || p == 0 {
		return nil, fmt.Errorf("the exponent %s is not supported", shown)
	}
	power := func(exponent ast.Expr) ast.Expr {
		return ast.NewPower(base, exponent)
	}
	root := base
	if d != 1 {
		root = power(ast.NewNumberLiteral(big.NewRat(1, int64(d))))
	}
	rootConst, err := z.constant(root)
	if err != nil {
		return nil, err
	}
	out := ast.Expr(ast.NewPower(rootConst, sumScaledIndex(p, z.k)))
	if !rest.IsZero() {
		restAST, err := parseStandaloneExpr(rest.String())
		if err != nil {
			return nil, err
		}
		factor, err := z.constant(power(restAST))
		if err != nil {
			return nil, err
		}
		out = ast.NewMul(out, factor)
	}
	return out, nil
}

// restore replaces the fresh symbols in text by the constants they stand for.
func (z *sumNormalizer) restore(text string) string {
	if len(z.opaqueText) == 0 {
		return text
	}
	bindings := make(map[string]string, len(z.opaqueText))
	for sym, constant := range z.opaqueText {
		bindings[sym] = "(" + constant + ")"
	}
	if out, err := SubsExprString(text, bindings); err == nil {
		return out
	}
	return text
}

// sumExpAtom is the factor base^(slope*k) of a kernel as the input wrote it, for printing.
type sumExpAtom struct {
	base  ast.Expr
	slope int
}

// sumBinomAtom is binomial(alpha*k + beta, gamma*k + delta)^mult, gamma > 0.
type sumBinomAtom struct {
	alpha        int
	beta         *RationalFunc // free of k
	gamma, delta int
	mult         int
	top, bottom  ast.Expr
}

// sumKernel is the part of a hypergeometric term that is not rational in k:
//
//	base^k * prod factorial(a*k)^facts[a] * prod binomial(...)^mult.
type sumKernel struct {
	base   *RationalFunc // free of k
	exps   []sumExpAtom
	facts  map[int]int
	binoms []sumBinomAtom
}

func sumUnitKernel() *sumKernel {
	return &sumKernel{base: rationalOne, facts: map[int]int{}}
}

func (h *sumKernel) hasAtoms() bool {
	return len(h.facts) > 0 || len(h.binoms) > 0
}

// isUnit reports whether the kernel is the constant 1.
func (h *sumKernel) isUnit() bool {
	return !h.hasAtoms() && h.base.Sub(rationalOne).Simplify().IsZero()
}

func (h *sumKernel) clean() *sumKernel {
	h.base = h.base.Simplify()
	for a, m := range h.facts {
		if m == 0 {
			delete(h.facts, a)
		}
	}
	kept := h.binoms[:0]
	for _, b := range h.binoms {
		if b.mult != 0 {
			kept = append(kept, b)
		}
	}
	h.binoms = kept
	sort.SliceStable(h.binoms, func(i, j int) bool { return h.binoms[i].key() < h.binoms[j].key() })
	exps := h.exps[:0]
	for _, e := range h.exps {
		if e.slope != 0 {
			exps = append(exps, e)
		}
	}
	h.exps = exps
	return h
}

func (b sumBinomAtom) key() string {
	return fmt.Sprintf("%d|%s|%d|%d", b.alpha, b.beta.CanonicalKey(), b.gamma, b.delta)
}

func (h *sumKernel) key() string {
	var sb strings.Builder
	sb.WriteString(h.base.CanonicalKey())
	as := make([]int, 0, len(h.facts))
	for a := range h.facts {
		as = append(as, a)
	}
	sort.Ints(as)
	for _, a := range as {
		fmt.Fprintf(&sb, ";f%d^%d", a, h.facts[a])
	}
	for _, b := range h.binoms {
		fmt.Fprintf(&sb, ";b%s^%d", b.key(), b.mult)
	}
	return sb.String()
}

func (h *sumKernel) pow(n int) *sumKernel {
	out := &sumKernel{base: rationalFuncPow(h.base, n), facts: map[int]int{}}
	for _, e := range h.exps {
		out.exps = append(out.exps, sumExpAtom{base: e.base, slope: e.slope * n})
	}
	for a, m := range h.facts {
		out.facts[a] = m * n
	}
	for _, b := range h.binoms {
		b.mult *= n
		out.binoms = append(out.binoms, b)
	}
	return out.clean()
}

func (h *sumKernel) mul(o *sumKernel) *sumKernel {
	out := &sumKernel{base: h.base.Mul(o.base), facts: map[int]int{}}
	addExp := func(e sumExpAtom) {
		text := ast.Format(e.base)
		for i := range out.exps {
			if ast.Format(out.exps[i].base) == text {
				out.exps[i].slope += e.slope
				return
			}
		}
		out.exps = append(out.exps, e)
	}
	addBinom := func(b sumBinomAtom) {
		for i := range out.binoms {
			if out.binoms[i].key() == b.key() {
				out.binoms[i].mult += b.mult
				return
			}
		}
		out.binoms = append(out.binoms, b)
	}
	for _, src := range []*sumKernel{h, o} {
		for _, e := range src.exps {
			addExp(e)
		}
		for a, m := range src.facts {
			out.facts[a] += m
		}
		for _, b := range src.binoms {
			addBinom(b)
		}
	}
	return out.clean()
}

// ratio returns H(k+1)/H(k), a rational function of k.
func (h *sumKernel) ratio(k string) *RationalFunc {
	kRF := NewRationalFunc(NewPolyVar(k), polyOne)
	out := h.base
	for a, m := range h.facts {
		arg := kRF.Mul(NewRationalConst(big.NewRat(int64(a), 1)))
		out = out.Mul(rationalFuncPow(wzFactorialShiftRatio(arg, a), m))
	}
	for _, b := range h.binoms {
		top := kRF.Mul(NewRationalConst(big.NewRat(int64(b.alpha), 1))).Add(b.beta)
		bottom := kRF.Mul(NewRationalConst(big.NewRat(int64(b.gamma), 1))).Add(NewRationalConst(big.NewRat(int64(b.delta), 1)))
		step := wzFactorialShiftRatio(top, b.alpha).
			Div(wzFactorialShiftRatio(bottom, b.gamma)).
			Div(wzFactorialShiftRatio(top.Sub(bottom), b.alpha-b.gamma))
		out = out.Mul(rationalFuncPow(step, b.mult))
	}
	return out.Simplify()
}

// display returns the kernel as an expression in k, in the input's own spelling.
func (h *sumKernel) display(k string) ast.Expr {
	var out, den ast.Expr
	mul := func(f ast.Expr, m int) {
		into := &out
		if m < 0 {
			into, m = &den, -m
		}
		if m != 1 {
			f = ast.NewPower(f, sumIntLiteral(int64(m)))
		}
		if *into == nil {
			*into = f
		} else {
			*into = ast.NewMul(*into, f)
		}
	}
	for _, e := range h.exps {
		mul(ast.NewPower(e.base, sumScaledIndex(e.slope, k)), 1)
	}
	as := make([]int, 0, len(h.facts))
	for a := range h.facts {
		as = append(as, a)
	}
	sort.Ints(as)
	for _, a := range as {
		mul(ast.NewCall("factorial", sumScaledIndex(a, k)), h.facts[a])
	}
	for _, b := range h.binoms {
		mul(ast.NewCall("binomial", b.top, b.bottom), b.mult)
	}
	if out == nil {
		out = sumIntLiteral(1)
	}
	if den != nil {
		return ast.NewDiv(out, den)
	}
	return out
}

// checkDomain reports why the kernel's shift relation H(k+1) = ratio(k)*H(k) may fail at an
// integer k >= lo, or nil when it holds there for every value of the parameters.
//
// factorial(a*k) needs a*k >= 0. For a binomial with lower index j = g*k + d >= 0, read as the
// polynomial C(x, j) = x(x-1)...(x-j+1)/j! in its upper index x, the relation cleared of
// denominators is an identity of polynomials in the parameters. Its denominator is
//
//	prod_{i=1..g} (j+i) * prod_{i=1..a-g} (x-j+i)   (a >= g),
//
// times prod_{i=0..-a-1} (x-i) when a < 0. For 0 <= a <= g only the factors j+i > 0 occur, so the
// relation holds whatever the parameters. Otherwise it is accepted only when the upper index has
// no parameter and x >= j >= 0 at lo, which then holds from lo on and makes every factor positive.
// A binomial in a denominator needs the second case, where it does not vanish.
func (h *sumKernel) checkDomain(lo int64) error {
	if len(h.facts) > 0 && lo < 0 {
		return fmt.Errorf("a factorial summand needs a lower limit that is not negative")
	}
	for _, b := range h.binoms {
		if int64(b.gamma)*lo+int64(b.delta) < 0 {
			return fmt.Errorf("the lower index of binomial(%s, %s) is negative at the lower limit", ast.Format(b.top), ast.Format(b.bottom))
		}
		if b.mult > 0 && b.alpha >= 0 && b.alpha <= b.gamma {
			continue
		}
		beta, ok := algorithmHyperConstantRat(b.beta)
		if ok && beta.IsInt() && b.alpha >= b.gamma {
			top := new(big.Int).Add(beta.Num(), big.NewInt(int64(b.alpha)*lo))
			if top.Cmp(big.NewInt(int64(b.gamma)*lo+int64(b.delta))) >= 0 {
				continue
			}
		}
		return fmt.Errorf("binomial(%s, %s) is not supported in this position", ast.Format(b.top), ast.Format(b.bottom))
	}
	return nil
}

// sumTerm is coeff(k) * kernel(k).
type sumTerm struct {
	coeff  *RationalFunc
	kernel *sumKernel
}

// sumDecompose expands a normalized summand into hypergeometric terms.
func sumDecompose(e ast.Expr, k string) ([]sumTerm, error) {
	if rf, ok := sumPlainRational(e, k); ok {
		return []sumTerm{{coeff: rf, kernel: sumUnitKernel()}}, nil
	}
	kRF := NewRationalFunc(NewPolyVar(k), polyOne)
	scaled := func(slope int) *RationalFunc {
		return kRF.Mul(NewRationalConst(big.NewRat(int64(slope), 1)))
	}
	switch n := e.(type) {
	case *ast.UnaryExpr:
		terms, err := sumDecompose(n.Expr, k)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			for i := range terms {
				terms[i].coeff = terms[i].coeff.Neg()
			}
		}
		return terms, nil
	case *ast.BinaryExpr:
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub:
			left, err := sumDecompose(n.Left, k)
			if err != nil {
				return nil, err
			}
			right, err := sumDecompose(n.Right, k)
			if err != nil {
				return nil, err
			}
			if n.Op == ast.BinarySub {
				for i := range right {
					right[i].coeff = right[i].coeff.Neg()
				}
			}
			return sumCheckSize(append(left, right...))
		case ast.BinaryMul, ast.BinaryDiv:
			left, err := sumDecompose(n.Left, k)
			if err != nil {
				return nil, err
			}
			right, err := sumDecompose(n.Right, k)
			if err != nil {
				return nil, err
			}
			if n.Op == ast.BinaryDiv {
				right = sumCollect(right)
				if len(right) != 1 {
					return nil, fmt.Errorf("a quotient by the sum %s of different hypergeometric terms is not a hypergeometric term", ast.Format(n.Right))
				}
				right[0] = sumTerm{coeff: right[0].coeff.Inv(), kernel: right[0].kernel.pow(-1)}
			}
			return sumProduct(left, right)
		case ast.BinaryPow:
			if !containsVariable(n.Right, k) {
				v, _ := evalNumericRationalConstant(n.Right)
				power, ok := sumSmallInt(v, 64)
				if !ok {
					return nil, fmt.Errorf("unsupported power %s", ast.Format(n))
				}
				base, err := sumDecompose(n.Left, k)
				if err != nil {
					return nil, err
				}
				base = sumCollect(base)
				if len(base) == 1 {
					return []sumTerm{{coeff: rationalFuncPow(base[0].coeff, power), kernel: base[0].kernel.pow(power)}}, nil
				}
				if power < 0 {
					return nil, fmt.Errorf("a negative power of the sum %s of different hypergeometric terms is not a hypergeometric term", ast.Format(n.Left))
				}
				out := []sumTerm{{coeff: rationalOne, kernel: sumUnitKernel()}}
				for i := 0; i < power; i++ {
					if out, err = sumProduct(out, base); err != nil {
						return nil, err
					}
				}
				return out, nil
			}
			// base^(p*k), as the normalizer wrote it.
			c, ok := sumPlainRational(n.Left, k)
			if !ok || rationalFuncDependsOnVar(c, k) || c.IsZero() {
				return nil, fmt.Errorf("unsupported power %s", ast.Format(n))
			}
			slope, rest, err := sumAffine(n.Right, k)
			if err != nil {
				return nil, err
			}
			p, ok := sumSmallInt(slope, 64)
			if !ok || p == 0 || !rest.IsZero() {
				return nil, fmt.Errorf("unsupported power %s", ast.Format(n))
			}
			kernel := sumUnitKernel()
			kernel.base = rationalFuncPow(c, p)
			kernel.exps = []sumExpAtom{{base: n.Left, slope: p}}
			return []sumTerm{{coeff: rationalOne, kernel: kernel.clean()}}, nil
		}
	case *ast.CallExpr:
		name := ""
		if n.Callee != nil {
			name = n.Callee.Name
		}
		switch {
		case name == "factorial" && len(n.Args) == 1:
			slope, rest, err := sumAffine(n.Args[0], k)
			if err != nil {
				return nil, err
			}
			a, okA := sumSmallInt(slope, 64)
			bRat, okB := algorithmHyperConstantRat(rest)
			b, okS := sumSmallInt(bRat, sumMaxShift)
			if !okA || a <= 0 || !okB || !okS {
				return nil, fmt.Errorf("unsupported %s", ast.Format(n))
			}
			// factorial(a*k + b) = factorial(a*k) * (a*k+1)...(a*k+b), or divided by
			// (a*k)(a*k-1)...(a*k+b+1) for b < 0.
			kernel := sumUnitKernel()
			kernel.facts[a] = 1
			return []sumTerm{{coeff: wzFactorialShiftRatio(scaled(a), b).Simplify(), kernel: kernel}}, nil
		case name == "binomial" && len(n.Args) == 2:
			alphaRat, beta, err := sumAffine(n.Args[0], k)
			if err != nil {
				return nil, err
			}
			gammaRat, deltaRF, err := sumAffine(n.Args[1], k)
			if err != nil {
				return nil, err
			}
			gamma, okG := sumSmallInt(gammaRat, 64)
			deltaRat, okD := algorithmHyperConstantRat(deltaRF)
			delta, okS := sumSmallInt(deltaRat, sumMaxShift)
			if !okG || gamma < 0 || !okD || !okS {
				return nil, fmt.Errorf("unsupported %s", ast.Format(n))
			}
			top := kRF.Mul(NewRationalConst(alphaRat)).Add(beta)
			if gamma == 0 {
				// C(x, m) = x(x-1)...(x-m+1)/m!, a polynomial in k.
				if delta < 0 {
					return nil, fmt.Errorf("%s has a negative lower index", ast.Format(n))
				}
				coeff := NewRationalConst(new(big.Rat).SetFrac(big.NewInt(1), factorialBigInt(delta)))
				for i := 0; i < delta; i++ {
					coeff = coeff.Mul(top.Sub(NewRationalConst(big.NewRat(int64(i), 1))))
				}
				return []sumTerm{{coeff: coeff.Simplify(), kernel: sumUnitKernel()}}, nil
			}
			alpha, okA := sumSmallInt(alphaRat, 64)
			if !okA {
				return nil, fmt.Errorf("%s needs an upper index with an integer multiple of %s", ast.Format(n), k)
			}
			kernel := sumUnitKernel()
			kernel.binoms = []sumBinomAtom{{alpha: alpha, beta: beta, gamma: gamma, delta: delta, mult: 1, top: n.Args[0], bottom: n.Args[1]}}
			return []sumTerm{{coeff: rationalOne, kernel: kernel}}, nil
		}
	}
	return nil, fmt.Errorf("%s is not a hypergeometric term in %s", ast.Format(e), k)
}

func sumCheckSize(terms []sumTerm) ([]sumTerm, error) {
	if len(terms) > sumMaxTerms {
		return nil, fmt.Errorf("the summand expands into more than %d terms", sumMaxTerms)
	}
	return terms, nil
}

func sumProduct(left, right []sumTerm) ([]sumTerm, error) {
	if len(left)*len(right) > sumMaxTerms {
		return nil, fmt.Errorf("the summand expands into more than %d terms", sumMaxTerms)
	}
	out := make([]sumTerm, 0, len(left)*len(right))
	for _, l := range left {
		for _, r := range right {
			out = append(out, sumTerm{coeff: l.coeff.Mul(r.coeff), kernel: l.kernel.mul(r.kernel)})
		}
	}
	return sumCollect(out), nil
}

// sumCollect adds the coefficients of similar terms and drops the terms that cancel.
func sumCollect(terms []sumTerm) []sumTerm {
	var out []sumTerm
	index := map[string]int{}
	for _, t := range terms {
		key := t.kernel.key()
		if i, ok := index[key]; ok {
			out[i].coeff = out[i].coeff.Add(t.coeff)
			continue
		}
		index[key] = len(out)
		out = append(out, t)
	}
	kept := out[:0]
	for _, t := range out {
		t.coeff = t.coeff.Simplify()
		if !t.coeff.IsZero() {
			kept = append(kept, t)
		}
	}
	return kept
}
