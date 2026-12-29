package polynomial

// Divisors that are identically 0 as rational functions (Ferratica-occw3).
//
// An answer that divides by, or takes the logarithm of, an expression that is 0 for EVERY value of
// the variable and the parameters is undefined everywhere, so it is no antiderivative of anything.
// The independent refuter cannot see such an answer by sampling: every sample is undefined, so every
// sample is skipped, and "no counterexample" let an allowlisted route ship it on its theorem. The
// affine descent did so for RUBI 1.1.6.5 sqrt(a*x+b*x^2)/(x^2*(c+d*x)): its compressed image treats
// the radicand's coefficients as independent of the other linear factor's, the generic answer's log
// term for that factor divides by the radicand's value at the factor's root, and that value is 0
// after specialisation (Bronstein, Symbolic Integration I, §2.8 p.68: a formula computed with
// independent indeterminates may be used after substitution only where it "specializes well, i.e.
// that no division by 0 occurs").
//
// answerDividesByConstantZero reads numeric constants, and answerDividesByHiddenZero numeric
// constants that vanish by an identity between transcendental numbers; neither reads a parameter.
// This file reads what exact arithmetic decides: readExactRational writes an expression as p/q with
// p and q polynomials over Q in ALL its symbols (the variable, the parameters, and pi, e and i as
// well), and the expression is identically 0 exactly when p is the zero polynomial. That is a proof,
// not a sample: a polynomial identity over Q holds at every value of its symbols, whatever relations
// (i^2 = -1, the transcendence of pi) those values satisfy. Treating a constant as an indeterminate
// can only miss a zero (i^2 + 1), never invent one.

import (
	"strings"

	"ferratica/ast"
)

const (
	// identicalZeroMaxTerms bounds every polynomial the reader builds, identicalZeroMaxPower every
	// integer exponent it expands, and identicalZeroMaxWork the term products (len(a)*len(b) per
	// multiplication) of the divisors of one answerDividesByIdenticalZero call together (a root-sum
	// answer makes one call per part), about a tenth of a second. They are work caps
	// (CLAUDE.md §7, structural, never a clock): past them an expression is not read, which is never a
	// verdict. The refuter runs this on every candidate, so the caps keep it cheap.
	identicalZeroMaxTerms = 500
	identicalZeroMaxPower = 16
	identicalZeroMaxWork  = 500000
)

// atomOpen and atomClose enclose the text of an atom of exactRationalReader. No symbol of an expression is spelled with
// these brackets, so an atom never collides with one.
const (
	atomOpen  = "⟦"
	atomClose = "⟧"
)

// exactRational is num/den with num and den polynomials over Q in every symbol, den nonzero.
type exactRational struct{ num, den densePoly }

// exactRationalReader carries the work budget of readExactRational across the expressions it reads.
//
// With atoms set, a subexpression that is not rational arithmetic (a call, a power with a non-integer
// or symbolic exponent) is read as an indeterminate of its own, one per distinct text (casbench H 268).
// The result is then a rational function of the symbols AND of those atoms.
// Equal texts denote equal values (every function is single-valued on its principal branch), so a
// numerator that is the zero polynomial in symbols and atoms is 0 wherever the atoms are defined:
// with R = sqrt(s/2), 8*R^4*e^2/d^2 - 2*(2*R^2*e/d)^2 is 0 whatever R is. As with pi, e and i, an
// atom read as an indeterminate can only miss a zero (sqrt(a)^2 - a), never invent one.
type exactRationalReader struct {
	work  int
	atoms bool
}

// atom reads e as an indeterminate named by its text; ok=false without the atoms mode.
func (r *exactRationalReader) atom(e ast.Expr) (exactRational, bool) {
	if !r.atoms {
		return exactRational{}, false
	}
	text := strings.TrimSpace(formatExpr(e))
	if text == "" {
		return exactRational{}, false
	}
	return exactRational{densePolyFromSymbol(atomOpen + text + atomClose), densePolyOne()}, true
}

// mul is densePolyMul charged to the budget; ok=false once the budget or the term cap is exceeded.
func (r *exactRationalReader) mul(a, b densePoly) (densePoly, bool) {
	r.work += len(a) * len(b)
	if r.work > identicalZeroMaxWork {
		return nil, false
	}
	p := densePolyMul(a, b)
	return p, len(p) <= identicalZeroMaxTerms
}

// readExactRational reads e as an exact rational function over Q of all its symbols: numbers,
// symbols, unary signs, +, -, *, /, and integer powers up to identicalZeroMaxPower; a positive
// non-integer power, sqrt or cbrt of an identically 0 base is 0. ok=false when e has anything else
// (a call, a power of a nonzero base to a non-integer or symbolic exponent), divides by an
// identically 0 subexpression, or outgrows identicalZeroMaxTerms or identicalZeroMaxWork.
func readExactRational(e ast.Expr) (exactRational, bool) {
	return (&exactRationalReader{}).read(e)
}

func (r *exactRationalReader) read(e ast.Expr) (exactRational, bool) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		if n == nil || n.Value == nil {
			return exactRational{}, false
		}
		return exactRational{densePolyFromRat(n.Value), densePolyOne()}, true
	case *ast.Symbol:
		if n == nil || n.Name == "" {
			return exactRational{}, false
		}
		return exactRational{densePolyFromSymbol(n.Name), densePolyOne()}, true
	case *ast.UnaryExpr:
		v, ok := r.read(n.Expr)
		if ok && n.Op == ast.UnaryMinus {
			v.num = densePolyNeg(v.num)
		}
		return v, ok
	case *ast.CallExpr:
		if n.Callee != nil && len(n.Args) == 1 {
			switch strings.ToLower(n.Callee.Name) {
			case "sqrt", "cbrt":
				if v, ok := r.zeroRootOf(n.Args[0]); ok {
					return v, true
				}
			}
		}
		return r.atom(n)
	case *ast.BinaryExpr:
		if n.Op == ast.BinaryPow {
			return r.readPower(n)
		}
		return r.readArith(n)
	}
	return exactRational{}, false
}

// readArith reads l op r for op in +, -, *, /, without cancelling common factors (no gcd: the zero
// test needs only the numerator).
func (r *exactRationalReader) readArith(n *ast.BinaryExpr) (exactRational, bool) {
	left, ok := r.read(n.Left)
	if !ok {
		return left, false
	}
	right, ok := r.read(n.Right)
	if !ok {
		return right, false
	}
	// cross products: num = l.num*r.den (op) r.num*l.den, den = l.den*r.den.
	cross := func() (densePoly, densePoly, densePoly, bool) {
		a, okA := r.mul(left.num, right.den)
		b, okB := r.mul(right.num, left.den)
		d, okD := r.mul(left.den, right.den)
		return a, b, d, okA && okB && okD
	}
	switch n.Op {
	case ast.BinaryAdd, ast.BinarySub:
		a, b, d, ok := cross()
		if !ok {
			return exactRational{}, false
		}
		if n.Op == ast.BinaryAdd {
			return r.capped(exactRational{densePolyAdd(a, b), d})
		}
		return r.capped(exactRational{densePolySub(a, b), d})
	case ast.BinaryMul:
		num, okN := r.mul(left.num, right.num)
		den, okD := r.mul(left.den, right.den)
		return exactRational{num, den}, okN && okD
	case ast.BinaryDiv:
		if densePolyIsZero(right.num) {
			return exactRational{}, false // undefined: the caller examines that divisor itself
		}
		num, okN := r.mul(left.num, right.den)
		den, okD := r.mul(left.den, right.num)
		return exactRational{num, den}, okN && okD
	}
	return exactRational{}, false
}

// capped applies the term cap to a sum, which the multiplications before it did not see.
func (r *exactRationalReader) capped(v exactRational) (exactRational, bool) {
	return v, len(v.num) <= identicalZeroMaxTerms && len(v.den) <= identicalZeroMaxTerms
}

// readPower reads base^exponent: an integer literal exponent is expanded, a positive non-integer
// one is read only when the base is identically 0 (0^(p/q) = 0).
func (r *exactRationalReader) readPower(n *ast.BinaryExpr) (exactRational, bool) {
	exp, isLit := extractSimpleRationalLiteral(n.Right)
	if !isLit || exp == nil {
		return r.atom(n)
	}
	if !exp.IsInt() {
		if exp.Sign() > 0 {
			if v, ok := r.zeroRootOf(n.Left); ok {
				return v, true
			}
		}
		return r.atom(n)
	}
	if !exp.Num().IsInt64() {
		return exactRational{}, false
	}
	m := exp.Num().Int64()
	if m > identicalZeroMaxPower || m < -identicalZeroMaxPower {
		return exactRational{}, false
	}
	base, ok := r.read(n.Left)
	if !ok {
		return base, false
	}
	if m < 0 {
		if densePolyIsZero(base.num) {
			return exactRational{}, false // a negative power of 0: the caller examines that base itself
		}
		base, m = exactRational{base.den, base.num}, -m
	}
	out := exactRational{densePolyOne(), densePolyOne()}
	for i := int64(0); i < m; i++ {
		num, okN := r.mul(out.num, base.num)
		den, okD := r.mul(out.den, base.den)
		if !okN || !okD {
			return exactRational{}, false
		}
		out = exactRational{num, den}
	}
	return out, true
}

// zeroRootOf reads a root (sqrt, cbrt, a positive non-integer power) of e: 0 when e is identically 0,
// and not read otherwise (a radical of a nonzero rational function is not a rational function).
func (r *exactRationalReader) zeroRootOf(e ast.Expr) (exactRational, bool) {
	v, ok := r.read(e)
	if !ok || !densePolyIsZero(v.num) {
		return exactRational{}, false
	}
	return exactRational{nil, densePolyOne()}, true
}

// isIdenticallyZeroRational reports that e is read by readExactRational and is the zero function.
func isIdenticallyZeroRational(e ast.Expr) bool {
	return (&exactRationalReader{}).isZero(e)
}

func (r *exactRationalReader) isZero(e ast.Expr) bool {
	v, ok := r.read(e)
	return ok && densePolyIsZero(v.num)
}

// visitAnswerDivisors calls visit on every divisor, base of a negative literal power and log or ln
// argument of e, outer before inner, until visit returns true.
func visitAnswerDivisors(e ast.Expr, visit func(d ast.Expr) (stop bool)) {
	stopped := false
	var walk func(ast.Expr)
	walk = func(e ast.Expr) {
		if stopped || e == nil {
			return
		}
		switch n := e.(type) {
		case *ast.UnaryExpr:
			walk(n.Expr)
		case *ast.BinaryExpr:
			switch n.Op {
			case ast.BinaryDiv:
				stopped = visit(n.Right)
			case ast.BinaryPow:
				if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && r.Sign() < 0 {
					stopped = visit(n.Left)
				}
			}
			walk(n.Left)
			walk(n.Right)
		case *ast.CallExpr:
			if n.Callee != nil && len(n.Args) == 1 && (strings.EqualFold(n.Callee.Name, "log") || strings.EqualFold(n.Callee.Name, "ln")) {
				stopped = visit(n.Args[0])
			}
			for _, a := range n.Args {
				walk(a)
			}
		}
	}
	walk(e)
}

// answerDividesByIdenticalZero reports a divisor, a base of a negative power or a log argument of e
// that is identically 0 as a rational function of its symbols and of its non-rational subexpressions
// (the atoms of exactRationalReader), so that e is undefined everywhere; "" if there is none or none
// could be read. The atoms matter for an answer whose constants are radicals: the even-quartic
// reparametrization wrote (d+e*x^2)^2 as a generic quadratic in x^2 and divided by the difference of
// its two roots, 0 once the coefficients are substituted back, with every coefficient under
// sqrt(sqrt(-4*a/c)/2) (casbench H 268). Divisors are read up to the node caps of
// answerDividesByHiddenZero (hiddenZeroMaxNodes each, hiddenZeroTotalNodes in all); an unread one is
// unaffected.
func answerDividesByIdenticalZero(e ast.Expr) string {
	seen := map[string]bool{}
	budget := hiddenZeroTotalNodes
	reader := &exactRationalReader{atoms: true} // one work budget for the whole answer
	why := ""
	visitAnswerDivisors(e, func(d ast.Expr) bool {
		nodes := afNodeCount(d)
		if nodes > hiddenZeroMaxNodes || nodes > budget {
			return false
		}
		text := formatExpr(d)
		if seen[text] {
			return false
		}
		seen[text] = true
		budget -= nodes
		if reader.isZero(d) {
			why = "it divides by, or takes the logarithm of, " + text +
				", which is identically 0 as a rational function of its symbols and radicals"
			return true
		}
		return false
	})
	return why
}
