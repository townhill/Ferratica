package polynomial

import (
	"math/big"
	"sort"

	"ferratica/ast"
)

// The named functions of the normal form (definite_form.go): their exact values, parity and
// derivatives, and the printed form.

// dfCallNames are the names of the functions in the normal form, by their key in ast/functions.go.
var dfCallNames = map[string]string{
	"log": "log", "exp": "exp", "sqrt": "sqrt", "cbrt": "cbrt",
	"sin": "sin", "cos": "cos", "tan": "tan", "cot": "cot", "sec": "sec", "csc": "csc",
	"arcsin": "arcsin", "arccos": "arccos", "arctan": "arctan", "arccot": "arccot", "arcsec": "arcsec", "arccsc": "arccsc",
	"sinh": "sinh", "cosh": "cosh", "tanh": "tanh", "coth": "coth", "sech": "sech", "csch": "csch",
	"arcsinh": "arcsinh", "arccosh": "arccosh", "arctanh": "arctanh", "arccoth": "arccoth",
	"abs": "abs", "sign": "sign", "sgn": "sign", "floor": "floor",
	"erf": "erf", "erfc": "erfc", "erfi": "erfi", "fresnels": "FresnelS", "fresnelc": "FresnelC",
	"si": "Si", "ci": "Ci", "shi": "Shi", "chi": "Chi", "ei": "Ei", "li": "li",
	"lambertw": "LambertW", "gamma": "Gamma", "digamma": "Digamma", "polygamma": "PolyGamma", "loggamma": "loggamma",
	"gammainc": "GammaInc", "beta": "Beta", "polylog": "polylog", "dilog": "dilog", "ti2": dfTi2, "clausen2": dfClausen2,
	"elliptice": dfEllipticE, "ellipticf": dfEllipticF, "ellipticpi": dfEllipticPi,
	"completeelliptice": dfEllipticE, "elliptick": dfEllipticF,
	"hypergeometric1f1": "Hypergeometric1F1", "zeta": "zeta", "hurwitzzeta": "zeta",
	"besselj": "besselj", "bessely": "bessely", "besseli": "besseli", "besselk": "besselk", // bessel_definite.go
	dfParityName: dfParityName,
}

// The names of the elliptic integrals in the normal form.
const (
	dfEllipticF  = "elliptic_f"
	dfEllipticE  = "elliptic_e"
	dfEllipticPi = "elliptic_pi"
)

// Ti_2 and Clausen's function Cl_2. Ti_2(1) = Cl_2(pi/2) is Catalan's constant, which the normal form keeps as Ti_2(1) and
// prints as the symbol ast.CatalanName (dfIsCatalan).
const (
	dfTi2      = "Ti_2"
	dfClausen2 = "Cl_2"
)

func dfIsCatalan(a *dfAtom) bool { return a.kind == dfCall && a.name == dfTi2 && a.args[0].isOne() }

// clausen2 takes the whole periods out of Cl_2(u), which is odd with the period 2*pi (NIST Handbook 25.12.7), and gives
// its values at the multiples of pi/2.
func (v *dfEnv) clausen2(u *dfForm) *dfForm {
	atom := func(u *dfForm) *dfForm { return dfAtomForm(newDfAtom(dfCall, dfClausen2, nil, u), dfOneRat) }
	if rest, _, ok := v.takeWholeTurns(u, dfOneForm, 2); ok {
		return v.clausen2(rest)
	}
	r, ok := v.div(u, dfPiForm).rat()
	if !ok {
		if dfNegativeLeading(u) {
			return v.neg(atom(v.neg(u)))
		}
		return atom(u)
	}
	// r in (-1, 1]
	turns := new(big.Rat).Quo(new(big.Rat).Sub(dfOneRat, r), big.NewRat(2, 1))
	whole := new(big.Int).Div(turns.Num(), turns.Denom())
	r = new(big.Rat).Add(r, new(big.Rat).SetInt(whole.Lsh(whole, 1)))
	size := new(big.Rat).Abs(r)
	var value *dfForm
	switch {
	case size.IsInt():
		return dfZeroForm
	case size.Cmp(dfHalfRat) == 0:
		value = v.call(dfTi2, []*dfForm{dfOneForm})
	case size.Cmp(big.NewRat(2, 3)) == 0: // the duplication formula at pi/3
		value = v.scale(atom(v.scale(dfPiForm, big.NewRat(1, 3))), big.NewRat(2, 3))
	default:
		value = atom(v.scale(dfPiForm, size))
	}
	if r.Sign() < 0 {
		value = v.neg(value)
	}
	return value
}

// dfCallName is the name in the normal form of a function with a number of arguments.
func dfCallName(name string, args int) (string, bool) {
	canonical, ok := dfCallNames[ast.FunctionKey(name, args)]
	return canonical, ok
}

// dfIsEllipticFE reports the incomplete integrals of the first and second kind.
func dfIsEllipticFE(name string) bool { return name == dfEllipticF || name == dfEllipticE }

// dfOddFunctions are the odd entire functions and odd inverse functions, zero at 0.
var dfOddFunctions = map[string]bool{
	"sin": true, "tan": true, "arcsin": true, "arctan": true, "sinh": true, "tanh": true, "arcsinh": true,
	"arctanh": true, "erf": true, "erfi": true, "FresnelS": true, "FresnelC": true, "Si": true, "Shi": true,
	"Ti_2": true, "cot": true, "csc": true, "coth": true, "csch": true, "sign": true,
}

// dfTurnedInverse gives, for f, the function g with f(i*w) = i*g(w).
var dfTurnedInverse = map[string]string{
	"arctan": "arctanh", "arctanh": "arctan", "arcsin": "arcsinh", "arcsinh": "arcsin",
	"erf": "erfi", "erfi": "erf", "sinh": "sin", "tanh": "tan", "Si": "Shi", "Shi": "Si",
}

var dfEvenFunctions = map[string]bool{"cos": true, "sec": true, "cosh": true, "sech": true, "abs": true}

// dfArctanTable holds tan(q*pi) for the q in (0, 1/2) whose tangents are rational or have a square
// root in Q(sqrt(2)) or Q(sqrt(3)); dfArcsinTable the same for sin(q*pi).
var (
	dfArctanTable = map[string]*big.Rat{}
	dfArcsinTable = map[string]*big.Rat{}
)

func init() {
	v := newDfEnv()
	surd := func(a, b *big.Rat, n int64) *dfForm { // a + b*sqrt(n)
		return v.add(dfRatForm(a), v.scale(v.ratPower(big.NewRat(n, 1), dfHalfRat), b))
	}
	zero, one := new(big.Rat), big.NewRat(1, 1)
	dfArctanTable[surd(one, zero, 2).key()] = big.NewRat(1, 4)
	dfArctanTable[surd(zero, one, 3).key()] = big.NewRat(1, 3)
	dfArctanTable[surd(zero, big.NewRat(1, 3), 3).key()] = big.NewRat(1, 6)
	dfArctanTable[surd(big.NewRat(2, 1), big.NewRat(-1, 1), 3).key()] = big.NewRat(1, 12)
	dfArctanTable[surd(big.NewRat(2, 1), one, 3).key()] = big.NewRat(5, 12)
	dfArctanTable[surd(big.NewRat(-1, 1), one, 2).key()] = big.NewRat(1, 8)
	dfArctanTable[surd(one, one, 2).key()] = big.NewRat(3, 8)
	dfArcsinTable[surd(one, zero, 2).key()] = big.NewRat(1, 2)
	dfArcsinTable[surd(big.NewRat(1, 2), zero, 2).key()] = big.NewRat(1, 6)
	dfArcsinTable[surd(zero, big.NewRat(1, 2), 2).key()] = big.NewRat(1, 4)
	dfArcsinTable[surd(zero, big.NewRat(1, 2), 3).key()] = big.NewRat(1, 3)
}

// call builds name(args) with its exact values and its parity taken out.
func (v *dfEnv) call(name string, args []*dfForm) *dfForm {
	v.tick(2)
	canonical, known := dfCallName(name, len(args))
	if !known {
		return dfAtomForm(newDfAtom(dfCall, name, nil, args...), dfOneRat)
	}
	name = canonical
	if name == dfParityName && len(args) == 1 {
		return v.power(dfIntForm(-1), args[0])
	}
	plain := func() *dfForm { return dfAtomForm(newDfAtom(dfCall, name, nil, args...), dfOneRat) }
	if len(args) == 2 {
		switch name {
		case "GammaInc":
			if args[1].isZero() && v.sign(args[0]) > 0 {
				return v.call("Gamma", args[:1])
			}
			return plain()
		case "polylog":
			return v.polylog(args[0], args[1])
		case "besselj", "bessely", "besseli", "besselk":
			return v.bessel(name, args[0], args[1])
		case dfEllipticE, dfEllipticF:
			if args[0].isZero() {
				return dfZeroForm
			}
			if args[1].isZero() {
				return args[0]
			}
			if dfNegativeLeading(args[0]) {
				return v.neg(v.call(name, []*dfForm{v.neg(args[0]), args[1]}))
			}
			if u, ok := v.reciprocalModulus(name, args[0], args[1]); ok {
				return u
			}
			return plain()
		}
		return plain()
	}
	if len(args) == 3 {
		if name == dfEllipticPi && args[1].isZero() {
			return dfZeroForm
		}
		if name == "Hypergeometric1F1" && args[2].isZero() {
			return dfOneForm
		}
		return plain()
	}
	if len(args) != 1 {
		return plain()
	}
	u := args[0]
	switch name {
	case dfClausen2:
		return v.clausen2(u)
	case dfEllipticF, dfEllipticE: // K(m) = F(pi/2 | m), E(m) = E(pi/2 | m) (NIST Handbook 19.2.8)
		return v.call(name, []*dfForm{v.scale(dfPiForm, dfHalfRat), u})
	case "LambertW":
		if u.isZero() {
			return u
		}
		return plain()
	case "sqrt":
		return v.pow(u, dfHalfRat)
	case "cbrt":
		return v.pow(u, big.NewRat(1, 3))
	case "exp":
		return v.exp(u)
	case "log":
		return v.log(u)
	case "sin", "cos", "tan", "cot", "sec", "csc":
		return v.trig(name, u)
	case "arccot": // the principal values of DLMF 4.23.9 and 4.37.9, as the evaluator defines them
		return v.call("arctan", []*dfForm{v.inv(u)})
	case "arccoth":
		return v.call("arctanh", []*dfForm{v.inv(u)})
	case "arcsec":
		return v.call("arccos", []*dfForm{v.inv(u)})
	case "arccsc":
		return v.call("arcsin", []*dfForm{v.inv(u)})
	case "dilog":
		return v.polylog(dfIntForm(2), u)
	case "arccos":
		if q, ok := v.arcsinMultiple(u); ok {
			return v.scale(dfPiForm, new(big.Rat).Sub(dfHalfRat, q))
		}
		return plain()
	case "erfc":
		if u.isZero() {
			return dfOneForm
		}
		return v.sub(dfOneForm, v.call("erf", args))
	case "abs":
		u = dfWithoutParity(u)
		args = []*dfForm{u}
		switch s := v.signSet(u); {
		case v.isReal(u) && s&dfNeg == 0:
			return u
		case v.isReal(u) && s&dfPos == 0:
			return v.neg(u)
		}
	case "sign":
		if v.isReal(u) && v.sign(u) != 0 {
			return dfIntForm(int64(v.sign(u)))
		}
	case "floor":
		if v.isIntegerForm(u) {
			return u
		}
		if q, ok := u.rat(); ok {
			return dfRatForm(new(big.Rat).SetInt(new(big.Int).Div(q.Num(), q.Denom())))
		}
		if n, ok := v.floorOfConstant(u); ok {
			return dfRatForm(new(big.Rat).SetInt(n))
		}
		if n, ok := v.floorOnRange(u); ok {
			return dfRatForm(new(big.Rat).SetInt(n))
		}
	case "Ci": // Ci(+-i*w) = Chi(w) +- i*pi/2 for w > 0 (NIST Handbook 6.2.11, 6.2.16)
		if w := v.mul2(u, v.neg(dfImagUnit)); !v.isReal(u) && v.isReal(w) && v.sign(w) != 0 {
			s := int64(v.sign(w))
			return v.add(v.call("Chi", []*dfForm{v.scale(w, big.NewRat(s, 1))}), v.scale(v.mul2(dfImagUnit, dfPiForm), big.NewRat(s, 2)))
		}
	case "Gamma":
		if w, ok := v.gammaValue(u); ok {
			return w
		}
	case "Ei":
		// The evaluator continues Ei to the negative axis with an imaginary part pi; the real
		// exponential integral there is -E1(-u) = -Gamma(0, -u) (NIST Handbook 6.2.6, 6.11.1).
		if v.isReal(u) && v.sign(u) < 0 {
			return v.neg(v.call("GammaInc", []*dfForm{dfZeroForm, v.neg(u)}))
		}
	case "zeta":
		if q, ok := u.rat(); ok && q.IsInt() && q.Num().IsInt64() {
			switch q.Num().Int64() {
			case 2:
				return v.scale(v.powInt(dfPiForm, 2), big.NewRat(1, 6))
			case 4:
				return v.scale(v.powInt(dfPiForm, 4), big.NewRat(1, 90))
			}
		}
	}
	if u.isZero() {
		switch name {
		case "cosh", "sech":
			return dfOneForm
		case "coth", "csch", "Ci", "Chi", "Ei":
			v.fail("division by zero")
		case "sign", "floor", "Hypergeometric1F1", "li":
		default:
			if dfOddFunctions[name] || name == "abs" {
				return dfZeroForm
			}
		}
	}
	if turned := dfTurnedInverse[name]; turned != "" && !v.isRealShape(u) {
		// arctan(i*w) = i*arctanh(w), erf(i*w) = i*erfi(w), and so on, for a real w.
		if w := v.mul2(u, v.neg(dfImagUnit)); v.isRealShape(w) {
			return v.mul2(dfImagUnit, v.call(turned, []*dfForm{w}))
		}
	}
	switch name {
	case "arctan":
		if q, ok := v.signedTable(dfArctanTable, u); ok {
			return v.scale(dfPiForm, q)
		}
	case "arcsin":
		if q, ok := v.arcsinMultiple(u); ok {
			return v.scale(dfPiForm, q)
		}
	case "arccosh":
		if u.isOne() {
			return dfZeroForm
		}
	}
	if !u.isZero() && dfNegativeLeading(u) {
		if dfOddFunctions[name] {
			return v.neg(v.call(name, []*dfForm{v.neg(u)}))
		}
		if dfEvenFunctions[name] {
			return v.call(name, []*dfForm{v.neg(u)})
		}
	}
	return plain()
}

// dfNegativeLeading reports whether u is written with the sign that parity takes out.
func dfNegativeLeading(u *dfForm) bool { return !u.isZero() && dfLeadingTerm(u).c.Sign() < 0 }

func (v *dfEnv) signedTable(table map[string]*big.Rat, u *dfForm) (*big.Rat, bool) {
	if !u.isConstant() {
		return nil, false
	}
	if q, ok := table[u.key()]; ok {
		return q, true
	}
	if q, ok := table[v.neg(u).key()]; ok {
		return new(big.Rat).Neg(q), true
	}
	return nil, false
}

func (v *dfEnv) arcsinMultiple(u *dfForm) (*big.Rat, bool) {
	if u.isZero() {
		return new(big.Rat), true
	}
	return v.signedTable(dfArcsinTable, u)
}

// trig evaluates a trigonometric function of u = r*pi + w. A multiple of pi/2 is taken out of the
// argument, and w = 0 gives the value in radicals when 12*r is an integer.
func (v *dfEnv) trig(name string, u *dfForm) *dfForm {
	turn := int64(2) // the period in multiples of pi
	if name == "tan" || name == "cot" {
		turn = 1
	}
	if rest, parity, ok := v.takeWholeTurns(u, dfOneForm, turn); ok {
		return v.mul2(parity, v.trig(name, rest))
	}
	r := new(big.Rat)
	var rest []dfTerm
	for _, t := range u.terms {
		if len(t.f) == 1 && t.f[0].a.key == dfPiAtom.key && t.f[0].e.Cmp(dfOneRat) == 0 {
			r.Add(r, t.c)
			continue
		}
		rest = append(rest, t)
	}
	w := &dfForm{terms: rest}
	if w.isZero() {
		if value, ok := exactTrigAtPiMultiple(name, r); ok {
			return v.fromAST(value)
		}
		switch name {
		case "tan", "sec":
			if v.trig("cos", u).isZero() {
				v.fail(name + " at a pole")
			}
		case "cot", "csc":
			if v.trig("sin", u).isZero() {
				v.fail(name + " at a pole")
			}
		}
	}
	// Parity, by the part of the argument that is not a multiple of pi.
	flip := (!w.isZero() && dfNegativeLeading(w)) || (w.isZero() && r.Sign() < 0)
	sign := int64(1)
	if flip {
		w, r = v.neg(w), new(big.Rat).Neg(r)
		if dfOddFunctions[name] {
			sign = -1
		}
	}
	// r = k/2 + r0 with 0 <= r0 < 1/2.
	twice := new(big.Rat).Mul(r, big.NewRat(2, 1))
	k := new(big.Int).Div(twice.Num(), twice.Denom())
	r0 := new(big.Rat).Sub(r, new(big.Rat).SetFrac(k, big.NewInt(2)))
	quarter := int(new(big.Int).Mod(k, big.NewInt(4)).Int64())
	arg := w
	if r0.Sign() != 0 {
		arg = v.add(w, v.scale(dfPiForm, r0))
	}
	if arg.isZero() {
		value, ok := exactTrigAtPiMultiple(name, new(big.Rat).SetFrac(k, big.NewInt(2)))
		if !ok {
			v.fail(name + " at a pole")
		}
		return v.scale(v.fromAST(value), big.NewRat(sign, 1))
	}
	shifted := func(sin bool, q int) (bool, int64) { // sin or cos of arg + q*pi/2
		if !sin {
			q++ // cos(t) = sin(t + pi/2)
		}
		switch q % 4 {
		case 0:
			return true, 1
		case 1:
			return false, 1
		case 2:
			return true, -1
		}
		return false, -1
	}
	atom := func(n string) *dfForm { return dfAtomForm(newDfAtom(dfCall, n, nil, arg), dfOneRat) }
	base := func(isSin bool) string {
		if isSin {
			return "sin"
		}
		return "cos"
	}
	switch name {
	case "sin", "cos":
		isSin, s := shifted(name == "sin", quarter)
		return v.scale(atom(base(isSin)), big.NewRat(s*sign, 1))
	case "sec", "csc":
		isSin, s := shifted(name == "csc", quarter)
		if isSin {
			return v.scale(atom("csc"), big.NewRat(s*sign, 1))
		}
		return v.scale(atom("sec"), big.NewRat(s*sign, 1))
	}
	// tan(t + pi/2) = -cot(t), cot(t + pi/2) = -tan(t).
	if quarter%2 == 0 {
		return v.scale(atom(name), big.NewRat(sign, 1))
	}
	other := map[string]string{"tan": "cot", "cot": "tan"}[name]
	return v.scale(atom(other), big.NewRat(-sign, 1))
}

// polylog folds the orders 1 and 0, and the values at 0, 1 and -1 (NIST Handbook 25.12.1, 25.12.11).
func (v *dfEnv) polylog(n, u *dfForm) *dfForm {
	q, ok := n.rat()
	if ok && q.IsInt() && q.Num().IsInt64() {
		k := q.Num().Int64()
		switch {
		case u.isZero():
			return dfZeroForm
		case k == 1:
			return v.neg(v.log(v.sub(dfOneForm, u)))
		case k == 0:
			return v.div(u, v.sub(dfOneForm, u))
		case k >= 2 && u.isOne():
			return v.call("zeta", []*dfForm{n})
		case k >= 2 && v.neg(u).isOne():
			factor := new(big.Rat).Sub(new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(min(int(k-1), 4096)))), dfOneRat)
			return v.scale(v.call("zeta", []*dfForm{n}), factor)
		}
	}
	return dfAtomForm(newDfAtom(dfCall, "polylog", nil, n, u), dfOneRat)
}

// gammaValue is Gamma at a positive rational number up to 64: a number at an integer, a multiple of
// sqrt(pi) at a half-integer, and otherwise a multiple of Gamma at a point between 0 and 1, by
// Gamma(q+1) = q*Gamma(q), so that Gamma(5/4)/Gamma(9/4) is 4/5.
func (v *dfEnv) gammaValue(u *dfForm) (*dfForm, bool) {
	q, ok := u.rat()
	if !ok || q.Sign() <= 0 || q.Cmp(big.NewRat(64, 1)) > 0 {
		return nil, false
	}
	switch q.Denom().Int64() {
	case 1:
		return dfRatForm(new(big.Rat).SetInt(new(big.Int).MulRange(1, q.Num().Int64()-1))), true
	case 2:
		c := big.NewRat(1, 1)
		for s := new(big.Rat).Sub(q, dfOneRat); s.Sign() > 0; s = new(big.Rat).Sub(s, dfOneRat) {
			c.Mul(c, s)
		}
		return v.scale(v.pow(dfPiForm, dfHalfRat), c), true
	}
	if q.Cmp(dfOneRat) < 0 {
		return nil, false
	}
	c := big.NewRat(1, 1)
	s := new(big.Rat).Set(q)
	for s.Cmp(dfOneRat) > 0 {
		s.Sub(s, dfOneRat)
		c.Mul(c, s)
	}
	return v.scale(dfAtomForm(newDfAtom(dfCall, "Gamma", nil, dfRatForm(s)), dfOneRat), c), true
}

// floorOnRange is floor(u) for a u that is linear in one symbol with a known range that holds no
// integer value of u inside.
func (v *dfEnv) floorOnRange(u *dfForm) (*big.Int, bool) {
	names := map[string]bool{}
	u.symbols(names)
	if len(names) != 1 {
		return nil, false
	}
	for name := range names {
		c1, c0, ok := v.linearIn(u, name)
		if !ok || !c1.isConstant() || !c0.isConstant() {
			return nil, false
		}
		lo, hi := v.symbolRange(name)
		if lo.at == nil || hi.at == nil {
			return nil, false
		}
		a := v.add(v.mul2(c1, lo.at), c0)
		b := v.add(v.mul2(c1, hi.at), c0)
		if v.sign(c1) < 0 {
			a, b = b, a
		}
		n, ok := v.floorOfConstant(a)
		if q, rational := a.rat(); rational {
			n, ok = new(big.Int).Div(q.Num(), q.Denom()), true
		}
		next := new(big.Rat)
		if ok {
			next.SetInt(new(big.Int).Add(n, big.NewInt(1)))
		}
		gap := v.sub(b, dfRatForm(next))
		return n, ok && (v.sign(gap) < 0 || gap.isZero() && lo.strict && hi.strict)
	}
	return nil, false
}

// floorOfConstant is the floor of a constant that an enclosure separates from the integers.
func (v *dfEnv) floorOfConstant(u *dfForm) (*big.Int, bool) {
	if !u.isConstant() {
		return nil, false
	}
	iv, ok := v.enclose(u, 128)
	if !ok {
		return nil, false
	}
	lo, _ := iv.lo.Rat(nil)
	hi, _ := iv.hi.Rat(nil)
	if lo == nil || hi == nil {
		return nil, false
	}
	a := new(big.Int).Div(lo.Num(), lo.Denom())
	b := new(big.Int).Div(hi.Num(), hi.Denom())
	return a, a.Cmp(b) == 0
}

// callDerivative is the derivative of name(args) with respect to its last argument (the first one
// of an elliptic integral), all other arguments being constant. The rules are those of the NIST
// Handbook: 4.20, 4.24, 4.34, 4.38, 7.2, 6.2, 8.8.13, 25.12.2, 19.2.4-19.2.5 and 13.3.15.
func (v *dfEnv) callDerivative(name string, args []*dfForm) (*dfForm, bool) {
	one := dfOneForm
	if len(args) == 2 {
		switch name {
		case "GammaInc": // -u^(s-1)*exp(-u)
			return v.neg(v.mul(v.power(args[1], v.sub(args[0], one)), v.exp(v.neg(args[1])))), true
		case "polylog":
			return v.div(v.polylog(v.sub(args[0], one), args[1]), args[1]), true
		case "PolyGamma":
			return v.call(name, []*dfForm{v.add(args[0], one), args[1]}), true
		case "besselj", "bessely", "besseli", "besselk":
			return v.besselDerivative(name, args[0], args[1]), true
		case dfEllipticF, dfEllipticE:
			radicand := v.sub(one, v.mul2(args[1], v.powInt(v.sineOfAmplitude(args[0]), 2)))
			if name == dfEllipticF {
				return v.pow(radicand, big.NewRat(-1, 2)), true
			}
			return v.pow(radicand, dfHalfRat), true
		}
		return nil, false
	}
	if len(args) == 3 && name == "Hypergeometric1F1" {
		return v.mul(v.div(args[0], args[1]),
			v.call(name, []*dfForm{v.add(args[0], one), v.add(args[1], one), args[2]})), true
	}
	if len(args) == 4 && name == gruntzTailName { // limit_gruntz_functions.go
		return v.call(name, []*dfForm{args[0], v.add(args[1], one), args[2], args[3]}), true
	}
	if len(args) != 1 {
		return nil, false
	}
	u := args[0]
	f := func(n string) *dfForm { return v.call(n, []*dfForm{u}) }
	square := func() *dfForm { return v.powInt(u, 2) }
	twoOverRootPi := func() *dfForm {
		return v.scale(v.pow(dfPiForm, big.NewRat(-1, 2)), big.NewRat(2, 1))
	}
	quarterCircle := func() *dfForm { return v.scale(v.mul2(dfPiForm, square()), dfHalfRat) }
	switch name {
	case "log":
		return v.inv(u), true
	case "sin":
		return f("cos"), true
	case "cos":
		return v.neg(f("sin")), true
	case "tan":
		return v.add(one, v.powInt(f("tan"), 2)), true
	case "cot":
		return v.neg(v.add(one, v.powInt(f("cot"), 2))), true
	case "sec":
		return v.mul2(f("sec"), f("tan")), true
	case "csc":
		return v.neg(v.mul2(f("csc"), f("cot"))), true
	case "arctan":
		return v.inv(v.add(one, square())), true
	case "arcsin":
		return v.pow(v.sub(one, square()), big.NewRat(-1, 2)), true
	case "arccos":
		return v.neg(v.pow(v.sub(one, square()), big.NewRat(-1, 2))), true
	case "sinh":
		return f("cosh"), true
	case "cosh":
		return f("sinh"), true
	case "tanh":
		return v.sub(one, v.powInt(f("tanh"), 2)), true
	case "coth":
		return v.sub(one, v.powInt(f("coth"), 2)), true
	case "sech":
		return v.neg(v.mul2(f("sech"), f("tanh"))), true
	case "csch":
		return v.neg(v.mul2(f("csch"), f("coth"))), true
	case "arcsinh":
		return v.pow(v.add(one, square()), big.NewRat(-1, 2)), true
	case "arccosh":
		return v.mul2(v.pow(v.sub(u, one), big.NewRat(-1, 2)), v.pow(v.add(u, one), big.NewRat(-1, 2))), true
	case "arctanh":
		return v.inv(v.sub(one, square())), true
	case "erf":
		return v.mul2(twoOverRootPi(), v.exp(v.neg(square()))), true
	case "erfi":
		return v.mul2(twoOverRootPi(), v.exp(square())), true
	case "FresnelS":
		return v.trig("sin", quarterCircle()), true
	case "FresnelC":
		return v.trig("cos", quarterCircle()), true
	case "Si":
		return v.div(f("sin"), u), true
	case "Ci":
		return v.div(f("cos"), u), true
	case "Shi":
		return v.div(f("sinh"), u), true
	case "Chi":
		return v.div(f("cosh"), u), true
	case "Ei":
		return v.div(v.exp(u), u), true
	case "li":
		return v.inv(v.log(u)), true
	case dfTi2:
		return v.div(f("arctan"), u), true
	case dfClausen2: // -log|2*sin(u/2)| at a real u
		return v.neg(v.log(v.call("abs", []*dfForm{v.scale(v.trig("sin", v.scale(u, dfHalfRat)), big.NewRat(2, 1))}))), true
	case "loggamma":
		return f("Digamma"), true
	case "LambertW": // W*exp(W) = u
		return v.inv(v.mul2(v.exp(f("LambertW")), v.add(one, f("LambertW")))), true
	case "Gamma":
		return v.mul2(f("Gamma"), f("Digamma")), true
	case "Digamma":
		return v.call("PolyGamma", []*dfForm{one, u}), true
	case "abs":
		return f("sign"), true
	}
	return nil, false
}

// Printing.

// toAST writes u in the notation of the engine: sqrt for a square root, i, u^p for exp(p*log(u)),
// one logarithm for a combination of logarithms of rationals, and a common factor in front of a
// sum that is not a polynomial.
func (v *dfEnv) toAST(u *dfForm) ast.Expr {
	u = v.joinRationalLogs(u)
	if len(u.terms) < 2 || u.isPlainPolynomial() {
		return v.sumAST(u)
	}
	// The shortest of: the symbols that some term divides by taken out, only what all terms share
	// taken out, one common denominator.
	var best ast.Expr
	try := func(m dfTerm, s *dfForm) {
		if len(m.f) == 0 {
			return
		}
		if m.c.Sign() < 0 {
			m.c, s = new(big.Rat).Neg(m.c), v.neg(s)
		}
		e := v.sumAST(dfTermForm(m))
		if !s.isOne() {
			e = ast.NewMul(v.termAST(m), v.sumAST(s))
		}
		if best == nil || len(ast.Format(e)) < len(ast.Format(best)) {
			best = e
		}
	}
	symbols := func(f dfFactor) bool { return f.a.kind == dfSymbol }
	try(v.splitContent(u, symbols))
	try(v.splitContent(u, func(f dfFactor) bool { return symbols(f) && dfSharedBy(u, f.a) }))
	if m, s, ok := v.together(u); ok {
		try(m, s)
	}
	if best != nil {
		return best
	}
	return v.sumAST(u)
}

// dfSharedBy reports whether every term of u holds the atom.
func dfSharedBy(u *dfForm, a *dfAtom) bool {
	for _, t := range u.terms {
		found := false
		for _, f := range t.f {
			found = found || f.a.key == a.key
		}
		if !found {
			return false
		}
	}
	return true
}

// together writes u over one common denominator when some term divides by a sum.
func (v *dfEnv) together(u *dfForm) (m dfTerm, s *dfForm, ok bool) {
	divides := false
	for _, t := range u.terms {
		for _, f := range t.f {
			divides = divides || f.a.kind == dfBase && f.e.Sign() < 0 && f.e.IsInt()
		}
	}
	if !divides {
		return dfTerm{}, nil, false
	}
	_, ok = dfTry(func() {
		m, s = v.splitContent(u, func(f dfFactor) bool {
			return f.a.kind == dfSymbol || f.a.kind == dfBase && f.e.IsInt()
		})
		s = v.refresh(s) // multiplies the sums out
		if s.isZero() {
			v.fail("the value is zero")
		}
		inner, rest := v.splitContent(s, func(f dfFactor) bool { return f.a.kind == dfSymbol })
		whole := v.mul2(dfTermForm(m), dfTermForm(inner))
		if len(whole.terms) != 1 {
			v.fail("the common factor is a sum")
		}
		m, s = whole.terms[0], rest
	})
	return m, s, ok
}

func (v *dfEnv) sumAST(u *dfForm) ast.Expr {
	if u.isZero() {
		return ast.NewNumberLiteral(new(big.Rat))
	}
	// A sum reads better when it does not open with a minus sign.
	terms := u.terms
	if len(terms) > 1 && terms[0].c.Sign() < 0 {
		for i, t := range terms {
			if t.c.Sign() > 0 {
				reordered := append([]dfTerm{t}, terms[:i:i]...)
				terms = append(reordered, terms[i+1:]...)
				break
			}
		}
	}
	var out ast.Expr
	for _, t := range terms {
		negative := t.c.Sign() < 0
		e := v.termAST(dfTerm{c: new(big.Rat).Abs(t.c), f: t.f})
		switch {
		case out == nil && negative:
			out = negateExpr(e)
		case out == nil:
			out = e
		case negative:
			out = ast.NewSub(out, e)
		default:
			out = ast.NewAdd(out, e)
		}
	}
	return out
}

// isPlainPolynomial reports whether u is a polynomial in symbols with rational coefficients, or
// constant.
func (u *dfForm) isPlainPolynomial() bool {
	constant := true
	plain := true
	for _, t := range u.terms {
		for _, f := range t.f {
			if f.a.kind == dfSymbol && f.a.name != "pi" {
				constant = false
			}
			if f.a.kind != dfSymbol || !f.e.IsInt() || f.e.Sign() < 0 {
				plain = false
				if !(&dfForm{terms: []dfTerm{{c: dfOneRat, f: []dfFactor{f}}}}).isConstant() {
					constant = false
				}
			}
		}
	}
	return plain || (constant && !u.sharesPi())
}

func (u *dfForm) sharesPi() bool {
	for _, t := range u.terms {
		found := false
		for _, f := range t.f {
			found = found || (f.a.key == dfPiAtom.key && f.e.Sign() > 0)
		}
		if !found {
			return false
		}
	}
	return true
}

// joinRationalLogs writes c*(n1*log(2) + n2*log(3) + ...) as c*log(2^n1*3^n2*...) where the
// logarithms share their other factors and the integers are small.
func (v *dfEnv) joinRationalLogs(u *dfForm) *dfForm {
	type group struct {
		others dfTerm
		parts  []dfTerm
		n      []*big.Int
	}
	groups := map[string]*group{}
	var order []string
	var plain []dfTerm
	at := map[string]int{}
	for _, t := range u.terms {
		logs := 0
		var n *big.Int
		var others []dfFactor
		for _, f := range t.f {
			if f.a.kind == dfCall && f.a.name == "log" && f.e.Cmp(dfOneRat) == 0 {
				if q, ok := f.a.args[0].rat(); ok && q.IsInt() && q.Sign() > 0 {
					logs, n = logs+1, q.Num()
					continue
				}
			}
			others = append(others, f)
		}
		if logs != 1 {
			plain = append(plain, t)
			continue
		}
		k := dfTerm{c: dfOneRat, f: others}.productKey()
		g := groups[k]
		if g == nil {
			g = &group{others: dfTerm{c: dfOneRat, f: others}}
			groups[k] = g
			order = append(order, k)
			at[k] = len(plain)
		}
		g.parts = append(g.parts, t)
		g.n = append(g.n, n)
	}
	if len(order) == 0 {
		return u
	}
	var out []dfTerm
	next := 0
	emit := func(k string) {
		g := groups[k]
		joined, ok := v.joinLogGroup(g.others, g.parts, g.n)
		if ok {
			out = append(out, joined)
		} else {
			out = append(out, g.parts...)
		}
	}
	for i := 0; i <= len(plain); i++ {
		for next < len(order) && at[order[next]] == i {
			emit(order[next])
			next++
		}
		if i < len(plain) {
			out = append(out, plain[i])
		}
	}
	return &dfForm{terms: out}
}

func (v *dfEnv) joinLogGroup(others dfTerm, parts []dfTerm, n []*big.Int) (dfTerm, bool) {
	num, den := new(big.Int), big.NewInt(1)
	for _, t := range parts {
		num.GCD(nil, nil, num, new(big.Int).Abs(t.c.Num()))
		g := new(big.Int).GCD(nil, nil, den, t.c.Denom())
		den.Mul(den, new(big.Int).Quo(t.c.Denom(), g))
	}
	c := new(big.Rat).SetFrac(num, den)
	negative := true
	for _, t := range parts {
		if t.c.Sign() > 0 {
			negative = false
		}
	}
	if negative {
		c.Neg(c)
	}
	q := big.NewRat(1, 1)
	for i, t := range parts {
		k := new(big.Rat).Quo(t.c, c)
		if !k.IsInt() || !k.Num().IsInt64() || k.Num().Int64() > 24 || k.Num().Int64() < -24 {
			return dfTerm{}, false
		}
		q.Mul(q, dfRatPowInt(new(big.Rat).SetInt(n[i]), k.Num().Int64()))
	}
	if q.Num().BitLen() > 20 || q.Denom().BitLen() > 20 {
		return dfTerm{}, false
	}
	if q.Cmp(dfOneRat) < 0 {
		q.Inv(q)
		c.Neg(c)
	}
	log := dfFactor{newDfAtom(dfCall, "log", nil, dfRatForm(q)), dfOneRat}
	f := append(append([]dfFactor{}, others.f...), log)
	sort.Slice(f, func(i, j int) bool { return f[i].a.key < f[j].a.key })
	return dfTerm{c: c, f: f}, true
}

type dfSymbolicPower struct {
	a *dfAtom
	e *dfForm
}

// joinPowers writes a*a^n as a^(n + 1): a factor beside exp(n*log(a)) goes into the exponent.
func (v *dfEnv) joinPowers(fs []dfFactor) (rest []dfFactor, powers []dfSymbolicPower) {
	for i, f := range fs {
		if f.a.kind != dfExp {
			continue
		}
		q := f.a.args[0]
		for _, t := range q.terms {
			for j, g := range fs {
				if i == j || g.a.kind != dfSymbol && g.a.kind != dfBase {
					continue
				}
				for k, h := range t.f {
					if h.a.kind != dfCall || h.a.name != "log" || h.e.Cmp(dfOneRat) != 0 || !h.a.args[0].equal(g.a.base()) {
						continue
					}
					others := dfTerm{c: t.c, f: append(append([]dfFactor{}, t.f[:k]...), t.f[k+1:]...)}
					powers = append(powers, dfSymbolicPower{g.a, v.add(dfTermForm(others), dfRatForm(g.e))})
					for m, o := range fs {
						if m != i && m != j {
							rest = append(rest, o)
						}
					}
					if left := v.sub(q, dfTermForm(t)); !left.isZero() {
						rest = append(rest, dfFactor{newDfAtom(dfExp, "", nil, left), dfOneRat})
					}
					more, joined := v.joinPowers(rest)
					return more, append(powers, joined...)
				}
			}
		}
	}
	return fs, nil
}

// termAST writes a term with a positive or negative coefficient; the factors with negative
// exponents go below one fraction bar.
func (v *dfEnv) termAST(t dfTerm) ast.Expr {
	var num, den []ast.Expr
	if t.c.Num().CmpAbs(big.NewInt(1)) != 0 || t.c.Sign() < 0 {
		num = append(num, ast.NewNumberLiteral(new(big.Rat).SetInt(t.c.Num())))
	}
	if !t.c.IsInt() {
		den = append(den, ast.NewNumberLiteral(new(big.Rat).SetInt(t.c.Denom())))
	}
	// Radicals of integers with one index are written as one: sqrt(6), not sqrt(2)*sqrt(3).
	radicals := map[string]*big.Int{}
	exponents := map[string]*big.Rat{}
	var order []string
	for _, f := range t.f {
		if f.a.kind != dfPrime {
			continue
		}
		root := new(big.Rat).SetFrac(big.NewInt(1), f.e.Denom())
		k := root.RatString()
		if radicals[k] == nil {
			radicals[k], exponents[k] = big.NewInt(1), root
			order = append(order, k)
		}
		radicals[k].Mul(radicals[k], new(big.Int).Exp(f.a.n, f.e.Num(), nil))
	}
	for _, k := range order {
		num = append(num, dfPowerAST(ast.NewNumberLiteral(new(big.Rat).SetInt(radicals[k])), exponents[k]))
	}
	plain, sign := dfSplitParity(t.f)
	if sign != nil {
		num = append(num, ast.NewPower(ast.NewNumberLiteral(big.NewRat(-1, 1)), v.sumAST(sign)))
	}
	factors, powers := v.joinPowers(plain)
	for _, p := range powers {
		num = append(num, ast.NewPower(v.baseAST(p.a), v.toAST(p.e)))
	}
	for _, f := range v.displayOrder(factors) {
		switch f.a.kind {
		case dfMinusOne:
			if f.e.Cmp(dfHalfRat) == 0 {
				num = append(num, ast.NewVariable("i"))
			} else {
				num = append(num, ast.NewPower(ast.NewNumberLiteral(big.NewRat(-1, 1)), ast.NewNumberLiteral(f.e)))
			}
		case dfExp:
			num = append(num, v.expAST(f.a.args[0])...)
		default:
			base := v.baseAST(f.a)
			if f.e.Sign() < 0 {
				den = append(den, dfPowerAST(base, new(big.Rat).Neg(f.e)))
			} else {
				num = append(num, dfPowerAST(base, f.e))
			}
		}
	}
	if len(num) == 0 {
		num = append(num, ast.NewNumberLiteral(big.NewRat(1, 1)))
	}
	if len(den) == 0 {
		return tidyMulAll(num)
	}
	return ast.NewDiv(tidyMulAll(num), tidyMulAll(den))
}

// displayOrder puts i and pi first, then symbols, exponentials, sums and function values.
func (v *dfEnv) displayOrder(fs []dfFactor) []dfFactor {
	var out []dfFactor
	for _, f := range fs {
		if f.a.kind != dfPrime {
			out = append(out, f)
		}
	}
	rank := func(f dfFactor) int {
		switch {
		case f.a.key == dfPiAtom.key:
			return 0
		case f.a.kind == dfMinusOne:
			return 1
		case f.a.kind == dfSymbol:
			return 2
		case f.a.kind == dfExp:
			return 3
		case f.a.kind == dfBase:
			return 4
		}
		return 5
	}
	sort.SliceStable(out, func(i, j int) bool { return rank(out[i]) < rank(out[j]) })
	return out
}

func (v *dfEnv) baseAST(a *dfAtom) ast.Expr {
	switch a.kind {
	case dfSymbol:
		return ast.NewVariable(a.name)
	case dfBase:
		return v.sumAST(a.args[0])
	}
	if dfIsCatalan(a) {
		return ast.NewVariable(ast.CatalanName)
	}
	args := make([]ast.Expr, len(a.args))
	for i, u := range a.args {
		args[i] = v.toAST(u)
	}
	if a.name == "polylog" && a.args[0].equal(dfIntForm(2)) {
		return ast.NewCall("Li_2", args[1])
	}
	return ast.NewCall(a.name, args...)
}

// expAST writes exp(u); a term c*log(b) of u is the factor b^c, and exp(1) is e.
func (v *dfEnv) expAST(u *dfForm) []ast.Expr {
	var out []ast.Expr
	rest := &dfForm{}
	for _, t := range u.terms {
		at := -1
		for i, f := range t.f {
			if f.a.kind == dfCall && f.a.name == "log" && f.e.Cmp(dfOneRat) == 0 {
				at = i
			}
		}
		if at < 0 {
			rest.terms = append(rest.terms, t)
			continue
		}
		others := append(append([]dfFactor{}, t.f[:at]...), t.f[at+1:]...)
		out = append(out, ast.NewPower(v.toAST(t.f[at].a.args[0]), v.toAST(dfTermForm(dfTerm{c: t.c, f: others}))))
	}
	if rest.isZero() {
		return out
	}
	if rest.isOne() {
		return append([]ast.Expr{ast.NewVariable("e")}, out...)
	}
	return append([]ast.Expr{ast.NewCall("exp", v.sumAST(rest))}, out...)
}

func dfPowerAST(base ast.Expr, e *big.Rat) ast.Expr {
	switch {
	case e.Cmp(dfOneRat) == 0:
		return base
	case e.Cmp(dfHalfRat) == 0:
		return ast.NewCall("sqrt", base)
	}
	return ast.NewPower(base, ast.NewNumberLiteral(e))
}

// format is the printed form of u.
func (v *dfEnv) format(u *dfForm) string {
	return TidyDisplayString(ast.Format(v.toAST(u)))
}

// readForm parses text and normalises it.
func (v *dfEnv) readForm(text string) (*dfForm, bool) {
	expr, err := parseStandaloneExpr(text)
	if err != nil {
		return nil, false
	}
	var u *dfForm
	if _, ok := dfTry(func() { u = v.fromAST(expr) }); !ok {
		return nil, false
	}
	return u, true
}
