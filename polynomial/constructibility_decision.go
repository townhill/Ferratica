package polynomial

// The exact three-valued constructibility decision (Ferratica-px7xq).
//
// A real (or complex) number is CONSTRUCTIBLE when it is a coordinate of a point reachable from
// {0, 1} by straightedge and compass; equivalently when it lies in a tower Q = K_0 < K_1 < ... < K_r
// of fields with [K_{i+1} : K_i] = 2 (the constructible numbers are the smallest subfield of C
// closed under square roots). Consequences used below, each cited where it is applied:
//
//	(T) a constructible alpha is algebraic and [Q(alpha):Q] is a power of 2 (tower law, Lang,
//	    Algebra, Ch. V, Prop 1.2, p.224);
//	(G) alpha, algebraic over Q with minimal polynomial f, is constructible iff the Galois group of
//	    f over Q is a 2-group: the splitting field L of f then has 2-power degree [L:Q] = |G|
//	    (Lang, Ch. VI, §1: for a finite Galois extension [L:Q] is the order of the group; Thm 1.1, p.262,
//	    is the correspondence between subfields and subgroups), and a finite 2-group has a chain G = G_0 > G_1 > ...
//	    > 1 with each G_{i+1} of index 2 in G_i (Lang, Ch. I, Cor 6.6, p.35), so by the Galois
//	    correspondence the fixed fields L^{G_i} form a tower of quadratic extensions of Q ending
//	    in L; conversely the Galois closure of a tower of quadratic extensions is again of 2-power
//	    degree (it is the compositum of the conjugates of the tower, each a tower of quadratic
//	    extensions), so its group is a 2-group.
//
// THE DECISION is a three-valued verdict, true / false / unknown, and each verdict carries the
// certificate that proves it. unknown is never a disguised false: it means no certificate below
// applied. The certificates, tried in this order (the first that applies decides):
//
//	1. cyclotomic atom   cos/sin/tan of a rational multiple of pi (possibly under +-, rational
//	                     affine maps): Gauss-Wantzel, see cvAtomInfoFor.
//	2. structural        built only from rationals, + - * /, integer powers and square roots (and
//	                     2^k-th roots, and constructible atoms): constructible by closure.
//	3. minimal polynomial the exact minimal polynomial over Q (constructibility_algebraic.go):
//	                     degree not a power of 2: false by (T); degree 1 or 2: true; degree 4: true
//	                     iff the resolvent cubic has a rational root (cvQuarticTwoGroup); degree
//	                     2^k >= 8: unknown (no Galois-group certificate is computed).
//	4. transcendence     pi, e, exp/log/trig of nonzero algebraic arguments and algebraic maps of
//	                     them: false by (T), with the named theorem (Hermite, Lindemann).
//	5. everything else   unknown.

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

type cvVerdict int

const (
	cvUnknown cvVerdict = iota
	cvTrue
	cvFalse
)

func (v cvVerdict) String() string {
	switch v {
	case cvTrue:
		return "true"
	case cvFalse:
		return "false"
	}
	return "unknown"
}

// cvResult is a verdict together with the certificate that proves it.
type cvResult struct {
	Verdict cvVerdict
	Route   string     // cyclotomic | structural | minimal_polynomial | transcendental | undecided
	Kind    string     // short tag of the obstruction/witness: degree | galois | transcendence | ...
	Degree  *big.Int   // [Q(alpha):Q] when known
	MinPoly []*big.Rat // monic minimal polynomial over Q (ascending) when computed
	Reason  string     // the certificate, with the theorem used
}

// ---------------------------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------------------------

func decideConstructibleNumber(expr string) (cvResult, error) {
	text := strings.TrimSpace(expr)
	if text == "" {
		return cvResult{}, fmt.Errorf("constructibility requires an expression")
	}
	node, err := parseStandaloneExpr(text)
	if err != nil {
		return cvResult{}, err
	}
	return cvDecideNode(node)
}

func cvDecideNode(node ast.Expr) (cvResult, error) {
	// 1. cyclotomic atom (Gauss-Wantzel), also under rational affine maps x -> a x + b.
	if res, ok, err := cvDecideAtomRoute(node); err != nil {
		return cvResult{}, err
	} else if ok {
		return res, nil
	}
	// 2. structural positive.
	notes := &cvNotes{}
	ok, err := cvStructural(node, notes)
	if err != nil {
		return cvResult{}, err
	}
	if ok {
		res := cvResult{
			Verdict: cvTrue,
			Route:   "structural",
			Kind:    "closure",
			Reason: "built only from rational numbers, + - * /, integer powers and square roots" + notes.text() +
				"; the constructible numbers form a field closed under square roots (every straightedge-and-compass " +
				"construction step is one of these operations)",
		}
		if cvNodeCount(node) <= 10 { // display only: the verdict above does not depend on it
			if alg, err := cvBuild(node); err == nil {
				res.MinPoly = alg.poly
				res.Degree = big.NewInt(int64(alg.degree()))
			}
		}
		return res, nil
	}
	// 3. algebraic: the exact minimal polynomial over Q.
	alg, engErr := cvBuild(node)
	if engErr == nil {
		return cvDecideMinPoly(alg.poly), nil
	}
	if errors.Is(engErr, errCvUndefined) {
		return cvResult{}, fmt.Errorf("%v: %s", errCvUndefined, formatExpr(node))
	}
	// 3b. a pure radical a^(p/q) beyond the engine's degree cap (Capelli).
	if res, ok := cvPureRadical(node); ok {
		return res, nil
	}
	// 4. transcendental.
	if why, ok := cvTranscendental(node); ok {
		return cvResult{
			Verdict: cvFalse,
			Route:   "transcendental",
			Kind:    "transcendence",
			Reason: why + "; a constructible number is algebraic over Q of degree a power of 2 (tower law, Lang, " +
				"Algebra, Ch. V, Prop 1.2, p.224), so it is not constructible",
		}, nil
	}
	// 5. unknown.
	return cvResult{
		Verdict: cvUnknown,
		Route:   "undecided",
		Kind:    "undecided",
		Reason: "no certificate applies: not a cyclotomic atom, not built from square roots alone, the exact " +
			"minimal-polynomial engine declined (" + cvTrimErr(engErr) + "), and no transcendence theorem applies",
	}, nil
}

func cvTrimErr(err error) string {
	s := err.Error()
	for _, sentinel := range []error{errCvUnsupported, errCvCap, errCvComplex} {
		s = strings.TrimPrefix(s, sentinel.Error()+": ")
	}
	return s
}

type cvNotes struct{ atoms []string }

func (n *cvNotes) text() string {
	if n == nil || len(n.atoms) == 0 {
		return ""
	}
	return " and constructible trigonometric atoms (" + strings.Join(n.atoms, "; ") + ")"
}

func cvNodeCount(n ast.Expr) int {
	switch e := n.(type) {
	case *ast.UnaryExpr:
		return 1 + cvNodeCount(e.Expr)
	case *ast.BinaryExpr:
		return 1 + cvNodeCount(e.Left) + cvNodeCount(e.Right)
	case *ast.CallExpr:
		c := 1
		for _, a := range e.Args {
			c += cvNodeCount(a)
		}
		return c
	}
	return 1
}

// ---------------------------------------------------------------------------------------------
// Certificate 1: cyclotomic atoms (Gauss-Wantzel)
// ---------------------------------------------------------------------------------------------

type cvAtomInfo struct {
	n             *big.Int // cos(2*pi*k/n), gcd(k, n) = 1
	degree        *big.Int // [Q(cos(2*pi/n)):Q]
	constructible bool
	cert          string
}

// cvAtomInfoFor decides cos/sin/tan(r*pi), r rational.
//
// cos(r pi) = cos(2 pi k / n) with gcd(k, n) = 1, n the denominator of r/2. By Lang, Algebra, VI
// Thm 3.1, [Q(zeta_n):Q] = phi(n) with Galois group (Z/n)^*. For n >= 3, Q(cos(2 pi k/n)) is the
// fixed field of complex conjugation (the class of -1), the maximal real subfield of Q(zeta_n): it is
// Galois over Q with abelian group (Z/n)^*/{+-1} of order phi(n)/2, and it does not depend on k
// (gcd(k, n) = 1). Hence its degree phi(n)/2 is a power of 2 iff phi(n) is, i.e. iff
// n = 2^a * (distinct Fermat primes) -- the Gauss-Wantzel criterion, which is exactly what
// constructiblePolygonReportBig tests, so the angle, the polygon and the number agree. When phi(n)
// is a power of 2 the group is an abelian 2-group and the field is a tower of quadratic extensions
// (G); otherwise the degree is not a power of 2 and (T) excludes it.
//
// sin(r pi) = cos((1/2 - r) pi). tan(r pi) is constructible iff cos(r pi) is: tan^2 = 1/cos^2 - 1
// gives cos^2 = 1/(1 + tan^2), and cos, sin = +-sqrt(1 - cos^2) are constructible together.
func cvAtomInfoFor(fn string, r *big.Rat) (cvAtomInfo, error) {
	angle := r
	switch fn {
	case "sin":
		angle = new(big.Rat).Sub(cvHalf, r)
	case "tan":
		if cvCosIndex(r).Cmp(big.NewInt(4)) == 0 {
			return cvAtomInfo{}, fmt.Errorf("%w: tan(%s*pi) has cos = 0", errCvUndefined, r.RatString())
		}
	}
	n := cvCosIndex(angle)
	info := cvAtomInfo{n: n}
	if n.Cmp(big.NewInt(2)) <= 0 {
		info.degree = big.NewInt(1)
		info.constructible = true
		info.cert = fmt.Sprintf("%s(%s*pi) = +-1 is rational", fn, r.RatString())
		return info, nil
	}
	report, err := constructiblePolygonReportBig(n)
	if err != nil {
		return cvAtomInfo{}, err
	}
	info.degree = new(big.Int).Rsh(report.phi, 1)
	info.constructible = report.constructible
	head := fmt.Sprintf("cos(2*pi*k/%s) with gcd(k,%s) = 1 generates the maximal real subfield of Q(zeta_%s), "+
		"Galois over Q with abelian group (Z/%s)^*/{+-1} of order phi(%s)/2 = %s (Lang, Algebra, VI Thm 3.1, p.278: [Q(zeta_n):Q] = phi(n))",
		n, n, n, n, n, info.degree)
	if report.constructible {
		info.cert = head + fmt.Sprintf("; phi(%s) = %s is a power of 2 (%s, Gauss-Wantzel), so the group is a 2-group and the field a tower of quadratic extensions",
			n, report.phi, report.certificate)
	} else {
		info.cert = head + fmt.Sprintf("; phi(%s) = %s is not a power of 2 (%s, Gauss-Wantzel), so the degree %s is not a power of 2 and a constructible number must have 2-power degree (tower law, Lang, Algebra, Ch. V, Prop 1.2, p.224)",
			n, report.phi, report.certificate, info.degree)
	}
	return info, nil
}

// cvPeelAffine strips rational affine wrappers x -> a x + b (a != 0), which preserve
// constructibility in both directions (the constructible numbers are a field containing Q).
func cvPeelAffine(n ast.Expr) (ast.Expr, bool) {
	peeled := false
	for {
		switch e := n.(type) {
		case *ast.UnaryExpr:
			n, peeled = e.Expr, true
			continue
		case *ast.BinaryExpr:
			lq, lok := evalNumericRat(e.Left)
			rq, rok := evalNumericRat(e.Right)
			switch e.Op {
			case ast.BinaryAdd, ast.BinarySub:
				if lok && !rok {
					n, peeled = e.Right, true
					continue
				}
				if rok && !lok {
					n, peeled = e.Left, true
					continue
				}
			case ast.BinaryMul:
				if lok && !rok && lq.Sign() != 0 {
					n, peeled = e.Right, true
					continue
				}
				if rok && !lok && rq.Sign() != 0 {
					n, peeled = e.Left, true
					continue
				}
			case ast.BinaryDiv:
				if rok && !lok && rq.Sign() != 0 {
					n, peeled = e.Left, true
					continue
				}
			}
		}
		return n, peeled
	}
}

func cvDecideAtomRoute(node ast.Expr) (cvResult, bool, error) {
	core, peeled := cvPeelAffine(node)
	fn, r, ok := cvTrigAtom(core)
	if !ok {
		return cvResult{}, false, nil
	}
	info, err := cvAtomInfoFor(fn, r)
	if err != nil {
		return cvResult{}, false, err
	}
	res := cvResult{Route: "cyclotomic", Kind: "gauss-wantzel", Reason: info.cert}
	if fn != "tan" { // cos and sin(r pi) ARE cos(2 pi k/n) for the n of the certificate; tan is another number
		res.Degree = info.degree
	}
	if peeled {
		res.Reason = "the expression is a rational affine image of " + formatExpr(core) + ", which preserves constructibility; " + res.Reason
	}
	if info.constructible {
		res.Verdict = cvTrue
	} else {
		res.Verdict = cvFalse
		res.Kind = "degree"
	}
	if alg, err := cvBuild(node); err == nil {
		res.MinPoly = alg.poly
		res.Degree = big.NewInt(int64(alg.degree()))
	}
	return res, true, nil
}

// ---------------------------------------------------------------------------------------------
// Certificate 2: structural
// ---------------------------------------------------------------------------------------------

// cvStructural reports whether n is constructible by construction: a tree of rational numbers,
// i-literals with integer parts, + - *, / by a provably nonzero denominator, integer powers
// (negative ones of a provably nonzero base), square roots, rational powers p/q and roots with q a
// power of 2 (x^(1/2^s) is s nested square roots), and constructible cos/sin/tan atoms. An error is
// returned only for an undefined expression (tan at a pole).
func cvStructural(n ast.Expr, notes *cvNotes) (bool, error) {
	switch e := n.(type) {
	case *ast.NumberLiteral:
		return e != nil && e.Value != nil, nil
	case *ast.ComplexLiteral:
		return e != nil && e.Real != nil && e.Imag != nil && e.Real.IsInt() && e.Imag.IsInt(), nil
	case *ast.UnaryExpr:
		return cvStructural(e.Expr, notes)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			l, err := cvStructural(e.Left, notes)
			if err != nil || !l {
				return false, err
			}
			return cvStructural(e.Right, notes)
		case ast.BinaryDiv:
			l, err := cvStructural(e.Left, notes)
			if err != nil || !l {
				return false, err
			}
			if cvConstZero(e.Right) {
				return false, fmt.Errorf("%w: %s", errCvUndefined, formatExpr(e))
			}
			r, err := cvStructural(e.Right, notes)
			if err != nil || !r {
				return false, err
			}
			return cvProvedNonzero(e.Right), nil
		case ast.BinaryPow:
			exp, ok := evalNumericRat(e.Right)
			if !ok {
				return false, nil
			}
			if !exp.IsInt() && !cvIsPowerOfTwoBig(exp.Denom()) {
				return false, nil
			}
			b, err := cvStructural(e.Left, notes)
			if err != nil || !b {
				return false, err
			}
			if exp.Sign() <= 0 {
				if cvConstZero(e.Left) {
					return false, fmt.Errorf("%w: %s", errCvUndefined, formatExpr(e))
				}
				return cvProvedNonzero(e.Left), nil
			}
			return true, nil
		}
		return false, nil
	case *ast.CallExpr:
		name := cvCallName(e)
		switch name {
		case "sqrt":
			if len(e.Args) != 1 {
				return false, nil
			}
			return cvStructural(e.Args[0], notes)
		case "root", "nthroot", "surd":
			if len(e.Args) != 2 {
				return false, nil
			}
			idx, ok := evalNumericRat(e.Args[1])
			if !ok || !idx.IsInt() || idx.Sign() <= 0 || !cvIsPowerOfTwoBig(idx.Num()) || idx.Num().Cmp(big.NewInt(1)) == 0 {
				return false, nil
			}
			return cvStructural(e.Args[0], notes)
		}
		if fn, r, ok := cvTrigAtom(e); ok {
			info, err := cvAtomInfoFor(fn, r)
			if err != nil || !info.constructible {
				return false, err
			}
			if info.n.Cmp(big.NewInt(2)) > 0 && notes != nil {
				notes.atoms = append(notes.atoms, fmt.Sprintf("%s: cos(2*pi*k/%s), phi(%s) a power of 2, Gauss-Wantzel", formatExpr(e), info.n, info.n))
			}
			return true, nil
		}
	}
	return false, nil
}

func cvIsPowerOfTwoBig(x *big.Int) bool {
	return x != nil && x.Sign() > 0 && new(big.Int).And(x, new(big.Int).Sub(x, big.NewInt(1))).Sign() == 0
}

// ---------------------------------------------------------------------------------------------
// Nonzero proofs and syntactic classification
// ---------------------------------------------------------------------------------------------

// cvConstGaussian evaluates a constant Gaussian-rational expression exactly.
func cvConstGaussian(n ast.Expr) (re, im *big.Rat, ok bool) {
	switch e := n.(type) {
	case *ast.NumberLiteral:
		if e == nil || e.Value == nil {
			return nil, nil, false
		}
		return new(big.Rat).Set(e.Value), new(big.Rat), true
	case *ast.ComplexLiteral:
		if e == nil || e.Real == nil || e.Imag == nil || !e.Real.IsInt() || !e.Imag.IsInt() {
			return nil, nil, false
		}
		a, _ := e.Real.Rat(nil)
		b, _ := e.Imag.Rat(nil)
		return a, b, true
	case *ast.UnaryExpr:
		a, b, ok := cvConstGaussian(e.Expr)
		if !ok {
			return nil, nil, false
		}
		if e.Op == ast.UnaryMinus {
			return a.Neg(a), b.Neg(b), true
		}
		return a, b, true
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			k, kok := evalNumericRat(e.Right)
			a, b, ok := cvConstGaussian(e.Left)
			if !ok || !kok || !k.IsInt() || !k.Num().IsInt64() || k.Num().Int64() > cvPowerCap || k.Num().Int64() < -cvPowerCap {
				return nil, nil, false
			}
			kk := k.Num().Int64()
			neg := kk < 0
			if neg {
				kk = -kk
			}
			rr, ri := big.NewRat(1, 1), new(big.Rat)
			for i := int64(0); i < kk; i++ {
				rr, ri = new(big.Rat).Sub(new(big.Rat).Mul(rr, a), new(big.Rat).Mul(ri, b)),
					new(big.Rat).Add(new(big.Rat).Mul(rr, b), new(big.Rat).Mul(ri, a))
			}
			if neg {
				return cvGaussInv(rr, ri)
			}
			return rr, ri, true
		}
		a, b, okA := cvConstGaussian(e.Left)
		c, d, okB := cvConstGaussian(e.Right)
		if !okA || !okB {
			return nil, nil, false
		}
		switch e.Op {
		case ast.BinaryAdd:
			return a.Add(a, c), b.Add(b, d), true
		case ast.BinarySub:
			return a.Sub(a, c), b.Sub(b, d), true
		case ast.BinaryMul:
			return new(big.Rat).Sub(new(big.Rat).Mul(a, c), new(big.Rat).Mul(b, d)),
				new(big.Rat).Add(new(big.Rat).Mul(a, d), new(big.Rat).Mul(b, c)), true
		case ast.BinaryDiv:
			ic, id, ok := cvGaussInv(c, d)
			if !ok {
				return nil, nil, false
			}
			return new(big.Rat).Sub(new(big.Rat).Mul(a, ic), new(big.Rat).Mul(b, id)),
				new(big.Rat).Add(new(big.Rat).Mul(a, id), new(big.Rat).Mul(b, ic)), true
		}
	}
	return nil, nil, false
}

// cvConstZero reports whether n is a constant Gaussian-rational expression that is exactly 0.
func cvConstZero(n ast.Expr) bool {
	re, im, ok := cvConstGaussian(n)
	return ok && re.Sign() == 0 && im.Sign() == 0
}

func cvGaussInv(a, b *big.Rat) (*big.Rat, *big.Rat, bool) {
	norm := new(big.Rat).Add(new(big.Rat).Mul(a, a), new(big.Rat).Mul(b, b))
	if norm.Sign() == 0 {
		return nil, nil, false
	}
	return new(big.Rat).Quo(a, norm), new(big.Rat).Quo(new(big.Rat).Neg(b), norm), true
}

// cvTrigSign is the sign of cos/sin(r*pi), exact (0 at the zeros).
func cvTrigSign(fn string, r *big.Rat) int {
	t := new(big.Rat).Set(r)
	if fn == "sin" {
		t.Sub(cvHalf, t) // sin(r pi) = cos((1/2 - r) pi)
	}
	two := big.NewRat(2, 1)
	q := new(big.Rat).Quo(t, two)
	t.Sub(t, new(big.Rat).Mul(two, new(big.Rat).SetInt(new(big.Int).Div(q.Num(), q.Denom())))) // [0,2)
	if t.Cmp(cvHalf) == 0 || t.Cmp(big.NewRat(3, 2)) == 0 {
		return 0
	}
	if t.Cmp(cvHalf) < 0 || t.Cmp(big.NewRat(3, 2)) > 0 {
		return 1
	}
	return -1
}

// cvSyntacticSign returns +1 or -1 when the sign of the real-valued expression follows from its
// shape alone, and 0 when it does not (0 does not mean "zero").
func cvSyntacticSign(n ast.Expr) int {
	if q, ok := evalNumericRat(n); ok {
		return q.Sign()
	}
	switch e := n.(type) {
	case *ast.UnaryExpr:
		s := cvSyntacticSign(e.Expr)
		if e.Op == ast.UnaryMinus {
			return -s
		}
		return s
	case *ast.BinaryExpr:
		l, r := cvSyntacticSign(e.Left), cvSyntacticSign(e.Right)
		switch e.Op {
		case ast.BinaryAdd:
			if l != 0 && l == r {
				return l
			}
		case ast.BinarySub:
			if l != 0 && l == -r {
				return l
			}
		case ast.BinaryMul, ast.BinaryDiv:
			return l * r
		case ast.BinaryPow:
			if l > 0 {
				return 1
			}
			if k, ok := evalNumericRat(e.Right); ok && l < 0 && k.IsInt() {
				if k.Num().Bit(0) == 1 {
					return -1
				}
				return 1
			}
		}
	case *ast.CallExpr:
		switch cvCallName(e) {
		case "sqrt", "cbrt", "cuberoot":
			if len(e.Args) == 1 && cvSyntacticSign(e.Args[0]) > 0 {
				return 1
			}
		case "root", "nthroot", "surd":
			if len(e.Args) == 2 && cvSyntacticSign(e.Args[0]) > 0 {
				return 1
			}
		}
		if fn, r, ok := cvTrigAtom(e); ok {
			switch fn {
			case "cos", "sin":
				return cvTrigSign(fn, r)
			case "tan":
				return cvTrigSign("sin", r) * cvTrigSign("cos", r)
			}
		}
	}
	return 0
}

// cvProvedNonzero is true only when n is PROVED nonzero: a nonzero constant Gaussian rational, a
// syntactically signed real expression, or an algebraic number whose exact minimal polynomial is
// not x. false means "not proved", not "zero".
func cvProvedNonzero(n ast.Expr) bool {
	if re, im, ok := cvConstGaussian(n); ok {
		return re.Sign() != 0 || im.Sign() != 0
	}
	if cvSyntacticSign(n) != 0 {
		return true
	}
	if alg, err := cvBuild(n); err == nil {
		return !alg.isZero()
	}
	return false
}

// cvAlgebraicSyntax reports whether n is algebraic over Q by its shape alone: the algebraic numbers
// form a field closed under rational powers (roots), and cos/sin/tan of a rational multiple of pi
// lie in a cyclotomic field.
func cvAlgebraicSyntax(n ast.Expr) bool {
	switch e := n.(type) {
	case *ast.NumberLiteral:
		return e != nil && e.Value != nil
	case *ast.ComplexLiteral:
		return e != nil && e.Real != nil && e.Imag != nil && e.Real.IsInt() && e.Imag.IsInt()
	case *ast.UnaryExpr:
		return cvAlgebraicSyntax(e.Expr)
	case *ast.BinaryExpr:
		if e.Op == ast.BinaryPow {
			_, ok := evalNumericRat(e.Right)
			return ok && cvAlgebraicSyntax(e.Left)
		}
		return cvAlgebraicSyntax(e.Left) && cvAlgebraicSyntax(e.Right)
	case *ast.CallExpr:
		switch cvCallName(e) {
		case "sqrt", "cbrt", "cuberoot":
			return len(e.Args) == 1 && cvAlgebraicSyntax(e.Args[0])
		case "root", "nthroot", "surd":
			if len(e.Args) != 2 {
				return false
			}
			_, ok := evalNumericRat(e.Args[1])
			return ok && cvAlgebraicSyntax(e.Args[0])
		}
		_, _, ok := cvTrigAtom(e)
		return ok
	}
	return false
}

// ---------------------------------------------------------------------------------------------
// Certificate 3: the minimal polynomial
// ---------------------------------------------------------------------------------------------

func cvPolyString(c []*big.Rat) string { return polyOverFieldFromRatCoeffs(c, "x").String() }

func cvDecideMinPoly(poly []*big.Rat) cvResult {
	d := len(poly) - 1
	res := cvResult{Route: "minimal_polynomial", Degree: big.NewInt(int64(d)), MinPoly: poly}
	ps := cvPolyString(poly)
	switch {
	case d == 1:
		res.Verdict, res.Kind = cvTrue, "degree"
		res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree 1: the number is rational", ps)
	case d == 2:
		res.Verdict, res.Kind = cvTrue, "degree"
		res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree 2: the number is a square root of a rational plus a rational, "+
			"a quadratic extension of Q", ps)
	case d&(d-1) != 0:
		res.Verdict, res.Kind = cvFalse, "degree"
		res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree %d, which is not a power of 2; a constructible number has "+
			"2-power degree over Q (tower law, Lang, Algebra, Ch. V, Prop 1.2, p.224)", ps, d)
	case d == 4:
		twoGroup, nRoots, cubic, err := cvQuarticTwoGroup(poly)
		if err != nil {
			res.Verdict, res.Kind = cvUnknown, "undecided"
			res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree 4, but its resolvent cubic could not be factored (%s)", ps, cvTrimErr(err))
			return res
		}
		cs := cvPolyString(cubic)
		if twoGroup {
			res.Verdict, res.Kind = cvTrue, "galois"
			res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree 4; its resolvent cubic %s has %d rational root(s), so the Galois "+
				"group acts on the three pairings of the roots through a group of order <= 2 and is C4, V4 or D4, a 2-group: the number lies in a tower of "+
				"quadratic extensions (criterion (G); Kappe-Warren, Amer. Math. Monthly 96 (1989) 133-137)", ps, cs, nRoots)
		} else {
			res.Verdict, res.Kind = cvFalse, "galois"
			res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree 4; its resolvent cubic %s is irreducible over Q, so the Galois "+
				"group is transitive on the three pairings of the roots: it is A4 or S4 (order 12 or 24), not a 2-group, so the number is not "+
				"constructible (criterion (G); Kappe-Warren, Amer. Math. Monthly 96 (1989) 133-137)", ps, cs)
		}
	default:
		res.Verdict, res.Kind = cvUnknown, "undecided"
		res.Reason = fmt.Sprintf("the minimal polynomial over Q is %s, of degree %d, a power of 2 (necessary, not sufficient): constructibility "+
			"then needs the Galois group of the polynomial to be a 2-group (criterion (G)), and no certificate for that is computed in degree >= 8", ps, d)
	}
	return res
}

// cvQuarticTwoGroup decides whether the Galois group over Q of the IRREDUCIBLE monic quartic
// x^4 + a x^3 + b x^2 + c x + d is a 2-group, i.e. one of the transitive subgroups C4, V4, D4 of S4
// of 2-power order (the others, A4 and S4, have order 12 and 24).
//
// With x = y - a/4 the quartic is y^4 + p y^2 + q y + r, p = b - 3a^2/8, q = c - ab/2 + a^3/8,
// r = d - ac/4 + a^2 b/16 - 3a^4/256, and for the roots y_1..y_4 (sum 0) the three numbers
// (y_1+y_2)^2, (y_1+y_3)^2, (y_1+y_4)^2 are the roots of the resolvent cubic
// z^3 + 2p z^2 + (p^2 - 4r) z - q^2. They are pairwise distinct (equality would force two roots y_i
// equal), and (y_i+y_j)^2 = (y_k+y_l)^2 depends only on the pairing {ij|kl}. The Galois group G
// permutes the three pairings through its image in S_3, so a pairing is G-fixed, i.e. its cubic root
// is rational, iff that image fixes a point: image of order <= 2. G is transitive of degree 4 with
// image of order <= 2 exactly when G is C4, V4 or D4; A4 has image C3 and S4 has image S3, both
// transitive on the pairings, so the cubic is irreducible for them (Kappe-Warren 1989).
func cvQuarticTwoGroup(poly []*big.Rat) (twoGroup bool, rationalRoots int, cubic []*big.Rat, err error) {
	if len(poly) != 5 {
		return false, 0, nil, fmt.Errorf("not a quartic")
	}
	a, b, c, d := poly[3], poly[2], poly[1], poly[0]
	r8, r16, r256 := big.NewRat(1, 8), big.NewRat(1, 16), big.NewRat(1, 256)
	sq := func(x *big.Rat) *big.Rat { return new(big.Rat).Mul(x, x) }
	mul := func(xs ...*big.Rat) *big.Rat {
		out := big.NewRat(1, 1)
		for _, x := range xs {
			out = new(big.Rat).Mul(out, x)
		}
		return out
	}
	// p = b - 3a^2/8
	p := new(big.Rat).Sub(b, mul(big.NewRat(3, 1), r8, sq(a)))
	// q = c - ab/2 + a^3/8
	q := new(big.Rat).Add(new(big.Rat).Sub(c, mul(big.NewRat(1, 2), a, b)), mul(r8, a, a, a))
	// r = d - ac/4 + a^2 b/16 - 3a^4/256
	r := new(big.Rat).Sub(d, mul(big.NewRat(1, 4), a, c))
	r.Add(r, mul(r16, a, a, b))
	r.Sub(r, mul(big.NewRat(3, 1), r256, a, a, a, a))
	cubic = []*big.Rat{
		new(big.Rat).Neg(sq(q)),
		new(big.Rat).Sub(sq(p), mul(big.NewRat(4, 1), r)),
		mul(big.NewRat(2, 1), p),
		big.NewRat(1, 1),
	}
	factors, err := cvFactorQ(cubic)
	if err != nil {
		return false, 0, cubic, err
	}
	for _, f := range factors {
		if len(f) == 2 {
			rationalRoots++
		}
	}
	return rationalRoots > 0, rationalRoots, cubic, nil
}

// ---------------------------------------------------------------------------------------------
// Certificate 3b: a pure radical, any index (Capelli)
// ---------------------------------------------------------------------------------------------

// cvPureRadicalParts recognizes a^(p/q), sqrt/cbrt/cuberoot(a) and root(a, q) for a rational a > 0
// and returns p/q in lowest terms (q >= 2).
func cvPureRadicalParts(n ast.Expr) (a *big.Rat, q int64, ok bool) {
	var arg ast.Expr
	var exp *big.Rat
	switch e := n.(type) {
	case *ast.BinaryExpr:
		if e.Op != ast.BinaryPow {
			return nil, 0, false
		}
		k, kok := evalNumericRat(e.Right)
		if !kok || k.IsInt() {
			return nil, 0, false
		}
		arg, exp = e.Left, k
	case *ast.CallExpr:
		switch cvCallName(e) {
		case "sqrt":
			if len(e.Args) != 1 {
				return nil, 0, false
			}
			arg, exp = e.Args[0], big.NewRat(1, 2)
		case "cbrt", "cuberoot":
			if len(e.Args) != 1 {
				return nil, 0, false
			}
			arg, exp = e.Args[0], big.NewRat(1, 3)
		case "root", "nthroot", "surd":
			if len(e.Args) != 2 {
				return nil, 0, false
			}
			idx, iok := evalNumericRat(e.Args[1])
			if !iok || !idx.IsInt() || idx.Sign() <= 0 {
				return nil, 0, false
			}
			arg, exp = e.Args[0], new(big.Rat).Inv(idx)
		default:
			return nil, 0, false
		}
	default:
		return nil, 0, false
	}
	base, bok := evalNumericRat(arg)
	if !bok || base.Sign() <= 0 || !exp.Denom().IsInt64() || exp.Denom().Int64() < 2 {
		return nil, 0, false
	}
	return base, exp.Denom().Int64(), true
}

// cvPureRadical decides the positive real number alpha = a^(p/q) (a rational > 0, gcd(p,q) = 1) of
// ANY index q, including those above the engine's degree cap. Q(a^(p/q)) = Q(a^(1/q)) because
// gcd(p, q) = 1. Write a = prod l^(e_l) over the primes l (e_l in Z, negative for the denominator),
// G = gcd(e_l) (G = 0 for a = 1) and g = gcd(q, G): g is the largest divisor of q for which a is a
// g-th power b^g with b > 0 rational. The positive real root alpha of x^q = a satisfies
// alpha^(q/g) = b, and b is not a l-th power for any prime l | q/g (else a would be a (g l)-th power
// with g l | q, against maximality of g), while b > 0 is never in -4 Q^4: by Capelli's theorem (Lang,
// Algebra, VI Thm 9.1, p.297) x^(q/g) - b is irreducible, so [Q(a^(1/q)):Q] = q/g. A degree that is
// a power of 2 gives a number lying in b^(1/2^s), nested square roots of a rational: constructible.
func cvPureRadical(node ast.Expr) (cvResult, bool) {
	a, q, ok := cvPureRadicalParts(node)
	if !ok {
		return cvResult{}, false
	}
	G := new(big.Int)
	for _, part := range []*big.Int{a.Num(), a.Denom()} {
		if part.Cmp(big.NewInt(1)) == 0 {
			continue
		}
		factors, err := FactorIntMCA(part)
		if err != nil {
			return cvResult{}, false
		}
		for _, f := range factors {
			G.GCD(nil, nil, G, big.NewInt(int64(f.Exp)))
		}
	}
	g := new(big.Int).GCD(nil, nil, big.NewInt(q), G)
	if G.Sign() == 0 { // a = 1
		g = big.NewInt(q)
	}
	d := new(big.Int).Div(big.NewInt(q), g)
	res := cvResult{Route: "minimal_polynomial", Kind: "degree", Degree: d}
	why := fmt.Sprintf("the number is a^(p/q) with a = %s > 0 and q = %d; a is a perfect g-th power for exactly the divisors of g = %s (the gcd of q and the prime exponents of a), "+
		"so b = a^(1/g) is rational and the number generates Q(b^(1/%s)), where x^%s - b is irreducible over Q by Capelli's theorem (Lang, Algebra, VI Thm 9.1, p.297): "+
		"its degree over Q is %s", a.RatString(), q, g, d, d, d)
	if cvIsPowerOfTwoBig(d) {
		res.Verdict = cvTrue
		res.Reason = why + ", a power of 2, and b^(1/" + d.String() + ") is a nest of square roots of a rational"
	} else {
		res.Verdict = cvFalse
		res.Reason = why + ", which is not a power of 2; a constructible number has 2-power degree (tower law, Lang, Algebra, Ch. V, Prop 1.2, p.224)"
	}
	return res, true
}

// ---------------------------------------------------------------------------------------------
// Certificate 4: transcendence
// ---------------------------------------------------------------------------------------------

// cvTranscendental returns the certificate that n is transcendental over Q. The theorems:
//
//	Hermite (1873): e is transcendental. Lindemann (1882): pi is transcendental, and e^a is
//	transcendental for every algebraic a != 0 (the Lindemann-Weierstrass theorem). Consequences:
//	log a (a algebraic, a != 0, 1; any branch) is transcendental, since an algebraic log a = b != 0
//	would make a = e^b transcendental; cos a, sin a, tan a (a algebraic != 0) are transcendental,
//	since e^(i a) (resp. e^(2 i a)) would then be algebraic.
//
// and the algebraic numbers form a field closed under rational powers, so a field operation with a
// nonzero algebraic operand, or a nonzero rational power, preserves transcendence.
func cvTranscendental(n ast.Expr) (string, bool) {
	algNonzero := func(x ast.Expr) bool { return cvAlgebraicSyntax(x) && cvProvedNonzero(x) }
	switch e := n.(type) {
	case *ast.Symbol:
		switch {
		case strings.EqualFold(e.Name, "pi"):
			return "pi is transcendental (Lindemann 1882)", true
		case e.Name == "e":
			return "e is transcendental (Hermite 1873)", true
		}
	case *ast.UnaryExpr:
		return cvTranscendental(e.Expr)
	case *ast.BinaryExpr:
		switch e.Op {
		case ast.BinaryAdd, ast.BinarySub:
			if why, ok := cvTranscendental(e.Left); ok && cvAlgebraicSyntax(e.Right) {
				return why + ", and a transcendental number plus or minus an algebraic number is transcendental (the algebraic numbers form a field)", true
			}
			if why, ok := cvTranscendental(e.Right); ok && cvAlgebraicSyntax(e.Left) {
				return why + ", and an algebraic number plus or minus a transcendental number is transcendental (the algebraic numbers form a field)", true
			}
		case ast.BinaryMul:
			if why, ok := cvTranscendental(e.Left); ok && algNonzero(e.Right) {
				return why + ", and a transcendental number times a nonzero algebraic number is transcendental (the algebraic numbers form a field)", true
			}
			if why, ok := cvTranscendental(e.Right); ok && algNonzero(e.Left) {
				return why + ", and a nonzero algebraic number times a transcendental number is transcendental (the algebraic numbers form a field)", true
			}
		case ast.BinaryDiv:
			if why, ok := cvTranscendental(e.Left); ok && algNonzero(e.Right) {
				return why + ", and a transcendental number divided by a nonzero algebraic number is transcendental (the algebraic numbers form a field)", true
			}
			if why, ok := cvTranscendental(e.Right); ok && algNonzero(e.Left) {
				return why + ", and a nonzero algebraic number divided by a transcendental number is transcendental (the algebraic numbers form a field)", true
			}
		case ast.BinaryPow:
			if k, ok := evalNumericRat(e.Right); ok && k.Sign() != 0 {
				if why, ok := cvTranscendental(e.Left); ok {
					return why + fmt.Sprintf(", and a nonzero rational power (exponent %s) of a transcendental number is transcendental (x^(p/q) algebraic would make x^p algebraic)", k.RatString()), true
				}
			}
		}
	case *ast.CallExpr:
		name := cvCallName(e)
		switch name {
		case "sqrt", "cbrt", "cuberoot":
			if len(e.Args) == 1 {
				if why, ok := cvTranscendental(e.Args[0]); ok {
					return why + ", and a root of a transcendental number is transcendental (a root that is algebraic would make its power algebraic)", true
				}
			}
		case "root", "nthroot", "surd":
			if len(e.Args) == 2 {
				if why, ok := cvTranscendental(e.Args[0]); ok {
					return why + ", and a root of a transcendental number is transcendental (a root that is algebraic would make its power algebraic)", true
				}
			}
		case "exp":
			if len(e.Args) == 1 && algNonzero(e.Args[0]) {
				return fmt.Sprintf("exp(%s) is transcendental: e^a is transcendental for every algebraic a != 0 (Lindemann 1882, Lindemann-Weierstrass)", formatExpr(e.Args[0])), true
			}
		case "log", "ln":
			if len(e.Args) == 1 && algNonzero(e.Args[0]) && cvProvedNonzero(ast.NewSub(e.Args[0], ast.NewNumberLiteral(big.NewRat(1, 1)))) {
				return fmt.Sprintf("%s(%s) is transcendental: an algebraic value b = log a != 0 would make a = e^b transcendental (Lindemann 1882)", name, formatExpr(e.Args[0])), true
			}
		case "cos", "sin", "tan":
			if len(e.Args) == 1 && algNonzero(e.Args[0]) {
				return fmt.Sprintf("%s(%s) is transcendental: for algebraic a != 0 an algebraic %s a would make e^(i a) (resp. e^(2 i a)) algebraic, contradicting Lindemann-Weierstrass", name, formatExpr(e.Args[0]), name), true
			}
		}
	}
	return "", false
}

// ---------------------------------------------------------------------------------------------
// Public string API
// ---------------------------------------------------------------------------------------------

// cvRequireRationalBase rejects a base field other than Q: the decision is over Q and ignoring the
// argument would answer a different question.
func cvRequireRationalBase(name string, baseOpt []string) error {
	for _, b := range baseOpt {
		switch strings.ToLower(strings.TrimSpace(b)) {
		case "q", "qq", "rationals", "rational":
			continue
		}
		return fmt.Errorf("%s: base field %q is not supported; the decision is over Q", name, strings.TrimSpace(b))
	}
	return nil
}

// IsConstructibleNumberString decides whether the number is constructible with straightedge and
// compass: "true", "false", or "unknown" (no certificate applies). Use
// ConstructibilityDegreeDataString for the certificate.
func IsConstructibleNumberString(expr string, baseOpt ...string) (string, error) {
	if err := cvRequireRationalBase("is_constructible_number", baseOpt); err != nil {
		return "", err
	}
	res, err := decideConstructibleNumber(expr)
	if err != nil {
		return "", err
	}
	return res.Verdict.String(), nil
}

func ConstructibilityDegreeDataString(expr string, baseOpt ...string) (string, error) {
	if err := cvRequireRationalBase("constructibility_degree_data", baseOpt); err != nil {
		return "", err
	}
	res, err := decideConstructibleNumber(expr)
	if err != nil {
		return "", err
	}
	degree := "unknown"
	switch {
	case res.Route == "transcendental":
		degree = "infinite (transcendental over Q)"
	case res.Degree != nil:
		degree = res.Degree.String()
	}
	fields := []string{"expr = " + strings.TrimSpace(expr), "degree = " + degree}
	if res.MinPoly != nil {
		fields = append(fields, "minimal_polynomial = "+cvPolyString(res.MinPoly))
	}
	fields = append(fields,
		"constructible = "+res.Verdict.String(),
		"route = "+res.Route,
		"certificate = "+res.Reason)
	return formatStandaloneObject(fields), nil
}

func ConstructibilityObstructionString(expr string, baseOpt ...string) (string, error) {
	if err := cvRequireRationalBase("constructibility_obstruction", baseOpt); err != nil {
		return "", err
	}
	res, err := decideConstructibleNumber(expr)
	if err != nil {
		return "", err
	}
	switch res.Verdict {
	case cvTrue:
		return "none (the number is constructible); " + res.Reason, nil
	case cvFalse:
		switch res.Kind {
		case "degree":
			return fmt.Sprintf("degree obstruction: %s is not a power of two; %s", res.Degree, res.Reason), nil
		case "galois":
			return "Galois obstruction: " + res.Reason, nil
		case "transcendence":
			return "transcendence obstruction: " + res.Reason, nil
		}
		return "obstruction: " + res.Reason, nil
	}
	return "undecided (no obstruction and no construction was certified): " + res.Reason, nil
}

// IsConstructibleAngleString decides whether the angle (in radians) is constructible: an angle
// theta is constructible iff cos(theta) is a constructible number.
func IsConstructibleAngleString(expr string) (string, error) {
	return IsConstructibleNumberString("cos(" + expr + ")")
}

// IsConstructiblePointString decides a point [x, y]: constructible iff both coordinates are; false
// as soon as one coordinate is certified false; unknown when none is false and one is unknown.
func IsConstructiblePointString(pointExpr string, baseOpt ...string) (string, error) {
	coords, err := parseBracketCSVList(pointExpr)
	if err != nil {
		return "", err
	}
	out := "true"
	for _, coord := range coords {
		ok, err := IsConstructibleNumberString(coord, baseOpt...)
		if err != nil {
			return "", err
		}
		switch ok {
		case "false":
			return "false", nil
		case "unknown":
			out = "unknown"
		}
	}
	return out, nil
}

// cvExactMinimalPolynomial returns the exact minimal polynomial over Q of the real algebraic
// expression, or an error when the engine declines it.
func cvExactMinimalPolynomial(expr string) ([]*big.Rat, error) {
	node, err := parseStandaloneExpr(strings.TrimSpace(expr))
	if err != nil {
		return nil, err
	}
	alg, err := cvBuild(node)
	if err != nil {
		return nil, err
	}
	return alg.poly, nil
}

// AlgebraicElementDataString reports the minimal polynomial of an algebraic number over Q and its
// degree, which is the degree of THAT polynomial.
func AlgebraicElementDataString(expr string, baseOpt ...string) (string, error) {
	if err := cvRequireRationalBase("algebraic_element_data", baseOpt); err != nil {
		return "", err
	}
	var polyText string
	var degree int
	if poly, err := cvExactMinimalPolynomial(expr); err == nil {
		polyText, degree = cvPolyString(poly), len(poly)-1
	} else {
		text, err := MinimalPolynomialString(expr)
		if err != nil {
			return "", err
		}
		parsed, perr := parseStandalonePoly(text, "x")
		if perr != nil {
			return "", perr
		}
		polyText, degree = text, parsed.Degree()
	}
	return formatStandaloneObject([]string{
		"expr = " + strings.TrimSpace(expr),
		"minimal_polynomial = " + polyText,
		"degree = " + fmt.Sprint(degree),
		"algebraic = true",
	}), nil
}

// GeneratedFieldBasisString returns the power basis [1, alpha, ..., alpha^(d-1)] of the field
// Q(g_1, ..., g_k) generated by the algebraic numbers g_i, d = [Q(g_1..g_k):Q]. For one generator d
// is the degree of its minimal polynomial. For several, d is certified by a primitive element
// theta = g_1 + c g_2 + c^2 g_3 + ... (small integer c): [Q(g_1..g_k):Q] <= prod deg g_i, and
// [Q(theta):Q] <= [Q(g_1..g_k):Q], so a theta of degree prod deg g_i proves the compositum has
// exactly that degree; if no such theta is found the degree is not certified and an error is
// returned (never a guess).
func GeneratedFieldBasisString(generators string, baseOpt ...string) (string, error) {
	if err := cvRequireRationalBase("generated_field_basis", baseOpt); err != nil {
		return "", err
	}
	gens := []string{strings.TrimSpace(generators)}
	if list, err := parseBracketCSVList(generators); err == nil {
		gens = list
	}
	algs := make([]*cvAlg, 0, len(gens))
	product := 1
	for _, g := range gens {
		node, err := parseStandaloneExpr(strings.TrimSpace(g))
		if err != nil {
			return "", err
		}
		alg, err := cvBuild(node)
		if err != nil {
			return "", fmt.Errorf("generated_field_basis: generator %q is not an exact real algebraic number (%s)", strings.TrimSpace(g), cvTrimErr(err))
		}
		algs = append(algs, alg)
		product *= alg.degree()
		if product > cvDegreeCap*cvDegreeCap {
			return "", fmt.Errorf("generated_field_basis: the generators' degrees multiply beyond %d", cvDegreeCap*cvDegreeCap)
		}
	}
	degree := 1
	switch len(algs) {
	case 0:
	case 1:
		degree = algs[0].degree()
	default:
		found := false
		for c := int64(1); c <= 6 && !found; c++ {
			theta := algs[0]
			var err error
			pw := big.NewInt(1)
			for _, g := range algs[1:] {
				pw = new(big.Int).Mul(pw, big.NewInt(c))
				if theta, err = cvAdd(theta, cvScale(g, new(big.Rat).SetInt(pw))); err != nil {
					break
				}
			}
			if err == nil && theta.degree() == product {
				degree, found = product, true
			}
		}
		if !found {
			return "", fmt.Errorf("generated_field_basis: the degree of Q(%s) over Q is not certified (no primitive element of degree %d found among g_1 + c g_2 + c^2 g_3 + ..., c <= 6)", strings.Join(gens, ", "), product)
		}
	}
	parts := make([]string, 0, degree)
	for i := 0; i < degree; i++ {
		switch i {
		case 0:
			parts = append(parts, "1")
		case 1:
			parts = append(parts, "alpha")
		default:
			parts = append(parts, fmt.Sprintf("alpha^%d", i))
		}
	}
	return "[" + strings.Join(parts, ", ") + "]", nil
}
