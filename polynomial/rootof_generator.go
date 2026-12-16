package polynomial

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"ferratica/ast"
)

// rootof_generator.go: RootOf(P, y) and RootOf(P, y, x0, a, b), a general algebraic generator at
// the public input boundary (Ferratica-mjcof).
//
// Risch's domain admits generators algebraic over the preceding field (Risch 1970, Bull. AMS 76,
// pp. 605-606), and Trager integrates in K(x)[y]/(P) for any irreducible P (Trager Ch.2,
// Trager/images/Chapter 2/page-247.png: an algebraic function over K(x) satisfies a unique monic
// irreducible polynomial). RootOf(P, y) names the generator y of Q(x)[y]/(P), and its derivation is
// the implicit one, Dy = -P_x/P_y (DifferentialField.AddAlgebraicExtension). The branches of y(x)
// are the embeddings of that one differential field into the functions, so an antiderivative
// differentiated EXACTLY in Q(x)[y]/(P) is valid on every regular branch at once, and is printed with
// the same RootOf(P, y): no branch is chosen.
//
// RootOf(P, y, x0, a, b) names the branch through the unique real root y0 of P(x0, y) in the open
// interval (a, b), continued analytically from x0. The selector is validated exactly (Sturm
// sequences over Q, numerical_root_sturm.go): lc_y(P)(x0) != 0, P(x0, a) != 0 != P(x0, b), exactly one
// distinct real root in (a, b), and that root is simple (gcd(P(x0, y), P_y(x0, y)) has no root in
// (a, b)), so (x0, y0) is a regular point and the implicit function theorem gives the branch. When P
// is reducible over Q(x) the selector picks the one irreducible factor that vanishes at (x0, y0).
//
// The generator must be a FIELD: P is made primitive in Q[x][y] (its content in Q[x] is a unit of
// Q(x)) and proved irreducible in Q[x, y] by IsIrreducibleBivariate, which by Gauss's lemma is
// irreducibility over Q(x) (Lang, Algebra, Ch. IV §2). Separability is automatic in characteristic
// 0. A P of degree 1 in y defines the rational function y = -P_0/P_1, which is returned as such.
//
// CLAUDE.md §7 scope notes (declined with an explicit error, never answered wrongly):
//   - Coefficients are rational numbers: parameters, nested RootOf and transcendental functions
//     inside P are rejected (the parameter registry and the transcendental towers would need a
//     proof of irreducibility over Q(params)(x) or over the tower).
//   - A P free of x defines an algebraic NUMBER (a constant generator); the integrator represents
//     those through its own constant-field machinery, so RootOf declines them.
//   - One RootOf generator per field, and no other algebraic generator before or after it except
//     numeric constants: the irreducibility of P is proved over Q(x) only, and the sqrt/radical
//     builders prove theirs with Kummer criteria that do not know a general algebraic generator
//     below them (rootOfAlgebraicIsolationError). Numeric constants (sqrt(2), (-1)^(1/4), i) are
//     admitted when P is certified absolutely irreducible (Ferratica-10zte, Trager Ch.3
//     Thm 3.4 p.259 and Lemma 3.2 p.258; builder_rootof.go header).

// rootOfFuncName is the spelling of the generator in answers.
const rootOfFuncName = "RootOf"

// rootOfReservedBoundNames are names the field builder reads as constants (pi, e, the imaginary
// unit); a bound symbol spelled so would print an answer that reads back differently.
var rootOfReservedBoundNames = map[string]bool{"pi": true, "π": true, "e": true, "i": true, "I": true}

// rootOfSelector is the branch selector of RootOf(P, y, x0, a, b).
type rootOfSelector struct {
	x0, a, b *big.Rat
}

func (s *rootOfSelector) text() string {
	if s == nil {
		return ""
	}
	return "," + s.x0.RatString() + "," + s.a.RatString() + "," + s.b.RatString()
}

// rootOfGenerator is a validated RootOf call.
type rootOfGenerator struct {
	xName    string
	bound    string
	written  rootOfBivar // P as written
	minimal  rootOfBivar // the irreducible primitive factor defining the generator, lc_y normalized
	selector *rootOfSelector
	// argText is what the answer prints inside RootOf(...): P as written (expanded), the bound
	// symbol and the selector, which parses back to the same generator.
	argText string
	// notes describe the choices made (content removed, factor selected) for the trace.
	notes []string
}

// isRational reports a generator of degree 1 in y: the rational function -m0/m1.
func (g *rootOfGenerator) isRational() bool { return g.minimal.degY() == 1 }

func (g *rootOfGenerator) display() string { return rootOfFuncName + "(" + g.argText + ")" }

// cacheKey identifies the generator in a FieldBuilder: two RootOf calls with the same minimal
// polynomial and the same selector (any bound name, any scaling of P) are one generator.
func (g *rootOfGenerator) cacheKey() string {
	return "RootOf[" + g.minimal.format(g.xName, "\x00y") + g.selector.text() + "]"
}

// rationalValue is y = -m0(x)/m1(x) for a generator of degree 1.
func (g *rootOfGenerator) rationalValue() *RationalFunc {
	num := rootOfRatPolyToPolyMV(g.minimal.row(0), g.xName).Neg()
	den := rootOfRatPolyToPolyMV(g.minimal.row(1), g.xName)
	return NewRationalFunc(num, den)
}

// monicMinimalPoly is the minimal polynomial of the generator named genVar over Q(x), monic.
func (g *rootOfGenerator) monicMinimalPoly(genVar string) *PolyOverField {
	n := g.minimal.degY()
	lc := rootOfRatPolyToPolyMV(g.minimal.row(n), g.xName)
	out := NewPolyOverFieldZero()
	for i := 0; i <= n; i++ {
		row := g.minimal.row(i)
		if len(row) == 0 {
			continue
		}
		coeff := NewRationalFunc(rootOfRatPolyToPolyMV(row, g.xName), lc)
		out = out.Add(NewPolyOverFieldMonomial(genVar, coeff, i))
	}
	return out
}

func rootOfErrorf(format string, args ...any) error {
	return fmt.Errorf("RootOf: "+format, args...)
}

// isRootOfCall reports a call spelled RootOf (any case).
func isRootOfCall(c *ast.CallExpr) bool {
	return c != nil && c.Callee != nil && strings.EqualFold(c.Callee.Name, rootOfFuncName)
}

// rootOfBoundSymbol is the bound symbol of a RootOf call with at least two arguments.
func rootOfBoundSymbol(c *ast.CallExpr) (string, bool) {
	if !isRootOfCall(c) || len(c.Args) < 2 {
		return "", false
	}
	sym, ok := c.Args[1].(*ast.Symbol)
	if !ok || sym == nil || sym.Name == "" {
		return "", false
	}
	return sym.Name, true
}

// parseRootOfGenerator validates a RootOf call over Q(xName) and returns its generator.
func parseRootOfGenerator(c *ast.CallExpr, xName string) (*rootOfGenerator, error) {
	if len(c.Args) != 2 && len(c.Args) != 5 {
		return nil, rootOfErrorf("expected RootOf(P, y) or RootOf(P, y, x0, a, b), got %d argument(s)", len(c.Args))
	}
	sym, ok := c.Args[1].(*ast.Symbol)
	if !ok || sym == nil || sym.Name == "" {
		return nil, rootOfErrorf("the second argument must be the bound symbol of the polynomial, got %s", ast.Format(c.Args[1]))
	}
	bound := sym.Name
	if bound == xName {
		return nil, rootOfErrorf("the bound symbol %s must differ from the integration variable %s", bound, xName)
	}
	if rootOfReservedBoundNames[bound] {
		return nil, rootOfErrorf("the bound symbol %s is a reserved constant name; use another name", bound)
	}
	written, err := rootOfPolyReader{xName: xName, yName: bound}.read(c.Args[0])
	if err != nil {
		return nil, rootOfErrorf("%s must be a polynomial in %s and %s with rational coefficients: %v "+
			"(parameters, nested RootOf and transcendental functions inside RootOf are not supported yet)",
			ast.Format(c.Args[0]), xName, bound, err)
	}
	if written.isZero() {
		return nil, rootOfErrorf("the polynomial is zero")
	}
	if written.degY() < 1 {
		return nil, rootOfErrorf("%s does not involve the bound symbol %s, so it defines no algebraic function", ast.Format(c.Args[0]), bound)
	}
	g := &rootOfGenerator{xName: xName, bound: bound, written: written}
	if len(c.Args) == 5 {
		sel := &rootOfSelector{}
		for k, dst := range []**big.Rat{&sel.x0, &sel.a, &sel.b} {
			v, err := readRootOfRational(c.Args[2+k])
			if err != nil {
				return nil, rootOfErrorf("the branch selector RootOf(P, y, x0, a, b) needs rational numbers x0, a, b: %v", err)
			}
			*dst = v
		}
		if err := validateRootOfSelector(written, sel, xName, bound); err != nil {
			return nil, err
		}
		g.selector = sel
	}
	minimal, notes, err := rootOfMinimalPolynomial(written, g.selector, xName, bound)
	if err != nil {
		return nil, err
	}
	g.minimal = minimal
	g.notes = notes
	g.argText = written.format(xName, bound) + "," + bound + g.selector.text()
	return g, nil
}

// rootOfUnivariateY is p (a polynomial in y with rational coefficients, ascending) as a
// PolyOverField in a fixed internal variable, for the Sturm machinery.
const rootOfSturmVar = "y"

// validateRootOfSelector checks, exactly, that (x0, y0) is a regular point of P = 0 with y0 the only
// real root of P(x0, y) in (a, b).
func validateRootOfSelector(p rootOfBivar, s *rootOfSelector, xName, yName string) error {
	at := fmt.Sprintf("%s = %s", xName, s.x0.RatString())
	if s.a.Cmp(s.b) >= 0 {
		return rootOfErrorf("the isolating interval (%s, %s) is empty: a branch selector needs a < b", s.a.RatString(), s.b.RatString())
	}
	if lc := evalPolyAtRat(p.row(p.degY()), s.x0); lc.Sign() == 0 {
		return rootOfErrorf("the leading coefficient of the polynomial in %s vanishes at %s, so %s is not a regular point of the branch (a root runs off to infinity there)", yName, at, at)
	}
	p0 := p.evalX(s.x0)
	for _, end := range []*big.Rat{s.a, s.b} {
		if evalPolyAtRat(p0, end).Sign() == 0 {
			return rootOfErrorf("P(%s, %s) = 0 at %s: the endpoint %s of the isolating interval is itself a root; choose endpoints that are not roots",
				s.x0.RatString(), end.RatString(), at, end.RatString())
		}
	}
	p0POF := rootOfRatPolyToPolyOverField(p0, rootOfSturmVar)
	count, err := rootOfSturmCount(p0POF, s.a, s.b)
	if err != nil {
		return rootOfErrorf("could not count the real roots of P(%s, %s): %v", s.x0.RatString(), yName, err)
	}
	switch {
	case count == 0:
		return rootOfErrorf("P(%s, %s) has no real root in (%s, %s): the selector picks no branch",
			s.x0.RatString(), yName, s.a.RatString(), s.b.RatString())
	case count > 1:
		return rootOfErrorf("P(%s, %s) has %d distinct real roots in (%s, %s): the interval must isolate exactly one",
			s.x0.RatString(), yName, count, s.a.RatString(), s.b.RatString())
	}
	dp0, err := p0POF.Differentiate()
	if err != nil {
		return rootOfErrorf("could not differentiate P(%s, %s): %v", s.x0.RatString(), yName, err)
	}
	gcd, err := PolyGCD(p0POF, dp0)
	if err != nil {
		return rootOfErrorf("could not compute gcd(P, ∂P/∂%s) at %s: %v", yName, at, err)
	}
	if gcd != nil && !gcd.IsZero() && gcd.Degree() > 0 {
		multiple, err := rootOfSturmCount(gcd, s.a, s.b)
		if err != nil {
			return rootOfErrorf("could not count the multiple roots of P(%s, %s): %v", s.x0.RatString(), yName, err)
		}
		if multiple > 0 {
			return rootOfErrorf("the root of P(%s, %s) in (%s, %s) is a multiple root (∂P/∂%s vanishes there as well), so it lies at a singular or branch point of the curve, not at a regular point",
				s.x0.RatString(), yName, s.a.RatString(), s.b.RatString(), yName)
		}
	}
	return nil
}

// rootOfSturmCount is the number of distinct real roots of p in (a, b], p(a) != 0 (Sturm's theorem
// on the squarefree part, exact rational arithmetic).
func rootOfSturmCount(p *PolyOverField, a, b *big.Rat) (int, error) {
	if p == nil || p.IsZero() {
		return 0, fmt.Errorf("zero polynomial")
	}
	if polyOverFieldIsConstant(p) {
		return 0, nil
	}
	seq, _, err := buildSturmSequenceSquarefree(p)
	if err != nil {
		return 0, err
	}
	return sturmCountOnInterval(seq, a, b)
}

// rootOfMinimalPolynomial is the irreducible factor of P over Q(x) that defines the generator:
// P's primitive part when it is irreducible, the factor through (x0, y0) when a selector is given.
// It is returned normalized: primitive in Q[x][y], lc_y with leading x-coefficient 1.
func rootOfMinimalPolynomial(p rootOfBivar, sel *rootOfSelector, xName, yName string) (rootOfBivar, []string, error) {
	var notes []string
	pp, content, err := rootOfPrimitivePart(p, xName)
	if err != nil {
		return nil, nil, rootOfErrorf("content of the polynomial: %v", err)
	}
	if content.degY() == 0 && content.degX() > 0 {
		notes = append(notes, fmt.Sprintf("removed the content %s of the polynomial in Q[%s], a unit of Q(%s)",
			content.format(xName, yName), xName, xName))
	}
	factors, irreducible, err := rootOfFactorsOverQx(pp, xName, yName)
	if err != nil {
		return nil, nil, err
	}
	for i := range factors {
		factors[i] = rootOfNormalize(factors[i])
	}
	var minimal rootOfBivar
	switch {
	case irreducible:
		minimal = pp
	case sel == nil:
		return nil, nil, rootOfErrorf("%s is reducible over Q(%s): %s = %s. A RootOf generator needs an irreducible polynomial: pass one factor, or select a branch with RootOf(P, %s, x0, a, b)",
			p.format(xName, yName), xName, pp.format(xName, yName), rootOfFormatFactors(pp, factors, xName, yName), yName)
	default:
		chosen, err := rootOfSelectFactor(factors, sel)
		if err != nil {
			return nil, nil, err
		}
		if ok, err := rootOfCertifyIrreducible(chosen, xName, yName); err != nil || !ok {
			if err == nil {
				err = fmt.Errorf("the factorizer returned a reducible factor")
			}
			return nil, nil, rootOfErrorf("could not certify that the selected factor %s is irreducible over Q(%s): %v", chosen.format(xName, yName), xName, err)
		}
		notes = append(notes, fmt.Sprintf("%s is reducible over Q(%s): %s; the selector point lies on the irreducible factor %s, which defines the generator",
			p.format(xName, yName), xName, rootOfFormatFactors(pp, factors, xName, yName), chosen.format(xName, yName)))
		minimal = chosen
	}
	minimal = rootOfNormalize(minimal)
	if minimal.degX() <= 0 && minimal.degY() >= 2 {
		return nil, nil, rootOfErrorf("%s does not involve %s, so the generator is an algebraic number, not an algebraic function; algebraic-number generators are not supported by RootOf yet (write the number with sqrt or a rational power)",
			minimal.format(xName, yName), xName)
	}
	return minimal, notes, nil
}

// rootOfPrimitivePart returns P = content * pp with content the monic gcd in Q[x] of P's
// coefficients in y.
func rootOfPrimitivePart(p rootOfBivar, xName string) (rootOfBivar, rootOfBivar, error) {
	t := p.trimmed()
	var rows []*PolyOverField
	for _, row := range t {
		if len(row) == 0 {
			continue
		}
		rows = append(rows, rootOfRatPolyToPolyOverField(row, xName))
	}
	content, err := univariatePolyContent(rows)
	if err != nil {
		return nil, nil, err
	}
	if content.Degree() <= 0 {
		return t, rootOfBivarConst(big.NewRat(1, 1)), nil
	}
	out := make(rootOfBivar, len(t))
	for i, row := range t {
		if len(row) == 0 {
			continue
		}
		q, rem, err := PolyDivide(rootOfRatPolyToPolyOverField(row, xName), content)
		if err != nil {
			return nil, nil, err
		}
		if rem != nil && !rem.IsZero() {
			return nil, nil, fmt.Errorf("the content does not divide a coefficient")
		}
		coeffs, err := polyOverFieldCoeffsAscendingRat(q)
		if err != nil {
			return nil, nil, err
		}
		out[i] = coeffs
	}
	contentCoeffs, err := polyOverFieldCoeffsAscendingRat(content)
	if err != nil {
		return nil, nil, err
	}
	return out.trimmed(), rootOfBivar{contentCoeffs}.trimmed(), nil
}

// rootOfFactorsOverQx factors a primitive pp over Q(x). irreducible reports a certified
// irreducible pp (factors is then {pp}); otherwise factors is a verified factorization into
// non-constant factors (each of positive y-degree, pp being primitive). An undecided
// irreducibility test is an error, never a verdict.
func rootOfFactorsOverQx(pp rootOfBivar, xName, yName string) ([]rootOfBivar, bool, error) {
	if pp.degY() == 1 {
		return []rootOfBivar{pp}, true, nil
	}
	if pp.degX() <= 0 {
		// P in Q[y]: irreducible over Q(x) iff over Q (Q is algebraically closed in Q(x)).
		poly := rootOfRatPolyToPolyOverField(pp.evalX(new(big.Rat)), rootOfSturmVar)
		factors, certified, err := FactorUnivariateQCertified(poly)
		if err != nil {
			return nil, false, rootOfErrorf("factoring %s over Q: %v", pp.format(xName, yName), err)
		}
		var out []rootOfBivar
		for _, f := range factors {
			if f == nil || f.Degree() <= 0 {
				continue
			}
			coeffs, err := polyOverFieldCoeffsAscendingRat(f)
			if err != nil {
				return nil, false, rootOfErrorf("factoring %s over Q: %v", pp.format(xName, yName), err)
			}
			col := make(rootOfBivar, len(coeffs))
			for i, c := range coeffs {
				col[i] = []*big.Rat{c}
			}
			out = append(out, col.trimmed())
		}
		if len(out) == 1 && out[0].degY() < pp.degY() && pp.degY()%out[0].degY() == 0 {
			// A repeated factor listed once (factorsAreOneOfFullDegree): pp = c * f^k.
			for k := pp.degY()/out[0].degY() - 1; k > 0; k-- {
				out = append(out, out[0])
			}
		}
		if len(out) >= 2 {
			product := rootOfBivarConst(big.NewRat(1, 1))
			for _, f := range out {
				product = rootOfBivarMul(product, f)
			}
			if product.degY() != pp.degY() {
				return nil, false, rootOfErrorf("%s is reducible over Q, but its factorization could not be recovered exactly", pp.format(xName, yName))
			}
			return out, false, nil
		}
		if !certified || len(out) != 1 || out[0].degY() != pp.degY() {
			return nil, false, rootOfErrorf("could not certify that %s is irreducible over Q: %v", pp.format(xName, yName), ErrIrreducibilityUndecided)
		}
		return []rootOfBivar{pp}, true, nil
	}
	irreducible, err := IsIrreducibleBivariate(pp.toPolyOverField(xName, yName), xName, yName)
	if err != nil {
		return nil, false, rootOfErrorf("could not certify that %s is irreducible over Q(%s): %v", pp.format(xName, yName), xName, err)
	}
	if irreducible {
		return []rootOfBivar{pp}, true, nil
	}
	mvFactors, err := FactorBivariateQ(pp.toPolyMV(xName, yName))
	if err != nil {
		return nil, false, rootOfErrorf("factoring %s over Q: %v", pp.format(xName, yName), err)
	}
	var out []rootOfBivar
	product := rootOfBivarConst(big.NewRat(1, 1))
	for _, f := range mvFactors {
		bf, err := rootOfBivarFromPolyMV(f, xName, yName)
		if err != nil {
			return nil, false, rootOfErrorf("factoring %s over Q: %v", pp.format(xName, yName), err)
		}
		product = rootOfBivarMul(product, bf)
		if bf.degX() <= 0 && bf.degY() <= 0 {
			continue
		}
		out = append(out, bf)
	}
	if len(out) < 2 || !product.equal(pp) {
		return nil, false, rootOfErrorf("%s is reducible over Q(%s), but its factorization could not be recovered exactly", pp.format(xName, yName), xName)
	}
	return out, false, nil
}

// rootOfCertifyIrreducible proves f irreducible over Q(x) (f primitive of positive y-degree).
func rootOfCertifyIrreducible(f rootOfBivar, xName, yName string) (bool, error) {
	_, irreducible, err := rootOfFactorsOverQx(f, xName, yName)
	return irreducible, err
}

// rootOfSelectFactor returns the factor through (x0, y0): the one whose specialization at x0 has a
// root in (a, b). y0 is a simple root of P(x0, y) and the only root there, so exactly one factor
// vanishes at it; anything else is an internal inconsistency, reported as an error.
func rootOfSelectFactor(factors []rootOfBivar, s *rootOfSelector) (rootOfBivar, error) {
	var chosen rootOfBivar
	for _, f := range factors {
		f0 := rootOfRatPolyToPolyOverField(f.evalX(s.x0), rootOfSturmVar)
		count, err := rootOfSturmCount(f0, s.a, s.b)
		if err != nil {
			return nil, rootOfErrorf("could not count the roots of a factor at the selector point: %v", err)
		}
		if count == 0 {
			continue
		}
		if chosen != nil || count != 1 {
			return nil, rootOfErrorf("the selector point does not lie on exactly one factor of the polynomial")
		}
		chosen = f
	}
	if chosen == nil {
		return nil, rootOfErrorf("no factor of the polynomial vanishes at the selector point")
	}
	return chosen, nil
}

// rootOfNormalize scales f so that lc_y(f) has leading x-coefficient 1.
func rootOfNormalize(f rootOfBivar) rootOfBivar {
	row := f.row(f.degY())
	if len(row) == 0 {
		return f
	}
	return f.scale(new(big.Rat).Inv(row[len(row)-1]))
}

// rootOfFormatFactors prints the factorization pp = c * f_1 * ... * f_k of the normalized factors,
// with the rational unit c that the normalization moved out (omitted when it is 1).
func rootOfFormatFactors(pp rootOfBivar, factors []rootOfBivar, xName, yName string) string {
	parts := make([]string, 0, len(factors)+1)
	product := rootOfBivarConst(big.NewRat(1, 1))
	for _, f := range factors {
		parts = append(parts, "("+f.format(xName, yName)+")")
		product = rootOfBivarMul(product, f)
	}
	ppLead, prodLead := pp.row(pp.degY()), product.row(product.degY())
	if len(ppLead) > 0 && len(prodLead) > 0 {
		unit := new(big.Rat).Quo(ppLead[len(ppLead)-1], prodLead[len(prodLead)-1])
		if unit.Cmp(big.NewRat(1, 1)) != 0 {
			parts = append([]string{unit.RatString()}, parts...)
		}
	}
	return strings.Join(parts, "*")
}

// errRootOfTower marks a field that mixes a RootOf generator with an algebraic generator that is not
// a numeric constant (builder_rootof.go).
var errRootOfTower = errors.New("RootOf: a RootOf generator cannot share the field with another algebraic generator (a radical or rational power of x or of a parameter, or a second RootOf) yet; the irreducibility of its polynomial is proved over Q(x) only, and over a number field only when it is absolutely irreducible")
