package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// An answer that degenerates under the defining relation of a radical in it.
//
// A route that integrates with a radical K = sqrt(R) as a free symbol proves its formula for generic
// K. Writing K back is a specialization, a ring homomorphism only where the formula's denominators
// survive K^2 = R, and it does not preserve the degree of a root sum when the leading coefficient
// vanishes there. Differentiating the formula before the substitution certifies nothing about either.
// Measured before integrate_constant_field_split.go existed:
//
//	int 1/((a+b)x^2+2Kx+a-b)   ->  1/sqrt(4K^2-4a^2+4b^2)*log(...), a division by zero
//	int 1/(b cosh x+c sinh x+K) ->  Sum_{z: (b^2-c^2-K^2)z^2 + 1 = 0} z*log(...), a polynomial with no roots
//
// Neither is evaluated by the numeric checks, which skip the points where an expression is undefined
// and report no evidence rather than a counterexample. This check is exact: it builds the x-free
// pieces of the printed answer over the constant field with the radicals as algebraic constants and
// reduces them modulo the relations, which is the field the answer lives in (Trager Ch.5 §5.2,
// printed p.276). It looks for what makes the printed formula meaningless there:
//   - a denominator or a log argument that is zero;
//   - a root-sum polynomial that loses degree under the relations;
//   - a root-sum polynomial squarefree with K free and not over K, whose repeated roots the printed
//     sum cannot weigh (specialised-root-sums-can-double-count).
//
// Each of these is meaningless at every value of the parameters, so a correct formula cannot have
// one. A root z = 0 is not on the list: it contributes 0*log(v), and v at z = 0 is the common factor
// of the numerator and the denominator, not 0, so such a sum can be correct.
//
// A hit withholds an answer and never says anything about the integral. Anything it cannot read is
// not a hit. The imaginary unit keeps its own checks (astMentionsImaginaryUnit routes,
// integrate_imaginary_partial_fractions.go): a relation is only looked at when a radical is in play.

// radicalRelationDefectMaxAnswerLen bounds the answers examined. It is a cost bound on which answers
// get the check, never a verdict: an unexamined answer is unaffected.
const radicalRelationDefectMaxAnswerLen = 60000

// radicalRelationGcdMaxDegree bounds the root-sum polynomials whose squarefreeness over K is decided
// by a parametric gcd when a specialization does not settle it.
const radicalRelationGcdMaxDegree = 12

// radicalRelationMaxIndex bounds the radical indices and literal exponents read. The check runs on every
// final answer, and building a relation s^Q = R or expanding a power costs work in the number's value, not
// in its length, so without this a short answer such as 1/(sqrt(a) + a^(1/1000000000)) could stall it. The
// largest denominator in the RUBI corpus is 33. Like the length bound, this only decides which answers get
// the check: an unread answer is unaffected, which is not a claim that it is sound.
const radicalRelationMaxIndex = 256

// radicalRelationDefect returns a description of the first defect of the kind above in answer, or
// false when none is found.
func radicalRelationDefect(answer, variable string, params []string) (witness string, bad bool) {
	defer func() {
		// A panic in the parser or the builder is "could not examine", never a defect.
		if recover() != nil {
			witness, bad = "", false
		}
	}()
	answer = strings.TrimSpace(answer)
	if answer == "" || variable == "" || len(answer) > radicalRelationDefectMaxAnswerLen || isNonElementaryOutputString(answer) ||
		(!strings.Contains(answer, "sqrt(") && !strings.Contains(answer, "cbrt(") && !strings.Contains(answer, "^(")) {
		return "", false
	}
	var body ast.Expr
	var blocks []numericRootSumBlock
	if answerHasRootSum(answer) {
		expr, bs, err := rsBuildEnvExpr(answer)
		if err != nil {
			return "", false
		}
		body, blocks = expr, bs
	} else {
		expr, errs := parser.Parse(answer)
		if len(errs) > 0 || expr == nil {
			return "", false
		}
		body = expr
	}
	var critical []ast.Expr
	collectCriticalConstantExprs(body, variable, &critical)
	examinable := len(critical) > 0
	for _, b := range blocks {
		collectCriticalConstantExprs(b.coeff, variable, &critical)
		collectCriticalConstantExprs(b.arg, variable, &critical)
		examinable = examinable || len(critical) > 0 || exprMentionsRadical(b.rootPoly)
	}
	// Most answers have nothing to read, so most never pay for a field.
	if !examinable {
		return "", false
	}
	r := newRadicalRelationReader(body, blocks, variable, params)
	if r == nil {
		return "", false
	}
	seen := map[string]bool{}
	for _, e := range critical {
		text := formatExpr(e)
		if seen[text] {
			continue
		}
		seen[text] = true
		if r.vanishes(e, blocks) {
			return "the denominator or log argument " + text + " is zero modulo the defining relations of its radicals", true
		}
	}
	for _, b := range blocks {
		if why, degenerate := r.rootPolynomialDefect(b); degenerate {
			return "the root-sum polynomial " + formatExpr(b.rootPoly) + " " + why, true
		}
	}
	return "", false
}

// radicalRelationReader builds the constant pieces of one answer over a single field, with its own
// generator s and relation s^Q = R for each x-free radicand R, Q the lcm of its denominators. The
// builder is not left to adjoin the radicals, for two reasons. It would present sqrt(R) and R^(1/4) as
// unrelated constants and miss (R^(1/4))^2 = sqrt(R), which is exact on principal branches
// (Corless-Jeffrey Thm 5(c), printed p.31). And it collapses a radical of a perfect power to a root of
// it, (-1)^(1/3) to -1, which is not the principal value e^(i pi/3): that read every correct RUBI answer
// with a 1 + (-1)^(1/3) denominator as a division by zero. Over the relation T^3 + 1, 1 + s is simply
// not zero. A relation that is reducible can only cost a hit, never invent one: zero modulo it means zero
// on every component.
type radicalRelationReader struct {
	fb     *FieldBuilder
	accept func(ast.Expr) bool
	groups map[string]*constRadicalGroup
}

// newRadicalRelationReader returns nil when a radicand or its relation cannot be built, or an index is
// over radicalRelationMaxIndex.
func newRadicalRelationReader(body ast.Expr, blocks []numericRootSumBlock, variable string, params []string) *radicalRelationReader {
	accept := func(radicand ast.Expr) bool {
		if containsVariable(radicand, variable) {
			return false
		}
		for _, b := range blocks {
			if exprMentionsSymbol(radicand, b.zVar) {
				return false // a radical of the index is not a constant
			}
		}
		return exprIsParameterRadicalArithmetic(radicand)
	}
	symbols := map[string]bool{}
	groups := map[string]*constRadicalGroup{}
	collectFreeSymbols(body, symbols)
	collectRadicalGroups(body, accept, groups)
	for _, b := range blocks {
		for _, part := range []ast.Expr{b.rootPoly, b.coeff, b.arg} {
			collectFreeSymbols(part, symbols)
			collectRadicalGroups(part, accept, groups)
		}
		symbols[b.zVar] = true
	}
	for _, g := range groups {
		// Below 1 is an lcm that overflowed.
		if g.q < 1 || g.q > radicalRelationMaxIndex {
			return nil
		}
	}
	for _, p := range params {
		symbols[p] = true
	}
	delete(symbols, variable)
	// The builder reads these three itself.
	delete(symbols, "i")
	delete(symbols, "pi")
	delete(symbols, "e")
	keys := make([]string, 0, len(groups))
	for k := range groups {
		keys = append(keys, k)
	}
	// Shorter first: a nested radicand is built from the generators of the radicals inside it.
	sort.Slice(keys, func(a, b int) bool {
		if len(keys[a]) != len(keys[b]) {
			return len(keys[a]) < len(keys[b])
		}
		return keys[a] < keys[b]
	})
	taken := map[string]bool{}
	for _, k := range keys {
		groups[k].symName = freshRadicalGroupSymbolName(body, taken)
		symbols[groups[k].symName] = true
	}
	declared := make([]string, 0, len(symbols))
	for s := range symbols {
		declared = append(declared, s)
	}
	fb := NewFieldBuilderWithParams(variable, declared)
	r := &radicalRelationReader{fb: fb, accept: accept, groups: groups}
	for _, k := range keys {
		g := groups[k]
		base, ok := rewriteRadicalsAST(g.base, accept, groups)
		if !ok {
			return nil
		}
		radicand, err := fb.Build(base)
		if err != nil || radicand == nil || radicand.IsZero() {
			return nil
		}
		power := polyOne
		for j := 0; j < g.q; j++ {
			power = power.Mul(NewPolyVar(g.symName))
		}
		if err := fb.Field.AddAlgebraicConstant(power.Mul(radicand.Den).Sub(radicand.Num), g.symName, 0); err != nil {
			return nil
		}
	}
	return r
}

// constants is the arithmetic field of the generators adjoined so far: the constants and no tower.
func (r *radicalRelationReader) constants() *DifferentialField {
	af := NewDifferentialField(r.fb.baseVar)
	af.ConstField = r.fb.Field.ConstField
	return af
}

// build returns e over the constant field when e is an algebraic expression in the parameters and
// its radicals, and ok = false otherwise. A piece that mentions no non-imaginary generator is not
// this check's business.
func (r *radicalRelationReader) build(e ast.Expr) (*RationalFunc, bool) {
	if !exprIsParameterRadicalArithmetic(e) {
		return nil, false
	}
	rewritten, ok := rewriteRadicalsAST(e, r.accept, r.groups)
	if !ok {
		return nil, false
	}
	rf, err := r.fb.Build(rewritten)
	if err != nil || rf == nil {
		return nil, false
	}
	return rf, true
}

// vanishes reports whether the x-free expression e is exactly zero modulo the relations.
func (r *radicalRelationReader) vanishes(e ast.Expr, blocks []numericRootSumBlock) bool {
	for _, b := range blocks {
		if exprMentionsSymbol(e, b.zVar) {
			return false
		}
	}
	rf, ok := r.build(e)
	if !ok {
		return false
	}
	if rf.IsZero() {
		return true
	}
	gens := constantFieldNonImaginaryGenerators(r.fb.Field)
	if !polyMVMentionsAny(rf.Num, gens) {
		return false
	}
	reduced, err := ReduceRationalFuncModuloField(rf, r.constants())
	return err == nil && reduced != nil && reduced.IsZero()
}

// rootPolynomialDefect examines the polynomial of one root sum over K, against the degree it is
// printed with: with one generator per radicand, a coefficient can cancel before any reduction.
func (r *radicalRelationReader) rootPolynomialDefect(b numericRootSumBlock) (string, bool) {
	printed, known := exprDegreeInSymbol(b.rootPoly, b.zVar)
	if !known || printed < 1 || !exprMentionsRadical(b.rootPoly) {
		return "", false
	}
	rf, ok := r.build(b.rootPoly)
	if !ok || rf == nil || polyMVDependsOnVar(rf.Den, b.zVar) {
		return "", false
	}
	free := convertPolyMVToPolyOverField(rf.Num, b.zVar)
	if free == nil {
		return "", false
	}
	af := r.constants()
	reduced, err := ReducePolyOverFieldModuloField(free, af)
	if err != nil || reduced == nil {
		return "", false
	}
	if reduced.IsZero() {
		return "is zero modulo the defining relations of its radicals", true
	}
	if reduced.Degree() != printed {
		return fmt.Sprintf("has degree %d, not %d, modulo the defining relations of its radicals: its leading coefficient vanishes",
			reduced.Degree(), printed), true
	}
	return r.repeatedRootsOverK(free, reduced, af)
}

// exprDegreeInSymbol is the degree in name that e is written with: known = false when e is not
// written as a polynomial in name. Coefficients are not looked into.
func exprDegreeInSymbol(e ast.Expr, name string) (degree int, known bool) {
	if !exprMentionsSymbol(e, name) {
		return 0, true
	}
	switch n := e.(type) {
	case *ast.Symbol:
		return 1, true
	case *ast.UnaryExpr:
		return exprDegreeInSymbol(n.Expr, name)
	case *ast.BinaryExpr:
		left, okL := exprDegreeInSymbol(n.Left, name)
		if !okL {
			return 0, false
		}
		switch n.Op {
		case ast.BinaryAdd, ast.BinarySub, ast.BinaryMul:
			right, okR := exprDegreeInSymbol(n.Right, name)
			if !okR {
				return 0, false
			}
			if n.Op == ast.BinaryMul {
				return left + right, true
			}
			return max(left, right), true
		case ast.BinaryDiv:
			if exprMentionsSymbol(n.Right, name) {
				return 0, false
			}
			return left, true
		case ast.BinaryPow:
			power, ok := extractSimpleRationalLiteral(n.Right)
			if !ok || power == nil || !power.IsInt() || power.Sign() < 0 || !power.Num().IsInt64() {
				return 0, false
			}
			return left * int(power.Num().Int64()), true
		}
	}
	return 0, false
}

// repeatedRootsOverK reports a polynomial with repeated roots over K that has none with the radicals
// free. A polynomial printed with repeated factors in the free ring is not a relation defect, and is
// excluded before any arithmetic over K, which runs under a work budget: an exhausted budget is no hit.
func (r *radicalRelationReader) repeatedRootsOverK(free, reduced *PolyOverField, af *DifferentialField) (string, bool) {
	derivative, err := reduced.Differentiate()
	if err != nil || derivative == nil || derivative.IsZero() {
		return "", false
	}
	meter := newFieldWorkMeter(constantFieldSplitWorkBudget)
	canonical, err := reducePolyOverFieldModuloFieldOpt(reduced, af, true, meter)
	if err != nil || canonical == nil {
		return "", false
	}
	canonicalDerivative, err := reducePolyOverFieldModuloFieldOpt(derivative, af, true, meter)
	if err != nil || canonicalDerivative == nil {
		return "", false
	}
	if gcdModuloFieldTrivialAtSpecialization(canonical, canonicalDerivative, af) || canonical.Degree() > radicalRelationGcdMaxDegree {
		return "", false
	}
	freeDerivative, err := free.Differentiate()
	if err != nil || freeDerivative == nil {
		return "", false
	}
	freeGCD, err := PolyGCD(free, freeDerivative)
	if err != nil || freeGCD == nil || freeGCD.Degree() > 0 {
		return "", false
	}
	g, err := polyGCDModuloFieldMetered(canonical, canonicalDerivative, af, meter)
	if err != nil || g == nil || g.Degree() < 1 {
		return "", false
	}
	return "has repeated roots modulo the defining relations of its radicals, which the printed sum cannot weigh", true
}

// exprIsParameterRadicalArithmetic reports whether e is built from numbers and symbols by the four
// operations, powers with a literal exponent, sqrt and cbrt: what the builder reads as an element of
// the constant field, with no tower generator to adjoin.
func exprIsParameterRadicalArithmetic(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n == nil || n.Callee == nil || len(n.Args) != 1 || (n.Callee.Name != "sqrt" && n.Callee.Name != "cbrt") {
			return false
		}
		return exprIsParameterRadicalArithmetic(n.Args[0])
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow {
			power, ok := extractSimpleRationalLiteral(n.Right)
			if !ok || power == nil {
				return false
			}
			limit := big.NewInt(radicalRelationMaxIndex)
			if new(big.Int).Abs(power.Num()).Cmp(limit) > 0 || power.Denom().Cmp(limit) > 0 {
				return false
			}
			return exprIsParameterRadicalArithmetic(n.Left)
		}
		return exprIsParameterRadicalArithmetic(n.Left) && exprIsParameterRadicalArithmetic(n.Right)
	case *ast.UnaryExpr:
		return n != nil && exprIsParameterRadicalArithmetic(n.Expr)
	case *ast.NumberLiteral, *ast.Symbol:
		return true
	}
	return false
}

// collectCriticalConstantExprs appends the x-free expressions of e that must not vanish: each
// denominator and log argument, or its x-free factors when it depends on the variable. A radical
// around a denominator vanishes with its radicand, and the radicand is what reduces.
func collectCriticalConstantExprs(e ast.Expr, variable string, out *[]ast.Expr) {
	var critical func(ast.Expr)
	critical = func(d ast.Expr) {
		switch n := d.(type) {
		case *ast.CallExpr:
			if n != nil && n.Callee != nil && len(n.Args) == 1 && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") {
				critical(n.Args[0])
				return
			}
		case *ast.UnaryExpr:
			if n != nil {
				critical(n.Expr)
				return
			}
		case *ast.BinaryExpr:
			if n != nil && n.Op == ast.BinaryPow {
				critical(n.Left)
				return
			}
			if n != nil && n.Op == ast.BinaryMul {
				critical(n.Left)
				critical(n.Right)
				return
			}
		}
		if !containsVariable(d, variable) && exprMentionsRadical(d) {
			*out = append(*out, d)
		}
	}
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.CallExpr:
			if v == nil {
				return
			}
			if v.Callee != nil && len(v.Args) == 1 && (strings.EqualFold(v.Callee.Name, "log") || strings.EqualFold(v.Callee.Name, "ln")) {
				critical(v.Args[0])
			}
			for _, a := range v.Args {
				walk(a)
			}
		case *ast.BinaryExpr:
			if v == nil {
				return
			}
			if v.Op == ast.BinaryDiv {
				critical(v.Right)
			}
			if v.Op == ast.BinaryPow {
				if r, ok := extractSimpleRationalLiteral(v.Right); ok && r != nil && r.Sign() < 0 {
					critical(v.Left)
				}
			}
			walk(v.Left)
			walk(v.Right)
		case *ast.UnaryExpr:
			if v != nil {
				walk(v.Expr)
			}
		}
	}
	walk(e)
}

// exprMentionsRadical reports a sqrt, a cbrt or a non-integer literal power in e.
func exprMentionsRadical(e ast.Expr) bool {
	switch n := e.(type) {
	case *ast.CallExpr:
		if n == nil {
			return false
		}
		if n.Callee != nil && (n.Callee.Name == "sqrt" || n.Callee.Name == "cbrt") {
			return true
		}
		for _, a := range n.Args {
			if exprMentionsRadical(a) {
				return true
			}
		}
	case *ast.BinaryExpr:
		if n == nil {
			return false
		}
		if n.Op == ast.BinaryPow {
			if r, ok := extractSimpleRationalLiteral(n.Right); ok && r != nil && !r.IsInt() {
				return true
			}
		}
		return exprMentionsRadical(n.Left) || exprMentionsRadical(n.Right)
	case *ast.UnaryExpr:
		return n != nil && exprMentionsRadical(n.Expr)
	}
	return false
}
