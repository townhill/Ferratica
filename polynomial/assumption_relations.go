package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// Assumptions that compare two expressions: x > 1, a > 2*b, 0 < r < 1, m != n, x = y + 1.
//
// A comparison of order (<, <=, >, >=) says that both sides are real numbers. Its symbols are taken as
// real with it, except those inside abs, re, im and arg, which are real for every complex argument;
// != and = say nothing about that. What follows from the comparisons is found by the sign rules of the
// definite integrals (definite_facts.go), which get them as facts in dfEnv.knowAssumptions. The sign
// of a symbol that follows is recorded with the symbol as if it had been stated, so x > 1 makes x
// positive also for the rules that read SymbolAssumptions.
//
// An equation that is linear in a symbol, stated or implied (x >= 0 and x <= 0), gives the symbol a
// value (assumedValues), which substituteAssumedValues puts in its place.

// assumedRelation is one comparison left op right with op one of > >= < <= != =.
type assumedRelation struct {
	id          int // the order in which the relations were stated
	left, right ast.Expr
	op          string
	names       map[string]bool // the symbols in it
}

func (r *assumedRelation) text() string {
	return assumptionText(r.left) + " " + r.op + " " + assumptionText(r.right)
}

func assumptionText(e ast.Expr) string { return complexLiteralPublicNotation(ast.Format(e)) }

// assumptionSigns are the signs of left - right that a comparison allows.
var assumptionSigns = map[string]int{
	">": dfPos, ">=": dfPos | dfNil, "<": dfNeg, "<=": dfNeg | dfNil, "!=": dfPos | dfNeg, "=": dfNil,
}

func assumptionIsOrder(op string) bool { return op != "=" && op != "!=" }

// assumptionOperators are the comparisons as they may be written, the longer ones first.
var assumptionOperators = []struct{ written, op string }{
	{">=", ">="}, {"<=", "<="}, {"!=", "!="}, {"==", "="}, {"≥", ">="}, {"≤", "<="}, {"≠", "!="},
	{">", ">"}, {"<", "<"}, {"=", "="},
}

// splitComparisons splits a statement at its comparisons outside brackets.
func splitComparisons(statement string) (sides, ops []string) {
	sides = []string{""}
	depth := 0
next:
	for i := 0; i < len(statement); {
		switch statement[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		if depth == 0 {
			for _, o := range assumptionOperators {
				if strings.HasPrefix(statement[i:], o.written) {
					ops, sides = append(ops, o.op), append(sides, "")
					i += len(o.written)
					continue next
				}
			}
		}
		sides[len(sides)-1] += statement[i : i+1]
		i++
	}
	return sides, ops
}

// assumptionWordAt is the word and, or, not that stands at statement[i], also written &&, ||, in lower case.
func assumptionWordAt(statement string, i int) (word string, length int) {
	isName := func(j int) bool {
		if j < 0 || j >= len(statement) {
			return false
		}
		c := statement[j]
		return c == '_' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= 0x80
	}
	for written, word := range map[string]string{"and": "and", "or": "or", "not": "not"} {
		end := i + len(written)
		if end <= len(statement) && strings.EqualFold(statement[i:end], written) && !isName(i-1) && !isName(end) {
			return word, len(written)
		}
	}
	for written, word := range map[string]string{"&&": "and", "∧": "and", "||": "or", "∨": "or", "¬": "not"} {
		if strings.HasPrefix(statement[i:], written) {
			return word, len(written)
		}
	}
	return "", 0
}

// splitAssumptions splits a statement at the word and. or and not, which would need every rule that uses
// an assumption to follow several cases, are errors.
func splitAssumptions(statement string) ([]string, error) {
	parts, depth := []string{""}, 0
	for i := 0; i < len(statement); {
		switch statement[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		}
		word, length := assumptionWordAt(statement, i)
		switch {
		case word == "or":
			return nil, fmt.Errorf(`"or" between assumptions is not supported: every assumption has to hold; run the command once for each`)
		case word == "not":
			return nil, fmt.Errorf(`"not" in an assumption is not supported: write the opposite comparison, such as x <= 0 for not x > 0`)
		case word == "and" && depth == 0:
			parts = append(parts, "")
			i += length
			continue
		case word == "and":
			return nil, fmt.Errorf(`"and" inside brackets cannot be read: write x > 0 and y > 0`)
		}
		parts[len(parts)-1] += statement[i : i+1]
		i++
	}
	if len(parts) == 1 {
		return []string{statement}, nil
	}
	for i, part := range parts {
		if parts[i] = strings.TrimSpace(part); parts[i] == "" {
			return nil, fmt.Errorf(`an assumption is missing beside "and" in %q`, strings.TrimSpace(statement))
		}
	}
	return parts, nil
}

// AssumeStatements records assumptions joined by and, and returns each as it was read. Either all are
// recorded or, with an error, none.
func AssumeStatements(statement string) (read []string, err error) {
	parts, err := splitAssumptions(statement)
	if err != nil {
		return nil, err
	}
	before := assumptionsSnapshot()
	for _, part := range parts {
		text, err := assumeOne(part)
		if err != nil {
			before.restore()
			return nil, err
		}
		read = append(read, text)
	}
	return read, nil
}

// AssumeStatement is AssumeStatements with what was read as one text.
func AssumeStatement(statement string) (string, error) {
	read, err := AssumeStatements(statement)
	return strings.Join(read, " and "), err
}

// assumeOne records one assumption in the syntax of assume and --assume, and returns it as it was
// read: a word about a symbol (x real, n integer), or a comparison of two or more expressions. Either
// all of it is recorded or, with an error, nothing.
func assumeOne(statement string) (read string, err error) {
	statement = withoutOuterBrackets(statement)
	before := assumptionsSnapshot()
	defer func() {
		if err != nil {
			before.restore()
		}
	}()
	sides, ops := splitComparisons(statement)
	if len(ops) == 0 {
		fields := strings.Fields(statement)
		if len(fields) != 2 {
			return "", fmt.Errorf("cannot read the assumption %q; write a symbol and a word (%s) or a comparison such as x > 0", strings.TrimSpace(statement), assumptionWords)
		}
		if err := applyAssumption(fields[0], fields[1]); err != nil {
			return "", err
		}
		return fields[0] + " " + canonicalAssumptionPredicate(fields[1]), deriveAssumptions(fields[0])
	}
	if HoldsCasesString(statement) {
		return "", fmt.Errorf("an assumption cannot hold a function by cases (piecewise)")
	}
	exprs := make([]ast.Expr, len(sides))
	for i, side := range sides {
		if strings.TrimSpace(side) == "" {
			return "", fmt.Errorf("a side of the comparison %q is missing", strings.TrimSpace(statement))
		}
		if exprs[i], err = parseStandaloneExpr(side); err != nil {
			return "", fmt.Errorf("cannot read %q in the assumption %q: %w", strings.TrimSpace(side), strings.TrimSpace(statement), err)
		}
	}
	read = assumptionText(exprs[0])
	for i, op := range ops {
		if err := assumeComparison(exprs[i], op, exprs[i+1]); err != nil {
			return "", err
		}
		read += " " + op + " " + assumptionText(exprs[i+1])
	}
	return read, deriveAssumptions(read)
}

// withoutOuterBrackets is the comparison in (x > 0).
func withoutOuterBrackets(statement string) string {
	for {
		s := strings.TrimSpace(statement)
		if len(s) < 2 || s[0] != '(' || s[len(s)-1] != ')' || !strings.ContainsAny(s, "<>=≤≥≠") {
			return statement
		}
		depth := 0
		for i := range len(s) - 1 {
			switch s[i] {
			case '(':
				depth++
			case ')':
				depth--
			}
			if depth == 0 {
				return statement // the first bracket closes before the end
			}
		}
		statement = s[1 : len(s)-1]
	}
}

// assumeComparison records left op right. A comparison of a symbol with 0 is a word about the symbol.
func assumeComparison(left ast.Expr, op string, right ast.Expr) error {
	if op != "=" {
		if s, ok := left.(*ast.Symbol); ok && assumptionExprIsZero(right) {
			predicate, err := predicateFromRelation(op, false)
			if err != nil {
				return err
			}
			return applyAssumption(s.Name, predicate)
		}
		if s, ok := right.(*ast.Symbol); ok && assumptionExprIsZero(left) {
			predicate, err := predicateFromRelation(op, true)
			if err != nil {
				return err
			}
			return applyAssumption(s.Name, predicate)
		}
	}
	r := &assumedRelation{left: left, right: right, op: op, names: map[string]bool{}}
	for _, side := range []ast.Expr{left, right} {
		names := map[string]bool{}
		collectSymbolNames(side, names)
		for name := range names {
			if _, constant := IsBuiltinConstantName(name); !constant && !isInfiniteBound(name) {
				r.names[name] = true
			}
		}
		if assumptionIsOrder(op) && assumptionHoldsImaginary(side) {
			return fmt.Errorf("%s compares %s, which is not a real number", r.text(), assumptionText(side))
		}
	}
	if len(r.names) == 0 {
		return fmt.Errorf("%s says nothing about a symbol", r.text())
	}
	if assumptionIsOrder(op) {
		for _, name := range assumptionRealNames(left, right) {
			if err := applyAssumption(name, "real"); err != nil {
				return err
			}
		}
	}
	if infinite, holds := r.withInfinity(); infinite {
		if !holds {
			return fmt.Errorf("%s holds for no number", r.text())
		}
		return nil
	}
	assumptionRegistry.Lock()
	defer assumptionRegistry.Unlock()
	assumptionRegistry.stated++
	r.id = assumptionRegistry.stated
	assumptionRegistry.relations = append(assumptionRegistry.relations, r)
	return nil
}

func assumptionExprIsZero(e ast.Expr) bool {
	r, ok := asRatDefinite(e)
	return ok && r.Sign() == 0
}

// withInfinity decides a comparison with oo or -oo, which every real number satisfies or none.
func (r *assumedRelation) withInfinity() (infinite, holds bool) {
	sign := func(e ast.Expr) int {
		text := ast.Format(e)
		switch {
		case !isInfiniteBound(text):
			return 0
		case strings.HasPrefix(text, "-"):
			return -1
		}
		return 1
	}
	l, rr := sign(r.left), sign(r.right)
	if l == 0 && rr == 0 {
		return false, false
	}
	order := dfNil
	if l != rr {
		order = 1 << (max(-1, min(1, l-rr)) + 1)
	}
	return true, assumptionSigns[r.op]&order != 0
}

// assumptionRealFunctions are real for every complex argument.
var assumptionRealFunctions = map[string]bool{"abs": true, "modulus": true, "re": true, "im": true, "arg": true}

// assumptionWalkReal calls f on the nodes of e that are not below one of assumptionRealFunctions.
func assumptionWalkReal(e ast.Expr, f func(ast.Expr)) {
	f(e)
	switch n := e.(type) {
	case *ast.UnaryExpr:
		assumptionWalkReal(n.Expr, f)
	case *ast.BinaryExpr:
		assumptionWalkReal(n.Left, f)
		assumptionWalkReal(n.Right, f)
	case *ast.CallExpr:
		if n.Callee != nil && assumptionRealFunctions[strings.ToLower(n.Callee.Name)] {
			return
		}
		for _, a := range n.Args {
			assumptionWalkReal(a, f)
		}
	}
}

func assumptionHoldsImaginary(e ast.Expr) bool {
	found := false
	assumptionWalkReal(e, func(e ast.Expr) {
		switch n := e.(type) {
		case *ast.ComplexLiteral:
			found = found || n.Imag != nil && n.Imag.Sign() != 0
		case *ast.Symbol:
			found = found || n.Name == "i" || n.Name == "I"
		}
	})
	return found
}

// assumptionRealNames are the symbols that a comparison of order makes real.
func assumptionRealNames(sides ...ast.Expr) []string {
	names := map[string]bool{}
	for _, side := range sides {
		assumptionWalkReal(side, func(e ast.Expr) {
			if s, ok := e.(*ast.Symbol); ok && !isInfiniteBound(s.Name) {
				if _, constant := IsBuiltinConstantName(s.Name); !constant {
					names[s.Name] = true
				}
			}
		})
	}
	return sortedNames(names)
}

func sortedNames(set map[string]bool) []string {
	names := make([]string, 0, len(set))
	for name := range set {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

// assumedRelations are the comparisons in force, in the order in which they were stated.
func assumedRelations() []*assumedRelation {
	assumptionRegistry.RLock()
	defer assumptionRegistry.RUnlock()
	return append([]*assumedRelation(nil), assumptionRegistry.relations...)
}

// assumptionState is a copy of the registry.
type assumptionState struct {
	bySymbol  map[string]*SymbolAssumptions
	relations []*assumedRelation
}

func assumptionsSnapshot() assumptionState {
	assumptionRegistry.RLock()
	defer assumptionRegistry.RUnlock()
	out := assumptionState{map[string]*SymbolAssumptions{}, append([]*assumedRelation(nil), assumptionRegistry.relations...)}
	for name, s := range assumptionRegistry.bySymbol {
		clone := *s
		out.bySymbol[name] = &clone
	}
	return out
}

// restore puts a copy of the state back, so that it can be restored again after further assumptions.
func (s assumptionState) restore() {
	assumptionRegistry.Lock()
	defer assumptionRegistry.Unlock()
	assumptionRegistry.bySymbol = make(map[string]*SymbolAssumptions, len(s.bySymbol))
	for name, a := range s.bySymbol {
		clone := *a
		assumptionRegistry.bySymbol[name] = &clone
	}
	assumptionRegistry.relations = append([]*assumedRelation(nil), s.relations...)
}

// deriveAssumptions checks that the assumptions, the last of which was stated, do not contradict each
// other, and records the signs of the symbols that follow from the comparisons. A contradiction may go
// unnoticed; no point satisfies the assumptions then, and no answer is wrong at one.
func deriveAssumptions(stated string) error {
	conflict := fmt.Errorf("%w: %s contradicts the others", errAssumptionConflict, stated)
	v := newAssumptionEnv()
	if why, ok := dfTry(v.knowAssumptions); !ok {
		if why == dfContradiction || why == dfFactsContradict {
			return conflict
		}
		return nil
	}
	if !v.consistent() {
		return conflict
	}
	if _, solvable := assumedValues(); !solvable {
		return conflict
	}
	if len(assumedRelations()) == 0 {
		return nil
	}
	for _, name := range assumedSymbols() {
		if !v.realNames[name] {
			continue
		}
		signs := dfSome
		dfTry(func() { signs = v.signSet(dfSymbolForm(name)) })
		for _, known := range []struct {
			signs     int
			predicate string
		}{
			{dfPos, "positive"}, {dfNeg, "negative"}, {dfPos | dfNil, "nonnegative"}, {dfNeg | dfNil, "nonpositive"},
			{dfPos | dfNeg, "nonzero"},
		} {
			if signs&^known.signs != 0 {
				continue
			}
			if err := applyAssumption(name, known.predicate); err != nil {
				if signs == dfNil {
					continue // 0 is neither positive nor negative
				}
				return conflict
			}
		}
	}
	return nil
}

// newAssumptionEnv is an environment for the sign rules in which a symbol is complex until an
// assumption says that it is real. It holds no facts yet.
func newAssumptionEnv() *dfEnv {
	v := newDfEnv()
	v.complexSymbols = true
	v.realNames = map[string]bool{}
	for _, name := range assumedSymbols() {
		if snapshotSymbolAssumptions(name).Real {
			v.realNames[name] = true
		}
	}
	return v
}

// consistent reports whether no fact is shown to be impossible by the others.
func (v *dfEnv) consistent() bool {
	for i, f := range v.facts.list {
		if !v.isReal(f.u) {
			continue
		}
		others := append(append([]dfFact(nil), v.facts.list[:i]...), v.facts.list[i+1:]...)
		w := *v
		w.facts = &dfFacts{list: others}
		impossible := false
		if _, ok := dfTry(func() { impossible = w.signSet(f.u)&f.signs == 0 }); ok && impossible {
			return false
		}
	}
	return true
}

// knowRelations loads the comparisons in force as facts.
func (v *dfEnv) knowRelations() {
	for _, r := range assumedRelations() {
		var u *dfForm
		if _, ok := dfTry(func() { u = v.sub(v.fromAST(r.left), v.fromAST(r.right)) }); !ok {
			continue // a comparison that the sign rules cannot read is not used
		}
		v.knowStated(u, assumptionSigns[r.op])
		// abs(w) < c is -c < w < c for a real w.
		for _, side := range []struct {
			size, bound ast.Expr
			less        bool
		}{{r.left, r.right, r.op == "<" || r.op == "<="}, {r.right, r.left, r.op == ">" || r.op == ">="}} {
			w, isAbs := assumptionAbsArg(side.size)
			if !isAbs || !side.less {
				continue
			}
			signs := assumptionSigns[r.op]
			if signs&dfNeg != 0 {
				signs = dfFlip(signs)
			}
			dfTry(func() {
				inner, bound := v.fromAST(w), v.fromAST(side.bound)
				if v.isReal(inner) {
					v.knowStated(v.sub(bound, inner), signs)
					v.knowStated(v.add(bound, inner), signs)
				}
			})
		}
	}
}

const dfContradiction = "the assumptions contradict each other"

// knowStated records that u has one of the signs, and what follows when u is an integer form.
func (v *dfEnv) knowStated(u *dfForm, signs int) {
	if u.isZero() || u.isConstant() {
		have := dfNil
		if !u.isZero() {
			if !v.isReal(u) {
				return
			}
			have = v.constantSign(u)
		}
		if have&signs == 0 {
			v.fail(dfContradiction)
		}
		return
	}
	v.know(u, signs)
	v.tightenInteger(u)
}

// tightenInteger sharpens what is known of u = c*(g*w + b), with an integer form w, integers g and b
// and c > 0: 2*n > 5 is n >= 3.
func (v *dfEnv) tightenInteger(u *dfForm) {
	if len(v.integerNames) == 0 {
		return
	}
	s, _ := v.primitive(u)
	signs := dfSome
	for _, f := range v.facts.list {
		if f.u.equal(s) {
			signs = f.signs
		}
	}
	if signs != dfPos && signs != dfNeg && signs != dfPos|dfNil && signs != dfNeg|dfNil && signs != dfNil {
		return
	}
	if signs&dfPos == 0 {
		s, signs = v.neg(s), dfFlip(signs)
	}
	g, b, w := new(big.Int), new(big.Rat), &dfForm{}
	for _, t := range s.terms {
		if len(t.f) == 0 {
			b = t.c
			continue
		}
		if !t.c.IsInt() || !v.isIntegerProduct(t.f) {
			return
		}
		g.GCD(nil, nil, g, new(big.Int).Abs(t.c.Num()))
		w.terms = append(w.terms, t)
	}
	if g.Sign() == 0 {
		return
	}
	w = v.scale(w, new(big.Rat).SetFrac(big.NewInt(1), g))
	bound := new(big.Rat).Quo(new(big.Rat).Neg(b), new(big.Rat).SetInt(g)) // w > bound or w >= bound
	if signs == dfNil {
		if !bound.IsInt() {
			v.fail(dfContradiction)
		}
		return
	}
	least := new(big.Int).Div(bound.Num(), bound.Denom())
	if signs == dfPos || !bound.IsInt() {
		least.Add(least, big.NewInt(1))
	}
	v.know(v.sub(w, dfRatForm(new(big.Rat).SetInt(least))), dfPos|dfNil)
}

// assumedValue is a symbol with the value the assumptions give it.
type assumedValue struct {
	name  string
	value ast.Expr
}

// assumedValues solves the equations among the assumptions for symbols in which they are linear with a
// rational coefficient. Each value holds none of the symbols solved for. solvable is false when the
// equations contradict each other.
func assumedValues() (values []assumedValue, solvable bool) {
	solvable = true
	v := newAssumptionEnv()
	if _, ok := dfTry(v.knowAssumptions); !ok {
		return nil, true
	}
	type equation struct {
		u     *dfForm
		first []string // the symbols to solve for first
	}
	var equations []equation
	for _, r := range assumedRelations() {
		if r.op != "=" {
			continue
		}
		var first []string
		for _, side := range []ast.Expr{r.left, r.right} {
			if s, ok := side.(*ast.Symbol); ok && r.names[s.Name] {
				first = append(first, s.Name)
			}
		}
		dfTry(func() { equations = append(equations, equation{v.sub(v.fromAST(r.left), v.fromAST(r.right)), first}) })
	}
	for _, f := range v.facts.list {
		if f.signs == dfNil && v.isReal(f.u) {
			equations = append(equations, equation{f.u, nil})
		}
	}
	forms := map[string]*dfForm{}
	var order []string
	for _, eq := range equations {
		dfTry(func() {
			u := eq.u
			for _, name := range order {
				u = v.substitute(u, name, forms[name])
			}
			if q, number := u.rat(); number && q.Sign() != 0 {
				solvable = false
			}
			names := map[string]bool{}
			u.symbols(names)
			for _, name := range append(append([]string(nil), eq.first...), sortedNames(names)...) {
				if !names[name] {
					continue
				}
				c1, c0, ok := v.linearIn(u, name)
				if !ok {
					continue
				}
				q, rational := c1.rat()
				if !rational || q.Sign() == 0 {
					continue
				}
				value := v.scale(c0, new(big.Rat).Neg(new(big.Rat).Inv(q)))
				for _, have := range order {
					forms[have] = v.substitute(forms[have], name, value)
				}
				forms[name] = value
				order = append(order, name)
				return
			}
		})
	}
	for _, name := range order {
		dfTry(func() { values = append(values, assumedValue{name, v.toAST(forms[name])}) })
	}
	return values, solvable
}

// substituteAssumedValues puts the values that the assumptions give to symbols into e.
func substituteAssumedValues(e ast.Expr) ast.Expr {
	values, _ := assumedValues()
	for _, s := range values {
		e, _ = substituteSubexpressionAST(e, ast.NewVariable(s.name), s.value)
	}
	return e
}
