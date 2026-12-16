package polynomial

import (
	"fmt"
	"sort"
	"strings"
	"unicode"
)

const maxBooleanTruthVars = 10

type boolNode interface {
	eval(map[string]bool) bool
	collectVars(map[string]bool)
	format(parentPrec int) string
}

type boolConst struct{ Value bool }
type boolVar struct{ Name string }
type boolNot struct{ X boolNode }
type boolBinary struct {
	Op   string
	L, R boolNode
}

func (n boolConst) eval(map[string]bool) bool   { return n.Value }
func (n boolConst) collectVars(map[string]bool) {}
func (n boolConst) format(int) string {
	if n.Value {
		return "true"
	}
	return "false"
}

func (n boolVar) eval(env map[string]bool) bool    { return env[n.Name] }
func (n boolVar) collectVars(vars map[string]bool) { vars[n.Name] = true }
func (n boolVar) format(int) string                { return n.Name }

func (n boolNot) eval(env map[string]bool) bool    { return !n.X.eval(env) }
func (n boolNot) collectVars(vars map[string]bool) { n.X.collectVars(vars) }
func (n boolNot) format(parentPrec int) string {
	out := "!" + n.X.format(boolPrecedence("not"))
	if boolPrecedence("not") < parentPrec {
		return "(" + out + ")"
	}
	return out
}

func (n boolBinary) eval(env map[string]bool) bool {
	left := n.L.eval(env)
	switch n.Op {
	case "and":
		return left && n.R.eval(env)
	case "or":
		return left || n.R.eval(env)
	case "xor":
		return left != n.R.eval(env)
	case "implies":
		return !left || n.R.eval(env)
	case "iff":
		return left == n.R.eval(env)
	default:
		return false
	}
}

func (n boolBinary) collectVars(vars map[string]bool) {
	n.L.collectVars(vars)
	n.R.collectVars(vars)
}

func (n boolBinary) format(parentPrec int) string {
	prec := boolPrecedence(n.Op)
	opText := map[string]string{
		"and":     " & ",
		"or":      " | ",
		"xor":     " xor ",
		"implies": " -> ",
		"iff":     " <-> ",
	}[n.Op]
	rightParent := prec
	if n.Op == "implies" {
		rightParent = prec - 1
	}
	out := n.L.format(prec) + opText + n.R.format(rightParent)
	if prec < parentPrec {
		return "(" + out + ")"
	}
	return out
}

// BooleanTruthTableString returns the exact truth table for a propositional
// formula over at most maxBooleanTruthVars variables.
func BooleanTruthTableString(formula string) (string, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return "", err
	}
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return "", err
	}
	rows := make([]string, 0, len(assignments))
	for _, env := range assignments {
		rows = append(rows, "{"+formatBoolAssignment(vars, env)+" => "+formatBool(expr.eval(env))+"}")
	}
	return "vars=[" + strings.Join(vars, ", ") + "]; rows=[" + strings.Join(rows, ", ") + "]", nil
}

// BooleanSimplifyString applies exact propositional simplification rules and
// falls back to canonical DNF for formulas whose truth table is constant.
func BooleanSimplifyString(formula string) (string, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return "", err
	}
	simplified := simplifyBoolNode(expr)
	if value, ok, err := booleanConstantValue(simplified, vars); err != nil {
		return "", err
	} else if ok {
		return formatBool(value), nil
	}
	return simplified.format(0), nil
}

// BooleanCNFString returns a canonical conjunctive normal form derived from
// the exact truth table.
func BooleanCNFString(formula string) (string, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return "", err
	}
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return "", err
	}
	clauses := make([]string, 0)
	for _, env := range assignments {
		if expr.eval(env) {
			continue
		}
		lits := make([]string, 0, len(vars))
		for _, v := range vars {
			if env[v] {
				lits = append(lits, "!"+v)
			} else {
				lits = append(lits, v)
			}
		}
		clauses = append(clauses, formatBoolClause(lits, " | "))
	}
	if len(clauses) == 0 {
		return "true", nil
	}
	if len(clauses) == len(assignments) {
		return "false", nil
	}
	return strings.Join(clauses, " & "), nil
}

// BooleanDNFString returns a canonical disjunctive normal form derived from
// the exact truth table.
func BooleanDNFString(formula string) (string, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return "", err
	}
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return "", err
	}
	terms := make([]string, 0)
	for _, env := range assignments {
		if !expr.eval(env) {
			continue
		}
		lits := make([]string, 0, len(vars))
		for _, v := range vars {
			if env[v] {
				lits = append(lits, v)
			} else {
				lits = append(lits, "!"+v)
			}
		}
		terms = append(terms, formatBoolClause(lits, " & "))
	}
	if len(terms) == 0 {
		return "false", nil
	}
	if len(terms) == len(assignments) {
		return "true", nil
	}
	return strings.Join(terms, " | "), nil
}

// BooleanSATString decides satisfiability and returns the first exact witness
// in lexicographic assignment order.
func BooleanSATString(formula string) (string, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return "", err
	}
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return "", err
	}
	for _, env := range assignments {
		if expr.eval(env) {
			return "true; witness={" + formatBoolAssignment(vars, env) + "}", nil
		}
	}
	return "false", nil
}

func BooleanTautologyString(formula string) (string, error) {
	ok, err := booleanAllAssignments(formula, true)
	if err != nil {
		return "", err
	}
	return formatBool(ok), nil
}

func BooleanContradictionString(formula string) (string, error) {
	ok, err := booleanAllAssignments(formula, false)
	if err != nil {
		return "", err
	}
	return formatBool(ok), nil
}

func BooleanImpliesString(leftFormula, rightFormula string) (string, error) {
	combined := "(" + leftFormula + ") -> (" + rightFormula + ")"
	return BooleanTautologyString(combined)
}

func BooleanEquivalentString(leftFormula, rightFormula string) (string, error) {
	combined := "(" + leftFormula + ") <-> (" + rightFormula + ")"
	return BooleanTautologyString(combined)
}

func booleanAllAssignments(formula string, target bool) (bool, error) {
	expr, vars, err := parseBooleanFormulaWithVars(formula)
	if err != nil {
		return false, err
	}
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return false, err
	}
	for _, env := range assignments {
		if expr.eval(env) != target {
			return false, nil
		}
	}
	return true, nil
}

func parseBooleanFormulaWithVars(formula string) (boolNode, []string, error) {
	parser, err := newBoolParser(formula)
	if err != nil {
		return nil, nil, err
	}
	expr, err := parser.parse()
	if err != nil {
		return nil, nil, err
	}
	varSet := make(map[string]bool)
	expr.collectVars(varSet)
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return expr, vars, nil
}

func booleanAssignments(vars []string) ([]map[string]bool, error) {
	if len(vars) > maxBooleanTruthVars {
		return nil, fmt.Errorf("boolean truth-table commands support at most %d variables (got %d)", maxBooleanTruthVars, len(vars))
	}
	total := 1 << len(vars)
	assignments := make([]map[string]bool, 0, total)
	for mask := 0; mask < total; mask++ {
		env := make(map[string]bool, len(vars))
		for i, v := range vars {
			env[v] = mask&(1<<(len(vars)-1-i)) != 0
		}
		assignments = append(assignments, env)
	}
	return assignments, nil
}

func booleanConstantValue(expr boolNode, vars []string) (bool, bool, error) {
	assignments, err := booleanAssignments(vars)
	if err != nil {
		return false, false, err
	}
	if len(assignments) == 0 {
		return expr.eval(nil), true, nil
	}
	first := expr.eval(assignments[0])
	for _, env := range assignments[1:] {
		if expr.eval(env) != first {
			return false, false, nil
		}
	}
	return first, true, nil
}

func simplifyBoolNode(expr boolNode) boolNode {
	switch n := expr.(type) {
	case boolNot:
		x := simplifyBoolNode(n.X)
		switch t := x.(type) {
		case boolConst:
			return boolConst{Value: !t.Value}
		case boolNot:
			return t.X
		default:
			return boolNot{X: x}
		}
	case boolBinary:
		l := simplifyBoolNode(n.L)
		r := simplifyBoolNode(n.R)
		if sameBoolNode(l, r) {
			switch n.Op {
			case "and", "or":
				return l
			case "xor":
				return boolConst{Value: false}
			case "implies", "iff":
				return boolConst{Value: true}
			}
		}
		if areComplements(l, r) {
			switch n.Op {
			case "and":
				return boolConst{Value: false}
			case "or", "xor":
				return boolConst{Value: true}
			case "iff":
				return boolConst{Value: false}
			}
		}
		if lc, ok := l.(boolConst); ok {
			return simplifyBoolLeftConst(n.Op, lc.Value, r)
		}
		if rc, ok := r.(boolConst); ok {
			return simplifyBoolRightConst(n.Op, l, rc.Value)
		}
		return boolBinary{Op: n.Op, L: l, R: r}
	default:
		return expr
	}
}

func simplifyBoolLeftConst(op string, value bool, r boolNode) boolNode {
	switch op {
	case "and":
		if value {
			return r
		}
		return boolConst{Value: false}
	case "or":
		if value {
			return boolConst{Value: true}
		}
		return r
	case "xor":
		if value {
			return simplifyBoolNode(boolNot{X: r})
		}
		return r
	case "implies":
		if value {
			return r
		}
		return boolConst{Value: true}
	case "iff":
		if value {
			return r
		}
		return simplifyBoolNode(boolNot{X: r})
	default:
		return boolBinary{Op: op, L: boolConst{Value: value}, R: r}
	}
}

func simplifyBoolRightConst(op string, l boolNode, value bool) boolNode {
	switch op {
	case "and":
		if value {
			return l
		}
		return boolConst{Value: false}
	case "or":
		if value {
			return boolConst{Value: true}
		}
		return l
	case "xor":
		if value {
			return simplifyBoolNode(boolNot{X: l})
		}
		return l
	case "implies":
		if value {
			return boolConst{Value: true}
		}
		return simplifyBoolNode(boolNot{X: l})
	case "iff":
		if value {
			return l
		}
		return simplifyBoolNode(boolNot{X: l})
	default:
		return boolBinary{Op: op, L: l, R: boolConst{Value: value}}
	}
}

func sameBoolNode(a, b boolNode) bool {
	return a.format(0) == b.format(0)
}

func areComplements(a, b boolNode) bool {
	if na, ok := a.(boolNot); ok && sameBoolNode(na.X, b) {
		return true
	}
	if nb, ok := b.(boolNot); ok && sameBoolNode(a, nb.X) {
		return true
	}
	return false
}

func formatBoolAssignment(vars []string, env map[string]bool) string {
	parts := make([]string, 0, len(vars))
	for _, v := range vars {
		parts = append(parts, v+"="+formatBool(env[v]))
	}
	return strings.Join(parts, ", ")
}

func formatBool(value bool) string {
	if value {
		return "true"
	}
	return "false"
}

func formatBoolClause(lits []string, sep string) string {
	if len(lits) == 0 {
		return "true"
	}
	if len(lits) == 1 {
		return lits[0]
	}
	return "(" + strings.Join(lits, sep) + ")"
}

func boolPrecedence(op string) int {
	switch op {
	case "iff":
		return 1
	case "implies":
		return 2
	case "xor":
		return 3
	case "or":
		return 4
	case "and":
		return 5
	case "not":
		return 6
	default:
		return 7
	}
}

type boolTokenKind int

const (
	boolTokenEOF boolTokenKind = iota
	boolTokenIdent
	boolTokenConst
	boolTokenOp
	boolTokenLParen
	boolTokenRParen
)

type boolToken struct {
	Kind boolTokenKind
	Text string
}

type boolParser struct {
	tokens []boolToken
	pos    int
}

func newBoolParser(input string) (*boolParser, error) {
	tokens, err := lexBooleanFormula(input)
	if err != nil {
		return nil, err
	}
	return &boolParser{tokens: tokens}, nil
}

func (p *boolParser) parse() (boolNode, error) {
	expr, err := p.parseIff()
	if err != nil {
		return nil, err
	}
	if p.peek().Kind != boolTokenEOF {
		return nil, fmt.Errorf("unexpected token %q in boolean formula", p.peek().Text)
	}
	return expr, nil
}

func (p *boolParser) parseIff() (boolNode, error) {
	left, err := p.parseImplies()
	if err != nil {
		return nil, err
	}
	for p.matchOp("iff") {
		right, err := p.parseImplies()
		if err != nil {
			return nil, err
		}
		left = boolBinary{Op: "iff", L: left, R: right}
	}
	return left, nil
}

func (p *boolParser) parseImplies() (boolNode, error) {
	left, err := p.parseXor()
	if err != nil {
		return nil, err
	}
	if p.matchOp("implies") {
		right, err := p.parseImplies()
		if err != nil {
			return nil, err
		}
		return boolBinary{Op: "implies", L: left, R: right}, nil
	}
	return left, nil
}

func (p *boolParser) parseXor() (boolNode, error) {
	left, err := p.parseOr()
	if err != nil {
		return nil, err
	}
	for p.matchOp("xor") {
		right, err := p.parseOr()
		if err != nil {
			return nil, err
		}
		left = boolBinary{Op: "xor", L: left, R: right}
	}
	return left, nil
}

func (p *boolParser) parseOr() (boolNode, error) {
	left, err := p.parseAnd()
	if err != nil {
		return nil, err
	}
	for p.matchOp("or") {
		right, err := p.parseAnd()
		if err != nil {
			return nil, err
		}
		left = boolBinary{Op: "or", L: left, R: right}
	}
	return left, nil
}

func (p *boolParser) parseAnd() (boolNode, error) {
	left, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.matchOp("and") {
		right, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		left = boolBinary{Op: "and", L: left, R: right}
	}
	return left, nil
}

func (p *boolParser) parseUnary() (boolNode, error) {
	if p.matchOp("not") {
		x, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return boolNot{X: x}, nil
	}
	return p.parsePrimary()
}

func (p *boolParser) parsePrimary() (boolNode, error) {
	tok := p.peek()
	switch tok.Kind {
	case boolTokenIdent:
		p.pos++
		return boolVar{Name: tok.Text}, nil
	case boolTokenConst:
		p.pos++
		return boolConst{Value: tok.Text == "true"}, nil
	case boolTokenLParen:
		p.pos++
		expr, err := p.parseIff()
		if err != nil {
			return nil, err
		}
		if p.peek().Kind != boolTokenRParen {
			return nil, fmt.Errorf("missing ')' in boolean formula")
		}
		p.pos++
		return expr, nil
	default:
		return nil, fmt.Errorf("unexpected token %q in boolean formula", tok.Text)
	}
}

func (p *boolParser) peek() boolToken {
	if p.pos >= len(p.tokens) {
		return boolToken{Kind: boolTokenEOF}
	}
	return p.tokens[p.pos]
}

func (p *boolParser) matchOp(op string) bool {
	if p.peek().Kind == boolTokenOp && p.peek().Text == op {
		p.pos++
		return true
	}
	return false
}

func lexBooleanFormula(input string) ([]boolToken, error) {
	tokens := make([]boolToken, 0)
	for i := 0; i < len(input); {
		r := rune(input[i])
		if unicode.IsSpace(r) {
			i++
			continue
		}
		if isBoolIdentStart(r) {
			start := i
			i++
			for i < len(input) && isBoolIdentPart(rune(input[i])) {
				i++
			}
			word := strings.ToLower(input[start:i])
			switch word {
			case "true", "t":
				tokens = append(tokens, boolToken{Kind: boolTokenConst, Text: "true"})
			case "false", "f":
				tokens = append(tokens, boolToken{Kind: boolTokenConst, Text: "false"})
			case "and":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "and"})
			case "or":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "or"})
			case "not":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "not"})
			case "xor":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "xor"})
			case "implies":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "implies"})
			case "iff", "equiv":
				tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "iff"})
			default:
				tokens = append(tokens, boolToken{Kind: boolTokenIdent, Text: input[start:i]})
			}
			continue
		}
		if strings.HasPrefix(input[i:], "<->") || strings.HasPrefix(input[i:], "<=>") {
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "iff"})
			i += 3
			continue
		}
		if strings.HasPrefix(input[i:], "->") || strings.HasPrefix(input[i:], "=>") {
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "implies"})
			i += 2
			continue
		}
		if strings.HasPrefix(input[i:], "&&") {
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "and"})
			i += 2
			continue
		}
		if strings.HasPrefix(input[i:], "||") {
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "or"})
			i += 2
			continue
		}
		switch input[i] {
		case '(':
			tokens = append(tokens, boolToken{Kind: boolTokenLParen, Text: "("})
		case ')':
			tokens = append(tokens, boolToken{Kind: boolTokenRParen, Text: ")"})
		case '&':
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "and"})
		case '|':
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "or"})
		case '!', '~':
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "not"})
		case '^':
			tokens = append(tokens, boolToken{Kind: boolTokenOp, Text: "xor"})
		case '0':
			tokens = append(tokens, boolToken{Kind: boolTokenConst, Text: "false"})
		case '1':
			tokens = append(tokens, boolToken{Kind: boolTokenConst, Text: "true"})
		default:
			return nil, fmt.Errorf("unexpected character %q in boolean formula", input[i])
		}
		i++
	}
	tokens = append(tokens, boolToken{Kind: boolTokenEOF})
	return tokens, nil
}

func isBoolIdentStart(r rune) bool {
	return unicode.IsLetter(r) || r == '_'
}

func isBoolIdentPart(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_'
}
