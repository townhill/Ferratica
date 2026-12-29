package polynomial

import (
	"ferratica/ast"
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
	"sync"
	"unicode"
)

// SymbolAssumptions records user-provided domain facts for a single symbol.
// The current registry is intentionally conservative: it only exposes facts
// that are globally safe for algebraic rewrites such as sqrt(x^2), abs(x), and
// sgn(x).
type SymbolAssumptions struct {
	Symbol       string
	Real         bool
	Integer      bool
	Positive     bool
	NonNegative  bool
	Negative     bool
	NonPositive  bool
	NonZero      bool
	UnitInterval bool
}

// assumptionWords are the words assume and --assume read, as they are listed for a word that is not
// one of them.
const assumptionWords = "real, integer, positive, negative, nonnegative, nonpositive, nonzero, unit_interval"

var assumptionRegistry = struct {
	sync.RWMutex
	bySymbol  map[string]*SymbolAssumptions
	relations []*assumedRelation // assumption_relations.go
	stated    int                // the number of relations stated so far
}{
	bySymbol: make(map[string]*SymbolAssumptions),
}

// errAssumptionConflict is wrapped by the error for an assumption that contradicts the others.
var errAssumptionConflict = errors.New("conflicting assumptions")

// ClearAssumptions removes all user-provided symbolic assumptions.
func ClearAssumptions() {
	assumptionRegistry.Lock()
	defer assumptionRegistry.Unlock()
	assumptionRegistry.bySymbol = make(map[string]*SymbolAssumptions)
	assumptionRegistry.relations = nil
}

// ClearAssumptionsString removes all assumptions and returns a REPL-friendly
// confirmation.
func ClearAssumptionsString() string {
	ClearAssumptions()
	return "assumptions cleared"
}

// AssumeString records a symbolic assumption and says what was assumed. Supported forms include:
//
//	assume(x, positive)
//	assume(x >= 0)
//	assume(n, integer)
//	assume(0 < x < 1)
//	assume(a > 2*b)
//
// The statements with one argument are those of AssumeStatement.
func AssumeString(args ...string) (string, error) {
	clean := make([]string, 0, len(args))
	for _, arg := range args {
		if trimmed := strings.TrimSpace(arg); trimmed != "" {
			clean = append(clean, trimmed)
		}
	}
	if len(clean) == 0 || len(clean) > 2 {
		return "", fmt.Errorf("usage: assume(symbol, predicate) or assume(comparison)")
	}
	if len(clean) == 2 {
		before := assumptionsSnapshot()
		symbol := clean[0]
		err := applyAssumption(symbol, clean[1])
		if err == nil {
			err = deriveAssumptions(symbol + " " + clean[1])
		}
		if err != nil {
			before.restore()
			return "", err
		}
		return "assumed " + formatSymbolAssumptions(snapshotSymbolAssumptions(symbol)), nil
	}
	stated := len(assumedRelations())
	read, err := AssumeStatement(clean[0])
	if err != nil {
		return "", err
	}
	if len(assumedRelations()) == stated {
		if names := assumptionStatementNames(read); len(names) == 1 {
			return "assumed " + formatSymbolAssumptions(snapshotSymbolAssumptions(names[0])), nil
		}
	}
	return "assumed " + read, nil
}

// assumptionStatementNames are the symbols of a statement that AssumeStatement has read.
func assumptionStatementNames(read string) []string {
	sides, ops := splitComparisons(read)
	if len(ops) == 0 {
		return strings.Fields(read)[:1]
	}
	names := map[string]bool{}
	for _, side := range sides {
		if e, err := parseStandaloneExpr(side); err == nil {
			for _, name := range assumptionRealNames(e) {
				names[name] = true
			}
		}
	}
	return sortedNames(names)
}

// AssumptionsString returns all current assumptions in deterministic order.
func AssumptionsString() string {
	assumptionRegistry.RLock()
	symbols := make([]string, 0, len(assumptionRegistry.bySymbol))
	for symbol := range assumptionRegistry.bySymbol {
		symbols = append(symbols, symbol)
	}
	assumptionRegistry.RUnlock()
	sort.Strings(symbols)
	parts := make([]string, 0, len(symbols))
	for _, symbol := range symbols {
		parts = append(parts, formatSymbolAssumptions(snapshotSymbolAssumptions(symbol)))
	}
	for _, r := range assumedRelations() {
		parts = append(parts, r.text())
	}
	if len(parts) == 0 {
		return "assumptions = none"
	}
	return "assumptions = " + strings.Join(parts, "; ")
}

func predicateFromRelation(op string, reversed bool) (string, error) {
	if !reversed {
		switch op {
		case ">":
			return "positive", nil
		case ">=":
			return "nonnegative", nil
		case "<":
			return "negative", nil
		case "<=":
			return "nonpositive", nil
		case "!=":
			return "nonzero", nil
		}
	}
	switch op {
	case ">":
		return "negative", nil
	case ">=":
		return "nonpositive", nil
	case "<":
		return "positive", nil
	case "<=":
		return "nonnegative", nil
	case "!=":
		return "nonzero", nil
	}
	return "", fmt.Errorf("unsupported assumption relation %q", op)
}

func applyAssumption(symbol, predicate string) error {
	symbol = strings.TrimSpace(symbol)
	if err := checkAssumptionSymbol(symbol); err != nil {
		return err
	}
	canonical := canonicalAssumptionPredicate(predicate)
	if canonical == "" {
		return fmt.Errorf("unknown assumption %q about %s; the words that are known are %s", strings.TrimSpace(predicate), symbol, assumptionWords)
	}

	assumptionRegistry.Lock()
	defer assumptionRegistry.Unlock()
	s := SymbolAssumptions{Symbol: symbol}
	if have := assumptionRegistry.bySymbol[symbol]; have != nil {
		s = *have
	}
	if err := setSymbolAssumption(&s, canonical); err != nil {
		return err
	}
	assumptionRegistry.bySymbol[symbol] = &s
	return nil
}

// checkAssumptionSymbol reports why nothing can be assumed about a name: it is no name, or that of a
// constant.
func checkAssumptionSymbol(name string) error {
	if !validAssumptionSymbol(name) {
		return fmt.Errorf("invalid assumption symbol %q", name)
	}
	if what, constant := IsBuiltinConstantName(name); constant {
		return fmt.Errorf("nothing can be assumed about %s: it is %s, not a symbol", name, what)
	}
	if isInfiniteBound(name) {
		return fmt.Errorf("nothing can be assumed about %s: it stands for infinity", name)
	}
	return nil
}

// canonicalAssumptionPredicate is the one spelling of an assumption word, or "" for a word that is not
// known.
func canonicalAssumptionPredicate(predicate string) string {
	p := strings.ToLower(strings.TrimSpace(predicate))
	p = strings.TrimPrefix(p, "is_")
	p = strings.ReplaceAll(p, "-", "_")
	p = strings.ReplaceAll(p, " ", "_")
	switch p {
	case "pos", "+", ">0", "positive":
		return "positive"
	case "nonnegative", "non_negative", "nonneg", ">=0":
		return "nonnegative"
	case "neg", "-", "<0", "negative":
		return "negative"
	case "nonpositive", "non_positive", "nonpos", "<=0":
		return "nonpositive"
	case "nonzero", "non_zero", "!=0":
		return "nonzero"
	case "real", "reals", "r":
		return "real"
	case "integer", "integers", "int", "z":
		return "integer"
	case "unit_interval", "abs_le_1", "absolute_value_le_1":
		return "unit_interval"
	}
	return ""
}

func setSymbolAssumption(s *SymbolAssumptions, predicate string) error {
	switch predicate {
	case "positive":
		if s.Negative || s.NonPositive {
			return fmt.Errorf("%w for %s", errAssumptionConflict, s.Symbol)
		}
		s.Positive = true
		s.NonNegative = true
		s.NonZero = true
		s.Real = true
	case "nonnegative":
		if s.Negative {
			return fmt.Errorf("%w for %s", errAssumptionConflict, s.Symbol)
		}
		s.NonNegative = true
		s.Real = true
	case "negative":
		if s.Positive || s.NonNegative {
			return fmt.Errorf("%w for %s", errAssumptionConflict, s.Symbol)
		}
		s.Negative = true
		s.NonPositive = true
		s.NonZero = true
		s.Real = true
	case "nonpositive":
		if s.Positive {
			return fmt.Errorf("%w for %s", errAssumptionConflict, s.Symbol)
		}
		s.NonPositive = true
		s.Real = true
	case "nonzero":
		s.NonZero = true
	case "real":
		s.Real = true
	case "integer":
		s.Integer = true
		s.Real = true
	case "unit_interval":
		s.UnitInterval = true
		s.Real = true
	}
	return nil
}

func snapshotSymbolAssumptions(symbol string) SymbolAssumptions {
	assumptionRegistry.RLock()
	defer assumptionRegistry.RUnlock()
	s := assumptionRegistry.bySymbol[symbol]
	if s == nil {
		return SymbolAssumptions{Symbol: symbol}
	}
	return *s
}

// withoutAnyAssumption runs f with all assumptions set aside.
func withoutAnyAssumption(f func()) { withoutAssumptions(assumedSymbols(), f) }

// withoutAssumptions runs f with the assumptions about the names set aside, and with them every
// comparison in which one of the names stands. A variable of integration is bound: assume(x > 0) speaks
// of the x outside the integral, and with it the integral of abs(x) from -1 to 1 would be that of x.
func withoutAssumptions(names []string, f func()) {
	assumptionRegistry.Lock()
	aside := map[string]*SymbolAssumptions{}
	for _, name := range names {
		if s := assumptionRegistry.bySymbol[name]; s != nil {
			aside[name] = s
			delete(assumptionRegistry.bySymbol, name)
		}
	}
	var kept, asideRelations []*assumedRelation
	for _, r := range assumptionRegistry.relations {
		bound := false
		for _, name := range names {
			bound = bound || r.names[name]
		}
		if bound {
			asideRelations = append(asideRelations, r)
		} else {
			kept = append(kept, r)
		}
	}
	assumptionRegistry.relations = kept
	assumptionRegistry.Unlock()
	if len(aside)+len(asideRelations) > 0 {
		defer func() {
			assumptionRegistry.Lock()
			defer assumptionRegistry.Unlock()
			for name, s := range aside {
				if assumptionRegistry.bySymbol[name] == nil {
					assumptionRegistry.bySymbol[name] = s
				}
			}
			all := append(append([]*assumedRelation(nil), assumptionRegistry.relations...), asideRelations...)
			sort.SliceStable(all, func(i, j int) bool { return all[i].id < all[j].id })
			assumptionRegistry.relations = all
		}()
	}
	f()
}

// assumedSymbols lists the symbols in the assumptions, in order.
func assumedSymbols() []string {
	assumptionRegistry.RLock()
	defer assumptionRegistry.RUnlock()
	names := map[string]bool{}
	for name := range assumptionRegistry.bySymbol {
		names[name] = true
	}
	for _, r := range assumptionRegistry.relations {
		for name := range r.names {
			names[name] = true
		}
	}
	return sortedNames(names)
}

func formatSymbolAssumptions(s SymbolAssumptions) string {
	preds := make([]string, 0, 8)
	if s.Real {
		preds = append(preds, "real")
	}
	if s.Integer {
		preds = append(preds, "integer")
	}
	if s.Positive {
		preds = append(preds, "positive")
	} else if s.Negative {
		preds = append(preds, "negative")
	}
	if s.NonNegative && !s.Positive {
		preds = append(preds, "nonnegative")
	}
	if s.NonPositive && !s.Negative {
		preds = append(preds, "nonpositive")
	}
	if s.NonZero && !s.Positive && !s.Negative {
		preds = append(preds, "nonzero")
	}
	if s.UnitInterval {
		preds = append(preds, "unit_interval")
	}
	if len(preds) == 0 {
		preds = append(preds, "unconstrained")
	}
	return s.Symbol + ": " + strings.Join(preds, ", ")
}

func validAssumptionSymbol(symbol string) bool {
	symbol = strings.TrimSpace(symbol)
	if symbol == "" {
		return false
	}
	for i, r := range symbol {
		if i == 0 {
			if r != '_' && r != '$' && !unicode.IsLetter(r) {
				return false
			}
			continue
		}
		if r != '_' && r != '$' && !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			return false
		}
	}
	return true
}

func assumptionSymbolIsPositive(symbol string) bool {
	return snapshotSymbolAssumptions(symbol).Positive
}

func assumptionSymbolIsNegative(symbol string) bool {
	return snapshotSymbolAssumptions(symbol).Negative
}

func assumptionSymbolIsNonNegative(symbol string) bool {
	s := snapshotSymbolAssumptions(symbol)
	return s.Positive || s.NonNegative
}

func assumptionSymbolIsNonPositive(symbol string) bool {
	s := snapshotSymbolAssumptions(symbol)
	return s.Negative || s.NonPositive
}

func assumptionSymbolIsUnitInterval(symbol string) bool {
	return snapshotSymbolAssumptions(symbol).UnitInterval
}

func rewriteAssumptionSensitiveAST(expr ast.Expr) ast.Expr {
	if expr == nil {
		return nil
	}
	switch e := expr.(type) {
	case *ast.NumberLiteral, *ast.Symbol, *ast.ComplexLiteral:
		return expr
	case *ast.UnaryExpr:
		if e == nil {
			return nil
		}
		return &ast.UnaryExpr{Op: e.Op, Expr: rewriteAssumptionSensitiveAST(e.Expr)}
	case *ast.BinaryExpr:
		if e == nil {
			return nil
		}
		out := &ast.BinaryExpr{
			Op:    e.Op,
			Left:  rewriteAssumptionSensitiveAST(e.Left),
			Right: rewriteAssumptionSensitiveAST(e.Right),
		}
		if e.Op == ast.BinaryPow && assumptionExponentEquals(out.Right, big.NewRat(1, 2)) {
			if rewritten, ok := rewriteAssumptionSqrtOfSquare(out.Left); ok {
				return rewritten
			}
		}
		return out
	case *ast.CallExpr:
		if e == nil || e.Callee == nil {
			return expr
		}
		args := make([]ast.Expr, len(e.Args))
		for i, arg := range e.Args {
			args[i] = rewriteAssumptionSensitiveAST(arg)
		}
		if len(args) == 1 && strings.EqualFold(strings.TrimSpace(e.Callee.Name), "sqrt") {
			if rewritten, ok := rewriteAssumptionSqrtOfSquare(args[0]); ok {
				return rewritten
			}
		}
		return &ast.CallExpr{Callee: &ast.Symbol{Name: e.Callee.Name}, Args: args}
	default:
		return expr
	}
}

func rewriteAssumptionSqrtOfSquare(arg ast.Expr) (ast.Expr, bool) {
	base, ok := assumptionSquareBase(arg)
	if !ok {
		return nil, false
	}
	symbol, ok := base.(*ast.Symbol)
	if !ok || symbol == nil {
		return nil, false
	}
	switch {
	case assumptionSymbolIsNonNegative(symbol.Name):
		return cloneExprAST(base), true
	case assumptionSymbolIsNonPositive(symbol.Name):
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(base)}, true
	default:
		return nil, false
	}
}

func assumptionSquareBase(expr ast.Expr) (ast.Expr, bool) {
	pow, ok := expr.(*ast.BinaryExpr)
	if !ok || pow == nil || pow.Op != ast.BinaryPow {
		return nil, false
	}
	if assumptionExponentEquals(pow.Right, big.NewRat(2, 1)) {
		return pow.Left, true
	}
	return nil, false
}

func assumptionExponentEquals(expr ast.Expr, want *big.Rat) bool {
	rat, ok := asRatDefinite(expr)
	return ok && rat != nil && want != nil && rat.Cmp(want) == 0
}

func rewriteAssumptionAbsArg(arg ast.Expr) (ast.Expr, bool) {
	symbol, ok := arg.(*ast.Symbol)
	if !ok || symbol == nil {
		return nil, false
	}
	switch {
	case assumptionSymbolIsNonNegative(symbol.Name):
		return cloneExprAST(arg), true
	case assumptionSymbolIsNonPositive(symbol.Name):
		return &ast.UnaryExpr{Op: ast.UnaryMinus, Expr: cloneExprAST(arg)}, true
	default:
		return nil, false
	}
}

func rewriteAssumptionSignArg(arg ast.Expr) (ast.Expr, bool) {
	symbol, ok := arg.(*ast.Symbol)
	if !ok || symbol == nil {
		return nil, false
	}
	switch {
	case assumptionSymbolIsPositive(symbol.Name):
		return ast.NewNumberLiteral(big.NewRat(1, 1)), true
	case assumptionSymbolIsNegative(symbol.Name):
		return ast.NewNumberLiteral(big.NewRat(-1, 1)), true
	default:
		return nil, false
	}
}
