package polynomial

import (
	"errors"
	"slices"
	"strings"
	"time"
)

// The cases of a limit that depends on the sign of a symbol: a*x tends to oo at oo for a > 0, to -oo for a < 0 and to 0 for a = 0.
//
// A limit that is found only under a condition, u > v, is declined with that condition (limitConditionError). The limit is then taken
// again under each of u > v, u < v and u = v, as with --assume (assumption_limit.go), and the conditions that one of these still needs
// split it further: a*x + b*x^2 depends on b, and on a where b = 0. Symbols stand for real numbers, for which one of the three holds.

// LimitCase is the limit under Condition, comparisons joined by "and" in the syntax of --assume.
type LimitCase struct{ Condition, Result string }

const (
	limitCasesDepth = 4  // conditions in one case
	limitCasesMost  = 27 // cases
)

// limitConditional is the decline of a limit that needs the relations.
type limitConditional struct{ relations []string }

func (e *limitConditional) Error() string {
	return errLimitCondition.Error() + " (" + strings.Join(e.relations, ", ") + ")"
}

func (e *limitConditional) Unwrap() error { return errLimitCondition }

// settledByAssumptions reports that declined, of a calculation without the assumptions, names a condition that they decide.
func settledByAssumptions(declined error) bool {
	var needs *limitConditional
	if !anyAssumptionInForce() || !errors.As(declined, &needs) {
		return false
	}
	return slices.ContainsFunc(needs.relations, func(relation string) bool {
		holds, fails := assumptionsDecide(relation)
		return holds || fails
	})
}

// limitRelation is a comparison of two expressions.
type limitRelation struct{ left, op, right string }

func (r limitRelation) text() string { return r.left + " " + r.op + " " + r.right }

// about reports that r and q compare the same expressions.
func (r limitRelation) about(q limitRelation) bool { return r.left == q.left && r.right == q.right }

func (r limitRelation) with(op string) limitRelation { return limitRelation{r.left, op, r.right} }

// LimitCases gives add the cases of the limit that LimitString declined with the error declined, one after another. complete reports
// that they cover all real values of the symbols that the assumptions in force admit. A case whose limit is not found is left out. It
// stops at until, unless that is zero: the cases found by then stand, and complete is false. Without a condition in declined there are none.
func LimitCases(expr, variable, pointExpr, dir string, declined error, until time.Time, add func(LimitCase)) (complete bool) {
	s := &limitSplitter{given: assumptionsSnapshot(), until: until, add: add, limit: func() (string, error) {
		return LimitString(expr, variable, pointExpr, dir)
	}}
	complete = s.split(nil, declined)
	if !s.stopped() { // after that the registry may be in use for something else
		s.given.restore()
	}
	return complete && !s.stopped()
}

type limitSplitter struct {
	given assumptionState
	until time.Time
	limit func() (string, error)
	add   func(LimitCase)
	found int
}

func (s *limitSplitter) stopped() bool { return !s.until.IsZero() && !time.Now().Before(s.until) }

// split takes the limit under known together with each sign that the first relation of declined leaves open.
func (s *limitSplitter) split(known []limitRelation, declined error) (complete bool) {
	var needs *limitConditional
	if !errors.As(declined, &needs) || len(known) >= limitCasesDepth {
		return false
	}
	var relation limitRelation
	for _, text := range needs.relations {
		sides, ops := splitComparisons(text)
		if len(ops) != 1 {
			return false
		}
		relation = limitRelation{strings.TrimSpace(sides[0]), ops[0], strings.TrimSpace(sides[1])}
		settled := slices.IndexFunc(known, relation.about)
		if settled < 0 {
			break
		}
		switch known[settled].op {
		case "!=":
			return s.each(known, relation, ">", "<")
		case "=":
			return s.factors(known, settled)
		}
		relation = limitRelation{}
	}
	switch relation.op {
	case "":
		return false // its sign did not help
	case "!=":
		return s.each(known, relation, "!=", "=")
	}
	return s.each(known, relation, ">", "<", "=")
}

// each takes the limit under known with each of the signs.
func (s *limitSplitter) each(known []limitRelation, relation limitRelation, signs ...string) (complete bool) {
	complete = true
	for _, op := range signs {
		if s.stopped() || s.found >= limitCasesMost {
			return false
		}
		complete = s.under(known, relation.with(op)) && complete
	}
	return complete
}

// factors takes the equation known[at], u = v, apart: it gives no symbol a value, as a*b = 0 and a^2 = 1 do not, but u - v is 0 where one of
// its factors is.
func (s *limitSplitter) factors(known []limitRelation, at int) (complete bool) {
	equation := known[at]
	rest := slices.Delete(slices.Clone(known), at, at+1)
	parts := factorsAsEquations(equation)
	if len(parts) == 0 || len(parts) == 1 && parts[0] == equation {
		return false
	}
	complete = true
	for _, part := range parts {
		complete = s.each(rest, part, "=") && complete
	}
	return complete
}

// factorsAsEquations are the equations f = 0 for the factors f of u - v, or nil when u - v has no factors.
func factorsAsEquations(equation limitRelation) (out []limitRelation) {
	factored, err := FactorExprString("(" + equation.left + ") - (" + equation.right + ")")
	if err != nil {
		return nil
	}
	for _, f := range factored.Factors {
		if f.Multiplicity < 0 {
			continue // a denominator
		}
		e, err := parseStandaloneExpr(f.Factor)
		if err != nil {
			return nil
		}
		v := newDfEnv()
		text := ""
		if _, ok := dfTry(func() { text = v.relation(v.fromAST(e), dfNil) }); !ok {
			return nil
		}
		left, right, ok := strings.Cut(text, " = ")
		if !ok {
			return nil
		}
		out = append(out, limitRelation{left, "=", right})
	}
	return out
}

// under is the limit under known and relation, or the cases of it.
func (s *limitSplitter) under(known []limitRelation, relation limitRelation) (complete bool) {
	// u > v takes the place of u != v.
	conditions := slices.DeleteFunc(slices.Clone(known), relation.about)
	conditions = append(conditions, relation)
	texts := make([]string, len(conditions))
	s.given.restore()
	for i, r := range conditions {
		texts[i] = r.text()
		if _, err := AssumeStatement(texts[i]); errors.Is(err, errAssumptionConflict) {
			return true // there is no such case
		} else if err != nil {
			return false
		}
	}
	result, err := s.limit()
	if s.stopped() {
		return false
	}
	if err == nil {
		s.found++
		s.add(LimitCase{strings.Join(texts, " and "), result})
		return true
	}
	return s.split(conditions, err)
}
