package polynomial

import (
	"strings"

	"ferratica/ast"
)

// The circular step of the cofactor integration by parts (Ferratica-481il).
//
// integral f*w = w*V - integral V*D(w), V = integral f. Where V is itself a primitive, the remainder is
// again "cofactor times primitive", and peeling w2 = V from it takes the step back: its cofactor is
// f2 = D(w), so V2 = w and the next remainder is integral w*D(V) = integral f*w, the integral being
// reduced. With D(w2) = c1*f and f2 = c2*D(w), c1 and c2 differential constants, V2 = c2*w + k and the
// next remainder is c1*c2*(integral f*w) + c1*k*V: nothing but the same integral and the known V.
//
// Bronstein's reduction has no such loop: it takes b in k with a = Db + (m+1)*c*Dt, so the degree in t
// strictly decreases (Thm 5.8.1 and (5.13), p.158). With V outside k the route leaves that theorem and
// nothing decreases. Only the depth limit stopped it, after trying every spelling of every V on every
// level: acsc(x)/(x*(1+x)^(3/2)) posed 138 different integrals 2,000 times in four minutes.
//
// Skipping the step is a decline of that candidate, never a verdict on the integral, and it happens only
// when both ratios are PROVED constant.

// primitiveIBPStep is one by-parts step whose remainder is being integrated: f*w was replaced by V*D(w).
type primitiveIBPStep struct {
	cofactor       string // f
	primitivePrime string // D(w)
	variable       string
}

// integratePrimitiveIBPRemainder integrates the remainder of the by-parts step (f, w) with the step on
// record, so that the nested request can recognize its inverse.
// Requests that share one route work run one after another, so the record is a stack of ancestors.
func (w *integrationRouteWork) integratePrimitiveIBPRemainder(remainder, cofactor, primitivePrime, variable string) (string, bool) {
	w.mu.Lock()
	w.primitiveIBPSteps = append(w.primitiveIBPSteps, primitiveIBPStep{cofactor: cofactor, primitivePrime: primitivePrime, variable: variable})
	w.mu.Unlock()
	defer func() {
		w.mu.Lock()
		w.primitiveIBPSteps = w.primitiveIBPSteps[:len(w.primitiveIBPSteps)-1]
		w.mu.Unlock()
	}()
	return integrateStringWithStructuralWork(remainder, variable, w)
}

// freshKeepingPrimitiveIBPSteps is the route work of a request that integrates the same integral as w's
// in another form: budgets, depths and refutations of its own, w's by-parts steps in progress, and w's
// algebraic-core and square-factor memos, which answer what a fresh run answers (shareAlgebraicCoreMemo,
// square_factor_reduced_memo.go). A nil w, or one with no step in progress, gives nil: a fresh request.
func (w *integrationRouteWork) freshKeepingPrimitiveIBPSteps() *integrationRouteWork {
	if w == nil {
		return nil
	}
	w.mu.Lock()
	steps := append([]primitiveIBPStep(nil), w.primitiveIBPSteps...)
	w.mu.Unlock()
	if len(steps) == 0 {
		return nil
	}
	return &integrationRouteWork{core: w.coreMemo(), squareFactor: w.squareFactorReducedMemo(), primitiveIBPSteps: steps}
}

// undoesPrimitiveIBPStep reports whether peeling primitive from cofactor*primitive is the inverse of a
// by-parts step in progress.
func (w *integrationRouteWork) undoesPrimitiveIBPStep(primitive ast.Expr, cofactor, variable string) bool {
	w.mu.Lock()
	steps := append([]primitiveIBPStep(nil), w.primitiveIBPSteps...)
	w.mu.Unlock()
	if len(steps) == 0 {
		return false
	}
	primitivePrime, ok := primitiveDerivativeForIBP(primitive, variable)
	if !ok {
		return false
	}
	for _, step := range steps {
		if step.variable != variable {
			continue
		}
		if _, ok := differentialConstantRatio(primitivePrime, step.cofactor, variable); !ok {
			continue
		}
		if _, ok := differentialConstantRatio(cofactor, step.primitivePrime, variable); ok {
			return true
		}
	}
	return false
}

// canonicalExprText is the printed form of the parsed text, so that two spellings of one expression
// (log(x-1) and log(x - 1)) compare equal. Text that does not parse is its own form.
func canonicalExprText(text string) string {
	text = strings.TrimSpace(text)
	if parsed, err := parseStandaloneExpr(text); err == nil && parsed != nil {
		return formatExpr(parsed)
	}
	return text
}
