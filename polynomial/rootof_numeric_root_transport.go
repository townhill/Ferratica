package polynomial

// Square roots of numbers in a RootOf answer, written in the integrand's own (Ferratica-10zte,
// Codex review of PR #444).
//
// The exact core integrates the NORMALIZED integrand, and normalization merges square roots of numbers
// sign-blind: sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y) arrives as sqrt(6)*RootOf(y^2-x,y). In the algebra that
// is right (Trager App. A.1), since sqrt(6) is either root of z^2 - 6. On principal branches, however,
// sqrt(-2)*sqrt(-3) = (i*sqrt(2))*(i*sqrt(3)) = -sqrt(6): the merge is off by
// exp(pi*i*K(ln(-2) + ln(-3))) = -1 (Corless-Jeffrey, The Unwinding Number, 1996, Theorem 5, p.31). The
// core's answer (2/3)*x*sqrt(6)*RootOf(y^2-x,y) is therefore an antiderivative of the merged integrand,
// and MINUS one of the integrand as written.
//
// The branch-safe read-back (verifyRootOfAnswerExactly) refuses to identify sqrt(6) with a product of
// sqrt(-2) and sqrt(-3), so that answer is declined. This file proposes the answer for the integrand as
// written. Each sqrt(q) of the answer, q a nonzero rational that is not a radicand of the integrand, is
// written in the integrand's own square roots of numbers q_1, ..., q_m when the square classes allow it:
// q = r^2 * prod_{j in S} q_j (Lang, Algebra, Ch. VI Sec 8, Theorems 8.1-8.2, pp.294-295, with m = 2).
// Two candidates come out, and the read-back keeps the first it certifies:
//
//  1. The substitution sqrt(q) -> |r| * prod_{j in S} sqrt(q_j). In the core's field sqrt(q) is a root s of
//     s^2 = q, and the integrand as written is the core's integrand at s = |r| * prod sqrt(q_j) (the merge
//     replaced sqrt(A)*sqrt(B) by sqrt(A*B)). The two roots of s^2 = q are exchanged by an automorphism of
//     the field that commutes with D, so the core's answer at that s is an antiderivative of the integrand
//     as written. This is the CLAUDE.md consequence of Corless-Jeffrey for merged radicals, and it does
//     not preserve the answer's value: for the example it gives (2/3)*x*sqrt(-2)*sqrt(-3)*RootOf(y^2-x,y).
//  2. The principal value of sqrt(q), for an answer whose sqrt(q) already meant the principal root. On
//     principal branches sqrt(q_j) = i^[q_j < 0] * sqrt(|q_j|), and square roots of positive numbers
//     multiply exactly. With k = #{j in S : q_j < 0}, where q < 0 exactly when k is odd,
//
//     sqrt(q) = (-1)^floor(k/2) * |r| * prod_{j in S} sqrt(q_j)
//
//     exactly. For k <= 1 the two candidates coincide.
//
// q^(n/2) for odd n is (sqrt q)^n in both (Theorem 5(c), p.31, whose correction exp(2*pi*i*n*K) is 1 for
// an integer n). Nothing else is rewritten. A candidate is accepted only when the branch-safe read-back
// certifies it, so this file decides nothing on its own.

import (
	"math/big"
	"strings"

	"ferratica/ast"
	"ferratica/parser"
)

// rootOfAnswerNumericRootCandidates returns the candidates of the file comment that differ from answer,
// the substitution first.
func rootOfAnswerNumericRootCandidates(answer string, integrand ast.Expr) []string {
	ignoreLog := func(*big.Rat) {}
	own := map[string]*big.Rat{}
	walkNumericConstants(integrand, ignoreLog, func(q *big.Rat, _ rootSpelling) { own[q.RatString()] = q })
	if len(own) == 0 {
		return nil
	}
	parsed, errs := parser.Parse(answer)
	if len(errs) > 0 || parsed == nil {
		return nil
	}
	foreign := map[string]*big.Rat{}
	walkNumericConstants(parsed, ignoreLog, func(q *big.Rat, _ rootSpelling) {
		if own[q.RatString()] == nil {
			foreign[q.RatString()] = q
		}
	})
	// The same cost guard as for the integrand's own constants (CLAUDE.md Sec 7): above it the answer
	// keeps its spelling and the read-back decides.
	if len(foreign) == 0 || len(own)+len(foreign) > maxRelatedConstants {
		return nil
	}
	var out []string
	seen := map[string]bool{strings.TrimSpace(answer): true}
	for _, principal := range []bool{false, true} {
		images := numericRootsInOwnRoots(own, foreign, principal)
		if len(images) == 0 {
			continue
		}
		candidate := strings.TrimSpace(formatExpr(substituteNumericConstants(cloneExprAST(parsed), nil, images)))
		if candidate != "" && !seen[candidate] {
			seen[candidate] = true
			out = append(out, candidate)
		}
	}
	return out
}

// numericRootsInOwnRoots maps each q of foreign whose square class is a product of classes of own to
// |r| * prod sqrt(q_j) over an independent subset of own, times (-1)^floor(k/2) when principal is set.
func numericRootsInOwnRoots(own, foreign map[string]*big.Rat, principal bool) map[string]ast.Expr {
	all := make(map[string]*big.Rat, len(own)+len(foreign))
	for key, q := range own {
		all[key] = q
	}
	for key, q := range foreign {
		all[key] = q
	}
	base := coprimePowerFreeBase(sortedConstants(all))
	var chosen []*big.Rat
	var columns [][]bool
	for _, q := range sortedConstants(own) {
		class := squareClass(q, base)
		if _, dependent := binaryCombination(columns, class); !dependent {
			chosen, columns = append(chosen, q), append(columns, class)
		}
	}
	images := map[string]ast.Expr{}
	for key, q := range foreign {
		subset, ok := binaryCombination(columns, squareClass(q, base))
		if !ok {
			continue
		}
		square := new(big.Rat).Set(q)
		negatives := 0
		var product ast.Expr
		for i, used := range subset {
			if !used {
				continue
			}
			square.Quo(square, chosen[i])
			if chosen[i].Sign() < 0 {
				negatives++
			}
			product = mulConstantFactor(product, ast.NewCall("sqrt", ast.NewNumberLiteral(chosen[i])))
		}
		// Equal classes, the sign bit included, make square a positive rational square.
		r, ok := rationalSquareRoot(square)
		if !ok {
			continue
		}
		if product == nil {
			images[key] = ast.NewNumberLiteral(r)
			continue
		}
		if principal && (negatives/2)%2 == 1 {
			r.Neg(r)
		}
		images[key] = addConstantTerm(nil, r, product)
	}
	return images
}
