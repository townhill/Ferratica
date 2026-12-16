package polynomial

// Folding a multiplicative factor into a rendered root-sum answer (Ferratica-uzrxh).
//
// A route that integrates an IMAGE of its integrand and pushes the answer back (the parameter
// affine descent, integrate_parameter_affine_descent.go, with its chain-rule factor lambda and
// its radical units; the same-index radical merge, integrate_same_index_radical_merge.go, with
// its root-of-unity unit zeta) ends with factor * (R + Σ_1 + ... + Σ_k): a plain part R and
// rendered Rothstein-Trager blocks Σ_{z: P(z) = 0} c(z)*log(v(x, z)). The rendered evaluator
// (verifyRenderedRootSumNumeric) reads that template, but the only rendered root-sum shape EVERY
// reader understands is the top-level sum of a plain part and blocks: the complex-AD verifier of
// rootsum_complex_derivative_test.go replaces each block by 0 in the remainder and adds the
// blocks' own derivatives, so a factor around a block is silently dropped there, and a correct
// answer was reported wrong (TestParametricQuadraticPowerIntegrals, m = 4). The factor is a
// constant of the derivation (it never mentions x), so
//
//	factor * (R + Σ_{z} c(z)*log(v))  =  factor*R + Σ_{z} (factor*c(z))*log(v)
//
// identically, and the rewrite below is exact text surgery on the blocks' own source
// (numericRootSumBlock.coeffSrc, condSrc, argSrc).

import "strings"

// distributeFactorOverRootSums rewrites factorText*(answer) with the factor folded into the plain
// part and into every block's coefficient. It requires each block to be a top-level additive term
// of answer (the shape the exact core prints); any other placement, or an unparsable result,
// declines with false.
func distributeFactorOverRootSums(factorText, answer string) (string, bool) {
	rest, blocks, err := extractNumericRootSums(answer)
	if err != nil || len(blocks) == 0 {
		return "", false
	}
	terms := splitTopLevelAdditiveTerms(rest)
	var plain []string
	signs := make([]int, 0, len(blocks))
	for _, term := range terms {
		text := strings.TrimSpace(term.text)
		if strings.Contains(text, "%s") {
			if text != "%s" {
				return "", false
			}
			signs = append(signs, term.sign)
			continue
		}
		if text == "" {
			continue
		}
		if term.sign < 0 {
			plain = append(plain, "-"+parenthesized(text))
		} else {
			plain = append(plain, parenthesized(text))
		}
	}
	if len(signs) != len(blocks) {
		return "", false
	}
	var out strings.Builder
	if len(plain) > 0 {
		out.WriteString("(" + factorText + ")*" + parenthesized(strings.Join(plain, " + ")))
	}
	for i, b := range blocks {
		if b.coeffSrc == "" || b.condSrc == "" || b.argSrc == "" {
			return "", false
		}
		f := "(" + factorText + ")"
		if signs[i] < 0 {
			f = "(-(" + factorText + "))"
		}
		if out.Len() > 0 {
			out.WriteString(" + ")
		}
		out.WriteString(rootSumMarker + b.zVar + ": " + b.condSrc + "} " + f + "*" + parenthesized(b.coeffSrc) + "*log(" + b.argSrc + ")")
	}
	candidate := out.String()
	if _, _, err := rsBuildEnvExpr(candidate); err != nil {
		return "", false
	}
	return candidate, true
}

// parenthesized wraps s in parentheses unless it already is one balanced parenthesized group.
func parenthesized(s string) string {
	s = strings.TrimSpace(s)
	if len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		single := true
		for i := 0; i < len(s); i++ {
			switch s[i] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 && i != len(s)-1 {
					single = false
				}
			}
		}
		if single && depth == 0 {
			return s
		}
	}
	return "(" + s + ")"
}

// additiveTerm is one top-level term of a sum, with its sign.
type additiveTerm struct {
	sign int
	text string
}

// splitTopLevelAdditiveTerms splits s at the '+' and '-' that sit outside every parenthesis and
// are binary (not the sign of a term's first factor, not following another operator).
func splitTopLevelAdditiveTerms(s string) []additiveTerm {
	var terms []additiveTerm
	depth := 0
	sign := 1
	start := 0
	flush := func(end int) {
		terms = append(terms, additiveTerm{sign: sign, text: s[start:end]})
	}
	prevSignificant := func(i int) byte {
		for j := i - 1; j >= 0; j-- {
			if s[j] != ' ' {
				return s[j]
			}
		}
		return 0
	}
	for i := 0; i < len(s); i++ {
		switch c := s[i]; c {
		case '(':
			depth++
		case ')':
			depth--
		case '+', '-':
			if depth != 0 {
				continue
			}
			prev := prevSignificant(i)
			if strings.TrimSpace(s[start:i]) == "" {
				// The sign of this term's first factor.
				if c == '-' {
					sign = -sign
				}
				start = i + 1
				continue
			}
			if prev == 0 || strings.IndexByte("(*/^+-", prev) >= 0 {
				continue // unary inside a product or power, or a doubled operator
			}
			flush(i)
			sign = 1
			if c == '-' {
				sign = -1
			}
			start = i + 1
		}
	}
	flush(len(s))
	return terms
}
