package polynomial

import (
	"math/big"
	"sort"
	"strings"
)

func normalizeParallelLogArgForDisplay(arg *PolyMV) *PolyMV {
	if arg == nil || arg.IsZero() || arg.IsOne() || arg.Var == "" {
		return arg
	}
	// If the coefficient of a "dominant" monomial is negative, flip the overall sign:
	// log(-u) -> log(u) (+ constant). We pick dominance by the largest variable name
	// appearing in a monomial (then tie-break by total degree).
	dp := polyMVToDense(arg)
	if dp == nil {
		return arg
	}

	dominantKey := ""
	dominantMaxVar := ""
	dominantDeg := -1
	for k := range dp {
		exp := decodeMonomial(k)
		maxVar := ""
		sum := 0
		for v, e := range exp {
			sum += e
			if v > maxVar {
				maxVar = v
			}
		}
		if dominantKey == "" ||
			maxVar > dominantMaxVar ||
			(maxVar == dominantMaxVar && sum > dominantDeg) ||
			(maxVar == dominantMaxVar && sum == dominantDeg && k > dominantKey) {
			dominantKey = k
			dominantMaxVar = maxVar
			dominantDeg = sum
		}
	}
	if dominantKey != "" {
		if c := dp[dominantKey]; c != nil && c.Sign() < 0 {
			return arg.Neg()
		}
	}
	return arg
}

func normalizeParallelLogTerms(logs []parallelLogTerm) []parallelLogTerm {
	type acc struct {
		coeff *RationalFunc
		arg   *PolyMV
	}

	add := func(m map[string]*acc, coeff *RationalFunc, arg *PolyMV) {
		arg = normalizeParallelLogArgForDisplay(arg)
		if coeff == nil || coeff.IsZero() || arg == nil || arg.IsZero() || arg.IsOne() {
			return
		}
		key := arg.String()
		if existing, ok := m[key]; ok {
			existing.coeff = existing.coeff.Add(coeff).Simplify()
			return
		}
		m[key] = &acc{coeff: coeff.Simplify(), arg: arg}
	}

	isConstant := func(p *PolyMV) bool {
		if p == nil {
			return true
		}
		return len(collectPolyVariables(p)) == 0
	}

	// Split out monomial content from log arguments:
	// log(m * rest) = Σ e_v log(v) + log(rest) (dropping log(constant) terms).
	accum := make(map[string]*acc)
	for _, term := range logs {
		if term.Arg == nil || term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		dp := polyMVToDense(term.Arg)
		if len(dp) == 0 {
			add(accum, term.Coeff, term.Arg)
			continue
		}

		varKeys := make(map[string]struct{})
		for monKey := range dp {
			exp := decodeMonomial(monKey)
			for v := range exp {
				varKeys[v] = struct{}{}
			}
		}
		if len(varKeys) == 0 {
			// Pure constant: D(log(const)) = 0
			continue
		}

		minExp := make(map[string]int, len(varKeys))
		first := true
		for monKey := range dp {
			exp := decodeMonomial(monKey)
			if first {
				for v := range varKeys {
					minExp[v] = exp[v]
				}
				first = false
				continue
			}
			for v := range varKeys {
				if exp[v] < minExp[v] {
					minExp[v] = exp[v]
				}
			}
		}

		monoFactor := polyOne
		hasFactor := false
		for v, e := range minExp {
			if e <= 0 {
				continue
			}
			hasFactor = true
			monoFactor = monoFactor.Mul(polyMVPow(NewPolyVar(v), e))

			ce := parallelCoeffMulRat(term.Coeff, big.NewRat(int64(e), 1))
			add(accum, ce, NewPolyVar(v))
		}

		if !hasFactor || monoFactor.IsOne() {
			add(accum, term.Coeff, term.Arg)
			continue
		}

		rest, err := PolyMVExactDiv(term.Arg, monoFactor)
		if err != nil || rest == nil || rest.IsZero() || rest.IsOne() || isConstant(rest) {
			continue
		}
		add(accum, term.Coeff, rest)
	}

	out := make([]parallelLogTerm, 0, len(accum))
	for _, a := range accum {
		if a == nil || a.coeff == nil || a.coeff.IsZero() || a.arg == nil || a.arg.IsZero() || a.arg.IsOne() {
			continue
		}
		out = append(out, parallelLogTerm{Coeff: a.coeff, Arg: a.arg})
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].Arg.String() < out[j].Arg.String()
	})
	return out
}

func joinParallelAnsatz(polyPart string, logs []parallelLogTerm) string {
	res := strings.TrimSpace(polyPart)
	add := func(body string) {
		body = strings.TrimSpace(body)
		if body == "" || body == "0" {
			return
		}
		if res == "" || res == "0" {
			res = body
			return
		}
		res += " + " + body
	}

	for _, term := range normalizeParallelLogTerms(logs) {
		if term.Arg == nil || term.Coeff == nil || term.Coeff.IsZero() {
			continue
		}
		arg := term.Arg.String()
		body := ""
		if parallelCoeffEqualsRat(term.Coeff, big.NewRat(1, 1)) {
			body = "log(" + arg + ")"
		} else if parallelCoeffEqualsRat(term.Coeff, big.NewRat(-1, 1)) {
			body = "(-1)*log(" + arg + ")"
		} else {
			body = "(" + term.Coeff.String() + ")*log(" + arg + ")"
		}
		add(body)
	}
	if res == "" {
		return "0"
	}
	return res
}
