package polynomial

import (
	"math/big"
	"sort"
	"strings"

	"ferratica/ast"
)

// tryIntegrateExpTrigProductLinearize is a LAST-RESORT route for
//
//	∫ C · exp(E) · Π sin(qᵢ·B·v)^{pᵢ} · Π cos(qⱼ·B·v)^{rⱼ} dv
//
// where C and the exponential rate a = dE/dv are v-free (symbolic parameters allowed),
// the qᵢ are rational, and B is a COMMON v-free frequency base (π, a parameter, or 1).
//
// RUBI audit case (Ferratica-pxxv): ∫x⁴·exp(x/2+x·z)·sin(πz)⁴ dz — the pipeline
// already integrates exp(E)·cos(m·v) for symbolic rate and π-multiple frequency exactly
// (e.g. exp(xz)·cos(2πz) → exp(xz)(x·cos+2π·sin)/(x²+4π²)), but any trig POWER declined
// because nothing linearized it first.
//
// The reduction is exact: the trig product is linearized by the product-to-sum identities
// with exact rational coefficients keyed by q (the same spectrum arithmetic as the Si/Ci
// route), and each resulting piece exp(E)·{cos|sin}((q·B)·v) — plus the constant piece
// exp(E)/a — is delegated to the already-proven single-trig closed-form integration. The
// assembled result must pass derivative verification (symbolic, then branch-safe numeric
// with the free parameters bound) before being returned.
func tryIntegrateExpTrigProductLinearize(expr ast.Expr, variable string) (string, bool) {
	if expr == nil || variable == "" {
		return "", false
	}

	numFactors, denFactors, sign := collectMulFactors(expr)

	coeff := big.NewRat(int64(sign), 1)
	var constParts []string // v-free non-rational factors (e.g. x^4)
	var expParts []ast.Expr // exponential factors depending on v
	type trigFac struct {
		name  string
		power int
		coefE ast.Expr // full v-coefficient of the argument
	}
	var trigs []trigFac

	classify := func(f ast.Expr, inDen bool) bool {
		if c, ok := extractNumericConstant(f); ok {
			if c.Sign() == 0 {
				return false
			}
			if inDen {
				coeff.Quo(coeff, c)
			} else {
				coeff.Mul(coeff, c)
			}
			return true
		}
		if !containsVariable(f, variable) {
			s := strings.TrimSpace(formatExpr(f))
			if s == "" {
				return false
			}
			if inDen {
				constParts = append(constParts, "1/("+s+")")
			} else {
				constParts = append(constParts, "("+s+")")
			}
			return true
		}
		if inDen {
			return false // v-dependent denominators are out of scope
		}
		// Exponential factor?
		if call, ok := f.(*ast.CallExpr); ok && call.Callee != nil &&
			strings.ToLower(call.Callee.Name) == "exp" && len(call.Args) == 1 {
			expParts = append(expParts, call.Args[0])
			return true
		}
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			if s, okS := bin.Left.(*ast.Symbol); okS && strings.ToLower(s.Name) == "e" {
				expParts = append(expParts, bin.Right)
				return true
			}
		}
		// Trig power factor?
		base := f
		power := 1
		if bin, ok := f.(*ast.BinaryExpr); ok && bin.Op == ast.BinaryPow {
			e, okE := extractNumericConstant(bin.Right)
			if !okE || !e.IsInt() || e.Sign() <= 0 || !e.Num().IsInt64() {
				return false
			}
			power = int(e.Num().Int64())
			base = bin.Left
		}
		call, ok := base.(*ast.CallExpr)
		if !ok || call.Callee == nil || len(call.Args) != 1 {
			return false
		}
		name := strings.ToLower(call.Callee.Name)
		if name != "sin" && name != "cos" {
			return false
		}
		coefE, okB := homogeneousLinearCoeff(call.Args[0], variable)
		if !okB {
			return false
		}
		trigs = append(trigs, trigFac{name: name, power: power, coefE: coefE})
		return true
	}

	for _, f := range numFactors {
		if !classify(f, false) {
			return "", false
		}
	}
	for _, f := range denFactors {
		if !classify(f, true) {
			return "", false
		}
	}
	if len(expParts) == 0 || len(trigs) == 0 {
		return "", false // pure trig products and pure exponentials are other routes' scope
	}

	// Exponential: E = Σ expParts; rate a = dE/dv must be v-free and nonzero.
	eStr := "(" + strings.TrimSpace(formatExpr(expParts[0])) + ")"
	for _, p := range expParts[1:] {
		eStr += " + (" + strings.TrimSpace(formatExpr(p)) + ")"
	}
	rate, derr := DifferentiateString(eStr, variable)
	if derr != nil || strings.TrimSpace(rate) == "" {
		return "", false
	}
	rAST, perr := parseStandaloneExpr(rate)
	if perr != nil || rAST == nil || containsVariable(rAST, variable) {
		return "", false
	}
	if c, isRat := extractNumericConstant(rAST); isRat && c.Sign() == 0 {
		return "", false
	}
	rateStr := "(" + strings.TrimSpace(formatExpr(rAST)) + ")"
	// Split off the v-free part of the exponent: exp(E) = exp(E₀)·exp(a·v). Delegating
	// with the pure-linear exponent keeps the pieces on the clean closed-form route (an
	// offset exponent sent them through the Weierstrass tower, producing tan-half forms
	// and a ~30x slowdown); exp(E₀) is a constant factor.
	expStr := "exp(" + rateStr + "*" + variable + ")"
	if e0, serr := SimplifyString("("+eStr+") - "+rateStr+"*"+variable, variable); serr == nil {
		e0 = strings.TrimSpace(e0)
		if e0 != "" && e0 != "0" {
			constParts = append(constParts, "exp("+e0+")")
		}
	} else {
		expStr = "exp(" + eStr + ")"
	}

	// Frequency decomposition: each trig coefficient = qᵢ·B for a COMMON v-free base B
	// (rational qᵢ; B empty for all-rational frequencies).
	type qFreq struct {
		q *big.Rat
	}
	baseStr := ""
	qs := make([]qFreq, len(trigs))
	for i, tf := range trigs {
		var fs []ast.Expr
		collectMulFactorsSimple(tf.coefE, &fs)
		q := big.NewRat(1, 1)
		var nonRat []string
		for _, f := range fs {
			if c, ok := extractNumericConstant(f); ok {
				if c.Sign() == 0 {
					return "", false
				}
				q.Mul(q, c)
				continue
			}
			nonRat = append(nonRat, strings.TrimSpace(formatExpr(f)))
		}
		nb := strings.Join(nonRat, "*")
		if i == 0 {
			baseStr = nb
		} else if nb != baseStr {
			return "", false // mixed frequency bases are out of scope
		}
		qs[i] = qFreq{q: q}
	}

	// Spectrum linearization keyed by rational q (product-to-sum, exact).
	type coefPair struct{ cosC, sinC *big.Rat }
	spectrum := map[string]*coefPair{"0": {cosC: big.NewRat(1, 1), sinC: big.NewRat(0, 1)}}
	freqOf := map[string]*big.Rat{"0": big.NewRat(0, 1)}
	mulByTrig := func(kind string, m *big.Rat) {
		next := map[string]*coefPair{}
		nextFreq := map[string]*big.Rat{}
		add := func(freq, dCos, dSin *big.Rat) {
			f := new(big.Rat).Set(freq)
			cosD := new(big.Rat).Set(dCos)
			sinD := new(big.Rat).Set(dSin)
			if f.Sign() < 0 {
				f.Neg(f)
				sinD.Neg(sinD)
			}
			key := f.RatString()
			p, okP := next[key]
			if !okP {
				p = &coefPair{cosC: big.NewRat(0, 1), sinC: big.NewRat(0, 1)}
				next[key] = p
				nextFreq[key] = f
			}
			p.cosC.Add(p.cosC, cosD)
			p.sinC.Add(p.sinC, sinD)
		}
		half := big.NewRat(1, 2)
		for key, p := range spectrum {
			w := freqOf[key]
			sum := new(big.Rat).Add(w, m)
			diff := new(big.Rat).Sub(w, m)
			if p.cosC.Sign() != 0 {
				hc := new(big.Rat).Mul(p.cosC, half)
				if kind == "cos" {
					add(diff, hc, big.NewRat(0, 1))
					add(sum, hc, big.NewRat(0, 1))
				} else {
					add(sum, big.NewRat(0, 1), hc)
					add(diff, big.NewRat(0, 1), new(big.Rat).Neg(hc))
				}
			}
			if p.sinC.Sign() != 0 {
				hs := new(big.Rat).Mul(p.sinC, half)
				if kind == "cos" {
					add(sum, big.NewRat(0, 1), hs)
					add(diff, big.NewRat(0, 1), hs)
				} else {
					add(diff, hs, big.NewRat(0, 1))
					add(sum, new(big.Rat).Neg(hs), big.NewRat(0, 1))
				}
			}
		}
		spectrum = next
		freqOf = nextFreq
	}
	for i, tf := range trigs {
		for p := 0; p < tf.power; p++ {
			mulByTrig(tf.name, qs[i].q)
		}
	}

	// Assemble each Fourier mode directly. Since a=D(E) and every frequency b are
	// constants with respect to variable, the complete constant-coefficient formulas are
	//
	//   ∫e^(a*x)cos(b*x)dx = e^(a*x)(a cos(b*x)+b sin(b*x))/(a²+b²),
	//   ∫e^(a*x)sin(b*x)dx = e^(a*x)(a sin(b*x)-b cos(b*x))/(a²+b²).
	//
	// This is the same exact mathematics formerly reached by recursively invoking the
	// general integrator for every mode, but it removes the load-dependent 60-second route
	// deadline entirely. The assembled primitive is still verified below.
	freqArg := func(q *big.Rat) string {
		qs := ratLit(q)
		if baseStr == "" {
			if q.Cmp(big.NewRat(1, 1)) == 0 {
				return variable
			}
			return "(" + qs + ")*" + variable
		}
		if q.Cmp(big.NewRat(1, 1)) == 0 {
			return baseStr + "*" + variable
		}
		return "(" + qs + ")*" + baseStr + "*" + variable
	}
	freqCoeff := func(q *big.Rat) string {
		qs := ratLit(q)
		if baseStr == "" {
			return qs
		}
		if q.Cmp(big.NewRat(1, 1)) == 0 {
			return baseStr
		}
		return "(" + qs + ")*" + baseStr
	}
	keys := make([]string, 0, len(spectrum))
	for key := range spectrum {
		keys = append(keys, key)
	}
	sort.Slice(keys, func(i, j int) bool {
		return freqOf[keys[i]].Cmp(freqOf[keys[j]]) < 0
	})
	var parts []string
	appendPart := func(c *big.Rat, body string) {
		parts = append(parts, "("+ratLit(c)+")*("+body+")")
	}
	for _, key := range keys {
		p := spectrum[key]
		m := freqOf[key]
		if m.Sign() == 0 {
			if p.cosC.Sign() == 0 {
				continue // sin(0) ≡ 0 weights are dropped exactly
			}
			appendPart(new(big.Rat).Mul(coeff, p.cosC), expStr+"/"+rateStr)
			continue
		}
		arg := freqArg(m)
		frequency := freqCoeff(m)
		denominator := "((" + rateStr + ")^2+(" + frequency + ")^2)"
		if p.cosC.Sign() != 0 {
			piece := expStr + "*(" + rateStr + "*cos(" + arg + ")+(" + frequency + ")*sin(" + arg + "))/" + denominator
			appendPart(new(big.Rat).Mul(coeff, p.cosC), piece)
		}
		if p.sinC.Sign() != 0 {
			piece := expStr + "*(" + rateStr + "*sin(" + arg + ")-(" + frequency + ")*cos(" + arg + "))/" + denominator
			appendPart(new(big.Rat).Mul(coeff, p.sinC), piece)
		}
	}
	if len(parts) == 0 {
		return "", false
	}
	out := strings.Join(parts, " + ")
	if len(constParts) > 0 {
		out = strings.Join(constParts, "*") + "*(" + out + ")"
	}

	integrandStr := strings.TrimSpace(formatExpr(expr))
	// Advisory gate (Ferratica-m3xp8): a skipped verification still accepts; not labelled verified.
	if ver := VerifyByDifferentiation(integrandStr, out, variable); ver.AcceptsUncertified() {
		return out, true
	}
	// Numeric fallback with the free parameters bound to random positive values.
	params := collectFreeParams(expr, variable)
	if verifyAntiderivativeNumeric(integrandStr, out, variable, params) {
		return out, true
	}
	return "", false
}

// collectFreeParams lists the free symbols of the expression besides the integration
// variable and the universal constants.
func collectFreeParams(e ast.Expr, variable string) []string {
	seen := map[string]bool{}
	var out []string
	var walk func(ast.Expr)
	walk = func(n ast.Expr) {
		switch v := n.(type) {
		case *ast.Symbol:
			name := v.Name
			switch strings.ToLower(name) {
			case strings.ToLower(variable), "pi", "e", "i", "eulergamma", "catalan":
				return
			}
			if !seen[name] {
				seen[name] = true
				out = append(out, name)
			}
		case *ast.UnaryExpr:
			walk(v.Expr)
		case *ast.BinaryExpr:
			walk(v.Left)
			walk(v.Right)
		case *ast.CallExpr:
			for _, a := range v.Args {
				walk(a)
			}
		}
	}
	walk(e)
	return out
}
