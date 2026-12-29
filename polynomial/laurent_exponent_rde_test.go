package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Gap 30: ∫ f*exp(w), w a Laurent polynomial in one exponential (laurent_exponent_rde.go).

func lxeWantProof(t *testing.T, expr string) *IntegrationOutcome {
	t.Helper()
	out := qxvo9Outcome(t, expr, nil)
	if out.Status != IntegrationStatusNonElementary || out.Semantics != IntegrationSemanticProvedNonElementary {
		t.Fatalf("%s: status %q semantics %q answer %q, want the proved verdict", expr, out.Status, out.Semantics, out.Formatted)
	}
	return out
}

func TestLaurentExponentIsProvedNonElementary(t *testing.T) {
	for _, expr := range []string{
		// the table of the prompt
		"exp(sin(x*y))", "exp(sin(x))", "exp(cos(x))", "exp(a*sin(x))", "exp(sin(x)^2)", "exp(sin(x))*sin(x)",
		"exp(sinh(x))", "exp(exp(x)-exp(-x))", "exp(2*exp(x)+exp(-x))", "exp(exp(2*x)+exp(x))", "exp(exp(x)+x^2)",
		// the family
		"exp(cosh(2*x)+sinh(x))", "exp(sin(x)+sin(2*x))", "exp(sin(pi*x))", "exp(sin(x+b))", "exp(sin(x^2))*x",
		"exp(exp(2*x))*exp(exp(x))", "exp(-exp(-2*x)-exp(-x))", "sin(sin(x))", "x*exp(cos(x))",
		// the whole coefficient of each power of t, and a_0 free
		"exp(sin(x))*(2+x*cos(x))", "exp(sin(x))+cos(x)", "exp(sin(x))+exp(2*sin(x))*cos(x)",
		// one-sided exponents next to the exceptional power r*u'+b_0 = 0
		"x*exp(exp(x)+x)", "exp(exp(x)+exp(2*x)+x)", "exp(exp(x)+x/2)",
	} {
		t.Run(expr, func(t *testing.T) {
			// The public verdict may come first from the exact core, with its own certificate of the same
			// Risch equation; the route runs only on what the core leaves undecided. Its own decision is
			// checked directly.
			lxeWantProof(t, expr)
			parsed, errs := parser.Parse(expr)
			if len(errs) > 0 {
				t.Fatal(expr, errs)
			}
			d, ok := decideLaurentExponent(parsed, "x", DefaultIntegrateOptions())
			if !ok || d.refuted == nil {
				t.Fatalf("the route did not refute the equation (decided %v)", ok)
			}
			reason := d.Reason()
			for _, needle := range []string{"Thm 5.1.2", "Thm 5.9.1", "Lemma 6.1.1", "Decided: no solution", "extended by i"} {
				if !strings.Contains(reason, needle) {
					t.Errorf("the reason lacks %q: %s", needle, reason)
				}
			}
			if hasParam := strings.ContainsAny(strings.NewReplacer("exp", "", "sinh", "", "cosh", "", "sin", "", "cos", "").Replace(expr), "aby"); hasParam && !strings.Contains(reason, "generic constants") {
				t.Errorf("the reason does not say that the symbols are generic: %s", reason)
			}
		})
	}
}

// The older proofs keep their own route.
func TestLaurentExponentLeavesOlderVerdicts(t *testing.T) {
	for _, expr := range []string{"exp(exp(x))", "exp(x+1/x)", "exp(x-1/x)/x"} {
		if c := lxeWantProof(t, expr).Certificate; c != nil && c.Method == laurentExponentRDEMethod {
			t.Errorf("%s: now proved by %s", expr, c.Method)
		}
	}
}

func TestLaurentExponentKeepsAnswers(t *testing.T) {
	for _, tc := range []struct{ expr, answer string }{
		{"exp(sin(x))*cos(x)", "exp(sin(x))"},
		{"exp(sin(x))*(1+x*cos(x))", "x*exp(sin(x))"},
		{"exp(exp(a*x))", "1/a*Ei(exp(a*x))"},
		{"exp(exp(i*x))", "1/i*Ei(exp(i*x))"},
		{"exp(tan(x))", "Ei("},
		{"exp(exp(x)+x)", "exp(exp(x))"},
		{"exp(exp(x))+exp(x)", "Ei("},
	} {
		out := qxvo9Outcome(t, tc.expr, nil)
		// The public printer drops the parentheses of a leading (x).
		if out.Status != IntegrationStatusSuccess || !strings.Contains(strings.ReplaceAll(out.Formatted, "(x)*", "x*"), tc.answer) {
			t.Errorf("%s: status %q answer %q, want %q", tc.expr, out.Status, out.Formatted, tc.answer)
		}
	}
}

// Outside the class, or not decided: never a verdict.
func TestLaurentExponentDeclines(t *testing.T) {
	for _, expr := range []string{
		"exp(sin(x)+sin(pi*x))",          // two incommensurable frequencies
		"exp(sin(a*x)+sin(b*x))",         //
		"exp(sin(x))*exp(2*x)",           // i and 1 are incommensurable
		"exp(sin(x))/(2+cos(x))",         // a denominator in theta
		"exp(sin(x))/(1+exp(sin(x)))",    // a denominator in t
		"exp(exp(x)+a*x)",                // elementary for a = 1, 2, 3, ...
		"exp(sin(x))*exp(2)",             // a constant about which nothing is decided
		"exp(sqrt(2)*sin(x))",            // not in Q(params)
		"exp(sin(x)+exp(sin(x)))",        // a third level
		"exp(sin(x))+exp(cos(x))",        // two outer exponentials, not commensurable
		"exp(sin(x))*sqrt(x)",            //
		"exp(sin(0*x))", "exp(x)", "x^2", // no exponential of an exponential
	} {
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(expr, errs)
		}
		if d, ok := decideLaurentExponent(parsed, "x", DefaultIntegrateOptions()); ok {
			t.Errorf("%s: decided, refuted = %v", expr, d.refuted != nil)
		}
	}
	// A nested request reads only its declared parameters as generic.
	parsed, _ := parser.Parse("exp(a*sin(x))")
	opts := DefaultIntegrateOptions()
	opts.nestedWork = true
	if _, ok := decideLaurentExponent(parsed, "x", opts); ok {
		t.Error("an undeclared symbol of a nested request was read as a generic constant")
	}
	opts.Params = []string{"a"}
	if _, ok := decideLaurentExponent(parsed, "x", opts); !ok {
		t.Error("a declared parameter of a nested request was not read")
	}
}

// The test that catches a wrong proof: D(v*exp(w)) for random v and w is integrated and never called
// non-elementary.
func TestLaurentExponentRandomDerivatives(t *testing.T) {
	rng := rand.New(rand.NewSource(30))
	pick := func(xs ...string) string { return xs[rng.Intn(len(xs))] }
	coefficient := func() string { return pick("1", "2", "-1", "1/2", "-3", "a") }
	xCoefficient := func() string { return pick("1", "x", "x^2", "x+1", "-2", "1/x", "a*x") }
	families := []func(k int) string{
		func(k int) string { return fmt.Sprintf("exp(%d*x)", k*(1-2*rng.Intn(2))) },
		func(k int) string { return fmt.Sprintf("%s(%d*x)", pick("sin", "cos"), k) },
		func(k int) string { return fmt.Sprintf("%s(%d*x)", pick("sinh", "cosh"), k) },
		func(k int) string { return fmt.Sprintf("%s(%d*b*x)", pick("sin", "cos"), k) },
	}
	bySemantics := map[string]int{}
	for trial := 0; trial < 80; trial++ {
		atom := families[trial%len(families)]
		w := "(" + coefficient() + ")*" + atom(1+rng.Intn(2))
		if rng.Intn(2) == 0 {
			w += "+(" + coefficient() + ")*" + atom(1+rng.Intn(2))
		}
		if rng.Intn(3) == 0 {
			w += "+" + pick("x", "x^2", "-2*x")
		}
		v := "(" + xCoefficient() + ")"
		if rng.Intn(2) == 0 {
			v += "*" + atom(1+rng.Intn(2))
		}
		if rng.Intn(2) == 0 {
			v += "+(" + xCoefficient() + ")*" + atom(1+rng.Intn(2))
		}
		dv, err1 := DifferentiateString(v, "x")
		dw, err2 := DifferentiateString(w, "x")
		if err1 != nil || err2 != nil {
			t.Fatal(v, w, err1, err2)
		}
		if strings.TrimSpace(dw) == "0" {
			continue
		}
		f := fmt.Sprintf("((%s)+(%s)*(%s))*exp(%s)", dv, dw, v, w)
		if rng.Intn(2) == 0 {
			f = fmt.Sprintf("(%s)*exp(%s)+(%s)*(%s)*exp(%s)", dv, w, dw, v, w)
		}
		// The limit turns a search that never ends into a failure; every trial takes a few seconds at most.
		out, err := IntegrateExpr(f, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true,
			DisplayMode: AlgebraicLogDisplayExplicit, TimeLimit: 2 * time.Minute})
		if err != nil {
			t.Errorf("not integrated: %s = D((%s)*exp(%s)): %v", f, v, w, err)
			continue
		}
		if out.Status == IntegrationStatusNonElementary || outcomeProvesNonElementary(out) {
			t.Errorf("WRONG PROOF: %s is D((%s)*exp(%s)); reason %v", f, v, w, out.Certificate)
			continue
		}
		if out.Status != IntegrationStatusSuccess {
			t.Errorf("not integrated: %s = D((%s)*exp(%s)), status %q", f, v, w, out.Status)
			continue
		}
		method := "?"
		if out.Certificate != nil {
			method = out.Certificate.Method
		}
		bySemantics[method+" "+string(out.Semantics)]++
	}
	t.Logf("answers by route: %v", bySemantics)
}

// The recurrence against an independent oracle: the equation Dv + (Dw)*v = f with constant
// coefficients of theta = exp(x) in w (and c*x) and coefficients of degree <= 1 in x in f is a linear
// system for the coefficients of v in a window much larger than the bounds, solved over Q.
func TestLaurentExponentRecurrenceAgainstLinearAlgebra(t *testing.T) {
	const span, xDegree = 9, 3
	rng := rand.New(rand.NewSource(1430))
	type poly map[[2]int]int64 // (power of theta, power of x)
	text := func(p poly) string {
		var parts []string
		for k, c := range p {
			parts = append(parts, fmt.Sprintf("(%d)*x^%d*exp((%d)*x)", c, k[1], k[0]))
		}
		if len(parts) == 0 {
			return "0"
		}
		return strings.Join(parts, "+")
	}
	// apply is D + Dw, w = Σ h_d θ^d + c*x.
	apply := func(v, h poly, c int64) poly {
		out := poly{}
		add := func(j, e int, k int64) {
			if out[[2]int{j, e}] += k; out[[2]int{j, e}] == 0 {
				delete(out, [2]int{j, e})
			}
		}
		for k, a := range v {
			j, e := k[0], k[1]
			if e > 0 {
				add(j, e-1, a*int64(e))
			}
			add(j, e, a*(int64(j)+c))
			for d, b := range h {
				add(j+d[0], e, a*b*int64(d[0]))
			}
		}
		return out
	}
	solvable := func(f, h poly, c int64) bool {
		rows := map[[2]int]map[int]*big.Rat{}
		col := 0
		put := func(p poly) {
			for k, a := range p {
				if rows[k] == nil {
					rows[k] = map[int]*big.Rat{}
				}
				rows[k][col] = big.NewRat(a, 1)
			}
			col++
		}
		for j := -span; j <= span; j++ {
			for e := 0; e <= xDegree; e++ {
				put(apply(poly{{j, e}: 1}, h, c))
			}
		}
		last := col
		put(f)
		var matrix []map[int]*big.Rat
		for _, r := range rows {
			matrix = append(matrix, r)
		}
		for c := 0; c < last; c++ {
			at := -1
			for i, r := range matrix {
				if r[c] != nil {
					at = i
					break
				}
			}
			if at < 0 {
				continue
			}
			pivot := matrix[at]
			matrix = append(matrix[:at], matrix[at+1:]...)
			for _, r := range matrix {
				if r[c] == nil {
					continue
				}
				q := new(big.Rat).Quo(r[c], pivot[c])
				for k, a := range pivot {
					s := new(big.Rat).Mul(q, a)
					if r[k] != nil {
						s.Sub(r[k], s)
					} else {
						s.Neg(s)
					}
					if s.Sign() == 0 {
						delete(r, k)
					} else {
						r[k] = s
					}
				}
			}
		}
		for _, r := range matrix {
			if r[last] != nil {
				return false // 0 = nonzero
			}
		}
		return true
	}
	counts := map[bool]int{}
	for trial := 0; trial < 240; trial++ {
		random := func(n, powers, degree int) poly {
			p := poly{}
			for k := 0; k < n; k++ {
				p[[2]int{rng.Intn(2*powers+1) - powers, rng.Intn(degree + 1)}] = int64(1 + rng.Intn(3))
			}
			return p
		}
		h := random(1+rng.Intn(2), 2, 0)
		delete(h, [2]int{0, 0})
		if len(h) == 0 {
			continue
		}
		c := int64(rng.Intn(5) - 2)
		f := random(1+rng.Intn(3), 2, 1)
		if trial%2 == 0 {
			f = apply(random(1+rng.Intn(3), 2, 1), h, c)
		}
		if len(f) == 0 {
			continue
		}
		want := solvable(f, h, c)
		if trial%2 == 0 && !want {
			t.Fatal("the oracle misses a solution")
		}
		expr := fmt.Sprintf("(%s)*exp(%s+(%d)*x)", text(f), text(h), c)
		parsed, errs := parser.Parse(expr)
		if len(errs) > 0 {
			t.Fatal(expr, errs)
		}
		decision, ok := decideLaurentExponent(parsed, "x", DefaultIntegrateOptions())
		if !ok {
			t.Fatalf("not decided: %s", expr)
		}
		if got := decision.refuted == nil; got != want {
			t.Fatalf("%s: solvable = %v, the linear system says %v", expr, got, want)
		}
		counts[want]++
	}
	t.Logf("solvable %d, not solvable %d", counts[true], counts[false])
	if counts[true] < 40 || counts[false] < 40 {
		t.Fatalf("the sample is one-sided: %v", counts)
	}
}
