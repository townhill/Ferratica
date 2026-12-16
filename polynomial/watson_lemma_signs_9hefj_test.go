package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-9hefj: WatsonLemmaString used to join the Maclaurin terms
// with " + " and then repair signs by text substitution ("+ (-" -> "- (").
// That flips only the FIRST sign inside the parentheses of a multi-term
// coefficient, so the z^-2 and z^-4 terms of
//
//	watson_lemma(exp(-(a+1)*x), x, 1, 0, z, 3)
//
// came out as -(a - 1)/z^2 and -(a^3 - 3*a^2 - 3*a - 1)/z^4 instead of
// -(a+1)/z^2 and -(a+1)^3/z^4.  The expansion is now built as an AST sum, so
// the negation of a multi-term coefficient is handled structurally.
//
// Ground truth: with f(x) = exp(-c*x) and the Laplace integral
//
//	int_0^inf f(t^alpha) t^beta exp(-z t) dt   (alpha = 1 here),
//
// the Watson expansion is  sum_n (-c)^n / n! * Gamma(alpha*n+beta+1) / z^(alpha*n+beta+1).

// watsonSignsEvalRat evaluates a parsed expression over Q at exact rational
// values of its free symbols.  Only +, -, *, /, integer powers and unary
// +/- are supported; anything else is an error, so a stray Gamma(...) or
// sqrt(pi) in an integer-argument case fails loudly rather than being skipped.
func watsonSignsEvalRat(e ast.Expr, env map[string]*big.Rat) (*big.Rat, error) {
	switch n := e.(type) {
	case *ast.NumberLiteral:
		return new(big.Rat).Set(n.Value), nil
	case *ast.Symbol:
		v, ok := env[n.Name]
		if !ok {
			return nil, fmt.Errorf("unbound symbol %q", n.Name)
		}
		return new(big.Rat).Set(v), nil
	case *ast.UnaryExpr:
		v, err := watsonSignsEvalRat(n.Expr, env)
		if err != nil {
			return nil, err
		}
		if n.Op == ast.UnaryMinus {
			return v.Neg(v), nil
		}
		return v, nil
	case *ast.BinaryExpr:
		l, err := watsonSignsEvalRat(n.Left, env)
		if err != nil {
			return nil, err
		}
		r, err := watsonSignsEvalRat(n.Right, env)
		if err != nil {
			return nil, err
		}
		switch n.Op {
		case ast.BinaryAdd:
			return l.Add(l, r), nil
		case ast.BinarySub:
			return l.Sub(l, r), nil
		case ast.BinaryMul:
			return l.Mul(l, r), nil
		case ast.BinaryDiv:
			if r.Sign() == 0 {
				return nil, fmt.Errorf("division by zero")
			}
			return l.Quo(l, r), nil
		case ast.BinaryPow:
			if !r.IsInt() || !r.Num().IsInt64() {
				return nil, fmt.Errorf("non-integer exponent %s", r.RatString())
			}
			k := r.Num().Int64()
			neg := k < 0
			if neg {
				k = -k
			}
			out := big.NewRat(1, 1)
			for i := int64(0); i < k; i++ {
				out.Mul(out, l)
			}
			if neg {
				if out.Sign() == 0 {
					return nil, fmt.Errorf("zero to a negative power")
				}
				out.Inv(out)
			}
			return out, nil
		}
	}
	return nil, fmt.Errorf("unsupported node %T (%s)", e, ast.Format(e))
}

// watsonSignsExpansion returns the expansion line of a WatsonLemmaString
// result (everything before the "remainder = O(...)" line).
func watsonSignsExpansion(t *testing.T, got string) (string, string) {
	t.Helper()
	parts := strings.SplitN(got, "\nremainder = ", 2)
	if len(parts) != 2 {
		t.Fatalf("expected an expansion line and a remainder line, got %q", got)
	}
	return strings.TrimSpace(parts[0]), strings.TrimSpace(parts[1])
}

func watsonSignsInt(n int64) *big.Rat { return big.NewRat(n, 1) }

// watsonSignsFactorial returns n! as a rational.
func watsonSignsFactorial(n int) *big.Rat {
	out := big.NewRat(1, 1)
	for i := 2; i <= n; i++ {
		out.Mul(out, big.NewRat(int64(i), 1))
	}
	return out
}

// watsonSignsExpected computes sum_{n<=order} (-c)^n/n! * Gamma(alpha n+beta+1)
// / z^(alpha n+beta+1) for integer alpha >= 1, beta >= 0, where Gamma(m+1)=m!.
func watsonSignsExpected(c, z *big.Rat, alpha, beta, order int) *big.Rat {
	total := new(big.Rat)
	negC := new(big.Rat).Neg(c)
	for n := 0; n <= order; n++ {
		term := big.NewRat(1, 1)
		for i := 0; i < n; i++ {
			term.Mul(term, negC)
		}
		term.Quo(term, watsonSignsFactorial(n))
		m := alpha*n + beta // Gamma(m+1) = m!
		term.Mul(term, watsonSignsFactorial(m))
		for i := 0; i < m+1; i++ {
			term.Quo(term, z)
		}
		total.Add(total, term)
	}
	return total
}

func TestWatsonLemmaStringSigns_9hefj(t *testing.T) {
	type tc struct {
		name  string
		f     string
		alpha int
		beta  int
		order int
		// c is the exponent coefficient: f(x) = exp(-c*x), as a function of
		// the free symbols a and b.
		c func(a, b *big.Rat) *big.Rat
	}
	cases := []tc{
		{
			name: "multi-term negative coefficient a+1 (the reported bug)",
			f:    "exp(-(a+1)*x)", alpha: 1, beta: 0, order: 3,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, watsonSignsInt(1)) },
		},
		{
			name: "multi-term negative coefficient a+1 to higher order",
			f:    "exp(-(a+1)*x)", alpha: 1, beta: 0, order: 6,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, watsonSignsInt(1)) },
		},
		{
			name: "multi-term with a negative constant a-2",
			f:    "exp(-(a-2)*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, watsonSignsInt(2)) },
		},
		{
			name: "two parameters 2*a+b",
			f:    "exp(-(2*a+b)*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat {
				out := new(big.Rat).Mul(watsonSignsInt(2), a)
				return out.Add(out, b)
			},
		},
		{
			name: "three-term coefficient a^2-3*a+1",
			f:    "exp(-(a^2-3*a+1)*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat {
				out := new(big.Rat).Mul(a, a)
				out.Sub(out, new(big.Rat).Mul(watsonSignsInt(3), a))
				return out.Add(out, watsonSignsInt(1))
			},
		},
		{
			name: "single-term negative coefficient a",
			f:    "exp(-a*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Set(a) },
		},
		{
			name: "single-term negative coefficient -3 (numeric)",
			f:    "exp(-3*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat { return watsonSignsInt(3) },
		},
		{
			name: "positive exponent coefficient: exp((a+1)*x)",
			f:    "exp((a+1)*x)", alpha: 1, beta: 0, order: 4,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Neg(new(big.Rat).Add(a, watsonSignsInt(1))) },
		},
		{
			name: "t^b factor, b=1",
			f:    "exp(-(a+1)*x)", alpha: 1, beta: 1, order: 3,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, watsonSignsInt(1)) },
		},
		{
			name: "t^b factor, b=2 with multi-term coefficient",
			f:    "exp(-(2*a+b)*x)", alpha: 1, beta: 2, order: 3,
			c: func(a, b *big.Rat) *big.Rat {
				out := new(big.Rat).Mul(watsonSignsInt(2), a)
				return out.Add(out, b)
			},
		},
		{
			name: "t^b factor with a-2",
			f:    "exp(-(a-2)*x)", alpha: 1, beta: 3, order: 3,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, watsonSignsInt(2)) },
		},
		{
			name: "exponent alpha=2 (f(t^2)) with multi-term coefficient",
			f:    "exp(-(a+1)*x)", alpha: 2, beta: 0, order: 3,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Add(a, watsonSignsInt(1)) },
		},
		{
			name: "exponent alpha=2, b=1",
			f:    "exp(-(a-2)*x)", alpha: 2, beta: 1, order: 3,
			c: func(a, b *big.Rat) *big.Rat { return new(big.Rat).Sub(a, watsonSignsInt(2)) },
		},
	}

	// Several exact rational points (a, b, z); z avoids 0.  a and b are chosen
	// so that c = 0 and sign changes of the coefficient both occur.
	points := [][3]*big.Rat{
		{big.NewRat(3, 1), big.NewRat(5, 1), big.NewRat(2, 1)},
		{big.NewRat(-3, 1), big.NewRat(1, 1), big.NewRat(7, 1)},
		{big.NewRat(1, 2), big.NewRat(-7, 3), big.NewRat(5, 3)},
		{big.NewRat(-5, 7), big.NewRat(11, 4), big.NewRat(-3, 1)},
		{big.NewRat(2, 1), big.NewRat(-4, 1), big.NewRat(13, 2)},
		{big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(3, 2)},
	}

	for _, c := range cases {
		c := c
		t.Run(c.name, func(t *testing.T) {
			got, err := WatsonLemmaString(c.f, "x", fmt.Sprint(c.alpha), fmt.Sprint(c.beta), "z", fmt.Sprint(c.order))
			if err != nil {
				t.Fatalf("WatsonLemmaString(%s) error: %v", c.f, err)
			}
			expansion, remainder := watsonSignsExpansion(t, got)
			wantRem := fmt.Sprintf("O(1/((z)^(%d)))", c.alpha*(c.order+1)+c.beta+1)
			if remainder != wantRem {
				t.Errorf("remainder = %q, want %q", remainder, wantRem)
			}
			parsed, err := parseStandaloneExpr(expansion)
			if err != nil {
				t.Fatalf("expansion %q does not parse: %v", expansion, err)
			}
			for _, p := range points {
				env := map[string]*big.Rat{"a": p[0], "b": p[1], "z": p[2]}
				have, err := watsonSignsEvalRat(parsed, env)
				if err != nil {
					t.Fatalf("evaluating %q at a=%s b=%s z=%s: %v", expansion, p[0].RatString(), p[1].RatString(), p[2].RatString(), err)
				}
				want := watsonSignsExpected(c.c(p[0], p[1]), p[2], c.alpha, c.beta, c.order)
				if have.Cmp(want) != 0 {
					t.Errorf("expansion %q at a=%s b=%s z=%s = %s, want %s",
						expansion, p[0].RatString(), p[1].RatString(), p[2].RatString(), have.RatString(), want.RatString())
				}
			}
		})
	}
}

// The exact reported expansion, checked term by term: each of the four terms
// must equal (-(a+1))^n / z^(n+1) as a function of a and z.
func TestWatsonLemmaStringSignsTermByTerm_9hefj(t *testing.T) {
	got, err := WatsonLemmaString("exp(-(a+1)*x)", "x", "1", "0", "z", "3")
	if err != nil {
		t.Fatalf("WatsonLemmaString error: %v", err)
	}
	expansion, _ := watsonSignsExpansion(t, got)
	t.Logf("expansion = %s", expansion)
	// The old text repair turned -(a+1)/z^2 into -(a - 1)/z^2.
	for _, bad := range []string{"(a - 1)", "(a-1)"} {
		if strings.Contains(expansion, bad) {
			t.Errorf("expansion %q still contains the corrupted fragment %q", expansion, bad)
		}
	}
	// Compare against the exact closed form as polynomials in a over a fixed z
	// by evaluating at many integer a: a polynomial identity of degree <= 3
	// holds iff it holds at 5 distinct points, so 9 points are decisive.
	parsed, err := parseStandaloneExpr(expansion)
	if err != nil {
		t.Fatalf("expansion %q does not parse: %v", expansion, err)
	}
	z := big.NewRat(1, 1)
	for av := int64(-4); av <= 4; av++ {
		a := big.NewRat(av, 1)
		env := map[string]*big.Rat{"a": a, "z": z}
		have, err := watsonSignsEvalRat(parsed, env)
		if err != nil {
			t.Fatalf("evaluating at a=%d: %v", av, err)
		}
		// 1/z - (a+1)/z^2 + (a+1)^2/z^3 - (a+1)^3/z^4 at z=1.
		s := new(big.Rat).Add(a, big.NewRat(1, 1))
		want := big.NewRat(1, 1)
		want.Sub(want, s)
		want.Add(want, new(big.Rat).Mul(s, s))
		want.Sub(want, new(big.Rat).Mul(s, new(big.Rat).Mul(s, s)))
		if have.Cmp(want) != 0 {
			t.Errorf("a=%d: expansion = %s, want %s (expansion %q)", av, have.RatString(), want.RatString(), expansion)
		}
	}
}

// formatAsymptoticTermSum must equal the plain sum of its parsed terms for
// every sign shape a term can have: leading minus, negative numeric factor,
// multi-term numerators with leading negative or positive summand, a negated
// numerator, and a negative leading term.
func TestFormatAsymptoticTermSumSigns_9hefj(t *testing.T) {
	termLists := [][]string{
		{"1 / z", "(-a - 1)/z^2", "(a^2 + 2*a + 1)/z^3", "(-a^3 - 3*a^2 - 3*a - 1)/z^4"},
		{"(-a - 1)/z", "(2 - a)/z^2", "(-a + 2)/z^3"},
		{"-(a + 1)/z", "-(a - 2)/z^2", "-1/z^3"},
		{"(-1/2)*(a + 1)/z", "((-1/6)*a^3 - (1/2)*a^2 + a - 1/3)/z^2", "(-a)/z^3"},
		{"-(-a - 1)/z", "(1 - a - b)/z^2", "(-a*b - 1)/z^3"},
		{"(-2*a - b)/z^2"},
		{"-(2*a + b)/z^2", "(a - b)/z^3"},
		{"-1/z", "(a - 1)/z^2"},
		{"(2 - a)/z", "(-1/6)*a/z^2"},
		{"a - 1", "(-a - 1)"},
	}
	points := [][3]*big.Rat{
		{big.NewRat(3, 1), big.NewRat(5, 1), big.NewRat(2, 1)},
		{big.NewRat(-3, 1), big.NewRat(1, 1), big.NewRat(7, 1)},
		{big.NewRat(1, 2), big.NewRat(-7, 3), big.NewRat(5, 3)},
		{big.NewRat(-5, 7), big.NewRat(11, 4), big.NewRat(-3, 1)},
		{big.NewRat(2, 1), big.NewRat(-4, 1), big.NewRat(13, 2)},
	}
	for _, terms := range termLists {
		out, err := formatAsymptoticTermSum(terms)
		if err != nil {
			t.Fatalf("formatAsymptoticTermSum(%q) error: %v", terms, err)
		}
		rendered, err := parseStandaloneExpr(out)
		if err != nil {
			t.Fatalf("rendered %q (from %q) does not parse: %v", out, terms, err)
		}
		parsedTerms := make([]ast.Expr, len(terms))
		for i, text := range terms {
			if parsedTerms[i], err = parseStandaloneExpr(text); err != nil {
				t.Fatalf("term %q does not parse: %v", text, err)
			}
		}
		for _, p := range points {
			env := map[string]*big.Rat{"a": p[0], "b": p[1], "z": p[2]}
			have, err := watsonSignsEvalRat(rendered, env)
			if err != nil {
				t.Fatalf("evaluating %q: %v", out, err)
			}
			want := new(big.Rat)
			for i, pt := range parsedTerms {
				v, err := watsonSignsEvalRat(pt, env)
				if err != nil {
					t.Fatalf("evaluating term %q: %v", terms[i], err)
				}
				want.Add(want, v)
			}
			if have.Cmp(want) != 0 {
				t.Errorf("terms %q render as %q = %s at a=%s b=%s z=%s, want %s",
					terms, out, have.RatString(), p[0].RatString(), p[1].RatString(), p[2].RatString(), want.RatString())
			}
		}
	}
	if out, err := formatAsymptoticTermSum(nil); err != nil || out != "0" {
		t.Errorf("empty term list = (%q, %v), want (\"0\", nil)", out, err)
	}
}
