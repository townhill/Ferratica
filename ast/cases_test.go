package ast

import (
	"math/big"
	"testing"
)

func number(n int64) Expr { return NewNumberLiteral(big.NewRat(n, 1)) }

func TestPiecewiseLaTeX(t *testing.T) {
	x, zero := NewVar("x"), number(0)
	less, chain := NewCall(LessHead, x, zero), NewConnective(AndHead, NewCall(LessHead, zero, x), NewCall(LessEqualHead, x, number(3)))
	f := NewPiecewise([]Case{{NewPower(x, number(2)), less}, {x, chain}, {Value: number(1)}})
	want := `\begin{cases} x^{2} & \text{if } x < 0 \\ x & \text{if } 0 < x \le 3 \\ 1 & \text{otherwise} \end{cases}`
	if got := FormatLaTeXNotation(f); got != want {
		t.Errorf("got  %s\nwant %s", got, want)
	}
	if got := FormatLaTeX(f); got != want {
		t.Errorf("FormatLaTeX: got  %s\nwant %s", got, want)
	}
	if got, want := FormatLaTeXNotation(NewPower(f, number(2))), `\left(`+want+`\right)^{2}`; got != want {
		t.Errorf("power: got  %s\nwant %s", got, want)
	}
	g := NewPiecewise([]Case{{x, NewConnective(AndHead, NewConnective(OrHead, less, NewCall(NotEqualHead, x, number(3))), NewCall(GreaterEqualHead, NewVar("y"), zero))}})
	want = `\begin{cases} x & \text{if } \left(x < 0 \text{ or } x \neq 3\right) \text{ and } y \ge 0 \end{cases}`
	if got := FormatLaTeXNotation(g); got != want {
		t.Errorf("got  %s\nwant %s", got, want)
	}
}

func TestNegateCondition(t *testing.T) {
	x, y := NewVar("x"), NewVar("y")
	c := NewConnective(OrHead, NewCall(LessHead, x, y), NewConnective(AndHead, NewCall(EqualHead, x, y), NewCall(GreaterEqualHead, y, x)))
	if got, want := Format(NegateCondition(c)), "x >= y and (x != y or y < x)"; got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	if got := Format(NegateCondition(NegateCondition(c))); got != Format(c) {
		t.Errorf("negated twice: %s, want %s", got, Format(c))
	}
}
