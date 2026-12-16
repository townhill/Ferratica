package cmd

import (
	"strings"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-3p5a: the classification must be reachable through the REPL dispatch.
func TestAlgebraicIntegralClassificationThroughREPL(t *testing.T) {
	cases := []struct{ input, want string }{
		{"algebraic_integral_classification(1/sqrt(x^3+x+1), x)", "genus 1; elliptic integral of the first kind"},
		{"algebraic_integral_classification(x/sqrt(x^3+x+1), x)", "of the second kind"},
		{"algebraic_integral_classification(1/((x-1)*sqrt(x^3+x+1)), x)", "of the third kind"},
		{"algebraic_integral_classification(1/sqrt(x^5+x+1), x)", "genus 2; hyperelliptic Abelian integral of the first kind"},
	}
	for _, c := range cases {
		out, handled, err := executeStandaloneCommandRepl(c.input, polynomial.OutputSyntaxText)
		if err != nil {
			t.Fatalf("%s: %v", c.input, err)
		}
		if !handled {
			t.Fatalf("%s: not handled by the REPL dispatch", c.input)
		}
		if !strings.Contains(out, c.want) {
			t.Fatalf("%s\n got: %s\nwant substring: %s", c.input, out, c.want)
		}
	}
}
