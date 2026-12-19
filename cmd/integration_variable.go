package cmd

import (
	"fmt"

	"ferratica/lexer"
	"ferratica/polynomial"
)

// validateIntegrationVariable returns an error that names the variable and says why it was rejected
// when name cannot be the variable of integration, and nil otherwise. It is the one check of the
// variable for `integrate expr var`, `integrate "int(expr, var)"` and the REPL's int(...).
//
// A variable is one identifier token of the engine's own lexer (lexer.Scanner: a letter, _ or $,
// then letters, digits, _ or $), with nothing around it, and is not one of the integrator's built-in
// constants (polynomial.IsBuiltinConstantName: e, i, I, pi, π). Before this check any second argument
// was accepted, so `integrate @- 1x` answered "Undecided" for every integrand, `integrate "pi^2" pi`
// answered (1/3)*pi^3 although pi is a constant everywhere else, and the int(expr, var) form, whose
// pattern took only ASCII names, integrated the whole text "int(x, 1x)" with respect to x.
//
// Function names (sin, exp, Ei, ...) and names starting with $ are accepted: integrated with
// respect to them, integrands such as exp*exp(exp) and $x*exp($x) give correct answers, and every
// name Ferratica Studio sends (^[A-Za-z][A-Za-z0-9_]*$ except e, i, I and pi) stays valid.
func validateIntegrationVariable(name string) error {
	scanner := lexer.NewScanner(name)
	tok := scanner.Next()
	if tok.Type != lexer.Ident || tok.Lexeme != name || scanner.Next().Type != lexer.EOF {
		return fmt.Errorf("invalid variable of integration %q: not a single identifier (a letter, _ or $, then letters, digits, _ or $)", name)
	}
	if constant, ok := polynomial.IsBuiltinConstantName(name); ok {
		return fmt.Errorf("invalid variable of integration %q: %s is %s, not a variable", name, name, constant)
	}
	return nil
}
