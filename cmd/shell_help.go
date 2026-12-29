package cmd

import (
	"fmt"
	"strings"
)

// languageHelp is "help language".
const languageHelp = `The language of the shell

  a := 5                    a name for a value
  f(x) := x^2 + 1           a function; f(3), diff(f(x), x), solve(f(x) = 5, x)
  %                         the last result
  definitions()             what is defined
  clear(a), clear()         forget a; forget everything
  load("FILE")              run a file; from the command line: ferratica run FILE

  [10, 20, 30][2]           an entry of a list; positions count from 1
  table(k^2, k, 1, 5)       map(f, [1,2,3])   select(isprime, [1,2,3])   length(v)
                            listsum(v)   listproduct(v)

  if(x > 0, 1, 2)           a value by cases; only the chosen case is evaluated
  fact(n) := if(n <= 0, 1, n*fact(n-1))

  for k from 1 to 10 do ... end             also "by 2", and "for k in [1,2,5] do"
  while a > 1 do ... end
  if a > 1 then ... elif a = 1 then ... else ... end
  g(a, b) := do local t; t := a*b; t + 1 end

  Statements are separated by a new line or by ";". A block goes on over several lines until its "end", and its value is that of its
  last statement. # starts a comment.

When the right side is evaluated
  At once, for a name and for a function: after b := 2, f(x) := b*x is 2*x, and stays so when b changes. Two things wait for the call:
  the cases of an if whose condition depends on a parameter, and a body in do ... end.

Names
  The parameter of a function, a local name and the variable of int, sum, product, limit, table and for hide a definition with the same
  name: after x := 3, int(x^2, x) is still x^3/3. A value never gets caught by such a variable. Names of functions, constants and
  commands of the engine cannot be defined.

Bare lines
  A line that is only an expression is integrated with respect to x, as always. When it uses definitions and its value has no symbols,
  or is a list, the value is shown. simplify(a) shows any value. In a line of several statements and in a file an expression is its
  value; repl --evaluate makes that the rule for every line.

Limits
  A condition that cannot be decided is an error in while and in if ... then; it is never taken as false. A line stops after 200000
  steps, or 1000 calls inside each other. Ctrl-C stops a line and keeps the definitions.

`

// shellOnlyHelp is the help of a subcommand that the shell has as a call.
func shellOnlyHelp(name string) string {
	return fmt.Sprintf("%s\n  %s\n\n  From the command line: %s %s (more: %s %s --help)\n\n", shellUsage(name), algebraCommands[name].Short,
		rootCmd.Name(), strings.TrimSpace(algebraCommands[name].Use), rootCmd.Name(), name)
}
