package polynomial

import (
	"fmt"
	"regexp"
	"strings"
)

// Names for the symbols a command adds to its answer: the arbitrary constants c1, c2, ... of a
// general solution, the integration variable tau of a convolution, the transform variable s, the
// variable lambda of a characteristic polynomial. A name the user already gave to something else
// would make one letter mean two things ([c1, 0] + c1*[-1, 1], or int(tau*u(tau), tau, 0, t) for
// the parameter tau times u), so the names are taken from what the input leaves unused.

var identifierToken = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)

// identifiersIn returns every name written in the texts. It reads the texts, not their parse
// trees, so that a name counts as used also where it cancels or is multiplied by zero.
func identifiersIn(texts ...string) map[string]bool {
	used := map[string]bool{}
	for _, text := range texts {
		for _, name := range identifierToken.FindAllString(text, -1) {
			used[name] = true
		}
	}
	return used
}

// unusedConstantNames returns the first n of c1, c2, c3, ... that are written nowhere in the
// texts, in this order.
func unusedConstantNames(n int, texts ...string) []string {
	used := identifiersIn(texts...)
	names := make([]string, 0, n)
	for k := 1; len(names) < n; k++ {
		if name := fmt.Sprintf("c%d", k); !used[name] {
			names = append(names, name)
		}
	}
	return names
}

// unusedSymbol returns base, or the first of base1, base2, ... that is not in used, and adds it.
func unusedSymbol(base string, used map[string]bool) string {
	name := base
	for k := 1; used[name]; k++ {
		name = fmt.Sprintf("%s%d", strings.TrimSpace(base), k)
	}
	used[name] = true
	return name
}

// firstUnusedSymbol returns the first candidate that is not in used and adds it. When every
// candidate is taken it goes on with base1, base2, ... for the first candidate as base.
func firstUnusedSymbol(used map[string]bool, candidates ...string) string {
	for _, name := range candidates {
		if !used[name] {
			used[name] = true
			return name
		}
	}
	return unusedSymbol(candidates[0], used)
}

// madeUpSymbol settles the name of a symbol that a command adds to its answer: an integration or
// transform variable, say. With no name given it is the first candidate that used does not hold.
// A name the user gave stays as given, so one that the input also writes is an error and never a
// silent capture. The name is added to used. role says what the symbol is, for the error.
func madeUpSymbol(command, role, given string, used map[string]bool, candidates ...string) (string, error) {
	given = strings.TrimSpace(given)
	if given == "" {
		return firstUnusedSymbol(used, candidates...), nil
	}
	if !isStandaloneIdentifier(given) {
		return "", fmt.Errorf("%s: %q is not a variable name", command, given)
	}
	if used[given] {
		return "", fmt.Errorf("%s: the input already uses %s, so it cannot also be the %s: name another one", command, given, role)
	}
	used[given] = true
	return given, nil
}

// transformOutputVariable names the variable of a transform's answer: s for laplace(f(t)), t for
// inverse_laplace(F(s)), w for fourier(f(t)). The input is a function of inputVar; every other
// name in it is a parameter, and the answer's variable must not be one of them: laplace(s*t) is
// s/s1^2, and read with the variable s it came out as s/s^2 = 1/s. With no name given it is
// fallback, or the first of fallback1, fallback2, ... that the input leaves unused; a name that
// is given must not occur in the input (madeUpSymbol). HilbertTransformString follows the same
// rule for its x, with error messages of its own.
func transformOutputVariable(command, role, given, fallback, inputVar string, texts ...string) (string, error) {
	used := identifiersIn(texts...)
	used[inputVar] = true
	return madeUpSymbol(command, role, given, used, fallback)
}
