package f64eval

import (
	"errors"
	"slices"
	"strings"
	"testing"
)

// TestSignaturesAreWhatCompiles: a function compiles with the numbers of arguments that Signatures gives it,
// and is refused with every other number.
func TestSignaturesAreWhatCompiles(t *testing.T) {
	for _, s := range Signatures() {
		for n := 1; n <= 7; n++ {
			args := slices.Repeat([]string{"1"}, n)
			if listFunctions[s.Name] && n == 3 {
				args = []string{"[1]", "[2]", "1"}
			}
			name := s.Name
			if name == "gamma" && n == 2 {
				name = "Gamma" // the upper incomplete function; see multiCall
			}
			call := name + "(" + strings.Join(args, ",") + ")"
			_, err := CompileString(call, nil)
			var unsupported *UnsupportedError
			// Functions with only evalf's evaluator are refused for want of a kernel, not for the count.
			counted := !errors.As(err, &unsupported) || strings.Contains(err.Error(), "no float64 kernel")
			if want := s.Arguments == nil || slices.Contains(s.Arguments, n); counted != want {
				t.Errorf("%s: %v, and Signatures gives %v", call, err, s.Arguments)
			}
		}
	}
}
