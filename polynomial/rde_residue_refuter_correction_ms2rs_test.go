package polynomial

import (
	"os"
	"strings"
	"testing"
)

// Ferratica-ms2rs. Through the string API the RUBI harness uses: the rows whose Risch DE
// coefficient question reached residuesRefuteLogDerivative with a defective PRS. Before the
// correction was metered the sinh row ran without end (over five minutes, allocating over 1 GB/s).
// Each row now returns; none may claim a proof of non-elementarity, since RUBI answers all three
// with an Appell F1 form. Each takes 30-70 s, so the test is opt-in like the other expensive ones.
func TestSymbolicPowerTimesBinomialOfSquaredSineTerminates(t *testing.T) {
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1: each integrand takes 30-70 s")
	}
	params := []string{"a", "b", "d", "e", "f", "m", "p"}
	for _, input := range []string{
		"(d*sinh(e+f*x))^m*(a+b*sinh(e+f*x)^2)^p", // RUBI 6.1.7 row 129
		"(d*cosh(e+f*x))^m*(a+b*cosh(e+f*x)^2)^p",
		"(d*sin(e+f*x))^m*(a+b*sin(e+f*x)^2)^p", // RUBI 4.1.7 row 170
	} {
		t.Run(input, func(t *testing.T) {
			s, err := IntegrateStringWithParams(input, "x", params)
			if err != nil {
				t.Fatalf("%q: %v", s, err)
			}
			if strings.TrimSpace(s) == "" {
				t.Fatal("empty output")
			}
			if strings.Contains(strings.ToLower(s), "non-elementary") {
				t.Fatalf("a budget decline must never become a non-elementary verdict: %q", s)
			}
		})
	}
}
