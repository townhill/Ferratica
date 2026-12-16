package polynomial

import (
	"strings"
	"testing"
)

func TestVerifyMixedLogRadical(t *testing.T) {
	const f = "(2*log(x)/(1+log(x)^2)-3)/(x^3+1+log(x)^2)^(1/3)+(3*x^2+2*log(x)/x)/(3*(x^3+1+log(x)^2)^(2/3))"
	const a = "cbrt(log(x)^2 + x^3 + 1) + log(cbrt(log(x)^2 + x^3 + 1) - x) - (1/2)*log(x^2 + cbrt(log(x)^2 + x^3 + 1)*x + cbrt(log(x)^2 + x^3 + 1)^2) + (-sqrt(3))*arctan(x/(x + 2*cbrt(log(x)^2 + x^3 + 1))*sqrt(3))"
	for _, v := range []string{"x", "u"} {
		replace := func(expr string) string { return strings.ReplaceAll(expr, "x", v) }
		if got := VerifyByDifferentiation(replace(f), replace(a), v); !got.Certifies() {
			t.Errorf("%s: %v", v, got)
		}
		for _, bad := range []string{strings.Replace(a, " + log(", " - log(", 1), a + "+1/10000*x", a + "+log(x^2)-2*log(x)+x*(log(x^2)-2*log(x))"} {
			if got := VerifyByDifferentiation(replace(f), replace(bad), v); got.Certifies() {
				t.Errorf("certified altered answer %s: %v", bad, got)
			}
		}
	}
}
