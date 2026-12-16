package polynomial_test

import (
	"sort"
	"testing"

	"ferratica/polynomial"
)

// Ferratica-e5gy2: the simple-radical adapter (radical_adapter.go) hands an integrand to the
// registered algebraic integrator itself, outside callAlgebraicIntegrator, so the request-local memo
// (Ferratica-vas6) never saw it. The simple-radical fast path of integrateAlgebraicWrapper
// reaches it from the exact core and again from the string cascade, on the same input.
//
// The adapter is also reached, with a field, from the limited integration over a quadratic algebraic
// subfield (primitive.go), where one request ran it up to eleven times on one input.
//
// The radical extension now carries the request context (the field does on the second path), and
// the adapter's call goes through the same memo, keyed on every input it hands the integrator: the
// derivation it is given, a nil field, and the field's own derivation when that is a different one.

type radicalAdapterMemoCase struct {
	name string
	expr string
	// want is the answer printed before the change; empty when the answer is not pinned.
	want string
}

// Every case ran the integrator more than once on one input through the adapter before the change
// (the count in the name is its runs through the adapter, before -> after).
var radicalAdapterMemoCases = []radicalAdapterMemoCase{
	{
		name: "merged square roots (2 -> 1)",
		expr: "sqrt(1+x)*sqrt(1+x^3)",
		want: "(((1/3)*x^2 + (5/12)*x - (1/24))*sqrt(1 + x^3))/sqrt(1 + x) - (9/16)*log(((-2)*x^2 - x + 2*sqrt(1 + x)*sqrt(1 + x^3) + 1)/(x + 1))",
	},
	{
		name: "three square roots (2 -> 1)",
		expr: "sqrt(x)*sqrt(1+x)*sqrt(2+x)",
		want: "(2*x^(3/2)*sqrt(2)*AppellF1(3/2, -1/2, -1/2, 5/2, -x, (-1/2)*x))/3",
	},
	{
		name: "quotient of square roots (4 -> 3)",
		expr: "sqrt(1+x)/sqrt(1+x^3)",
		want: "log(x + sqrt(1 + x^3)/sqrt(1 + x) - (1/2))",
	},
	{
		name: "sum fallback (3 -> 2)",
		expr: "sqrt(x)*sqrt(1+x)/sqrt(2+x)",
		want: "((2*x^(3/2))/sqrt(2)*AppellF1(3/2, -1/2, 1/2, 5/2, -x, (-1/2)*x))/3",
	},
	{
		name: "four linear radicals (3 -> 2)",
		expr: "sqrt(1+x)/(sqrt(1-x)*sqrt(2+x)*sqrt(3+x))",
		want: "((-1/6)*sqrt(3 + x)*sqrt(2 + x)*sqrt(1 + x)*sqrt(1 + (-1)*x)*((-12)/(x - 1))^2)/(sqrt(((x - (-3))*(-3))/(x - 1))*sqrt(1 - ((x - (-3))*(-3))/(x - 1))*sqrt(1 - ((1/3)*(x - (-3))*(-3))/(x - 1)))*((-1/3)*elliptic_f(arcsin(sqrt(((x - (-3))*(-3))/(x - 1))), 1/3) + (2/3)*elliptic_pi(-1/3, arcsin(sqrt(((x - (-3))*(-3))/(x - 1))), 1/3))",
	},
	{
		name: "exponential base (2 -> 1)",
		expr: "sqrt(exp(x))*sqrt(1+exp(x))*sqrt(2+exp(x))",
		want: "2*sqrt(exp(x))*sqrt(2)*AppellF1(1/2, (-1)/2, (-1)/2, 3/2, -exp(x), (-1)/2*exp(x))",
	},
	{
		name: "limited integration, log over a radical (11 -> 1)",
		expr: "log(x)/sqrt(1+x^2)",
		want: "log(sqrt(1 + x^2) + x)*log(x) - (-(((1/2)*log(sqrt(1 + x^2) + x)^2)) + log(sqrt(1 + x^2) + x)*log(1 + sqrt(1 + x^2) + x) + polylog(2, -sqrt(1 + x^2) - x) + log(sqrt(1 + x^2) + x)*log(1 - sqrt(1 + x^2) - x) + polylog(2, sqrt(1 + x^2) + x))",
	},
	{
		name: "limited integration, exponential times a radical (2 -> 1)",
		expr: "exp(x)*sqrt(1+x^2)",
		// Proved since Ferratica-37wae: the Theorem 5.9.1 obstruction over the conic is
		// certified by the basis split and shipped.
		want: "Non-elementary integral",
	},
	{
		name: "limited integration, arctangent times a radical (11 -> 5)",
		expr: "atan(x)*sqrt(1+x^2)",
		// No pin: the terms of this answer come out in an order that varies from run to run, with
		// or without the memo.
	},
}

// TestRadicalAdapterSharesTheAlgebraicCoreMemoE5gy2: in one request no input reaches the registered
// algebraic integrator twice through the simple-radical adapter, and the printed answer is unchanged.
func TestRadicalAdapterSharesTheAlgebraicCoreMemoE5gy2(t *testing.T) {
	for _, tc := range radicalAdapterMemoCases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			rec := recordAlgebraicIntegratorRuns(t, radicalAdapterCallSite)
			out, err := polynomial.IntegrateString(tc.expr, "x")
			if err != nil {
				t.Fatalf("IntegrateString(%q): %v", tc.expr, err)
			}
			if tc.want != "" && out != tc.want {
				t.Errorf("the printed answer changed.\n got: %s\nwant: %s", out, tc.want)
			}
			rec.mu.Lock()
			defer rec.mu.Unlock()
			total := 0
			var repeats []string
			for key, n := range rec.memo {
				total += n
				if n > 1 {
					repeats = append(repeats, key)
				}
			}
			sort.Strings(repeats)
			for _, key := range repeats {
				t.Errorf("the adapter ran the algebraic integrator %d times on one input in one request:\n%s", rec.memo[key], key)
			}
			if len(rec.memo) == 0 {
				t.Errorf("the request does not reach the algebraic integrator through the adapter; this case does not test the memo")
			}
			t.Logf("%d runs on %d distinct inputs through the adapter, %d elsewhere", total, len(rec.memo), rec.direct)
		})
	}
}
