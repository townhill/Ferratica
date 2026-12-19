package polynomial

import (
	"errors"
	"testing"
)

// Ferratica-ptw84: an input that divides by zero at every point denotes no function. The
// integrator answered 0 with a verified certificate, and simplify, diff and limit answered 0 or 1.
func TestUndefinedEverywhereInputIsRejected(t *testing.T) {
	undefined := []string{
		"0/0", "0/(x-x)", "(x-x)/(x-x)", "0*(1/0)", "1/0", "x/0", "0^(-1)", "(x-x)^(-2)",
		"0*(x-x)^(-1/2)", "0*log(0)", "ln(x-x)", "sin(0/0)", "x + 0/(2*x - x - x)",
		"1/(sin(x) - sin(x))", "exp(x)/(sqrt(x) - sqrt(x))", "1/(i^2 + 1)", "2^(1/(1-1))",
	}
	for _, expr := range undefined {
		if err := CheckExpressionDefinedString(expr); !errors.Is(err, ErrUndefinedInput) {
			t.Errorf("CheckExpressionDefinedString(%q) = %v, want ErrUndefinedInput", expr, err)
		}
		if err := CheckExpressionString(expr); !errors.Is(err, ErrUndefinedInput) {
			t.Errorf("CheckExpressionString(%q) = %v, want ErrUndefinedInput", expr, err)
		}
		if out, err := IntegrateExpr(expr, "x", nil); err == nil {
			t.Errorf("IntegrateExpr(%q) = %+v, want an error", expr, out)
		}
		if out, err := SimplifyStringWithRenderMode(expr, "x", OutputSyntaxText); err == nil {
			t.Errorf("simplify(%q) = %q, want an error", expr, out)
		}
	}
	// Defined somewhere: a removable or isolated singularity is not "undefined input", and a zero
	// that needs an identity between kernels is not decided here.
	defined := []string{
		"x/x", "0/x", "1/x", "(x^2-1)/(x-1)", "0^2", "x^(-1)", "log(x)", "0*log(x)", "1/(x-y)",
		"1/(sin(x)^2 + cos(x)^2 - 1)", "0/(i + 1)", "1/sin(x)",
	}
	for _, expr := range defined {
		if err := CheckExpressionDefinedString(expr); err != nil {
			t.Errorf("CheckExpressionDefinedString(%q) = %v, want nil", expr, err)
		}
	}
	for _, expr := range []string{"x/x", "0/x", "0*log(x)"} {
		out, err := IntegrateExpr(expr, "x", nil)
		if err != nil || out == nil {
			t.Errorf("IntegrateExpr(%q): %+v %v", expr, out, err)
		}
	}
}
