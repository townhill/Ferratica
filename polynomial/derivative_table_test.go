package polynomial

import (
	"math"
	"math/cmplx"
	"strconv"
	"strings"
	"testing"

	"ferratica/ast"
)

// derivativePoints are arguments at which each function of evalf has a value and is differentiable, by its key. A function
// that is missing here fails TestDerivativesOfEvaluatedFunctions.
var derivativePoints = map[string]string{
	"arcsec": "2.3", "arccsc": "2.3", "arccoth": "2.3", "arccosh": "2.3", "arcsech": "0.4",
	"expintegrale": "2,0.7", "polylog": "3,0.4", "gammainc": "1.3,0.7", "hurwitzzeta": "2.5,0.7", "polygamma": "1,0.7",
	"besselj": "1.3,0.7", "bessely": "1.3,0.7", "besseli": "1.3,0.7", "besselk": "1.3,0.7", "beta": "0.7,1.6", "lambertw/2": "-1,-0.2",
	"struveh": "1,0.7", "jacobisn": "0.7,0.3", "jacobicn": "0.7,0.3", "jacobidn": "0.7,0.3",
	"legendrep": "3,0.4", "hermiteh": "3,0.4", "chebyshevt": "3,0.4", "chebyshevu": "3,0.4", "laguerrel/2": "3,0.4", "laguerrel/3": "3,0.5,0.4",
	"gegenbauerc": "3,0.6,0.4", "jacobip": "3,0.6,0.2,0.4", "completeellipticpi": "0.2,0.3",
	"hypergeometric1f1": "0.5,1.3,0.7", "hypergeometric2f1": "0.5,0.3,1.3,0.4", "hypergeometricu": "0.5,1.3,0.7",
	"paraboliccylinderu": "0.6,0.7", "paraboliccylinderv": "0.6,0.7", "paraboliccylinderd": "0.6,0.7",
	"ellipticf": "0.7,0.3", "elliptice": "0.7,0.3", "ellipticpi": "0.2,0.7,0.3", "binomial": "4.3,1.6", "atan2": "0.7,1.2",
	"besselj_zero": "", "bessely_zero": "", // of an index
}

// underivable are the arguments, counted from 0, in which no function of the program expresses the derivative.
var underivable = map[string][]int{
	"expintegrale": {0}, "polygamma": {0}, "gammainc": {0}, "besselj": {0}, "bessely": {0}, "besseli": {0}, "besselk": {0},
	"lambertw/2": {0}, "struveh": {0}, "jacobisn": {1}, "jacobicn": {1}, "jacobidn": {1}, "legendrep": {0}, "hermiteh": {0},
	"chebyshevt": {0}, "chebyshevu": {0}, "laguerrel/2": {0}, "laguerrel/3": {0, 1}, "gegenbauerc": {0, 1}, "jacobip": {0, 1, 2},
	"completeellipticpi": {0, 1}, "hypergeometric1f1": {0, 1}, "hypergeometric2f1": {0, 1, 2}, "hypergeometricu": {0, 1},
	"paraboliccylinderu": {0}, "paraboliccylinderv": {0}, "paraboliccylinderd": {0}, "polylog": {0}, "hurwitzzeta": {0},
	"zeta": {0}, // written ZetaPrime, which has no evaluator
}

func digitsFloat(t *testing.T, expr string) (complex128, bool) {
	t.Helper()
	ev, err := NewDigitsEvaluator(expr, "")
	if err != nil {
		return 0, false
	}
	v := ev.Eval(nil, 30)
	re, err1 := strconv.ParseFloat(v.Re, 64)
	im, err2 := strconv.ParseFloat(v.Im, 64)
	return complex(re, im), err1 == nil && err2 == nil && v.Digits > 14
}

// TestDerivativesOfEvaluatedFunctions compares the derivative of every function that evalf evaluates, in each argument,
// with a difference quotient of 30-digit values. Where diff declines, the argument must be one of underivable.
func TestDerivativesOfEvaluatedFunctions(t *testing.T) {
	type call struct {
		key  string
		args int
	}
	var calls []call
	for n, table := range digitsFunctions {
		for key := range table {
			calls = append(calls, call{key, n})
		}
	}
	for _, key := range []string{"exp", "sin", "cos", "tan", "sec", "csc", "cot", "sinh", "cosh", "tanh", "sech", "csch", "coth", "cbrt"} {
		calls = append(calls, call{key, 1})
	}
	calls = append(calls, call{"ellipticf", 2}, call{"elliptice", 2}, call{"ellipticpi", 3}, call{"binomial", 2}, call{"atan2", 2})
	for _, c := range calls {
		id := c.key
		if c.key == "lambertw" && c.args == 2 || c.key == "laguerrel" {
			id += "/" + strconv.Itoa(c.args)
		}
		at, ok := derivativePoints[id]
		switch {
		case ok && at == "":
			continue
		case !ok && c.args == 1:
			at = "0.7"
		case !ok:
			t.Errorf("%s with %d arguments has no point", c.key, c.args)
			continue
		}
		name := c.key
		for _, f := range ast.FunctionTable() {
			if f.Key == c.key && ast.FunctionKey(f.Spellings[0], c.args) == c.key {
				name = f.Spellings[0]
				break
			}
		}
		if c.key == "gammainc" {
			name = "GAMMA"
		}
		values := strings.Split(at, ",")
		for i := range values {
			with := func(text string) string {
				args := append([]string(nil), values...)
				args[i] = text
				return name + "(" + strings.Join(args, ",") + ")"
			}
			skip := false
			for _, k := range underivable[id] {
				skip = skip || k == i
			}
			res, err := DiffPartialString(with("x"), []string{"x"})
			if err != nil {
				if !skip {
					t.Errorf("diff %s: %v", with("x"), err)
				}
				continue
			}
			ev, err := NewDigitsEvaluator(res.Text, "x")
			if err != nil {
				t.Errorf("the derivative %s of %s: %v", res.Text, with("x"), err)
				continue
			}
			point, err := ReadCoordinate(values[i], "")
			if err != nil {
				t.Fatal(err)
			}
			got := ev.Eval(map[string]Coordinate{"x": point}, 20)
			if got.Err != "" && skip {
				continue // a formal derivative, such as that in the order of a polylogarithm
			}
			re, _ := strconv.ParseFloat(got.Re, 64)
			im, _ := strconv.ParseFloat(got.Im, 64)
			up, ok1 := digitsFloat(t, "10^8*("+with(values[i]+"+10^(-8)")+"-"+with(values[i]+"-10^(-8)")+")/2")
			if !ok1 || cmplx.Abs(up-complex(re, im)) > 1e-12*(1+math.Abs(re)) || got.Err != "" {
				t.Errorf("d/dx %s = %s is %s %s (%s) at %s, the difference quotient is %v", with("x"), res.Text, got.Re, got.Im, got.Err, values[i], up)
			}
		}
	}
}

// TestDerivativeParameterConvention: the elliptic integrals and functions are differentiated in the parameter m = k^2, the
// argument that evalf reads, and every spelling has the same derivative.
func TestDerivativeParameterConvention(t *testing.T) {
	for _, tc := range [][2]string{
		{"EllipticF(x,m)", "1/sqrt(1 - m*sin(x)^2)"}, {"elliptic_f(x,m)", "1/sqrt(1 - m*sin(x)^2)"},
		{"EllipticE(x,m)", "sqrt(1 - m*sin(x)^2)"}, {"jacobi_dn(x,m)", "-m*JacobiSN(x, m)*JacobiCN(x, m)"},
	} {
		if got := diffText(t, tc[0], "x"); got != tc[1] {
			t.Errorf("diff %s = %s, want %s", tc[0], got, tc[1])
		}
	}
	for _, expr := range []string{"jacobi_sn(1/2,x)", "legendre_p(x,1/2)", "lambertw(x,2)", "hermite_h(x,1)"} {
		if res, err := DiffPartialString(expr, []string{"x"}); err == nil {
			t.Errorf("diff %s = %s, want no derivative", expr, res.Text)
		}
	}
}
