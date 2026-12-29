package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// checkSimplified requires that got is certified equal to want and is not longer than it by more than (1/2)*x is longer than x/2.
func checkSimplified(t *testing.T, call, got, want string) {
	t.Helper()
	size := func(s string) int { return len(strings.ReplaceAll(s, " ", "")) }
	if strings.ReplaceAll(got, " ", "") == strings.ReplaceAll(want, " ", "") {
		return
	}
	a, errA := parseStandaloneExpr(got)
	b, errB := parseStandaloneExpr(want)
	if errA != nil || errB != nil || size(got) > size(want)+4 || !simplifyCertified(a, b) {
		t.Errorf("simplify %s is %s, want %s", call, got, want)
	}
}

func TestSimplifyCertifiedFamilies(t *testing.T) {
	for name, rows := range map[string][][2]string{
		"constant radicals": {
			{"sqrt(5+2*sqrt(6))", "sqrt(3)+sqrt(2)"},
			{"sqrt(3-2*sqrt(2))", "sqrt(2)-1"},
			{"sqrt(6+2*sqrt(5))", "1+sqrt(5)"},
			{"cbrt(7+5*sqrt(2))", "1+sqrt(2)"},
			{"1/(sqrt(2)+sqrt(3))", "sqrt(3)-sqrt(2)"},
			{"sqrt(2)*sqrt(3)-sqrt(6)", "0"},
			{"cbrt(2+sqrt(5))+1/cbrt(2+sqrt(5))", "sqrt(5)"},
			{"sqrt(7+4*sqrt(3))", "2+sqrt(3)"},
			{"cbrt(26+15*sqrt(3))", "2+sqrt(3)"},
			{"sqrt(2)*sqrt(5)*sqrt(10)", "10"},
			{"1/(1+sqrt(2))", "sqrt(2)-1"},
			{"(17+12*sqrt(2))^(1/4)", "1+sqrt(2)"},
			{"cbrt(2)*cbrt(4)", "2"},
			{"sqrt(1+sqrt(2))", "sqrt(1+sqrt(2))"},
		},
		"logarithms": {
			{"log(6)-log(2)-log(3)", "0"},
			{"log(8)/log(2)", "3"},
			{"log(sqrt(2)+1)+log(sqrt(2)-1)", "0"},
			{"log(12)-2*log(2)", "log(3)"},
			{"log(1/2)+log(2)", "0"},
			{"log(-1)", "i*pi"},
			{"log(-2)-log(2)", "i*pi"},
			{"log(27)/log(9)", "3/2"},
			{"log(2+sqrt(3))+log(2-sqrt(3))", "0"},
		},
		"arctangents": {
			{"arctan(1/2)+arctan(1/3)", "pi/4"},
			{"4*arctan(1/5)-arctan(1/239)", "pi/4"},
			{"arctan(1)+arctan(2)+arctan(3)", "pi"},
			{"2*arctan(1/3)+arctan(1/7)", "pi/4"},
			{"arctan(2)+arctan(1/2)", "pi/2"},
		},
		"circular constants": {
			{"cos(pi/5)-cos(2*pi/5)", "1/2"},
			{"cos(pi/7)*cos(2*pi/7)*cos(4*pi/7)", "-1/8"},
			{"cos(pi/9)*cos(2*pi/9)*cos(4*pi/9)", "1/8"},
			{"sin(pi/10)*sin(3*pi/10)", "1/4"},
			{"cos(pi/7)-cos(2*pi/7)+cos(3*pi/7)", "1/2"},
			{"tan(pi/8)", "sqrt(2)-1"},
		},
		"gamma": {
			{"gamma(x+1)/gamma(x)", "x"},
			{"gamma(x+1)-x*gamma(x)", "0"},
			{"gamma(n+3)/gamma(n)", "n*(n+1)*(n+2)"},
			{"factorial(n+2)/factorial(n)", "(n+1)*(n+2)"},
			{"factorial(n)/gamma(n+1)", "1"},
			{"binomial(n,2)", "n*(n-1)/2"},
			{"binomial(n+1,k)/binomial(n,k)", "(n+1)/(n+1-k)"},
			{"gamma(1/2)", "sqrt(pi)"},
			{"gamma(x)*gamma(1-x)", "pi/sin(pi*x)"},
			{"gamma(7/2)", "15*sqrt(pi)/8"},
			{"gamma(2*x+3)/gamma(2*x+1)", "(2*x+1)*(2*x+2)"},
			{"gamma(x-1)*(x-1)-gamma(x)", "0"},
			{"binomial(n,k)-binomial(n-1,k)-binomial(n-1,k-1)", "0"},
			{"gamma(x+1)*gamma(1-x)", "pi*x/sin(pi*x)"},
		},
		"elementary functions": {
			{"(sin(x)+sin(3*x))/(cos(x)+cos(3*x))", "tan(2*x)"},
			{"arcsin(x)+arccos(x)", "pi/2"},
			{"erf(-x)+erf(x)", "0"},
			{"exp(log(x)+log(y))", "x*y"},
			{"exp(2*log(x))", "x^2"},
			{"(x^2-1)/(x-1)", "x+1"},
			{"sinh(-x)+sinh(x)", "0"},
			{"cos(-x)-cos(x)", "0"},
			{"erf(x)+erfc(x)", "1"},
			{"(sin(2*x)+sin(4*x))/(cos(2*x)+cos(4*x))", "tan(3*x)"},
			{"arctan(-x)+arctan(x)", "0"},
		},
		"left as they are": {
			{"sqrt(x^2)", "sqrt(x^2)"},
			{"log(x*y)-log(x)-log(y)", "log(x*y)-log(x)-log(y)"},
			{"arctan(x)+arctan(1/x)", "arctan(x)+arctan(1/x)"},
		},
	} {
		t.Run(name, func(t *testing.T) {
			for _, row := range rows {
				got, err := SimplifyExactString(row[0])
				if err != nil {
					t.Errorf("%s: %v", row[0], err)
					continue
				}
				checkSimplified(t, row[0], got, row[1])
			}
		})
	}
}

func TestTrigsimpIsNotLongerThanSimplify(t *testing.T) {
	for _, row := range [][2]string{
		{"sin(x)^4-cos(x)^4", "-cos(2*x)"},
		{"sin(3*x)/sin(x)", "2*cos(2*x)+1"},
		{"sin(x)^2+cos(x)^2", "1"},
		{"sin(5*x)/sin(x)", "2*cos(4*x)+2*cos(2*x)+1"},
		{"2*sin(x)*cos(x)", "sin(2*x)"},
		{"(sin(x)+sin(3*x))/(cos(x)+cos(3*x))", "tan(2*x)"},
	} {
		got, err := TrigSimplifyShortString(row[0], "x")
		if err != nil {
			t.Errorf("%s: %v", row[0], err)
			continue
		}
		checkSimplified(t, row[0], got, row[1])
		if plain, err := SimplifyExactString(row[0]); err == nil && len(got) > len(plain) {
			t.Errorf("trigsimp %s is %s, longer than %s", row[0], got, plain)
		}
	}
}

// A certificate is a proof: numbers that agree to many digits, and identities that hold on another branch, have none.
func TestSimplifyCertificateRejects(t *testing.T) {
	for _, row := range [][2]string{
		{"sqrt(5+2*sqrt(6))-3146264369941973/10^15", "0"},
		{"cbrt(2+sqrt(5))+cbrt(2-sqrt(5))", "1"}, // the principal root of a negative number is not real
		{"sqrt(x^2)", "x"},
		{"log(x*y)-log(x)-log(y)", "0"},
		{"arctan(x)+arctan(1/x)", "pi/2"},
		{"arctan(2)+arctan(3)", "-pi/4"},
		{"arctan(1)+arctan(2)+arctan(3)", "0"},
		{"log(-2)+log(-3)", "log(6)"},
		{"exp(pi*sqrt(163))", "262537412640768744"},
		{"cos(pi/7)", "cos(3*pi/7)"},
		{"RootOf(x^5-x-1, 1)", "RootOf(x^5-x-1, 2)"},
		{"sqrt(-2)*sqrt(-3)", "sqrt(6)"},
		{"gamma(x+1)", "gamma(x)"},
	} {
		if simplifyCertified(mustParseExpr(t, row[0]), mustParseExpr(t, row[1])) {
			t.Errorf("%s was certified equal to %s", row[0], row[1])
		}
	}
	if v := answerValue(t, "cbrt(2+sqrt(5))+cbrt(2-sqrt(5))"); cmplx.Abs(v-(1.92705098312484+0.535233134659635i)) > 1e-12 {
		t.Errorf("cbrt(2+sqrt(5))+cbrt(2-sqrt(5)) = %v", v)
	}
}

func TestSimplifyUnderAssumptions(t *testing.T) {
	for _, c := range []struct{ given, in, want string }{
		{"x>0;y>0", "log(x*y)-log(x)-log(y)", "0"},
		{"x>0", "arctan(x)+arctan(1/x)", "pi/2"},
		{"x<0", "arctan(x)+arctan(1/x)", "-pi/2"},
		{"x>0", "sqrt(x^2)", "x"},
	} {
		ClearAssumptions()
		for _, statement := range strings.Split(c.given, ";") {
			if _, err := AssumeStatement(statement); err != nil {
				t.Fatal(err)
			}
		}
		got, err := SimplifyExactString(c.in)
		ClearAssumptions()
		if err != nil {
			t.Errorf("%s: %v", c.in, err)
			continue
		}
		checkSimplified(t, c.in, got, c.want)
	}
}

// No factor 1 is left in an argument, also where nothing else changes.
func TestSimplifyWithoutFactorOne(t *testing.T) {
	for _, in := range []string{"sin(3*x)/sin(x)", "sin(3*x)/sin(x)*y", "sin(5*x)/sin(x)", "cos(x)^2*y+sin(3*x)", "tan(x)*cos(x)", "sin(x)^3", "sinh(2*x)/sinh(x)"} {
		for name, simplify := range map[string]func(string) (string, error){"simplify": SimplifyExactString, "trigsimp": func(e string) (string, error) { return TrigSimplifyShortString(e, "x") }} {
			got, err := simplify(in)
			if err != nil || strings.Contains(got, "(1*") || !simplifyCertified(mustParseExpr(t, in), mustParseExpr(t, got)) {
				t.Errorf("%s %s is %s (%v)", name, in, got, err)
			}
		}
	}
	if got, err := SimplifyExactString("sin(3*x)/sin(x)"); err != nil || strings.ReplaceAll(got, " ", "") != "2*cos(2*x)+1" {
		t.Errorf("sin(3*x)/sin(x) is %s (%v)", got, err)
	}
}
