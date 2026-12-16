package polynomial

import (
	"errors"
	"regexp"
	"strings"
	"testing"

	"ferratica/parser"
)

// Ferratica-ghs4w. The builder writes D psi^(n)(u) = psi^(n+1)(u)*D(u) (NIST 5.15) and
// D M(a,b,z) = (a/b)*M(a+1,b+1,z)*D(z) (NIST 13.3.15) with the successor as a symbol whose own derivative is
// not in the field. A core answer that contains that symbol was differentiated with D(symbol) = 0, which
// is false: int digamma(x) came back as x*Digamma(x) - (1/2)*x^2*PolyGamma(1, x).

// ghs4wFakeByParts is the shape of those answers: x^2 times the successor function.
var ghs4wFakeByParts = regexp.MustCompile(`x\^2\*(PolyGamma|Hypergeometric1F1|HypergeometricU)\(`)

func TestOpenPlaceholderAnswersAreNotReturned(t *testing.T) {
	rows := []struct {
		integrand string
		// want, when set, must certify as an antiderivative of the integrand: a control on the oracle.
		want string
	}{
		{"digamma(x)", "loggamma(x)"},
		{"psi(x)", "loggamma(x)"},
		{"polygamma(1,x)", "Psi(0,x)"},
		{"Psi(1,x)", "Psi(0,x)"},
		{"polygamma(3,x)", "Psi(2,x)"},
		{"Psi(2,3*x+1)", "Psi(1,3*x+1)/3"},
		{"digamma(2*x+5)", "loggamma(2*x+5)/2"},
		{"Hypergeometric1F1(1,2,x)", ""},
		{"HypergeometricU(1,2,x)", ""},
		{"Hypergeometric1F1(2,3,x)*exp(x)", ""},
	}
	for _, row := range rows {
		t.Run(row.integrand, func(t *testing.T) {
			if row.want != "" && !verifyHypergeometricAnswerByComplexAD(row.integrand, row.want, "x").Certifies() {
				t.Fatalf("the oracle does not certify the known antiderivative %s", row.want)
			}
			answer, err := IntegrateString(row.integrand, "x")
			if err != nil {
				return // a decline is not a wrong answer
			}
			if ghs4wFakeByParts.MatchString(answer) {
				t.Errorf("answer differentiates the successor function as a constant: %s", answer)
			}
			if answer == UndecidedIntegralText || strings.HasPrefix(answer, "Undecided") {
				return
			}
			if strings.Contains(answer, "Non-elementary") {
				t.Errorf("a field with an open placeholder cannot prove non-elementarity: %s", answer)
				return
			}
			if !verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x").Certifies() {
				t.Errorf("answer is not certified by complex AD: %s", answer)
			}
		})
	}
}

// Answers free of the open symbol are differentiated correctly and stay.
func TestOpenPlaceholderFreeAnswersStay(t *testing.T) {
	for _, row := range []struct{ integrand, want string }{
		{"polygamma(1,x)*digamma(x)", "(1/2)*Psi(0,x)^2"},
		{"x*polygamma(1,x)+digamma(x)", "x*Psi(0,x)"},
		{"exp(digamma(x))*polygamma(1,x)", "exp(Psi(0,x))"},
		{"polygamma(2,x)/polygamma(1,x)", "log(Psi(1,x))"},
	} {
		t.Run(row.integrand, func(t *testing.T) {
			answer, err := IntegrateString(row.integrand, "x")
			if err != nil {
				t.Fatal(err)
			}
			if strings.HasPrefix(answer, "Undecided") || strings.Contains(answer, "Non-elementary") {
				t.Fatalf("got %s, want an answer like %s", answer, row.want)
			}
			if !verifyHypergeometricAnswerByComplexAD(row.integrand, answer, "x").Certifies() {
				t.Errorf("answer is not certified by complex AD: %s", answer)
			}
		})
	}
}

// The core itself declines, with the undecided error, when its result depends on an open placeholder.
func TestCoreDeclinesOnOpenPlaceholderResult(t *testing.T) {
	for _, text := range []string{"digamma(x)", "polygamma(2,x)", "Hypergeometric1F1(1,2,x)"} {
		t.Run(text, func(t *testing.T) {
			fb := NewFieldBuilder("x")
			parsed, errs := parser.Parse(text)
			if len(errs) > 0 {
				t.Fatal(errs)
			}
			rf, err := fb.Build(parsed)
			if err != nil {
				t.Fatal(err)
			}
			if len(fb.Field.openPlaceholderVars()) == 0 {
				t.Fatal("the successor function is not recorded as an open placeholder")
			}
			top := fb.Field.GetTopVariable()
			num, err := PolyMVToPolyOverFieldSafe(rf.Num, top)
			if err != nil {
				t.Fatal(err)
			}
			den, err := PolyMVToPolyOverFieldSafe(rf.Den, top)
			if err != nil {
				t.Fatal(err)
			}
			res, err := Integrate(num, den, fb.Field)
			if err == nil {
				t.Fatalf("core returned a result: %+v", res)
			}
			if !errors.Is(err, ErrRischDEUndecided) {
				t.Errorf("decline is not ErrRischDEUndecided: %v", err)
			}
		})
	}
}

// A placeholder that the integrand itself names is promoted, and is no longer open.
func TestPromotedPlaceholderIsNotOpen(t *testing.T) {
	fb := NewFieldBuilder("x")
	parsed, errs := parser.Parse("digamma(x)+polygamma(1,x)")
	if len(errs) > 0 {
		t.Fatal(errs)
	}
	if _, err := fb.Build(parsed); err != nil {
		t.Fatal(err)
	}
	open := fb.Field.openPlaceholderVars()
	if len(open) != 1 {
		t.Fatalf("want exactly PolyGamma(2, x) open, got %v", open)
	}
	if info := fb.VarToExpr[open[0]]; info.FuncName != "PolyGamma" || !strings.HasPrefix(info.ArgStr, "2,") {
		t.Errorf("open placeholder is %s(%s)", info.FuncName, info.ArgStr)
	}
}
