package polynomial

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// A value from shared parts is the one of the expression alone, to the last bit, also when the point changes and comes back.
func TestSharedValuesChangeNothing(t *testing.T) {
	texts := []string{
		"exp(-k*x)*sin(x+k)+exp(-k*x)/(1+x^2)", "x*exp(-k*x)*sin(x+k)-3*x^2", "(1+x^2)^(k/3)+log(1+x^2)", "sqrt(1+x^2)*exp(-k*x)", "x^2+2*x*k+k^2-1/3",
		"arctan(x+k)*sin(x+k)", "sqrt(x-5)", "log(k-x)", "1/(x-k)", "besselj(1,x)", "x^x+k^x", "erf(x+k)+erf(x+k)^2", "exp(-k*x)", "7/3", "pi*x",
	}
	shared := newSharedValues()
	var alone, together []*AnswerEvaluator
	for _, text := range texts {
		a, err := NewAnswerEvaluator(text, "")
		if err != nil {
			t.Fatalf("%s: %v", text, err)
		}
		b, _ := NewAnswerEvaluator(text, "")
		b.shareValues(shared)
		alone, together = append(alone, a), append(together, b)
	}
	r := rand.New(rand.NewSource(7))
	points := []map[string]complex128{{"x": 1, "k": 1}, {"x": 0, "k": 2}, {"x": 1, "k": 1}}
	for range 60 {
		points = append(points, map[string]complex128{"x": complex(6*r.Float64()-3, 0), "k": complex(6*r.Float64()-3, 0)})
	}
	points = append(points, map[string]complex128{"x": 1 + 2i, "k": 2 - 1i}, points[4])
	for _, point := range points {
		for i, text := range texts {
			a, b := alone[i].Eval(point), together[i].Eval(point)
			same := a.Err == b.Err && (a.Re == nil) == (b.Re == nil) && (a.Im == nil) == (b.Im == nil)
			if !same || a.Re != nil && a.Re.Cmp(b.Re) != 0 || a.Im != nil && a.Im.Cmp(b.Im) != 0 {
				t.Fatalf("%s at %v: %+v alone and %+v together", text, point, a, b)
			}
		}
	}
}

// The gradient of a sum of squares over many data points: its terms are common to all entries of the Jacobian matrix.
func TestNSolveSystemOfLeastSquares(t *testing.T) {
	var sum []string
	for i := range 60 {
		x := fmt.Sprintf("%d/20", i)
		sum = append(sum, fmt.Sprintf("(a*exp(-k*%s)+c-(%d/10+%d/1000))^2", x, 5+20/(1+i), i%7))
	}
	total := strings.Join(sum, "+")
	var equations []string
	for _, v := range []string{"a", "k", "c"} {
		d, err := DiffExprString(total, v)
		if err != nil {
			t.Fatal(err)
		}
		equations = append(equations, d)
	}
	begin := time.Now()
	got, err := NSolveSystemStrings(equations, []string{"a", "k", "c"}, map[string]string{"a": "2", "k": "4", "c": "1/2"})
	if err != nil {
		t.Fatal(err)
	}
	if took := time.Since(begin); took > loadbudget.Scale(6*time.Second) {
		t.Errorf("Newton's method took %v", took)
	}
	if got.Residual > 1e-11 {
		t.Errorf("%+v", got)
	}
}
