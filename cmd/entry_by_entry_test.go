package cmd

import (
	"strings"
	"testing"
	"time"
)

// TestCalculusOnLists runs the commands of calculus on lists and looks for parts of the JSON object.
func TestCalculusOnLists(t *testing.T) {
	for _, c := range []struct {
		args []string
		want []string
	}{
		{[]string{"defint", "[x,x^2]", "x", "0", "1"}, []string{`"result":"[1/2, 1/3]"`, `"result_latex":`, `"value":{"list":[{"re":"5.0`}},
		{[]string{"defint", "[[1,x],[x,1]]*[1,2]", "x", "0", "1"}, []string{`"result":"[2, 5/2]"`}},
		{[]string{"defint", "[[1,x],[x,1]]", "x", "0", "2"}, []string{`"result":"[[2, 2], [2, 2]]"`, `"matrix":[["2","2"],["2","2"]]`, `bmatrix`}},
		{[]string{"defint", "[1,exp(-a*x)]", "x", "0", "oo"}, []string{`"result":"[oo, 1/a]"`, `"conditions":["a > 0"]`, `"convergence":"divergent"`}},
		{[]string{"defint", "--", "[1/x,1]", "x", "-1", "1"}, []string{`"result":"undefined"`, `"convergence":"divergent"`}},
		{[]string{"limit", "[x,sin(x)/x]", "x", "0"}, []string{`"result":"[0, 1]"`}},
		{[]string{"limit", "[abs(x)/x,x+1]", "x", "0"}, []string{`"result":"undefined"`, `"left":"[-1, 1]"`, `"right":"[1, 1]"`}},
		{[]string{"limit", "[abs(x)/x,x+1]", "x", "0", "--direction", "left"}, []string{`"result":"[-1, 1]"`, `"direction":"left"`}},
		{[]string{"limit", "[1,exp(-a*x)]", "x", "oo"}, []string{`"status":"unsupported"`, `entry 2 of the list`}},
		{[]string{"limit", "[x,x+]", "x", "0"}, []string{`"status":"error"`}},
		{[]string{"sum", "[k,k^2]", "k", "1", "3"}, []string{`"result":"[6, 14]"`}},
		{[]string{"sum", "[1/k,1/k^2]", "k", "1", "oo"}, []string{`"result":"[oo, pi^2/6]"`, `"convergence":"divergent"`}},
		{[]string{"sum", "[a*r^k,k]", "k", "0", "n"}, []string{`"status":"ok"`, `"conditions":["r != 1"]`}},
		{[]string{"sum", "k*det(inverse([[k]]))", "k", "0", "3"}, []string{`"status":"unsupported"`, `a condition on k itself`}},
		{[]string{"sum", "k*det(inverse([[a]]))", "k", "0", "3"}, []string{`"status":"ok"`, `"conditions":["a != 0"]`}},

		{[]string{"minimize", "dot([x,y-1],[x,y-1])", "--vars", "x,y"}, []string{`"value":"0"`, `"point":{"x":"0","y":"1"}`, `"global":true`}},
		{[]string{"maximize", "dot([1,2],[x,y])", "--vars", "x,y", "--where", "norm([x,y]) <= 1"}, []string{`"value":"2.236067977499789`, `"where":["norm([x,y]) <= 1"]`, `"global":true`}},
		{[]string{"maximize", "x", "--vars", "x", "--where", "0 <= x <= det([[2,0],[0,3]])"}, []string{`"value":"6"`}},
		{[]string{"maximize", "x", "--vars", "x", "--where", "x <= 1", "--where", "x*det(inverse([[a]])) <= 1", "--assume", "a > 1"}, []string{`"value":"1"`, `"conditions":["a != 0"]`}},
		{[]string{"minimize", "det(inverse([[x,0],[0,1/x]]))+x^2", "--vars", "x"}, []string{`"status":"unsupported"`, `a condition on x itself`}},
		{[]string{"maximize", "x", "--vars", "x", "--where", "x*det(inverse([[x]])) <= 1", "--where", "x <= 2"}, []string{`"status":"unsupported"`, `a condition on x itself`}},
		{[]string{"maximize", "x", "--vars", "x", "--where", "[1,2]+x <= 3"}, []string{`"status":"unsupported"`, `a vector with 2 entries`}},
		{[]string{"minimize", "2*[x,1]", "--vars", "x"}, []string{`"status":"unsupported"`, `is a list, not one function`}},
		{[]string{"critical", "det(inverse([[x,0],[0,1/x]]))+x^2", "--vars", "x"}, []string{`"status":"unsupported"`, `a condition on x itself`}},
		{[]string{"critical", "x^3-3*x", "--vars", "x", "--interval", "0,norm([3,4])"}, []string{`"points":[{"point":{"x":"1"}`, `"method":"symbolic"`}},

		{[]string{"series", "[exp(x),x]", "x", "0", "2"}, []string{`"result":"[1 + x + 1/2*x^2, x]"`}},
		{[]string{"series", "[1,log(x)]", "x", "0", "2"}, []string{`"status":"unsupported"`, `entry 2 of the list`}},

		{[]string{"solve", "[x+y,x-y] = [1,2]", "--vars", "x,y"}, []string{`"solutions":[{"x":"3/2","y":"-1/2"}]`}},
		{[]string{"solve", "[[1,2],[3,4]]*[x,y] = [5,6]", "--vars", "x,y"}, []string{`"solutions":[{"x":"-4","y":"9/2"}]`}},
		{[]string{"solve", "[[x,y],[y,1]] = [[1,2],[2,1]]", "--vars", "x,y"}, []string{`"solutions":[{"x":"1","y":"2"}]`}},
		{[]string{"solve", "[x+y,x-y]", "--vars", "x,y"}, []string{`"solutions":[{"x":"0","y":"0"}]`}},
		{[]string{"solve", "[x+1] = [3]", "x"}, []string{`"solutions":["2"]`}},
		{[]string{"solve", "dot([x,1],[1,2]) = 3", "x"}, []string{`"solutions":["1"]`}},
		{[]string{"solve", "det(inverse([[a]]))*x = 1", "x"}, []string{`"status":"ok"`, `"conditions":["a != 0"]`}},
		{[]string{"solve", "inverse([[a,0],[0,1]])*[x,y]=[1,2]", "--vars", "x,y"}, []string{`"solutions":[{"x":"a","y":"2"}]`, `"conditions":["a != 0"]`}},
		{[]string{"solve", "det(inverse([[x]])) = 2", "x"}, []string{`"status":"unsupported"`, `a condition on x itself`}},
		{[]string{"solve", "[x,2] = [1,2]", "x"}, []string{`"status":"unsupported"`, `--vars`}},
		{[]string{"solve", "det(inverse([[a]]))*x = 1/b", "x"}, []string{`"conditions":["a != 0 and b != 0"]`}},
		{[]string{"solve", "[x,y] = [1,2,3]", "--vars", "x,y"}, []string{`"status":"unsupported"`, `length 2 and a list of length 3`}},
		{[]string{"solve", "[x,y] = 1", "--vars", "x,y"}, []string{`"status":"unsupported"`, `length 2 and a number`}},
		{[]string{"solve", "[[1],[1,2]] = [[x,y],[1]]", "--vars", "x,y"}, []string{`"status":"unsupported"`}},
		{[]string{"nsolve", "[x+y,x-y] = [1,2]", "--vars", "x,y", "--start", "x=0,y=0"}, []string{`"status":"ok"`, `1.5`}},

		{[]string{"dsolve", "y' = dot([1,t],[t,1])", "y", "t"}, []string{`"result":"C1 + t^2"`}},
		{[]string{"dsolve", "y' = [1,2]+t", "y", "t"}, []string{`"status":"unsupported"`, `a vector with 2 entries`}},
		{[]string{"ndsolve", "y' = dot([1,t],[t,1])", "y", "t", "0", "1", "--ic", "y(0)=1"}, []string{`"status":"ok"`}},

		{[]string{"integrate", "[x,x^2]", "x"}, []string{`"status":"antiderivative","answer":"[(1/2)*x^2, (1/3)*x^3]"`, `"verified":true`, `"semantics":"proved_elementary"`}},
		{[]string{"integrate", "[[x,1],[2,0]]", "x"}, []string{`"answer":"[[(1/2)*x^2, x], [2*x, 0]]"`, `bmatrix`}},
		{[]string{"integrate", "dot([x,1],[x,x])", "x"}, []string{`"answer":"(1/3)*x^3 + (1/2)*x^2"`, `"verified":true`}},
		{[]string{"integrate", "int([x,1]*2, x)"}, []string{`"answer":"[x^2, 2*x]"`}},
		{[]string{"integrate", "inverse([[a]])*x", "x"}, []string{`"status":"antiderivative"`, `"conditions":["a != 0"],"conditions_latex":["a \\neq 0"]`}},
		{[]string{"integrate", "[x,exp(exp(x))]", "x"}, []string{`"status":"non_elementary"`, `entry 2 of the list`, `"verified":false`, `"semantics":"proved_non_elementary"`}},
		{[]string{"integrate", "[1,2]+x", "x"}, []string{`"status":"unsupported"`, `a vector with 2 entries`}},
	} {
		raw := latexRaw(t, c.args...)
		for _, part := range c.want {
			if !strings.Contains(raw, part) {
				t.Errorf("%v: no %s in %s", c.args, part, raw)
			}
		}
	}
}

// TestListTimeLimit: the time limit of a list holds for all of its entries together.
func TestListTimeLimit(t *testing.T) {
	listDeadline = time.Now().Add(-time.Second)
	defer func() { listDeadline = time.Time{} }()
	release := make(chan struct{})
	defer close(release)
	_, err := withinTimeLimit(time.Hour, func() (*int, error) {
		<-release
		return new(int), nil
	})
	if err == nil || !strings.Contains(err.Error(), "time limit of 1h") {
		t.Errorf("got %v", err)
	}
}
