package polynomial

import (
	"strings"
	"testing"
)

func TestListItems(t *testing.T) {
	for expr, want := range map[string]string{
		"table(k^2,k,1,5)":                         "[1, 4, 9, 16, 25]",
		"table(k,k,5,1)":                           "[]",
		"table(k,k,5,1,-2)":                        "[5, 3, 1]",
		"table(1/k,k,1,2,1/2)":                     "[1, 2/3, 1/2]",
		"table(k^2,k,[1,3,x])":                     "[1, 9, x^2]",
		"table(table(m*j,j,1,2),m,1,2)":            "[[1, 2], [2, 4]]",
		"table(table(k,k,1,2),k,1,2)":              "[[1, 2], [1, 2]]", // the inner k hides the outer one
		"table(table(k,k,1,k),k,1,3)":              "[[1], [1, 2], [1, 2, 3]]",
		"map(sin,[0,pi/2])":                        "[0, 1]",
		"map(length,[[1,2],[3]])":                  "[2, 1]",
		"map(f,[1,2])":                             "[f(1), f(2)]",
		"select(isprime,[1,2,3,4,5])":              "[2, 3, 5]",
		"select(iseven,table(k,k,1,5))":            "[2, 4]",
		"[10,20,30][2]":                            "20",
		"[[1,2],[3,4]][2][1]":                      "3",
		"[[1,2],[3,4]][2]":                         "[3, 4]",
		"2*[[1,2],[3,4]][2]":                       "[6, 8]",
		"([1,2]+[3,4])[2]*x":                       "6*x",
		"table(k^2,k,1,3)[1+1]":                    "4",
		"length([1,2,3])":                          "3",
		"length([])":                               "0",
		"listsum(table(k,k,1,100))":                "5050",
		"listproduct([2,x,3])":                     "2*x*3",
		"listsum([[1,2],[3,4]])":                   "[4, 6]",
		"det(table(table(1/(m+j-1),j,1,3),m,1,3))": "1/2160",
	} {
		got, err := CalculateListsString(expr)
		if err != nil || got == nil {
			t.Errorf("%s: %v, %v", expr, got, err)
			continue
		}
		if got.Text != want {
			if zero, err := solveDecideZero("(" + got.Text + ")-(" + want + ")"); strings.HasPrefix(want, "[") || err != nil || !zero {
				t.Errorf("%s = %s, want %s", expr, got.Text, want)
			}
		}
	}
	for expr, reason := range map[string]string{
		"[1,2,3][4]":          "there is no entry [4]: the list has 3 entries, and positions count from 1",
		"[1,2,3][0]":          "there is no entry [0]",
		"[1,2,3][-1]":         "there is no entry [-1]",
		"[1,2,3][n]":          "no whole number",
		"sin(x)[1]":           "sin(x) is no list",
		"table(k,k,1,20000)":  "more than 10000",
		"table(k,k,1,n)":      "the upper limit n",
		"table(k,k,1,3,0)":    "the step is 0",
		"table(i,i,1,3)":      "imaginary unit",
		"select(foo,[1])":     "foo is no test",
		"select(isprime,[x])": "isprime(x) is not decided",
	} {
		if got, err := CalculateListsString(expr); err == nil || !strings.Contains(err.Error(), reason) {
			t.Errorf("%s: %v, %v", expr, got, err)
		}
	}
	// These are functions without a definition, and stay as they are.
	for _, expr := range []string{"table(x)", "map(f,x)", "length(x)", "select(x,y)", "length(a,b)"} {
		if got, err := CalculateListsString(expr); got != nil || err != nil {
			t.Errorf("%s: %v, %v", expr, got, err)
		}
	}
}
