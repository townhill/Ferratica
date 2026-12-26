package polynomial

import (
	"fmt"
	"math/rand"
	"reflect"
	"strings"
	"testing"
)

func rowsText(rows [][]string) string {
	lines := make([]string, len(rows))
	for i, row := range rows {
		lines[i] = "[" + strings.Join(row, ", ") + "]"
	}
	return "[" + strings.Join(lines, ", ") + "]"
}

func TestMatrixOrthogonalizeExact(t *testing.T) {
	for _, c := range []struct {
		in, basis, orthogonal string
		dependent             []int
		conditions            string
	}{
		{"[[-2,-1,-2],[0,-1,2],[1,3,-2]]", "[[-2/3, -1/3, -2/3], [-1/3, -2/3, 2/3], [-2/3, 2/3, 1/3]]",
			"[[-2, -1, -2], [-1, -2, 2], [-2, 2, 1]]", nil, ""},
		{"[[2,4,4,1],[-4,1,-3,2],[1,4,4,-1]]",
			"[[2*sqrt(37)/37, 4*sqrt(37)/37, 4*sqrt(37)/37, sqrt(37)/37], [-60*sqrt(33818)/16909, 93*sqrt(33818)/33818, -55*sqrt(33818)/33818, 44*sqrt(33818)/16909], [-449*sqrt(934565)/934565, 268*sqrt(934565)/934565, 156*sqrt(934565)/934565, -798*sqrt(934565)/934565]]",
			"[[2, 4, 4, 1], [-120, 93, -55, 88], [-449, 268, 156, -798]]", nil, ""},
		{"[[3,4],[6,8],[0,1],[0,0]]", "[[3/5, 4/5], [-4/5, 3/5]]", "[[3, 4], [-4, 3]]", []int{1, 3}, ""},
		{"[[0,0]]", "[]", "[]", []int{0}, ""},
		{"[[sin(t),cos(t)]]", "[[sin(t), cos(t)]]", "[[sin(t), cos(t)]]", nil, ""},
		{"[[1,i],[1,1]]", "[[sqrt(2)/2, i*sqrt(2)/2], [(i + 1)/2, (-i + 1)/2]]", "[[1, i], [(i + 1)/2, (-i + 1)/2]]", nil, ""},
		{"[[a,b],[1,0]]", "[[a/sqrt(a^2 + b^2), b/sqrt(a^2 + b^2)], [b^2/(sqrt(a^2 + b^2)*abs(b)), -a*b/(sqrt(a^2 + b^2)*abs(b))]]",
			"[[a, b], [b^2/(a^2 + b^2), -a*b/(a^2 + b^2)]]", nil, "a^2 + b^2 != 0, b != 0"},
	} {
		res, err := MatrixOrthogonalizeExact(c.in)
		if err != nil {
			t.Errorf("%s: %v", c.in, err)
			continue
		}
		if got := rowsText(res.Basis); got != c.basis {
			t.Errorf("%s: basis\n%s, want\n%s", c.in, got, c.basis)
		}
		if got := rowsText(res.Orthogonal); got != c.orthogonal {
			t.Errorf("%s: orthogonal %s, want %s", c.in, got, c.orthogonal)
		}
		if got := strings.Join(res.Conditions, ", "); got != c.conditions || !reflect.DeepEqual(res.Dependent, c.dependent) {
			t.Errorf("%s: conditions %q, dependent rows %v", c.in, got, res.Dependent)
		}
	}
	for in, want := range map[string]string{
		"[[sqrt(x),1]]":       "not known to be real",
		"[[f(x),1]]":          "not known to be real",
		"[[log(4)-2*log(2)]]": "could not be decided",
	} {
		if res, err := MatrixOrthogonalizeExact(in); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v, %v; want an error with %q", in, res, err, want)
		}
	}
}

// listIsZero calculates a list expression and reports whether every entry is 0, by exact simplification or,
// where that leaves roots, by its first 30 digits.
func listIsZero(t *testing.T, text string, point map[string]Coordinate) bool {
	t.Helper()
	calc, err := CalculateListsString(text)
	if err != nil || calc == nil {
		t.Fatalf("%s: %v", text, err)
	}
	entries, err := splitTopLevelCSVStandalone(strings.NewReplacer("[", "", "]", "").Replace(calc.Text))
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range entries {
		if entry = strings.TrimSpace(entry); entry == "0" {
			continue
		}
		nonzero, ok := exNonzeroAt(entry, point)
		if nonzero || !ok {
			t.Logf("entry %s", entry)
			return false
		}
	}
	return true
}

func TestMatrixQRExact(t *testing.T) {
	res, err := MatrixQRExact("[[4,-1,1],[-1,4,1],[1,1,4]]")
	if err != nil {
		t.Fatal(err)
	}
	want := "transpose([[4/sqrt(18),-1/sqrt(18),1/sqrt(18)],[2/sqrt(198),13/sqrt(198),5/sqrt(198)],[-1/sqrt(11),-1/sqrt(11),3/sqrt(11)]])"
	if !listIsZero(t, rowsText(res.Q)+"-"+want, nil) {
		t.Errorf("q = %s", rowsText(res.Q))
	}
	r := rand.New(rand.NewSource(5))
	inputs := []string{"[[1,2],[2,1],[0,1]]", "[[a,b],[1,0]]", "[[sin(t),1],[cos(t),2]]", "[[1,i],[2,1]]"}
	for n := 1; n <= 5; n++ {
		inputs = append(inputs, randomMatrixText(r, n, n), randomMatrixText(r, n+1, n))
	}
	point := exSamplePoint(map[string]bool{"a": true, "b": true, "t": true}, 3)
	for _, in := range inputs {
		res, err := MatrixQRExact(in)
		if err != nil {
			if !strings.Contains(err.Error(), "depends on the columns") {
				t.Errorf("%s: %v", in, err)
			}
			continue
		}
		q, rr := rowsText(res.Q), rowsText(res.R)
		if !listIsZero(t, fmt.Sprintf("%s*%s - %s", q, rr, in), point) {
			t.Errorf("%s: q*r is not the matrix: q = %s, r = %s", in, q, rr)
		}
		conjugated := strings.ReplaceAll(strings.ReplaceAll(q, "sin", "S"), "i", "(-i)")
		conjugated = strings.ReplaceAll(conjugated, "S", "sin")
		if !listIsZero(t, fmt.Sprintf("transpose(%s)*%s - %s", conjugated, q, identityText(len(res.R))), point) {
			t.Errorf("%s: the columns of q = %s are not orthonormal", in, q)
		}
		for k := range res.R {
			for j := 0; j < k; j++ {
				if res.R[k][j] != "0" {
					t.Errorf("%s: r = %s is not upper triangular", in, rr)
				}
			}
			ev, err := NewDigitsEvaluator(res.R[k][k], "")
			if err != nil {
				t.Fatal(err)
			}
			if v := ev.Eval(point, 10); v.Kind != ValueFound || strings.HasPrefix(v.Re, "-") || v.Re == "0.0" {
				t.Errorf("%s: the diagonal entry %s of r is %v", in, res.R[k][k], v)
			}
		}
	}
	if _, err := MatrixQRExact("[[1,2],[2,4]]"); err == nil || !strings.Contains(err.Error(), "column 1 depends") {
		t.Errorf("dependent columns: %v", err)
	}
}

func TestDecimalEntries(t *testing.T) {
	if got, ok := DecimalEntries([][]string{{"sqrt(2)/2", "-1/3", "0"}}); !ok || rowsText(got) != "[[0.7071067811865476, -0.3333333333333333, 0]]" {
		t.Errorf("got %v, %v", got, ok)
	}
	for _, text := range []string{"a", "i"} {
		if got, ok := DecimalEntries([][]string{{text}}); ok {
			t.Errorf("%s: %v", text, got)
		}
	}
	for text, want := range map[string]bool{"[[1.5]]": true, "[[.5]]": true, "[[2.]]": true, "[[3/2]]": false, "rows.m": false} {
		if HasDecimals(text) != want {
			t.Errorf("HasDecimals(%s) is not %v", text, want)
		}
	}
}
