package cmd

import (
	"strings"
	"testing"
)

func TestMatrixFormsCLI(t *testing.T) {
	for _, c := range []struct {
		args []string
		want []string // parts of the JSON object
	}{
		{[]string{"orthogonalize", "--matrix", "[[3,4],[6,8],[0,1]]"}, []string{`"status":"ok","result":"[[3/5, 4/5], [-4/5, 3/5]]"`,
			`"basis":[["3/5","4/5"],["-4/5","3/5"]]`, `"orthogonal":[["3","4"],["-4","3"]]`, `"dependent_rows":[1]`,
			`"basis_latex":`, `"orthogonal_latex":[["3","4"],["-4","3"]]`}},
		{[]string{"orthogonalize", "--matrix", "[[1.5,2]]"}, []string{`"result":"[[0.6, 0.8]]"`}},
		{[]string{"qr", "--matrix", "[[3,1],[4,2]]"}, []string{`"result":"[[[3/5, -4/5], [4/5, 3/5]], [[5, 11/5], [0, 2/5]]]"`,
			`"q":[["3/5","-4/5"],["4/5","3/5"]]`, `"r":[["5","11/5"],["0","2/5"]]`, `"q_latex":`, `"r_latex":`, `bmatrix`}},
		{[]string{"qr", "--matrix", "[[0.5,1],[0,2]]"}, []string{`"r":[["0.5","1"],["0","2"]]`}},
		{[]string{"qr", "--matrix", "[[1,2],[2,4]]"}, []string{`"status":"unsupported"`, `column 1 depends`}},
		{[]string{"jordan", "--matrix", "[[3,1],[-1,1]]"}, []string{`"s":[["1","1"],["-1","0"]]`, `"j":[["2","1"],["0","2"]]`,
			`"blocks":[{"eigenvalue":"2","size":2,"eigenvalue_latex":"2"}]`, `"s_latex":`, `"j_latex":`, `bmatrix`}},
		{[]string{"jordan", "--matrix", "2*[[3,1],[-1,1]]"}, []string{`"j":[["4","1"],["0","4"]]`}},
		{[]string{"jordan", "--matrix", "[[1,2,3]]"}, []string{`"status":"error"`, `square`}},
	} {
		raw := latexRaw(t, c.args...)
		for _, part := range c.want {
			if !strings.Contains(raw, part) {
				t.Errorf("%v: no %s in %s", c.args, part, raw)
			}
		}
	}
}
