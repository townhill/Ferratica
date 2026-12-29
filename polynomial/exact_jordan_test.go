package polynomial

import (
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

func jordanBlocksText(res *ExactJordan) string {
	parts := make([]string, len(res.Blocks))
	for i, b := range res.Blocks {
		parts[i] = fmt.Sprintf("%s:%d", b.Eigenvalue, b.Size)
	}
	return strings.Join(parts, " ")
}

// checkJordan checks A*s = s*j and that s has an inverse, with the calculator for lists.
func checkJordan(t *testing.T, in string, res *ExactJordan) {
	t.Helper()
	s, j := rowsText(res.S), rowsText(res.J)
	if !listIsZero(t, fmt.Sprintf("%s*%s - %s*%s", in, s, s, j), exSamplePoint(map[string]bool{"a": true, "b": true, "t": true}, 1)) {
		t.Errorf("%s: A*s is not s*j: s = %s, j = %s", in, s, j)
	}
	if _, err := MatrixInverseExact(s); err != nil {
		t.Errorf("%s: s = %s has no inverse: %v", in, s, err)
	}
}

func TestMatrixJordanExact(t *testing.T) {
	for _, c := range []struct{ in, blocks, conditions string }{
		{"[[2,9,-9],[0,8,-6],[0,9,-7]]", "-1:1 2:1 2:1", ""},
		{"[[3,8,6,-1],[-3,2,0,3],[3,-3,-1,-3],[4,8,6,-2]]", "-1:1 -1:1 2:2", ""},
		{"[[3,1],[-1,1]]", "2:2", ""},
		{"[[5]]", "5:1", ""},
		{"[[0,1],[-1,0]]", "-i:1 i:1", ""},
		{"[[0,1,1,0],[-1,0,0,1],[0,0,0,1],[0,0,-1,0]]", "-i:2 i:2", ""},
		{"[[1,1,1,0],[1,0,0,1],[0,0,1,1],[0,0,1,0]]", "(-sqrt(5) + 1)/2:2 (sqrt(5) + 1)/2:2", ""},
		{"[[a,1],[0,a]]", "a:2", ""},
		{"[[a,1],[0,b]]", "a:1 b:1", "a - b != 0"},
		{"[[sin(t),1],[0,sin(t)]]", "sin(t):2", ""},
	} {
		res, err := MatrixJordanExact(c.in)
		if err != nil {
			t.Errorf("%s: %v", c.in, err)
			continue
		}
		if got := jordanBlocksText(res); got != c.blocks || strings.Join(res.Conditions, ", ") != c.conditions {
			t.Errorf("%s: blocks %s, conditions %v; want %s, %q", c.in, got, res.Conditions, c.blocks, c.conditions)
		}
		checkJordan(t, c.in, res)
	}
	// Eigenvalues without radicals are algebraic numbers RootOf(P, k).
	const companion = "[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]]"
	res, err := MatrixJordanExact(companion)
	if err != nil {
		t.Fatalf("a quintic without closed form: %v", err)
	}
	if got := jordanBlocksText(res); strings.Count(got, "RootOf(") != 5 {
		t.Errorf("the blocks of the companion matrix of x^5 - x - 1: %s", got)
	}
}

// TestMatrixJordanExactRandom conjugates a known Jordan form by a random matrix and finds it again.
func TestMatrixJordanExactRandom(t *testing.T) {
	r := rand.New(rand.NewSource(11))
	for k := 0; k < 25; k++ {
		var blocks []string
		n := 0
		size := 1 + r.Intn(5)
		rows := make([][]string, size)
		for i := range rows {
			rows[i] = strings.Split(strings.Repeat("0,", size-1)+"0", ",")
		}
		for n < size {
			b, value := 1+r.Intn(size-n), fmt.Sprint(r.Intn(3)-1)
			for i := n; i < n+b; i++ {
				rows[i][i] = value
				if i > n {
					rows[i-1][i] = "1"
				}
			}
			blocks = append(blocks, fmt.Sprintf("%s:%d", value, b))
			n += b
		}
		s := randomMatrixText(r, size, size)
		calc, err := CalculateListsString(fmt.Sprintf("%s*%s*inverse(%s)", s, rowsText(rows), s))
		if err != nil {
			continue // s has no inverse
		}
		res, err := MatrixJordanExact(calc.Text)
		if err != nil {
			t.Errorf("%s: %v", calc.Text, err)
			continue
		}
		got := strings.Fields(jordanBlocksText(res))
		sort.Strings(got)
		sort.Strings(blocks)
		if strings.Join(got, " ") != strings.Join(blocks, " ") {
			t.Errorf("%s: blocks %v, want %v", calc.Text, got, blocks)
		}
		checkJordan(t, calc.Text, res)
	}
}
