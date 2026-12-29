package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"
)

// detByPermutations is the definition: the sum over all permutations.
func detByPermutations(A [][]*big.Rat) *big.Rat {
	if len(A) == 0 {
		return big.NewRat(1, 1)
	}
	sum := new(big.Rat)
	for j := range A {
		var minor [][]*big.Rat
		for _, row := range A[1:] {
			minor = append(minor, append(append([]*big.Rat(nil), row[:j]...), row[j+1:]...))
		}
		term := new(big.Rat).Mul(A[0][j], detByPermutations(minor))
		if j%2 == 1 {
			term.Neg(term)
		}
		sum.Add(sum, term)
	}
	return sum
}

func ratMatrixText(A [][]*big.Rat) string {
	rows := make([]string, len(A))
	for i, row := range A {
		entries := make([]string, len(row))
		for j, q := range row {
			entries[j] = q.RatString()
		}
		rows[i] = "[" + strings.Join(entries, ",") + "]"
	}
	return "[" + strings.Join(rows, ",") + "]"
}

func randomRatios(r *rand.Rand, rows, cols, denominators int) [][]*big.Rat {
	A := make([][]*big.Rat, rows)
	for i := range A {
		A[i] = make([]*big.Rat, cols)
		for j := range A[i] {
			A[i][j] = big.NewRat(int64(r.Intn(19)-9), int64(1+r.Intn(denominators)))
		}
	}
	return A
}

func detRat(t *testing.T, text string) *big.Rat {
	t.Helper()
	got, err := MatrixDetString(text)
	if err != nil {
		t.Fatalf("det %.80s: %v", text, err)
	}
	q, ok := evalNumericRatMust(got)
	if !ok {
		t.Fatalf("det %.80s = %s is no number", text, got)
	}
	return q
}

func TestDeterminantOfNumbers(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for n := 1; n <= 7; n++ {
		for k := range 6 {
			A := randomRatios(r, n, n, 1+k)
			if k%3 == 2 { // singular: the last row is a combination of others, or zero
				for j := range n {
					A[n-1][j] = new(big.Rat).Mul(A[0][j], big.NewRat(int64(min(n-1, 1)*(k+1)), 7))
				}
			}
			if k == 4 { // a zero pivot at each step: a permuted triangle
				for i := range n {
					for j := range n {
						if i+j < n-1 {
							A[i][j] = new(big.Rat)
						}
					}
				}
			}
			if got, want := detRat(t, ratMatrixText(A)), detByPermutations(A); got.Cmp(want) != 0 {
				t.Errorf("det %s = %s, want %s", ratMatrixText(A), got, want)
			}
		}
	}
}

func TestDeterminantAgainstCharpoly(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	hundred := new(big.Int).Exp(big.NewInt(10), big.NewInt(100), nil)
	for _, n := range []int{8, 9, 14, 30} {
		A := randomRatios(r, n, n, 3)
		if n == 9 { // entries of 100 digits
			for i := range A {
				for j := range A {
					A[i][j].SetInt(new(big.Int).Rand(r, hundred))
				}
			}
		}
		coefficients := ratCharpoly(A)
		want := new(big.Rat).Set(coefficients[0])
		if n%2 == 1 {
			want.Neg(want)
		}
		if got := detRat(t, ratMatrixText(A)); got.Cmp(want) != 0 || got.Sign() == 0 {
			t.Errorf("order %d: det = %s, charpoly gives %s", n, got, want)
		}
	}
	if got := detRat(t, ratMatrixText(randomRatios(r, 60, 60, 1))); got.Sign() == 0 {
		t.Error("a random matrix of order 60 came out singular")
	}
}

// TestDeterminantOfSymbols compares with the determinant at a point.
func TestDeterminantOfSymbols(t *testing.T) {
	full := func(n int, entry func(i, j int) string) string {
		rows := make([]string, n)
		for i := range rows {
			entries := make([]string, n)
			for j := range entries {
				entries[j] = entry(i, j)
			}
			rows[i] = "[" + strings.Join(entries, ",") + "]"
		}
		return "[" + strings.Join(rows, ",") + "]"
	}
	for _, text := range []string{
		full(4, func(i, j int) string { return fmt.Sprintf("a%d*b%d+c^%d", i, j, i*j%3) }),
		full(6, func(i, j int) string { return fmt.Sprintf("a%d%d", i, j) }),
		full(12, func(i, j int) string {
			if d := (j - i + 12) % 12; d == 0 || d == 1 || d == 5 {
				return fmt.Sprintf("b%d%s", i, []string{"x", "y", "", "", "", "z"}[d])
			}
			return "0"
		}),
		full(20, func(i, j int) string {
			if i == j {
				return "x"
			}
			return fmt.Sprint((i*7+j*j*3)%5 - 2)
		}),
		full(5, func(i, j int) string { return fmt.Sprintf("1/(x%d+y%d)", i, j) }),
		full(5, func(i, j int) string { return fmt.Sprintf("x^%d/(x+%d)", j%3, i) }),
		full(6, func(i, j int) string { return fmt.Sprintf("%d*exp(x)^%d+%d", i-j, (i*j)%3, i) }),
		full(6, func(i, j int) string { return fmt.Sprintf("i^%d*x+%d", (i*j)%4, i*i-j) }),
	} {
		got, err := MatrixDetString(text)
		if err != nil {
			t.Errorf("det %.60s: %v", text, err)
			continue
		}
		symbols, _, err := ExprSymbolsString(text)
		if err != nil {
			t.Fatal(err)
		}
		point := map[string]complex128{}
		for k, name := range symbols {
			point[name] = complex(0.7+0.37*float64(k%5)-0.11*float64(k%7), 0)
		}
		rows, err := parseSymbolicMatrix(text)
		if err != nil {
			t.Fatal(err)
		}
		if value, want := exTestValue(t, got, point), complexDet(exTestGrid(t, rows, point)); !exTestClose(value, want) {
			t.Errorf("det %.60s = %.200s: %v at the point, want %v", text, got, value, want)
		}
	}
}

func complexDet(m [][]complex128) complex128 {
	det := complex128(1)
	for k := range m {
		best := k
		for i := k; i < len(m); i++ {
			if real(m[i][k])*real(m[i][k])+imag(m[i][k])*imag(m[i][k]) > real(m[best][k])*real(m[best][k])+imag(m[best][k])*imag(m[best][k]) {
				best = i
			}
		}
		if m[best][k] == 0 {
			return 0
		}
		if best != k {
			m[k], m[best] = m[best], m[k]
			det = -det
		}
		det *= m[k][k]
		for i := k + 1; i < len(m); i++ {
			f := m[i][k] / m[k][k]
			for j := k; j < len(m); j++ {
				m[i][j] -= f * m[k][j]
			}
		}
	}
	return det
}

// TestDeterminantByElimination compares the two methods for polynomials.
func TestDeterminantByElimination(t *testing.T) {
	for _, rows := range [][][]string{
		{{"x", "1", "0", "2"}, {"1", "x", "y", "0"}, {"0", "y", "x", "1"}, {"3", "0", "1", "y"}},
		{{"0", "x", "y"}, {"0", "0", "z"}, {"x+y", "1", "2"}},
		{{"0", "x"}, {"0", "y"}},
		{{"0", "0", "x"}, {"0", "y", "1"}, {"z", "1", "1"}},
	} {
		g := newSpGens()
		M := make([][]*spPoly, len(rows))
		for i, row := range rows {
			for _, entry := range row {
				e, err := parseStandaloneExpr(entry)
				if err != nil {
					t.Fatal(err)
				}
				p, err := spFromAST(e, g, false)
				if err != nil {
					t.Fatal(err)
				}
				M[i] = append(M[i], p)
			}
		}
		minors, err := spDet(M, g)
		if err != nil {
			t.Fatal(err)
		}
		eliminated, err := spBareiss(M, g)
		if err != nil {
			t.Fatal(err)
		}
		if !spEqual(minors, eliminated) {
			a, _ := minors.format(g)
			b, _ := eliminated.format(g)
			t.Errorf("%v: %s by minors, %s by elimination", rows, a, b)
		}
	}
}

// TestDeterminantForm: small determinants print as before.
func TestDeterminantForm(t *testing.T) {
	for matrix, want := range map[string]string{
		"[[a,b],[c,d]]": "d*a - c*b",
		"[[1,2,3,4],[4,3,2,1],[1,1,0,1],[2,0,1,1/2]]": "45/2",
		"[[x,1,0,0],[1,x,1,0],[0,1,x,1],[0,0,1,x]]":   "x^4 - 3*x^2 + 1",
		"[[sin(x),cos(x)],[-cos(x),sin(x)]]":          "1",
	} {
		if got, err := MatrixDetString(matrix); err != nil || got != want {
			t.Errorf("det %s = %q, %v; want %q", matrix, got, err, want)
		}
	}
}
