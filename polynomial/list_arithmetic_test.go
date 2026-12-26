package polynomial

import (
	"fmt"
	"math/big"
	"math/rand"
	"strings"
	"testing"

	"ferratica/ast"
)

// calculatedList is the calculated value of expr with each entry simplified, as the commands print it.
func calculatedList(t *testing.T, expr string) string {
	t.Helper()
	value, err := CalculateListsString(expr)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if value == nil {
		t.Fatalf("%s: nothing was calculated", expr)
	}
	var text func(string) string
	text = func(e string) string {
		entries, ok := ListEntriesString(e)
		if !ok {
			s, err := SimplifyListEntryString(e)
			if err != nil {
				t.Fatalf("%s: entry %s: %v", expr, e, err)
			}
			return s
		}
		for i := range entries {
			entries[i] = text(entries[i])
		}
		return "[" + strings.Join(entries, ", ") + "]"
	}
	return text(value.Text)
}

func TestCalculateLists(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"[1,2]+[3,4]", "[4, 6]"},
		{"[a,b]-[a,b]", "[0, 0]"},
		{"-[1,x]", "[-1, -x]"},
		{"+[1,x]*1", "[1, x]"},
		{"2*[a+b,1]", "[2*a + 2*b, 2]"},
		{"[1,2]/2", "[1/2, 1]"},
		{"[[1,2],[3,4]]+[[1,1],[1,1]]", "[[2, 3], [4, 5]]"},
		{"[[1,2],[3,4]]*[[5],[6]]", "[[17], [39]]"},
		{"[[-1,-5,-5,-4],[-3,5,3,-2],[-4,4,2,-3]]*[[1,-2],[-4,3],[4,-4],[-5,-3]]", "[[19, 19], [-1, 15], [3, 21]]"},
		{"[[1,2],[3,4]]*[5,6]", "[17, 39]"},
		{"[5,6]*[[1,2],[3,4]]", "[23, 34]"},
		{"[5,6]*2*[[1,2],[3,4]]/2", "[23, 34]"},
		{"[[1,2],[3,4]]^2", "[[7, 10], [15, 22]]"},
		{"[[1,2],[3,4]]^(3-1)", "[[7, 10], [15, 22]]"},
		{"[[1,2],[2,4]]^0", "[[1, 0], [0, 1]]"},
		{"[[1,2],[3,4]]^(-1)", "[[-2, 1], [3/2, -1/2]]"},
		{"[[1,1],[0,1]]^1000000", "[[1, 1000000], [0, 1]]"},
		{"[[3,0,1],[2,1,0],[3,1,0]]*[[-1,0,0],[0,2,0],[0,0,2]]*[[3,0,1],[2,1,0],[3,1,0]]^(-1)", "[[2, 9, -9], [0, 8, -6], [0, 9, -7]]"},
		{"[y1,y2]*[[2,3],[6,5]]", "[2*y1 + 6*y2, 3*y1 + 5*y2]"},
		{"[[i,1],[1,-i]]^2", "[[0, 0], [0, 0]]"},
		{"[[sqrt(2),1],[1,sqrt(2)]]^6", "[[99, 70*sqrt(2)], [70*sqrt(2), 99]]"},
		{"[[1,2],[3,4]]*[[0,1],[1,0]] - [[0,1],[1,0]]*[[1,2],[3,4]]", "[[-1, -3], [3, 1]]"},
		{"[[1,2],[3,4]]^(-1)*[[1,2],[3,4]]", "[[1, 0], [0, 1]]"},
		{"[[cos(t),-sin(t)],[sin(t),cos(t)]]*[[cos(t),sin(t)],[-sin(t),cos(t)]]", "[[1, 0], [0, 1]]"},
		{"f([1,2]*2)", "f([2, 4])"},
		{"[1,[1,2]*2]", "[1, [2, 4]]"},
	} {
		if got := calculatedList(t, tc.expr); got != tc.want {
			t.Errorf("%s = %s, want %s", tc.expr, got, tc.want)
		}
	}
}

func TestCalculateListsDeclines(t *testing.T) {
	for _, tc := range []struct {
		expr string
		want []string // parts of the reason
	}{
		{"[1,2]+[1,2,3]", []string{"2 entries", "3 entries"}},
		{"[[1,2],[3,4]]+[[1,2]]", []string{"2 by 2", "1 by 2"}},
		{"[[1,2],[3,4]]+[1,2]", []string{"2 by 2", "2 entries"}},
		{"[[1,2],[3,4]]*[[1,2,3]]", []string{"2 by 2 times 1 by 3"}},
		{"[[1,2],[3,4]]*[1,2,3]", []string{"2 by 2 times 3 by 1"}},
		{"[1,2,3]*[[1,2],[3,4]]", []string{"1 by 3 times 2 by 2"}},
		{"[1,2]*[3,4]", []string{"dot", "cross"}},
		{"[1,2]+1", []string{"2 entries", "the number 1"}},
		{"[1,2]+v", []string{"v, which stands for a number"}},
		{"[1,2]^2", []string{"power of a vector"}},
		{"2^[1,2]", []string{"exponent"}},
		{"1/[1,2]", []string{"division by a vector"}},
		{"1/[[1,2],[3,4]]", []string{"A^(-1)"}},
		{"sin([0,1])", []string{"sin", "list"}},
		{"exp([[1,2],[3,4]])", []string{"exp", "2 by 2"}},
		{"1+max([1,2])", []string{"max"}},
		{"[[1,2],[2,4]]^(-1)", []string{"singular"}},
		{"[[1,2,3],[4,5,6]]^2", []string{"2 by 3", "square"}},
		{"[[1,2],[3,4]]^n", []string{"whole number"}},
		{"[[1,2],[3,4]]^(1/2)", []string{"whole number"}},
		{"[[1,2],[3,4]]^(10^50)", []string{"exponent"}},
		{"[[1,1],[1,0]]^1000000", []string{"too large"}},
		{"2*[[1,2],[3]]", []string{"neither a vector nor a matrix"}},
		{"2*[]", []string{"neither a vector nor a matrix"}},
		{"2*piecewise([1,2], x > 0, [3,4])", []string{"function by cases"}},
	} {
		value, err := CalculateListsString(tc.expr)
		if err == nil {
			t.Errorf("%s = %v, want a reason", tc.expr, value)
			continue
		}
		for _, part := range tc.want {
			if !strings.Contains(err.Error(), part) {
				t.Errorf("%s: the reason %q does not name %q", tc.expr, err, part)
			}
		}
	}
}

// Expressions without an operation on a list are left alone.
func TestCalculateListsLeavesTheRest(t *testing.T) {
	for _, expr := range []string{
		"x+1", "[1,2]", "[[1,2],[3]]", "[x+x,2*y]", "HypergeometricPFQ([1],[2],x)", "2*HypergeometricPFQ([1],[2],x)+1",
		"f([1,2])", "A*B-B*A", "[]", "[1,2", "[1,2]/0", "Derivative(1, 0)(f)(x, y)*2", "piecewise([1,2], x > 0, [3,4])",
	} {
		if value, err := CalculateListsString(expr); value != nil || err != nil {
			t.Errorf("%s: calculated %v, %v", expr, value, err)
		}
	}
}

func TestListFunctions(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"dot([3,4,1],[-4,3,-2])", "-2"},
		{"dot([i,1],[i,1])", "0"}, // no conjugate
		{"cross([3,4,1],[-4,3,-2])", "[-11, 2, 25]"},
		{"norm([3,4])", "5"},
		{"norm([a,b])", "sqrt(a^2 + b^2)"},
		{"norm([i,1])", "sqrt(2)"},
		{"norm([3+4*i])", "5"},
		{"norm([a+b*i,1])", "sqrt(abs(a+b*i)^2+1)"},
		{"norm([3,4,1]/sqrt(26))", "1"},
		{"transpose([[1,2],[3,4]])", "[[1, 3], [2, 4]]"},
		{"transpose([[1,2,3]])", "[[1], [2], [3]]"},
		{"det([[1,2],[3,4]])", "-2"},
		{"det([[a,b],[c,d]])", "a*d - b*c"},
		{"det([[sin(t),cos(t)],[-cos(t),sin(t)]])", "1"},
		{"det([[sin(t),1],[2,3]])", "3*sin(t) - 2"},
		{"inverse([[1,2],[3,4]])", "[[-2, 1], [3/2, -1/2]]"},
		{"trace([[1,2],[3,x]])", "x + 1"},
		{"rank([[1,2],[2,4]])", "1"},
		{"rank([[1,2,3],[2,4,7]])", "2"},
		{"dot([-1,4],[2,6])/dot([2,6],[2,6])*[2,6]", "[11/10, 33/10]"},
		{"cross([1,2,3],[1,2,3])/norm([3,4])", "[0, 0, 0]"},
		{"det(2*[[1,2],[3,4]])*inverse([[1,2],[3,4]])", "[[16, -8], [-12, 4]]"},
		{"dot(u,v)*[1,2]", "[dot(u, v), 2*dot(u, v)]"},
	} {
		if got := calculatedList(t, tc.expr); strings.ReplaceAll(got, " ", "") != strings.ReplaceAll(tc.want, " ", "") {
			t.Errorf("%s = %s, want %s", tc.expr, got, tc.want)
		}
	}
	for expr, want := range map[string]string{
		"dot([1,2],[1,2,3])":         "sizes must be equal",
		"dot([[1,2]],[1,2])":         "1 by 2 matrix",
		"dot([1,2])":                 "2 arguments",
		"dot(u,[1,2])":               "u, which stands for a number",
		"cross([1,2],[1,2])":         "3 entries",
		"norm([[1,2],[3,4]])":        "2 by 2 matrix",
		"norm(dot([1,2],[3,4]))":     "the number 11",
		"det([[1,2,3],[1,2,3]])":     "square",
		"det([1,2])":                 "takes a matrix",
		"trace([[1,2]])":             "square",
		"transpose([1,2])":           "takes a matrix",
		"transpose(A)*[1,2]":         "A, which stands for a number",
		"inverse([[1,2],[2,4]])":     "singular",
		"rank([1,2])":                "takes a matrix",
		"1+norm([1,2])+sin([1,2])":   "sin",
		"norm([1,2])*[1,2]*[1,2]":    "dot",
		"transpose([[1,2],[3]])*2":   "neither a vector nor a matrix",
		"inverse([[1,2],[3,4]])^[1]": "exponent",
	} {
		if value, err := CalculateListsString(expr); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s = %v, %v, want a reason with %q", expr, value, err, want)
		}
	}
	for _, expr := range []string{"dot(u,v)", "norm(x)+1", "det(A)"} {
		if value, err := CalculateListsString(expr); value != nil || err != nil {
			t.Errorf("%s: calculated %v, %v", expr, value, err)
		}
	}
}

// The minors agree with the determinant of the command on rational matrices.
func TestListDeterminantByMinors(t *testing.T) {
	r := rand.New(rand.NewSource(11))
	for k := 0; k < 30; k++ {
		n := 1 + r.Intn(5)
		text := randomMatrixText(r, n, n)
		want, err := MatrixDetString(text)
		if err != nil {
			t.Fatal(err)
		}
		parsed, err := parseStandaloneExpr(text)
		if err != nil {
			t.Fatal(err)
		}
		m, err := (&listCalculator{seen: map[string]bool{}}).value(parsed)
		if err != nil {
			t.Fatal(err)
		}
		got, err := (&listCalculator{}).minor(m.rows, 0, uint(1)<<n-1, map[uint]ast.Expr{})
		if err != nil || ast.Format(got) != strings.ReplaceAll(want, " ", "") {
			t.Fatalf("det %s = %v, %v, want %s", text, got, err, want)
		}
	}
}

func TestSubsLists(t *testing.T) {
	for _, tc := range []struct {
		expr     string
		bindings map[string]string
		want     string
	}{
		{"2*v+w", map[string]string{"v": "[1,2]", "w": "[3,4]"}, "[5, 8]"},
		{"b*a", map[string]string{"a": "[[1,2],[3,4]]", "b": "[[0,1],[1,0]]"}, "[[3, 4], [1, 2]]"},
		{"a*b", map[string]string{"a": "[[1,2],[3,4]]", "b": "[[0,1],[1,0]]"}, "[[2, 1], [4, 3]]"},
		{"A*B - B*A", map[string]string{"A": "[[1,2],[3,4]]", "B": "[[0,1],[1,0]]"}, "[[-1, -3], [3, 1]]"},
		{"-4*[[1,0,0],[0,1,0],[0,0,1]] + 3*A^2 - A^3", map[string]string{"A": "[[2,9,-9],[0,8,-6],[0,9,-7]]"}, "[[0, 0, 0], [0, 0, 0], [0, 0, 0]]"},
	} {
		got, calculated, err := SubsListsString(tc.expr, tc.bindings)
		if err != nil || calculated == nil || got != tc.want {
			t.Errorf("%s at %v = %s, %v, want %s", tc.expr, tc.bindings, got, err, tc.want)
		}
	}
	if got, calculated, err := SubsListsString("x*y", map[string]string{"x": "1"}); got != "1*y" || calculated != nil || err != nil {
		t.Errorf("subs without lists = %q, %v, %v", got, calculated, err)
	}
	if _, _, err := SubsListsString("v/s", map[string]string{"v": "[1,2]", "s": "0"}); err == nil {
		t.Error("a vector was divided by 0")
	}
}

func TestCalculateListsConditions(t *testing.T) {
	value, err := CalculateListsString("[[a,b],[c,d]]^(-1)*[[1,0],[0,1]]")
	if err != nil {
		t.Fatal(err)
	}
	if got := strings.Join(value.Conditions, ","); got != "a*d - b*c != 0" {
		t.Errorf("conditions = %q", got)
	}
}

// ---- random rational matrices ----

func randomMatrixText(r *rand.Rand, rows, columns int) string {
	lines := make([]string, rows)
	for i := range lines {
		entries := make([]string, columns)
		for j := range entries {
			entries[j] = big.NewRat(int64(r.Intn(19)-9), int64(r.Intn(4)+1)).RatString()
		}
		lines[i] = "[" + strings.Join(entries, ",") + "]"
	}
	return "[" + strings.Join(lines, ",") + "]"
}

func identityText(n int) string {
	rows := make([]string, n)
	for i := range rows {
		entries := make([]string, n)
		for j := range entries {
			entries[j] = "0"
		}
		entries[i] = "1"
		rows[i] = "[" + strings.Join(entries, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]"
}

func listText(t *testing.T, format string, args ...any) string {
	t.Helper()
	expr := fmt.Sprintf(format, args...)
	value, err := CalculateListsString(expr)
	if err != nil || value == nil {
		t.Fatalf("%s: %v, %v", expr, value, err)
	}
	return value.Text
}

func TestCalculateListsRandomLaws(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	for k := 0; k < 60; k++ {
		m, n, p, q := 1+r.Intn(5), 1+r.Intn(5), 1+r.Intn(5), 1+r.Intn(5)
		A, B, C := randomMatrixText(r, m, n), randomMatrixText(r, n, p), randomMatrixText(r, p, q)
		left := listText(t, "%s*%s*%s", A, B, C)
		if right := listText(t, "%s*(%s*%s)", A, B, C); left != right {
			t.Fatalf("(A*B)*C = %s and A*(B*C) = %s for\n%s\n%s\n%s", left, right, A, B, C)
		}
		S := randomMatrixText(r, n, n)
		if _, err := MatrixInverseExact(S); err != nil {
			continue // singular
		}
		if left, right := listText(t, "transpose(%s*%s)", A, B), listText(t, "transpose(%[2]s)*transpose(%[1]s)", A, B); left != right {
			t.Fatalf("transpose(A*B) = %s, transpose(B)*transpose(A) = %s", left, right)
		}
		for _, product := range []string{"%[1]s*%[1]s^(-1)", "%[1]s^(-1)*%[1]s", "%[1]s^(-2)*%[1]s^2"} {
			if got := listText(t, product, S); got != identityText(n) {
				t.Fatalf(product+" = %[2]s", S, got)
			}
		}
	}
}
