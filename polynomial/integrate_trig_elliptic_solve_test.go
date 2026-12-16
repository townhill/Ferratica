package polynomial

import (
	"testing"
)

func ekTestVar(name string) *RationalFunc {
	return NewRationalFunc(NewPolyVar(name), newPolyOneDetached())
}

func ekTestMatrix(cx *ekCtx, rows [][]*RationalFunc, x []*RationalFunc) []*RationalFunc {
	b := make([]*RationalFunc, len(rows))
	for i, row := range rows {
		s := ekConst(0)
		for j, a := range row {
			s = ekAdd(cx, s, ekMul(cx, a, x[j]))
		}
		b[i] = s
	}
	return b
}

// ekSolveFullRank returns the same unique vector as ekSolve on consistent over-determined systems over
// Q(a, b), detects an inconsistent right-hand side (also in a row it never reduces), and reports a rank
// deficient system for the caller's fallback.
func TestEkSolveFullRankAgreesWithEkSolve(t *testing.T) {
	cx := newEkCtx()
	a, b := ekTestVar("a"), ekTestVar("b")
	one := ekConst(1)
	rows := [][]*RationalFunc{
		{one, a, ekConst(0)},
		{ekConst(0), one, ekAdd(cx, a, b)},
		{ekAdd(cx, a, one), ekConst(0), one},
		{b, ekConst(2), ekMul(cx, a, b)},
		{ekConst(3), ekSub(cx, a, b), ekConst(-1)},
		{ekMul(cx, a, a), one, b},
	}
	truth := []*RationalFunc{ekAdd(cx, a, b), ekInvOrFail(t, cx, ekAdd(cx, a, one)), ekSub(cx, b, one)}
	rhs := ekTestMatrix(cx, rows, truth)
	want, ok, err := ekSolve(cx, rows, rhs)
	if err != nil || !ok {
		t.Fatalf("ekSolve: ok=%v err=%v", ok, err)
	}
	got, status, err := ekSolveFullRank(cx, rows, rhs)
	if err != nil || status != ekSolved {
		t.Fatalf("ekSolveFullRank: status=%v err=%v", status, err)
	}
	for j := range want {
		if !ekEq(cx, want[j], got[j]) || !ekEq(cx, truth[j], got[j]) {
			t.Errorf("unknown %d differs", j)
		}
	}
	// the last row (never reduced once the rank is full) made inconsistent
	bad := append([]*RationalFunc(nil), rhs...)
	bad[len(bad)-1] = ekAdd(cx, bad[len(bad)-1], one)
	if _, status, _ := ekSolveFullRank(cx, rows, bad); status != ekInconsistent {
		t.Errorf("inconsistent unread row not detected: status %v", status)
	}
	// rank deficient: a duplicated column
	def := make([][]*RationalFunc, len(rows))
	for i := range rows {
		def[i] = []*RationalFunc{rows[i][0], rows[i][1], rows[i][1]}
	}
	if _, status, _ := ekSolveFullRank(cx, def, rhs[:len(def)]); status == ekSolved {
		t.Errorf("rank deficient system reported solved")
	}
}

func ekInvOrFail(t *testing.T, cx *ekCtx, r *RationalFunc) *RationalFunc {
	t.Helper()
	inv, err := ekInv(cx, r)
	if err != nil {
		t.Fatal(err)
	}
	return inv
}

// The two-radical family of exponent 5/2 (system 19 x 9 over Q(a, b)) stays inside the work limit and is
// answered by the route; before the row-incremental solve from the top power it needed 3.5M monomial
// operations against the limit of 2M and 40 s.
func TestTworadFiveHalvesIsWithinTheWorkLimit(t *testing.T) {
	if testing.Short() {
		t.Skip("about 10 s")
	}
	expr := "(a+b*sin(c+f*x))^(5/2)*(d+g*sin(c+f*x))^(5/2)"
	ans, ok := tworadRun(t, expr, []string{"a", "b", "c", "d", "f", "g"})
	if !ok {
		t.Fatalf("declined")
	}
	if !verifyHypergeometricAnswerByComplexAD(expr, ans, "x").Certifies() {
		t.Errorf("not certified")
	}
}
