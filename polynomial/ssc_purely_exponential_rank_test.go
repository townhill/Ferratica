package polynomial

import (
	"testing"

	"ferratica/ast"
	"ferratica/parser"
)

// Tests for the Singer-Saunders-Caviness section 5 rank decomposition.
//
// Source: EXTENSION_OF_LIOUVILLE'S THEOREM/..._Page_13.png and _Page_14.png = journal
// pp. 978-979. The two worked examples are Example 5.1 and Example 5.2 on p. 979.

func sscBuildField(t *testing.T, src string) *DifferentialField {
	t.Helper()
	expr, errs := parser.Parse(src)
	if len(errs) > 0 {
		t.Fatalf("parse %q: %v", src, errs)
	}
	builder := NewFieldBuilder("x")
	if _, err := builder.Build(expr); err != nil {
		t.Fatalf("build %q: %v", src, err)
	}
	return builder.Field
}

func sscTower(t *testing.T, src string) *PurelyExponentialTower {
	t.Helper()
	tower, err := AnalyzePurelyExponentialTower(sscBuildField(t, src))
	if err != nil {
		t.Fatalf("AnalyzePurelyExponentialTower(%q): %v", src, err)
	}
	return tower
}

func sscAssertRank(t *testing.T, tower *PurelyExponentialTower, want []int, what string) {
	t.Helper()
	got := tower.Rank()
	if len(got) != len(want) {
		t.Fatalf("%s: rank length = %d (%v), want %d (%v)", what, len(got), got, len(want), want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("%s: rank = %v, want %v", what, got, want)
		}
	}
}

// Example 5.1, p. 979:
//
//	k = C(x), F = k(exp x^2, exp(exp x^2), exp(exp(x^2)+x)).
//	k = C(x) = F_0 subset F_1 = F_0(exp(x^2)) subset F_2 = F_1(exp(exp x^2), exp(exp(x^2)+x)).
//	"We have rank_k F = (2, 1)."
func TestPurelyExponentialTowerPaperExample51(t *testing.T) {
	tower := sscTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")
	sscAssertRank(t, tower, []int{2, 1}, "Example 5.1")

	if got := tower.NumLevels(); got != 2 {
		t.Fatalf("Example 5.1: r = %d, want 2", got)
	}
	if got := tower.TranscendenceDegree(); got != 3 {
		t.Fatalf("Example 5.1: tr.deg = %d, want 3 (m_1 + m_2)", got)
	}
	if got := len(tower.Levels[0]); got != 1 {
		t.Fatalf("Example 5.1: m_1 = %d, want 1 (only exp(x^2) has its operand in C(x))", got)
	}
	if got := len(tower.Levels[1]); got != 2 {
		t.Fatalf("Example 5.1: m_2 = %d, want 2", got)
	}
}

// Example 5.2, p. 979:
//
//	Fbar = k(exp x^2, exp x, exp(exp x^2)).
//	k = Fbar_0 subset Fbar_1 = Fbar_0(exp x^2, exp x) subset Fbar_2 = Fbar_1(exp(exp x^2)).
//	"We have rank_k Fbar = (1, 2)."
func TestPurelyExponentialTowerPaperExample52(t *testing.T) {
	tower := sscTower(t, "exp(x^2) + exp(x) + exp(exp(x^2))")
	sscAssertRank(t, tower, []int{1, 2}, "Example 5.2")

	if got := len(tower.Levels[0]); got != 2 {
		t.Fatalf("Example 5.2: m_1 = %d, want 2 (exp(x^2) and exp(x) both have operands in C(x))", got)
	}
	if got := len(tower.Levels[1]); got != 1 {
		t.Fatalf("Example 5.2: m_2 = %d, want 1", got)
	}
}

// p. 979, immediately after Example 5.2: "Note that F is isomorphic to Fbar; only the generating
// sets are different. This underlines the important fact that the rank depends on the particular
// theta_1, ..., theta_n we chose to generate F over k."
//
// So the two ranks must differ, and neither may be "canonicalized" away by the analysis.
func TestPurelyExponentialTowerRankDependsOnGenerators(t *testing.T) {
	ex51 := sscTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")
	ex52 := sscTower(t, "exp(x^2) + exp(x) + exp(exp(x^2))")

	if ex51.TranscendenceDegree() != ex52.TranscendenceDegree() {
		t.Fatalf("the two generating sets must have equal transcendence degree, got %d and %d",
			ex51.TranscendenceDegree(), ex52.TranscendenceDegree())
	}
	if CompareRankTuples(ex51.Rank(), ex52.Rank()) == 0 {
		t.Fatalf("Example 5.1 and 5.2 generate isomorphic fields but must have DIFFERENT ranks; "+
			"both came out as %v", ex51.Rank())
	}
	// (1,2) < (2,1) lexicographically, reading from m_r. Example 5.2's generating set is the
	// better one, which is the paper's point: Example 5.1's is not of minimal rank (p. 980).
	if CompareRankTuples(ex52.Rank(), ex51.Rank()) != -1 {
		t.Fatalf("expected rank(Ex 5.2) %v < rank(Ex 5.1) %v", ex52.Rank(), ex51.Rank())
	}
}

// p. 979: "Also note that in Example 5.1, rank_k exp(x) = 2 while in Example 5.2 rank_k exp(x) = 1."
//
// In Example 5.1 exp(x) is not a generator: it is exp(exp(x^2)+x) / exp(exp(x^2)) = t3/t2, which
// lies in F_2 and not in F_1.
func TestPurelyExponentialTowerRankOfExponential(t *testing.T) {
	ex51 := sscTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")

	var t2, t3 string
	for _, ext := range ex51.Levels[1] {
		// Level 2 holds exp(exp x^2) (operand t1) and exp(exp(x^2)+x) (operand t1 + x).
		if rationalFuncDependsOnVar(ext.Operand, ex51.BaseVar) {
			t3 = ext.Var
		} else {
			t2 = ext.Var
		}
	}
	if t2 == "" || t3 == "" {
		t.Fatalf("Example 5.1: could not identify the two level-2 generators (t2=%q t3=%q)", t2, t3)
	}

	expX := NewRationalFunc(NewPolyVar(t3), NewPolyVar(t2)).Simplify()
	if got := ex51.RankOfElement(expX); got != 2 {
		t.Fatalf("Example 5.1: rank_k exp(x) = %d, want 2", got)
	}

	ex52 := sscTower(t, "exp(x^2) + exp(x) + exp(exp(x^2))")
	var expXVar string
	for _, ext := range ex52.Levels[0] {
		// Level 1 holds exp(x^2) and exp(x); exp(x) is the one whose operand is x itself.
		if ext.Operand != nil && ext.Operand.String() == "x" {
			expXVar = ext.Var
		}
	}
	if expXVar == "" {
		t.Fatalf("Example 5.2: could not find the exp(x) generator")
	}
	expXDirect := NewRationalFunc(NewPolyVar(expXVar), polyOne).Simplify()
	if got := ex52.RankOfElement(expXDirect); got != 1 {
		t.Fatalf("Example 5.2: rank_k exp(x) = %d, want 1", got)
	}
}

// The towers the field builder produces for the paper's two Part II worked examples. Both are
// purely exponential over C(x), which is exactly Theorem 4.2's hypothesis.
func TestPurelyExponentialTowerPartIIExamples(t *testing.T) {
	cases := []struct {
		name string
		src  string
		rank []int
	}{
		// Example 7.1, p. 983: E = C(x, exp x, exp(-exp(2x)+x)).
		{"Example 7.1", "exp(x) + exp(-exp(2*x)+x)", []int{1, 1}},
		// Example 1.2, p. 969: F = C(x, exp x, exp(-exp x + x/2)).
		{"Example 1.2", "exp(x) + exp(-exp(x)+x/2)", []int{1, 1}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tower := sscTower(t, tc.src)
			sscAssertRank(t, tower, tc.rank, tc.name)
			if got := tower.TranscendenceDegree(); got != 2 {
				t.Fatalf("%s: tr.deg = %d, want 2", tc.name, got)
			}
		})
	}
}

// Variations over the general family: the level of a generator is one more than the deepest
// generator its operand mentions, so towers of any depth and width must come out right.
func TestPurelyExponentialTowerFamilyVariations(t *testing.T) {
	cases := []struct {
		name   string
		src    string
		rank   []int
		trdeg  int
		levels int
	}{
		{"chain of three", "exp(x) + exp(exp(x)) + exp(exp(exp(x)))", []int{1, 1, 1}, 3, 3},
		{"chain of four", "exp(x) + exp(exp(x)) + exp(exp(exp(x))) + exp(exp(exp(exp(x))))", []int{1, 1, 1, 1}, 4, 4},
		{"wide base", "exp(x) + exp(x^2) + exp(x^3)", []int{3}, 3, 1},
		{"wide base, one lift", "exp(x) + exp(x^2) + exp(x^3) + exp(exp(x))", []int{1, 3}, 4, 2},
		{"two lifts off one base", "exp(x^2) + exp(exp(x^2)) + exp(2*exp(x^2)+x)", []int{2, 1}, 3, 2},
		{"operand mixing two levels", "exp(x) + exp(exp(x)) + exp(exp(exp(x))+exp(x))", []int{1, 1, 1}, 3, 3},
		{"no generators at all", "x^2 + 1/x", nil, 0, 0},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tower := sscTower(t, tc.src)
			sscAssertRank(t, tower, tc.rank, tc.name)
			if got := tower.TranscendenceDegree(); got != tc.trdeg {
				t.Fatalf("%s: tr.deg = %d, want %d", tc.name, got, tc.trdeg)
			}
			if got := tower.NumLevels(); got != tc.levels {
				t.Fatalf("%s: r = %d, want %d", tc.name, got, tc.levels)
			}
			// p. 979: m_1 + ... + m_r is the transcendence degree of F over k.
			sum := 0
			for _, m := range tower.Rank() {
				sum += m
			}
			if sum != tower.TranscendenceDegree() {
				t.Fatalf("%s: sum of rank %v = %d, want tr.deg %d",
					tc.name, tower.Rank(), sum, tower.TranscendenceDegree())
			}
		})
	}
}

// A generator's operand must lie in F_{i-1} and NOT in F_{i-2}. That is what the level
// assignment means, so it is checkable directly on every tower we build.
func TestPurelyExponentialTowerLevelInvariant(t *testing.T) {
	srcs := []string{
		"exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)",
		"exp(x^2) + exp(x) + exp(exp(x^2))",
		"exp(x) + exp(-exp(2*x)+x)",
		"exp(x) + exp(exp(x)) + exp(exp(exp(x))+exp(x))",
		"exp(x) + exp(x^2) + exp(x^3) + exp(exp(x))",
	}
	for _, src := range srcs {
		t.Run(src, func(t *testing.T) {
			tower := sscTower(t, src)
			for lv, group := range tower.Levels {
				i := lv + 1
				for _, ext := range group {
					if !tower.InSubfield(ext.Operand, i-1) {
						t.Fatalf("generator %s at level %d: operand %s is not in F_%d",
							ext.Var, i, ext.Operand.String(), i-1)
					}
					if i >= 2 && tower.InSubfield(ext.Operand, i-2) {
						t.Fatalf("generator %s at level %d: operand %s lies in F_%d, so its level is wrong",
							ext.Var, i, ext.Operand.String(), i-2)
					}
				}
			}
		})
	}
}

// Theorem 4.2 applies only to purely exponential extensions of C(x). A field carrying any other
// kind of generator must be rejected, not silently analyzed: that rejection is what keeps the
// decision procedure inside its stated hypothesis.
func TestPurelyExponentialTowerRejectsOtherGenerators(t *testing.T) {
	srcs := []string{
		"log(x) + x",       // logarithmic generator
		"log(x) + exp(x)",  // mixed log and exp
		"tan(x)",           // tangent generator
		"sqrt(x^2+1)",      // algebraic generator
		"exp(-log(x)^2)/x", // the known erf miss that is NOT purely exponential
		"erf(x)",           // special-function generator
	}
	for _, src := range srcs {
		t.Run(src, func(t *testing.T) {
			field := sscBuildField(t, src)
			tower, err := AnalyzePurelyExponentialTower(field)
			if err == nil {
				t.Fatalf("expected rejection for %q, got tower with rank %v", src, tower.Rank())
			}
			if _, ok := err.(*ErrNotPurelyExponential); !ok {
				t.Fatalf("expected *ErrNotPurelyExponential for %q, got %T: %v", src, err, err)
			}
		})
	}
}

func TestAnalyzePurelyExponentialTowerNilField(t *testing.T) {
	if _, err := AnalyzePurelyExponentialTower(nil); err == nil {
		t.Fatal("expected an error for a nil field")
	}
}

// The ordering of p. 979: (m_r,...,m_1) < (mbar_s,...,mbar_1) if r < s, or if r == s and the
// tuple is lexicographically smaller. Length dominates.
func TestCompareRankTuples(t *testing.T) {
	cases := []struct {
		name string
		a, b []int
		want int
	}{
		{"equal", []int{2, 1}, []int{2, 1}, 0},
		{"shorter wins regardless of entries", []int{9, 9}, []int{1, 1, 1}, -1},
		{"longer loses regardless of entries", []int{1, 1, 1}, []int{9, 9}, 1},
		{"empty is smallest", nil, []int{1}, -1},
		{"lexicographic, first position", []int{1, 2}, []int{2, 1}, -1},
		{"lexicographic, second position", []int{2, 1}, []int{2, 3}, -1},
		{"paper Ex 5.2 beats Ex 5.1", []int{1, 2}, []int{2, 1}, -1},
		// p. 981: one repair step sends (m_r,...,m_i,m_{i-1},...) to (m_r,...,m_i-1,m_{i-1}+1,...)
		// and that must be strictly smaller.
		{"Prop 5.3 repair step decreases rank", []int{1, 3}, []int{2, 2}, -1},
		{"Prop 5.3 repair step, deeper", []int{4, 0, 5}, []int{4, 1, 4}, -1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := CompareRankTuples(tc.a, tc.b); got != tc.want {
				t.Fatalf("CompareRankTuples(%v, %v) = %d, want %d", tc.a, tc.b, got, tc.want)
			}
			if got := CompareRankTuples(tc.b, tc.a); got != -tc.want {
				t.Fatalf("CompareRankTuples(%v, %v) = %d, want %d (antisymmetry)",
					tc.b, tc.a, got, -tc.want)
			}
		})
	}
}

func TestPurelyExponentialTowerGeneratorsUpToLevel(t *testing.T) {
	tower := sscTower(t, "exp(x^2) + exp(exp(x^2)) + exp(exp(x^2)+x)")
	if got := tower.GeneratorsUpToLevel(0); len(got) != 0 {
		t.Fatalf("F_0 = k must have no generators, got %v", got)
	}
	if got := tower.GeneratorsUpToLevel(1); len(got) != 1 {
		t.Fatalf("F_1 must have 1 generator, got %v", got)
	}
	if got := tower.GeneratorsUpToLevel(2); len(got) != 3 {
		t.Fatalf("F_2 = F must have 3 generators, got %v", got)
	}
	if got := tower.GeneratorsUpToLevel(99); len(got) != 3 {
		t.Fatalf("clamping above r must give all 3 generators, got %v", got)
	}
}

// InSubfield must agree with RankOfElement: v lies in F_i exactly when rank_k v <= i.
func TestPurelyExponentialTowerInSubfieldMatchesRank(t *testing.T) {
	tower := sscTower(t, "exp(x) + exp(exp(x)) + exp(exp(exp(x)))")
	var vars []string
	for _, group := range tower.Levels {
		for _, ext := range group {
			vars = append(vars, ext.Var)
		}
	}
	if len(vars) != 3 {
		t.Fatalf("expected 3 generators, got %d", len(vars))
	}
	for _, v := range vars {
		elem := NewRationalFunc(NewPolyVar(v), polyOne).Simplify()
		rank := tower.RankOfElement(elem)
		for i := 0; i <= tower.NumLevels(); i++ {
			want := rank <= i
			if got := tower.InSubfield(elem, i); got != want {
				t.Fatalf("generator %s (rank %d): InSubfield(_, %d) = %v, want %v",
					v, rank, i, got, want)
			}
		}
	}

	// An element of k = C(x) has rank 0 and lies in every F_i, including F_0.
	base := NewRationalFunc(NewPolyVar("x"), polyOne).Simplify()
	if got := tower.RankOfElement(base); got != 0 {
		t.Fatalf("rank_k x = %d, want 0", got)
	}
	if !tower.InSubfield(base, 0) {
		t.Fatal("x must lie in F_0 = C(x)")
	}
}

var _ = ast.Expr(nil)
