package polynomial

import (
	"fmt"
	"math/big"
	"strings"
	"testing"

	"ferratica/ast"
)

// Ferratica-zmfog: bppfAnswer certified every candidate of every term, and bppfChooseBasePoints then
// returned the first certified candidate of each term whenever the product of the counts exceeded
// bppfMaxBasePointChoices. On (f*x)^m*(d+e*x^2)^3*(a+b*asech(c*x)) that was 96 certifications, 20 of them
// through the 256-bit recheck (76 s), for 16 pieces that the first 16 cheap certifications already gave.

func zmfogTerms(t *testing.T, n int) []ast.Expr {
	t.Helper()
	terms := make([]ast.Expr, n)
	for i := range terms {
		terms[i] = mustParseOrNil(fmt.Sprintf("x^%d", i+1))
		if terms[i] == nil {
			t.Fatalf("term %d did not parse", i)
		}
	}
	return terms
}

func zmfogCandidates(terms, perTerm int) [][]string {
	out := make([][]string, terms)
	for i := range out {
		for k := 0; k < perTerm; k++ {
			out[i] = append(out[i], fmt.Sprintf("h%d_%d", i, k))
		}
	}
	return out
}

// zmfogCertifyAll is the reference: every candidate certified, as before the change.
func zmfogCertifyAll(terms []ast.Expr, candidates [][]string, certify func(text, piece string) bool) ([][]string, bool) {
	certified := make([][]string, len(terms))
	for i, term := range terms {
		text := sfbpKey(term)
		for _, h := range candidates[i] {
			piece := fmt.Sprintf("(%s)*(%s)", text, h)
			if len(candidates[i]) == 1 && len(terms) > 1 {
				certified[i] = append(certified[i], piece)
				break
			}
			if certify(text, piece) {
				certified[i] = append(certified[i], piece)
			}
		}
		if len(certified[i]) == 0 {
			return nil, false
		}
	}
	return certified, true
}

// zmfogDecision is what bppfChooseBasePoints does with the counts: the joint search, or the first candidates.
func zmfogDecision(certified [][]string) (joint bool, first string) {
	total := 1
	firsts := make([]string, len(certified))
	for i, c := range certified {
		firsts[i] = c[0]
		if total <= bppfMaxBasePointChoices {
			total *= len(c)
		}
	}
	return total != 1 && total <= bppfMaxBasePointChoices, strings.Join(firsts, "+")
}

func TestBppfCertifyCandidatesStopsOnceJointSearchIsOff(t *testing.T) {
	rejectFirst := func(piece string) bool { return strings.HasSuffix(piece, "_0)") }
	cases := []struct {
		name      string
		terms     int
		perTerm   int
		reject    func(piece string) bool
		wantCalls int
		wantLens  []int
	}{
		{name: "16 terms of 6: two full terms, then one each", terms: 16, perTerm: 6, wantCalls: 6 + 6 + 14,
			wantLens: []int{6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1}},
		{name: "4 terms of 6", terms: 4, perTerm: 6, wantCalls: 6 + 6 + 1 + 1, wantLens: []int{6, 6, 1, 1}},
		{name: "one term of 40 stops at 33", terms: 1, perTerm: 40, wantCalls: 33, wantLens: []int{33}},
		{name: "3 terms of 3 keeps the joint search whole", terms: 3, perTerm: 3, wantCalls: 9, wantLens: []int{3, 3, 3}},
		{name: "5 terms of 2 reaches exactly the bound", terms: 5, perTerm: 2, wantCalls: 10, wantLens: []int{2, 2, 2, 2, 2}},
		{name: "6 terms of 2 passes the bound on the last term", terms: 6, perTerm: 2, wantCalls: 12, wantLens: []int{2, 2, 2, 2, 2, 2}},
		{name: "7 terms of 2 stops after the sixth", terms: 7, perTerm: 2, wantCalls: 12 + 1, wantLens: []int{2, 2, 2, 2, 2, 2, 1}},
		// Rejected candidates are skipped and do not count: 5, 5 (25), then 2 (50 > 32), then 1.
		{name: "rejected first candidates", terms: 4, perTerm: 6, reject: rejectFirst, wantCalls: 6 + 6 + 3 + 2, wantLens: []int{5, 5, 2, 1}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			terms := zmfogTerms(t, tc.terms)
			candidates := zmfogCandidates(tc.terms, tc.perTerm)
			accept := func(_, piece string) bool { return tc.reject == nil || !tc.reject(piece) }
			calls := 0
			got, ok := bppfCertifyCandidates(terms, candidates, func(text, piece string) bool {
				calls++
				return accept(text, piece)
			})
			if !ok {
				t.Fatalf("declined")
			}
			lens := make([]int, len(got))
			for i := range got {
				lens[i] = len(got[i])
			}
			if fmt.Sprint(lens) != fmt.Sprint(tc.wantLens) {
				t.Errorf("certified counts %v, want %v", lens, tc.wantLens)
			}
			if calls != tc.wantCalls {
				t.Errorf("%d certifications, want %d", calls, tc.wantCalls)
			}
			// The decision of bppfChooseBasePoints, and every list it can read, must match full certification.
			all, okAll := zmfogCertifyAll(terms, candidates, accept)
			if !okAll {
				t.Fatalf("reference declined")
			}
			jointGot, firstGot := zmfogDecision(got)
			jointAll, firstAll := zmfogDecision(all)
			if jointGot != jointAll || firstGot != firstAll {
				t.Errorf("decision (joint=%v, %s), full certification gives (joint=%v, %s)", jointGot, firstGot, jointAll, firstAll)
			}
			if jointAll && fmt.Sprint(got) != fmt.Sprint(all) {
				t.Errorf("joint search would read %v, full certification gives %v", got, all)
			}
		})
	}
}

func TestBppfCertifyCandidatesDeclinesAndShortcut(t *testing.T) {
	terms := zmfogTerms(t, 3)
	// A term with no certified candidate declines the whole request.
	if _, ok := bppfCertifyCandidates(terms, zmfogCandidates(3, 2), func(text, _ string) bool { return text != sfbpKey(terms[1]) }); ok {
		t.Errorf("a term without a certified candidate must decline")
	}
	// Single candidates of a multi-term sum are left to the caller's check of the whole answer.
	calls := 0
	got, ok := bppfCertifyCandidates(terms, zmfogCandidates(3, 1), func(_, _ string) bool { calls++; return false })
	if !ok || calls != 0 || len(got) != 3 {
		t.Errorf("single candidates: ok=%v calls=%d got=%v", ok, calls, got)
	}
	// A single term with a single candidate is certified here.
	one := zmfogTerms(t, 1)
	if _, ok := bppfCertifyCandidates(one, zmfogCandidates(1, 1), func(_, _ string) bool { return false }); ok {
		t.Errorf("a lone uncertified candidate must decline")
	}
}

func TestBppfGroupTermsByCandidates(t *testing.T) {
	terms := zmfogTerms(t, 5)
	shared := []string{"H1", "H2"}
	candidates := [][]string{shared, {"K"}, {"H1", "H2"}, {"H2", "H1"}, shared}
	gotTerms, gotCandidates := bppfGroupTermsByCandidates(terms, candidates)
	// Terms 0, 2 and 4 share a list; the order of a list matters (it is the order of preference).
	wantTerms := []string{
		sfbpKey(ast.NewAdd(ast.NewAdd(cloneExprAST(terms[0]), cloneExprAST(terms[2])), cloneExprAST(terms[4]))),
		sfbpKey(terms[1]),
		sfbpKey(terms[3]),
	}
	if len(gotTerms) != len(wantTerms) {
		t.Fatalf("%d groups, want %d", len(gotTerms), len(wantTerms))
	}
	for i := range wantTerms {
		if got := sfbpKey(gotTerms[i]); got != wantTerms[i] {
			t.Errorf("group %d is %s, want %s", i, got, wantTerms[i])
		}
	}
	if fmt.Sprint(gotCandidates) != fmt.Sprint([][]string{{"H1", "H2"}, {"K"}, {"H2", "H1"}}) {
		t.Errorf("candidates %v", gotCandidates)
	}
	// Nothing shared: unchanged.
	same, _ := bppfGroupTermsByCandidates(terms[:2], [][]string{{"A"}, {"B"}})
	if len(same) != 2 || sfbpKey(same[0]) != sfbpKey(terms[0]) || sfbpKey(same[1]) != sfbpKey(terms[1]) {
		t.Errorf("distinct lists must stay apart")
	}
}

// The 256-bit Appell kernel through the memo gives the bits it gives without, and is computed once per
// distinct argument tuple: one for each distinct F1 whose arguments are proportional, whose derivative needs no other
// value (appellF1ScalingDerivative), and three for any other, with its two derivative kernels.
func TestBigAppellMemoIsExactAndShared(t *testing.T) {
	for _, c := range []struct {
		second string // the second argument; the first is c*x
		values int
	}{{"(-c)*x", 2}, {"(-c)*x^2", 6}} {
		answer := mustParseOrNil(strings.ReplaceAll("x^2*AppellF1(m + 1, 1/2, 1/2, m + 2, c*x, Y) + "+
			"3*x*AppellF1(m + 1, 1/2, 1/2, m + 2, c*x, Y) + AppellF1(m + 3, 1/2, 1/2, m + 4, c*x, Y)", "Y", c.second))
		integrand := mustParseOrNil("x^m")
		if answer == nil || integrand == nil {
			t.Fatalf("parse")
		}
		for _, params := range []map[string]complex128{
			{"m": complex(0.7, 0), "c": complex(0.9, 0.3)},
			{"m": complex(-1.6, 0.4), "c": complex(2.3, -1.1)}, // |c*x| > 1/2: the continuation along the ray
		} {
			x := complex(0.41, 0.23)
			memo := newBigKernelMemo()
			for pass := 0; pass < 3; pass++ {
				jitter, pattern := 0.0, 0
				if pass > 0 {
					jitter, pattern = rsLiftJitter, pass
				}
				want, wantDen, okW := rsBigDiffExtMemo(answer, integrand, params, "x", x, jitter, pattern, nil, false)
				got, gotDen, okG := rsBigDiffExtMemo(answer, integrand, params, "x", x, jitter, pattern, memo, false)
				if !okW || !okG {
					t.Fatalf("pass %d failed at %v", pass, params)
				}
				if got.re.Cmp(want.re) != 0 || got.im.Cmp(want.im) != 0 || gotDen.Cmp(wantDen) != 0 {
					t.Errorf("pass %d at %v: memo changed the value", pass, params)
				}
			}
			if len(memo.appell) != c.values {
				t.Errorf("second argument %s: memo holds %d kernel values at %v, want %d", c.second, len(memo.appell), params, c.values)
			}
		}
	}
	// The key is the exact value: one ulp apart is another entry.
	a := bigCInt(rsBigPrec, 3)
	ulp := new(big.Float).SetPrec(rsBigPrec).SetMantExp(big.NewFloat(1), 2-int(rsBigPrec)) // 3 has exponent 2
	b := bigC{new(big.Float).SetPrec(rsBigPrec).Add(a.re, ulp), a.im}
	if b.re.Cmp(a.re) == 0 {
		t.Fatalf("the test values coincide")
	}
	if bigAppellMemoKey(a) == bigAppellMemoKey(b) {
		t.Errorf("keys of values one ulp apart coincide")
	}
}

// The reported row: the first (origin) candidate of every group of terms, certified against the integrand.
func TestAsechSymbolicPowerCubicQuadraticAnswerZmfog(t *testing.T) {
	const integrand = "(f*x)^m*(d+e*x^2)^3*(a+b*asech(c*x))"
	answer, err := IntegrateStringWithParams(integrand, "x", []string{"a", "b", "c", "d", "e", "f", "m"})
	if err != nil {
		t.Fatalf("IntegrateStringWithParams: %v", err)
	}
	if ver := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !ver.Certifies() {
		t.Fatalf("answer not certified against the integrand: %s", ver.Details)
	}
	for _, k := range []int{1, 3, 5, 7} {
		want := fmt.Sprintf("AppellF1(m + %d, 1/2, 1/2, m + %d, c*x, (-c)*x)", k, k+1)
		if n := strings.Count(answer, want); n != 1 {
			t.Errorf("%s occurs %d times, want 1 (the origin candidate of the terms in x^%d, added up)", want, n, k)
		}
	}
	if n := strings.Count(answer, "AppellF1("); n != 4 {
		t.Errorf("%d AppellF1 terms, want 4", n)
	}
}
