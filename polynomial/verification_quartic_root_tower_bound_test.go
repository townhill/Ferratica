package polynomial

import (
	"strconv"
	"strings"
	"testing"
	"time"

	"ferratica/parser"
)

// Ferratica-uhz5: a compact primitive over one quartic radical contains seven
// log/arctan generators. Rebuilding that display expression as a dense differential tower used
// multiple GiB and did not terminate. The symbolic verifier must decline from structural data,
// while an independent principal-branch complex finite difference establishes that the emitted
// primitive itself is correct.
func TestVerificationQuarticRootPrimitiveTowerIsStructurallyBounded(t *testing.T) {
	const integrand = "x^2*(1-x^2)^(1/4)*sqrt(1+x)/(sqrt(1-x)*(sqrt(1-x)-sqrt(1+x)))"

	resultCh := make(chan string, 1)
	go func() {
		got, err := IntegrateString(integrand, "x")
		if err != nil {
			resultCh <- "ERR:" + err.Error()
			return
		}
		resultCh <- got
	}()

	var got string
	select {
	case got = <-resultCh:
	case <-time.After(parallelLoadTimeout(150 * time.Second)):
		t.Fatal("quartic-root integration did not terminate")
	}
	if strings.HasPrefix(got, "ERR:") || strings.TrimSpace(got) == "" || IsNoElementaryAnswerOutput(got) {
		t.Fatalf("expected an elementary quartic-root primitive, got %q", got)
	}

	answerAST, errs := parser.Parse(got)
	if len(errs) != 0 || answerAST == nil {
		t.Fatalf("parse primitive: %v", errs)
	}
	integrandAST, errs := parser.Parse(integrand)
	if len(errs) != 0 || integrandAST == nil {
		t.Fatalf("parse integrand: %v", errs)
	}
	if !radicalSumComplexFDVerifies(answerAST, integrandAST) {
		t.Fatalf("quartic-root primitive failed the independent complex finite-difference check: %q", got)
	}

	verifyCh := make(chan *VerificationResult, 1)
	go func() { verifyCh <- VerifyByDifferentiation(integrand, got, "x") }()
	select {
	case ver := <-verifyCh:
		// Either structural decline is the contract: since Ferratica-feyj the primitive
		// comes from the general-index compositum split (Trager App. A.1) and carries explicit
		// quartic-root constants, which the verifier declines before building the tower at all.
		if ver == nil || !ver.IsSkipped() ||
			!(strings.Contains(ver.Details, "structural work cap") || strings.Contains(ver.Details, "explicit algebraic root expansion is too costly")) {
			t.Fatalf("expected advisory structural-cap verdict, got %#v", ver)
		}
	case <-time.After(parallelLoadTimeout(5 * time.Second)):
		t.Fatal("VerifyByDifferentiation exceeded the structural liveness bound")
	}
}

func TestVerificationFieldBuildStructuralCostFamily(t *testing.T) {
	terms := make([]string, 0, 40)
	for i := 0; i < 40; i++ {
		terms = append(terms, "arctan("+strconv.Itoa(i+1)+"+x^(1/4))")
	}
	large, errs := parser.Parse(strings.Join(terms, "+"))
	if len(errs) != 0 || large == nil {
		t.Fatalf("parse large shape: %v", errs)
	}
	if tooLarge, shape := verificationASTFieldBuildTooLarge(large, "x"); !tooLarge {
		t.Fatalf("quartic primitive family was not bounded: %+v", shape)
	}

	small, errs := parser.Parse("arctan(x^(1/4))")
	if len(errs) != 0 || small == nil {
		t.Fatalf("parse small shape: %v", errs)
	}
	if tooLarge, shape := verificationASTFieldBuildTooLarge(small, "x"); tooLarge {
		t.Fatalf("small quartic primitive should remain exactly verifiable: %+v", shape)
	}
}
