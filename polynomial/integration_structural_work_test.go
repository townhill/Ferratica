package polynomial

import (
	"strings"
	"testing"
	"time"
)

func TestPrimitiveCofactorIBPWorkIsRequestLocal(t *testing.T) {
	expr, err := parseStandaloneExpr("arcsin(x)*log(x)")
	if err != nil || expr == nil {
		t.Fatalf("parse: %v", err)
	}

	exhausted := newIntegrationRouteWork()
	for i := 0; i < integrationWorkMaxPrimitiveIBPDepth; i++ {
		if !exhausted.enterPrimitiveIBP() {
			t.Fatalf("failed to prepare exhausted depth at %d", i)
		}
	}
	if got, ok := tryIntegratePrimitiveCofactorIBPWithWork(expr, "x", exhausted); ok || got != "" {
		t.Fatalf("exhausted request unexpectedly integrated: %q", got)
	}

	done := make(chan string, 1)
	go func() {
		got, ok := tryIntegratePrimitiveCofactorIBPWithWork(expr, "x", newIntegrationRouteWork())
		if !ok {
			done <- ""
			return
		}
		done <- got
	}()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" {
			t.Fatal("a fresh request inherited another request's exhausted IBP depth")
		}
		if !verifyAntiderivativeNumeric("arcsin(x)*log(x)", got, "x", nil) {
			t.Fatalf("fresh request returned an invalid primitive: %q", got)
		}
	case <-time.After(parallelLoadTimeout(45 * time.Second)):
		t.Fatal("request-local primitive IBP did not terminate")
	}
}

func TestTrigCarrierWorkIsRequestLocal(t *testing.T) {
	expr, err := parseStandaloneExpr("cos(x)*sqrt(cos(2*x))")
	if err != nil || expr == nil {
		t.Fatalf("parse: %v", err)
	}

	exhausted := newIntegrationRouteWork()
	exhausted.carrierTrials = integrationWorkMaxCarrierTrials
	if got, ok := tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(expr, "x", nil, exhausted); ok || got != "" {
		t.Fatalf("exhausted request unexpectedly integrated: %q", got)
	}

	done := make(chan string, 1)
	go func() {
		got, ok := tryIntegrateTrigOddCofactorSubstitutionWithProofAndWork(
			expr, "x", nil, newIntegrationRouteWork(),
		)
		if !ok {
			done <- ""
			return
		}
		done <- got
	}()
	select {
	case got := <-done:
		if strings.TrimSpace(got) == "" {
			t.Fatal("a fresh request inherited another request's exhausted carrier work")
		}
		if !verifyAntiderivativeNumeric("cos(x)*sqrt(cos(2*x))", got, "x", nil) {
			t.Fatalf("fresh request returned an invalid primitive: %q", got)
		}
	case <-time.After(parallelLoadTimeout(45 * time.Second)):
		t.Fatal("request-local carrier integration did not terminate")
	}
}

func TestIntegrationStructuralWorkRejectsOversizedTrial(t *testing.T) {
	text := "x"
	for i := 0; i < integrationWorkMaxSingleNodes; i++ {
		text = "(" + text + "+x)"
	}
	expr, err := parseStandaloneExpr(text)
	if err != nil || expr == nil {
		t.Fatalf("parse oversized expression: %v", err)
	}
	work := newIntegrationRouteWork()
	if work.chargeSubintegration(expr) {
		t.Fatalf("oversized recursive trial was admitted: %s", work)
	}
}

func TestIntegrationStructuralWorkCountsDistinctRadicalGenerators(t *testing.T) {
	expr, err := parseStandaloneExpr("sqrt(x^2-1)+sqrt(x^2-1)^3+(x^2-1)^(5/2)")
	if err != nil || expr == nil {
		t.Fatalf("parse repeated radical: %v", err)
	}
	_, radicals := structuralIntegrationShape(expr)
	if radicals != 1 {
		t.Fatalf("equivalent radical encodings: got %d, want 1", radicals)
	}

	expr, err = parseStandaloneExpr("sqrt(x-1)+sqrt(x+1)+cbrt(x)")
	if err != nil || expr == nil {
		t.Fatalf("parse independent radicals: %v", err)
	}
	_, radicals = structuralIntegrationShape(expr)
	if radicals != 3 {
		t.Fatalf("independent radical generators: got %d, want 3", radicals)
	}
}
