package algebraic

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type affPhase0Corpus struct {
	Version    int                    `json:"version"`
	Updated    string                 `json:"updated"`
	ParentBead string                 `json:"parent_bead"`
	PhaseBead  string                 `json:"phase_bead"`
	Entries    []affPhase0CorpusEntry `json:"entries"`
}

type affPhase0CorpusEntry struct {
	ID                  string   `json:"id"`
	Kind                string   `json:"kind"`
	Command             string   `json:"command"`
	Expression          string   `json:"expression"`
	Variable            string   `json:"variable"`
	Shape               string   `json:"shape"`
	ObservedStatus      string   `json:"observed_status"`
	ObservedSummary     string   `json:"observed_summary"`
	FailureClass        string   `json:"failure_class"`
	ExpectedOutcomeType string   `json:"expected_outcome_type"`
	SourceCitations     []string `json:"source_citations"`
	CodePaths           []string `json:"code_paths"`
	NextPhase           string   `json:"next_phase"`
}

func TestAFFPhase0CorpusFixture(t *testing.T) {
	root := repoRootFromAlgebraicTest(t)
	data, err := os.ReadFile(filepath.Join(root, "algebraic", "testdata", "aff_phase0_corpus.json"))
	if err != nil {
		t.Fatalf("read corpus: %v", err)
	}

	var corpus affPhase0Corpus
	if err := json.Unmarshal(data, &corpus); err != nil {
		t.Fatalf("parse corpus: %v", err)
	}
	if corpus.Version != 1 {
		t.Fatalf("unexpected corpus version %d", corpus.Version)
	}
	if corpus.PhaseBead != "Ferratica-0n1p.1" {
		t.Fatalf("unexpected phase bead %q", corpus.PhaseBead)
	}
	if len(corpus.Entries) == 0 {
		t.Fatal("empty corpus")
	}

	seen := map[string]bool{}
	var hasRedBaseline, hasPolynomialGate, hasTragerCh5, hasTragerCh6, hasSchultz bool
	for _, entry := range corpus.Entries {
		if entry.ID == "" {
			t.Fatalf("entry with empty id: %+v", entry)
		}
		if seen[entry.ID] {
			t.Fatalf("duplicate entry id %q", entry.ID)
		}
		seen[entry.ID] = true
		if entry.Kind == "" || entry.ObservedStatus == "" || entry.FailureClass == "" || entry.ExpectedOutcomeType == "" || entry.NextPhase == "" {
			t.Fatalf("entry %q missing required classification fields: %+v", entry.ID, entry)
		}
		if len(entry.SourceCitations) == 0 {
			t.Fatalf("entry %q has no source citations", entry.ID)
		}
		if len(entry.CodePaths) == 0 {
			t.Fatalf("entry %q has no code paths", entry.ID)
		}
		for _, citation := range entry.SourceCitations {
			assertPhase0PathExists(t, root, citation, entry.ID)
		}
		for _, codePath := range entry.CodePaths {
			assertPhase0PathExists(t, root, codePath, entry.ID)
		}

		if entry.ID == "baseline-algebraic-full" && entry.ObservedStatus == "red" && entry.FailureClass == "output_canonicalization_only" {
			hasRedBaseline = true
		}
		if entry.ID == "baseline-polynomial-shards" && entry.ObservedStatus == "green" {
			hasPolynomialGate = true
		}
		if containsAny(entry.SourceCitations, "Trager/images/Chapter 5/page_275.png") {
			hasTragerCh5 = true
		}
		if containsAny(entry.SourceCitations, "Trager/images/Chapter 6/page_280.png") {
			hasTragerCh6 = true
		}
		if containsAny(entry.SourceCitations, "pdf/done/IntegrationOnCurves.md") {
			hasSchultz = true
		}
	}

	if !hasRedBaseline {
		t.Fatal("corpus must record the current red algebraic baseline")
	}
	if !hasPolynomialGate {
		t.Fatal("corpus must record the polynomial shard gate baseline")
	}
	if !hasTragerCh5 {
		t.Fatal("corpus must include a Trager Chapter 5 residue-polynomial invariant")
	}
	if !hasTragerCh6 {
		t.Fatal("corpus must include a Trager Chapter 6 principal/good-reduction invariant")
	}
	if !hasSchultz {
		t.Fatal("corpus must include Schultz/IntegrationOnCurves cases")
	}
}

func repoRootFromAlgebraicTest(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	root := filepath.Dir(wd)
	if _, err := os.Stat(filepath.Join(root, "go.mod")); err != nil {
		t.Fatalf("could not locate repo root from %s: %v", wd, err)
	}
	return root
}

func assertPhase0PathExists(t *testing.T, root, path, entryID string) {
	t.Helper()
	clean := strings.Split(path, "#")[0]
	if clean == "" {
		t.Fatalf("entry %q has empty path citation %q", entryID, path)
	}
	if _, err := os.Stat(filepath.Join(root, filepath.FromSlash(clean))); err != nil {
		t.Fatalf("entry %q references missing path %q: %v", entryID, path, err)
	}
}

func containsAny(values []string, needle string) bool {
	for _, value := range values {
		if strings.Contains(value, needle) {
			return true
		}
	}
	return false
}
