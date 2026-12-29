package cmd

import (
	"strings"
	"testing"
)

func TestEigenvaluesNumericCommand(t *testing.T) {
	out := runAssuming(t, "eigenvalues", "--numeric", "--digits", "20", "--matrix", "[[1,2],[3,4]]")
	if out["status"] != "ok" || !strings.Contains(out["result"].(string), "5.3722813232690143299") {
		t.Fatalf("got %v", out)
	}
	for _, v := range out["values"].([]any) {
		if entry := v.(map[string]any); entry["certain_digits"] != 20.0 || entry["multiplicity"] != 1.0 {
			t.Errorf("value %v", entry)
		}
	}
	if out := runAssuming(t, "eigenvalues", "--numeric", "--matrix", "[[a,2],[3,4]]"); out["status"] != "unsupported" {
		t.Errorf("a symbol: %v", out)
	}
	if out := runAssuming(t, "eigenvalues", "--numeric", "--digits", "0", "--matrix", "[[1,2],[3,4]]"); out["status"] != "error" {
		t.Errorf("no digits: %v", out)
	}
}

func TestMatrixExpCommand(t *testing.T) {
	out := runAssuming(t, "matrixexp", "--matrix", "[[a,1],[0,b]]", "--var", "s")
	if out["status"] != "ok" || out["variable"] != "s" || assumingText(out["conditions"]) != "a - b != 0" || out["matrix"] == nil {
		t.Errorf("got %v", out)
	}
	for matrix, status := range map[string]string{
		"[[t,1],[0,1]]":              "error",
		"[[1,2,3],[4,5,6]]":          "error",
		"[[1,2,3],[4,5,6],[7,8,10]]": "unsupported",
	} {
		if out := runAssuming(t, "matrixexp", "--matrix", matrix); out["status"] != status {
			t.Errorf("%s: %v", matrix, out)
		}
	}
	out = runAssuming(t, "simplify", "[[0,1],[0,0]]^n")
	if out["result"] != "[[0, 0], [0, 0]]" || assumingText(out["conditions"]) != "n >= 2" {
		t.Errorf("a power: %v", out)
	}
}
