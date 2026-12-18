package benchdata

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"
)

func TestParse(t *testing.T) {
	got, err := Parse("-3//4*x^2*y + 2*x - x + y*y - 1", []string{"x", "y"})
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"2,1": "-3/4", "1,0": "1/1", "0,2": "1/1", "0,0": "-1/1"}
	if len(got) != len(want) {
		t.Fatalf("got %d terms, want %d: %v", len(got), len(want), got)
	}
	for _, term := range got {
		k := strconv.Itoa(term.Exps[0]) + "," + strconv.Itoa(term.Exps[1])
		if want[k] != term.Coeff.String() {
			t.Errorf("term %s: got %s, want %s", k, term.Coeff, want[k])
		}
	}
	if _, err := Parse("x + z", []string{"x", "y"}); err == nil {
		t.Error("an unknown variable was accepted")
	}
}

// The expected digests were computed by hand from casbench's canonical form (sha1 of
// "1//1·0,2 + -1//1·0,0\n1//1·1,0 + -1//1·0,1", and of its GF(7) version).
func TestDigestCanonicalForm(t *testing.T) {
	vars := []string{"x", "y"}
	for _, tc := range []struct {
		basis []string
		p     int64
		want  string
	}{
		{[]string{"x - y", "y^2 - 1"}, 0, "379da2e2a042"},
		{[]string{"2*y^2 - 2", "-x + y"}, 0, "379da2e2a042"}, // order, scaling and sign do not matter
		{[]string{"x - y", "y^2 - 1"}, 7, "ca20f21b27d1"},
		{[]string{"3*x + 4*y", "y^2 + 13"}, 7, "ca20f21b27d1"}, // 3x + 4y = 3(x - y) mod 7
	} {
		got, err := DigestStrings(tc.basis, vars, tc.p)
		if err != nil {
			t.Fatal(err)
		}
		if got.SHA != tc.want || got.K != 2 || got.Terms != 4 || got.MaxDeg != 2 {
			t.Errorf("%v mod %d: got %v, want sha=%s k=2 terms=4 maxdeg=2", tc.basis, tc.p, got, tc.want)
		}
	}
}

func TestSystems(t *testing.T) {
	for _, s := range Systems() {
		for _, f := range s.Polys {
			if _, err := Parse(f, s.Vars); err != nil {
				t.Errorf("%s: %v", s.Name, err)
			}
		}
	}
}

// TestCLI runs a built ferratica binary on the bench cases and checks every basis against
// the reference digest. It runs only when BL_GROEBNER_CLI names the binary:
//
//	BL_GROEBNER_CLI=/path/to/ferratica  [BL_GROEBNER_CASES='cyclic[4-6]']  [BL_GROEBNER_TIMEOUT=300s]
//	go test ./internal/groebner/benchdata -run TestCLI -v
//
// BL_GROEBNER_CASES is a regular expression matched against "name over Q" and "name over GF(p)".
// Each case logs its wall time, so the test doubles as a timing driver.
func TestCLI(t *testing.T) {
	cli := os.Getenv("BL_GROEBNER_CLI")
	if cli == "" {
		t.Skip("set BL_GROEBNER_CLI to a ferratica binary")
	}
	filter := regexp.MustCompile(os.Getenv("BL_GROEBNER_CASES"))
	timeout := 300 * time.Second
	if v := os.Getenv("BL_GROEBNER_TIMEOUT"); v != "" {
		d, err := time.ParseDuration(v)
		if err != nil {
			t.Fatal(err)
		}
		timeout = d
	}
	for _, s := range Systems() {
		for _, field := range []struct {
			name string
			p    int64
			ref  Ref
		}{{"Q", 0, s.Q}, {"GF(p)", Prime, s.GFp}} {
			name := s.Name + " over " + field.name
			if filter.MatchString(name) {
				runCLICase(t, cli, s, name, field.p, field.ref, timeout)
			}
		}
	}
}

func runCLICase(t *testing.T, cli string, s System, name string, p int64, ref Ref, timeout time.Duration) {
	t.Helper()
	args := []string{"groebner", "--vars", strings.Join(s.Vars, ","), "--output", "json"}
	if p != 0 {
		args = append(args, "--modulus", strconv.FormatInt(p, 10))
	}
	args = append(args, "--")
	for _, f := range s.Polys {
		args = append(args, strings.ReplaceAll(f, "//", "/"))
	}
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	start := time.Now()
	out, err := exec.CommandContext(ctx, cli, args...).Output()
	elapsed := time.Since(start)
	if ctx.Err() != nil {
		t.Errorf("%-22s timeout after %v", name, timeout)
		return
	}
	if err != nil {
		t.Errorf("%-22s %v", name, err)
		return
	}
	var res struct {
		Basis []string `json:"basis"`
	}
	if err := json.Unmarshal(out, &res); err != nil {
		t.Errorf("%-22s bad JSON: %v", name, err)
		return
	}
	sum, err := DigestStrings(res.Basis, s.Vars, p)
	if err != nil {
		t.Errorf("%-22s %v", name, err)
		return
	}
	if !sum.Matches(ref) {
		t.Errorf("%-22s %8.3fs  WRONG %v, want %+v", name, elapsed.Seconds(), sum, ref)
		return
	}
	t.Logf("%-22s %8.3fs  ok %v", name, elapsed.Seconds(), sum)
}
