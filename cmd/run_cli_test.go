package cmd

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func runFile(t *testing.T, args ...string) (stdout, stderr string, err error) {
	t.Helper()
	c := newRunCommand()
	var out, errs bytes.Buffer
	c.SetOut(&out)
	c.SetErr(&errs)
	c.SetArgs(args)
	err = c.Execute()
	return out.String(), errs.String(), err
}

func writeProgram(t *testing.T, dir, name, text string) string {
	t.Helper()
	path := filepath.Join(dir, name)
	if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestRunProgram(t *testing.T) {
	dir := t.TempDir()
	writeProgram(t, dir, "lib.bl", "# a library\ntwice(x) := 2*x\n")
	path := writeProgram(t, dir, "main.bl", "load(\"lib.bl\") # from beside this file\ns := 0\nfor k from 1 to 3 do\n  s := s + twice(k)\nend\nint(s*x, x)\n")
	out, errs, err := runFile(t, path)
	if err != nil {
		t.Fatal(err, errs)
	}
	for _, want := range []string{"s := 0\n", "\n12\n", "\n6*x^2\n"} {
		if !strings.Contains(out, want) {
			t.Errorf("no %q in\n%s", want, out)
		}
	}
}

func TestRunProgramErrorInTheMiddle(t *testing.T) {
	dir := t.TempDir()
	path := writeProgram(t, dir, "bad.bl", "a := 1\nfor k from 1 to 2 do\n  a := a + 1\n  [1,2][a+5]\nend\na\n")
	out, errs, err := runFile(t, path)
	if err == nil || !strings.Contains(errs, path+":4:3: ") || !strings.Contains(out, "a := 1") {
		t.Errorf("out %q, errors %q, %v", out, errs, err)
	}
	out, _, err = runFile(t, path, "--output", "json")
	objects := readObjects(t, out)
	last := objects[len(objects)-1]
	if err == nil || len(objects) != 2 || last.File != path || last.Line != 4 || last.Column != 3 || last.Status != "unsupported" {
		t.Errorf("%s, %v", out, err)
	}

	// What cannot be read is an error of its place too.
	path = writeProgram(t, dir, "unread.bl", "a := 1\nb := (2 +* 3)\n")
	out, errs, err = runFile(t, path)
	if err == nil || !strings.Contains(errs, path+":2:10: ") {
		t.Errorf("out %q, errors %q, %v", out, errs, err)
	}

	// An error in a file that is loaded has the place in that file.
	writeProgram(t, dir, "inner.bl", "x1 := 1\nclear(nothing)\n")
	path = writeProgram(t, dir, "outer.bl", "load(\"inner.bl\")\n")
	if _, errs, err = runFile(t, path); err == nil || !strings.Contains(errs, filepath.Join(dir, "inner.bl")+":2:1: ") {
		t.Errorf("errors %q, %v", errs, err)
	}
	path = writeProgram(t, dir, "self.bl", "load(\"self.bl\")\n")
	if _, errs, err = runFile(t, path); err == nil || !strings.Contains(errs, "load each other") {
		t.Errorf("errors %q, %v", errs, err)
	}
}

func TestRunProgramTimeLimit(t *testing.T) {
	path := writeProgram(t, t.TempDir(), "long.bl", "while 1 > 0 do simplify(sin(x)^2+cos(x)^2) end\n")
	start := time.Now()
	if _, errs, err := runFile(t, path, "--time-limit", "50ms"); err == nil || !strings.Contains(errs, "time limit") {
		t.Errorf("errors %q, %v", errs, err)
	}
	if d := time.Since(start); d > 20*time.Second {
		t.Errorf("it took %s", d)
	}
}
