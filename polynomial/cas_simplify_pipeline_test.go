package polynomial

import (
	"strings"
	"testing"
)

type captureTracer struct {
	sections []string
	steps    []string
	varName  string
}

func (c *captureTracer) AddStep(title, description, formula string) {
	c.steps = append(c.steps, title+"|"+description+"|"+formula)
}

func (c *captureTracer) PushSection(title string) { c.sections = append(c.sections, title) }
func (c *captureTracer) PopSection()              {}
func (c *captureTracer) SetIntegrationVar(v string) {
	c.varName = v
}
func (c *captureTracer) GetIntegrationVar() string {
	if c.varName == "" {
		return "x"
	}
	return c.varName
}
func (c *captureTracer) Progress(message string) {}

func (c *captureTracer) hasSection(name string) bool {
	for _, s := range c.sections {
		if s == name {
			return true
		}
	}
	return false
}

func (c *captureTracer) hasStepPrefix(prefix string) bool {
	for _, s := range c.steps {
		if strings.HasPrefix(s, prefix) {
			return true
		}
	}
	return false
}

func TestSimplifyCASRationalWithTracer_EmitsPipelineStages(t *testing.T) {
	x := NewPolyVar("x")
	r := NewRationalFunc(x.Mul(x).Sub(polyOne), x.Sub(polyOne))

	tr := &captureTracer{}
	out := SimplifyCASRationalWithTracer(r, nil, tr, "")
	if out == nil || !out.Sub(NewRationalFunc(x.Add(polyOne), polyOne)).Simplify().IsZero() {
		t.Fatalf("expected simplified result x+1, got %v", out)
	}
	if !tr.hasSection("CAS Simplification Pipeline") {
		t.Fatalf("expected simplification pipeline section in tracer output")
	}
	if !tr.hasStepPrefix("Stage Order|") || !tr.hasStepPrefix("Input|") || !tr.hasStepPrefix("Output|") {
		t.Fatalf("expected stage order/input/output steps, got %v", tr.steps)
	}
}

func TestIntegrateString_UsesCASPreAndPostSimplificationPipelines(t *testing.T) {
	tr := &captureTracer{}
	_, err := IntegrateString("x/(x+1)", "x", tr)
	if err != nil {
		t.Fatalf("IntegrateString failed: %v", err)
	}
	if !tr.hasSection("CAS Simplification Pipeline (Pre-Integrate)") {
		t.Fatalf("expected pre-integrate CAS simplification section")
	}
	if !tr.hasSection("CAS Simplification Pipeline (Post-Integrate)") {
		t.Fatalf("expected post-integrate CAS simplification section")
	}
}
